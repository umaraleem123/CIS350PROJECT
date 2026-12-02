"""Digital Library Catalog: standard-library server + hash table + AVL tree."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse, parse_qs
import json, urllib.parse, urllib.request, uuid, random, time, statistics, argparse, html

ROOT = Path(__file__).resolve().parent
DATA_DIR = ROOT / "data"
CATALOG_FILE = DATA_DIR / "catalog.json"
DATASET_QUERY = "subject:fiction"
INITIAL_DATASET_SIZE = 100
API_FIELDS = "key,title,author_name,first_publish_year,isbn,subject"

# -------------------- HASH TABLE --------------------
class HashTable:
    """Separate-chaining hash table. Values are lists to support duplicate keys."""
    def __init__(self, capacity=101):
        self.capacity = capacity
        self.buckets = [[] for _ in range(capacity)]
        self.size = 0

    @property
    def load_factor(self):
        return self.size / self.capacity

    def _index(self, key):
        # Python's built-in hash is used only as the hash function;
        # bucket storage, collision handling and resizing are implemented here.
        return hash(key) % self.capacity

    def _find(self, key):
        bucket = self.buckets[self._index(key)]
        for pair in bucket:
            if pair[0] == key:
                return pair
        return None

    def insert(self, key, value):
        pair = self._find(key)
        if pair:
            if value not in pair[1]:
                pair[1].append(value)
            return
        self.buckets[self._index(key)].append([key, [value]])
        self.size += 1
        if self.load_factor > 0.75:
            self._resize(self.capacity * 2 + 1)

    def search(self, key):
        pair = self._find(key)
        return list(pair[1]) if pair else []

    def remove(self, key, value):
        bucket = self.buckets[self._index(key)]
        for i, pair in enumerate(bucket):
            if pair[0] == key:
                if value in pair[1]:
                    pair[1].remove(value)
                if not pair[1]:
                    bucket.pop(i)
                    self.size -= 1
                return True
        return False

    def _resize(self, new_capacity):
        old = self.buckets
        self.capacity = new_capacity
        self.buckets = [[] for _ in range(new_capacity)]
        old_size = self.size
        self.size = 0
        for bucket in old:
            for key, values in bucket:
                for value in values:
                    self.insert(key, value)
        self.size = old_size


# -------------------- AVL TREE --------------------
class Node:
    __slots__ = ("key", "values", "left", "right", "height")
    def __init__(self, key, value):
        self.key, self.values = key, [value]
        self.left = self.right = None
        self.height = 1

class AVLTree:
    """AVL tree mapping each ordered key to one or more record IDs."""
    def __init__(self):
        self.root = None

    def _h(self, node):
        return node.height if node else 0

    def _update(self, node):
        node.height = 1 + max(self._h(node.left), self._h(node.right))

    def _balance(self, node):
        return self._h(node.left) - self._h(node.right)

    def _rotate_right(self, y):
        x, t2 = y.left, y.left.right
        x.right, y.left = y, t2
        self._update(y); self._update(x)
        return x

    def _rotate_left(self, x):
        y, t2 = x.right, x.right.left
        y.left, x.right = x, t2
        self._update(x); self._update(y)
        return y

    def _rebalance(self, node):
        self._update(node)
        b = self._balance(node)
        if b > 1:
            if self._balance(node.left) < 0:
                node.left = self._rotate_left(node.left)
            return self._rotate_right(node)
        if b < -1:
            if self._balance(node.right) > 0:
                node.right = self._rotate_right(node.right)
            return self._rotate_left(node)
        return node

    def insert(self, key, value):
        def rec(node):
            if not node:
                return Node(key, value)
            if key < node.key:
                node.left = rec(node.left)
            elif key > node.key:
                node.right = rec(node.right)
            elif value not in node.values:
                node.values.append(value)
                return node
            else:
                return node
            return self._rebalance(node)
        self.root = rec(self.root)

    def search(self, key):
        node = self.root
        while node:
            if key == node.key:
                return list(node.values)
            node = node.left if key < node.key else node.right
        return []

    def _min_node(self, node):
        while node.left:
            node = node.left
        return node

    def delete(self, key, value):
        removed = [False]
        def rec(node):
            if not node:
                return None
            if key < node.key:
                node.left = rec(node.left)
            elif key > node.key:
                node.right = rec(node.right)
            else:
                if value in node.values:
                    node.values.remove(value)
                    removed[0] = True
                if node.values:
                    return node
                if not node.left:
                    return node.right
                if not node.right:
                    return node.left
                successor = self._min_node(node.right)
                node.key, node.values = successor.key, list(successor.values)
                node.right = self._delete_whole(node.right, successor.key)
            return self._rebalance(node) if node else None
        self.root = rec(self.root)
        return removed[0]

    def _delete_whole(self, node, key):
        if not node:
            return None
        if key < node.key:
            node.left = self._delete_whole(node.left, key)
        elif key > node.key:
            node.right = self._delete_whole(node.right, key)
        else:
            if not node.left: return node.right
            if not node.right: return node.left
            successor = self._min_node(node.right)
            node.key, node.values = successor.key, list(successor.values)
            node.right = self._delete_whole(node.right, successor.key)
        return self._rebalance(node)

    def range_search(self, low, high):
        if low > high:
            low, high = high, low
        result = []
        def walk(node):
            if not node: return
            if node.key > low: walk(node.left)
            if low <= node.key <= high: result.extend(node.values)
            if node.key < high: walk(node.right)
        walk(self.root)
        return result

    def inorder(self):
        result = []
        def walk(node):
            if node:
                walk(node.left); result.extend((node.key, v) for v in node.values); walk(node.right)
        walk(self.root)
        return result


# -------------------- CATALOG --------------------

def norm(value):
    return " ".join(str(value or "").casefold().split())

class LibraryCatalog:
    """Central records plus independently maintained hash and AVL indexes."""
    def __init__(self):
        self.books = {}
        self.title_index = HashTable()
        self.author_index = HashTable()
        self.isbn_index = HashTable()
        self.title_tree = AVLTree()
        self.year_tree = AVLTree()

    def make_id(self):
        return "LOCAL-" + uuid.uuid4().hex[:10].upper()

    def add_book(self, book):
        book = dict(book)
        book["id"] = str(book["id"])
        if not book.get("title"):
            raise ValueError("Book title is required.")
        if book["id"] in self.books:
            raise ValueError(f"Book ID {book['id']} already exists.")
        self.books[book["id"]] = book
        title_key = norm(book["title"])
        self.title_index.insert(title_key, book["id"])
        self.title_tree.insert(title_key, book["id"])
        if book.get("publication_year") is not None:
            self.year_tree.insert(int(book["publication_year"]), book["id"])
        for author in book.get("authors", []):
            self.author_index.insert(norm(author), book["id"])
        for isbn in book.get("isbn", []):
            self.isbn_index.insert(norm(isbn), book["id"])
        return book

    def remove_book(self, book_id):
        book = self.books.get(str(book_id))
        if not book:
            return False
        self.title_index.remove(norm(book["title"]), str(book_id))
        self.title_tree.delete(norm(book["title"]), str(book_id))
        if book.get("publication_year") is not None:
            self.year_tree.delete(int(book["publication_year"]), str(book_id))
        for author in book.get("authors", []):
            self.author_index.remove(norm(author), str(book_id))
        for isbn in book.get("isbn", []):
            self.isbn_index.remove(norm(isbn), str(book_id))
        del self.books[str(book_id)]
        return True

    def search(self, query, kind="title"):
        key = norm(query)
        if not key:
            return []
        index = {"title":self.title_index, "author":self.author_index, "isbn":self.isbn_index}.get(kind)
        if index is None:
            return []
        ids = index.search(key) or []
        return [self.books[i] for i in ids if i in self.books]

    def title_range(self, low, high):
        ids = self.title_tree.range_search(norm(low), norm(high))
        return [self.books[i] for i in ids if i in self.books]

    def year_range(self, start_year, end_year):
        """Return every book with an inclusive publication-year range."""
        ids = self.year_tree.range_search(int(start_year), int(end_year))
        return [self.books[i] for i in ids if i in self.books]

    def all_books(self):
        return sorted(self.books.values(), key=lambda b:(norm(b["title"]), b["id"]))


# -------------------- EXTERNAL DATASET --------------------
def normalize_record(raw):
    title = str(raw.get("title") or "").strip()
    if not title:
        raise ValueError("Every book must have a title.")
    authors = raw.get("authors", raw.get("author", []))
    if isinstance(authors, str):
        authors = [x.strip() for x in authors.split(";") if x.strip()]
    if not isinstance(authors, list):
        authors = []
    isbns = raw.get("isbn", raw.get("isbns", []))
    if isinstance(isbns, str):
        isbns = [x.strip() for x in isbns.replace(",", ";").split(";") if x.strip()]
    if not isinstance(isbns, list):
        isbns = []
    year = raw.get("publication_year", raw.get("year"))
    try:
        year = int(year) if year not in (None, "", "None") else None
    except (TypeError, ValueError):
        year = None
    subjects = raw.get("subjects", []) or []
    if not isinstance(subjects, list):
        subjects = [str(subjects)]
    return {
        "id": str(raw.get("id") or raw.get("key") or "").strip(),
        "title": title,
        "authors": [str(a) for a in authors if a],
        "publication_year": year,
        "isbn": [str(x) for x in isbns if x],
        "subjects": [str(x) for x in subjects if x],
        "source": str(raw.get("source") or "Open Library"),
    }


def fetch_openlibrary_sample():
    """Fetch one modest, cached educational sample from Open Library."""
    params = urllib.parse.urlencode({
        "q": DATASET_QUERY,
        "limit": INITIAL_DATASET_SIZE,
        "fields": API_FIELDS,
        "page": 1,
    })
    request = urllib.request.Request(
        "https://openlibrary.org/search.json?" + params,
        headers={"User-Agent": "DigitalLibraryCatalog/1.0 (student educational project)"},
    )
    with urllib.request.urlopen(request, timeout=25) as response:
        payload = json.loads(response.read().decode("utf-8"))

    records = []
    seen = set()
    for doc in payload.get("docs", []):
        try:
            record = normalize_record({
                "id": doc.get("key"),
                "title": doc.get("title"),
                "authors": doc.get("author_name", []),
                "publication_year": doc.get("first_publish_year"),
                "isbn": (doc.get("isbn") or [])[:5],
                "subjects": (doc.get("subject") or [])[:8],
                "source": "Open Library",
            })
            if record["id"] and record["id"] not in seen:
                records.append(record)
                seen.add(record["id"])
        except (ValueError, TypeError):
            continue
    if not records:
        raise RuntimeError("Open Library returned no usable book records.")
    return records


def save_catalog():
    DATA_DIR.mkdir(exist_ok=True)
    payload = {
        "dataset": "Open Library public catalog sample",
        "query": DATASET_QUERY,
        "records": catalog.all_books(),
    }
    temporary = CATALOG_FILE.with_suffix(".tmp")
    temporary.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    temporary.replace(CATALOG_FILE)


def load_initial_catalog():
    """Load the saved external-data snapshot, or fetch it on first launch."""
    DATA_DIR.mkdir(exist_ok=True)
    records = []
    if CATALOG_FILE.exists():
        try:
            saved = json.loads(CATALOG_FILE.read_text(encoding="utf-8"))
            records = saved.get("records", []) if isinstance(saved, dict) else saved
            dataset_status["cached"] = True
        except (OSError, json.JSONDecodeError, AttributeError):
            records = []

    if not records:
        try:
            records = fetch_openlibrary_sample()
            dataset_status["cached"] = False
            dataset_status["error"] = None
            # Save the external snapshot so later launches do not repeatedly call the API.
            for raw in records:
                catalog.add_book(raw)
            save_catalog()
            dataset_status["loaded"] = len(catalog.books)
            return
        except Exception as exc:
            dataset_status["error"] = str(exc)
            print(f"[dataset] Could not fetch initial Open Library sample: {exc}")
            print("[dataset] Start with an empty catalog; reconnect to the internet and restart to load the Open Library sample.")
            return

    for raw in records:
        try:
            book = normalize_record(raw)
            if book["id"] and book["id"] not in catalog.books:
                catalog.add_book(book)
        except (ValueError, TypeError):
            continue
    dataset_status["loaded"] = len(catalog.books)


# -------------------- BENCHMARK --------------------
def run_benchmarks(n=10000):
    # Synthetic titles are only for controlled performance testing.
    keys = [f"sample book {i:07d}" for i in range(n)]
    build_hash, build_avl = [], []
    for _ in range(3):
        h = HashTable(); started = time.perf_counter()
        for i, key in enumerate(keys): h.insert(key, i)
        build_hash.append(time.perf_counter() - started)
        a = AVLTree(); started = time.perf_counter()
        for i, key in enumerate(keys): a.insert(key, i)
        build_avl.append(time.perf_counter() - started)
    ht, avl = HashTable(), AVLTree()
    for i, key in enumerate(keys):
        ht.insert(key, i); avl.insert(key, i)
    rng = random.Random(42)
    queries = [keys[rng.randrange(n)] for _ in range(min(5000, max(500, n // 2)))]
    def measure(fn):
        samples = []
        for _ in range(5):
            started = time.perf_counter()
            for query in queries: fn(query)
            samples.append((time.perf_counter() - started) / len(queries) * 1_000_000)
        return round(statistics.median(samples), 3)
    return {
        "n": n, "queries": len(queries), "unit": "microseconds per lookup",
        "hash_lookup_us": measure(ht.search), "avl_lookup_us": measure(avl.search),
        "hash_build_ms": round(statistics.median(build_hash) * 1000, 3),
        "avl_build_ms": round(statistics.median(build_avl) * 1000, 3),
        "note": "Synthetic unique titles; median of five lookup trials. Build time is median of three builds."
    }


def run_terminal_benchmarks(sizes):
    """Run the benchmark suite and print a copyable results table."""
    print("\nDigital Library Catalog — Hash Table vs AVL Tree")
    print("Synthetic unique-title dataset; median lookup time over five trials.")
    print("Build time is the median of three index builds.\n")
    headers = ("Records", "Hash lookup (microseconds)", "AVL lookup (microseconds)",
               "Hash build (milliseconds)", "AVL build (milliseconds)")
    rows = []
    for size in sizes:
        print(f"Running {size:,} records...", flush=True)
        result = run_benchmarks(size)
        rows.append((
            f"{size:,}",
            f'{result["hash_lookup_us"]:.3f}',
            f'{result["avl_lookup_us"]:.3f}',
            f'{result["hash_build_ms"]:.3f}',
            f'{result["avl_build_ms"]:.3f}',
        ))
    widths = [max(len(headers[i]), *(len(row[i]) for row in rows)) for i in range(len(headers))]
    print(" | ".join(headers[i].ljust(widths[i]) for i in range(len(headers))))
    print("-+-".join("-" * width for width in widths))
    for row in rows:
        print(" | ".join(row[i].ljust(widths[i]) for i in range(len(row))))


catalog = LibraryCatalog()
dataset_status = {"source": "Open Library", "query": DATASET_QUERY, "loaded": 0, "cached": False, "error": None}

def render_books_html(books):
    """Convert matching book records into safe HTML for the results area."""
    if not books:
        return '<p class="empty">No matching books found.</p>'

    parts = []
    for book in books[:500]:
        title = html.escape(str(book.get("title") or "Untitled"))
        authors = ", ".join(book.get("authors", [])) or "Author unknown"
        authors = html.escape(authors)
        year = html.escape(str(book.get("publication_year") or "Year unknown"))
        parts.append(
            '<div class="book">'
            f'<strong>{title}</strong>'
            f'<small>{authors} · {year}</small>'
            '</div>'
        )
    return "\n".join(parts)


def render_page(search_results="", range_results="", query="", kind="title",
                range_mode="year", range_start="", range_end="", message=""):
    """Fill the plain HTML template with values and results from Python."""
    template = (ROOT / "index.html").read_text(encoding="utf-8")
    count = len(catalog.books)
    count_text = f"{count:,} books loaded"
    if count:
        dataset_text = (
            f"Dataset: Open Library public catalog sample ({count:,} books). "
            + ("Loaded from the local saved copy." if dataset_status["cached"] else "")
        )
    else:
        dataset_text = (
            "No catalog records loaded. The first launch needs internet access "
            "to retrieve the Open Library sample."
        )
    replacements = {
        "{{COUNT}}": html.escape(count_text),
        "{{DATASET_STATUS}}": html.escape(dataset_text),
        "{{QUERY}}": html.escape(query, quote=True),
        "{{TITLE_SELECTED}}": "selected" if kind == "title" else "",
        "{{AUTHOR_SELECTED}}": "selected" if kind == "author" else "",
        "{{YEAR_SELECTED}}": "selected" if range_mode == "year" else "",
        "{{RANGE_TITLE_SELECTED}}": "selected" if range_mode == "title" else "",
        "{{RANGE_START}}": html.escape(range_start, quote=True),
        "{{RANGE_END}}": html.escape(range_end, quote=True),
        "{{SEARCH_RESULTS}}": search_results,
        "{{RANGE_RESULTS}}": range_results,
        "{{MESSAGE}}": html.escape(message),
    }
    for marker, value in replacements.items():
        template = template.replace(marker, value)
    return template.encode("utf-8")


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        parsed = urlparse(self.path)
        query_args = parse_qs(parsed.query)
        if parsed.path not in ("/", "/index.html"):
            self.send_error(404)
            return

        search_html = ""
        range_html = ""
        search_term = query_args.get("q", [""])[0].strip()
        kind = query_args.get("kind", ["title"])[0]
        if kind not in ("title", "author"):
            kind = "title"
        range_mode = query_args.get("range_mode", ["year"])[0]
        if range_mode not in ("year", "title"):
            range_mode = "year"
        range_start = query_args.get("start", [""])[0].strip()
        range_end = query_args.get("end", [""])[0].strip()
        action = query_args.get("action", [""])[0]
        message = ""

        if action == "search":
            if search_term:
                search_html = render_books_html(catalog.search(search_term, kind))
            else:
                message = "Enter a title or author to search."
        elif action == "show_all":
            search_html = render_books_html(catalog.all_books())
        elif action == "range":
            if not range_start or not range_end:
                message = "Enter both range endpoints."
            elif range_mode == "year":
                try:
                    start_year, end_year = int(range_start), int(range_end)
                    range_html = render_books_html(catalog.year_range(start_year, end_year))
                except ValueError:
                    message = "Enter two valid publication years."
            else:
                range_html = render_books_html(catalog.title_range(range_start, range_end))

        body = render_page(
            search_results=search_html,
            range_results=range_html,
            query=search_term,
            kind=kind,
            range_mode=range_mode,
            range_start=range_start,
            range_end=range_end,
            message=message,
        )
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, fmt, *args):
        print("[server] " + fmt % args)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Digital Library Catalog")
    parser.add_argument(
        "--benchmark", action="store_true",
        help="run the Hash Table vs AVL Tree benchmark in the terminal and exit",
    )
    parser.add_argument(
        "--sizes", nargs="+", type=int,
        default=[1000, 5000, 10000, 50000, 100000],
        help="record counts for --benchmark (default: 1000 5000 10000 50000 100000)",
    )
    args = parser.parse_args()

    if args.benchmark:
        if any(size < 100 or size > 100000 for size in args.sizes):
            parser.error("benchmark sizes must be between 100 and 100000")
        run_terminal_benchmarks(args.sizes)
    else:
        load_initial_catalog()
        server = ThreadingHTTPServer(("127.0.0.1", 8000), Handler)
        print("Digital Library running at http://127.0.0.1:8000")
        print(f"Catalog records loaded: {len(catalog.books)}")
        print("Run `python3 app.py --benchmark` to compare the data structures.")
        print("Press Ctrl+C to stop.")
        try: server.serve_forever()
        except KeyboardInterrupt: print("\\nServer stopped.")
        finally: server.server_close()
