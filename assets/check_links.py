"""Check the experiment directory, Markdown play links and local files, offline."""
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urljoin, urlsplit, unquote
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIVE = 'https://grativy6.github.io/peer-review/'
REPO = 'https://github.com/Grativy6/peer-review/'
BLOB = REPO + 'blob/main/'
RAW = REPO + 'raw/refs/heads/main/'
problems = []
experiments = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.html')
               if '.git' not in p.parts and p != ROOT / 'index.html'}
catalogue = []
launches = {}
reading = []
anchors = {}


def report(where, detail):
    problems.append(f'{where} — {detail}')


def local(where, name):
    name = unquote(name)
    path = ROOT / name
    if not path.resolve().is_relative_to(ROOT) or not path.exists():
        report(where, 'Missing local path ' + name)
    return path


def route(where, raw, *, github=False, title=''):
    if not raw or raw.startswith(('#', 'mailto:', 'data:')):
        return
    parsed = urlsplit(urljoin(LIVE + where, raw))
    url = parsed.scheme + '://' + parsed.netloc + parsed.path
    if url.startswith(LIVE):
        name = url[len(LIVE):]
        path = local(where, name)
        if name in experiments:
            if github and not raw.startswith(LIVE):
                report(where, 'Use the full Pages URL for ' + raw)
            if parsed.fragment:
                # The sine panel reads its initial state from the URL fragment.
                if name not in anchors:
                    text = path.read_text(encoding='utf-8')
                    anchors[name] = set(re.findall(r"""\bid=["']([^"']+)["']""", text))
                if parsed.fragment not in anchors[name]:
                    report(where, 'Unknown panel ' + raw)
            launches.setdefault(where, []).append(name)
        return
    if url.startswith((BLOB, RAW)):
        name = url[len(BLOB if url.startswith(BLOB) else RAW):]
        local(where, name)
        if name.endswith('.html') and ('source' not in title.lower() or not url.startswith(BLOB)):
            report(where, 'The HTML source is not a play link: ' + raw)
    if url.startswith('https://raw.githubusercontent.com/Grativy6/peer-review/') and url.endswith('.html'):
        report(where, 'Use Pages instead of raw HTML: ' + raw)


class Directory(HTMLParser):
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        url = a.get('href') if tag in ('a', 'link') else a.get('src')
        if url:
            route('index.html', url)
        if tag == 'a' and 'play' in a.get('class', '').split():
            catalogue.append(urlsplit(url).path)
        if tag == 'a' and self.in_list:
            reading.append(url)
        if tag == 'ol' and 'reading' in a.get('class', '').split():
            self.in_list = True

    def handle_endtag(self, tag):
        if tag == 'ol':
            self.in_list = False

    in_list = False


def check():
    directory = Directory()
    directory.feed((ROOT / 'index.html').read_text(encoding='utf-8'))
    for path in ROOT.rglob('*.md'):
        if '.git' in path.parts:
            continue
        where = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding='utf-8')
        for target in re.findall(r'\[!\[[^\]]*\]\([^)]+\)\]\(([^)]+)\)', text):
            route(where, target, github=True)
        for title, address in re.findall(r'\[([^\[\]]*)\]\(([^)\s]+)\)', text):
            route(where, address, github=True, title=title)
    for item in sorted(experiments):
        if catalogue.count(item) != 1:
            report('index.html', 'Expected one primary Play link for ' + item)
        for page in {'README.md', str(Path(item).parent.as_posix() + '/README.md')}:
            if item not in launches.get(page, []):
                report(page, 'Missing live link to ' + item)
    if not experiments or set(catalogue) != experiments:
        report('index.html', 'Experiment list and Play links differ')
    index = (ROOT / 'README.md').read_text(encoding='utf-8')
    reviews = re.findall(r'^## \d+ · ', index, re.M)
    if len(set(reading)) != len(reviews) or len(reading) != len(reviews):
        report('index.html', 'Reading list does not match the number of reviews')
    if not (ROOT / '.nojekyll').exists():
        report('Pages', 'Missing .nojekyll')
    if problems:
        sys.exit('\n'.join(problems))
    count = sum(len(v) for k, v in launches.items() if k.endswith('.md'))
    print(f'OK · {len(experiments)} experiments · {len(reading)} reviews · {count} Markdown play links')


if __name__ == '__main__':
    check()
