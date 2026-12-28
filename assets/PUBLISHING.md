# Adding an experiment

[Live gallery](https://grativy6.github.io/peer-review/) · [Repository index](../README.md)

The gallery is plain HTML, CSS and a small search script. GitHub Pages serves the root of `main`. The `.nojekyll` marker preserves the existing standalone files and their case-sensitive paths.

1. Save the experiment inside its review folder. Keep the HTML self-contained if it also goes in an offline packet.
2. In Markdown, use the full Pages URL for every play link in the review, replay notes and root README. For example, [visit the front desk](https://grativy6.github.io/peer-review/universal-set/finished-math/explore.html). A relative HTML link on GitHub opens a source listing. Keep source, proof and ZIP links clearly labelled.
3. Copy an article in [the gallery source](../index.html). Keep its primary play link relative to the gallery and its review link on GitHub. Add search words, a topic and a short invitation. When adding a numbered review, update the reading list too. Check the counts in the README, page description and reading list.
4. Run `python3 -B assets/check_links.py` from the repository root with Python 3.10 or newer. This checks local routes, not the deployed server. Test the public links in a browser after deployment, including one control per new page.
5. Refresh any affected folder checksums. Published ZIPs are offline snapshots with their own contents. Verify a ZIP with the manifest inside it, and a checkout with its current manifest.
