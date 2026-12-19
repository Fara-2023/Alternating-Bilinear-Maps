"""Check the integrity and internal consistency of the reference artifact."""
from pathlib import Path
import csv
import hashlib
import json

ROOT = Path(__file__).resolve().parent

def main():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8")
    for line in manifest.splitlines():
        expected, path = line.split("  ", 1)
        actual = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Checksum mismatch: {path}")
    reference = json.loads((ROOT / "results/results.json").read_text(encoding="utf-8"))
    for path in sorted((ROOT / "results/tables").glob("*.csv")):
        with path.open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream))
        if rows != reference[path.stem]:
            raise ValueError(f"CSV/JSON disagreement: {path.name}")
    print("Reference file checksums and CSV/JSON consistency verified.")

if __name__ == "__main__":
    main()
