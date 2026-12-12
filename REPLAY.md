# Reproduce v1.0.0

Start in the root of the unpacked source archive or a clean checkout of tag `v1.0.0`. Commands use a POSIX shell. Use Python 3.11 or newer with assertions enabled. No Python packages or network access are needed for the finite checks.

## Verify the download

The release's external `SHA256SUMS` covers its named assets other than the checksum file itself. Download the assets together and run `shasum -a 256 -c SHA256SUMS` in that directory. On Linux, `sha256sum -c SHA256SUMS` also works. Inside the source archive use `SHA256SUMS.txt`. It includes the JSON manifest and all other tracked files apart from itself. The JSON manifest excludes itself and the checksum file to avoid self-reference.

## Reproduce the finite computations

```sh
python3 -B -m tools.replay --hashes --cpp
```

The optional `--cpp` uses `c++ -std=c++20 -O2`. Set `CXX` to another compiler executable if needed. Omit this flag to run only the Python checks. Each mismatch raises an error and ends the run. The [program guide](paper/README.md) shows how to solve a new instance and verify a saved certificate.

| Check | Expected result |
|---|---|
| Frozen K₅ table, text rows and JSON | Identical 243 keys and 2,148 weighted terms with denominators 6 and 12 |
| Python generation and C++ edge scan | 2,097,151 splits, minimum 4 and the exact 35 tight masks |
| Width-six regression | All 22 roots of the fixed instance, 16 small exhaustive comparisons and rejection of two unsupported quotients |
| Added solver and verifier | 36 unit tests including exact arithmetic, hierarchy recognition, DP, sampler and invalid-input checks |
| [Two implementations](evidence/width-six-comparison.json) | Exact comparison at 55 graph/root pairs on five supplied instances |
| [35-vertex comparison](evidence/sharp35-comparison.json) | All 35 roots, Euler minima 702 and 739, best tour cost 699 |
| [Sharpness records](evidence/near-bound.json) | Nine fixed values of $k$ from 4 to 100, double-scaled dual inequalities and explicit tours |

The replay compares JSON by value. Differences in pretty printing alone do not change a mathematical result. A full run also compares the C++ mask output byte for byte. The all-parameter arguments and the distinction between the two optimizations are in [the paper](paper/tsp.pdf).

## Rebuild the proofs

Install [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) for your platform. Point `TSP_LEAN_BIN_DIR` at the absolute directory containing both `lean` and `lake` for that toolchain. Check `"$TSP_LEAN_BIN_DIR/lean" --version` before proceeding.

The following prepares a fresh dependency directory. Git and the mathlib cache download need network access. If the exact pinned mathlib and its dependencies are already built, set `TSP_MATHLIB_DIR` to that checkout and skip this block.

```sh
set -eu
export PATH="$TSP_LEAN_BIN_DIR:$PATH"
export TSP_MATHLIB_DIR="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git "$TSP_MATHLIB_DIR"
test "$(git -C "$TSP_MATHLIB_DIR" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' ./*.lean ./lean/*.lean | sort -u | (cd "$TSP_MATHLIB_DIR" && xargs lake exe cache get)
```

Alternatively run `lake exe cache get` in the mathlib checkout to obtain its complete cache.

```sh
python3 -B -m tools.verify_lean
```

The script validates the compiler version, pinned mathlib commit and clean tracked dependency sources. It verifies [68 fixed input hashes](evidence/upstream.sha256), then builds 65 base and 22 extension modules in new empty output directories. The new modules use warnings as errors. The fixed base contains a known unused-variable warning in `K5Rechart.lean`. The logs in `.build/replay-*/` include 188 and 107 printed dependency reports. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Some declarations use none. This is an audit of the printed endpoints. [REVIEW.md](REVIEW.md) states the hypotheses and limits.

For the complete release replay with the two environment variables set, run

```sh
python3 -B -m tools.replay --hashes --cpp --lean
```

## Rebuild the PDF

The LaTeX file is self-contained. The release used Tectonic 0.17.0. A first build may need the TeX bundle download.

```sh
out="$(mktemp -d)"
(cd paper && SOURCE_DATE_EPOCH=1797033600 tectonic --keep-logs --outdir "$out" tsp.tex)
```

The released PDF is identified by its SHA-256. Different TeX engines, fonts or bundles can change page breaks or binary metadata. Use the published PDF when verifying the release hash.
