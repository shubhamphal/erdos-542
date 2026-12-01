# Erdős Problem #542 (`1 + o(1)` Conjecture & Effective Rate) — Lean 4 Proof

Self-contained elementary two-layer Lean 4 proof (20,594 lines across 9 modules) of Erdős's 1973
open conjecture **`Erdos542.erdos_542.variants.one_add_little_o`**
([erdosproblems.com/542](https://www.erdosproblems.com/542);
[`FormalConjectures/ErdosProblems/542.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/542.lean))
together with an explicit effective $(\log \log n)^{-13/10}$ rate and a standalone 38-page LaTeX
paper.

## Main Results

For $A \subseteq \{1, \dots, n\}$ satisfying $\operatorname{lcm}(a, b) > n$ for all distinct
$a, b \in A$ (`Erdos542.IsLcmFree n A`):

- **Layer 1 (pure kernel, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`,
  verified by `lake comparator`)**:
  - `Erdos542.erdos_542_one_add_little_o_of_cert (hcert : Cert.allCertsValid = true)`
  - `Erdos542.erdos_542_effective_of_cert (hcert : Cert.allCertsValid = true)`:
    $\sum_{a \in A} 1/a \le 1 + \frac{3/2}{(\log \log n)^{13/10}}$ for all $n \ge 16$, and
    $\le 1 + \frac{1/100}{(\log \log n)^{13/10}}$ for all $n \ge \lceil \exp(1.015 \times 10^9) \rceil$.
- **Layer 2 (`Erdos542.lean`, single isolated `native_decide` on zero-import, table-free, total
  structurally-recursive exact `Nat`/`Int` checker `Erdos542.Cert.allCertsValid`, also independently
  checked in `scripts/verify_cert_exact.cpp` in ~1.4 s)**:
  - `Erdos542.erdos_542.variants.one_add_little_o`
  - `Erdos542.erdos_542_effective`

The proof avoids the Prime Number Theorem, complex $\zeta(s)$, Rosser–Schoenfeld bounds,
Schinzel–Szekeres, and stored certificate tables. (Erdős's stronger 1998 conjecture
`erdos_542.variants.only_two` remains open.)

## Repository Layout

- `Challenge.lean` — human-auditable statement of `IsLcmFree`, `Cert.allCertsValid`, and both
  Layer-1 theorems (Mathlib imports only, < 900 lines).
- `Solution.lean` — re-exports `Erdos542.Closure` (strictly standard axioms) for `lake comparator`.
- `Erdos542/{Cert,Dual,Chebyshev,Mertens,Sieve,Buchstab,BaseCert,Closure}.lean` — 8 submodules.
- `Erdos542.lean` — unconditional theorems via one isolated `native_decide`.
- `scripts/verify_cert_exact.cpp` — independent exact 128/256-bit C++ verifier for `Cert.allCertsValid`.
- `paper/erdos_542.tex`, `paper/erdos_542.pdf` — standalone 38-page AMS LaTeX paper and compiled PDF.
- `comparator.json`, `formalization.yaml`, `LICENSE` (Apache-2.0).

## Verification & Palomar Submission

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
g++ -O2 -fsanitize=address,undefined scripts/verify_cert_exact.cpp -o verify_cert && ./verify_cert && rm -f verify_cert
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
