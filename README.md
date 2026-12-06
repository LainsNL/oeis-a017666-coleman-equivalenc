# Coleman Equivalence for Practical Numbers (OEIS A017666 & A007691)

Machine-checked Lean 4 formalization of Stewart's (1954) / Sierpiński's (1955)
characterization of practical numbers (OEIS A005153), the master structural equivalence for
quotients `n / gcd(n, f(n))` of multiplicative functions `1 ≤ f ≤ σ`, the four-way equivalence
of Jaycob Coleman's OEIS A017666 and A007691 conjectures with the non-existence of odd
multiply-perfect numbers, and the unconditional positive theorem for the divisor-counting
function `τ(n) = n.divisors.card`.

## Repository map

- `Challenge.lean`: small, human-auditable statement surface using only standard Mathlib
  definitions (`Nat.divisors`, `Nat.Prime`, `Nat.Coprime`, `Odd`, `Finset.sum`,
  `Function.Iterate`).
- `Solution.lean`: proves every advertised theorem in `Challenge.lean` with only the three
  standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
- `ColemanEquivalence/Core.lean`: self-contained first-principles proof development.
- `ColemanEquivalence/Bridge.lean`: bridges `Core.lean` to standard Mathlib definitions
  matching `OeisA5153.A` and `OeisA17666.a` in `google-deepmind/formal-conjectures`.
- `comparator.json`: configuration for `lake comparator` verification.
- `formalization.yaml`: project metadata following `formalization.yaml` v0.4.
- `LICENSE`: Apache License 2.0.
- `docbuild/`: nested `doc-gen4` project.

## Main Results (`Challenge.lean`)

1. `ColemanEquivalence.stewart_characterization`: Stewart (1954) / Sierpiński (1955)
   characterization of practical numbers from the literal subset-sum definition.
2. `ColemanEquivalence.master_equivalence`: For any multiplicative `f` with
   `1 ≤ f(m) ≤ σ(m)`, `(∀ n > 0, IsPractical (n / gcd(n, f(n))) → IsPractical n)` holds iff
   no odd integer `m > 1` divides `f(m)`.
3. `ColemanEquivalence.coleman_a017666_iff_no_odd_multiperfect`: Jaycob Coleman's OEIS A017666
   conjecture is equivalent to the non-existence of odd multiply-perfect numbers.
4. `ColemanEquivalence.coleman_four_way_equivalence`: Four-way mutual equivalence among
   no odd multiply-perfect numbers, Coleman's A007691 conjecture, Coleman's A017666
   conjecture, and the iterated A017666 conjecture.
5. `ColemanEquivalence.practical_of_tau_quotient`: Unconditional positive resolution for
   `τ(n) = n.divisors.card`.

## Verification & Palomar Submission

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Registered submissions are filed through the Palomar submission form at
[https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
