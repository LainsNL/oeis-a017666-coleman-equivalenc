module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Advertised Statements: Practical Numbers and Jaycob Coleman's OEIS A017666 Equivalence

This file defines the minimal, human-auditable statement surface using only standard Mathlib
definitions (`Nat.divisors`, `Nat.Prime`, `Nat.Coprime`, `Odd`, `Finset.sum`, `Function.Iterate`).

## Headline Results
1. `ColemanEquivalence.stewart_characterization`: Stewart's (1954) / Sierpiński's (1955)
   characterization of practical numbers (OEIS A005153) from the literal subset-sum definition.
2. `ColemanEquivalence.master_equivalence`: Master structural equivalence for any multiplicative
   arithmetic function `f` satisfying `1 ≤ f(m) ≤ σ(m)` (`m ≥ 1`).
3. `ColemanEquivalence.coleman_a017666_iff_no_odd_multiperfect`: Jaycob Coleman's OEIS A017666
   conjecture is equivalent to the non-existence of odd multiply-perfect numbers (OEIS A007691).
4. `ColemanEquivalence.coleman_four_way_equivalence`: Mutual logical equivalence among
   (i) no odd multiply-perfect numbers, (ii) Coleman's A007691 conjecture,
   (iii) Coleman's A017666 conjecture, and (iv) the iterated A017666 conjecture.
5. `ColemanEquivalence.practical_of_tau_quotient`: Unconditional positive resolution for the
   divisor-counting function `τ(n) = n.divisors.card`.
-/

namespace ColemanEquivalence

/-- A positive integer `n` is a *practical number* (OEIS A005153) if every `m ≤ n`
can be written as a sum of distinct positive divisors of `n`.
This matches `OeisA5153.A` in `google-deepmind/formal-conjectures`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m, m ≤ n → ∃ B : Finset ℕ, B ⊆ n.divisors ∧ m = ∑ d ∈ B, d

/-- Denominator of `∑_{d ∣ n} 1/d = σ(n)/n` in lowest terms (OEIS A017666).
Matches `OeisA17666.a` in `google-deepmind/formal-conjectures`. -/
def a17666 (n : ℕ) : ℕ :=
  if n = 0 then 1 else n / Nat.gcd n (∑ d ∈ n.divisors, d)

/-- **Stewart's Characterization Theorem (1954) / Sierpiński (1955)**:
A positive integer `n` is practical if and only if for every ordered coprime split `n = m * M`
with `M > 1` and every prime factor of `m` strictly smaller than every prime factor of `M`,
there exists a prime divisor `q ∣ M` with `q ≤ 1 + σ(m)`. -/
theorem stewart_characterization (n : ℕ) :
    IsPractical n ↔
      (0 < n ∧ ∀ m M : ℕ, n = m * M → Nat.Coprime m M → 1 < M →
        (∀ p q : ℕ, p.Prime → p ∣ m → q.Prime → q ∣ M → p < q) →
        ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ≤ 1 + ∑ d ∈ m.divisors, d) := by
  sorry

/-- **Master Structural Equivalence**:
For any multiplicative function `f : ℕ → ℕ` satisfying `1 ≤ f(m) ≤ σ(m)` for all `m > 0`,
`n / gcd(n, f(n))` practical implies `n` practical (for all `n > 0`) if and only if
no odd integer `m > 1` divides `f(m)`. -/
theorem master_equivalence (f : ℕ → ℕ)
    (hf_mul : ∀ m M : ℕ, 0 < m → 0 < M → Nat.Coprime m M → f (m * M) = f m * f M)
    (hf_pos : ∀ m : ℕ, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m : ℕ, 0 < m → f m ≤ ∑ d ∈ m.divisors, d) :
    (∀ n : ℕ, 0 < n → IsPractical (n / Nat.gcd n (f n)) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ f m) := by
  sorry

/-- **Jaycob Coleman's OEIS A017666 Conjecture ↔ No Odd Multiply-Perfect Numbers**:
For `a(n) = n / gcd(n, σ(n))`, the implication `IsPractical (a n) → IsPractical n` holds for
all `n > 0` if and only if no odd integer `m > 1` divides `σ(m)`. -/
theorem coleman_a017666_iff_no_odd_multiperfect :
    (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) := by
  sorry

/-- **Four-Way Equivalence for Coleman's Conjectures (OEIS A017666 & A007691)**:
Mutual equivalence of:
1. No odd multiply-perfect number `m > 1` exists;
2. Every multiply-perfect number is practical (OEIS A007691);
3. `IsPractical (a17666 n) → IsPractical n` for all `n > 0` (OEIS A017666);
4. `IsPractical (a17666^[k] n) → IsPractical n` for all `k` and `n > 0`. -/
theorem coleman_four_way_equivalence :
    ((∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) ↔
      (∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n) ↔
      (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ k n : ℕ, 0 < n → IsPractical (a17666^[k] n) → IsPractical n)) := by
  sorry

/-- **Unconditional Resolution for the Divisor-Counting Function `τ(n) = n.divisors.card`**:
For every positive integer `n`, if `n / gcd(n, τ(n))` is practical, then `n` is practical. -/
theorem practical_of_tau_quotient (n : ℕ) (hn : 0 < n) :
    IsPractical (n / Nat.gcd n n.divisors.card) → IsPractical n := by
  sorry

end ColemanEquivalence
