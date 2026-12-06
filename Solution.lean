module

public import ColemanEquivalence

@[expose] public section

/-!
# Proved Solution

Connects every advertised theorem in `Challenge.lean` to its machine-checked proof in
`ColemanEquivalence`. Verified by `lake comparator` against `Challenge.lean` with only the
three standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace ColemanEquivalence

theorem stewart_characterization (n : ℕ) :
    IsPractical n ↔
      (0 < n ∧ ∀ m M : ℕ, n = m * M → Nat.Coprime m M → 1 < M →
        (∀ p q : ℕ, p.Prime → p ∣ m → q.Prime → q ∣ M → p < q) →
        ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ≤ 1 + ∑ d ∈ m.divisors, d) :=
  Impl.stewart_characterization n

theorem master_equivalence (f : ℕ → ℕ)
    (hf_mul : ∀ m M : ℕ, 0 < m → 0 < M → Nat.Coprime m M → f (m * M) = f m * f M)
    (hf_pos : ∀ m : ℕ, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m : ℕ, 0 < m → f m ≤ ∑ d ∈ m.divisors, d) :
    (∀ n : ℕ, 0 < n → IsPractical (n / Nat.gcd n (f n)) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ f m) :=
  Impl.master_equivalence f hf_mul hf_pos hf_le

theorem coleman_a017666_iff_no_odd_multiperfect :
    (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) :=
  Impl.coleman_a017666_iff_no_odd_multiperfect

theorem coleman_four_way_equivalence :
    ((∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) ↔
      (∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n) ↔
      (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ k n : ℕ, 0 < n → IsPractical (a17666^[k] n) → IsPractical n)) :=
  Impl.coleman_four_way_equivalence

theorem practical_of_tau_quotient (n : ℕ) (hn : 0 < n) :
    IsPractical (n / Nat.gcd n n.divisors.card) → IsPractical n :=
  Impl.practical_of_tau_quotient n hn

end ColemanEquivalence
