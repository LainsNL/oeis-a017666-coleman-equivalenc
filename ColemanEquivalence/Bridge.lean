module

public import ColemanEquivalence.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Mathlib Bridge for Practical Numbers and Coleman's Equivalence

Connects the self-contained first-principles proofs in `ColemanEquivalence.Core` to the
standard Mathlib definitions (`Nat.divisors`, `Nat.Prime`, `Nat.Coprime`, `Odd`, `Finset.sum`,
`Function.Iterate`) used in `Challenge.lean` and `google-deepmind/formal-conjectures`.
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

section BridgeLemmas

private theorem isPrime_iff_prime (p : ℕ) :
    PracticalNumbersEquivalence.IsPrime p ↔ p.Prime := by
  rw [PracticalNumbersEquivalence.IsPrime, Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, hdiv⟩
    exact ⟨h2, fun m hmlt hmdvd => (hdiv m hmdvd).resolve_right (Nat.ne_of_lt hmlt)⟩
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
    rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (hdiv d hlt hd)

private theorem sumUpTo_eq_finset_sum (f : ℕ → ℕ) (k : ℕ) :
    PracticalNumbersEquivalence.sumUpTo f k = ∑ i ∈ Finset.Icc 1 k, f i := by
  induction k with
  | zero =>
    simp [PracticalNumbersEquivalence.sumUpTo]
  | succ n ih =>
    rw [PracticalNumbersEquivalence.sumUpTo, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, Nat.add_comm]

private theorem sigma_eq_sum_divisors (n : ℕ) :
    PracticalNumbersEquivalence.sigma n = ∑ d ∈ n.divisors, d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PracticalNumbersEquivalence.sigma, PracticalNumbersEquivalence.sumUpTo]
  · rw [PracticalNumbersEquivalence.sigma, sumUpTo_eq_finset_sum, ← Finset.sum_filter]
    have hset : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, Nat.ne_of_gt hn⟩
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩
    rw [hset]

private theorem tau_eq_card_divisors (n : ℕ) :
    PracticalNumbersEquivalence.tau n = n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PracticalNumbersEquivalence.tau, PracticalNumbersEquivalence.sumUpTo]
  · rw [PracticalNumbersEquivalence.tau, sumUpTo_eq_finset_sum, ← Finset.sum_filter,
      ← Finset.card_eq_sum_ones]
    have hset : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, Nat.ne_of_gt hn⟩
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩
    rw [hset]

private theorem isPractical_iff_core (n : ℕ) :
    IsPractical n ↔ PracticalNumbersEquivalence.IsPractical n := by
  constructor
  · rintro ⟨hn, hrep⟩
    refine ⟨hn, fun k hk => ?_⟩
    rcases hrep k hk with ⟨B, hBsub, rfl⟩
    refine ⟨B.toList, B.nodup_toList, ?_, ?_⟩
    · intro d hd
      have hmem : d ∈ B := Finset.mem_toList.mp hd
      exact (Nat.mem_divisors.mp (hBsub hmem)).1
    · exact Finset.sum_toList B
  · rintro ⟨hn, hrep⟩
    refine ⟨hn, fun k hk => ?_⟩
    rcases hrep k hk with ⟨S, hnd, hdvd, hsum⟩
    refine ⟨S.toFinset, ?_, ?_⟩
    · intro d hd
      have hmem : d ∈ S := List.mem_toFinset.mp hd
      exact Nat.mem_divisors.mpr ⟨hdvd d hmem, Nat.ne_of_gt hn⟩
    · rw [← hsum, List.sum_toFinset _ hnd]
      simp

private theorem a17666_eq_core (n : ℕ) :
    a17666 n = PracticalNumbersEquivalence.a17666 n := by
  unfold a17666 PracticalNumbersEquivalence.a17666 PracticalNumbersEquivalence.a_f
  rw [sigma_eq_sum_divisors]

private theorem iter_a17666_eq_core (k n : ℕ) :
    a17666^[k] n = PracticalNumbersEquivalence.iterA k n := by
  induction k generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, PracticalNumbersEquivalence.iterA, a17666_eq_core]

private theorem odd_iff_mod_two_eq_one (m : ℕ) : Odd m ↔ m % 2 = 1 :=
  Nat.odd_iff

end BridgeLemmas

namespace Impl

theorem stewart_characterization (n : ℕ) :
    IsPractical n ↔
      (0 < n ∧ ∀ m M : ℕ, n = m * M → Nat.Coprime m M → 1 < M →
        (∀ p q : ℕ, p.Prime → p ∣ m → q.Prime → q ∣ M → p < q) →
        ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ≤ 1 + ∑ d ∈ m.divisors, d) := by
  rw [isPractical_iff_core, PracticalNumbersEquivalence.stewart_characterization]
  unfold PracticalNumbersEquivalence.IsStewartPractical
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun m M hmul hcop hM hord => ?_⟩
    have hord' : ∀ p q, PracticalNumbersEquivalence.IsPrime p → p ∣ m →
        PracticalNumbersEquivalence.IsPrime q → q ∣ M → p < q :=
      fun p q hp hpm hq hqM => hord p q ((isPrime_iff_prime p).mp hp) hpm ((isPrime_iff_prime q).mp hq) hqM
    rcases h m M hmul hcop hM hord' with ⟨q, hqp, hqM, hqle⟩
    exact ⟨q, (isPrime_iff_prime q).mp hqp, hqM, by rw [← sigma_eq_sum_divisors]; exact hqle⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun m M hmul hcop hM hord => ?_⟩
    have hord' : ∀ p q, p.Prime → p ∣ m → q.Prime → q ∣ M → p < q :=
      fun p q hp hpm hq hqM => hord p q ((isPrime_iff_prime p).mpr hp) hpm ((isPrime_iff_prime q).mpr hq) hqM
    rcases h m M hmul hcop hM hord' with ⟨q, hqp, hqM, hqle⟩
    exact ⟨q, (isPrime_iff_prime q).mpr hqp, hqM, by rw [sigma_eq_sum_divisors]; exact hqle⟩

theorem master_equivalence (f : ℕ → ℕ)
    (hf_mul : ∀ m M : ℕ, 0 < m → 0 < M → Nat.Coprime m M → f (m * M) = f m * f M)
    (hf_pos : ∀ m : ℕ, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m : ℕ, 0 < m → f m ≤ ∑ d ∈ m.divisors, d) :
    (∀ n : ℕ, 0 < n → IsPractical (n / Nat.gcd n (f n)) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ f m) := by
  have hcore := PracticalNumbersEquivalence.master_equivalence f hf_mul hf_pos
    (fun m hm => by rw [sigma_eq_sum_divisors]; exact hf_le m hm)
  have hL : (∀ n : ℕ, 0 < n → IsPractical (n / Nat.gcd n (f n)) → IsPractical n) ↔
      (∀ n : ℕ, 0 < n → PracticalNumbersEquivalence.IsPractical (PracticalNumbersEquivalence.a_f f n) →
        PracticalNumbersEquivalence.IsPractical n) := by
    constructor <;> intro h n hn ha
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      simp only [PracticalNumbersEquivalence.a_f, hne, ↓reduceIte] at ha
      exact (isPractical_iff_core n).mp (h n hn ((isPractical_iff_core _).mpr ha))
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      have ha' : PracticalNumbersEquivalence.IsPractical (PracticalNumbersEquivalence.a_f f n) := by
        simp only [PracticalNumbersEquivalence.a_f, hne, ↓reduceIte]
        exact (isPractical_iff_core _).mp ha
      exact (isPractical_iff_core n).mpr (h n hn ha')
  have hR : (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ f m) ↔
      (∀ M : ℕ, 1 < M → M % 2 = 1 → ¬ M ∣ f M) := by
    constructor <;> intro h m hm hodd
    · exact h m hm ((odd_iff_mod_two_eq_one m).mpr hodd)
    · exact h m hm ((odd_iff_mod_two_eq_one m).mp hodd)
  exact hL.trans (hcore.trans hR.symm)

theorem coleman_a017666_iff_no_odd_multiperfect :
    (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) := by
  have h := master_equivalence (fun n => ∑ d ∈ n.divisors, d)
    (fun m M hm hM hcop => by
      simp only [← sigma_eq_sum_divisors]
      exact PracticalNumbersEquivalence.sigma_mul_of_coprime hm hM hcop)
    (fun m hm => by
      rw [← sigma_eq_sum_divisors]
      exact PracticalNumbersEquivalence.sigma_pos hm)
    (fun _ _ => le_rfl)
  refine Iff.trans ?_ h
  constructor <;> intro H n hn ha
  · have hne : n ≠ 0 := Nat.ne_of_gt hn
    have ha' : IsPractical (a17666 n) := by simp only [a17666, hne, ↓reduceIte]; exact ha
    exact H n hn ha'
  · have hne : n ≠ 0 := Nat.ne_of_gt hn
    simp only [a17666, hne, ↓reduceIte] at ha
    exact H n hn ha

theorem coleman_four_way_equivalence :
    ((∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) ↔
      (∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n) ↔
      (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n)) ∧
    ((∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      (∀ k n : ℕ, 0 < n → IsPractical (a17666^[k] n) → IsPractical n)) := by
  have h4 := PracticalNumbersEquivalence.coleman_four_way_equivalence
  have h1 : (∀ m : ℕ, 1 < m → Odd m → ¬ m ∣ ∑ d ∈ m.divisors, d) ↔
      PracticalNumbersEquivalence.NoOddMultiperfect := by
    unfold PracticalNumbersEquivalence.NoOddMultiperfect
    constructor <;> intro H m hm hodd
    · rw [sigma_eq_sum_divisors]; exact H m hm ((odd_iff_mod_two_eq_one m).mpr hodd)
    · rw [← sigma_eq_sum_divisors]; exact H m hm ((odd_iff_mod_two_eq_one m).mp hodd)
  have h2 : (∀ n : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, d → IsPractical n) ↔
      PracticalNumbersEquivalence.ColemanA007691 := by
    unfold PracticalNumbersEquivalence.ColemanA007691
    constructor <;> intro H n hn hdvd
    · rw [sigma_eq_sum_divisors] at hdvd
      exact (isPractical_iff_core n).mp (H n hn hdvd)
    · rw [← sigma_eq_sum_divisors] at hdvd
      exact (isPractical_iff_core n).mpr (H n hn hdvd)
  have h3 : (∀ n : ℕ, 0 < n → IsPractical (a17666 n) → IsPractical n) ↔
      PracticalNumbersEquivalence.ColemanA017666 := by
    unfold PracticalNumbersEquivalence.ColemanA017666
    constructor <;> intro H n hn ha
    · rw [← a17666_eq_core] at ha
      exact (isPractical_iff_core n).mp (H n hn ((isPractical_iff_core _).mpr ha))
    · rw [a17666_eq_core] at ha
      exact (isPractical_iff_core n).mpr (H n hn ((isPractical_iff_core _).mp ha))
  have h4' : (∀ k n : ℕ, 0 < n → IsPractical (a17666^[k] n) → IsPractical n) ↔
      PracticalNumbersEquivalence.IteratedColeman := by
    unfold PracticalNumbersEquivalence.IteratedColeman
    constructor <;> intro H k n hn ha
    · rw [← iter_a17666_eq_core] at ha
      exact (isPractical_iff_core n).mp (H k n hn ((isPractical_iff_core _).mpr ha))
    · rw [iter_a17666_eq_core] at ha
      exact (isPractical_iff_core n).mpr (H k n hn ((isPractical_iff_core _).mp ha))
  exact ⟨h1.trans (h4.1.trans h2.symm),
    h2.trans (h4.2.1.trans h3.symm),
    h3.trans (h4.2.2.trans h4'.symm)⟩

theorem practical_of_tau_quotient (n : ℕ) (hn : 0 < n) :
    IsPractical (n / Nat.gcd n n.divisors.card) → IsPractical n := by
  intro ha
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have ha' : PracticalNumbersEquivalence.IsPractical
      (PracticalNumbersEquivalence.a_f PracticalNumbersEquivalence.tau n) := by
    simp only [PracticalNumbersEquivalence.a_f, hne, ↓reduceIte, tau_eq_card_divisors]
    exact (isPractical_iff_core _).mp ha
  exact (isPractical_iff_core n).mpr (PracticalNumbersEquivalence.practical_of_tau_quotient n hn ha')

end Impl

end ColemanEquivalence
