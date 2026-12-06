module

@[expose] public section

/-
  PracticalNumbersEquivalence.lean
  Complete Machine-Verified Proofs in Pure Lean 4 (v4.33.1)
  Zero external dependencies, zero `sorry`, zero custom axioms.

  Main Results Formalized from First Principles:
    1. Stewart's Characterization Theorem (1954):
       From the literal subset-sum definition of practical numbers (OEIS A005153),
       we prove `IsPractical n ↔ IsStewartPractical n`.
    2. Master Structural Equivalence Theorem:
       For any multiplicative function `f : Nat → Nat` with `1 ≤ f m ≤ sigma m` (m ≥ 1),
       defining `a_f f n = n / gcd(n, f(n))`:
         (∀ n > 0, IsPractical (a_f f n) → IsPractical n) ↔
         (∀ M > 1, M % 2 = 1 → ¬ (M ∣ f M)).
    3. Canonical Factorization of Counterexamples & Four-Way Equivalence for
       Coleman's Conjectures (OEIS A017666 & OEIS A007691):
       The following four statements are mutually logically equivalent:
         (i)   No odd multiply perfect number exists (∀ odd M > 1, ¬ M ∣ sigma M).
         (ii)  Coleman's A007691 Conjecture: every multiply perfect number is practical.
         (iii) Coleman's A017666 Conjecture: IsPractical (a n) → IsPractical n.
         (iv)  Iterated Coleman Conjecture: IsPractical (a^[k] n) → IsPractical n.
       Moreover, any hypothetical counterexample `n` admits a coprime split `n = m * M`
       where `M > 1` is an odd multiply perfect number whose prime factors all exceed `1 + sigma m`.
    4. Unconditional Resolution for the Divisor-Counting Function `tau` (and sublinear
       multiplicative functions such as Euler's totient `phi`):
         ∀ n > 0, IsPractical (n / gcd(n, tau n)) → IsPractical n.
-/

namespace PracticalNumbersEquivalence

/-!
================================================================================
  SECTION 1: Basic Primality, Divisibility, and Divisor Sums (`sigma`, `tau`)
================================================================================
-/

/-- Standard primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- General sum `∑_{i=1}^k f i`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumUpTo f k + f (k + 1)

/-- Sum of positive divisors `sigma(n) = ∑_{d ∣ n} d` (0 for `n = 0`). -/
def sigma (n : Nat) : Nat :=
  sumUpTo (fun d => if d ∣ n then d else 0) n

/-- Number of positive divisors `tau(n) = ∑_{d ∣ n} 1` (0 for `n = 0`). -/
def tau (n : Nat) : Nat :=
  sumUpTo (fun d => if d ∣ n then 1 else 0) n

theorem sigma_0 : sigma 0 = 0 := rfl
theorem sigma_1 : sigma 1 = 1 := rfl
theorem sigma_6 : sigma 6 = 12 := rfl
theorem tau_1 : tau 1 = 1 := rfl
theorem tau_6 : tau 6 = 4 := rfl

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        have hfind : ∀ k, k ≤ n →
            (∃ d, 2 ≤ d ∧ d ≤ k ∧ d ∣ n ∧ d < n) ∨
            (∀ d, 2 ≤ d → d ≤ k → d ∣ n → d = n) := by
          intro k
          induction k with
          | zero => intro _; right; intro d hd; omega
          | succ j ihk =>
            intro hj
            rcases ihk (by omega) with ⟨d, hd2, hdj, hdd, hdl⟩ | hall
            · exact Or.inl ⟨d, hd2, by omega, hdd, hdl⟩
            · by_cases hdiv : (j + 1) ∣ n
              · by_cases hlt : j + 1 < n
                · by_cases h2 : 2 ≤ j + 1
                  · exact Or.inl ⟨j + 1, h2, Nat.le_refl _, hdiv, hlt⟩
                  · right; intro d hd2 hdj1 hdd
                    by_cases hde : d = j + 1
                    · omega
                    · exact hall d hd2 (by omega) hdd
                · right; intro d hd2 hdj1 hdd
                  by_cases hde : d = j + 1
                  · omega
                  · exact hall d hd2 (by omega) hdd
              · right; intro d hd2 hdj1 hdd
                by_cases hde : d = j + 1
                · subst hde; exact absurd hdd hdiv
                · exact hall d hd2 (by omega) hdd
        rcases hfind n (Nat.le_refl n) with ⟨d, hd2, _, hdd, hdl⟩ | hall
        · exact ⟨d, hdd, by omega, by omega⟩
        · exfalso; apply hp; intro d hdd
          by_cases hd0 : d = 0
          · subst hd0; rcases hdd with ⟨k, hk⟩; omega
          · by_cases hd1 : d = 1
            · exact Or.inl hd1
            · have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdd
              exact Or.inr (hall d (by omega) hdle hdd)
      rcases hex with ⟨d, hdd, hd1, hdn⟩
      have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hdd with ⟨k, hk⟩; omega
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdd
      have hlt : d < n := by omega
      rcases ih d hlt (by omega) with ⟨p, hp_prime, hpd⟩
      exact ⟨p, hp_prime, Nat.dvd_trans hpd hdd⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
        exact ha this
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ j ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem coprime_of_prime_factors_gt {M c : Nat} (hc : 0 < c)
    (hgt : ∀ q, IsPrime q → q ∣ M → c < q) : Nat.gcd M c = 1 := by
  apply Classical.byContradiction
  intro hne
  have hgpos : 0 < Nat.gcd M c := Nat.gcd_pos_of_pos_right M hc
  have hg2 : 2 ≤ Nat.gcd M c := by omega
  rcases exists_prime_dvd (Nat.gcd M c) hg2 with ⟨q, hqp, hqg⟩
  have hqM : q ∣ M := Nat.dvd_trans hqg (Nat.gcd_dvd_left M c)
  have hqc : q ∣ c := Nat.dvd_trans hqg (Nat.gcd_dvd_right M c)
  have hqle : q ≤ c := Nat.le_of_dvd hc hqc
  have hqgt : c < q := hgt q hqp hqM
  omega

/-- Coprime divisor decomposition. -/
theorem coprime_mul_dvd_iff {m M d : Nat} (hcop : Nat.gcd m M = 1) :
    d ∣ m * M ↔ (∃ a b, a ∣ m ∧ b ∣ M ∧ d = a * b) := by
  constructor
  · intro hd
    by_cases hd0 : d = 0
    · subst hd0
      rcases hd with ⟨k, hk⟩
      simp only [Nat.zero_mul] at hk
      rcases Nat.mul_eq_zero.mp hk with hm0 | hM0
      · exact ⟨0, 1, hm0 ▸ Nat.dvd_refl 0, Nat.one_dvd M, rfl⟩
      · exact ⟨1, 0, Nat.one_dvd m, hM0 ▸ Nat.dvd_refl 0, rfl⟩
    · let a := Nat.gcd d m
      let b := Nat.gcd d M
      have ham : a ∣ m := Nat.gcd_dvd_right d m
      have hbM : b ∣ M := Nat.gcd_dvd_right d M
      have had : a ∣ d := Nat.gcd_dvd_left d m
      have hbd : b ∣ d := Nat.gcd_dvd_left d M
      have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left m (by omega)
      have hab_cop : Nat.gcd a b = 1 := by
        have h1 : Nat.gcd a b ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left a b) ham
        have h2 : Nat.gcd a b ∣ M := Nat.dvd_trans (Nat.gcd_dvd_right a b) hbM
        have h3 : Nat.gcd a b ∣ Nat.gcd m M := Nat.dvd_gcd h1 h2
        rw [hcop] at h3
        exact Nat.eq_one_of_dvd_one h3
      have hab_dvd_d : a * b ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd hab_cop had hbd
      have hdm : d ∣ a * M := by
        rcases had with ⟨d1, hd1⟩
        rcases ham with ⟨m1, hm1⟩
        have hcop1 : Nat.gcd d1 m1 = 1 := by
          have hmul : a * Nat.gcd d1 m1 = Nat.gcd (a * d1) (a * m1) :=
            (Nat.gcd_mul_left a d1 m1).symm
          rw [← hd1, ← hm1] at hmul
          have : a * Nat.gcd d1 m1 = a * 1 := by rw [hmul, Nat.mul_one]
          exact Nat.eq_of_mul_eq_mul_left ha_pos this
        have hd1_dvd : d1 ∣ m1 * M := by
          have : a * d1 ∣ a * (m1 * M) := by
            rw [← hd1, ← Nat.mul_assoc, ← hm1]; exact hd
          exact (Nat.mul_dvd_mul_iff_left ha_pos).mp this
        have hd1_M : d1 ∣ M := Nat.Coprime.dvd_of_dvd_mul_left hcop1 hd1_dvd
        rcases hd1_M with ⟨r, hr⟩
        exact ⟨r, by rw [hd1, hr, Nat.mul_assoc]⟩
      have hd_dvd_ab : d ∣ a * b := by
        have h2 : d ∣ a * d := Nat.dvd_mul_left d a
        have h3 : d ∣ Nat.gcd (a * d) (a * M) := Nat.dvd_gcd h2 hdm
        rw [Nat.gcd_mul_left] at h3
        exact h3
      exact ⟨a, b, ham, hbM, Nat.dvd_antisymm hd_dvd_ab hab_dvd_d⟩
  · rintro ⟨a, b, ham, hbM, rfl⟩
    exact Nat.mul_dvd_mul ham hbM

theorem coprime_mul_dvd_unique {m M a1 b1 a2 b2 : Nat}
    (hcop : Nat.gcd m M = 1) (ha1 : a1 ∣ m) (hb1 : b1 ∣ M)
    (ha2 : a2 ∣ m) (hb2 : b2 ∣ M) (heq : a1 * b1 = a2 * b2) :
    a1 = a2 ∧ b1 = b2 := by
  have cop12 : Nat.gcd a1 b2 = 1 := by
    have h1 : Nat.gcd a1 b2 ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) ha1
    have h2 : Nat.gcd a1 b2 ∣ M := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hb2
    exact Nat.eq_one_of_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd h1 h2)
  have cop21 : Nat.gcd a2 b1 = 1 := by
    have h1 : Nat.gcd a2 b1 ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) ha2
    have h2 : Nat.gcd a2 b1 ∣ M := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hb1
    exact Nat.eq_one_of_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd h1 h2)
  have ha12 : a1 ∣ a2 := Nat.Coprime.dvd_of_dvd_mul_right cop12 ⟨b1, heq.symm⟩
  have ha21 : a2 ∣ a1 := Nat.Coprime.dvd_of_dvd_mul_right cop21 ⟨b2, heq⟩
  have ha : a1 = a2 := Nat.dvd_antisymm ha12 ha21
  have hb12 : b1 ∣ b2 := by
    have hdvd : b1 ∣ a2 * b2 := ⟨a1, by rw [← heq, Nat.mul_comm]⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm cop21) hdvd
  have hb21 : b2 ∣ b1 := by
    have hdvd : b2 ∣ a1 * b1 := ⟨a2, by rw [heq, Nat.mul_comm]⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm cop12) hdvd
  exact ⟨ha, Nat.dvd_antisymm hb12 hb21⟩

/-! Basic lemmas for `sumUpTo` -/

private theorem sumUpTo_add (f g : Nat → Nat) (k : Nat) :
    sumUpTo (fun i => f i + g i) k = sumUpTo f k + sumUpTo g k := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [sumUpTo, ih]; omega

private theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (k : Nat) :
    sumUpTo (fun i => c * f i) k = c * sumUpTo f k := by
  induction k with
  | zero => simp [sumUpTo]
  | succ j ih => simp only [sumUpTo, ih, Nat.mul_add]

private theorem sumUpTo_mul_right (f : Nat → Nat) (c k : Nat) :
    sumUpTo (fun i => f i * c) k = sumUpTo f k * c := by
  induction k with
  | zero => simp [sumUpTo]
  | succ j ih => simp only [sumUpTo, ih, Nat.add_mul]

private theorem sumUpTo_zero (f : Nat → Nat) (k : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ k → f i = 0) : sumUpTo f k = 0 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [sumUpTo]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (j + 1) (by omega) (Nat.le_refl _)]

private theorem sumUpTo_single (f : Nat → Nat) (k idx : Nat)
    (h1 : 1 ≤ idx) (h2 : idx ≤ k)
    (hzero : ∀ i, 1 ≤ i → i ≤ k → i ≠ idx → f i = 0) :
    sumUpTo f k = f idx := by
  induction k with
  | zero => omega
  | succ j ih =>
    simp only [sumUpTo]
    by_cases heq : j + 1 = idx
    · subst heq
      rw [sumUpTo_zero f j (fun i hi1 hi2 => hzero i hi1 (by omega) (by omega)), Nat.zero_add]
    · rw [ih (by omega) (fun i hi1 hi2 hne => hzero i hi1 (by omega) hne),
          hzero (j + 1) (by omega) (Nat.le_refl _) heq, Nat.add_zero]

private theorem sumUpTo_comm (F : Nat → Nat → Nat) (A B : Nat) :
    sumUpTo (fun i => sumUpTo (fun j => F i j) B) A =
    sumUpTo (fun j => sumUpTo (fun i => F i j) A) B := by
  induction A with
  | zero =>
    simp only [sumUpTo]
    symm
    exact sumUpTo_zero _ B (fun _ _ _ => rfl)
  | succ a ih =>
    simp only [sumUpTo]
    rw [ih, ← sumUpTo_add]

private theorem sumUpTo_congr (f g : Nat → Nat) (K : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ K → f i = g i) : sumUpTo f K = sumUpTo g K := by
  induction K with
  | zero => rfl
  | succ j ih =>
    simp only [sumUpTo]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (j + 1) (by omega) (Nat.le_refl _)]

private theorem sumUpTo_mono (f g : Nat → Nat) (K : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ K → f i ≤ g i) : sumUpTo f K ≤ sumUpTo g K := by
  induction K with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    simp only [sumUpTo]
    have h1 := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have h2 := h (j + 1) (by omega) (Nat.le_refl _)
    omega

private theorem sumUpTo_le_of_le (f : Nat → Nat) {k1 k2 : Nat} (h : k1 ≤ k2) :
    sumUpTo f k1 ≤ sumUpTo f k2 := by
  induction k2 with
  | zero =>
    have hk1 : k1 = 0 := by omega
    rw [hk1]; exact Nat.le_refl _
  | succ j ih =>
    by_cases heq : k1 = j + 1
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega); simp only [sumUpTo]; omega

/-- General multiplicativity of divisor-sum functions `∑_{d ∣ n} w(d)` for any
    completely multiplicative weight `w` (`w (a * b) = w a * w b`). -/
theorem divisor_sum_mul_of_coprime (w : Nat → Nat)
    (hw : ∀ a b, w (a * b) = w a * w b)
    {m M : Nat} (hm : 0 < m) (hM : 0 < M) (hcop : Nat.gcd m M = 1) :
    sumUpTo (fun d => if d ∣ m * M then w d else 0) (m * M) =
    sumUpTo (fun a => if a ∣ m then w a else 0) m *
    sumUpTo (fun b => if b ∣ M then w b else 0) M := by
  let F (d a b : Nat) : Nat := if a ∣ m ∧ b ∣ M ∧ d = a * b then w (a * b) else 0
  have hL : sumUpTo (fun d => if d ∣ m * M then w d else 0) (m * M) =
      sumUpTo (fun d => sumUpTo (fun a => sumUpTo (fun b => F d a b) M) m) (m * M) := by
    apply sumUpTo_congr
    intro d hd1 hdle
    by_cases hdiv : d ∣ m * M
    · simp only [hdiv, ↓reduceIte]
      rcases (coprime_mul_dvd_iff hcop).mp hdiv with ⟨a0, b0, ha0, hb0, rfl⟩
      have ha0_pos : 1 ≤ a0 := by cases a0 with | zero => simp at hd1 | succ _ => omega
      have hb0_pos : 1 ≤ b0 := by cases b0 with | zero => simp at hd1 | succ _ => omega
      have ha0_le : a0 ≤ m := Nat.le_of_dvd hm ha0
      have hb0_le : b0 ≤ M := Nat.le_of_dvd hM hb0
      symm
      rw [sumUpTo_single _ m a0 ha0_pos ha0_le]
      · rw [sumUpTo_single _ M b0 hb0_pos hb0_le]
        · simp [F, ha0, hb0]
        · intro b _ _ hne
          simp only [F]
          split
          · rename_i hc
            have ⟨_, hbeq⟩ := coprime_mul_dvd_unique hcop ha0 hb0 hc.1 hc.2.1 hc.2.2
            exact absurd hbeq.symm hne
          · rfl
      · intro a _ _ hne
        apply sumUpTo_zero
        intro b _ _
        simp only [F]
        split
        · rename_i hc
          have ⟨haeq, _⟩ := coprime_mul_dvd_unique hcop ha0 hb0 hc.1 hc.2.1 hc.2.2
          exact absurd haeq.symm hne
        · rfl
    · simp only [hdiv, ↓reduceIte]
      symm
      apply sumUpTo_zero
      intro a _ _
      apply sumUpTo_zero
      intro b _ _
      simp only [F]
      split
      · rename_i hc
        exact absurd (hc.2.2 ▸ Nat.mul_dvd_mul hc.1 hc.2.1) hdiv
      · rfl
  rw [hL, sumUpTo_comm]
  have hswap : sumUpTo (fun a => sumUpTo (fun d => sumUpTo (fun b => F d a b) M) (m * M)) m =
      sumUpTo (fun a => sumUpTo (fun b => sumUpTo (fun d => F d a b) (m * M)) M) m :=
    sumUpTo_congr _ _ m (fun a _ _ => sumUpTo_comm (fun d b => F d a b) (m * M) M)
  rw [hswap]
  have hinner : sumUpTo (fun a => sumUpTo (fun b => sumUpTo (fun d => F d a b) (m * M)) M) m =
      sumUpTo (fun a => (if a ∣ m then w a else 0) * sumUpTo (fun b => if b ∣ M then w b else 0) M) m := by
    apply sumUpTo_congr
    intro a ha1 hale
    rw [← sumUpTo_mul_left]
    apply sumUpTo_congr
    intro b hb1 hble
    by_cases ha : a ∣ m
    · by_cases hb : b ∣ M
      · simp only [ha, hb, ↓reduceIte]
        have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
        have hable : a * b ≤ m * M := Nat.mul_le_mul hale hble
        rw [sumUpTo_single _ (m * M) (a * b) hab1 hable]
        · simp [F, ha, hb, hw]
        · intro d _ _ hne
          simp [F, hne]
      · simp only [ha, hb, ↓reduceIte, Nat.mul_zero]
        exact sumUpTo_zero _ (m * M) (fun d _ _ => by simp [F, hb])
    · simp only [ha, ↓reduceIte, Nat.zero_mul]
      exact sumUpTo_zero _ (m * M) (fun d _ _ => by simp [F, ha])
  rw [hinner]
  exact sumUpTo_mul_right _ _ _

theorem sigma_mul_of_coprime {m M : Nat} (hm : 0 < m) (hM : 0 < M) (hcop : Nat.gcd m M = 1) :
    sigma (m * M) = sigma m * sigma M :=
  divisor_sum_mul_of_coprime (fun d => d) (fun _ _ => rfl) hm hM hcop

theorem tau_mul_of_coprime {m M : Nat} (hm : 0 < m) (hM : 0 < M) (hcop : Nat.gcd m M = 1) :
    tau (m * M) = tau m * tau M :=
  divisor_sum_mul_of_coprime (fun _ => 1) (fun _ _ => rfl) hm hM hcop

theorem sigma_mono_of_dvd {m' m : Nat} (hm : 0 < m) (hdvd : m' ∣ m) :
    sigma m' ≤ sigma m := by
  unfold sigma
  have hle : m' ≤ m := Nat.le_of_dvd hm hdvd
  have h1 : sumUpTo (fun d => if d ∣ m' then d else 0) m' ≤
      sumUpTo (fun d => if d ∣ m then d else 0) m' := by
    apply sumUpTo_mono
    intro i _ _
    by_cases h : i ∣ m'
    · have h' : i ∣ m := Nat.dvd_trans h hdvd
      simp [h, h']
    · simp [h]
  exact Nat.le_trans h1 (sumUpTo_le_of_le _ hle)

theorem sigma_pos {m : Nat} (hm : 0 < m) : 1 ≤ sigma m :=
  sigma_mono_of_dvd hm (Nat.one_dvd m)

theorem self_le_sigma {m : Nat} (hm : 0 < m) : m ≤ sigma m := by
  unfold sigma
  cases m with
  | zero => omega
  | succ j =>
    simp only [sumUpTo, Nat.dvd_refl, ↓reduceIte]
    omega

theorem tau_pos {m : Nat} (hm : 0 < m) : 1 ≤ tau m := by
  unfold tau
  have h1 : 1 ≤ sumUpTo (fun d => if d ∣ m then 1 else 0) 1 := by
    simp [sumUpTo, Nat.one_dvd]
  exact Nat.le_trans h1 (sumUpTo_le_of_le _ hm)

theorem tau_le_sigma (m : Nat) : tau m ≤ sigma m := by
  unfold tau sigma
  apply sumUpTo_mono
  intro i hi1 _
  by_cases h : i ∣ m
  · simp [h]; omega
  · simp [h]

theorem tau_lt_of_odd {M : Nat} (hM : 1 < M) (hodd : M % 2 = 1) : tau M < M := by
  unfold tau
  -- Since M ≥ 3 is odd, 2 does not divide M, so the term at i = 2 is 0 while all other terms are ≤ 1.
  have hM3 : 3 ≤ M := by omega
  have h2ndvd : ¬ (2 ∣ M) := by omega
  have hle_gen : ∀ k, 2 ≤ k → sumUpTo (fun d => if d ∣ M then 1 else 0) k < k := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 1
      · subst hj
        simp only [sumUpTo, h2ndvd, ↓reduceIte, Nat.add_zero]
        split <;> omega
      · have hj2 : 2 ≤ j := by omega
        have hlt := ih hj2
        simp only [sumUpTo]
        split <;> omega
  exact hle_gen M (by omega)

/-- Formula for `sigma(p^(j+1)) = 1 + p * sigma(p^j)` for prime `p`. -/
theorem sigma_prime_pow_succ {p : Nat} (hp : IsPrime p) (j : Nat) :
    sigma (p ^ (j + 1)) = 1 + p * sigma (p ^ j) := by
  -- Every divisor of p^(j+1) is either 1, or of the form p * d with d ∣ p^j.
  have hpos : 0 < p ^ j := by
    have : 1 ≤ p := by have := hp.1; omega
    exact Nat.pow_pos (by omega)
  have hp_pos : 0 < p := by have := hp.1; omega
  have hppow_pos : 0 < p ^ (j + 1) := Nat.pow_pos hp_pos
  -- Count via direct characterization of divisors of p^(j+1):
  -- d ∣ p^(j+1) ↔ d = 1 ∨ (p ∣ d ∧ (d / p) ∣ p^j)
  have hdvd_char : ∀ d, 1 ≤ d → (d ∣ p ^ (j + 1) ↔ d = 1 ∨ ∃ r, r ∣ p ^ j ∧ d = p * r) := by
    intro d hd1
    constructor
    · intro hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · right
        have hd2 : 2 ≤ d := by omega
        rcases exists_prime_dvd d hd2 with ⟨q, hqp, hqd⟩
        have hqpow : q ∣ p ^ (j + 1) := Nat.dvd_trans hqd hd
        have hqp_dvd : q ∣ p := prime_dvd_pow hqp hqpow
        have hqeq : q = p := by
          rcases hp.2 q hqp_dvd with hq1 | hqp'
          · have := hqp.1; omega
          · exact hqp'
        rw [hqeq] at hqd
        rcases hqd with ⟨r, hr⟩
        refine ⟨r, ?_, hr⟩
        have : p * r ∣ p * p ^ j := by
          rw [← hr, Nat.mul_comm p (p ^ j), ← Nat.pow_succ]; exact hd
        exact (Nat.mul_dvd_mul_iff_left hp_pos).mp this
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Nat.one_dvd _
      · have : p ^ (j + 1) = p * p ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]
        exact Nat.mul_dvd_mul_left p hr
  unfold sigma
  -- Split `if d ∣ p^(j+1) then d else 0` into `(if d = 1 then 1 else 0) + (if ∃ r, r ∣ p^j ∧ d = p*r then d else 0)`
  have hsplit : sumUpTo (fun d => if d ∣ p ^ (j + 1) then d else 0) (p ^ (j + 1)) =
      sumUpTo (fun d => if d = 1 then 1 else 0) (p ^ (j + 1)) +
      sumUpTo (fun d => if p ∣ d ∧ (d / p) ∣ p ^ j then d else 0) (p ^ (j + 1)) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro d hd1 _
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hnp : ¬ (p ∣ 1) := by intro h; have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
      simp [Nat.one_dvd, hnp]
    · simp only [hd_eq1, ↓reduceIte, Nat.zero_add]
      have hiff : d ∣ p ^ (j + 1) ↔ p ∣ d ∧ (d / p) ∣ p ^ j := by
        rw [hdvd_char d hd1]
        constructor
        · rintro (h | ⟨r, hr, rfl⟩)
          · exact absurd h hd_eq1
          · exact ⟨Nat.dvd_mul_right p r, by rw [Nat.mul_div_right r hp_pos]; exact hr⟩
        · rintro ⟨hpd, hdiv⟩
          right
          exact ⟨d / p, hdiv, (Nat.mul_div_cancel' hpd).symm⟩
      by_cases h : d ∣ p ^ (j + 1)
      · simp only [h, hiff.mp h, and_self, ↓reduceIte]
      · have h' : ¬ (p ∣ d ∧ d / p ∣ p ^ j) := fun hc => h (hiff.mpr hc)
        simp only [h, h', ↓reduceIte]
  rw [hsplit]
  have hterm1 : sumUpTo (fun d => if d = 1 then 1 else 0) (p ^ (j + 1)) = 1 := by
    rw [sumUpTo_single _ (p ^ (j + 1)) 1 (Nat.le_refl 1) hppow_pos]
    · simp
    · intro i _ _ hne; simp [hne]
  rw [hterm1]
  congr 1
  -- Show second sum equals `p * sumUpTo (fun r => if r ∣ p^j then r else 0) (p^j)`
  have hmul_sum : ∀ K : Nat,
      sumUpTo (fun d => if p ∣ d ∧ (d / p) ∣ p ^ j then d else 0) (p * K) =
      p * sumUpTo (fun r => if r ∣ p ^ j then r else 0) K := by
    intro K
    induction K with
    | zero => simp [sumUpTo]
    | succ k ih =>
      -- Sum from `p * k + 1` to `p * (k + 1) = p * k + p`: only `d = p * (k + 1)` is divisible by `p`.
      have hstep : ∀ t : Nat, t < p →
          sumUpTo (fun d => if p ∣ d ∧ (d / p) ∣ p ^ j then d else 0) (p * k + t) =
          sumUpTo (fun d => if p ∣ d ∧ (d / p) ∣ p ^ j then d else 0) (p * k) := by
        intro t ht
        induction t with
        | zero => simp
        | succ u ihu =>
          have hnp : ¬ (p ∣ (p * k + u + 1)) := by
            intro ⟨q, hq⟩
            have hrem : (p * k + u + 1) % p = 0 := by rw [hq]; exact Nat.mul_mod_right p q
            have hrem2 : (p * k + (u + 1)) % p = u + 1 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
            have : p * k + u + 1 = p * k + (u + 1) := by omega
            rw [this, hrem2] at hrem
            omega
          rw [Nat.add_succ]
          simp only [sumUpTo]
          have h' : ¬ (p ∣ p * k + u + 1 ∧ (p * k + u + 1) / p ∣ p ^ j) := fun h => hnp h.1
          simp only [h', ↓reduceIte, Nat.add_zero]
          exact ihu (by omega)
      have hmul_succ : p * (k + 1) = (p * k + (p - 1)) + 1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hmul_succ]
      simp only [sumUpTo]
      rw [hstep (p - 1) (by omega), ih]
      have hval : p * k + (p - 1) + 1 = p * (k + 1) := hmul_succ.symm
      rw [hval]
      have hpdvd : p ∣ p * (k + 1) := Nat.dvd_mul_right p (k + 1)
      have hdiv : p * (k + 1) / p = k + 1 := Nat.mul_div_right (k + 1) hp_pos
      rw [hdiv]
      by_cases hk1 : (k + 1) ∣ p ^ j
      · simp only [hpdvd, hk1, and_self, ↓reduceIte]
        rw [← Nat.mul_add]
      · simp only [hk1, and_false, ↓reduceIte, Nat.add_zero]
  have heq_pow : p ^ (j + 1) = p * p ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [heq_pow]
  exact hmul_sum (p ^ j)


/-!
================================================================================
  SECTION 2: Literal Definition of Practical Numbers & Stewart's Theorem (1954)
================================================================================
-/

/-- **Literal Definition of Practical Numbers (OEIS A005153)**:
    A positive integer `n` is practical iff every integer `k ≤ n` can be expressed
    as a sum of distinct positive divisors of `n`. -/
def IsPractical (n : Nat) : Prop :=
  0 < n ∧ ∀ k : Nat, k ≤ n →
    ∃ S : List Nat, S.Nodup ∧ (∀ d ∈ S, d ∣ n) ∧ S.sum = k

/-- **Stewart's Characterization Condition**:
    For every coprime ordered split `n = m * M` (`M > 1`, every prime of `m` `<` every prime of `M`),
    there exists a prime `q ∣ M` with `q ≤ 1 + sigma m`. -/
def IsStewartPractical (n : Nat) : Prop :=
  0 < n ∧
  ∀ m M : Nat, n = m * M → Nat.gcd m M = 1 → 1 < M →
    (∀ p q, IsPrime p → p ∣ m → IsPrime q → q ∣ M → p < q) →
    ∃ q, IsPrime q ∧ q ∣ M ∧ q ≤ 1 + sigma m

/-- Helper: removing one occurrence of `x` from a `Nodup` list drops its sum by `x`. -/
private theorem nodup_filter_ne_sum {x : Nat} :
    ∀ S : List Nat, S.Nodup → x ∈ S →
      S.sum = (S.filter (fun y => decide (y ≠ x))).sum + x := by
  intro S
  induction S with
  | nil => intro _ h; cases h
  | cons a t ih =>
    intro hnd hmem
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_notin, ht_nd⟩
    by_cases hax : a = x
    · subst hax
      have hfilt : t.filter (fun y => decide (y ≠ a)) = t := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro hya; subst hya; exact ha_notin hy
      have hfalse : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      rw [List.filter_cons, hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt, List.sum_cons]
      omega
    · have hx_in_t : x ∈ t := by
        cases hmem with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hne_b : decide (a ≠ x) = true := decide_eq_true hax
      rw [List.filter_cons, hne_b]
      simp only [↓reduceIte, List.sum_cons]
      have hih := ih ht_nd hx_in_t
      omega

private theorem nodup_filter (p : Nat → Bool) :
    ∀ S : List Nat, S.Nodup → (S.filter p).Nodup := by
  intro S hnd
  induction S with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 ((List.mem_filter.mp hmem).1)
    · exact ih hnd.2

/-- The sum of any duplicate-free list of positive divisors of `m` is at most `sigma m`. -/
theorem sum_nodup_divisors_le_sigma {m : Nat} (_hm : 0 < m) :
    ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ d ∈ S, d ∣ m ∧ d ≤ k) →
      S.sum ≤ sumUpTo (fun d => if d ∣ m then d else 0) k := by
  intro k
  induction k with
  | zero =>
    intro S _ hall
    have hzero : ∀ d ∈ S, d = 0 := fun d hd => by have := (hall d hd).2; omega
    have hsum0 : ∀ L : List Nat, (∀ d ∈ L, d = 0) → L.sum = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons a t iht =>
        have ha : a = 0 := hL a (List.mem_cons_self ..)
        have ht : t.sum = 0 := iht (fun d hd => hL d (List.mem_cons_of_mem _ hd))
        simp [ha, ht]
    have hsum0 := hsum0 S hzero
    rw [hsum0]; exact Nat.le_refl 0
  | succ j ih =>
    intro S hnd hall
    simp only [sumUpTo]
    by_cases hmem : (j + 1) ∈ S
    · have hdiv : (j + 1) ∣ m := (hall (j + 1) hmem).1
      simp only [hdiv, ↓reduceIte]
      rw [nodup_filter_ne_sum S hnd hmem]
      have hS' : (S.filter (fun y => decide (y ≠ j + 1))).sum ≤
          sumUpTo (fun d => if d ∣ m then d else 0) j := by
        apply ih _ (nodup_filter _ S hnd)
        intro d hd
        have hdS := (List.mem_filter.mp hd).1
        have hne : d ≠ j + 1 := by
          have := (List.mem_filter.mp hd).2
          exact of_decide_eq_true this
        have ⟨hdm, hdle⟩ := hall d hdS
        exact ⟨hdm, by omega⟩
      omega
    · have hS : S.sum ≤ sumUpTo (fun d => if d ∣ m then d else 0) j := by
        apply ih S hnd
        intro d hd
        have ⟨hdm, hdle⟩ := hall d hd
        have hne : d ≠ j + 1 := fun h => hmem (h ▸ hd)
        exact ⟨hdm, by omega⟩
      omega

/-- **Stewart's Theorem (1954), Forward Direction**: `IsPractical n → IsStewartPractical n`. -/
theorem isPractical_imp_stewart {n : Nat} (hp : IsPractical n) : IsStewartPractical n := by
  refine ⟨hp.1, ?_⟩
  intro m M hmul hcop hM hord
  apply Classical.byContradiction
  intro hno
  have hgt : ∀ q, IsPrime q → q ∣ M → 1 + sigma m < q := by
    intro q hqp hqM
    apply Classical.byContradiction
    intro hle
    exact hno ⟨q, hqp, hqM, by omega⟩
  have hm_pos : 0 < m := by
    cases m with | zero => rw [Nat.zero_mul] at hmul; have := hp.1; omega | succ _ => omega
  -- Take k = 1 + sigma m. Show k ≤ n.
  rcases exists_prime_dvd M (by omega) with ⟨q0, hq0p, hq0M⟩
  have hq0_gt : 1 + sigma m < q0 := hgt q0 hq0p hq0M
  have hq0_le_M : q0 ≤ M := Nat.le_of_dvd (by omega) hq0M
  have hk_le_n : 1 + sigma m ≤ n := by
    rw [hmul]
    have hM_le : M ≤ m * M := Nat.le_mul_of_pos_left M hm_pos
    omega
  rcases hp.2 (1 + sigma m) hk_le_n with ⟨S, hnd, hdvd, hsum⟩
  -- Every d ∈ S must divide m!
  have hall_m : ∀ d ∈ S, d ∣ m ∧ d ≤ m := by
    intro d hd
    have hdn : d ∣ m * M := hmul ▸ hdvd d hd
    rcases (coprime_mul_dvd_iff hcop).mp hdn with ⟨a, b, ham, hbM, rfl⟩
    have hb_eq1 : b = 1 := by
      apply Classical.byContradiction
      intro hbne1
      have hdle_sum : a * b ≤ S.sum := by
        -- Every element of a Nat list is ≤ its sum
        have hmem_le : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.sum := by
          intro L x hx
          induction L with
          | nil => cases hx
          | cons y ys ihl =>
            cases hx with
            | head => simp
            | tail _ hxt => have := ihl hxt; simp; omega
        exact hmem_le S (a * b) hd
      have hb0 : b ≠ 0 := by
        intro h0
        have hd0 : a * b = 0 := by rw [h0, Nat.mul_zero]
        rw [hd0] at hdn
        rcases hdn with ⟨k, hk⟩; rw [← hmul] at hk; have := hp.1; omega
      have ha0 : a ≠ 0 := by
        intro h0
        have hd0 : a * b = 0 := by rw [h0, Nat.zero_mul]
        rw [hd0] at hdn
        rcases hdn with ⟨k, hk⟩; rw [← hmul] at hk; have := hp.1; omega
      have hb2 : 2 ≤ b := by omega
      rcases exists_prime_dvd b hb2 with ⟨q, hqp, hqb⟩
      have hqM : q ∣ M := Nat.dvd_trans hqb hbM
      have hqgt : 1 + sigma m < q := hgt q hqp hqM
      have hqle_b : q ≤ b := Nat.le_of_dvd (by omega) hqb
      have hble_ab : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
      omega
    rw [hb_eq1, Nat.mul_one]
    exact ⟨ham, Nat.le_of_dvd hm_pos ham⟩
  have hle_sig : S.sum ≤ sigma m := sum_nodup_divisors_le_sigma hm_pos m S hnd hall_m
  omega

/-- Strong subset-sum property: every `k ≤ sigma n` is a sum of distinct divisors of `n`. -/
def StrongPractical (n : Nat) : Prop :=
  0 < n ∧ ∀ k : Nat, k ≤ sigma n →
    ∃ S : List Nat, S.Nodup ∧ (∀ d ∈ S, d ∣ n) ∧ S.sum = k

/-- Helper: given `n > 1`, extract its largest prime factor `p` and split `n = m * p^e`
    with `e ≥ 1`, `¬ (p ∣ m)`, and all prime factors of `m` strictly less than `p`. -/
private theorem exists_largest_prime_split :
    ∀ n : Nat, 1 < n →
      ∃ p e m : Nat, IsPrime p ∧ 1 ≤ e ∧ n = m * p ^ e ∧ ¬ (p ∣ m) ∧
        (∀ q, IsPrime q → q ∣ m → q < p) := by
  intro n hn
  -- Find the largest prime factor of n by bounded search from n down to 2
  have hmax : ∀ k, (∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ k) →
      ∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ k ∧ ∀ q, IsPrime q → q ∣ n → q ≤ k → q ≤ p := by
    intro k
    induction k with
    | zero => rintro ⟨p, hp, _, hle⟩; have := hp.1; omega
    | succ j ih =>
      intro hex
      by_cases hj : IsPrime (j + 1) ∧ (j + 1) ∣ n
      · exact ⟨j + 1, hj.1, hj.2, Nat.le_refl _, fun q _ _ hqle => hqle⟩
      · have hex' : ∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ j := by
          rcases hex with ⟨p, hp, hpn, hple⟩
          have hne : p ≠ j + 1 := fun h => hj (h ▸ ⟨hp, hpn⟩)
          exact ⟨p, hp, hpn, by omega⟩
        rcases ih hex' with ⟨p, hp, hpn, hple, hmaxj⟩
        refine ⟨p, hp, hpn, by omega, fun q hqp hqn hqle => ?_⟩
        have hne : q ≠ j + 1 := fun h => hj (h ▸ ⟨hqp, hqn⟩)
        exact hmaxj q hqp hqn (by omega)
  rcases exists_prime_dvd n (by omega) with ⟨p0, hp0, hp0n⟩
  rcases hmax n ⟨p0, hp0, hp0n, Nat.le_of_dvd (by omega) hp0n⟩ with ⟨p, hp, hpn, _, hpmax⟩
  -- Factor out the exact power of `p` dividing `n` by strong induction on `n`
  have hfactor : ∀ t : Nat, 0 < t → p ∣ t → ∃ e m, 1 ≤ e ∧ t = m * p ^ e ∧ ¬ (p ∣ m) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
      intro ht hpt
      rcases hpt with ⟨u, hu⟩
      have hu_pos : 0 < u := by cases u with | zero => simp at hu; omega | succ _ => omega
      have hu_lt : u < t := by
        have hp2 := hp.1
        have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp2
        omega
      by_cases hpu : p ∣ u
      · rcases iht u hu_lt hu_pos hpu with ⟨e, m, he, hum, hnpm⟩
        refine ⟨e + 1, m, by omega, ?_, hnpm⟩
        rw [hu, hum, Nat.pow_succ, ← Nat.mul_assoc p m (p ^ e), Nat.mul_comm p m,
            Nat.mul_assoc m p (p ^ e), Nat.mul_comm p (p ^ e)]
      · exact ⟨1, u, Nat.le_refl 1, by rw [hu, Nat.pow_one, Nat.mul_comm], hpu⟩
  rcases hfactor n (by omega) hpn with ⟨e, m, he, hnm, hnpm⟩
  refine ⟨p, e, m, hp, he, hnm, hnpm, ?_⟩
  intro q hqp hqm
  have hqn : q ∣ n := hnm ▸ Nat.dvd_trans hqm (Nat.dvd_mul_right m (p ^ e))
  have hqle : q ≤ p := hpmax q hqp hqn (Nat.le_of_dvd (by omega) hqn)
  have hqne : q ≠ p := fun h => hnpm (h ▸ hqm)
  omega

/-- Key arithmetic step of Stewart's Theorem:
    If `m` is `StrongPractical`, `p` is prime with `¬ (p ∣ m)` and `p ≤ 1 + sigma m`,
    then `m * p^e` is `StrongPractical` for every `e : Nat`. -/
private theorem strongPractical_mul_prime_pow {m p : Nat}
    (hm : StrongPractical m) (hp : IsPrime p) (hnpm : ¬ (p ∣ m)) (hple : p ≤ 1 + sigma m) :
    ∀ e : Nat, StrongPractical (m * p ^ e) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop_pow : ∀ j : Nat, Nat.gcd m (p ^ j) = 1 := by
    intro j
    apply Classical.byContradiction
    intro hne
    have hgpos : 0 < Nat.gcd m (p ^ j) := Nat.gcd_pos_of_pos_left _ hm.1
    rcases exists_prime_dvd (Nat.gcd m (p ^ j)) (by omega) with ⟨q, hqp, hqg⟩
    have hqm : q ∣ m := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqpow : q ∣ p ^ j := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqp_dvd : q ∣ p := prime_dvd_pow hqp hqpow
    rcases hp.2 q hqp_dvd with hq1 | hqp'
    · have := hqp.1; omega
    · subst hqp'; exact hnpm hqm
  intro e
  induction e with
  | zero => simpa using hm
  | succ j ih =>
    have hpos_j : 0 < m * p ^ j := Nat.mul_pos hm.1 (Nat.pow_pos hp_pos)
    have hpos_j1 : 0 < m * p ^ (j + 1) := Nat.mul_pos hm.1 (Nat.pow_pos hp_pos)
    refine ⟨hpos_j1, ?_⟩
    intro k hk
    -- Compute sigma (m * p^(j+1)) = sigma m + p * sigma (m * p^j)
    have hsig_eq : sigma (m * p ^ (j + 1)) = sigma m + p * sigma (m * p ^ j) := by
      rw [sigma_mul_of_coprime hm.1 (Nat.pow_pos hp_pos) (hcop_pow (j + 1)),
          sigma_prime_pow_succ hp j, Nat.mul_add, Nat.mul_one,
          sigma_mul_of_coprime hm.1 (Nat.pow_pos hp_pos) (hcop_pow j)]
      rw [← Nat.mul_assoc, Nat.mul_comm (sigma m) p, Nat.mul_assoc]
    rw [hsig_eq] at hk
    -- Find r ≤ sigma m and q ≤ sigma (m * p^j) such that k = r + p * q
    have hdecomp : ∃ r q : Nat, r ≤ sigma m ∧ q ≤ sigma (m * p ^ j) ∧ k = r + p * q := by
      by_cases hbig : p * sigma (m * p ^ j) ≤ k
      · exact ⟨k - p * sigma (m * p ^ j), sigma (m * p ^ j), by omega, Nat.le_refl _, by omega⟩
      · refine ⟨k % p, k / p, ?_, ?_, ?_⟩
        · have hmod : k % p < p := Nat.mod_lt k hp_pos
          omega
        · have hdiv_lt : k / p < sigma (m * p ^ j) := by
            apply Classical.byContradiction
            intro hge
            have h1 : sigma (m * p ^ j) ≤ k / p := by omega
            have h2 : p * sigma (m * p ^ j) ≤ p * (k / p) := Nat.mul_le_mul_left p h1
            have h3 : p * (k / p) ≤ k := by
              have := Nat.div_add_mod k p; omega
            omega
          omega
        · have := Nat.div_add_mod k p; omega
    rcases hdecomp with ⟨r, q, hr, hq, hk_eq⟩
    rcases hm.2 r hr with ⟨Sr, hSr_nd, hSr_dvd, hSr_sum⟩
    rcases ih.2 q hq with ⟨Sq, hSq_nd, hSq_dvd, hSq_sum⟩
    -- Scale Sq by p: every element becomes a multiple of p dividing m * p^(j+1)
    let Sq' := Sq.map (fun d => p * d)
    refine ⟨Sr ++ Sq', ?_, ?_, ?_⟩
    · -- Nodup: Sr and Sq' are each Nodup and disjoint (no element of Sr is divisible by p)
      have hSq'_nd : Sq'.Nodup := by
        have hmap_nd : ∀ L : List Nat, L.Nodup → (L.map (fun d => p * d)).Nodup := by
          intro L hL
          induction L with
          | nil => exact List.nodup_nil
          | cons a t iht =>
            rw [List.nodup_cons] at hL
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, iht hL.2⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
            have : b = a := Nat.eq_of_mul_eq_mul_left hp_pos heq
            exact hL.1 (this ▸ hb)
        exact hmap_nd Sq hSq_nd
      rw [List.nodup_append]
      refine ⟨hSr_nd, hSq'_nd, ?_⟩
      intro a ha b hb heq
      rcases List.mem_map.mp hb with ⟨d, _, rfl⟩
      have ham : a ∣ m := hSr_dvd a ha
      have hpa : p ∣ a := heq ▸ Nat.dvd_mul_right p d
      exact hnpm (Nat.dvd_trans hpa ham)
    · -- Divisibility in m * p^(j+1)
      intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact Nat.dvd_trans (hSr_dvd d h1) (Nat.dvd_mul_right m (p ^ (j + 1)))
      · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
        have hx_dvd : x ∣ m * p ^ j := hSq_dvd x hx
        have hmul_dvd : p * x ∣ p * (m * p ^ j) := Nat.mul_dvd_mul_left p hx_dvd
        have hrew : p * (m * p ^ j) = m * p ^ (j + 1) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc p m (p ^ j), Nat.mul_comm p m,
              Nat.mul_assoc m p (p ^ j), Nat.mul_comm p (p ^ j)]
        exact hrew ▸ hmul_dvd
    · -- Sum equals r + p * q = k
      have hsum_map : ∀ L : List Nat, (L.map (fun d => p * d)).sum = p * L.sum := by
        intro L
        induction L with
        | nil => simp
        | cons a t iht => simp [iht, Nat.mul_add]
      rw [List.sum_append, hSr_sum, hsum_map, hSq_sum, hk_eq]

/-- **Stewart's Theorem (1954), Converse Direction**: `IsStewartPractical n → StrongPractical n`. -/
theorem stewart_imp_strongPractical : ∀ n : Nat, IsStewartPractical n → StrongPractical n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hst
    by_cases h1 : n = 1
    · subst h1
      refine ⟨by decide, ?_⟩
      intro k hk
      have hs1 : sigma 1 = 1 := rfl
      rw [hs1] at hk
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨[], List.nodup_nil, (fun _ h => by cases h), rfl⟩
      · have hk1 : k = 1 := by omega
        subst hk1
        exact ⟨[1], by simp, fun d hd => by simp at hd; subst hd; exact Nat.dvd_refl 1, rfl⟩
    · have hn1 : 1 < n := by have := hst.1; omega
      rcases exists_largest_prime_split n hn1 with ⟨p, e, m, hp, he, hnm, hnpm, hlt⟩
      have hm_pos : 0 < m := by
        cases m with | zero => rw [Nat.zero_mul] at hnm; have := hst.1; omega | succ _ => omega
      have hpe_gt1 : 1 < p ^ e := by
        have hp2 := hp.1
        have h1e : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
        rw [Nat.pow_one] at h1e; omega
      have hcop_m_pe : Nat.gcd m (p ^ e) = 1 := by
        apply Classical.byContradiction
        intro hne
        have hgpos : 0 < Nat.gcd m (p ^ e) := Nat.gcd_pos_of_pos_left _ hm_pos
        rcases exists_prime_dvd (Nat.gcd m (p ^ e)) (by omega) with ⟨q, hqp, hqg⟩
        have hqm : q ∣ m := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hqpe : q ∣ p ^ e := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have hqp_dvd : q ∣ p := prime_dvd_pow hqp hqpe
        rcases hp.2 q hqp_dvd with hq1 | hqp'
        · have := hqp.1; omega
        · subst hqp'; exact hnpm hqm
      -- Apply Stewart condition to split n = m * p^e to get p ≤ 1 + sigma m
      have hp_le : p ≤ 1 + sigma m := by
        have hord : ∀ a b, IsPrime a → a ∣ m → IsPrime b → b ∣ p ^ e → a < b := by
          intro a b ha ham hb hbpe
          have hbp : b ∣ p := prime_dvd_pow hb hbpe
          rcases hp.2 b hbp with hb1 | hbp'
          · have := hb.1; omega
          · subst hbp'; exact hlt a ha ham
        rcases hst.2 m (p ^ e) hnm hcop_m_pe hpe_gt1 hord with ⟨q, hqp, hqpe, hqle⟩
        have hqp_dvd : q ∣ p := prime_dvd_pow hqp hqpe
        rcases hp.2 q hqp_dvd with hq1 | hqp'
        · have := hqp.1; omega
        · subst hqp'; exact hqle
      -- Show IsStewartPractical m
      have hm_stew : IsStewartPractical m := by
        refine ⟨hm_pos, ?_⟩
        intro m1 M1 hm1 hcop1 hM1 hord1
        have hn_split : n = m1 * (M1 * p ^ e) := by rw [hnm, hm1, Nat.mul_assoc]
        have hcop_m1_pe : Nat.gcd m1 (p ^ e) = 1 := by
          have h1 : Nat.gcd m1 (p ^ e) ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) ⟨M1, hm1⟩
          have h2 : Nat.gcd m1 (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right _ _
          exact Nat.eq_one_of_dvd_one (by rw [← hcop_m_pe]; exact Nat.dvd_gcd h1 h2)
        have hcop_n : Nat.gcd m1 (M1 * p ^ e) = 1 := Nat.Coprime.mul_right hcop1 hcop_m1_pe
        have hM1pe_gt1 : 1 < M1 * p ^ e := by
          have : M1 ≤ M1 * p ^ e := Nat.le_mul_of_pos_right M1 (by omega)
          omega
        have hord_n : ∀ a b, IsPrime a → a ∣ m1 → IsPrime b → b ∣ M1 * p ^ e → a < b := by
          intro a b ha ham1 hb hbprod
          rcases prime_dvd_mul hb hbprod with hbM1 | hbpe
          · exact hord1 a b ha ham1 hb hbM1
          · have hbp : b ∣ p := prime_dvd_pow hb hbpe
            rcases hp.2 b hbp with hb1 | hbp'
            · have := hb.1; omega
            · subst hbp'; exact hlt a ha (Nat.dvd_trans ham1 ⟨M1, hm1⟩)
        rcases hst.2 m1 (M1 * p ^ e) hn_split hcop_n hM1pe_gt1 hord_n with ⟨q, hqp, hqprod, hqle⟩
        rcases prime_dvd_mul hqp hqprod with hqM1 | hqpe
        · exact ⟨q, hqp, hqM1, hqle⟩
        · -- If q = p, any prime divisor r of M1 satisfies r < p = q ≤ 1 + sigma m1!
          have hqp_dvd : q ∣ p := prime_dvd_pow hqp hqpe
          rcases hp.2 q hqp_dvd with hq1 | hqp'
          · have := hqp.1; omega
          · rcases exists_prime_dvd M1 (by omega) with ⟨r, hrp, hrM1⟩
            have hrm : r ∣ m := Nat.dvd_trans hrM1 ⟨m1, by rw [Nat.mul_comm, ← hm1]⟩
            have hrlt : r < p := hlt r hrp hrm
            exact ⟨r, hrp, hrM1, by omega⟩
      have hm_lt_n : m < n := by
        rw [hnm]
        have h2le : 2 ≤ p ^ e := by omega
        have : m * 2 ≤ m * p ^ e := Nat.mul_le_mul_left m h2le
        omega
      have hm_strong : StrongPractical m := ih m hm_lt_n hm_stew
      rw [hnm]
      exact strongPractical_mul_prime_pow hm_strong hp hnpm hp_le e

/-- **Theorem 1 (Stewart's Characterization Theorem, 1954 — Complete Machine-Verified Proof)**:
    A positive integer `n` satisfies the literal subset-sum definition of practical numbers
    (OEIS A005153) if and only if it satisfies Stewart's ordered-split characterization. -/
theorem stewart_characterization (n : Nat) :
    IsPractical n ↔ IsStewartPractical n := by
  constructor
  · exact isPractical_imp_stewart
  · intro hst
    have hs := stewart_imp_strongPractical n hst
    exact ⟨hs.1, fun k hk => hs.2 k (Nat.le_trans hk (self_le_sigma hs.1))⟩


/-!
================================================================================
  SECTION 3: Master Structural Equivalence for Multiplicative Functions 1 ≤ f ≤ σ
================================================================================
-/

/-- Generalized Coleman quotient operator associated with an arithmetic function `f`:
    `a_f f n = n / gcd(n, f(n))` for `n > 0` (and `1` for `n = 0`). -/
def a_f (f : Nat → Nat) (n : Nat) : Nat :=
  if n = 0 then 1 else n / Nat.gcd n (f n)

theorem isPractical_one : IsPractical 1 :=
  (stewart_characterization 1).mpr ⟨by decide, fun m M hmul _ hM _ => by
    have hMle : M ≤ 1 := Nat.le_of_dvd (by decide) ⟨m, by rw [Nat.mul_comm]; exact hmul⟩
    omega⟩

theorem not_isPractical_of_odd {M : Nat} (hM : 1 < M) (hodd : M % 2 = 1) : ¬ IsPractical M := by
  intro hp
  have hst := (stewart_characterization M).mp hp
  have h := hst.2 1 M (by simp) (by simp) hM (fun p _ hp hpm => by
    have hp1 : p ≤ 1 := Nat.le_of_dvd (by decide) hpm
    have hp2 : 2 ≤ p := hp.1
    omega)
  rcases h with ⟨q, hqp, hqM, hqle⟩
  have hs1 : sigma 1 = 1 := rfl
  rw [hs1] at hqle
  have hq2 : q = 2 := by have := hqp.1; omega
  subst hq2
  rcases hqM with ⟨k, hk⟩
  omega

/-- Every non-practical positive integer admits a Stewart-violating ordered coprime split. -/
theorem non_practical_split {n : Nat} (hn : 0 < n) (hnp : ¬ IsPractical n) :
    ∃ m M : Nat, n = m * M ∧ Nat.gcd m M = 1 ∧ 1 < M ∧
      (∀ p q, IsPrime p → p ∣ m → IsPrime q → q ∣ M → p < q) ∧
      (∀ q, IsPrime q → q ∣ M → 1 + sigma m < q) := by
  have hnst : ¬ IsStewartPractical n := fun h => hnp ((stewart_characterization n).mpr h)
  apply Classical.byContradiction
  intro hno
  apply hnst
  refine ⟨hn, ?_⟩
  intro m M hmul hcop hM hord
  apply Classical.byContradiction
  intro hnoq
  apply hno
  refine ⟨m, M, hmul, hcop, hM, hord, ?_⟩
  intro q hqp hqM
  apply Classical.byContradiction
  intro hle
  exact hnoq ⟨q, hqp, hqM, by omega⟩

/-- **Canonical Counterexample Decomposition Lemma**:
    For any multiplicative `f` with `1 ≤ f m ≤ sigma m`, if `n > 0` is NOT practical
    yet `a_f f n` IS practical, then `n` admits a coprime split `n = m * M` where:
      - `M > 1` is odd and satisfies `M ∣ f M`,
      - every prime factor of `m` is `<` every prime factor of `M`,
      - every prime factor `q ∣ M` satisfies `q > 1 + sigma m`. -/
theorem counterexample_canonical_split (f : Nat → Nat)
    (hf_mul : ∀ m M, 0 < m → 0 < M → Nat.gcd m M = 1 → f (m * M) = f m * f M)
    (hf_pos : ∀ m, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m, 0 < m → f m ≤ sigma m)
    {n : Nat} (hn : 0 < n) (hprac_a : IsPractical (a_f f n)) (hnp : ¬ IsPractical n) :
    ∃ m M : Nat, n = m * M ∧ Nat.gcd m M = 1 ∧ 1 < M ∧ M % 2 = 1 ∧ M ∣ f M ∧
      (∀ p q, IsPrime p → p ∣ m → IsPrime q → q ∣ M → p < q) ∧
      (∀ q, IsPrime q → q ∣ M → 1 + sigma m < q) := by
  rcases non_practical_split hn hnp with ⟨m, M, hmul, hcop, hM, hord, hgt⟩
  have hm_pos : 0 < m := by
    cases m with | zero => rw [Nat.zero_mul] at hmul; omega | succ _ => omega
  have hM_odd : M % 2 = 1 := by
    apply Classical.byContradiction
    intro heven
    have h2dvd : 2 ∣ M := by omega
    have h2prime : IsPrime 2 := ⟨Nat.le_refl 2, fun d hd => by
      have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hd0 : d ≠ 0 := by intro h0; subst h0; rcases hd with ⟨k, hk⟩; omega
      omega⟩
    have h2gt := hgt 2 h2prime h2dvd
    have hsm : 1 ≤ sigma m := sigma_pos hm_pos
    omega
  have ha_dvd_n : a_f f n ∣ n := by
    have hne : n ≠ 0 := by omega
    simp only [a_f, hne, ↓reduceIte]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (f n))
  have ha_dvd_mM : a_f f n ∣ m * M := hmul ▸ ha_dvd_n
  rcases (coprime_mul_dvd_iff hcop).mp ha_dvd_mM with ⟨m', M', hm'm, hM'M, ha_eq⟩
  have hst_a : IsStewartPractical (a_f f n) := (stewart_characterization _).mp hprac_a
  have hM'_eq_one : M' = 1 := by
    apply Classical.byContradiction
    intro hne1
    have hM'pos : 0 < M' := by
      cases M' with | zero => rw [Nat.mul_zero] at ha_eq; have := hst_a.1; omega | succ _ => omega
    have hM'gt1 : 1 < M' := by omega
    have hcop' : Nat.gcd m' M' = 1 := by
      have h1 : Nat.gcd m' M' ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hm'm
      have h2 : Nat.gcd m' M' ∣ M := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hM'M
      exact Nat.eq_one_of_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd h1 h2)
    have hord' : ∀ p q, IsPrime p → p ∣ m' → IsPrime q → q ∣ M' → p < q :=
      fun p q hp hpm' hq hqM' => hord p q hp (Nat.dvd_trans hpm' hm'm) hq (Nat.dvd_trans hqM' hM'M)
    rcases hst_a.2 m' M' ha_eq hcop' hM'gt1 hord' with ⟨q, hqp, hqM', hqle⟩
    have hqM : q ∣ M := Nat.dvd_trans hqM' hM'M
    have hqgt : 1 + sigma m < q := hgt q hqp hqM
    have hsm_le : sigma m' ≤ sigma m := sigma_mono_of_dvd hm_pos hm'm
    omega
  rw [hM'_eq_one, Nat.mul_one] at ha_eq
  have hcop_aM : Nat.gcd (a_f f n) M = 1 := by
    rw [ha_eq]
    have h1 : Nat.gcd m' M ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hm'm
    have h2 : Nat.gcd m' M ∣ M := Nat.gcd_dvd_right _ _
    exact Nat.eq_one_of_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd h1 h2)
  have ha_mul_gcd : a_f f n * Nat.gcd n (f n) = n := by
    have hne : n ≠ 0 := by omega
    simp only [a_f, hne, ↓reduceIte]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left n (f n))
  have hM_dvd_mul : M ∣ a_f f n * Nat.gcd n (f n) := by
    rw [ha_mul_gcd, hmul]; exact Nat.dvd_mul_left M m
  have hM_dvd_gcd : M ∣ Nat.gcd n (f n) :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_aM) hM_dvd_mul
  have hM_dvd_fn : M ∣ f n := Nat.dvd_trans hM_dvd_gcd (Nat.gcd_dvd_right n (f n))
  rw [hmul, hf_mul m M hm_pos (by omega) hcop] at hM_dvd_fn
  have hcop_M_fm : Nat.gcd M (f m) = 1 :=
    coprime_of_prime_factors_gt (hf_pos m hm_pos) (fun q hqp hqM => by
      have h1 := hgt q hqp hqM
      have h2 := hf_le m hm_pos
      omega)
  have hM_dvd_fM : M ∣ f M := Nat.Coprime.dvd_of_dvd_mul_left hcop_M_fm hM_dvd_fn
  exact ⟨m, M, hmul, hcop, hM, hM_odd, hM_dvd_fM, hord, hgt⟩

/-- **Theorem 2 (Master Structural Equivalence)**:
    For any multiplicative arithmetic function `f` with `1 ≤ f m ≤ sigma m`:
    `(∀ n > 0, IsPractical (a_f f n) → IsPractical n) ↔ (∀ odd M > 1, ¬ M ∣ f M)`. -/
theorem master_equivalence (f : Nat → Nat)
    (hf_mul : ∀ m M, 0 < m → 0 < M → Nat.gcd m M = 1 → f (m * M) = f m * f M)
    (hf_pos : ∀ m, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m, 0 < m → f m ≤ sigma m) :
    (∀ n : Nat, 0 < n → IsPractical (a_f f n) → IsPractical n) ↔
    (∀ M : Nat, 1 < M → M % 2 = 1 → ¬ (M ∣ f M)) := by
  constructor
  · intro hcol M hM hodd hMdvd
    have haM : a_f f M = 1 := by
      have hne : M ≠ 0 := by omega
      simp only [a_f, hne, ↓reduceIte]
      rw [Nat.gcd_eq_left hMdvd]
      exact Nat.div_self (by omega)
    exact not_isPractical_of_odd hM hodd (hcol M (by omega) (haM ▸ isPractical_one))
  · intro hno_odd n hn hprac_a
    apply Classical.byContradiction
    intro hnp
    rcases counterexample_canonical_split f hf_mul hf_pos hf_le hn hprac_a hnp with
      ⟨_, M, _, _, hM, hM_odd, hMdvd, _, _⟩
    exact hno_odd M hM hM_odd hMdvd


/-!
================================================================================
  SECTION 4: Four-Way Equivalence for Coleman's Conjectures (A017666 & A007691)
================================================================================
-/

/-- Standard OEIS A017666 sequence `a(n) = n / gcd(n, sigma(n))`. -/
def a17666 (n : Nat) : Nat := a_f sigma n

/-- `k`-fold iteration of `a17666`. -/
def iterA : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => a17666 (iterA k n)

theorem a17666_pos {n : Nat} (hn : 0 < n) : 0 < a17666 n := by
  have hne : n ≠ 0 := by omega
  simp only [a17666, a_f, hne, ↓reduceIte]
  have hgle : Nat.gcd n (sigma n) ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n (sigma n))
  have hgpos : 0 < Nat.gcd n (sigma n) := Nat.gcd_pos_of_pos_left _ hn
  exact Nat.div_pos hgle hgpos

theorem iterA_pos (k : Nat) {n : Nat} (hn : 0 < n) : 0 < iterA k n := by
  induction k with
  | zero => exact hn
  | succ j ih => exact a17666_pos ih

/-- Statement (1): No odd multiply perfect number `M > 1` exists. -/
def NoOddMultiperfect : Prop :=
  ∀ M : Nat, 1 < M → M % 2 = 1 → ¬ (M ∣ sigma M)

/-- Statement (2): Coleman's OEIS A007691 Conjecture — every multiply perfect number is practical. -/
def ColemanA007691 : Prop :=
  ∀ n : Nat, 0 < n → n ∣ sigma n → IsPractical n

/-- Statement (3): Coleman's OEIS A017666 Conjecture — `a(n)` practical implies `n` practical. -/
def ColemanA017666 : Prop :=
  ∀ n : Nat, 0 < n → IsPractical (a17666 n) → IsPractical n

/-- Statement (4): Iterated Coleman Conjecture — `a^[k](n)` practical implies `n` practical. -/
def IteratedColeman : Prop :=
  ∀ k n : Nat, 0 < n → IsPractical (iterA k n) → IsPractical n

/-- **Theorem 3 (Four-Way Equivalence Theorem for Coleman's Conjectures)**:
    `NoOddMultiperfect ↔ ColemanA007691 ↔ ColemanA017666 ↔ IteratedColeman`. -/
theorem coleman_four_way_equivalence :
    (NoOddMultiperfect ↔ ColemanA007691) ∧
    (ColemanA007691 ↔ ColemanA017666) ∧
    (ColemanA017666 ↔ IteratedColeman) := by
  have h3_1 : ColemanA017666 ↔ NoOddMultiperfect :=
    master_equivalence sigma (fun _ _ hm hM hc => sigma_mul_of_coprime hm hM hc)
      (fun _ hm => sigma_pos hm) (fun _ _ => Nat.le_refl _)
  have h3_2 : ColemanA017666 → ColemanA007691 := by
    intro h3 n hn hndvd
    have ha1 : a17666 n = 1 := by
      have hne : n ≠ 0 := by omega
      simp only [a17666, a_f, hne, ↓reduceIte]
      rw [Nat.gcd_eq_left hndvd]
      exact Nat.div_self hn
    exact h3 n hn (ha1 ▸ isPractical_one)
  have h2_1 : ColemanA007691 → NoOddMultiperfect := by
    intro h2 M hM hodd hMdvd
    exact not_isPractical_of_odd hM hodd (h2 M (by omega) hMdvd)
  have h3_4 : ColemanA017666 ↔ IteratedColeman := by
    constructor
    · intro h3 k
      induction k with
      | zero => intro n _ hp; exact hp
      | succ j ih =>
        intro n hn hp
        have hpos_j : 0 < iterA j n := iterA_pos j hn
        have hp_j : IsPractical (iterA j n) := h3 (iterA j n) hpos_j hp
        exact ih n hn hp_j
    · intro h4 n hn hp
      exact h4 1 n hn hp
  refine ⟨⟨fun h1 => h3_2 (h3_1.mpr h1), h2_1⟩, ⟨fun h2 => h3_1.mpr (h2_1 h2), h3_2⟩, h3_4⟩


/-!
================================================================================
  SECTION 5: Unconditional Positive Theorems (`tau` and Sublinear Multiplicative `f`)
================================================================================
-/

/-- **Theorem 4A (Unconditional Theorem for `tau = sigma_0`)**:
    For every positive integer `n`, if `n / gcd(n, tau(n))` is practical,
    then `n` is practical. -/
theorem practical_of_tau_quotient (n : Nat) (hn : 0 < n) :
    IsPractical (a_f tau n) → IsPractical n := by
  have heq := master_equivalence tau
    (fun _ _ hm hM hc => tau_mul_of_coprime hm hM hc)
    (fun _ hm => tau_pos hm)
    (fun m _ => tau_le_sigma m)
  apply heq.mpr _ n hn
  intro M hM hodd hMdvd
  have hlt : tau M < M := tau_lt_of_odd hM hodd
  have hpos : 0 < tau M := tau_pos (by omega)
  have hle : M ≤ tau M := Nat.le_of_dvd hpos hMdvd
  omega

/-- **Theorem 4B (Unconditional Theorem for Any Strictly Sublinear Multiplicative `f`,
    including Euler's Totient `phi`)**:
    If `f` is multiplicative with `1 ≤ f m ≤ sigma m` for all `m ≥ 1` and `f M < M`
    for all odd `M > 1` (e.g., `f = φ`), then `IsPractical (a_f f n) → IsPractical n`
    holds unconditionally for all `n > 0`. -/
theorem practical_of_sublinear_multiplicative (f : Nat → Nat)
    (hf_mul : ∀ m M, 0 < m → 0 < M → Nat.gcd m M = 1 → f (m * M) = f m * f M)
    (hf_pos : ∀ m, 0 < m → 1 ≤ f m)
    (hf_le : ∀ m, 0 < m → f m ≤ sigma m)
    (hf_lt : ∀ M, 1 < M → M % 2 = 1 → f M < M)
    (n : Nat) (hn : 0 < n) :
    IsPractical (a_f f n) → IsPractical n := by
  have heq := master_equivalence f hf_mul hf_pos hf_le
  apply heq.mpr _ n hn
  intro M hM hodd hMdvd
  have hlt : f M < M := hf_lt M hM hodd
  have hpos : 0 < f M := hf_pos M (by omega)
  have hle : M ≤ f M := Nat.le_of_dvd hpos hMdvd
  omega

end PracticalNumbersEquivalence
