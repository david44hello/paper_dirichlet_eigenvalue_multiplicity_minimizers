-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Quantitative Campanato scale iterations and parameter choice for Section 5.3.
module
public import Multiplicity.Defs.Domain
@[expose] public noncomputable section
namespace Multiplicity

/-!
# Quantitative Campanato Iteration (Section 5.3)

This module proves the quantitative dyadic/geometric scale iterations and parameter-selection
lemmas used in the Section 5.3 regularity bootstrap (partial hodograph `C^{1, 1/2}` estimate
at exponent `β = 1` and periodic strip `C^{1, 1/4}` estimate at exponent `β = 1/2`).

Assume `R > 0`, `0 < θ < 1`, `0 < q`, `θ ^ 2 ≤ q`, `K ≥ 0` and `E R ≥ 0`. Suppose that
`E (θ * r) ≤ (q / 2) * E r + K * (r / R) ^ 2` for every `0 < r ≤ R`. For each `n : ℕ`,
`E (θ ^ (n + 1) * R) ≤ (q / 2 * E R + 2 * K) * q ^ n` and
`E (θ ^ n * R) ≤ (E R + 2 * K / q) * q ^ n`. With forcing `q * K * (r / R) ^ 2` instead,
the latter bound becomes `(E R + 2 * K) * q ^ n`.
For the original recurrence, assume also `q = θ ^ β` with `0 < β ≤ 2`, `B ≥ 1` and the coarse
comparison `E r ≤ B * E t` for `0 < θ * t ≤ r ≤ t ≤ R`. Then for every `0 < r ≤ R`,
`E r ≤ B * (E R + 2 * K) / q * (r / R) ^ β`.
-/

/-- Helper: `((θ ^ n * R) / R) ^ γ = (θ ^ γ) ^ n` for `0 < θ` and `0 < R`. -/
private lemma rpow_pow_mul_div {R θ γ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (n : ℕ) :
    ((θ ^ n * R) / R) ^ γ = (θ ^ γ) ^ n := by
  rw [mul_div_cancel_right₀ _ hR.ne']
  rw [← Real.rpow_natCast θ n, ← Real.rpow_mul hθ.le, mul_comm, Real.rpow_mul hθ.le,
    Real.rpow_natCast]

/-- Sharp `(n + 1)`-step discrete scale iteration for general forcing exponent `γ` with
`θ ^ γ ≤ q`. -/
theorem campanato_iter_succ_rpow
    {E : ℝ → ℝ} {K R θ q γ : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ γ ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ γ)
    (n : ℕ) :
    E (θ ^ (n + 1) * R) ≤ (q / 2 * E R + 2 * K) * q ^ n := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, mul_one]
    have hstep := h R hR le_rfl
    rw [div_self hR.ne', Real.one_rpow, mul_one] at hstep
    linarith
  | succ n ih =>
    have hθn_pos : 0 < θ ^ (n + 1) := pow_pos hθ₀ (n + 1)
    have hθn_le : θ ^ (n + 1) ≤ 1 := pow_le_one₀ hθ₀.le hθ₁.le
    have hr_pos : 0 < θ ^ (n + 1) * R := mul_pos hθn_pos hR
    have hr_le : θ ^ (n + 1) * R ≤ R := by nlinarith
    have hstep := h (θ ^ (n + 1) * R) hr_pos hr_le
    have hmul : θ * (θ ^ (n + 1) * R) = θ ^ (n + 2) * R := by ring
    rw [hmul, rpow_pow_mul_div hR hθ₀ (n + 1)] at hstep
    have hθγ_nonneg : 0 ≤ θ ^ γ := (Real.rpow_pos_of_pos hθ₀ γ).le
    have hpow_le : (θ ^ γ) ^ (n + 1) ≤ q ^ (n + 1) :=
      pow_le_pow_left₀ hθγ_nonneg hθq (n + 1)
    have hK_term : K * (θ ^ γ) ^ (n + 1) ≤ K * q ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hpow_le hK
    have hq_term : q / 2 * E (θ ^ (n + 1) * R) ≤ q / 2 * ((q / 2 * E R + 2 * K) * q ^ n) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hqn_pos : 0 ≤ q ^ (n + 1) := (pow_pos hq₀ (n + 1)).le
    have hER_term : (q / 4 * E R + 2 * K) * q ^ (n + 1) ≤ (q / 2 * E R + 2 * K) * q ^ (n + 1) := by
      apply mul_le_mul_of_nonneg_right _ hqn_pos
      nlinarith
    calc
      E (θ ^ (n + 2) * R)
          ≤ q / 2 * ((q / 2 * E R + 2 * K) * q ^ n) + K * q ^ (n + 1) := by linarith
      _ = (q / 4 * E R + 2 * K) * q ^ (n + 1) := by ring
      _ ≤ (q / 2 * E R + 2 * K) * q ^ (n + 1) := hER_term

/-- Uniform `n`-step discrete scale iteration for general forcing exponent `γ` with `θ ^ γ ≤ q`. -/
theorem campanato_iter_rpow
    {E : ℝ → ℝ} {K R θ q γ : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ γ ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ γ)
    (n : ℕ) :
    E (θ ^ n * R) ≤ (E R + 2 * K / q) * q ^ n := by
  cases n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    have hKq : 0 ≤ 2 * K / q := div_nonneg (by linarith) hq₀.le
    linarith
  | succ n =>
    have hsucc := campanato_iter_succ_rpow hK hR hθ₀ hθ₁ hq₀ hθq hER h n
    have hqn_nonneg : 0 ≤ q ^ n := (pow_pos hq₀ n).le
    have hrew : (E R + 2 * K / q) * q ^ (n + 1) = (q * E R + 2 * K) * q ^ n := by
      rw [pow_succ']
      field_simp [hq₀.ne']
    rw [hrew]
    refine hsucc.trans ?_
    apply mul_le_mul_of_nonneg_right _ hqn_nonneg
    nlinarith

/-- Sharp `(n + 1)`-step discrete scale iteration for quadratic forcing `(r / R) ^ 2` with
`θ ^ 2 ≤ q`, implying `E (θ ^ (n + 1) * R) ≤ (E R + 2 * K) * q ^ n` when `q ≤ 2`. -/
theorem campanato_iter_succ_sq
    {E : ℝ → ℝ} {K R θ q : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ 2 ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ 2)
    (n : ℕ) :
    E (θ ^ (n + 1) * R) ≤ (q / 2 * E R + 2 * K) * q ^ n := by
  apply campanato_iter_succ_rpow (γ := 2) hK hR hθ₀ hθ₁ hq₀ _ hER
  · intro r hr₀ hrR
    rw [Real.rpow_two]
    exact h r hr₀ hrR
  · rw [Real.rpow_two]
    exact hθq

/-- Uniform `n`-step discrete scale iteration for quadratic forcing `(r / R) ^ 2` with
`θ ^ 2 ≤ q`. -/
theorem campanato_iter_sq
    {E : ℝ → ℝ} {K R θ q : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ 2 ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ 2)
    (n : ℕ) :
    E (θ ^ n * R) ≤ (E R + 2 * K / q) * q ^ n := by
  apply campanato_iter_rpow (γ := 2) hK hR hθ₀ hθ₁ hq₀ _ hER
  · intro r hr₀ hrR
    rw [Real.rpow_two]
    exact h r hr₀ hrR
  · rw [Real.rpow_two]
    exact hθq

/-- Discrete scale iteration when the general-exponent forcing carries a factor of `q`:
`E (θ * r) ≤ (q / 2) * E r + q * K * (r / R) ^ γ` gives `E (θ ^ n * R) ≤ (E R + 2 * K) * q ^ n`. -/
theorem campanato_iter_rpow_scaled
    {E : ℝ → ℝ} {K R θ q γ : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ γ ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + q * K * (r / R) ^ γ)
    (n : ℕ) :
    E (θ ^ n * R) ≤ (E R + 2 * K) * q ^ n := by
  have hiter := campanato_iter_rpow (mul_nonneg hq₀.le hK) hR hθ₀ hθ₁ hq₀ hθq hER h n
  have hsimp : 2 * (q * K) / q = 2 * K := by
    field_simp [hq₀.ne']
  rwa [hsimp] at hiter

/-- Discrete scale iteration when the quadratic forcing carries a factor of `q`:
`E (θ * r) ≤ (q / 2) * E r + q * K * (r / R) ^ 2` gives `E (θ ^ n * R) ≤ (E R + 2 * K) * q ^ n`. -/
theorem campanato_iter_sq_scaled
    {E : ℝ → ℝ} {K R θ q : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq₀ : 0 < q) (hθq : θ ^ 2 ≤ q) (hER : 0 ≤ E R)
    (h : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + q * K * (r / R) ^ 2)
    (n : ℕ) :
    E (θ ^ n * R) ≤ (E R + 2 * K) * q ^ n := by
  have hiter := campanato_iter_sq (mul_nonneg hq₀.le hK) hR hθ₀ hθ₁ hq₀ hθq hER h n
  have hsimp : 2 * (q * K) / q = 2 * K := by
    field_simp [hq₀.ne']
  rwa [hsimp] at hiter

/-- Master continuous-scale Campanato decay lemma for forcing exponent `γ` and target exponent `β`
with `0 < β ≤ γ` and `q = θ ^ β`, assuming coarse comparison `E r ≤ B * E t` for
`θ * t ≤ r ≤ t ≤ R`. -/
theorem campanato_decay_of_rpow_le
    {E : ℝ → ℝ} {K R θ q B β γ : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hβ₀ : 0 < β) (hβγ : β ≤ γ) (hq : q = θ ^ β)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ γ)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / q * (r / R) ^ β := by
  have hq₀ : 0 < q := hq ▸ Real.rpow_pos_of_pos hθ₀ β
  have hB₀ : 0 ≤ B := by linarith
  have hC_nonneg : 0 ≤ B * (E R + 2 * K) := mul_nonneg hB₀ (by linarith)
  have htop : ∀ s : ℝ, θ * R ≤ s → s ≤ R → E s ≤ B * (E R + 2 * K) / q * (s / R) ^ β := by
    intro s hθs hsR
    have hs₀ : 0 < s := lt_of_lt_of_le (mul_pos hθ₀ hR) hθs
    have hEs : E s ≤ B * E R := hcoarse s R hs₀ hθs hsR le_rfl
    have hEs' : B * E R ≤ B * (E R + 2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) hB₀
    have hθ_le : θ ≤ s / R := (le_div_iff₀ hR).mpr hθs
    have hq_le : q ≤ (s / R) ^ β := by
      rw [hq]
      exact Real.rpow_le_rpow hθ₀.le hθ_le hβ₀.le
    have hratio : 1 ≤ (s / R) ^ β / q := (one_le_div hq₀).mpr hq_le
    calc
      E s ≤ B * (E R + 2 * K) := hEs.trans hEs'
      _ = B * (E R + 2 * K) * 1 := (mul_one _).symm
      _ ≤ B * (E R + 2 * K) * ((s / R) ^ β / q) :=
        mul_le_mul_of_nonneg_left hratio hC_nonneg
      _ = B * (E R + 2 * K) / q * (s / R) ^ β := by ring
  have hslab : ∀ n : ℕ, ∀ s : ℝ, θ ^ (n + 1) * R ≤ s → s ≤ R →
      E s ≤ B * (E R + 2 * K) / q * (s / R) ^ β := by
    intro n
    induction n with
    | zero =>
      intro s hθs hsR
      rw [pow_one] at hθs
      exact htop s hθs hsR
    | succ n ih =>
      intro s hθs hsR
      by_cases hhi : θ * R ≤ s
      · exact htop s hhi hsR
      · have hhi' : s ≤ θ * R := le_of_not_ge hhi
        set u := s / θ
        have hsu : θ * u = s := mul_div_cancel₀ s hθ₀.ne'
        have hu_low : θ ^ (n + 1) * R ≤ u := by
          have h1 : θ * (θ ^ (n + 1) * R) ≤ θ * u := by
            have heq : θ * (θ ^ (n + 1) * R) = θ ^ (n + 2) * R := by ring
            linarith
          exact le_of_mul_le_mul_left h1 hθ₀
        have huR : u ≤ R := (div_le_iff₀ hθ₀).mpr (by linarith)
        have hu₀ : 0 < u := lt_of_lt_of_le (mul_pos (pow_pos hθ₀ (n + 1)) hR) hu_low
        have hstep := hrec u hu₀ huR
        rw [hsu] at hstep
        have hEu := ih u hu_low huR
        have hqEu : q / 2 * E u ≤ B * (E R + 2 * K) / 2 * (u / R) ^ β := by
          have hmul := mul_le_mul_of_nonneg_left hEu (show (0 : ℝ) ≤ q / 2 by linarith)
          have hsimp : q / 2 * (B * (E R + 2 * K) / q * (u / R) ^ β) =
              B * (E R + 2 * K) / 2 * (u / R) ^ β := by
            field_simp [hq₀.ne']
          rwa [hsimp] at hmul
        have hu_div_pos : 0 < u / R := div_pos hu₀ hR
        have hu_div_le : u / R ≤ 1 := (div_le_one hR).mpr huR
        have hrpow_le : (u / R) ^ γ ≤ (u / R) ^ β :=
          Real.rpow_le_rpow_of_exponent_ge hu_div_pos hu_div_le hβγ
        have hK_coeff : K ≤ B * (E R + 2 * K) / 2 := by nlinarith
        have hKu_pos : 0 ≤ (u / R) ^ β := (Real.rpow_pos_of_pos hu_div_pos β).le
        have hK_term : K * (u / R) ^ γ ≤ B * (E R + 2 * K) / 2 * (u / R) ^ β := by
          calc
            K * (u / R) ^ γ ≤ K * (u / R) ^ β :=
              mul_le_mul_of_nonneg_left hrpow_le hK
            _ ≤ B * (E R + 2 * K) / 2 * (u / R) ^ β :=
              mul_le_mul_of_nonneg_right hK_coeff hKu_pos
        have hu_rew : (u / R) ^ β = (s / R) ^ β / q := by
          have hdiv : u / R = (s / R) / θ := by
            dsimp [u]
            ring
          rw [hdiv, Real.div_rpow (div_nonneg (lt_of_lt_of_le (mul_pos hθ₀ hu₀) (by linarith)).le hR.le) hθ₀.le, ← hq]
        calc
          E s ≤ q / 2 * E u + K * (u / R) ^ γ := hstep
          _ ≤ B * (E R + 2 * K) / 2 * (u / R) ^ β + B * (E R + 2 * K) / 2 * (u / R) ^ β :=
            add_le_add hqEu hK_term
          _ = B * (E R + 2 * K) * (u / R) ^ β := by ring
          _ = B * (E R + 2 * K) / q * (s / R) ^ β := by
            rw [hu_rew]
            ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ hR) hθ₁
  have hθn1 : θ ^ (n + 1) ≤ θ ^ n :=
    pow_le_pow_of_le_one hθ₀.le hθ₁.le (Nat.le_succ n)
  have hlow : θ ^ (n + 1) * R ≤ r :=
    (le_div_iff₀ hR).mp (hθn1.trans hn.le)
  exact hslab n r hlow hrR

/-- Continuous-scale Campanato decay for quadratic forcing `(r / R) ^ 2` with `0 < β ≤ 2` and
`q = θ ^ β`, assuming coarse comparison `E r ≤ B * E t` when `θ * t ≤ r ≤ t ≤ R`. -/
theorem campanato_decay_of_sq
    {E : ℝ → ℝ} {K R θ q B β : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (hq : q = θ ^ β)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ 2)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / q * (r / R) ^ β := by
  refine campanato_decay_of_rpow_le (γ := 2) hK hR hθ₀ hθ₁ hβ₀ hβ₂ hq hER hB ?_ hcoarse hr₀ hrR
  intro s hs₀ hsR
  rw [Real.rpow_two]
  exact hrec s hs₀ hsR

/-- Variant of `campanato_decay_of_sq` with `q = θ ^ β` substituted directly in the statement, so
every implicit parameter appears in the conclusion. -/
theorem campanato_decay_of_sq'
    {E : ℝ → ℝ} {K R θ B β : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ θ ^ β / 2 * E r + K * (r / R) ^ 2)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / θ ^ β * (r / R) ^ β :=
  campanato_decay_of_sq hK hR hθ₀ hθ₁ hβ₀ hβ₂ rfl hER hB hrec hcoarse hr₀ hrR

/-- Continuous-scale Campanato decay for homogeneous forcing `(r / R) ^ β` at exponent `β > 0`
with `q = θ ^ β` (as used for the periodic strip), assuming coarse comparison. -/
theorem campanato_decay_of_rpow
    {E : ℝ → ℝ} {K R θ q B β : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hβ₀ : 0 < β) (hq : q = θ ^ β)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ q / 2 * E r + K * (r / R) ^ β)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / q * (r / R) ^ β :=
  campanato_decay_of_rpow_le hK hR hθ₀ hθ₁ hβ₀ le_rfl hq hER hB hrec hcoarse hr₀ hrR

/-- Variant of `campanato_decay_of_rpow` with `q = θ ^ β` substituted directly in the statement, so
every implicit parameter appears in the conclusion. -/
theorem campanato_decay_of_rpow'
    {E : ℝ → ℝ} {K R θ B β : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hβ₀ : 0 < β)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ θ ^ β / 2 * E r + K * (r / R) ^ β)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / θ ^ β * (r / R) ^ β :=
  campanato_decay_of_rpow hK hR hθ₀ hθ₁ hβ₀ rfl hER hB hrec hcoarse hr₀ hrR

/-- Concrete corollary for `β = 1` (hodograph `C^{1, 1/2}` estimate) in normalized form
`E (θ * r) ≤ (θ / 2) * E r + K * (r / R) ^ 2`. -/
theorem campanato_hodograph_norm
    {E : ℝ → ℝ} {K R θ B : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R → E (θ * r) ≤ θ / 2 * E r + K * (r / R) ^ 2)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / θ * (r / R) := by
  have h := campanato_decay_of_sq (q := θ) (β := 1) hK hR hθ₀ hθ₁ zero_lt_one (by norm_num)
    (Real.rpow_one θ).symm hER hB hrec hcoarse hr₀ hrR
  rwa [Real.rpow_one] at h

/-- Concrete corollary for `β = 1` (Section 5.3 hodograph `C^{1, 1/2}` estimate) directly under
the unnormalized recursive bound
`E (θ * r) ≤ C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) * E r + K₀ * r ^ 2` with
`C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) ≤ θ / 2`. -/
theorem campanato_hodograph
    {E : ℝ → ℝ} {C K₀ R θ ε B : ℝ} {d : ℕ}
    (hK₀ : 0 ≤ K₀) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hcoeff : C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) ≤ θ / 2)
    (hE_nonneg : ∀ r : ℝ, 0 < r → r ≤ R → 0 ≤ E r) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R →
      E (θ * r) ≤ C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) * E r + K₀ * r ^ 2)
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * (K₀ * R ^ 2)) / θ * (r / R) := by
  refine campanato_hodograph_norm (mul_nonneg hK₀ (sq_nonneg R)) hR hθ₀ hθ₁
    (hE_nonneg R hR le_rfl) hB ?_ hcoarse hr₀ hrR
  intro s hs₀ hsR
  have h1 := hrec s hs₀ hsR
  have h2 : C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) * E s ≤ θ / 2 * E s :=
    mul_le_mul_of_nonneg_right hcoeff (hE_nonneg s hs₀ hsR)
  have h3 : K₀ * s ^ 2 = K₀ * R ^ 2 * (s / R) ^ 2 := by
    field_simp [hR.ne']
  linarith

/-- Concrete corollary for `β = 1/2` (periodic strip `C^{1, 1/4}` estimate, `α = 1/4`) in
normalized form `E (θ * r) ≤ (θ ^ (1 / 2 : ℝ) / 2) * E r + K * (r / R) ^ (1 / 2 : ℝ)`. -/
theorem campanato_strip_norm
    {E : ℝ → ℝ} {K R θ B : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hER : 0 ≤ E R) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R →
      E (θ * r) ≤ θ ^ (1 / 2 : ℝ) / 2 * E r + K * (r / R) ^ (1 / 2 : ℝ))
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * K) / θ ^ (1 / 2 : ℝ) * (r / R) ^ (1 / 2 : ℝ) :=
  campanato_decay_of_rpow hK hR hθ₀ hθ₁ (by norm_num) rfl hER hB hrec hcoarse hr₀ hrR

/-- Concrete corollary for `β = 1/2` (Section 5.3 periodic strip `C^{1, 1/4}` estimate, `α = 1/4`)
directly under the unnormalized recursive bound
`E (θ * r) ≤ C * θ ^ 2 * E r + K₀ * r ^ (1 / 2 : ℝ)` with `C * θ ^ 2 ≤ θ ^ (1 / 2 : ℝ) / 2`. -/
theorem campanato_strip
    {E : ℝ → ℝ} {C K₀ R θ B : ℝ}
    (hK₀ : 0 ≤ K₀) (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hcoeff : C * θ ^ 2 ≤ θ ^ (1 / 2 : ℝ) / 2)
    (hE_nonneg : ∀ r : ℝ, 0 < r → r ≤ R → 0 ≤ E r) (hB : 1 ≤ B)
    (hrec : ∀ r : ℝ, 0 < r → r ≤ R →
      E (θ * r) ≤ C * θ ^ 2 * E r + K₀ * r ^ (1 / 2 : ℝ))
    (hcoarse : ∀ r t : ℝ, 0 < r → θ * t ≤ r → r ≤ t → t ≤ R → E r ≤ B * E t)
    {r : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) :
    E r ≤ B * (E R + 2 * (K₀ * R ^ (1 / 2 : ℝ))) / θ ^ (1 / 2 : ℝ) * (r / R) ^ (1 / 2 : ℝ) := by
  have hR_rpow_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  refine campanato_strip_norm (mul_nonneg hK₀ hR_rpow_pos.le) hR hθ₀ hθ₁
    (hE_nonneg R hR le_rfl) hB ?_ hcoarse hr₀ hrR
  intro s hs₀ hsR
  have h1 := hrec s hs₀ hsR
  have h2 : C * θ ^ 2 * E s ≤ θ ^ (1 / 2 : ℝ) / 2 * E s :=
    mul_le_mul_of_nonneg_right hcoeff (hE_nonneg s hs₀ hsR)
  have h3 : K₀ * s ^ (1 / 2 : ℝ) = K₀ * R ^ (1 / 2 : ℝ) * (s / R) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hs₀.le hR.le]
    field_simp [hR_rpow_pos.ne']
  linarith

/-- Sequential parameter selection (threshold form, real dimension `d`): one can first choose
`0 < θ < 1/4` satisfying `C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2`, and then find `ε₀ > 0` such that
every `0 < ε ≤ ε₀` satisfies `C * (θ ^ 2 + θ ^ (-d) * ε ^ 2) < θ / 2`. -/
theorem exists_campanato_params_threshold_real (C d : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2 ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        C * (θ ^ 2 + θ ^ (-d) * ε ^ 2) < θ / 2 := by
  set C₁ := max C 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  have hC_le : C ≤ C₁ := le_max_left C 1
  set θ := min (1 / 8 : ℝ) (1 / (4 * C₁))
  have hθ₀ : 0 < θ := lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hθ_le8 : θ ≤ 1 / 8 := min_le_left _ _
  have hθ_lt4 : θ < 1 / 4 := lt_of_le_of_lt hθ_le8 (by norm_num)
  have hθ_lt1 : θ < 1 := lt_of_lt_of_le hθ_lt4 (by norm_num)
  have hθ_leC : θ ≤ 1 / (4 * C₁) := min_le_right _ _
  have hC₁θ : C₁ * θ ≤ 1 / 4 := by
    have h4C₁ : 0 < 4 * C₁ := by linarith
    have := (le_div_iff₀ h4C₁).mp hθ_leC
    linarith
  have hCθ2_le : C * θ ^ 2 ≤ θ / 4 := by
    have h1 : C * θ ^ 2 ≤ C₁ * θ ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg θ)
    have h2 : C₁ * θ ^ 2 = (C₁ * θ) * θ := by ring
    have h3 : (C₁ * θ) * θ ≤ (1 / 4) * θ :=
      mul_le_mul_of_nonneg_right hC₁θ hθ₀.le
    linarith
  have hθ_lt_sqrt : θ < θ ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hθ₀ hθ_lt1 (show (1 / 2 : ℝ) < 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hstrip : C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2 := by linarith
  have hθd_pos : 0 < θ ^ (-d) := Real.rpow_pos_of_pos hθ₀ (-d)
  set M := C₁ * θ ^ (-d)
  have hM_pos : 0 < M := mul_pos hC₁_pos hθd_pos
  set ε₀ := min (1 : ℝ) (θ / (8 * M))
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (div_pos hθ₀ (by linarith))
  refine ⟨θ, hθ₀, hθ_lt4, hstrip, ε₀, hε₀_pos, ?_⟩
  intro ε hε₀ hε_le
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_leM : ε ≤ θ / (8 * M) := hε_le.trans (min_le_right _ _)
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hMε : M * ε ^ 2 ≤ θ / 8 := by
    have h1 : M * ε ^ 2 ≤ M * ε := mul_le_mul_of_nonneg_left hε_sq hM_pos.le
    have h8M : 0 < 8 * M := by linarith
    have h2 : ε * (8 * M) ≤ θ := (le_div_iff₀ h8M).mp hε_leM
    linarith
  have hCε : C * (θ ^ (-d) * ε ^ 2) ≤ θ / 8 := by
    have hnonneg : 0 ≤ θ ^ (-d) * ε ^ 2 := mul_nonneg hθd_pos.le (sq_nonneg ε)
    have h1 : C * (θ ^ (-d) * ε ^ 2) ≤ C₁ * (θ ^ (-d) * ε ^ 2) :=
      mul_le_mul_of_nonneg_right hC_le hnonneg
    have h2 : C₁ * (θ ^ (-d) * ε ^ 2) = M * ε ^ 2 := by
      dsimp [M]
      ring
    linarith
  linarith

/-- Sequential parameter selection (threshold form) for natural dimension `d : ℕ`: choose
`0 < θ < 1/4` with `C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2`, then `ε₀ > 0` such that all `0 < ε ≤ ε₀`
satisfy `C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) < θ / 2`. -/
theorem exists_campanato_params_threshold (C : ℝ) (d : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2 ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) < θ / 2 :=
  exists_campanato_params_threshold_real C (d : ℝ)

/-- Parameter choice for Section 5.3: there exist `0 < θ < 1/4` and `ε > 0` such that
`C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) < θ / 2` and `C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2`. -/
theorem exists_campanato_params (C : ℝ) (d : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧
      ∃ ε : ℝ, 0 < ε ∧
        C * (θ ^ 2 + θ ^ (-d : ℝ) * ε ^ 2) < θ / 2 ∧
        C * θ ^ 2 < θ ^ (1 / 2 : ℝ) / 2 := by
  obtain ⟨θ, hθ₀, hθ_lt4, hstrip, ε₀, hε₀_pos, hε₀⟩ := exists_campanato_params_threshold C d
  exact ⟨θ, hθ₀, hθ_lt4, ε₀, hε₀_pos, hε₀ ε₀ hε₀_pos le_rfl, hstrip⟩

end Multiplicity
