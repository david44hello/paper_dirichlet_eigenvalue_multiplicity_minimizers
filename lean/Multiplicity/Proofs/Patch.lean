-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Deduce the continuous zero extension by comparison before applying the sign argument.
module
public import Multiplicity.Proofs.SignSegment
public import Multiplicity.Proofs.Support
public import Multiplicity.Proofs.BoundaryZero

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}
    {p q n : Space d}

def componentJet (p e : Space d) (z : Space d × Cylinder d) : ℝ :=
  ⟪e,z.2.2⟫_ℝ + ⟪e,z.2.2⟫_ℝ + axis p e z.1 * z.2.1

theorem component_smooth (p e : Space d) : ContDiff ℝ ∞ (componentJet p e) := by
  have h : ContDiff ℝ ∞ (fun z : Space d × Cylinder d => ⟪e,z.2.2⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_snd.comp contDiff_snd)
  exact (h.add h).add (((axis_smooth p e).comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))

theorem component_scale (p e x : Space d) (z : Cylinder d) (t : ℝ) :
    componentJet p e (x,t • z) = t * componentJet p e (x,z) := by
  simp only [componentJet,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul]
  ring

theorem auxiliary_bound (ho : Domain O) (hu : InteriorH1 O u) (he : ClassicalEquation O u 1)
    (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C) (p e : Space d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ O, Lap (auxiliary p e u) x ≤ B := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := ho.2.1.isCompact_closure.exists_bound_of_continuousOn
    (axis_smooth p e).continuous.continuousOn
  refine ⟨|D| * |C|, by positivity, fun x hx => ?_⟩
  rw [auxiliary_lap ho hu he p e hx]
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_mul ((hD x (subset_closure hx)).trans (le_abs_self D))
    ((hC x hx).trans (le_abs_self C)) (abs_nonneg _) (abs_nonneg _)

theorem positive_direction (ho : Domain O) (hu : InteriorH1 O u) (hv : Convex ℝ O)
    (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C) (ha : ConvexData S u a)
    (hn : ‖n‖ = 1) (hp : ∀ y ∈ O, ⟪n,y-p⟫_ℝ ≤ 0)
    {δ M ρ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hρ : 0 < ρ) (e : Space d)
    (htr : ∀ᵐ x ∂S.area, -M ≤ ⟪e,a x • S.N x⟫_ℝ + ⟪e,a x • S.N x⟫_ℝ ∧
      (x ∈ ball p ρ → δ ≤ ⟪e,a x • S.N x⟫_ℝ + ⟪e,a x • S.N x⟫_ℝ)) :
    ∀ᶠ x in 𝓝 p, x ∈ O → 0 < partialD e u x := by
  obtain ⟨B,hB,hbound⟩ := auxiliary_bound ho hu ha.pde hb p e
  obtain ⟨b,hs,he,hl,hx⟩ := barrier_exists ho p hn hp hδ.le hM hB hρ
  have hcomp (x) (h : x ∈ O) : b x ≤ auxiliary p e u x := by
    refine ha.comparison (componentJet p e) b (component_smooth p e) (component_scale p e) hs
      ?_ (fun y hy => (hbound y hy).trans_eq (hl y hy).symm) x h
    filter_upwards [htr,S.support] with y ht hy
    simp only [componentJet,mul_zero,add_zero]
    rcases hx y hy.1 with ⟨h₁,h₂⟩
    by_cases hmem : y ∈ ball p ρ
    · exact h₁.trans (ht.2 hmem)
    exact (h₂ hmem).trans ht.1
  have hsmall : ∀ᶠ y in 𝓝 p, axis p e y * O.indicator u y < b y :=
    (isOpen_lt ((axis_smooth p e).continuous.mul (zero_continuous ho hv hu hb ha)) hs.continuous).mem_nhds
      (by simp [axis,he,hδ])
  filter_upwards [hsmall] with y hy
  intro h
  rw [indicator_of_mem h] at hy
  have h₁ : b y ≤ partialD e u y + partialD e u y + axis p e y * u y := hcomp y h
  linarith only [hy,h₁]

theorem one_side (hd : 2 ≤ d) (H : CriticalRigidity d) (ho : Domain O)
    (hv : Convex ℝ O) (hu : InteriorH1 O u) (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C)
    (ha : ConvexData S u a) (hst : Stationary O u) (hp : p ∈ frontier O) :
    ∃ (s ρ : ℝ), 0 < ρ ∧ |s| = 1 ∧
      (∀ᵐ x ∂S.area, x ∈ ball p ρ → s*a x = -Real.sqrt (pressure O)) ∧
      ∀ᶠ x in 𝓝 p, 0 ≤ s * O.indicator u x := by
  obtain ⟨q,r,hr,hr'⟩ := deep_point ho
  obtain ⟨n,hn,hp'⟩ := support_normal ho hv hp
  have hsq := convex_pressure ho hu ha hst
  obtain ⟨s,ρ,hρ,hs,ht⟩ := patch_sign hd H ho ha hp hr hr' hsq
  let e := q-p
  let c := Real.sqrt (pressure O)
  have hc : 0 < c := Real.sqrt_pos.mpr (pressure_pos hd ho)
  refine ⟨s,ρ,hρ,hs,ht.mono fun x hx h => (hx h).1,nearby_sign ho hu (zero_continuous ho hv hu hb ha)
    hp' (show ⟪n,e⟫_ℝ < 0 from (plane_gap hr hr' hn hp').trans_lt (neg_neg_of_pos hr)) ?_⟩
  refine positive_direction ho hu hv hb ha hn hp' (mul_pos hr hc)
    (show 0 ≤ 2 * ‖e‖ * c by positivity) hρ (s • e) ?_
  filter_upwards [hsq,S.unit,ht] with x hx hx' ht'
  constructor
  · have h := abs_real_inner_le_norm (s • e) (a x • S.N x)
    have h' : |a x| = c := by unfold c; rw [← hx,Real.sqrt_sq_eq_abs]
    rw [norm_smul,norm_smul,Real.norm_eq_abs,hs,Real.norm_eq_abs,h',hx',one_mul,mul_one] at h
    linarith only [(abs_le.mp h).1]
  intro h
  obtain ⟨h₁,h₂⟩ := ht' h
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,h₁]
  change r*c ≤ -c * ⟪e,S.N x⟫_ℝ + -c * ⟪e,S.N x⟫_ℝ
  linarith only [mul_le_mul_of_nonneg_left (show ⟪e,S.N x⟫_ℝ ≤ -r/2 from h₂) hc.le]

end Multiplicity
