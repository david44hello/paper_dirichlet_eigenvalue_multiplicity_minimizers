-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Lift the local signed eigenfunction to a harmonic function and take the transverse slice of the smooth cylinder.
module
public import Multiplicity.Proofs.TimeParts
public import Multiplicity.Proofs.Patch

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {p : Space d}
    {S : ConvexSurface O} {r s c : ℝ}

theorem lift_equation (ho : Domain O) (hu : InteriorH1 O u) (ha : ConvexData S u a)
    (htr : ∀ᵐ x ∂S.area, x ∈ ball p r → s*a x = -c) :
    CylinderEquation S p r (fun z => s * Real.cosh z.1 * u z.2)
      (fun z => c * Real.cosh z.1) := by
  intro q hq
  have hsurf (t : ℝ) : (∫ x, c * Real.cosh t * q (t,x) ∂S.area) =
      -(s * Real.cosh t) * ∫ x, a x * q (t,x) ∂S.area := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [htr] with x hx
    by_cases hz : q (t,x) = 0
    · simp [hz]
    have he := hx (hq.2 (subset_tsupport q hz)).2
    linear_combination Real.cosh t * q (t,x) * he
  have h₁ (t : ℝ) : (∫ x in O, s * Real.cosh t * u x * Lap (slice q t) x) -
      (∫ x, c * Real.cosh t * q (t,x) ∂S.area) =
      -(s * Real.cosh t * ∫ x in O, u x * q (t,x)) := by
    rw [hsurf]
    simp_rw [mul_assoc (s * Real.cosh t)]
    rw [integral_const_mul,ha.green _ (smooth_slice hq.1 t)]
    unfold slice
    ring
  simp_rw [h₁, mul_assoc (s * Real.cosh _),integral_const_mul]
  rw [integral_neg,parts_time ho hu hq s]

theorem slice_smooth (hp : p ∈ frontier O) (hc : SmoothCylinder O p) :
    ∃ f : Scalar d, ContDiffAt ℝ ∞ f p ∧ f p = 0 ∧ fderiv ℝ f p ≠ 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ O ↔ f y < 0 := by
  obtain ⟨F,hF,hn,he⟩ := hc
  let ι := ContinuousLinearMap.inr ℝ ℝ (Space d)
  have hd := ((hF.differentiableAt (by simp)).hasFDerivAt).comp p ι.hasFDerivAt
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), F (t,p) = 0 :=
    ((continuousAt_id.prodMk_nhds continuousAt_const).eventually he).mono fun _ h => h.2 hp
  have hx : ∀ᶠ y in 𝓝 p, y ∈ O ↔ F (0,y) < 0 :=
    (ι.continuous.continuousAt.eventually he).mono fun _ h => h.1
  refine ⟨F ∘ ι, hF.comp p ι.contDiff.contDiffAt,hv.self_of_nhds,?_,hx⟩
  change fderiv ℝ (F ∘ Prod.mk (0:ℝ)) p ≠ 0
  rw [hd.fderiv]
  intro h
  let L := fderiv ℝ F (0,p)
  have ht (t : ℝ) : L (t,0) = 0 := by
    have hd' := ((hF.differentiableAt (by simp)).hasFDerivAt).comp (f := fun t => (t,p)) (0:ℝ)
      ((hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).prodMk (hasFDerivAt_const p (0:ℝ)))
    have hzero := hd'.unique ((hasFDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hv)
    exact congrArg (fun A : ℝ →L[ℝ] ℝ => A t) hzero
  apply hn
  apply ContinuousLinearMap.ext
  rintro ⟨t,y⟩
  change L (t,y) = 0
  have h₀ : L (0,y) = 0 := congrArg (fun A : Space d →L[ℝ] ℝ => A y) h
  rw [show (t,y) = ((t,0) : Cylinder d) + (0,y) by simp,map_add,ht,h₀,zero_add]

theorem smooth_by_lift (hd : 2 ≤ d) (H : CriticalRigidity d)
    (B : HarmonicBoundary d) (ho : Domain O) (hv : Convex ℝ O) (hu : Dirichlet O u)
    (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C) (ha : ConvexData S u a) (hst : Stationary O u) :
    Smooth O := by
  intro p hp
  obtain ⟨s,ρ,hρ,_,ht,hpos⟩ := one_side hd H ho hv hu.1 hb ha hst hp
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hpos
  let r := min ρ δ
  let c := Real.sqrt (pressure O)
  have htr : ∀ᵐ x ∂S.area, x ∈ ball p r → s*a x = -c :=
    ht.mono fun x hx hy => hx (ball_subset_ball (min_le_left _ _) hy)
  refine slice_smooth hp (B O S p r ho hv hp (lt_min hρ hδ) u (fun t => s * Real.cosh t)
    (fun z => c * Real.cosh z.1) hu ?_ ?_ ?_ ?_ (lift_equation ho hu.1 ha htr))
  · fun_prop
  · fun_prop
  · exact fun z => mul_pos (Real.sqrt_pos.mpr (pressure_pos hd ho)) (Real.cosh_pos _)
  rintro ⟨t,x⟩ hx
  have hs : 0 ≤ s * O.indicator u x := hb (ball_subset_ball (min_le_right _ _) hx.2)
  rw [mul_right_comm]
  exact mul_nonneg hs (Real.cosh_pos _).le

theorem smooth_stationary (hd : 2 ≤ d) (D : ConvexElliptic d) (H : CriticalRigidity d)
    (B : HarmonicBoundary d) (ho : Domain O) (hv : Convex ℝ O) (hu : UnitMode O 1 u)
    (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C) (hst : Stationary O u) : Smooth O := by
  obtain ⟨S,a,ha⟩ := D O u ho hv hu hb
  exact smooth_by_lift hd H B ho hv hu.1 hb ha hst

end Multiplicity
