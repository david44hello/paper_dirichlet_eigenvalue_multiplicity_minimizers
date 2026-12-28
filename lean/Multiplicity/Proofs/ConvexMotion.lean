-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.LocalConvexity
public import Multiplicity.Inputs.Open
public import Multiplicity.Proofs.LocalStability

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Metric
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {Y : Field d} {p : Space d}

/-- Positive second fundamental form gives a defining function with
positive definite Hessian at the point. No perturbed domains occur here. -/
def PositiveChart (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O), Domain O → Smooth O →
    ∀ x ∈ frontier O, S.curved x → strongPatch O x

theorem convex_image (B : LocalToGlobal d) (ho : Domain O) (hv : Convex ℝ O)
    (e : Space d ≃ₜ Space d)
    (hl : ∀ x ∈ frontier O, localConvex (closure (e '' O)) (e x)) :
    Convex ℝ (e '' O) := by
  have hu := domain_homeo ho e
  have hc : IsPreconnected (e '' O) := hv.isPreconnected.image _ e.continuous.continuousOn
  have h : Convex ℝ (closure (e '' O)) := by
    apply B _ hu.2.1.isCompact_closure hc.closure
    intro x hx
    rw [closure_eq_self_union_frontier,← e.image_frontier] at hx
    rcases hx with hin|⟨p,hp,rfl⟩
    · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hu.1.mem_nhds hin)
      exact ⟨r,hr,by rw [inter_eq_left.mpr (hs.trans subset_closure)]; exact convex_ball _ _⟩
    exact hl _ hp
  have hi := h.interior
  have he : interior (closure O) = O :=
    (hv.interior_closure_eq_interior_of_nonempty_interior
      (ho.1.interior_eq.symm ▸ ho.2.2)).trans ho.1.interior_eq
  rwa [← e.image_closure,← e.image_interior,he] at hi

theorem convex_deformation (B : LocalToGlobal d) (ho : Domain O) (hv : Convex ℝ O)
    (hy : ContDiff ℝ ∞ Y) (hd : Deformation (variation Y))
    (hc : ∀ p ∈ frontier O, strongPatch O p ∨ ∀ᶠ x in 𝓝 p, Y x = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Convex ℝ (variation Y t '' O) := by
  obtain ⟨G,hg,he⟩ := extend_inverse hd
  have hk := ho.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ frontier O,
      localConvex (closure (variation Y t '' O)) (variation Y t x) := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    rcases hc p hp with hs|hs
    · exact convex_at_curved hy hg he hs
    exact convex_at_fixed hv hy hd hs
  filter_upwards [he,hh] with t ht ht'
  obtain ⟨e,he',_⟩ := ht
  rw [← he'] at ht' ⊢
  exact convex_image B ho hv e ht'

theorem normal_motion (B : LocalToGlobal d) (A : PositiveChart d) : MotionStep d := by
  intro O S k ho hs hr f hf
  rcases hf.2.2 with hl|hgood
  · exact local_motion S ho hl f hf.1
  rcases hr with hl|⟨hv,_⟩
  · exact local_motion S ho hl f hf.1
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ho.2.1.closure
  let b : ContDiffBump (0:Space d) := ⟨|C|+1,|C|+2,by positivity,by linarith⟩
  let Y : Field d := fun x => b x • (f x • S.N x)
  have hy : ContDiff ℝ ∞ Y := b.contDiff.smul (hf.1.smul S.smooth)
  have hc : HasCompactSupport Y := b.hasCompactSupport.smul_right
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hy (by simp)
  have hd := smooth_deformation hy hK
  refine ⟨⟨Y,hy,hd,?_,Or.inr (convex_deformation B ho hv hy hd ?_)⟩⟩
  · intro x hx
    have he : b x = 1 := by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall,dist_zero_right]
      change ‖x‖ ≤ |C|+1
      linarith only [hC x hx.1,le_abs_self C]
    simp [Y,he]
  intro x hx
  by_cases hm : x ∈ tsupport f
  · exact Or.inl (A O S ho hs x hx (hgood x ⟨hx,hm⟩))
  right
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hm] with y ht
  simp [Y,image_eq_zero_of_notMem_tsupport ht]

end Multiplicity
