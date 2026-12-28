-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Show that an injective section translation reparametrizes the heights without merging distinct sections.
module
public import Multiplicity.Proofs.Examples

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)}

def ridge (e b : Space d) (h : ℝ → ℝ) (x : Space d) := h ⟪e,x⟫_ℝ • b

/-- Coinciding target heights imply coinciding source heights. Translating the first point
to the second source height would otherwise give two preimages of the same point. -/
theorem height_injective (e b : Space d) (h : ℝ → ℝ) (t : ℝ)
    (hinj : Function.Injective (variation (ridge e b h) t))
    (x y : Space d)
    (he : ⟪e, variation (ridge e b h) t x⟫_ℝ = ⟪e, variation (ridge e b h) t y⟫_ℝ) :
    ⟪e,x⟫_ℝ = ⟪e,y⟫_ℝ := by
  let z := variation (ridge e b h) t x - t • ridge e b h y
  have hz : ⟪e,z⟫_ℝ = ⟪e,y⟫_ℝ := by
    rw [show z = _ from rfl, inner_sub_right, he]
    simp [variation, inner_add_right]
  have hv : variation (ridge e b h) t x = variation (ridge e b h) t z := by
    change _ = z + t • (h ⟪e,z⟫_ℝ • b)
    rw [hz]
    exact (sub_add_cancel _ _).symm
  exact (congrArg (fun w => ⟪e,w⟫_ℝ) (hinj hv)).trans hz

theorem stack_image (hc : Convex ℝ O) (e b : Space d) (he : ‖e‖ = 1)
    (h : ℝ → ℝ) (t : ℝ) (hi : Function.Injective (variation (ridge e b h) t)) :
    Stack (variation (ridge e b h) t '' O) := by
  refine ⟨e, he, Eventually.of_forall fun s => ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,hxs⟩ _ ⟨⟨y,hy,rfl⟩,hys⟩ a b' ha hb hab
  change ⟪e, variation (ridge e b h) t x⟫_ℝ = s at hxs
  change ⟪e, variation (ridge e b h) t y⟫_ℝ = s at hys
  have hxy := height_injective e b h t hi x y (hxs.trans hys.symm)
  have hw : ⟪e, a • x + b' • y⟫_ℝ = ⟪e,y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxy, ← add_mul, hab, one_mul]
  constructor
  · refine ⟨_, hc hx hy ha hb hab, ?_⟩
    unfold variation ridge
    rw [hw, hxy, smul_add, smul_add]
    have hadd : a • (t • (h ⟪e,y⟫_ℝ • b)) + b' • (t • (h ⟪e,y⟫_ℝ • b)) =
        t • (h ⟪e,y⟫_ℝ • b) := by rw [← add_smul, hab, one_smul]
    rw [add_add_add_comm (a • x), hadd]
  · change ⟪e,_⟫_ℝ = s
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxs, hys, ← add_mul, hab,
      one_mul]

theorem deformation_domain (ho : Domain O) {F : ℝ → Field d} (hf : Deformation F) :
    ∀ᶠ t in 𝓝 (0:ℝ), Domain (F t '' O) ∧ Function.Injective (F t) := by
  obtain ⟨_,G,h⟩ := hf
  filter_upwards [h] with t ht
  have cont (f : ℝ → Field d)
      (h : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry f) (t,x)) : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (h x).continuousAt.comp (f := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)
  let E : Space d ≃ₜ Space d :=
    { toFun := F t, invFun := G t, left_inv := ht.1, right_inv := ht.2.1
      continuous_toFun := cont F (fun x => (ht.2.2 x).1)
      continuous_invFun := cont G (fun x => (ht.2.2 x).2) }
  have hb := (ho.2.1.isCompact_closure.image E.continuous).isBounded
  exact ⟨⟨E.isOpenMap _ ho.1, hb.subset (image_mono subset_closure), ho.2.2.image _⟩,
    ht.1.injective⟩

theorem candidate_ridge (hm : Candidate O k) (e b : Space d) (he : ‖e‖ = 1)
    (h : ℝ → ℝ) (hf : Deformation (variation (ridge e b h))) :
    admissible O k (ridge e b h) := by
  rcases hm with ⟨ho,⟨_,hl⟩|⟨hc,hg⟩⟩
  · exact hl _ hf
  · filter_upwards [deformation_domain ho hf] with t ht
    exact hg _ ht.1 (stack_image hc e b he h t ht.2)

end Multiplicity
