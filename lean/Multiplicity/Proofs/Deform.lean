-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Produce jointly smooth ambient deformations by contraction and the inverse function theorem.
module
public import Multiplicity.Proofs.Sections

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff NNReal
variable {d : ℕ} {Y : Field d} {K : ℝ≥0}

theorem variation_bijective (hl : LipschitzWith K Y) {t : ℝ} (ht : ‖t‖₊ * K < 1) :
    Function.Bijective (variation Y t) := by
  have hc (y : Space d) : ContractingWith (‖t‖₊ * K) (fun x => y - t • Y x) := by
    refine ⟨ht, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, norm_sub_rev]
    rw [NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.norm_sub_le x z) (norm_nonneg _)
  have hfix (x y : Space d) (h : variation Y t x = y) :
      Function.IsFixedPt (fun w => y - t • Y w) x := by
    show y - t • Y x = x
    rw [← h, variation, add_sub_cancel_right]
  constructor
  · intro x z hx
    exact (hc _).fixedPoint_unique' (hfix _ _ hx) (hfix z _ rfl)
  · intro y
    let x := ContractingWith.fixedPoint _ (hc y)
    have hx : Function.IsFixedPt (fun w => y - t • Y w) x := (hc y).fixedPoint_isFixedPt
    exact ⟨x, (sub_eq_iff_eq_add.mp (show y - t • Y x = x from hx)).symm⟩

def liftField (Y : Field d) (z : ℝ × Space d) := (z.1, variation Y z.1 z.2)

theorem lift_smooth (hs : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (liftField Y) :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul (hs.comp contDiff_snd)))

theorem lift_injective_derivative (hs : ContDiff ℝ ∞ Y) (hl : LipschitzWith K Y)
    (z : ℝ × Space d) (ht : ‖z.1‖₊ * K < 1) :
    Function.Injective (fderiv ℝ (liftField Y) z) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hd := hfst.prodMk (hsnd.add (hfst.smul
    (((hs.differentiable (by simp)) z.2).hasFDerivAt.comp z hsnd)))
  have hdiff : fderiv ℝ (liftField Y) z = _ := hd.fderiv
  suffices h : ∀ a, fderiv ℝ (liftField Y) z a = 0 → a = 0 by
    intro a b hab
    exact sub_eq_zero.mp (h _ (by rw [map_sub, hab, sub_self]))
  rw [hdiff]
  rintro ⟨s,w⟩ he
  have hz : s = 0 := congrArg Prod.fst he
  subst s
  have hh : w + (z.1 • fderiv ℝ Y z.2 w + (0:ℝ) • Y z.2) = 0 := congrArg Prod.snd he
  rw [zero_smul, add_zero, add_eq_zero_iff_eq_neg] at hh
  have hle := (fderiv ℝ Y z.2).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hl) w
  have hnorm := congrArg norm hh
  rw [norm_neg, norm_smul] at hnorm
  have hreal : ‖z.1‖ * (K:ℝ) < 1 := ht
  by_cases hw : w = 0
  · subst w; rfl
  exact False.elim (by
    linarith only [hnorm, mul_le_mul_of_nonneg_left hle (norm_nonneg z.1),
      mul_lt_mul_of_pos_right hreal (norm_pos_iff.mpr hw)])

theorem smooth_deformation (hs : ContDiff ℝ ∞ Y) (hl : LipschitzWith K Y) :
    Deformation (variation Y) := by
  let G := fun t => Function.invFun (variation Y t)
  let H := fun z : ℝ × Space d => (z.1, G z.1 z.2)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * K < 1 :=
    (isOpen_lt (continuous_nnNorm.mul continuous_const) continuous_const).mem_nhds (by simp)
  refine ⟨funext (fun x => by simp [variation]), G, ?_⟩
  filter_upwards [ht] with t hsmall
  have hb := variation_bijective hl hsmall
  have hr : Function.RightInverse (G t) (variation Y t) := Function.rightInverse_invFun hb.2
  refine ⟨Function.leftInverse_invFun hb.1, hr, fun y => ?_⟩
  refine ⟨contDiff_snd.contDiffAt.add (contDiff_fst.contDiffAt.smul
    (hs.comp contDiff_snd).contDiffAt), ?_⟩
  let z := (t, G t y)
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (liftField Y) z).toLinearMap
    (lift_injective_derivative hs hl z hsmall)).toContinuousLinearEquiv
  have hder : HasFDerivAt (liftField Y) (A : _ →L[ℝ] _) z :=
    ((lift_smooth hs).differentiable (by simp) z).hasFDerivAt
  have hleft : ∀ᶠ u in 𝓝 z, H (liftField Y u) = u := by
    have hnear : ∀ᶠ u in 𝓝 z, ‖u.1‖₊ * K < 1 :=
      (isOpen_lt (continuous_fst.nnNorm.mul continuous_const) continuous_const).mem_nhds hsmall
    filter_upwards [hnear] with u hu
    exact Prod.ext rfl (Function.leftInverse_invFun (variation_bijective hl hu).1 u.2)
  have hz : liftField Y z = (t,y) := Prod.ext rfl (hr y)
  have hd := (lift_smooth hs).contDiffAt (x := z)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : ContDiffAt ℝ ∞ H (liftField Y z) :=
    (hd.to_localInverse hder hn).congr_of_eventuallyEq
      ((hd.hasStrictFDerivAt hder hn).localInverse_unique hleft)
  rw [hz] at hg
  exact contDiff_snd.contDiffAt.comp _ hg

end Multiplicity
