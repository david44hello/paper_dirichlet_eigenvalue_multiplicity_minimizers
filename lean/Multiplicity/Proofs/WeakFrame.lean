-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Adjoin any specified weak cutoff mode to the preceding heat representatives with exact mass and energy pairings.
module
public import Multiplicity.Proofs.WeakPair
public import Multiplicity.Inputs.Published

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
variable {d k : ℕ} {O : Set (Space d)} {ho : Domain O}

def coreFamily (b : Fin k → Core ho) (v : Core ho) : Coeff k →ₗ[ℝ] Core ho where
  toFun z := (∑ i : Fin k, z.1 i • b i) + z.2 • v
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_add, Finset.smul_sum,
      smul_eq_mul, mul_smul, RingHom.id_apply]

theorem core_orth (hd : 2 ≤ d) (hk : Gap O k) (b : Fin k → Core ho) (v : Core ho)
    (hb : ∀ i, UnitMode O (eig O i.val) (b i).val) (hv : UnitMode O 1 v.val)
    (i : Fin k) : coreMass v (b i) = 0 := by
  have hh := weak_general ho (hb i).2.1 hv.1
  rw [stiffness_comm,weak_general ho hv.2.1 (hb i).1,l2_comm O v.val] at hh
  have h' := (ordered hd ho (show i.val ≤ k-1 by omega)).trans_lt hk.1
  exact (mul_eq_zero.mp ((sub_mul 1 (eig O i.val) _).trans
    (sub_eq_zero.mpr hh))).resolve_left (sub_pos.mpr h').ne'

theorem core_frame (hd : 2 ≤ d) (hk : Gap O k) (b : Fin k → Core ho) (v : Core ho)
    (hb : ∀ i, UnitMode O (eig O i.val) (b i).val) (hv : UnitMode O 1 v.val)
    (hort : ∀ i j, coreMass (b i) (b j) = if j = i then 1 else 0) :
    Nonempty (SpectralFrame O k v.val) := by
  have h₀ := core_orth hd hk b v hb hv
  let F := coreFamily b v
  have h₁ (w : Coeff k) : coreMass (F w) v = w.2 := by
    change l2 O v.val (F w).val = _
    rw [l2_comm]
    change coreMass v ((∑ i, w.1 i • b i) + w.2 • v) = _
    have hv' : coreMass v v = 1 := hv.2.2
    simp only [map_add, map_sum, map_smul, h₀, hv', mul_zero, Finset.sum_const_zero,
      zero_add, smul_eq_mul, mul_one]
  have h₂ (w : Coeff k) (i : Fin k) : coreMass (F w) (b i) = w.1 i := by
    change l2 O (b i).val (F w).val = _
    rw [l2_comm]
    have hzero : coreMass (b i) v = 0 := (l2_comm O v.val (b i).val).trans (h₀ i)
    change coreMass (b i) ((∑ j, w.1 j • b j) + w.2 • v) = _
    rw [map_add,map_sum,map_smul,hzero,smul_zero,add_zero,Finset.sum_eq_single i]
    · rw [map_smul,hort,ite_eq_left rfl,smul_eq_mul,mul_one]
    · intro j _ hj
      rw [map_smul,hort,ite_eq_right hj,smul_zero]
    · simp
  refine ⟨{
    T := (energySpace ho).subtype.comp F
    last := ?_
    dir := fun z => core_dir (F z)
    energy := ?_
    mass := ?_
  }⟩
  · change (coreFamily b v (lastVec k)).val = v.val
    simp [coreFamily,lastVec]
  · intro z w
    have he (i : Fin k) : coreEnergy (F w) (b i) = eig O i.val * w.1 i := by
      rw [← h₂ w i]
      exact weak_general ho (hb i).2.1 (core_dir _)
    have hv' : coreEnergy (F w) v = w.2 := by
      rw [← h₁ w]
      exact (weak_general ho hv.2.1 (core_dir _)).trans (one_mul _)
    change coreEnergy (F w) ((∑ i, z.1 i • b i) + z.2 • v) = _
    simp only [map_add,map_sum,map_smul,he,hv',smul_eq_mul,planeEnergy]
    apply congrArg (· + z.2*w.2)
    exact Finset.sum_congr rfl fun i _ => by ring
  intro z w
  change coreMass (F w) ((∑ i, z.1 i • b i) + z.2 • v) = _
  simp only [map_add,map_sum,map_smul,h₁,h₂,smul_eq_mul,planeMass]

theorem weak_frame (hd : 2 ≤ d) (B : WeakIdentification d) : SpectralExtension d := by
  intro O k ho hk u hu
  obtain ⟨M⟩ := bounded_modes hd ho
  let b : Fin k → Core ho := fun i => ⟨M.φ i.val,(B O _ M i.val).1⟩
  refine core_frame hd hk b ⟨u,hu.1⟩ (fun i => B O _ M i.val) hu ?_
  intro i j
  change l2 O (M.φ j.val) (M.φ i.val) = _
  simp only [heat_orth,Fin.val_inj]

end Multiplicity
