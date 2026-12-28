-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Adjoin a specified smooth top mode to the lower eigenfunctions and compute the two restricted forms.
module
public import Multiplicity.Proofs.DirichletSpan
public import Multiplicity.Proofs.WeakTest
public import Multiplicity.Proofs.Coordinates
public import Multiplicity.Proofs.Spectrum

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
namespace Geometry
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} (G : Geometry S)

/-- Mass pairing, linear in the first variable. -/
def massMap (hP : G.Parseval) (v : SmoothField d) : SmoothField d →ₗ[ℝ] ℝ where
  toFun w := l2 O w.val v.val
  map_add' x y := by
    apply (hP (x+y) v).unique
    refine ((hP x v).add (hP y v)).congr_fun fun i => ?_
    rw [map_add, add_mul]
  map_smul' r w := by
    change l2 O (r • w).val v.val = r * l2 O w.val v.val
    apply (hP (r • w) v).unique
    refine ((hP w v).mul_left r).congr_fun fun i => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]

theorem mass_symm (u v : SmoothField d) : l2 O u.val v.val = l2 O v.val u.val := by
  unfold l2
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

def vector (u : SmoothField d) (k : ℕ) : Coeff k →ₗ[ℝ] SmoothField d where
  toFun z := (∑ i : Fin k, z.1 i • G.F.mode i.val) + z.2 • u
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_add, Finset.smul_sum,
      smul_eq_mul, mul_smul, RingHom.id_apply]

theorem vector_submodule (u : SmoothField d) (W : Submodule ℝ (SmoothField d))
    (hu : u ∈ W) (he : ∀ i, G.F.mode i ∈ W) (z : Coeff k) :
    G.vector u k z ∈ W :=
  W.add_mem (W.sum_mem (fun (i : Fin k) _ => W.smul_mem _ (he i.val))) (W.smul_mem _ hu)

theorem vector_coeff (u : SmoothField d) (hl : ∀ i : Fin k, G.F.coeff i.val u = 0)
    (z : Coeff k) (i : Fin k) : G.F.coeff i.val (G.vector u k z) = z.1 i := by
  change G.F.coeff i.val ((∑ j : Fin k, z.1 j • G.F.mode j.val) + z.2 • u) = _
  rw [map_add, map_sum, map_smul, hl, smul_zero, add_zero, Finset.sum_eq_single i]
  · rw [map_smul, G.F.orth, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, G.F.orth, ite_eq_right (fun h => hj (Fin.ext h)), smul_zero]
  · simp

theorem mass_vector (hP : G.Parseval) (u : SmoothField d)
    (hl : ∀ i : Fin k, G.F.coeff i.val u = 0) (hu : l2 O u.val u.val = 1)
    (z w : Coeff k) :
    l2 O (G.vector u k z).val (G.vector u k w).val = planeMass z.1 w.1 + z.2*w.2 := by
  have hlast : G.massMap hP (G.vector u k w) u = w.2 := by
    change l2 O u.val (G.vector u k w).val = _
    rw [mass_symm]
    change G.massMap hP u ((∑ i : Fin k, w.1 i • G.F.mode i.val) + w.2 • u) = _
    have hzero (i : Fin k) : G.massMap hP u (G.F.mode i.val) = 0 :=
      (G.coeff _ _).symm.trans (hl i)
    have hone : G.massMap hP u u = 1 := hu
    simp only [map_add, map_sum, map_smul, hzero, hone, mul_zero, Finset.sum_const_zero,
      zero_add, smul_eq_mul, mul_one]
  change G.massMap hP (G.vector u k w) ((∑ i : Fin k, z.1 i • G.F.mode i.val) + z.2 • u) = _
  have hentry (i : Fin k) : G.massMap hP (G.vector u k w) (G.F.mode i.val) = w.1 i :=
    (G.coeff _ _).symm.trans (G.vector_coeff u hl w i)
  simp only [map_add, map_sum, map_smul, hlast, hentry, smul_eq_mul, planeMass]

theorem R_bulk {u v : SmoothField d} (hv : v ∈ G.F.dir) :
    G.F.R u v = bulk O u.val v.val := by
  rw [G.form, bulk]
  have hb : S.boundaryTerm u.val v.val = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [(G.zero v).mp hv x hx]
  rw [hb, add_zero]

theorem lower_coeff_zero (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k)
    (u : SmoothField d) (hu : Surface.smoothEigen O 1 u.val) (i : Fin k) :
    G.F.coeff i.val u = 0 := by
  have hmem : u ∈ G.F.dir := (G.zero _).mpr hu.2.2
  have hq := weak_test ho hu.1.2.1 (G.modes i.val).1.1
  rw [← G.R_bulk (G.F.mem i.val) (u := u), G.F.symm, G.F.eigen _ u hmem] at hq
  have hneg : shift O i.val < 0 := by
    unfold shift
    exact sub_neg.mpr ((ordered hd ho (show i.val ≤ k-1 by omega)).trans_lt hk.1)
  exact (mul_eq_zero.mp hq).resolve_left hneg.ne

end Geometry
end Multiplicity
