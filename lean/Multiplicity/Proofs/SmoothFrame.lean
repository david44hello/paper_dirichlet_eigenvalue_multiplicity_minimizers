-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Construct the smooth finite frame using the supplied spectral realization and a chosen top mode.
module
public import Multiplicity.Proofs.LowerFrame
public import Multiplicity.Inputs.Published
public import Multiplicity.Defs.Reynolds

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}
namespace Geometry
variable (G : Geometry S)

theorem energy_vector (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k)
    (hP : G.Parseval) (u : SmoothField d) (hu : Surface.smoothEigen O 1 u.val) (z w : Coeff k) :
    stiffness O (G.vector u k z).val (G.vector u k w).val = planeEnergy O z.1 w.1 + z.2*w.2 := by
  let W := G.vector u k w
  have hdir : u ∈ G.F.dir := (G.zero u).mpr hu.2.2
  have hW : W ∈ G.F.dir := G.vector_submodule u _ hdir G.F.mem w
  have hv : W ∈ G.dirSpace ho :=
    G.vector_submodule u _ hu.1.1 (fun i => (G.modes i).1.1) w
  have hzero : G.F.R u W = 0 := (G.R_bulk hW).trans (weak_test ho hu.1.2.1 hv)
  have hl := G.lower_coeff_zero hd ho hk u hu
  have heq (i : Fin k) : G.F.R (G.F.mode i.val) W = shift O i.val * w.1 i := by
    rw [G.F.eigen i.val W hW, G.vector_coeff u hl]
  have hs : G.F.R (G.vector u k z) W = planeEnergy O z.1 w.1 - planeMass z.1 w.1 := by
    let L := G.F.R.flip W
    change L ((∑ i : Fin k, z.1 i • G.F.mode i.val) + z.2 • u) = _
    have ha : L u = 0 := hzero
    have hb (i : Fin k) : L (G.F.mode i.val) = shift O i.val * w.1 i := heq i
    simp only [map_add, map_sum, map_smul, ha, hb, mul_zero, add_zero, smul_eq_mul,
      planeEnergy, planeMass, ← Finset.sum_sub_distrib, shift]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [G.R_bulk hW, bulk, G.mass_vector hP u hl hu.1.2.2] at hs
  linarith

theorem smooth_frame (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k) (hP : G.Parseval)
    (u : SmoothField d) (hu : Surface.smoothEigen O 1 u.val) :
    ∃ P : SpectralFrame O k u.val, (∀ z, ContDiff ℝ ∞ (P.T z)) ∧
      (∀ z x, x ∈ frontier O → P.T z x = 0) := by
  have hl := G.lower_coeff_zero hd ho hk u hu
  let P : SpectralFrame O k u.val :=
    { T := (ambient d).subtype.comp (G.vector u k)
      last := by
        change (G.vector u k (lastVec k)).val = u.val
        simp [vector,lastVec]
      dir := fun z => G.vector_submodule u (G.dirSpace ho) hu.1.1
        (fun i => (G.modes i).1.1) z
      energy := G.energy_vector hd ho hk hP u hu
      mass := G.mass_vector hP u hl hu.1.2.2 }
  refine ⟨P,fun z => smooth_field (G.vector u k z),fun z => ?_⟩
  exact (G.zero _).mp (G.vector_submodule u _ ((G.zero u).mpr hu.2.2) G.F.mem z)

end Geometry

theorem extend_smooth (hd : 2 ≤ d) (B : SmoothTheory d) : SmoothExtension d := by
  intro O k ho hs hk u hu
  obtain ⟨S,G,_,hP,_⟩ := B O ho hs
  exact G.smooth_frame hd ho hk hP ⟨u,hu.2.1⟩ hu

end Multiplicity
