-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Defs.Boundary
public import Multiplicity.Defs.Forms

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)}

namespace Geometry
variable {S : Surface O} (G : Geometry S)

/-- A centered orthonormal frame adapted to the pairing of the two successive modes. -/
structure Frame (G : Geometry S) (k : ℕ) where
  e : OrthonormalBasis (Fin d) ℝ (Space d)
  o : Space d
  center : ∀ i, (∫ x in O, ⟪e i,x-o⟫_ℝ) = 0
  aligned : ∀ i : Fin d, i.val ≠ 0 →
    l2 O (G.F.mode k).val (fun x => ⟪e i,grad (G.F.mode (k-1)).val x⟫_ℝ) = 0

/-- Identification of the abstract coordinate data with the derivative and coordinate
product of one eigenfunction. -/
structure Coordinates {k : ℕ} (A : Frame G k) (l : ℕ) (a : ℝ) where
  m : ModeData G.F d a
  val_v : ∀ i x, (m.v i).val x = ⟪A.e i,grad (G.F.mode l).val x⟫_ℝ
  val_x : ∀ i x, (m.x i).val x = ⟪A.e i,x-A.o⟫_ℝ * (G.F.mode l).val x
  norm_v : ∀ i, m.B i = ∫ x in O, (m.v i).val x ^ 2
  norm_x : ∀ i, m.X i = ∫ x in O, (m.x i).val x ^ 2

end Geometry
end Multiplicity
