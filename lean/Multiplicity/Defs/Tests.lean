-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Identify the dilation, coordinate and planar test fields and their integration by parts obligations.
module
public import Multiplicity.Defs.Geometry

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
namespace Geometry
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}
  {G : Geometry S}

/-- Centered quadratic conformal vector field in a given frame. -/
def Frame.quadratic (A : Frame G k) (i : Fin d) (x : Space d) : Space d :=
  ⟪A.e i, x-A.o⟫_ℝ • (x-A.o) - (‖x-A.o‖^2/2) • A.e i

def Frame.radial (A : Frame G k) (x : Space d) : Space d :=
  ‖x-A.o‖^2 • (x-A.o)

def Frame.areaMoment (A : Frame G k) : ℝ :=
  (∫ x in O, ‖x-A.o‖^2) / volume.real O

def Frame.radialEnergy (A : Frame G k) : ℝ :=
  ∫ x in O, ⟪x-A.o, grad (G.F.mode k).val x⟫_ℝ ^ 2

/-- Coordinate and dilation identities for two modes, prior to applying stability.
The coordinate records include the derivative mass, the first mixed moment, and the
commutator with multiplication. -/
structure DerivativeTests {O : Set (Space d)} {S : Surface O} (G : Geometry S) (k : ℕ) where
  A : Frame G k
  low : Coordinates G A (k-1) (-(1 - eig O (k-1)))
  high : Coordinates G A k 0
  D : SmoothField d
  value : ∀ x, D.val x = ⟪x-A.o, grad (G.F.mode k).val x⟫_ℝ - (G.F.mode k).val x
  dilation : ∀ z, G.F.R D z = 2 * G.F.coeff k z
  dpart : G.F.coeff k D = -((d:ℝ)+2)/2
  parts : ∀ i, G.F.coeff (k-1) (high.m.v i) = -G.F.coeff k (low.m.v i)
  derivative : ∀ i l, G.F.R (low.m.v i) (G.F.mode l) =
    -(1 - eig O (k-1)) * G.F.coeff l (low.m.v i)
  trace : ∑ i, G.F.R (low.m.v i) (low.m.v i) =
    -(1 - eig O (k-1)) * eig O (k-1)

/-- Planar substitution identities. Both zero-stress evaluations and the Robin test
inequality are to be deduced separately. -/
structure ConformalTests (T : DerivativeTests G k) where
  g : Fin d → SmoothField d
  value : ∀ i x, (g i).val x = ⟪T.A.quadratic i x, grad (G.F.mode k).val x⟫_ℝ
  stressQ : ∀ i, stress O (G.F.mode k).val (T.A.quadratic i) =
    -2 * G.F.coeff k (T.high.m.x i)
  radial : stress O (G.F.mode k).val T.A.radial = 4*(2+T.A.areaMoment) -
    2*((∑ i, T.high.m.X i)+2) - 4*T.A.radialEnergy
  weighted : T.A.radialEnergy ≤ (∑ i, T.high.m.X i)+2
  force : ∀ i l, G.F.R (g i) (G.F.mode l) = 2 * G.F.coeff l (T.high.m.x i)
  trace : ∑ i, G.F.R (g i) (g i) = 2*(T.A.areaMoment - ∑ i, T.high.m.X i)

end Geometry
end Multiplicity
