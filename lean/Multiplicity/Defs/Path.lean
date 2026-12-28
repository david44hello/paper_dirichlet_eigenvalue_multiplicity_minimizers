-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Defs.Reynolds

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}

def atZero {E : Type*} (F : Cylinder d → E) : Space d → E := fun x => F (0,x)

def spaceGrad (F : Path d) (p : Cylinder d) := grad (slice F p.1) p.2
def jetEnergy (F H : Path d) (p : Cylinder d) := ⟪spaceGrad F p,spaceGrad H p⟫_ℝ
def jetDensity (F H : Path d) (p : Cylinder d) := jetEnergy F H p - F p * H p
def moving (O : Set (Space d)) (Y : Field d) (q : Path d) (t : ℝ) :=
  ∫ x in variation Y t '' O, q (t,x)

/-- Transport of arbitrary smooth scalar densities. The indicated derivatives are
ordinary derivatives at zero, so the second formula does not divide by two. -/
structure ScalarTransport {O : Set (Space d)} (S : Surface O) (Y : Field d) (f : Scalar d) : Prop where
  smooth : ∀ q : Path d, ContDiff ℝ ∞ q → ContDiffAt ℝ 2 (moving O Y q) 0
  first : ∀ q : Path d, ContDiff ℝ ∞ q →
    deriv (moving O Y q) 0 = (∫ x in O, timeD q (0,x)) + flux S f (atZero q)
  accel : ∀ q : Path d, ContDiff ℝ ∞ q →
    deriv (deriv (moving O Y q)) 0 =
      (∫ x in O, timeD (timeD q) (0,x)) + 2 * flux S f (atZero (timeD q)) +
        fluxRate S f (atZero q)

/-- A smooth path in physical coordinates realizes the material functions u+t h.
Only a germ at zero is needed, but the representatives are defined on a common space. -/
structure Material (Y : Field d) (u h : Scalar d) (F : Path d) : Prop where
  smooth : ContDiff ℝ ∞ F
  identity : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, F (t,variation Y t x) = u x + t*h x

end Multiplicity
