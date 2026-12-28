-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Define the material derivatives and the weak-volume and surface terms for smooth transported test spaces.
module
public import Multiplicity.Defs.Transport
public import Multiplicity.Proofs.Geometry
public import Multiplicity.Proofs.DilationFlux
public import Multiplicity.Proofs.BoundaryCalculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)}

/-- Energy density after subtracting the mass at energy one. -/
def density (u v : Scalar d) (x : Space d) : ℝ :=
  ⟪grad u x, grad v x⟫_ℝ - u x * v x

def along (Y : Field d) (v : Scalar d) (x : Space d) : ℝ := ⟪Y x,grad v x⟫_ℝ

/-- For the material pencil u+t h, the Eulerian first coefficient. -/
def eulerOne (Y : Field d) (u h : Scalar d) := h - along Y u

/-- The Eulerian second coefficient under an affine displacement, with the factor one half. -/
def eulerTwo (Y : Field d) (u w : Scalar d) (x : Space d) : ℝ :=
  -along Y w x - ⟪Y x, fderiv ℝ (grad u) x (Y x)⟫_ℝ / 2

/-- The boundary contribution to the first derivative of an integral. -/
def flux (S : Surface O) (f q : Scalar d) := ∫ x, f x * q x ∂S.area

/-- The pure motion term in the second derivative of a scalar integral at a normal graph. -/
def fluxRate (S : Surface O) (f q : Scalar d) :=
  ∫ x, (f x)^2 * (S.normal q x + S.H x * q x) ∂S.area

/-- A finite pencil of smooth zero-boundary functions. -/
structure Pencil (O : Set (Space d)) (k : ℕ) where
  T : Coeff k →ₗ[ℝ] Scalar d
  J : Coeff k →ₗ[ℝ] Scalar d
  Treg : ∀ z, ContDiff ℝ ∞ (T z)
  Jreg : ∀ z, ContDiff ℝ ∞ (J z)
  Tzero : ∀ z x, x ∈ frontier O → T z x = 0
  Jzero : ∀ z x, x ∈ frontier O → J z x = 0

namespace Pencil
variable (P : Pencil O k)
def w (Y : Field d) (z : Coeff k) := eulerOne Y (P.T z) (P.J z)
def v (Y : Field d) (z : Coeff k) := eulerTwo Y (P.T z) (P.w Y z)
end Pencil

/-- Regularity of the finite spectral frame on smooth domains. -/
def SmoothExtension (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (k : ℕ), Domain O → Smooth O → Gap O k →
    ∀ u, Surface.smoothEigen O 1 u → ∃ P : SpectralFrame O k u,
      (∀ z, ContDiff ℝ ∞ (P.T z)) ∧ (∀ z x, x ∈ frontier O → P.T z x = 0)

/-- Raw first and second coefficient formulas for an arbitrary smooth pencil under a
normal graph. No eigenfunctions or minimality are required. The second formula is
used when the first volume derivative vanishes. -/
structure ShapeCoefficients (S : Surface O) (Y : Field d) (f : Scalar d)
    (P : Pencil O k) (A : ℝ → Bilin k) : Prop where
  initial : ∀ z w, A 0 z w = bulk O (P.T z) (P.T w)
  first : ∀ z r, deriv A 0 z r =
    bulk O (P.w Y z) (P.T r) + bulk O (P.T z) (P.w Y r) +
    flux S f (density (P.T z) (P.T r)) +
    pressure O * flux S f (fun _ => 1) * stiffness O (P.T z) (P.T r)
  secondDiag : flux S f (fun _ => 1) = 0 → ∀ t,
    second A t t =
      let u := P.T t
      let w := P.w Y t
      let v := P.v Y t
      bulk O w w + 2 * bulk O u v +
      2 * flux S f (density u w) + fluxRate S f (density u u) / 2 +
      pressure O * (fluxRate S f (fun _ => 1) / 2) * stiffness O u u

/-- Change of variables for arbitrary smooth Dirichlet pencils and a smooth normal velocity. -/
def ShapeLaw (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O) (Y : Field d) (f : Scalar d),
    Domain O → Smooth O → S.Tangent → ContDiff ℝ ∞ Y → ContDiff ℝ ∞ f →
    Deformation (variation Y) → (∀ x ∈ frontier O, Y x = f x • S.N x) →
    ∀ k (P : Pencil O k), ∃ M : MatrixPath O k realTrial (fun t => variation Y t '' O),
      ShapeCoefficients S Y f P M.A

end Multiplicity
