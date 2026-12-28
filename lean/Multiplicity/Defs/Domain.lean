-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 2.10 - State the Sobolev nullity criterion for compact targets covered by countably many compact pieces.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff BigOperators InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Scalar (d : ℕ) := Space d → ℝ

abbrev Field (d : ℕ) := Space d → Space d

variable {d k m : ℕ} {O : Set (Space d)}

/-- The paper always takes the volume of a bounded nonempty open set. -/
def Domain (O : Set (Space d)) : Prop := IsOpen O ∧ Bornology.IsBounded O ∧ O.Nonempty

/-- A local defining function, whose negative side is the domain. -/
def Smooth (O : Set (Space d)) : Prop :=
  ∀ x ∈ frontier O, ∃ f : Scalar d, ContDiffAt ℝ ∞ f x ∧ f x = 0 ∧
    fderiv ℝ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ O ↔ f y < 0

/-- Real analytic regular defining functions at all points of the frontier. -/
def AnalyticBoundary (O : Set (Space d)) : Prop :=
  ∀ x ∈ frontier O, ∃ f : Scalar d, AnalyticAt ℝ f x ∧ f x = 0 ∧
    fderiv ℝ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ O ↔ f y < 0

/-- Real smooth test functions with compact support inside O. -/
def trials (O : Set (Space d)) : Submodule ℝ (Scalar d) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ O}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩ =>
    ⟨ha.add hd, hb.add he, (tsupport_add _ _).trans (union_subset hc hf)⟩
  smul_mem' := fun c _ ⟨ha,hb,hc⟩ => ⟨contDiff_const.smul ha, hb.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hc⟩

def energy (u : Scalar d) : ℝ :=
  ∫ x, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

def mass (u : Scalar d) : ℝ := ∫ x, (u x) ^ 2

/-- Positive Dirichlet eigenvalue of rank k+1, counting multiplicity, on a domain in d ≥ 1. -/
def eig (O : Set (Space d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Scalar d), V ≤ trials O ∧
    Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- Scale invariant cost for rank k+1. -/
def cost (O : Set (Space d)) (k : ℕ) : ℝ := volume.real O ^ ((2:ℝ) / d) * eig O k

/-- A smooth family of ambient diffeomorphisms based at the identity, defined near time zero.
Only its germ in the parameter is used. -/
def Deformation (F : ℝ → Field d) : Prop :=
  F 0 = id ∧ ∃ G : ℝ → Field d, ∀ᶠ t in 𝓝 (0 : ℝ),
    Function.LeftInverse (G t) (F t) ∧ Function.RightInverse (G t) (F t) ∧
    ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x) ∧
         ContDiffAt ℝ ∞ (Function.uncurry G) (t,x)

/-- The neighborhood of zero may depend on the family. -/
def LocalMin (O : Set (Space d)) (k : ℕ) : Prop :=
  ∀ F : ℝ → Field d, Deformation F → ∀ᶠ t in 𝓝 (0 : ℝ), cost O k ≤ cost (F t '' O) k

/-- A stack has convex or empty sections at almost every height in some unit direction.
The witnessing direction can vary with the competitor. -/
def Stack (O : Set (Space d)) : Prop :=
  ∃ e : Space d, ‖e‖ = 1 ∧ ∀ᵐ s : ℝ ∂volume, Convex ℝ (O ∩ {x | ⟪e, x⟫_ℝ = s})

/-- Compare globally with every bounded nonempty open stack. -/
def StackMin (O : Set (Space d)) (k : ℕ) : Prop :=
  ∀ U : Set (Space d), Domain U → Stack U → cost O k ≤ cost U k

/-- Theorem 1.1 at rank k+1, for k ≥ 1. -/
def SmoothClaim : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → ∀ O : Set (Space d),
    Domain O → Smooth O → LocalMin O k → eig O k = eig O (k-1)

/-- Theorem 1.2 at rank k+1, for k ≥ 1. -/
def StackClaim : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → ∀ O : Set (Space d),
    Domain O → Convex ℝ O → StackMin O k → eig O k = eig O (k-1)

/-- Classical gradient on the open set, used only on functions smooth in its interior. -/
def grad (u : Scalar d) (x : Space d) : Space d := gradient u x

def l2 (O : Set (Space d)) (u v : Scalar d) : ℝ := ∫ x in O, u x * v x

def stiffness (O : Set (Space d)) (u v : Scalar d) : ℝ :=
  ∫ x in O, ⟪grad u x, grad v x⟫_ℝ

/-- An interior smooth representative in H¹, with no boundary smoothness required. -/
def InteriorH1 (O : Set (Space d)) (u : Scalar d) : Prop :=
  ContDiffOn ℝ ∞ u O ∧ MemLp u 2 (volume.restrict O) ∧
  MemLp (grad u) 2 (volume.restrict O)

/-- Zero trace in the sense of approximation by smooth functions supported compactly inside O. -/
def Dirichlet (O : Set (Space d)) (u : Scalar d) : Prop :=
  InteriorH1 O u ∧ ∀ ε : ℝ, 0 < ε → ∃ v ∈ trials O,
    (∫ x in O, (u x - v x)^2) + (∫ x in O, ‖grad u x - grad v x‖^2) < ε

/-- Weak solution tested on the smooth core. -/
def Solves (O : Set (Space d)) (u : Scalar d) (a : ℝ) : Prop :=
  InteriorH1 O u ∧ ∀ v ∈ trials O, stiffness O u v = a * l2 O u v

/-- A real normalized Dirichlet mode at energy a. -/
def UnitMode (O : Set (Space d)) (a : ℝ) (u : Scalar d) : Prop :=
  Dirichlet O u ∧ Solves O u a ∧ l2 O u u = 1

def divField (Y : Field d) (x : Space d) : ℝ :=
  LinearMap.trace ℝ (Space d) (fderiv ℝ Y x).toLinearMap

/-- Smooth extensions of the outward unit normal and its surface divergence.
The surface measure is fixed by the divergence theorem. -/
structure Surface (O : Set (Space d)) where
  N : Field d
  area : Measure (Space d)
  finite : IsFiniteMeasure area
  support : ∀ᵐ x ∂area, x ∈ frontier O
  smooth : ContDiff ℝ ∞ N
  unit : ∀ x ∈ frontier O, ‖N x‖ = 1
  outward : ∀ x ∈ frontier O, ∀ᶠ t in 𝓝[>] (0:ℝ), x - t • N x ∈ O ∧ x + t • N x ∉ closure O
  gauss : ∀ Y : Field d, ContDiff ℝ ∞ Y →
    (∫ x in O, divField Y x) = ∫ x, ⟪N x,Y x⟫_ℝ ∂area
  positive : ∀ U, IsOpen U → (U ∩ frontier O).Nonempty → 0 < area U

namespace Surface
variable (S : Surface O)

/-- Sum of principal curvatures with the outward orientation. -/
def H (x : Space d) := divField S.N x - ⟪S.N x, fderiv ℝ S.N x (S.N x)⟫_ℝ

/-- The trace is characterized up to almost-everywhere equality by integration by parts. -/
def Trace (w b : Scalar d) : Prop :=
  MemLp b 2 S.area ∧ ∀ Y : Field d, ContDiff ℝ ∞ Y →
    (∫ x, b x * ⟪S.N x, Y x⟫_ℝ ∂S.area) =
      ∫ x in O, ⟪grad w x, Y x⟫_ℝ + w x * divField Y x

def boundaryTerm (b c : Scalar d) := ∫ x, S.H x * b x * c x ∂S.area

/-- Dirichlet representative extended smoothly through the boundary. -/
def smoothEigen (O : Set (Space d)) (a : ℝ) (u : Scalar d) : Prop :=
  UnitMode O a u ∧ ContDiff ℝ ∞ u ∧ ∀ x ∈ frontier O, u x = 0

/-- Strict curvature at `x` means that the derivative of the normal has positive
quadratic form on every nonzero vector perpendicular to `S.N x`. -/
def curved (x : Space d) : Prop :=
  ∀ v : Space d, v ≠ 0 → ⟪v, S.N x⟫_ℝ = 0 → 0 < ⟪v, fderiv ℝ S.N x v⟫_ℝ

/-- Ordinary tangency of the hyperplane perpendicular to N. A smooth function
locally zero on the surface has zero derivative in tangent directions. -/
def Tangent (S : Surface O) : Prop :=
  ∀ f : Scalar d, ContDiff ℝ ∞ f → ∀ x ∈ frontier O,
    (∀ᶠ y in 𝓝[frontier O] x, f y = 0) →
      ∀ v, ⟪S.N x,v⟫_ℝ = 0 → fderiv ℝ f x v = 0

end Surface

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric form with a Dirichlet test subspace and a family of modes with shifted
eigenvalues t. The pairing expands in the Dirichlet argument. -/
structure FormSpectrum (V : Type*) [AddCommGroup V] [Module ℝ V] (t : ℕ → ℝ) where
  R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  dir : Submodule ℝ V
  mode : ℕ → V
  coeff : ℕ → V →ₗ[ℝ] ℝ
  symm : ∀ z v, R z v = R v z
  mem : ∀ i, mode i ∈ dir
  orth : ∀ i l, coeff i (mode l) = if l = i then 1 else 0
  eigen : ∀ l v, v ∈ dir → R (mode l) v = t l * coeff l v
  expansion : ∀ z v, v ∈ dir →
    HasSum (fun l => R z (mode l) * coeff l v) (R z v)

/-- Dirichlet solvability for `F.R z (F.mode j) = 0`, used at simple resonance in `SmoothTheory`. -/
def Fredholm {t : ℕ → ℝ} (F : FormSpectrum V t) (j : ℕ) : Prop :=
  ∀ z, F.R z (F.mode j) = 0 → ∃ v ∈ F.dir, ∀ y ∈ F.dir, F.R v y = F.R z y

end

/-- Smooth real functions on the ambient space. The form below may have a kernel
from functions which vanish on the domain, which causes no problem. -/
def ambient (d : ℕ) : Submodule ℝ (Scalar d) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Space d => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro u v hu hv
    change ContDiff ℝ ∞ u at hu
    change ContDiff ℝ ∞ v at hv
    exact hu.add hv
  smul_mem' a v h := by
    change ContDiff ℝ ∞ v at h
    exact contDiff_const.smul h

abbrev SmoothField (d : ℕ) := ↥(ambient d)

def shift (O : Set (Space d)) (l : ℕ) := eig O l - 1

/-- A geometric realization of the shifted form. All entries are evaluated on actual
smooth functions and the Dirichlet subspace is defined by vanishing on the frontier. -/
structure Geometry (S : Surface O) where
  F : FormSpectrum (SmoothField d) (shift O)
  form : ∀ w v, F.R w v = stiffness O w.val v.val - l2 O w.val v.val +
    S.boundaryTerm w.val v.val
  coeff : ∀ l w, F.coeff l w = l2 O (F.mode l).val w.val
  zero : ∀ w, w ∈ F.dir ↔ ∀ x ∈ frontier O, w.val x = 0
  modes : ∀ l, Surface.smoothEigen O (eig O l) (F.mode l).val
  pair : ∀ i l, i ≠ l → eig O i = eig O l →
    Surface.smoothEigen O (eig O i) (fun x => ((F.mode i).val x + (F.mode l).val x)/Real.sqrt 2)
  trace : ∀ w : SmoothField d, S.Trace w.val w.val
  h1 : ∀ w : SmoothField d, InteriorH1 O w.val

namespace Geometry
variable {S : Surface O} (G : Geometry S)

/-- Parseval on smooth representatives of the ambient space. -/
def Parseval : Prop :=
  ∀ u v, HasSum (fun i => G.F.coeff i u * G.F.coeff i v) (l2 O u.val v.val)

end Geometry

def Lap (u : Scalar d) : Scalar d := divField (grad u)

/-- Classical interior equation for an eigenfunction with an ambient smooth extension. -/
def ClassicalEquation (O : Set (Space d)) (u : Scalar d) (a : ℝ) : Prop :=
  ∀ x ∈ O, Lap u x = -a * u x

/-- Smooth-domain spectral and surface data. These include the form expansion on
zero-trace tests and smooth solvability of the inhomogeneous resonant equation. -/
def SmoothTheory (d : ℕ) : Prop :=
  ∀ O : Set (Space d), Domain O → Smooth O →
    ∃ (S : Surface O) (G : Geometry S), S.Tangent ∧ G.Parseval ∧
      (∀ a u, Surface.smoothEigen O a u → ClassicalEquation O u a) ∧
      ∀ k : ℕ, (∀ l, shift O l = 0 ↔ l = k) → Fredholm G.F k

/-- A smooth function zero on the frontier belongs to the closure of the
interior smooth core in the energy norm. -/
def SmoothZero (d : ℕ) : Prop :=
  ∀ O : Set (Space d), Domain O → ∀ u : Scalar d, ContDiff ℝ ∞ u →
    (∀ x ∈ frontier O, u x = 0) → Dirichlet O u

/-- A smooth ambient diffeomorphism transports interior-smooth members of the
H¹ closure of the test functions on each bounded nonempty open set. -/
def DirichletComposition (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (e : Space d ≃ₜ Space d), Domain O → ContDiff ℝ ∞ e →
    ContDiff ℝ ∞ e.symm → ∀ u, Dirichlet O u → Dirichlet (e '' O) (u ∘ e.symm)

def hornikWave (a : Space d) (θ : ℝ) (x : Space d) :=
  Real.sin (⟪a,x⟫_ℝ + θ)

/-- Scalar derivative approximation by finite linear combinations of sine waves. -/
def ScalarHornik (d : ℕ) : Prop :=
  ∀ (K : Set (Space d)), IsCompact K → ∀ (u : Scalar d), ContDiff ℝ ∞ u →
    ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (a : Fin n → Space d) (θ c : Fin n → ℝ),
        ∀ x ∈ K, ‖fderiv ℝ u x -
          ∑ j, c j • fderiv ℝ (hornikWave (a j) (θ j)) x‖ ≤ ε

abbrev Cylinder (d : ℕ) := ℝ × Space d

abbrev Path (d : ℕ) := Cylinder d → ℝ

def timeUnit (d : ℕ) : Cylinder d := (1,0)

def timeD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cylinder d → E) (p : Cylinder d) : E := fderiv ℝ F p (timeUnit d)

def slice (F : Path d) (t : ℝ) : Scalar d := fun x => F (t,x)

abbrev DoubleChart (d : ℕ) := Space (d-1) × Space (d-1)

def chartMeasure (A : Set (Space (d-1))) : Measure (DoubleChart d) :=
  (volume.restrict A).prod (volume.restrict A)

def firstDif (d : ℕ) (a : Scalar (d-1)) (z : DoubleChart d) :=
  |a z.1 - a z.2| / ‖z.1 - z.2‖ ^ d

def secondDif (d : ℕ) (a : Scalar (d-1)) (z : DoubleChart d) :=
  (a z.1 - a z.2)^2 / ‖z.1 - z.2‖ ^ d

/-- Brezis, How to recognize constant functions, Proposition 1, in dimension d-1. -/
def CriticalRigidity (d : ℕ) : Prop :=
  ∀ A : Set (Space (d-1)), IsOpen A → IsConnected A → ∀ f : Scalar (d-1),
    Measurable f → Integrable (firstDif d f) (chartMeasure (d := d) A) →
    ∃ a : ℝ, ∀ᵐ x ∂(volume.restrict A), f x = a

/-- Surface measure and outward supporting normals of a convex body.
The divergence formula fixes the normalization of the measure. -/
structure ConvexSurface (O : Set (Space d)) where
  N : Field d
  area : Measure (Space d)
  finite : IsFiniteMeasure area
  normal : Measurable N
  support : ∀ᵐ x ∂area, x ∈ frontier O
  unit : ∀ᵐ x ∂area, ‖N x‖ = 1
  planes : ∀ᵐ x ∂area, ∀ y ∈ O, ⟪N x, y-x⟫_ℝ ≤ 0
  gauss : ∀ Y : Field d, ContDiff ℝ ∞ Y →
    (∫ x in O, divField Y x) = ∫ x, ⟪N x,Y x⟫_ℝ ∂area

/-- A measurable map transfers almost-everywhere statements between an open connected
set and a boundary patch. Each component of `g ∘ coord` has finite fractional seminorm. -/
structure TracePatch (S : ConvexSurface O) (g : Field d) (p : Space d) (r : ℝ) where
  A : Set (Space (d-1))
  V : Set (Space d)
  coord : Space (d-1) → Space d
  measurable : Measurable coord
  connected : IsConnected A
  opened : IsOpen A
  neigh : V ∈ 𝓝 p
  openV : IsOpen V
  small : V ⊆ ball p r
  transfer : ∀ P : Space d → Prop, (∀ᵐ x ∂(S.area.restrict V), P x) ↔
    ∀ᵐ y ∂(volume.restrict A), P (coord y)
  fractional : ∀ e : Space d, Integrable (secondDif d (fun y => ⟪e,g (coord y)⟫_ℝ))
    (chartMeasure (d := d) A)

/-- A function and its gradient, for use in the product and trace rules. -/
def firstJet (u : Scalar d) (x : Space d) : Cylinder d := (u x,grad u x)

/-- Second Green identity, Sobolev trace, and Gauss formula on products of H¹ functions.
The smooth flux is a sum of a constant and a homogeneous quadratic in the function
and gradient. The scalar comparison principle is used on linear combinations. -/
structure ConvexData (S : ConvexSurface O) (u a : Scalar d) : Prop where
  pde : ClassicalEquation O u 1
  measurable : Measurable a
  square : MemLp a 2 S.area
  chart : ∀ p ∈ frontier O, ∀ r : ℝ, 0 < r →
    Nonempty (TracePatch S (fun x => a x • S.N x) p r)
  green : ∀ q : Scalar d, ContDiff ℝ ∞ q →
    (∫ x in O, u x * Lap q x) = -(∫ x in O, u x * q x) - ∫ x, a x * q x ∂S.area
  gauss : ∀ F : Space d × Cylinder d → Space d, ContDiff ℝ ∞ F →
    (∀ x z (t : ℝ), F (x,t • z) = F (x,0) + t^2 • (F (x,z) - F (x,0))) →
    (∫ x in O, divField (fun y => F (y,firstJet u y)) x) =
      ∫ x, ⟪S.N x,F (x,(0,a x • S.N x))⟫_ℝ ∂S.area
  comparison : ∀ (F : Space d × Cylinder d → ℝ) (b : Scalar d),
    ContDiff ℝ ∞ F → (∀ x z (t : ℝ), F (x,t • z) = t * F (x,z)) →
    ContDiff ℝ ∞ b → (∀ᵐ x ∂S.area, b x ≤ F (x,(0,a x • S.N x))) →
    (∀ x ∈ O, Lap (fun y => F (y,firstJet u y)) x ≤ Lap b x) →
    ∀ x ∈ O, b x ≤ F (x,firstJet u x)

/-- On bounded convex domains, bounded normalized Dirichlet modes of energy one
have the trace data, integral identities and comparison principle in `ConvexData`. -/
def ConvexElliptic (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (u : Scalar d), Domain O → Convex ℝ O → UnitMode O 1 u →
    (∃ C, ∀ x ∈ O, |u x| ≤ C) → ∃ (S : ConvexSurface O) (a : Scalar d), ConvexData S u a

/-- Compactly supported tests on the product of the ball of radius r and (-r,r). -/
def CylinderTest (p : Space d) (r : ℝ) (q : Path d) : Prop :=
  ContDiff ℝ ∞ q ∧ tsupport q ⊆ (Ioo (-r) r ×ˢ ball p r)

/-- Weak equation `Δ(1_O W) = Q dS` in the open cylinder for the zero extension of `W` from `O`.
The source lies on the lateral boundary. The spatial and time derivatives appear separately. -/
def CylinderEquation {O : Set (Space d)} (S : ConvexSurface O) (p : Space d) (r : ℝ)
    (W Q : Path d) : Prop :=
  ∀ q : Path d, CylinderTest p r q →
    (∫ t : ℝ, ((∫ x in O, W (t,x) * Lap (slice q t) x) -
      ∫ x, Q (t,x) * q (t,x) ∂S.area)) =
    -(∫ t : ℝ, ∫ x in O, W (t,x) * timeD (timeD q) (t,x))

def SmoothCylinder (O : Set (Space d)) (p : Space d) : Prop :=
  ∃ F : Path d, ContDiffAt ℝ ∞ F (0,p) ∧ fderiv ℝ F (0,p) ≠ 0 ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),p), (z.2 ∈ O ↔ F z < 0) ∧ (z.2 ∈ frontier O → F z = 0)

/-- Domingo-Pasarin and Ros-Oton, arXiv 2601.20493v2, Theorem 1.2, with
zero volume source. Use the local version on a cylinder inside a bounded convex
product, for separated H¹ functions with zero extension. -/
def HarmonicBoundary (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : ConvexSurface O) (p : Space d) (r : ℝ),
    Domain O → Convex ℝ O → p ∈ frontier O → 0 < r →
    ∀ (u : Scalar d) (k : ℝ → ℝ) (Q : Path d), Dirichlet O u → ContDiff ℝ ∞ k →
    ContDiff ℝ ∞ Q → (∀ z, 0 < Q z) →
    (∀ z ∈ (Ioo (-r) r ×ˢ ball p r), 0 ≤ k z.1 * O.indicator u z.2) →
    CylinderEquation S p r (fun z => k z.1 * u z.2) Q → SmoothCylinder O p

/-- Kinderlehrer and Nirenberg, Theorem 2(iii), for the analytic Helmholtz
equation and the gradient norm constraint on an already smooth boundary. -/
def AnalyticUpgrade (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (u : Scalar d) (c : ℝ), Domain O → Smooth O →
    ContDiff ℝ ∞ u → ClassicalEquation O u 1 → 0 < c →
    (∀ x ∈ frontier O, u x = 0 ∧ ‖grad u x‖^2 = c) → AnalyticBoundary O

/-- The external regularity results used on convex domains. None has a minimum,
a stress hypothesis or an eigenvalue multiplicity condition. -/
structure BoundaryTheory (d : ℕ) : Prop where
  elliptic : ConvexElliptic d
  rigidity : CriticalRigidity d
  harmonic : HarmonicBoundary d
  analytic : AnalyticUpgrade d

/-- Smooth signed distance data along the frontier. -/
def SignedDistance (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O), Domain O → Smooth O →
    S.Tangent ∧ ∃ f : Scalar d, ContDiff ℝ ∞ f ∧
      ∀ x ∈ frontier O, f x = 0 ∧ grad f x = S.N x ∧
        fderiv ℝ (grad f) x (S.N x) = 0 ∧
        ∀ᶠ y in 𝓝 x, y ∈ closure O ↔ f y ≤ 0

def localConvex (K : Set (Space d)) (x : Space d) :=
  ∃ r : ℝ, 0 < r ∧ Convex ℝ (ball x r ∩ K)

/-- The Tietze–Nakajima theorem in the compact case. -/
def LocalToGlobal (d : ℕ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → IsPreconnected K →
    (∀ p ∈ K, localConvex K p) → Convex ℝ K

def appError (O : Set (Space d)) (u v : Scalar d) : ℝ :=
  (∫ x in O, (u x-v x)^2) + (∫ x in O, ‖grad u x-grad v x‖^2)

/-- A bi-Lipschitz parametrization by a subset of Euclidean space. -/
def chartBounds (A : Set (Space m)) (φ : Space m → Space d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ A, ∀ y ∈ A,
    dist (φ x) (φ y) ≤ C * dist x y ∧ dist x y ≤ C * dist (φ x) (φ y)

/-- Bilinear pairing continuity for the volume and boundary forms on a bounded
smooth set. The surface part uses only the L² trace inequality. -/
def PairContinuity (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O), Domain O → Smooth O →
    ∀ (Z W : ℕ → SmoothField d) (z w : SmoothField d),
    Tendsto (fun i => appError O z.val (Z i).val) atTop (𝓝 0) →
    Tendsto (fun i => appError O w.val (W i).val) atTop (𝓝 0) →
      Tendsto (fun i => stiffness O (Z i).val (W i).val) atTop (𝓝 (stiffness O z.val w.val)) ∧
      Tendsto (fun i => l2 O (Z i).val (W i).val) atTop (𝓝 (l2 O z.val w.val)) ∧
      Tendsto (fun i => S.boundaryTerm (Z i).val (W i).val) atTop
        (𝓝 (S.boundaryTerm z.val w.val))

/-- Second-order necessary condition at a constrained maximum on a smooth closed
domain, in terms of the outward normal and its derivative. -/
def BoundaryMaximum (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O) (f : Scalar d), Domain O → Smooth O →
    ContDiff ℝ ∞ f → ∀ x ∈ closure O, IsMaxOn f (closure O) x → grad f x ≠ 0 →
    x ∈ frontier O ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Space d, ⟪v,S.N x⟫_ℝ = 0 →
      ⟪v,fderiv ℝ (grad f) x v⟫_ℝ ≤ c * ⟪v,fderiv ℝ S.N x v⟫_ℝ

/-- A bi-Lipschitz chart `φ` onto `B ∩ V` in which the scalar pullback `f ∘ φ` is real analytic. -/
structure AnalyticPatch (B : Set (Space d)) (f : Scalar d) (p : Space d) where
  A : Set (Space (d-1))
  V : Set (Space d)
  φ : Space (d-1) → Space d
  connected : IsConnected A
  openA : IsOpen A
  openV : IsOpen V
  center : p ∈ V
  cont : ContinuousOn φ A
  bounds : chartBounds A φ
  onto : φ '' A = B ∩ V
  analytic : AnalyticOnNhd ℝ (f ∘ φ) A

/-- On a convex domain with analytic boundary, a continuous scalar function
vanishes on the boundary exactly where strict curvature fails. Its expressions
in the local bi-Lipschitz charts are analytic. -/
def CurvatureCharts (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O), Domain O → Convex ℝ O → AnalyticBoundary O →
    ∃ g : Scalar d, Continuous g ∧
      (∀ x ∈ frontier O, g x = 0 ↔ ¬ S.curved x) ∧
      ∀ x ∈ frontier O, Nonempty (AnalyticPatch (frontier O) g x)

def regularZeros (A : Set (Space d)) (f : Scalar d) :=
  {x ∈ A | f x = 0 ∧ fderiv ℝ f x ≠ 0}

/-- Claim 2 in Mityagin, The Zero Set of a Real Analytic Function, in dimension d−1. -/
def Mityagin (d : ℕ) : Prop :=
  ∀ (A : Set (Space (d-1))) (f : Scalar (d-1)), IsOpen A → IsConnected A →
    AnalyticOnNhd ℝ f A → (∃ x ∈ A, f x ≠ 0) →
    ∃ g : ℕ → Scalar (d-1), (∀ i, AnalyticOnNhd ℝ (g i) A) ∧
      {x ∈ A | f x = 0} ⊆ ⋃ i, regularZeros A (g i)

/-- The local implicit function theorem on a smaller closed coordinate ball.
The image contains a relative neighborhood of the regular point. -/
def LevelCharts (d : ℕ) : Prop :=
  ∀ (A : Set (Space (d-1))) (f : Scalar (d-1)), IsOpen A → AnalyticOnNhd ℝ f A →
    ∀ x ∈ regularZeros A f, ∃ (φ : Space (d-2) → Space (d-1)) (r : ℝ), 0 < r ∧
      chartBounds (closedBall 0 r) φ ∧ φ '' closedBall 0 r ⊆ A ∧
      φ '' closedBall 0 r ∈ 𝓝[regularZeros A f] x

/-- For a compact K, no nonzero continuous real linear functional for the H¹ norm on the smooth
core is supported on K. This is the test-function formulation of (-1)-nullity. -/
def minusOneNull (K : Set (Space d)) : Prop :=
  ∀ L : ↥(trials (univ : Set (Space d))) →ₗ[ℝ] ℝ,
    (∃ C : ℝ, ∀ z, (L z)^2 ≤ C * (mass z.val + energy z.val)) →
    (∀ z, Disjoint (tsupport z.val) K → L z = 0) → ∀ z, L z = 0

/-- Chandler-Wilde, Hewett and Moiola, Lemma 3.10(xi),(xv),(vi) and Theorem 3.12.
The first clause uses that a closed bi-Lipschitz disk is Ahlfors regular in its
own dimension, or a singleton in dimension zero. -/
structure SobolevNullity (d : ℕ) : Prop where
  disk : ∀ (φ : Space (d-2) → Space d) (r : ℝ), 0 < r →
    chartBounds (closedBall 0 r) φ → minusOneNull (φ '' closedBall 0 r)
  countable : ∀ K : Set (Space d), IsCompact K → ∀ A : Set (Set (Space d)), A.Countable →
    K ⊆ ⋃₀ A → (∀ P ∈ A, IsCompact P ∧ minusOneNull P) → minusOneNull K
  dense : ∀ K : Set (Space d), IsCompact K → minusOneNull K →
    ∀ f : Scalar d, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ Z : ℕ → Scalar d, (∀ i, ContDiff ℝ ∞ (Z i) ∧ HasCompactSupport (Z i) ∧
      ∀ x ∈ K, x ∉ tsupport (Z i)) ∧
      Tendsto (fun i => appError univ f (Z i)) atTop (𝓝 0)

/-- External geometry, zero-set and trace results for the convex stability argument. -/
structure GeometryInputs (d : ℕ) : Prop where
  tietze : LocalToGlobal d
  distance : SignedDistance d
  curvature : CurvatureCharts d
  maximum : BoundaryMaximum d
  mityagin : Mityagin d
  levels : LevelCharts d
  nullity : SobolevNullity d
  pairings : PairContinuity d

end Multiplicity
