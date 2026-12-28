-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 2.10 - Derive Sobolev substitution on bounded open sets from the fixed diffeomorphism estimate.
module
public import Multiplicity.Inputs.Stack
public import Multiplicity.Proofs.Tests
public import Multiplicity.Proofs.Homothety
public import Multiplicity.Proofs.DerivativeTests
public import Multiplicity.Proofs.BuildConformal
public import Multiplicity.Proofs.Align
public import Multiplicity.Proofs.LocalPressure
public import Multiplicity.Proofs.PencilPath
public import Multiplicity.Proofs.WeakMatrix
public import Multiplicity.Proofs.WeakFrame
public import Multiplicity.Proofs.Analytic
public import Multiplicity.Proofs.FullStability
public import Multiplicity.Proofs.Hornik
public import Multiplicity.Proofs.TraceZero
public import Multiplicity.Proofs.CompleteCore
public import Multiplicity.Proofs.Composition
public import Multiplicity.Proofs.CloseGradient
public import Multiplicity.Proofs.WeakMode
public import Multiplicity.Proofs.SmoothFrame
public import Multiplicity.Proofs.StressParts
public import Multiplicity.Proofs.TestSelf

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set

variable {d k : ℕ} {O : Set (Space d)}

theorem domain_frontier (hd : 2 ≤ d) (ho : Domain O) : (frontier O).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨ho.2.2, ?_⟩
  intro he
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ho.2.1
  let i : Fin d := ⟨0, by omega⟩
  have hx := hC (EuclideanSpace.single i (C+1)) (by rw [he]; exact mem_univ _)
  have hbound : |C+1| ≤ C := by simpa using hx
  linarith only [hbound, le_abs_self (C+1)]

namespace Paper

/-- Lemma 2.1, conditional on fixed Sobolev substitution, weak identification and
approximation by ridge tests, at an isolated lower rank and normalized energy. -/
theorem weak (hd : 2 ≤ d) (_hj : 1 ≤ k) (ho : Candidate O k) (hk : Gap O k)
    (hr : RidgeDensity d) (hp : WeakIdentification d) (hchange : SobolevSubstitution d)
    (u : Scalar d) (hu : UnitMode O 1 u) : Stationary O u ∧ Isotropic O u := by
  have htr (Y) (hY : RidgeField Y) : Transport O k realTrial u Y := by
    obtain ⟨T⟩ := weak_frame hd hp O k ho.1 hk u hu
    obtain ⟨P⟩ := T.weak_matrix hd ho.1 hchange (ridge_smooth hY) (ridge_family hY)
    exact transport_of_pullback hk P
  have hs := stress_identity ho hk hu (ridge_separation hr) htr
  exact ⟨hs, isotropy_of_stationary hd ho.1 (unit_energy O u ho.1 hu) hs⟩

theorem smooth_tests (hd : 2 ≤ d) (ho : Candidate O k) (hk : Gap O k)
    (hsm : Smooth O) (hr : LocalMin O k ∨ (Convex ℝ O ∧ AnalyticBoundary O ∧ GeometryInputs d ∧
      ∀ u, UnitMode O 1 u → Stationary O u))
    (S : Surface O) (G : Geometry S) (htan : S.Tangent)
    (hEq : ∀ a u, Surface.smoothEigen O a u → ClassicalEquation O u a)
    (hFred : ∀ j, (∀ l, shift O l = 0 ↔ l = j) → Fredholm G.F j)
    (hext : SmoothExtension d) (hshape : ShapeLaw d) :
    (∀ l, shift O l = 0 ↔ l = k) ∧ S.PressureLaw (G.F.mode k).val ∧ Stable G.F := by
  have pressure_all (u) (hu : Surface.smoothEigen O 1 u) : S.PressureLaw u := by
    have hc := Surface.classical_data htan hu (hEq _ _ hu)
    rcases hr with hl | ⟨_,_,_,hw⟩
    · exact local_pressure hd ho.1 hsm hl hk hu hc htan hext hshape
    exact S.pressure_law ho.1 u hu.2.1 (hw u hu.1) (stress_boundary ho.1 hu hc)
  have hz := G.simple hd ho.1 hk (domain_frontier hd ho.1) pressure_all
  have hu := G.modes k
  rw [hk.2] at hu
  have hp := pressure_all _ hu
  have hs : Stable G.F := by
    rcases hr with hl|⟨hv,ha,A,_⟩
    · exact G.local_stable hd ho.1 hsm hl hk
        (Surface.classical_data htan hu (hEq _ _ hu)) hp htan hext hshape
    exact G.stack_stable hd ho hv ha hk (Surface.classical_data htan hu (hEq _ _ hu)) hp
      htan hext hshape (hFred k hz) A
  exact ⟨hz,hp,hs⟩

/-- Proposition 2.2 on a normalized domain with a smooth boundary, or an analytic
convex boundary in the stack case. Includes the passage to all finite-energy tests. -/
theorem stability (hd : 2 ≤ d) (hj : 1 ≤ k) (ho : Candidate O k) (hk : Gap O k)
    (hsm : Smooth O) (hr : Regime O k) (B : Background d) (A : StackInputs d)
    (W : WeakIdentification d) (H : SmoothApproximation d) :
    ∃ S : Surface O, S.Stability := by
  obtain ⟨S,G,htan,_,hEq,hFred⟩ := B.smooth O ho.1 hsm
  have hs := shape_law d (realize_pencil hd A.restriction (reynolds d)) (reynolds d)
  have hw (v : Scalar d) (h : UnitMode O 1 v) : Stationary O v :=
    (weak hd hj ho hk B.approximation W A.substitution v h).1
  obtain ⟨hz,_,ht⟩ := smooth_tests hd ho hk hsm
    (hr.imp_right fun h => ⟨h.1,h.2,A.geometry,hw⟩) S G htan hEq hFred
    (extend_smooth hd B.smooth) hs
  exact ⟨S,G.full_stable hd ho.1 hsm hk (hFred k hz) ht H⟩

theorem exclude (hd : 2 ≤ d) (ho : Candidate O k) (hk : Gap O k)
    (hsm : Smooth O) (hr : LocalMin O k ∨ (Convex ℝ O ∧ AnalyticBoundary O ∧ GeometryInputs d ∧
      ∀ u, UnitMode O 1 u → Stationary O u))
    (B : SmoothTheory d) (hext : SmoothExtension d) (hshape : ShapeLaw d) : False := by
  obtain ⟨S,G,htan,hP,hEq,hFred⟩ := B O ho.1 hsm
  have hu := G.modes k
  rw [hk.2] at hu
  obtain ⟨hz,hp,hs⟩ := smooth_tests hd ho hk hsm hr S G htan hEq hFred hext hshape
  have hw := stress_of_pressure ho.1 hu (Surface.classical_data htan hu (hEq _ _ hu)) hp
  have hi := isotropy_of_stationary hd ho.1 (unit_energy _ _ ho.1 hu.1) hw
  obtain ⟨L⟩ := geometry_frame (k := k) G hd ho.1
  have hdata (l) := Surface.classical_data htan (G.modes l) (hEq _ _ (G.modes l))
  let T := G.derivative_tests ho.1 hk hP L hdata hp
  exact Geometry.geometric_exclusion hd ho.1 hk hz (hFred k hz) hs hi hw T
    (fun he => ⟨G.conformal_tests he ho.1 hk.2
      (Surface.classical_data htan hu (hEq _ _ hu)) hp T⟩)

/-- Theorem 1.1, reduction on the actual smooth local minimizers. The remaining
analytical obligations are stated independently of the equality of ranks. -/
theorem smooth_with_forms (B : ∀ d, 2 ≤ d → SmoothTheory d)
    (L : ∀ d, 2 ≤ d → ZeroTraceRestriction d) :
    SmoothClaim := by
  intro d k hd hj O ho hs hl
  have h := ordered hd ho (Nat.sub_le k 1)
  refine le_antisymm (le_of_not_gt ?_) h
  intro hg
  have hc : Candidate O k := ⟨ho, Or.inl ⟨hs,hl⟩⟩
  obtain ⟨U,hU,hk,hm⟩ := normalize (homothety d hd) hc (eig_pos hd ho k) hg
  obtain ⟨hs',hl'⟩ := hm ⟨hs,hl⟩
  exact exclude hd hU hk hs' (Or.inl hl') (B d hd) (extend_smooth hd (B d hd))
    (shape_law d (realize_pencil hd (L d hd) (reynolds d)) (reynolds d))

/-- Theorem 1.2, reduction with convexity only on the candidate. The proof additionally
uses weak-mode identification, the regularity inputs and the static geometric and Sobolev data. -/
theorem stack_with_forms (B : ∀ d, 2 ≤ d → Background d) (A : ∀ d, 2 ≤ d → StackInputs d)
    (W : ∀ d, 2 ≤ d → WeakIdentification d) (R : ∀ d, 2 ≤ d → BoundaryTheory d) :
    StackClaim := by
  intro d k hd hj O ho hv hm
  have h := ordered hd ho (Nat.sub_le k 1)
  refine le_antisymm (le_of_not_gt ?_) h
  intro hg
  have hc : Candidate O k := ⟨ho, Or.inr ⟨hv,hm⟩⟩
  obtain ⟨U,hU,hk,_⟩ := normalize (homothety d hd) hc (eig_pos hd ho k) hg
  have hb := B d hd
  have ha := A d hd
  have hshape := shape_law d (realize_pencil hd ha.restriction (reynolds d)) (reynolds d)
  rcases hU.2 with hl | ⟨hv', _⟩
  · exact exclude hd hU hk hl.1 (Or.inl hl.2) hb.smooth (extend_smooth hd hb.smooth) hshape
  have hw (v : Scalar d) (h : UnitMode U 1 v) : Stationary U v :=
    (weak hd hj hU hk hb.approximation (W d hd) ha.substitution v h).1
  have han := stationary_analytic hd hU.1 hv' hk hb.smooth (R d hd) (W d hd) hw
  exact exclude hd hU hk (analytic_smooth han)
    (Or.inr ⟨hv',han,ha.geometry,hw⟩)
    hb.smooth (extend_smooth hd hb.smooth) hshape

/-- Theorem 1.1 given the smooth spectral, elliptic and boundary calculus data. -/
theorem smooth (B : ∀ d, 2 ≤ d → SmoothTheory d) :
    SmoothClaim :=
  smooth_with_forms B fun d _ => included_zero (DirichletCore.actual_family d) (smoothZero d)

/-- Theorem 1.2 under the smooth background, scalar sine approximation
and the explicit geometric and elliptic inputs. -/
theorem stack (B : ∀ d, 2 ≤ d → SmoothTheory d)
    (H : ∀ d, 2 ≤ d → ScalarHornik d) (A : ∀ d, 2 ≤ d → GeometryInputs d)
    (R : ∀ d, 2 ≤ d → BoundaryTheory d) : StackClaim := by
  refine stack_with_forms (fun d hd => ⟨ridge_density_of_scalar_hornik hd (H d hd),B d hd⟩)
    (fun d hd => ?_) (fun d hd => weakIdentification hd) R
  have hf := DirichletCore.actual_family d
  exact ⟨⟨included_change hf (dirichletComposition d),included_zero hf (smoothZero d)⟩,A d hd⟩

end Paper
end Multiplicity
