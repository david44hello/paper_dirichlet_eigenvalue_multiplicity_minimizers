-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Cancel all mixed entries against lower modes and identify the normalized quadratic term with Robin energy.
module
public import Multiplicity.Proofs.NormalCancellation
public import Multiplicity.Proofs.WeakTest
public import Multiplicity.Proofs.MatrixSecond
public import Multiplicity.Proofs.FirstChange

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
namespace ShapeCoefficients
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}
  {u w f : Scalar d} {Y : Field d} {P : Pencil O k} {A : ℝ → Bilin k}

theorem first_vanish (H : ShapeCoefficients S Y f P A)
    (ho : Domain O) (hu : Surface.smoothEigen O 1 u) (hc : ClassicalData S u 1)
    (hw : Solves O w 1) (hY : ContDiff ℝ ∞ Y) (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (hmean : (∫ x, f x ∂S.area) = 0) (hT : P.T (lastVec k) = u)
    (hw' : P.w Y (lastVec k) = w) (z : Coeff k) (hz : Dirichlet O (P.T z)) :
    deriv A 0 z (lastVec k) = 0 := by
  have hf : flux S f (fun _ => 1) = 0 := by simpa [flux] using hmean
  rw [H.first, hT, hw', bulk_symm O (P.T z), weak_test ho hw hz,
    hf, mul_zero, zero_mul, add_zero, add_zero]
  exact mixed_cancellation ho hu hc (P.Treg z) (P.Jreg z) (P.Jzero z) hY hvel

theorem second_robin (H : ShapeCoefficients S Y f P A)
    (ho : Domain O) (hu : Surface.smoothEigen O 1 u) (hc : ClassicalData S u 1)
    (hp : S.PressureLaw u) (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f)
    (hY : ContDiff ℝ ∞ Y) (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (hmean : (∫ x, f x ∂S.area) = 0) (hT : P.T (lastVec k) = u)
    (hw' : P.w Y (lastVec k) = w) :
    second A (lastVec k) (lastVec k) = S.robin w (S.speedTrace u f) := by
  have hf0 : flux S f (fun _ => 1) = 0 := by simpa [flux] using hmean
  have h := H.secondDiag hf0 (lastVec k)
  have hen : stiffness O u u = 1 := (unit_energy O u ho hu.1).trans hu.1.2.2
  dsimp only [Pencil.v] at h
  rw [hT, hw', hen, motion_flux_cancel hu hc hp] at h
  have hb := bulk_cancel ho hu hc hw hf hY hvel
  change second A (lastVec k) (lastVec k) =
    bulk O w w + S.boundaryTerm (S.speedTrace u f) (S.speedTrace u f)
  linarith only [h, hb]

end ShapeCoefficients

theorem smooth_speed_sign {d k : ℕ} {O : Set (Space d)} {S : Surface O}
    {u w f : Scalar d} {Y : Field d}
    (hd : 2 ≤ d) (ho : Domain O) (hs : Smooth O) (hk : Gap O k)
    (hu : Surface.smoothEigen O 1 u) (hc : ClassicalData S u 1)
    (hp : S.PressureLaw u)
    (hw : Solves O w 1) (hw' : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f)
    (hY : ContDiff ℝ ∞ Y) (hdef : Deformation (variation Y))
    (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (hmean : (∫ x, f x ∂S.area) = 0) (hb : ∀ x ∈ frontier O, w x = S.speedTrace u f x)
    (hadm : admissible O k Y) (htan : S.Tangent) (hframe : SmoothExtension d) (hshape : ShapeLaw d) :
    0 ≤ S.robin w (S.speedTrace u f) := by
  obtain ⟨F,hr,hz⟩ := hframe O k ho hs hk u hu
  let P := normal_pencil S F hr hz hu.2.1 hw' hY hvel hb
  obtain ⟨M,H⟩ := hshape O S Y f ho hs htan hY hf hdef hvel k P
  have hT : P.T (lastVec k) = u := F.last
  have htop : P.w Y (lastVec k) = w := by
    unfold Pencil.w eulerOne
    rw [hT]
    change (1:ℝ) • (w + along Y u) - along Y u = w
    rw [one_smul, add_sub_cancel_right]
  have hfirst (z) := H.first_vanish ho hu hc hw hY hvel hmean hT htop z (F.dir z)
  have hsecond := H.second_robin ho hu hc hp hw' hf hY hvel hmean hT htop
  have hi := spectral_initial hd ho F (A := M.A) H.initial
  rw [← hsecond]
  exact matrix_second ho hk.2 M hadm (sub_pos.mpr hk.1) hi
    (fun x => hfirst (baseVec x)) (hfirst _)

end Multiplicity
