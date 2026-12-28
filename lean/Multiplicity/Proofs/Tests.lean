-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Substitute stress in the planar fields and apply the signed spectral exclusion to the geometric data.
module
public import Multiplicity.Defs.Tests
public import Multiplicity.Proofs.Geometry
public import Multiplicity.Proofs.Exclusion

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
namespace Geometry
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {G : Geometry S}

theorem Frame.quadratic_smooth (A : Frame G k) (i : Fin d) :
    ContDiff ℝ ∞ (A.quadratic i) := by
  have h : ContDiff ℝ ∞ (fun x => x - A.o) := contDiff_id.sub contDiff_const
  exact ((contDiff_const.inner ℝ h).smul h).sub
    ((((contDiff_norm_sq ℝ).comp h).div_const 2).smul contDiff_const)

theorem Frame.radial_smooth (A : Frame G k) : ContDiff ℝ ∞ A.radial := by
  have h : ContDiff ℝ ∞ (fun x => x - A.o) := contDiff_id.sub contDiff_const
  exact ((contDiff_norm_sq ℝ).comp h).smul h

def test_data (T : DerivativeTests G k) (hiso : Isotropic O (G.F.mode k).val)
    (hst : Stationary O (G.F.mode k).val)
    (hplane : d = 2 → Nonempty (ConformalTests T)) :
    TestData G.F d k (1 - eig O (k-1)) where
  prev := T.low.m
  top := T.high.m
  iso i := by
    rw [T.high.norm_v]
    simp only [T.high.val_v]
    exact hiso _ (T.A.e.orthonormal.norm_eq_one i)
  parts := T.parts
  axis i hi := by
    rw [G.coeff, show (T.low.m.v i).val =
      (fun x => ⟪T.A.e i,grad (G.F.mode (k-1)).val x⟫_ℝ) from funext (T.low.val_v i)]
    exact T.A.aligned i hi
  D := T.D
  dilation := T.dilation
  partsD := T.dpart
  deriv := T.derivative
  trace := by rw [T.trace, sub_sub_cancel]
  center hd i := by
    obtain ⟨P⟩ := hplane hd
    have h := hst _ (T.A.quadratic_smooth i)
    rw [P.stressQ] at h
    linarith
  conformal hd := by
    obtain ⟨P⟩ := hplane hd
    have h := hst _ T.A.radial_smooth
    rw [P.radial] at h
    exact ⟨P.g, P.force, radial_bound _ _ _ _ h P.weighted P.trace⟩

theorem geometric_exclusion (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k)
    (hz : ∀ l, shift O l = 0 ↔ l = k)
    (hf : Fredholm G.F k) (hstable : Stable G.F)
    (hiso : Isotropic O (G.F.mode k).val)
    (hst : Stationary O (G.F.mode k).val)
    (T : DerivativeTests G k) (hplane : d = 2 → Nonempty (ConformalTests T)) : False := by
  have hp := sub_pos.mpr hk.1
  have hp' : 1 - eig O (k-1) < 1 := by linarith [eig_pos hd ho (k-1)]
  exact TestData.unstable hd hp hp' hz (shifted_gap hd ho hk)
    (by unfold shift; ring) hf (test_data T hiso hst hplane) hstable

end Geometry
end Multiplicity
