-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Apply stability to smooth representatives and use pressure to identify the simple cutoff.
module
public import Multiplicity.Defs.Geometry
public import Multiplicity.Proofs.Boundary
public import Multiplicity.Proofs.Spectrum

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

namespace Geometry
variable (G : Geometry S)

theorem solutions (ho : Domain O) (w : SmoothField d) (hw : ∀ y ∈ G.F.dir, G.F.R w y = 0) :
    Solves O w.val 1 := by
  refine ⟨G.h1 w, ?_⟩
  intro v hv
  let y : SmoothField d := ⟨v, hv.1⟩
  have hy : ∀ x ∈ frontier O, y.val x = 0 := by
    intro x hx
    by_contra he
    have hi : x ∈ O := hv.2.2 (subset_tsupport v he)
    exact hx.2 (by rwa [ho.1.interior_eq])
  have hb : S.boundaryTerm w.val y.val = 0 := by
    unfold Surface.boundaryTerm
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp only [hy x hx, mul_zero, Pi.zero_apply]
  have h := hw y ((G.zero y).mpr hy)
  rw [G.form, hb, add_zero] at h
  rw [one_mul]
  exact sub_eq_zero.mp h

theorem stable (ho : Domain O) (hs : S.Stability) : Stable G.F := by
  intro w hw
  rw [G.form]
  exact hs w.val w.val (G.solutions ho w hw) (G.trace w)

include G in
theorem simple (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k)
    (hne : (frontier O).Nonempty)
    (hp : ∀ u, Surface.smoothEigen O 1 u → S.PressureLaw u) :
    ∀ l, shift O l = 0 ↔ l = k := by
  intro l
  unfold shift
  rw [sub_eq_zero]
  refine ⟨fun hl => ?_, fun he => he ▸ hk.2⟩
  by_contra h
  obtain ⟨x,hx⟩ := hne
  have hu := G.modes l
  have hv := G.modes k
  have huv := G.pair l k h (hl.trans hk.2.symm)
  rw [hl] at hu huv
  rw [hk.2] at hv
  exact S.no_pair hd ho x hx _ _ hu.2.1 hv.2.1 (hp _ hu) (hp _ hv) (hp _ huv)

end Geometry

theorem shifted_gap (hd : 2 ≤ d) (ho : Domain O) (hk : Gap O k) (l : ℕ) :
    shift O l ≤ -(1-eig O (k-1)) ∨ 0 ≤ shift O l := by
  unfold shift
  rcases lt_or_ge l k with h|h
  · left
    linarith [ordered hd ho (show l ≤ k-1 by omega)]
  · right
    linarith [ordered hd ho h, hk.2]

end Multiplicity
