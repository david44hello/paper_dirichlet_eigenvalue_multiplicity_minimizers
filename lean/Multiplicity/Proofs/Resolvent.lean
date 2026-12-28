-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Derive the signed resolvent test and the coordinate sum from Dirichlet expansions.
module
public import Multiplicity.Defs.Forms
public import Multiplicity.Proofs.Rule

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ}
    {d j : ℕ} {e : ℝ} {F : FormSpectrum V t}

/-- Subtract a Dirichlet lift. The correction is signed, even in the lower eigenspaces. -/
theorem resolvent_test
    (hf : Fredholm F j) (hst : Stable F) (z : V) (hz : F.R z (F.mode j) = 0) :
    ∃ T : ℝ, HasSum (fun l => (F.R z (F.mode l))^2 / t l) T ∧ T ≤ F.R z z := by
  obtain ⟨v,hv,hv'⟩ := hf z hz
  have hpair (l : ℕ) : F.R z (F.mode l) = t l * F.coeff l v := by
    rw [← hv' _ (F.mem l), F.symm, F.eigen _ _ hv]
  refine ⟨F.R z v, (F.expansion _ _ hv).congr_fun ?_, ?_⟩
  · intro l
    rw [hpair]
    by_cases hl : t l = 0
    · simp [hl]
    field_simp
  · have h := hst (z-v) fun y hy => by
      rw [map_sub, LinearMap.sub_apply, hv' _ hy, sub_self]
    simp only [map_sub, LinearMap.sub_apply, F.symm v z, hv' v hv] at h
    linarith

namespace ModeData
variable (m : ModeData F d e)

/-- The coefficient relation for multiplication by a coordinate, tested on every mode. -/
theorem comm (i : Fin d) (l : ℕ) :
    (t l - e) * F.coeff l (m.x i) = -2 * F.coeff l (m.v i) := by
  have h := m.coordinate i l
  rw [F.symm, F.eigen _ _ (m.dir i)] at h
  linarith

theorem rule (i : Fin d) :
    (∀ l, t l - e = 0 → F.coeff l (m.v i) = 0) ∧
    HasSum (fun l => (F.coeff l (m.v i)) ^ 2 / (t l - e)) (1/4) :=
  coordinate_rule _ _ _ (m.comm i) (m.pair i)

end ModeData
end Multiplicity
