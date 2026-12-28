-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.WeakChange

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

/-- Static form identification for arbitrary finite families in the smooth-core closure. -/
def FamilyIdentification (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (h : HeatDomain.RegularData O) (k : ℕ)
    (T : Coeff k →ₗ[ℝ] Scalar d), (∀ z, Dirichlet O (T z)) → FormIdentification h T

variable {d : ℕ}
theorem included_zero (H : FamilyIdentification d) (Z : SmoothZero d) : ZeroTraceRestriction d :=
  fun O h k T hs hz => H O h k T fun z => Z O ⟨h.isOpen,h.bounded,h.nonempty⟩ _ (hs z) (hz z)

theorem included_change (H : FamilyIdentification d) (C : DirichletComposition d) :
    SobolevSubstitution d := by
  intro O e ho he hi h k T ht
  exact H _ h k _ fun z => C O e ho he hi _ (ht z)

end Multiplicity
