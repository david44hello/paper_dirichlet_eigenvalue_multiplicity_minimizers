-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Control lower blocks and mixed terms of smooth trial matrices uniformly in the coefficients.
module
public import Multiplicity.Proofs.Taylor
public import Multiplicity.Proofs.Expansion

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {k d : ℕ} {O : Set (Space d)} {trial : Set (Space d) → ℝ → Form k → Prop}

abbrev Coeff (k : ℕ) := Space k × ℝ
abbrev Bilin (k : ℕ) := Coeff k →L[ℝ] Coeff k →L[ℝ] ℝ
def lastVec (k : ℕ) : Coeff k := (0,1)
def baseVec (x : Space k) : Coeff k := (x,0)
def asForm (A : Bilin k) (x : Space k) (a : ℝ) : ℝ := A (x,a) (x,a)

@[simp] theorem norm_last (k : ℕ) : ‖lastVec k‖ = 1 := by simp [lastVec, Prod.norm_def]
@[simp] theorem norm_base (x : Space k) : ‖baseVec x‖ = ‖x‖ := by simp [baseVec, Prod.norm_def]

private theorem lin_add_apply (A B : Coeff k →L[ℝ] ℝ) (x : Coeff k) :
    (A+B) x = A x + B x := rfl

private theorem lin_smul_apply (a : ℝ) (A : Coeff k →L[ℝ] ℝ) (x : Coeff k) :
    (a • A) x = a * A x := rfl

theorem bilin_expand (A : Bilin k) (hs : ∀ z w, A z w = A w z) (x : Space k) (a : ℝ) :
    asForm A x a = A (baseVec x) (baseVec x) + 2*A (baseVec x) (lastVec k)*a +
      A (lastVec k) (lastVec k)*a^2 := by
  have hv : (x,a) = baseVec x + a • lastVec k := by simp [baseVec,lastVec]
  unfold asForm
  rw [hv]
  simp only [map_add, map_smul, lin_add_apply, lin_smul_apply,
    smul_eq_mul, hs (lastVec k) (baseVec x)]
  ring

theorem bilin_bound (A : Bilin k) (z w : Coeff k) :
    |A z w| ≤ ‖A‖ * ‖z‖ * ‖w‖ := A.le_opNorm₂ _ _

/-- A C³ path of symmetric bilinear forms whose quadratic forms satisfy the trial
condition on the moving domains near zero. -/
structure MatrixPath (O : Set (Space d)) (k : ℕ) (trial : Set (Space d) → ℝ → Form k → Prop)
    (U : ℝ → Set (Space d)) where
  A : ℝ → Bilin k
  smooth : ContDiff ℝ 3 A
  symm : ∀ t z w, A t z w = A t w z
  valid : ∀ᶠ t in 𝓝 (0:ℝ), trial (U t) (restore O (U t)) (asForm (A t))

/-- Zeroth-order information in a basis of lower modes and a single cutoff mode. -/
structure Initial (F : ℝ → Bilin k) (p : ℝ) : Prop where
  lower : ∀ x, F 0 (baseVec x) (baseVec x) ≤ -p * ‖x‖^2
  cross : ∀ x, F 0 (baseVec x) (lastVec k) = 0
  top : F 0 (lastVec k) (lastVec k) = 0

theorem norm_pair_sq (x : Space k) (a : ℝ) : ‖((x,a) : Coeff k)‖^2 ≤ ‖x‖^2 + a^2 := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  rcases le_total ‖x‖ |a| with h|h
  · rw [max_eq_right h, sq_abs]
    linarith [sq_nonneg ‖x‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg a]

theorem matrix_first {Y : Field d} {u : Scalar d}
    (M : MatrixPath O k trial (fun t => variation Y t '' O))
    (h0 : Initial M.A (1 - eig O (k-1)))
    (h1 : deriv M.A 0 (lastVec k) (lastVec k) =
      energyRate O u Y + volumeRate O Y - massRate O u Y) :
    Nonempty (Pullback O k trial u Y) := by
  let B := deriv M.A 0
  obtain ⟨K,hK,hrem⟩ := first_remainder (M.smooth.of_le (by norm_num))
  let C := max K ‖B‖
  refine ⟨{
    f := fun t => asForm (M.A t)
    initial := fun x => M.A 0 (baseVec x) (baseVec x)
    lower := fun x => B (baseVec x) (baseVec x)
    mixed := fun x => (B (baseVec x) (lastVec k) + B (lastVec k) (baseVec x))/2
    C := C
    pos := hK.trans (le_max_left _ _)
    lower0 := h0.lower
    lower1 := ?_
    cross := ?_
    valid := M.valid
    taylor := ?_
  }⟩
  · intro x
    refine (bilin_bound _ _ _).trans ?_
    rw [norm_base, sq, ← mul_assoc]
    gcongr
    exact le_max_right _ _
  · intro x
    have hx : ‖B‖ * ‖x‖ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have ha := bilin_bound B (baseVec x) (lastVec k)
    have hb := bilin_bound B (lastVec k) (baseVec x)
    simp only [norm_base,norm_last,mul_one] at ha hb
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  · filter_upwards [hrem] with t ht
    intro x a
    let R := M.A t - (M.A 0 + t • B)
    have hR : ‖R‖ ≤ C * |t|^2 := ht.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _))
    have hbound : |R (x,a) (x,a)| ≤ C * |t|^2 * (‖x‖^2 + a^2) := by
      refine (bilin_bound _ _ _).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul hR (norm_pair_sq x a) (sq_nonneg _) ((norm_nonneg R).trans hR)
    have hbase : M.A 0 (x,a) (x,a) = M.A 0 (baseVec x) (baseVec x) := by
      simpa [h0.cross, h0.top, asForm] using bilin_expand (M.A 0) (M.symm 0) x a
    have hh : B (x,a) (x,a) = B (baseVec x) (baseVec x) +
        (B (baseVec x) (lastVec k) + B (lastVec k) (baseVec x))*a +
        B (lastVec k) (lastVec k)*a^2 := by
      rw [show (x,a) = baseVec x + a • lastVec k by simp [baseVec,lastVec]]
      simp only [map_add, map_smul, lin_add_apply,
        lin_smul_apply, smul_eq_mul]
      ring
    refine le_trans (le_of_eq ?_) hbound
    congr 1
    change M.A t (x,a) (x,a) - _ =
      M.A t (x,a) (x,a) - (M.A 0 (x,a) (x,a) + t * B (x,a) (x,a))
    rw [hbase,hh,← h1]
    unfold B
    ring

end Multiplicity
