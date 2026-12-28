-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Conjugate ambient perturbations under linear similarities and normalize the energy at the chosen rank.
module
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {k : ℕ}
abbrev Change (d : ℕ) := Space d ≃L[ℝ] Space d

def conjugate (A : Change d) (F : ℝ → Field d) (t : ℝ) (x : Space d) :=
  A.symm (F t (A x))

theorem conjugate_smooth (A : Change d) (F : ℝ → Field d) (t : ℝ) (x : Space d)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (t,A x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (conjugate A F)) (t,x) := by
  let L : ℝ × Space d → ℝ × Space d := fun p => (p.1,A p.2)
  have hl : ContDiff ℝ ∞ L := contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)
  exact A.symm.contDiff.contDiffAt.comp _ (hf.comp (f := L) (t,x) hl.contDiffAt)

theorem conjugate_family (A : Change d) {F : ℝ → Field d} (h : Deformation F) :
    Deformation (conjugate A F) := by
  obtain ⟨hi,G,hg⟩ := h
  refine ⟨funext (fun x => by simp [conjugate, hi]), conjugate A G, ?_⟩
  filter_upwards [hg] with t ht
  refine ⟨?_, ?_, fun x => ⟨conjugate_smooth A F t x (ht.2.2 _).1,
    conjugate_smooth A G t x (ht.2.2 _).2⟩⟩
  · intro x
    simp only [conjugate, A.apply_symm_apply, ht.1 _, A.symm_apply_apply]
  · intro x
    simp only [conjugate, A.apply_symm_apply, ht.2.1 _, A.symm_apply_apply]

theorem change_local (A : Change d) (hcost : ∀ U, cost (A '' U) k = cost U k)
    (hm : LocalMin O k) : LocalMin (A '' O) k := by
  intro F hf
  filter_upwards [hm _ (conjugate_family A hf)] with t ht
  have he : F t '' (A '' O) = A '' (conjugate A F t '' O) := by
    rw [image_image, image_image]
    simp only [conjugate, A.apply_symm_apply]
  rw [he, hcost, hcost]
  exact ht

theorem change_domain (A : Change d) (ho : Domain O) : Domain (A '' O) :=
  ⟨A.toHomeomorph.isOpenMap _ ho.1, A.toContinuousLinearMap.lipschitzWith.isBounded_image ho.2.1, ho.2.2.image _⟩

theorem change_smooth (A : Change d) (hs : Smooth O) : Smooth (A '' O) := by
  intro y hy
  have h : y ∈ A '' frontier O := by
    change y ∈ A.toHomeomorph '' frontier O
    rw [A.toHomeomorph.image_frontier]
    exact hy
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨f,hf,h0,hreg,hmem⟩ := hs x hx
  have hfa : ContDiffAt ℝ ∞ f (A.symm (A x)) := by simpa using hf
  refine ⟨f ∘ A.symm, hfa.comp _ A.symm.contDiff.contDiffAt,
    by simpa using h0, ?_, ?_⟩
  · intro hz
    apply hreg
    have he : (f ∘ A.symm) ∘ A = f := by ext; simp
    have hdiff : DifferentiableAt ℝ (f ∘ A.symm) (A x) :=
      (hfa.comp _ A.symm.contDiff.contDiffAt).differentiableAt (by simp)
    have hh := fderiv_comp x hdiff A.differentiableAt
    rw [he, hz] at hh
    simpa using hh
  · have hc : Tendsto A.symm (𝓝 (A x)) (𝓝 x) := by simpa using A.symm.continuous.tendsto (A x)
    filter_upwards [hc.eventually hmem] with y hy'
    rw [Function.comp_apply, ← hy']
    exact ⟨by rintro ⟨z,hz,rfl⟩; simpa using hz, fun h' => ⟨_,h',A.apply_symm_apply _⟩⟩

/-- Standard similarity covariance of the Dirichlet spectrum and its volume-normalized cost.
Only positive homotheties are used. -/
def Similarity (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ A : Change d, (∀ x, A x = r • x) ∧
    (∀ (O : Set (Space d)) k, eig (A '' O) k = eig O k / r^2) ∧
    ∀ (O : Set (Space d)) k, cost (A '' O) k = cost O k

theorem normalize (hs : Similarity d) (ho : Candidate O k)
    (hp : 0 < eig O k) (hg : eig O (k-1) < eig O k) :
    ∃ U : Set (Space d), Candidate U k ∧ Gap U k ∧
      ((Smooth O ∧ LocalMin O k) → Smooth U ∧ LocalMin U k) := by
  obtain ⟨A,_,he,hc⟩ := hs (Real.sqrt (eig O k)) (Real.sqrt_pos.mpr hp)
  refine ⟨A '' O, ⟨change_domain A ho.1, ?_⟩, ?_,
    fun h => ⟨change_smooth A h.1, change_local A (fun U => hc U k) h.2⟩⟩
  · rcases ho.2 with ⟨hsm,hl⟩|⟨hcv,hglo⟩
    · exact Or.inl ⟨change_smooth A hsm, change_local A (fun U => hc U k) hl⟩
    · exact Or.inr ⟨hcv.linear_image A.toLinearEquiv.toLinearMap,
        fun U hu hst => by rw [hc]; exact hglo U hu hst⟩
  · unfold Gap
    rw [he, he, Real.sq_sqrt hp.le, div_self hp.ne']
    exact ⟨(div_lt_one hp).mpr hg, rfl⟩

end Multiplicity
