-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.20 - Obtain weak heat modes from closedness of the gradient on the smooth core.
module

public import Multiplicity.Inputs.Published
public import Multiplicity.Proofs.WeakPair
public import HeatDomain.TestSpace
public import HeatDomain.SmoothModes
public import HeatDomain.Identification
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSobolev

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology MeasureTheory TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped BigOperators InnerProductSpace ContDiff Manifold HeatDomain

/-- Closedness of the gradient on smooth compactly supported functions.
When the scalar limit is interior smooth, the L² gradient limit agrees
almost everywhere with its classical gradient. -/
def SmoothGradientClosure (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)), IsOpen O →
    ∀ (u : Scalar d), ContDiffOn ℝ ∞ u O → MemLp u 2 (volume.restrict O) →
    ∀ (f : ℕ → Scalar d), (∀ n, f n ∈ trials O) →
    ∀ (g : Field d), MemLp g 2 (volume.restrict O) →
    Tendsto (fun n => ∫ x in O, (u x - f n x)^2) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x in O, ‖g x - grad (f n) x‖^2) atTop (𝓝 0) →
    g =ᵐ[volume.restrict O] grad u

variable {d : ℕ} {O : Set (Space d)}

theorem embedded_test_ae (h : HeatDomain.RegularData O)
    (v : HeatDomain.testFunctions O) :
    (DomainH10.toLpRestrict (𝓡 d) h.opens (HeatDomain.embedTests h v) : Scalar d)
      =ᵐ[HeatDomain.baseMeasure O] v.val := by
  exact (DomainH10.toLpRestrict_ofSmoothCompact_ae_eq
    (HeatDomain.testsEquiv h v)).trans
      (Eventually.of_forall (HeatDomain.asSmooth_apply h v))

private theorem sqError_limit {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure (Space d)}
    {a : Lp E 2 μ} {A : ℕ → Lp E 2 μ}
    {u : Space d → E} {f : ℕ → Space d → E}
    (ht : Tendsto A atTop (𝓝 a))
    (hu : (a : Space d → E) =ᵐ[μ] u)
    (hf : ∀ n, (A n : Space d → E) =ᵐ[μ] f n) :
    Tendsto (fun n => ∫ x, ‖u x - f n x‖^2 ∂μ) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hl : Tendsto (fun n => ‖a - A n‖^2) atTop (𝓝 0) := by
    simpa using (hc.sub ht).norm.pow 2
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a (A n), hu, hf n] with x hx hy hz
  rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hy, hz]

/-- Polarization identifies the mixed form. The full Sobolev norm
controls the distance between the corresponding gradients. -/
theorem test_gradient_forms (h : HeatDomain.RegularData O)
    (G : HeatDomain.testFunctions O → Lp (Space d) 2 (volume.restrict O))
    (hG : ∀ v, (G v : Field d) =ᵐ[volume.restrict O] grad v.val) :
    (∀ v w, ⟪G v, G w⟫_ℝ =
      DomainH10.dirichletForm (HeatDomain.embedTests h v)
        (HeatDomain.embedTests h w)) ∧
    (∀ v w, dist (G v) (G w) ≤
      dist (HeatDomain.embedTests h v) (HeatDomain.embedTests h w)) := by
  let D := HeatDomain.embedTests h
  have hs (v : HeatDomain.testFunctions O) :
      ‖G v‖^2 = DomainH10.dirichletForm (D v) (D v) := by
    refine Eq.trans ?_ (HeatDomain.energy_embed h v)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ x in O, ‖grad v.val x‖^2 := by
        refine integral_congr_ae ?_
        filter_upwards [hG v] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      _ = ∫ x, ‖grad v.val x‖^2 := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have he : v.val =ᶠ[𝓝 x] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.mp
            (fun ht => hx (v.property.2.2 ht))
        have hz : grad v.val x = 0 := by
          apply ext_inner_right ℝ
          intro e
          rw [← grad_apply, he.fderiv_eq]
          simp
        simp [hz]
      _ = HeatDomain.energy v.val := by
        unfold HeatDomain.energy
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [grad_apply, EuclideanSpace.basisFun_apply]
  have ha (v w : HeatDomain.testFunctions O) : G (v+w) = G v + G w := by
    apply Lp.ext
    filter_upwards [hG (v+w), Lp.coeFn_add (G v) (G w), hG v, hG w]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    exact grad_plus v.property.1 w.property.1 x
  have hd (v w : HeatDomain.testFunctions O) :
      ‖G v - G w‖^2 = DomainH10.dirichletForm (D v - D w) (D v - D w) := by
    have he : G v - G w = G (v-w) := by
      rw [sub_eq_iff_eq_add, ← ha, sub_add_cancel]
    rw [he, hs, map_sub]
  constructor
  · intro v w
    change ⟪G v, G w⟫_ℝ = DomainH10.dirichletForm (D v) (D w)
    have he := hd v w
    rw [norm_sub_sq_real, hs, hs] at he
    have hsub (A B : DomainH10 (𝓡 d) h.opens →L[ℝ] ℝ)
        (z : DomainH10 (𝓡 d) h.opens) : (A-B) z = A z - B z := rfl
    simp only [map_sub, hsub] at he
    rw [HeatDomain.energy_symm h (D w) (D v)] at he
    linarith only [he]
  intro v w
  change dist (G v) (G w) ≤ dist (D v) (D w)
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    hd, DomainH10.dirichletForm_apply, real_inner_self_eq_norm_sq]
  exact sub_le_self _ real_inner_self_nonneg

theorem weakIdentification_of_gradientClosure
    (hc : SmoothGradientClosure d) : WeakIdentification d := by
  classical
  intro O h M l
  have ho : Domain O := ⟨h.isOpen, h.bounded, h.nonempty⟩
  let D := HeatDomain.embedTests h
  let J := DomainH10.toLpRestrict (𝓡 d) h.opens
  let G (v : HeatDomain.testFunctions O) :=
    (smooth_h1 ho v.property.1).2.2.toLp (grad v.val)
  have hG (v : HeatDomain.testFunctions O) :
      (G v : Field d) =ᵐ[volume.restrict O] grad v.val :=
    (smooth_h1 ho v.property.1).2.2.coeFn_toLp
  obtain ⟨hpair, hdist⟩ := test_gradient_forms h G hG
  obtain ⟨w, hw, hw'⟩ :=
    mem_closure_iff_seq_limit.mp (HeatDomain.embedTests_dense h (M.u l))
  have hw₀ (n : ℕ) : ∃ v : HeatDomain.testFunctions O, D v = w n := hw n
  choose f hf using hw₀
  have hD : Tendsto (fun n => D (f n)) atTop (𝓝 (M.u l)) :=
    hw'.congr' (Eventually.of_forall fun n => (hf n).symm)
  have hJ : Tendsto (fun n => J (D (f n))) atTop (𝓝 (M.b l)) := by
    rw [← M.values l]
    exact (J.continuous.tendsto _).comp hD
  have hC : CauchySeq (fun n => G (f n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hD.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hdist (f m) (f n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  have hs : ContDiffOn ℝ ∞ (M.φ l) O :=
    contMDiffOn_iff_contDiffOn.mp (M.smooth l)
  have hm : MemLp (M.φ l) 2 (volume.restrict O) := by
    rw [← HeatDomain.flat_volume d]
    exact (Lp.memLp (M.b l)).ae_eq (M.represents l)
  have hv : Tendsto (fun n => ∫ x in O, (M.φ l x - (f n).val x)^2)
      atTop (𝓝 0) := by
    rw [← HeatDomain.flat_volume d]
    have hj := sqError_limit (f := fun n => (f n).val) hJ (M.represents l)
        (fun n => embedded_test_ae h (f n))
    simp only [Real.norm_eq_abs,sq_abs] at hj
    exact hj
  have hg₀ := sqError_limit (u := (g : Field d))
    (f := fun n => grad (f n).val) hg EventuallyEq.rfl (fun n => hG (f n))
  have he := hc O h.isOpen (M.φ l) hs hm (fun n => (f n).val)
    (fun n => (f n).property) (g : Field d) (Lp.memLp g) hv hg₀
  have hg₁ := sqError_limit (f := fun n => grad (f n).val)
    hg he (fun n => hG (f n))
  have hz : Dirichlet O (M.φ l) := by
    refine ⟨⟨hs, hm, (Lp.memLp g).ae_eq he⟩, fun ε hε => ?_⟩
    have ht := hv.add hg₁
    rw [add_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨(f n).val, (f n).property, hn⟩
  refine ⟨hz, ⟨hz.1, ?_⟩, by simpa using heat_orth M l l⟩
  intro v hv'
  let t : HeatDomain.testFunctions O := ⟨v, hv'⟩
  have hp : ⟪G t, g⟫_ℝ = DomainH10.dirichletForm (D t) (M.u l) := by
    have ht : Tendsto (fun n => ⟪G t, G (f n)⟫_ℝ) atTop (𝓝 ⟪G t, g⟫_ℝ) :=
      ((innerSL ℝ (G t)).continuous.tendsto g).comp hg
    simp_rw [hpair] at ht
    exact tendsto_nhds_unique ht
      (((DomainH10.dirichletForm (D t)).continuous.tendsto _).comp hD)
  have hmass : ⟪M.b l, DomainH10.toLpRestrict (𝓡 d) h.opens
      (HeatDomain.embedTests h t)⟫_ℝ = l2 O (M.φ l) t.val := by
    erw [L2.inner_def]
    unfold l2
    rw [← HeatDomain.flat_volume d]
    refine integral_congr_ae ?_
    filter_upwards [M.represents l, embedded_test_ae h t] with x hx hy
    change ⟪M.b l x, J (D t) x⟫_ℝ = _
    have hy' : J (D t) x = t.val x := hy
    rw [hx, hy']
    simp [mul_comm]
  change stiffness O (M.φ l) t.val = eig O l * l2 O (M.φ l) t.val
  rw [eig_eq, ← hmass, ← M.weak l (HeatDomain.embedTests h t),
    HeatDomain.energy_symm h (M.u l), ← hp, real_inner_comm,
    L2.inner_def, stiffness]
  refine integral_congr_ae ?_
  filter_upwards [he, hG t] with x hx hy
  rw [hx, hy]

end Multiplicity
