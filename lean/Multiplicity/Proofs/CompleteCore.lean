-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Identify both quadratic forms in the completion by taking limits of smooth compact approximants.
module
public import Multiplicity.Proofs.WeakMode
public import Multiplicity.Proofs.CoreRestriction

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff HeatDomain

variable {d : ℕ} {O : Set (Space d)}

namespace DirichletCore

abbrev Trial (O : Set (Space d)) := ↥(HeatDomain.testFunctions O)
abbrev SpaceH (h : HeatDomain.RegularData O) := DomainH10 (𝓡 d) h.opens
abbrev embed (h : HeatDomain.RegularData O) := HeatDomain.embedTests h
abbrev value (h : HeatDomain.RegularData O) := DomainH10.toLpRestrict (𝓡 d) h.opens
abbrev LGrad (O : Set (Space d)) := Lp (Space d) 2 (volume.restrict O)

def field (h : HeatDomain.RegularData O) (v : Trial O) : LGrad O :=
  (smooth_h1 ⟨h.isOpen,h.bounded,h.nonempty⟩ v.property.1).2.2.toLp _

theorem field_ae (h : HeatDomain.RegularData O) (v : Trial O) :
    (field h v : Field d) =ᵐ[volume.restrict O] grad v.val :=
  (smooth_h1 ⟨h.isOpen,h.bounded,h.nonempty⟩ v.property.1).2.2.coeFn_toLp

theorem field_inner (h : HeatDomain.RegularData O) (v w : Trial O) :
    ⟪field h v,field h w⟫_ℝ = DomainH10.dirichletForm (embed h v) (embed h w) :=
  (test_gradient_forms h _ (field_ae h)).1 v w

theorem field_dist (h : HeatDomain.RegularData O) (v w : Trial O) :
    dist (embed h v) (embed h w) ^ 2 =
      dist (value h (embed h v)) (value h (embed h w)) ^ 2 +
      dist (field h v) (field h w) ^ 2 := by
  have eq (a b : Trial O) : ⟪embed h a,embed h b⟫_ℝ =
      ⟪value h (embed h a),value h (embed h b)⟫_ℝ + ⟪field h a,field h b⟫_ℝ := by
    rw [field_inner,DomainH10.dirichletForm_apply]
    unfold value
    rw [DomainH10.inner_toLpRestrict]
    ring
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,eq]
  ring

theorem lp_error {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure (Space d)} {a b : Lp E 2 μ} {u v : Space d → E}
    (ha : (a : Space d → E) =ᵐ[μ] u) (hb : (b : Space d → E) =ᵐ[μ] v) :
    dist a b ^ 2 = ∫ x, ‖u x-v x‖^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b,ha,hb] with x hx ha' hb'
  rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,ha',hb']

theorem limit_pair (h : HeatDomain.RegularData O) (u : Scalar d) (hu : Dirichlet O u) :
    ∃ (x : SpaceH h) (g : LGrad O) (f : ℕ → Trial O),
      (value h x : Scalar d) =ᵐ[HeatDomain.baseMeasure O] u ∧
      (g : Field d) =ᵐ[volume.restrict O] grad u ∧
      Tendsto (fun i => embed h (f i)) atTop (𝓝 x) ∧
      Tendsto (fun i => field h (f i)) atTop (𝓝 g) := by
  have hm : MemLp u 2 (HeatDomain.baseMeasure O) := by
    unfold HeatDomain.baseMeasure
    rw [HeatDomain.flat_volume]
    exact hu.1.2.1
  let b := hm.toLp u
  let g := hu.1.2.2.toLp (grad u)
  have hb : (b : Scalar d) =ᵐ[HeatDomain.baseMeasure O] u := hm.coeFn_toLp
  have hg : (g : Field d) =ᵐ[volume.restrict O] grad u := hu.1.2.2.coeFn_toLp
  have hx (n : ℕ) : ∃ v : Trial O,
      dist b (value h (embed h v))^2 + dist g (field h v)^2 < 1 / ((n:ℝ)+1) := by
    obtain ⟨v,hv,he⟩ := hu.2 (1 / ((n:ℝ)+1)) (by positivity)
    let z : Trial O := ⟨v,hv⟩
    have h₁ : dist b (value h (embed h z))^2 = ∫ x in O, (u x-v x)^2 := by
      rw [← HeatDomain.flat_volume d]
      have hi := lp_error hb (embedded_test_ae h z)
      simp only [Real.norm_eq_abs,sq_abs] at hi
      exact hi
    refine ⟨z,?_⟩
    rw [h₁, lp_error hg (field_ae h z)]
    exact he
  choose f hf using hx
  have ha := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hV : Tendsto (fun i => value h (embed h (f i))) atTop (𝓝 b) := by
    have hs : Tendsto (fun i => dist b (value h (embed h (f i)))^2) atTop (𝓝 0) :=
      squeeze_zero (fun i => sq_nonneg _) (fun i => (le_add_of_nonneg_right
        (sq_nonneg _)).trans (hf i).le) ha
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hs.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i hi
    have hi' : dist b (value h (embed h (f i))) ^ 2 < ε ^ 2 := hi
    have hb' := (sq_lt_sq₀ dist_nonneg hε.le).mp hi'
    exact (dist_comm _ _).trans_lt hb'
  have hG : Tendsto (fun i => field h (f i)) atTop (𝓝 g) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hs : Tendsto (fun i => dist g (field h (f i))^2) atTop (𝓝 0) :=
      squeeze_zero (fun i => sq_nonneg _) (fun i => (le_add_of_nonneg_left
        (sq_nonneg _)).trans (hf i).le) ha
    simpa only [Real.sqrt_sq (dist_nonneg),Real.sqrt_zero,dist_comm g] using hs.sqrt
  have hC : CauchySeq (fun n => embed h (f n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hV.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hG.cauchySeq (ε/2) (half_pos hε)
    refine ⟨max N M,fun i hi j hj => ?_⟩
    have h₁ := hN i (le_of_max_le_left hi) j (le_of_max_le_left hj)
    have h₂ := hM i (le_of_max_le_right hi) j (le_of_max_le_right hj)
    rw [← sq_lt_sq₀ dist_nonneg hε.le,field_dist]
    nlinarith only [sq_pos_of_pos hε,pow_le_pow_left₀ dist_nonneg h₁.le 2,
      pow_le_pow_left₀ dist_nonneg h₂.le 2]
  obtain ⟨x,hx'⟩ := cauchySeq_tendsto_of_complete hC
  have he : value h x = b := tendsto_nhds_unique (((value h).continuous.tendsto x).comp hx') hV
  exact ⟨x,g,f,by rw [he]; exact hb,hg,hx',hG⟩

theorem actual_family (d : ℕ) : FamilyIdentification d := by
  classical
  intro O h k T ht
  choose L g f hL hg h₁ h₂ using fun z => limit_pair h (T z) (ht z)
  have hinj : Function.Injective (value h) :=
    DomainH10.toLpRestrict_injective (I := 𝓡 d) (Ω := h.opens)
  let A : Coeff k →ₗ[ℝ] SpaceH h :=
    { toFun := L
      map_add' := by
        intro z w
        apply hinj
        rw [map_add]
        apply Lp.ext
        refine (hL _).trans ?_
        rw [map_add]
        exact ((Lp.coeFn_add _ _).trans ((hL z).add (hL w))).symm
      map_smul' := by
        intro c z
        apply hinj
        rw [map_smul,RingHom.id_apply]
        apply Lp.ext
        refine (hL _).trans ?_
        rw [map_smul]
        exact ((Lp.coeFn_smul _ _).trans ((hL z).const_smul c)).symm }
  refine ⟨A,fun z w => ⟨?_,?_⟩⟩
  · have hg' : Tendsto (fun i => ⟪field h (f z i),field h (f w i)⟫_ℝ) atTop
        (𝓝 ⟪g z,g w⟫_ℝ) := (h₂ z).inner (h₂ w)
    simp_rw [field_inner] at hg'
    have ht' : Tendsto (fun i => DomainH10.dirichletForm (embed h (f z i)) (embed h (f w i)))
        atTop (𝓝 (DomainH10.dirichletForm (L z) (L w))) :=
      let hc : Continuous (fun p : SpaceH h × SpaceH h => DomainH10.dirichletForm p.1 p.2) :=
        (DomainH10.dirichletForm.continuous.comp continuous_fst).clm_apply continuous_snd
      (hc.tendsto _).comp ((h₁ z).prodMk_nhds (h₁ w))
    refine (tendsto_nhds_unique ht' hg').trans ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg z,hg w] with x hz hw
    rw [hz,hw]
  · change ⟪value h (L z),value h (L w)⟫_ℝ = _
    erw [L2.inner_def]
    unfold l2
    rw [← HeatDomain.flat_volume d]
    apply integral_congr_ae
    filter_upwards [hL z,hL w] with x hz hw
    simp [hz,hw,mul_comm]

end DirichletCore
end Multiplicity
