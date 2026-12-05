module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.OptimalSelection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Non-Degenerate Intended-Domain Witnesses for MCAT Item Selection

This module verifies that all regularity, adaptivity, warm-start, and optimality hypothesis
bundles across `Papers.«arxiv-2608.00201»` are jointly inhabited on genuine, non-degenerate,
partitioned (`d_I = 1`, `d_N = 1`) adaptive multidimensional two-parameter logistic (M2PL)
processes over the infinite-product uniform probability space
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)))`:

1. **`Papers.«arxiv-2608.00201».exists_intended_r1_weightedAOpt_witness`**:
   Constructs a genuinely response-adaptive `M = 2` weighted A-optimal selection process (`δ = 1/4`,
   `α = ![e_I, e_N]`, `b = ![0, 2]`, `Θ = [-2, 2]^2`, `θ_star = 0 ∈ interior Θ`, `T r = r + 2`,
   `J_size r = 2 * (r + 2)`) initialized by a full-rank prefix of length `t₀ = 2`, and proves
   joint satisfaction of `AssR1`, `AssCompact`, `AssDimension`, `IsAdaptiveBernoulliProcess`,
   genuine stochastic adaptivity `j 3 ω₁ ≠ j 3 ω₂`, `IsWeightedAOptFrom`, `AssUniformBounds`,
   `AssEigenGrowth`, `AssInfoStabilization`, Theorem 4.1 (`m2pl_weightedAOpt_empFreq_tendsto_ae`,
   `m2pl_weightedAOpt_wmse_tendsto_min`, `m2pl_weightedAOpt_limsup_wmse_div_le_one`), Theorem 4.2
   (`m2plMLE_normality_r1_of_weightedAOpt`), Remark 4.5 (`isStoppingTime_m2plStoppingTime`,
   `ae_ne_top_m2plStoppingTime`), and Remark 4.6
   (`m2plMLE_plugin_tendstoInDistribution_stdGaussian`).
2. **`Papers.«arxiv-2608.00201».exists_intended_r2_distinct_items_witness`**:
   Constructs a genuinely adaptive R2 (`J = ℕ`) process with pairwise distinct calibrated item
   parameters `(α k, b k)` (`α k = if k % 2 = 0 then e_I else e_N`, `b k = (1/2) / (k + 1)`),
   injective operational selection (`Set.InjOn (j · ω) (Finset.Icc 1 (T r))` inside
   `Finset.Icc 1 (J_size r)`), `AssR2`, `AssCompact`, `AssUniformBounds`, `AssEigenGrowth`,
   `AssInfoStabilization ... ((1/8 : ℝ) • 1)`, and full Theorem 4.2 + Remarks 4.5--4.6.

## Main declarations

- `Papers.«arxiv-2608.00201».exists_intended_r1_weightedAOpt_witness`.
- `Papers.«arxiv-2608.00201».exists_intended_r2_distinct_items_witness`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201`):
- Joint non-vacuity of Theorems `\label{thm:optimality}` and `\label{thm:normality}` and
  Remarks `\label{rem:r1-normality-verification}`, `\label{rem:variable}` under Assumptions
  `\label{ass:r1}`--`\label{ass:information3}` and rule `\label{e:wa-optimal}`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

section CommonSetup

private noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform :=
  ⟨by rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private noncomputable def prodUniform : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unitUniform

private lemma isProbabilityMeasure_prodUniform : IsProbabilityMeasure prodUniform := by
  have _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  dsimp only [prodUniform]
  infer_instance

private lemma integral_Icc_zero_one_threshold_w (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in Set.Icc (0 : ℝ) 1, (if u ≤ q then (1 : ℝ) else 0) ∂volume = q := by
  have hmeas : Measurable (fun u : ℝ ↦ if u ≤ q then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Iic measurable_const
  have hf1_int : IntegrableOn (fun u : ℝ ↦ if u ≤ q then (1 : ℝ) else 0) (Set.Icc 0 q)
      volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hmeas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by split_ifs <;> norm_num)
  have hf2_int : IntegrableOn (fun u : ℝ ↦ if u ≤ q then (1 : ℝ) else 0) (Set.Ioc q 1)
      volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      hmeas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by split_ifs <;> norm_num)
  rw [← Set.Icc_union_Ioc_eq_Icc hq.1 hq.2,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
      (Set.mem_Icc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1) measurableSet_Ioc hf1_int hf2_int]
  have h1 : ∫ u in Set.Icc (0 : ℝ) q, (if u ≤ q then (1 : ℝ) else 0) ∂volume = q := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (1 : ℝ)) (fun u hu ↦ by simp [hu.2]),
      setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hq.1, smul_eq_mul, mul_one]
  have h2 : ∫ u in Set.Ioc q 1, (if u ≤ q then (1 : ℝ) else 0) ∂volume = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
        (fun u hu ↦ by simp [not_le.mpr hu.1]),
      setIntegral_const, smul_zero]
  rw [h1, h2, add_zero]

private lemma isAdaptiveBernoulliProcess_of_threshold
    {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (p : J → ℝ) (hp_mem : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (j : ℕ → (ℕ → ℝ) → J)
    (hj_meas : ∀ s, 1 ≤ s →
      Measurable[Filtration.natural (fun k (ω : ℕ → ℝ) ↦ ω k)
        (fun k ↦ (measurable_pi_apply k).stronglyMeasurable) (s - 1)] (j s)) :
    let U : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦ ω s
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
      Filtration.natural U (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
    let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ decide (ω s ≤ p (j s ω))
    (∀ s, 1 ≤ s → Measurable[ℱ s] (Y s)) ∧
      IsAdaptiveBernoulliProcess p ℱ prodUniform j Y := by
  have _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  have _ : IsProbabilityMeasure prodUniform := isProbabilityMeasure_prodUniform
  let U : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦ ω s
  have hU_sm : ∀ s, StronglyMeasurable (U s) := fun s ↦ (measurable_pi_apply s).stronglyMeasurable
  have hU_ind : iIndepFun U prodUniform :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitUniform) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) := Filtration.natural U hU_sm
  have hU_meas_le : ∀ {k n : ℕ}, k ≤ n → Measurable[ℱ n] (U k) := fun {k n} hkn ↦ by
    change Measurable[⨆ i ≤ n, MeasurableSpace.comap (U i) inferInstance] (U k)
    exact (comap_measurable (U k)).mono
      (le_iSup₂ (f := fun i (_ : i ≤ n) ↦ MeasurableSpace.comap (U i) inferInstance) k hkn) le_rfl
  let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ decide (ω s ≤ p (j s ω))
  have hY_meas : ∀ s, 1 ≤ s → Measurable[ℱ s] (Y s) := fun s hs ↦ by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱ s
    have hj_s : Measurable[ℱ s] (j s) := (hj_meas s hs).mono (ℱ.mono (Nat.sub_le s 1)) le_rfl
    have hS : MeasurableSet[ℱ s] {ω | U s ω ≤ p (j s ω)} :=
      measurableSet_le (hU_meas_le le_rfl) ((measurable_of_countable p).comp hj_s)
    have hY_eq : Y s = fun ω ↦ if ω ∈ {ω | U s ω ≤ p (j s ω)} then true else false := by
      ext ω; simp [Y, U]
    rw [hY_eq]
    exact measurable_const.ite hS measurable_const
  refine ⟨hY_meas, fun s hs ↦ ⟨hj_meas s hs, hY_meas s hs, ?_⟩⟩
  let Yreal : (ℕ → ℝ) → ℝ := fun ω ↦ if Y s ω then 1 else 0
  have hYreal_sm : StronglyMeasurable[ℱ s] Yreal := by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱ s
    exact (measurable_const.ite ((hY_meas s hs) (measurableSet_singleton true))
      measurable_const).stronglyMeasurable
  have h_ae_a : ∀ a : J, ∀ᵐ ω ∂prodUniform, j s ω = a →
      prodUniform[Yreal | ℱ (s - 1)] ω = p (j s ω) := fun a ↦ by
    let A : Set (ℕ → ℝ) := {ω | j s ω = a}
    have hA_meas : MeasurableSet[ℱ (s - 1)] A := hj_meas s hs (measurableSet_singleton a)
    let φa : (ℕ → ℝ) → ℝ := fun ω ↦ if U s ω ≤ p a then 1 else 0
    have hφa_comap : StronglyMeasurable[MeasurableSpace.comap (U s) inferInstance] φa := by
      let _ : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.comap (U s) inferInstance
      exact (measurable_const.ite (measurableSet_le (comap_measurable (U s))
        measurable_const) measurable_const).stronglyMeasurable
    have hφa_int : Integrable φa prodUniform := Integrable.of_bound
      (hφa_comap.mono (hU_sm s).measurable.comap_le).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp only [φa]; split_ifs <;> norm_num)
    have hYf_int : Integrable Yreal prodUniform :=
      Integrable.of_bound (hYreal_sm.mono (ℱ.le s)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by dsimp only [Yreal]; split_ifs <;> norm_num)
    have h_ind_eq : A.indicator Yreal = A.indicator φa := by
      ext ω; by_cases hω : ω ∈ A
      · have hja : j s ω = a := hω; simp [hω, Yreal, Y, U, φa, hja]
      · simp [hω]
    have h1 := condExp_indicator hYf_int hA_meas
    have h2 := condExp_indicator hφa_int hA_meas
    have hind : Indep (MeasurableSpace.comap (U s) inferInstance) (ℱ (s - 1)) prodUniform := by
      have h_ind := indep_iSup_of_disjoint (fun k ↦ (hU_sm k).measurable.comap_le) hU_ind
        (S := ({s} : Set ℕ)) (T := {k | k ≤ s - 1})
        (Set.disjoint_singleton_left.mpr (by change ¬ (s ≤ s - 1); omega))
      rwa [_root_.iSup_singleton] at h_ind
    have h3 := condExp_indep_eq (hU_sm s).measurable.comap_le (ℱ.le (s - 1)) hφa_comap hind
    have h_int_eq : ∫ ω, φa ω ∂prodUniform = p a := by
      have hm_u : Measurable (fun u : ℝ ↦ if u ≤ p a then (1 : ℝ) else 0) :=
        measurable_const.ite measurableSet_Iic measurable_const
      have h_eq1 : ∫ ω, φa ω ∂prodUniform =
          ∫ u, (if u ≤ p a then (1 : ℝ) else 0) ∂(prodUniform.map (U s)) := by
        simpa only [φa, Function.comp_def] using (integral_map (hU_sm s).measurable.aemeasurable
          hm_u.aestronglyMeasurable (μ := prodUniform) (φ := U s)).symm
      rw [h_eq1, prodUniform, Measure.infinitePi_map_eval (fun _ ↦ unitUniform) s, unitUniform]
      exact integral_Icc_zero_one_threshold_w (p a) (hp_mem a)
    rw [h_ind_eq] at h1
    filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω hja
    have hce_eq : (A.indicator prodUniform[Yreal | ℱ (s - 1)]) ω =
        (A.indicator prodUniform[φa | ℱ (s - 1)]) ω := by rw [← h1ω, ← h2ω]
    have hωA : ω ∈ A := hja
    simp only [Set.indicator_of_mem hωA] at hce_eq
    rw [hce_eq, h3ω, h_int_eq, hja]
  exact (ae_all_iff.mpr h_ae_a).mono fun ω hω ↦ hω (j s ω) rfl

private lemma boxTwo_compact_convex_zero_interior :
    let Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
      {θ | ∀ i, θ i ∈ Set.Icc (-2 : ℝ) 2}
    Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈ interior Θ := by
  let Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := {θ | ∀ i, θ i ∈ Set.Icc (-2 : ℝ) 2}
  have hΘ_ne : Θ.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hΘ_eq : Θ = (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ) ⁻¹'
      Set.pi Set.univ fun _ ↦ Set.Icc (-2 : ℝ) 2 := by
    ext θ; simp only [Θ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]; rfl
  have hΘ_cpt : IsCompact Θ := by
    rw [hΘ_eq]
    exact (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hΘ_conv : Convex ℝ Θ := fun θ₁ h₁ θ₂ h₂ u v hu hv huv i ↦ by
    have h1 := h₁ i; have h2 := h₂ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at h1 h2 ⊢
    constructor <;> nlinarith
  have hIoo_sub : {θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) | ∀ i, θ i ∈ Set.Ioo (-2 : ℝ) 2} ⊆ Θ :=
    fun θ h i ↦ Set.Ioo_subset_Icc_self (h i)
  have hIoo_open : IsOpen
      {θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) | ∀ i, θ i ∈ Set.Ioo (-2 : ℝ) 2} := by
    have heq : {θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) | ∀ i, θ i ∈ Set.Ioo (-2 : ℝ) 2} =
        (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ) ⁻¹'
          Set.pi Set.univ fun _ ↦ Set.Ioo (-2 : ℝ) 2 := by
      ext θ; simp
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).continuous
  exact ⟨hΘ_ne, hΘ_cpt, hΘ_conv, interior_maximal hIoo_sub hIoo_open fun i ↦ by simp⟩

private lemma le_minEig_of_smul_one_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {c : ℝ}
    (hle : c • (1 : Matrix ι ι ℝ) ≤ B) :
    c ≤ hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set lastIdx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set v : EuclideanSpace ℝ ι := hT.eigenvectorBasis finrank_euclideanSpace lastIdx
  have hv_norm : ‖v‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one lastIdx
  have hv_eig : B.toEuclideanLin v = hB.eigenvalues₀ lastIdx • v :=
    LinearMap.IsSymmetric.apply_eigenvectorBasis hT finrank_euclideanSpace lastIdx
  have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v.ofLp
  have hinner : star v.ofLp ⬝ᵥ (B - c • (1 : Matrix ι ι ℝ)) *ᵥ v.ofLp =
      ⟪v, (B - c • (1 : Matrix ι ι ℝ)).toEuclideanLin v⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [star_trivial]
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hinner, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone,
    inner_sub_right, hv_eig, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one] at hpsd
  linarith

private noncomputable def eOneI : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim ![1] ![0])

private noncomputable def eOneN : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim ![0] ![1])

private lemma inner_eOneI (θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ⟪eOneI, θ⟫_ℝ = θ (Sum.inl 0) := by
  simp [eOneI, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]

private lemma inner_eOneN (θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ⟪eOneN, θ⟫_ℝ = θ (Sum.inr 0) := by
  simp [eOneN, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]

private lemma norm_eOneI : ‖eOneI‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [eOneI, Fintype.sum_sum_type]

private lemma norm_eOneN : ‖eOneN‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [eOneN, Fintype.sum_sum_type]

private lemma monotone_sigmoid : Monotone Real.sigmoid := fun x y hxy ↦ by
  rw [Real.sigmoid_def, Real.sigmoid_def]
  have h1 : 0 < 1 + Real.exp (-y) := by positivity
  have h2 : 1 + Real.exp (-y) ≤ 1 + Real.exp (-x) := by gcongr
  exact inv_anti₀ h1 h2

end CommonSetup

section R1Witness

private noncomputable def r1Hist (α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (b : Fin 2 → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
    (hΘ_ne : Θ.Nonempty) (hΘ_cpt : IsCompact Θ)
    (θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (δ : ℝ) :
    ℕ → (ℕ → ℝ) → ℕ → Fin 2 × Bool
  | 0, _, _ => (0, false)
  | n + 1, ω, k =>
    if k = n + 1 then
      let prev := r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ n ω
      let seq : ℕ → Fin 2 := fun s ↦ (prev s).1
      let resp : ℕ → Bool := fun s ↦ (prev s).2
      let a : Fin 2 :=
        if n = 0 then 0
        else if n = 1 then 1
        else
          let θ_n := m2plCanonMLE α b Θ hΘ_ne hΘ_cpt seq resp n
          let sc0 := (weightSqDiag 1 1 δ *
            (m2plCumInfo α b seq n θ_n + m2plItemInfo α b 0 θ_n)⁻¹).trace
          let sc1 := (weightSqDiag 1 1 δ *
            (m2plCumInfo α b seq n θ_n + m2plItemInfo α b 1 θ_n)⁻¹).trace
          if sc0 ≤ sc1 then 0 else 1
      (a, decide (ω (n + 1) ≤ m2plProb α b a θ_star))
    else r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ n ω k

private lemma r1Hist_eq_of_le (α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (b : Fin 2 → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
    (hΘ_ne : Θ.Nonempty) (hΘ_cpt : IsCompact Θ)
    (θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (δ : ℝ)
    {n k : ℕ} (hk : k ≤ n) (ω : ℕ → ℝ) :
    r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ n ω k =
      r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ k ω k := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hk with hkm | rfl
    · simp only [r1Hist, show k ≠ m + 1 by omega, ↓reduceIte]; exact ih hkm
    · rfl

private lemma measurable_r1Hist_and_MLE
    (α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (b : Fin 2 → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
    (hΘ_ne : Θ.Nonempty) (hΘ_cpt : IsCompact Θ)
    (θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (δ : ℝ) :
    let U : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
      Filtration.natural U (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
    let j : ℕ → (ℕ → ℝ) → Fin 2 := fun s ω ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ s ω s).1
    let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ s ω s).2
    (∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s)) ∧
    (∀ s, 1 ≤ s → Measurable[ℱ s] (Y s)) ∧
    (∀ t, Measurable[ℱ t] (fun ω ↦ m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (j · ω) (Y · ω) t)) := by
  intro U ℱ j Y
  have hU_meas_le : ∀ {k m : ℕ}, k ≤ m → Measurable[ℱ m] (U k) := fun {k m} hkm ↦ by
    change Measurable[⨆ i ≤ m, MeasurableSpace.comap (U i) inferInstance] (U k)
    exact (comap_measurable (U k)).mono
      (le_iSup₂ (f := fun i (_ : i ≤ m) ↦ MeasurableSpace.comap (U i) inferInstance) k hkm) le_rfl
  have hind : ∀ n : ℕ, ∀ s, 1 ≤ s → s ≤ n →
      Measurable[ℱ (s - 1)] (j s) ∧ Measurable[ℱ s] (Y s) := by
    intro n
    induction n with
    | zero => intro s hs1 hs0; omega
    | succ m ih =>
      intro s hs1 hsm
      rcases Nat.of_le_succ hsm with hle | rfl
      · exact ih s hs1 hle
      · have hj_m : ∀ k ∈ Finset.Icc 1 m, Measurable[ℱ m] (j k) := fun k hk ↦ by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          exact (ih k hk1 hkm).1.mono (ℱ.mono (by omega)) le_rfl
        have hY_m : ∀ k ∈ Finset.Icc 1 m, Measurable[ℱ m] (Y k) := fun k hk ↦ by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          exact (ih k hk1 hkm).2.mono (ℱ.mono hkm) le_rfl
        have hθ_m : Measurable[ℱ m] (fun ω ↦ m2plCanonMLE α b Θ hΘ_ne hΘ_cpt
            (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1)
            (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).2) m) := by
          have heq : (fun ω ↦ m2plCanonMLE α b Θ hΘ_ne hΘ_cpt
                (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1)
                (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).2) m) =
              fun ω ↦ m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (j · ω) (Y · ω) m :=
            funext fun ω ↦ m2plCanonMLE_congr α b Θ hΘ_ne hΘ_cpt (t := m) fun k hk ↦ by
              have hk_le := (Finset.mem_Icc.mp hk).2
              simp [j, Y, r1Hist_eq_of_le α b Θ hΘ_ne hΘ_cpt θ_star δ hk_le ω]
          rw [heq]
          exact measurable_m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (ℱ m) j Y m hj_m hY_m
        have hj_succ : Measurable[ℱ m] (j (m + 1)) := by
          by_cases hm0 : m = 0
          · subst hm0
            have h0 : j 1 = fun _ ↦ (0 : Fin 2) := by ext ω; simp [j, r1Hist]
            rw [h0]; exact measurable_const
          · by_cases hm1 : m = 1
            · subst hm1
              have h1 : j 2 = fun _ ↦ (1 : Fin 2) := by ext ω; simp [j, r1Hist]
              rw [h1]; exact measurable_const
            · let θ_fn : (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun ω ↦
                m2plCanonMLE α b Θ hΘ_ne hΘ_cpt
                  (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1)
                  (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).2) m
              have hcum : Measurable[ℱ m] (fun ω ↦ m2plCumInfo α b
                  (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m (θ_fn ω)) := by
                rw [@Matrix.measurable_iff (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ _ (ℕ → ℝ) (ℱ m)]
                intro r c
                have heq : (fun ω ↦ m2plCumInfo α b
                    (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m (θ_fn ω) r c) =
                    fun ω ↦ ∑ k ∈ Finset.Icc 1 m, m2plItemInfo α b (j k ω) (θ_fn ω) r c := by
                  ext ω; simp only [m2plCumInfo_def, Matrix.sum_apply]
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  rw [r1Hist_eq_of_le α b Θ hΘ_ne hΘ_cpt θ_star δ (Finset.mem_Icc.mp hk).2 ω]
                rw [heq]
                let _ : MeasurableSpace (ℕ → ℝ) := ℱ m
                refine Finset.measurable_sum _ fun k hk S hS ↦ ?_
                rw [show (fun ω ↦ m2plItemInfo α b (j k ω) (θ_fn ω) r c) ⁻¹' S =
                    ⋃ a : Fin 2, ((j k) ⁻¹' {a}) ∩
                      (θ_fn ⁻¹' ((fun v ↦ m2plItemInfo α b a v r c) ⁻¹' S)) by
                  ext ω; simp]
                exact @MeasurableSet.iUnion _ _ (ℱ m) _ _ fun a ↦
                  ((hj_m k hk) (measurableSet_singleton a)).inter
                    (hθ_m ((Continuous.matrix_elem
                      (continuous_m2plItemInfo α b a) r c).measurable hS))
              have hsc_meas : ∀ a : Fin 2, Measurable[ℱ m] (fun ω ↦ (weightSqDiag 1 1 δ *
                  (m2plCumInfo α b (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m
                    (θ_fn ω) + m2plItemInfo α b a (θ_fn ω))⁻¹).trace) := fun a ↦ by
                let _ : MeasurableSpace (ℕ → ℝ) := ℱ m
                have hadd : Measurable (fun ω ↦ m2plCumInfo α b
                    (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m (θ_fn ω) +
                      m2plItemInfo α b a (θ_fn ω)) := by
                  rw [Matrix.measurable_iff]; intro r c
                  exact ((Matrix.measurable_iff.mp hcum r c).add
                    ((Continuous.matrix_elem (continuous_m2plItemInfo α b a) r c).measurable.comp
                      hθ_m))
                have hinv_m := TauCeti.measurable_matrix_inv.comp hadd
                have htr_cont : Continuous
                    (fun S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
                      (weightSqDiag 1 1 δ * S).trace) := by unfold Matrix.trace; fun_prop
                exact htr_cont.measurable.comp hinv_m
              have hj_eq : j (m + 1) = fun ω ↦
                  if (weightSqDiag 1 1 δ * (m2plCumInfo α b
                      (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m (θ_fn ω) +
                      m2plItemInfo α b 0 (θ_fn ω))⁻¹).trace ≤
                    (weightSqDiag 1 1 δ * (m2plCumInfo α b
                      (fun k ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ m ω k).1) m (θ_fn ω) +
                      m2plItemInfo α b 1 (θ_fn ω))⁻¹).trace then (0 : Fin 2) else 1 := by
                ext ω; simp [j, r1Hist, hm0, hm1, θ_fn]
              rw [hj_eq]
              let _ : MeasurableSpace (ℕ → ℝ) := ℱ m
              exact measurable_const.ite (measurableSet_le (hsc_meas 0) (hsc_meas 1))
                measurable_const
        have hY_succ : Measurable[ℱ (m + 1)] (Y (m + 1)) := by
          let _ : MeasurableSpace (ℕ → ℝ) := ℱ (m + 1)
          have hj_s : Measurable[ℱ (m + 1)] (j (m + 1)) :=
            hj_succ.mono (ℱ.mono (Nat.le_succ m)) le_rfl
          have hS : MeasurableSet[ℱ (m + 1)]
              {ω | U (m + 1) ω ≤ m2plProb α b (j (m + 1) ω) θ_star} :=
            measurableSet_le (hU_meas_le le_rfl)
              ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp hj_s)
          have hY_eq : Y (m + 1) = fun ω ↦
              if ω ∈ {ω | U (m + 1) ω ≤ m2plProb α b (j (m + 1) ω) θ_star}
              then true else false := by
            ext ω; simp [Y, r1Hist, j, U]
          rw [hY_eq]
          exact measurable_const.ite hS measurable_const
        exact ⟨by simpa only [Nat.add_sub_cancel] using hj_succ, hY_succ⟩
  refine ⟨fun s hs ↦ (hind s s hs le_rfl).1, fun s hs ↦ (hind s s hs le_rfl).2, fun t ↦ ?_⟩
  exact measurable_m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (ℱ t) j Y t
    (fun s hs ↦ ((hind s s (Finset.mem_Icc.mp hs).1 le_rfl).1).mono
      (ℱ.mono (by have := (Finset.mem_Icc.mp hs).2; omega)) le_rfl)
    (fun s hs ↦ ((hind s s (Finset.mem_Icc.mp hs).1 le_rfl).2).mono
      (ℱ.mono (Finset.mem_Icc.mp hs).2) le_rfl)

private lemma r1_simplex_opt_formula {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    let α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := ![eOneI, eOneN]
    let b : Fin 2 → ℝ := ![0, 2]
    let θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    m2plScalarFisher α b 0 θ_star = w₀ → m2plScalarFisher α b 1 θ_star = w₁ →
    let a : ℝ := (Real.sqrt w₀)⁻¹
    let c : ℝ := (Real.sqrt (4 * w₁))⁻¹
    let π_star : Fin 2 → ℝ := ![a / (a + c), c / (a + c)]
    (∀ i, 0 ≤ π_star i) ∧ ∑ i, π_star i = 1 ∧
      (∑ i, π_star i • m2plItemInfo α b i θ_star).PosDef ∧
      ∀ π : Fin 2 → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 →
        (∑ i, π i • m2plItemInfo α b i θ_star).PosDef →
        weightedAOptCriterion (1 / 4 : ℝ) (∑ i, π_star i • m2plItemInfo α b i θ_star)⁻¹ ≤
          weightedAOptCriterion (1 / 4 : ℝ) (∑ i, π i • m2plItemInfo α b i θ_star)⁻¹ ∧
        (weightedAOptCriterion (1 / 4 : ℝ) (∑ i, π_star i • m2plItemInfo α b i θ_star)⁻¹ =
          weightedAOptCriterion (1 / 4 : ℝ) (∑ i, π i • m2plItemInfo α b i θ_star)⁻¹ →
            π = π_star) := by
  intro α b θ_star hw0_eq hw1_eq a c π_star
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hw₀)
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hac_pos : 0 < a + c := add_pos ha_pos hc_pos
  have ha_sq : a ^ 2 = w₀⁻¹ := by dsimp [a]; rw [inv_pow, Real.sq_sqrt hw₀.le]
  have hc_sq : c ^ 2 = (4 * w₁)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hmix_diag : ∀ π : Fin 2 → ℝ,
      ∑ i, π i • m2plItemInfo α b i θ_star =
        Matrix.diagonal (Sum.elim (fun _ ↦ π 0 * w₀) (fun _ ↦ π 1 * w₁)) := by
    intro π; ext r s
    rw [Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, m2plItemInfo_apply, hw0_eq,
      hw1_eq]
    rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [α, eOneI, eOneN]
  have hmix_val : ∀ π : Fin 2 → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 →
      (∑ i, π i • m2plItemInfo α b i θ_star).PosDef →
      0 < π 0 ∧ 0 < π 1 ∧
      weightedAOptCriterion (1 / 4 : ℝ) (∑ i, π i • m2plItemInfo α b i θ_star)⁻¹ =
        a ^ 2 / π 0 + c ^ 2 / π 1 := fun π _ _ hpd ↦ by
    rw [hmix_diag, Matrix.posDef_diagonal_iff] at hpd
    have hp0 : 0 < π 0 := by
      have := hpd (Sum.inl 0); simp only [Sum.elim_inl] at this
      exact pos_of_mul_pos_left this hw₀.le
    have hp1 : 0 < π 1 := by
      have := hpd (Sum.inr 0); simp only [Sum.elim_inr] at this
      exact pos_of_mul_pos_left this hw₁.le
    have hinv : (∑ i, π i • m2plItemInfo α b i θ_star)⁻¹ =
        Matrix.diagonal (Sum.elim (fun _ ↦ (π 0 * w₀)⁻¹) (fun _ ↦ (π 1 * w₁)⁻¹)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hmix_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; cases i <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · field_simp [hp0.ne', hw₀.ne']
      · field_simp [hp1.ne', hw₁.ne']
    have hpd' : (∑ i, π i • m2plItemInfo α b i θ_star).PosDef := by
      rw [hmix_diag, Matrix.posDef_diagonal_iff]
      intro i; cases i <;> [exact mul_pos hp0 hw₀; exact mul_pos hp1 hw₁]
    rw [weightedAOptCriterion_eq_trace_mul (1 / 4 : ℝ) hpd'.inv.posSemidef, hinv,
      weightSqDiag_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply, ↓reduceIte,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      ha_sq, hc_sq]
    refine ⟨hp0, hp1, ?_⟩
    field_simp [hp0.ne', hp1.ne', hw₀.ne', hw₁.ne']
  have hπ0 : ∀ i, 0 ≤ π_star i := fun i ↦ by fin_cases i <;> dsimp [π_star] <;> positivity
  have hπ1 : ∑ i, π_star i = 1 := by
    rw [Fin.sum_univ_two]; dsimp [π_star]; field_simp [hac_pos.ne']
  have hπ_pd : (∑ i, π_star i • m2plItemInfo α b i θ_star).PosDef := by
    rw [hmix_diag, Matrix.posDef_diagonal_iff]
    intro i; dsimp only [π_star]
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> positivity
  have hπ_val : weightedAOptCriterion (1 / 4 : ℝ)
      (∑ i, π_star i • m2plItemInfo α b i θ_star)⁻¹ = (a + c) ^ 2 := by
    rw [(hmix_val π_star hπ0 hπ1 hπ_pd).2.2]
    dsimp [π_star]; field_simp [ha_pos.ne', hc_pos.ne', hac_pos.ne']
  refine ⟨hπ0, hπ1, hπ_pd, fun π h0 h1 hpd ↦ ?_⟩
  obtain ⟨hp0, hp1, hval⟩ := hmix_val π h0 h1 hpd
  have hsum_p : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using h1
  have hid : a ^ 2 / π 0 + c ^ 2 / π 1 - (a + c) ^ 2 =
      (a * π 1 - c * π 0) ^ 2 / (π 0 * π 1) := by
    have h1m : π 1 = 1 - π 0 := by linarith
    have hp1' : 1 - π 0 ≠ 0 := by linarith
    rw [h1m]; field_simp [hp0.ne', hp1']
    ring
  have hsq_nn : 0 ≤ (a * π 1 - c * π 0) ^ 2 / (π 0 * π 1) :=
    div_nonneg (sq_nonneg _) (mul_pos hp0 hp1).le
  refine ⟨by rw [hπ_val, hval]; linarith, fun heq ↦ ?_⟩
  rw [hπ_val, hval] at heq
  have hzero : (a * π 1 - c * π 0) ^ 2 / (π 0 * π 1) = 0 := by linarith
  rcases div_eq_zero_iff.mp hzero with hnum | hden
  · have hlin : a * π 1 - c * π 0 = 0 := sq_eq_zero_iff.mp hnum
    have hp0_eq : π 0 = a / (a + c) := by
      have h1 : π 0 * (a + c) = a := by
        calc π 0 * (a + c) = a * (π 0 + π 1) - (a * π 1 - c * π 0) := by ring
          _ = a * 1 - 0 := by rw [hsum_p, hlin]
          _ = a := by ring
      exact eq_div_of_mul_eq hac_pos.ne' h1
    have hp1_eq : π 1 = c / (a + c) := by
      have h1 : π 1 * (a + c) = c := by
        calc π 1 * (a + c) = c * (π 0 + π 1) + (a * π 1 - c * π 0) := by ring
          _ = c * 1 + 0 := by rw [hsum_p, hlin]
          _ = c := by ring
      exact eq_div_of_mul_eq hac_pos.ne' h1
    ext i; fin_cases i <;> [exact hp0_eq; exact hp1_eq]
  · exact absurd hden (mul_pos hp0 hp1).ne'

/-- **Intended-domain R1 weighted A-optimal witness**: constructs a genuinely adaptive `M = 2`
MCAT process on the `d_I = 1`, `d_N = 1` partitioned space over `ℕ → ℝ` satisfying `AssR1`,
`AssCompact`, `AssDimension`, `IsAdaptiveBernoulliProcess`, genuine response adaptivity
(`∃ ω₁ ω₂, j 3 ω₁ ≠ j 3 ω₂`), `IsWeightedAOptFrom`, `AssUniformBounds`, `AssEigenGrowth`,
`AssInfoStabilization`, Theorem 4.1(1),(3), optimality efficiency ratio `≤ 1`, Theorem 4.2, and
Remarks 4.5--4.6. -/
theorem exists_intended_r1_weightedAOpt_witness :
    Nontrivial (ℕ → ℝ) ∧
    ∃ (P : Measure (ℕ → ℝ))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (b : Fin 2 → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (j : ℕ → (ℕ → ℝ) → Fin 2) (Y : ℕ → (ℕ → ℝ) → Bool)
      (J_size T : ℕ → ℕ)
      (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (π_star : Fin 2 → ℝ)
      (M_star : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      IsProbabilityMeasure P ∧
      AssR1 2 J_size T ∧ Tendsto T atTop atTop ∧ (∀ r, 1 ≤ T r) ∧
      AssCompact Θ θ_star ∧ AssDimension α ∧
      (¬ (m2plItemInfo α b 0 θ_star).PosDef ∧ ¬ (m2plItemInfo α b 1 θ_star).PosDef) ∧
      IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y ∧
      (∃ ω₁ ω₂ : ℕ → ℝ, j 3 ω₁ ≠ j 3 ω₂) ∧
      (∀ t, Measurable (θ_hat t)) ∧
      (∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) ∧
      (∀ ω, IsWeightedAOptFrom α b (1 / 4 : ℝ) 2 (j · ω) (θ_hat · ω)) ∧
      AssUniformBounds α b ∧ AssEigenGrowth α b P j T θ_hat ∧
      AssInfoStabilization α b P j T θ_hat M_star ∧
      (∀ᵐ ω ∂P, Tendsto (fun r ↦ m2plEmpFreq (j · ω) (T r)) atTop (𝓝 π_star)) ∧
      Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P (1 / 4 : ℝ) (fun ω ↦ θ_hat (T r) ω) θ_star)
        atTop (𝓝 (m2plSimplexOptVal α b (1 / 4 : ℝ) θ_star)) ∧
      (∀ (rule_alt : (r : ℕ) → (k : ℕ) → (Fin k → Bool) → Fin 2)
        (θ_tilde : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        {η : ℝ}, 0 < η →
        limsup (fun r ↦ m2plWMSE P (1 / 4 : ℝ) (fun ω ↦ θ_hat (T r) ω) θ_star /
          sSup ((fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) (1 / 4 : ℝ)
            (θ_tilde r) θ) '' (Θ ∩ Metric.closedBall θ_star η))) atTop ≤ 1) ∧
      (∀ [IsProbabilityMeasure P], TendstoInDistribution
        (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
        atTop (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (fun _ ↦ P) (multivariateGaussian 0 M_star⁻¹)) ∧
      (∀ [IsProbabilityMeasure P], TendstoInDistribution
        (fun r ω ↦ (CFC.sqrt ((T r : ℝ)⁻¹ •
          m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))).toEuclideanLin
            (Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)))
        atTop (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (fun _ ↦ P) (multivariateGaussian 0 1)) ∧
      (∀ τ : ℝ, 0 < τ → IsStoppingTime ℱ (m2plStoppingTime α b j θ_hat (1 / 4 : ℝ) τ) ∧
        ∀ᵐ ω ∂P, m2plStoppingTime α b j θ_hat (1 / 4 : ℝ) τ ω ≠ ⊤) := by
  have _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  have _ : IsProbabilityMeasure prodUniform := isProbabilityMeasure_prodUniform
  let U : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.natural U (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
  let α : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := ![eOneI, eOneN]
  let b : Fin 2 → ℝ := ![0, 2]
  let Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := {θ | ∀ i, θ i ∈ Set.Icc (-2 : ℝ) 2}
  let θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
  obtain ⟨hΘ_ne, hΘ_cpt, hΘ_conv, hθ_int⟩ := boxTwo_compact_convex_zero_interior
  have hcomp : AssCompact Θ θ_star := ⟨hΘ_ne, hΘ_cpt, hΘ_conv, hθ_int⟩
  have hdim : AssDimension α := by
    rw [assDimension_iff, eq_top_iff]; intro v _
    have hv : v = v (Sum.inl 0) • α 0 + v (Sum.inr 0) • α 1 := by
      ext i; rcases i with i | i <;> fin_cases i <;> simp [α, eOneI, eOneN]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let δ : ℝ := 1 / 4
  have hδ0 : (0 : ℝ) < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  let j : ℕ → (ℕ → ℝ) → Fin 2 := fun s ω ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ s ω s).1
  let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ s ω s).2
  let θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun t ω ↦
    m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (j · ω) (Y · ω) t
  obtain ⟨hj_meas, hY_meas_ind, hθ_adapted⟩ :=
    measurable_r1Hist_and_MLE α b Θ hΘ_ne hΘ_cpt θ_star δ
  have hθ_meas : ∀ t, Measurable (θ_hat t) := fun t ↦ (hθ_adapted t).mono (ℱ.le t) le_rfl
  have hY_eq_thresh : ∀ s, 1 ≤ s → Y s = fun ω ↦ decide (ω s ≤ m2plProb α b (j s ω) θ_star) := by
    intro s hs; ext ω
    cases s with
    | zero => omega
    | succ m => simp [Y, j, r1Hist]
  have hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ prodUniform j Y := by
    have hp_mem : ∀ a, m2plProb α b a θ_star ∈ Set.Icc (0 : ℝ) 1 := fun a ↦
      ⟨(m2plProb_pos α b a θ_star).le, (m2plProb_lt_one α b a θ_star).le⟩
    have h0 := (isAdaptiveBernoulliProcess_of_threshold (fun a ↦ m2plProb α b a θ_star)
      hp_mem j hj_meas).2
    refine fun s hs ↦ ⟨(h0 s hs).1, hY_meas_ind s hs, ?_⟩
    have hfun : (fun ω ↦ if Y s ω = true then (1 : ℝ) else 0) =
        fun ω ↦ if decide (ω s ≤ m2plProb α b (j s ω) θ_star) = true then 1 else 0 := by
      ext ω; rw [congrFun (hY_eq_thresh s hs) ω]
    rw [hfun]
    exact (h0 s hs).2.2
  have hj1 : ∀ ω, j 1 ω = 0 := fun ω ↦ by simp [j, r1Hist]
  have hj2 : ∀ ω, j 2 ω = 1 := fun ω ↦ by simp [j, r1Hist]
  have hcum2_pd : ∀ ω θ, (m2plCumInfo α b (j · ω) 2 θ).PosDef := fun ω θ ↦ by
    rw [m2plCumInfo_posDef_iff_span, eq_top_iff]; intro v _
    have h1 : α (j 1 ω) = eOneI := by simp [hj1 ω, α]
    have h2 : α (j 2 ω) = eOneN := by simp [hj2 ω, α]
    have hv : v = v (Sum.inl 0) • α (j 1 ω) + v (Sum.inr 0) • α (j 2 ω) := by
      rw [h1, h2]; ext i; rcases i with i | i <;> fin_cases i <;> simp [eOneI, eOneN]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j 1 ω, ⟨1, by decide, rfl⟩, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j 2 ω, ⟨2, by decide, rfl⟩, rfl⟩))
  have hopt_all : ∀ ω, IsWeightedAOptFrom α b δ 2 (j · ω) (θ_hat · ω) := fun ω ↦ by
    refine ⟨by norm_num, ⟨θ_star, hcum2_pd ω θ_star⟩, fun t ht a ↦ ?_⟩
    have hcum_pd : (m2plCumInfo α b (j · ω) t (θ_hat t ω)).PosDef :=
      m2plCumInfo_posDef_of_ge α b (j · ω) (hcum2_pd ω (θ_hat t ω)) t ht (θ_hat t ω)
    have hpd_next : ∀ c : Fin 2,
        (m2plCumInfo α b (j · ω) t (θ_hat t ω) + m2plItemInfo α b c (θ_hat t ω)).PosDef :=
      fun c ↦ hcum_pd.add_posSemidef (m2plItemInfo_posSemidef α b c (θ_hat t ω))
    have ht0 : t ≠ 0 := by omega
    have ht1 : t ≠ 1 := by omega
    have hj_succ : j (t + 1) ω =
        if (weightSqDiag 1 1 δ * (m2plCumInfo α b (j · ω) t (θ_hat t ω) +
            m2plItemInfo α b 0 (θ_hat t ω))⁻¹).trace ≤
          (weightSqDiag 1 1 δ * (m2plCumInfo α b (j · ω) t (θ_hat t ω) +
            m2plItemInfo α b 1 (θ_hat t ω))⁻¹).trace then 0 else 1 := by
      have hcongr_cum : m2plCumInfo α b
          (fun s ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ t ω s).1) t (θ_hat t ω) =
          m2plCumInfo α b (j · ω) t (θ_hat t ω) := by
        rw [m2plCumInfo_def, m2plCumInfo_def]
        exact Finset.sum_congr rfl fun s hs ↦ by
          simp [j, r1Hist_eq_of_le α b Θ hΘ_ne hΘ_cpt θ_star δ (Finset.mem_Icc.mp hs).2 ω]
      have hcongr_mle : m2plCanonMLE α b Θ hΘ_ne hΘ_cpt
          (fun s ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ t ω s).1)
          (fun s ↦ (r1Hist α b Θ hΘ_ne hΘ_cpt θ_star δ t ω s).2) t = θ_hat t ω :=
        m2plCanonMLE_congr α b Θ hΘ_ne hΘ_cpt fun s hs ↦ by
          simp [j, Y, r1Hist_eq_of_le α b Θ hΘ_ne hΘ_cpt θ_star δ (Finset.mem_Icc.mp hs).2 ω]
      simp only [j, r1Hist, ↓reduceIte, ht0, ht1, hcongr_mle]
      rw [hcongr_cum]
    rw [weightedAOptCriterion_eq_trace_mul δ (hpd_next (j (t + 1) ω)).inv.posSemidef,
      weightedAOptCriterion_eq_trace_mul δ (hpd_next a).inv.posSemidef, hj_succ]
    by_cases ha0 : a = 0
    · subst ha0; split_ifs with hle <;> linarith
    · have ha1 : a = 1 := Fin.ext (by
        have := a.isLt; have hne : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h); omega)
      subst ha1; split_ifs with hle <;> linarith
  have h_adapt : ∃ ω₁ ω₂ : ℕ → ℝ, j 3 ω₁ ≠ j 3 ω₂ := by
    let ω₁ : ℕ → ℝ := fun _ ↦ 0
    let ω₂ : ℕ → ℝ := fun _ ↦ 1
    have hY1_1 : Y 1 ω₁ = true := by
      rw [hY_eq_thresh 1 le_rfl]; simp [ω₁, (m2plProb_pos α b (j 1 ω₁) θ_star).le]
    have hY2_1 : Y 2 ω₁ = true := by
      rw [hY_eq_thresh 2 (by norm_num)]; simp [ω₁, (m2plProb_pos α b (j 2 ω₁) θ_star).le]
    have hY1_2 : Y 1 ω₂ = false := by
      rw [hY_eq_thresh 1 le_rfl]
      simp [ω₂, not_le.mpr (m2plProb_lt_one α b (j 1 ω₂) θ_star)]
    have hY2_2 : Y 2 ω₂ = false := by
      rw [hY_eq_thresh 2 (by norm_num)]
      simp [ω₂, not_le.mpr (m2plProb_lt_one α b (j 2 ω₂) θ_star)]
    let θ_top : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![2] ![2])
    let θ_bot : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![-2] ![-2])
    have hθ_top_mem : θ_top ∈ Θ := fun i ↦ by
      rcases i with i | i <;> fin_cases i <;> simp [θ_top]
    have hθ_bot_mem : θ_bot ∈ Θ := fun i ↦ by
      rcases i with i | i <;> fin_cases i <;> simp [θ_bot]
    have hθ_hat1 : θ_hat 2 ω₁ = θ_top := by
      refine (isM2PLMaxLik_eq_canonMLE_of_posDef α b hΘ_ne hΘ_cpt hΘ_conv (j · ω₁) (Y · ω₁) 2
        (hcum2_pd ω₁ θ_star) ⟨hθ_top_mem, fun θ hθ ↦ ?_⟩).symm
      change m2plTotalLogLik α b (j · ω₁) (Y · ω₁) 2 θ ≤
        m2plTotalLogLik α b (j · ω₁) (Y · ω₁) 2 θ_top
      rw [m2plTotalLogLik_def, m2plTotalLogLik_def, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp only [hj1 ω₁, hj2 ω₁, hY1_1, hY2_1, ← log_m2plDensity_eq_m2plLogLik, m2plDensity_true]
      have h0 : m2plProb α b 0 θ ≤ m2plProb α b 0 θ_top := monotone_sigmoid <| by
        simp only [α, b, Matrix.cons_val_zero, inner_eOneI, sub_zero, θ_top]
        exact (hθ (Sum.inl 0)).2
      have h1 : m2plProb α b 1 θ ≤ m2plProb α b 1 θ_top := monotone_sigmoid <| by
        change ⟪α 1, θ⟫_ℝ - b 1 ≤ ⟪α 1, θ_top⟫_ℝ - b 1
        have hα1 : α 1 = eOneN := rfl
        have hb1 : b 1 = 2 := rfl
        rw [hα1, hb1, inner_eOneN, inner_eOneN]
        have htop_inr : θ_top (Sum.inr 0) = 2 := rfl
        rw [htop_inr]
        linarith [(hθ (Sum.inr 0)).2]
      exact add_le_add (Real.log_le_log (m2plProb_pos _ _ _ _) h0)
        (Real.log_le_log (m2plProb_pos _ _ _ _) h1)
    have hθ_hat2 : θ_hat 2 ω₂ = θ_bot := by
      refine (isM2PLMaxLik_eq_canonMLE_of_posDef α b hΘ_ne hΘ_cpt hΘ_conv (j · ω₂) (Y · ω₂) 2
        (hcum2_pd ω₂ θ_star) ⟨hθ_bot_mem, fun θ hθ ↦ ?_⟩).symm
      change m2plTotalLogLik α b (j · ω₂) (Y · ω₂) 2 θ ≤
        m2plTotalLogLik α b (j · ω₂) (Y · ω₂) 2 θ_bot
      rw [m2plTotalLogLik_def, m2plTotalLogLik_def, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp only [hj1 ω₂, hj2 ω₂, hY1_2, hY2_2, ← log_m2plDensity_eq_m2plLogLik, m2plDensity_false]
      have h0 : m2plProb α b 0 θ_bot ≤ m2plProb α b 0 θ := monotone_sigmoid <| by
        simp only [α, b, Matrix.cons_val_zero, inner_eOneI, sub_zero, θ_bot]
        exact (hθ (Sum.inl 0)).1
      have h1 : m2plProb α b 1 θ_bot ≤ m2plProb α b 1 θ := monotone_sigmoid <| by
        change ⟪α 1, θ_bot⟫_ℝ - b 1 ≤ ⟪α 1, θ⟫_ℝ - b 1
        have hα1 : α 1 = eOneN := rfl
        have hb1 : b 1 = 2 := rfl
        rw [hα1, hb1, inner_eOneN, inner_eOneN]
        have hbot_inr : θ_bot (Sum.inr 0) = -2 := rfl
        rw [hbot_inr]
        linarith [(hθ (Sum.inr 0)).1]
      exact add_le_add
        (Real.log_le_log (one_sub_m2plProb_pos _ _ _ _) (sub_le_sub_left h0 1))
        (Real.log_le_log (one_sub_m2plProb_pos _ _ _ _) (sub_le_sub_left h1 1))
    have hstep_diff : ∀ ω (θ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        let w₀ := m2plScalarFisher α b 0 θ
        let w₁ := m2plScalarFisher α b 1 θ
        weightedAOptCriterion δ (m2plCumInfo α b (j · ω) 2 θ + m2plItemInfo α b 0 θ)⁻¹ -
          weightedAOptCriterion δ (m2plCumInfo α b (j · ω) 2 θ + m2plItemInfo α b 1 θ)⁻¹ =
        (w₀ - 4 * w₁) / (8 * w₀ * w₁) := fun ω θ ↦ by
      dsimp only
      set w₀ := m2plScalarFisher α b 0 θ
      set w₁ := m2plScalarFisher α b 1 θ
      have hw0_pos : 0 < w₀ := m2plScalarFisher_pos α b 0 θ
      have hw1_pos : 0 < w₁ := m2plScalarFisher_pos α b 1 θ
      have hdiag : ∀ w0 w1 : ℝ, 0 < w0 → 0 < w1 →
          weightedAOptCriterion δ
            (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ w0) (fun _ : Fin 1 ↦ w1)))⁻¹ =
          w0⁻¹ + (1 / 4 : ℝ) * w1⁻¹ := fun w0 w1 h0 h1 ↦ by
        have hpd :
            (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ w0) (fun _ : Fin 1 ↦ w1))).PosDef := by
          rw [Matrix.posDef_diagonal_iff]; intro i; cases i <;> assumption
        have hinv :
            (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ w0) (fun _ : Fin 1 ↦ w1)))⁻¹ =
            Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ w0⁻¹) (fun _ : Fin 1 ↦ w1⁻¹)) := by
          refine Matrix.inv_eq_right_inv ?_
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; ext i; cases i <;> simp [h0.ne', h1.ne']
        rw [weightedAOptCriterion_eq_trace_mul δ hpd.inv.posSemidef, hinv, weightSqDiag_def,
          Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
          Sum.elim_inr, one_mul, δ]
      have hmat0 : m2plCumInfo α b (j · ω) 2 θ + m2plItemInfo α b 0 θ =
          Matrix.diagonal (Sum.elim (fun _ ↦ 2 * w₀) (fun _ ↦ w₁)) := by
        rw [m2plCumInfo_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
          hj1 ω, hj2 ω]
        ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
          simp [α, eOneI, eOneN, m2plItemInfo_apply, w₀, w₁]; ring
      have hmat1 : m2plCumInfo α b (j · ω) 2 θ + m2plItemInfo α b 1 θ =
          Matrix.diagonal (Sum.elim (fun _ ↦ w₀) (fun _ ↦ 2 * w₁)) := by
        rw [m2plCumInfo_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
          hj1 ω, hj2 ω]
        ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
          simp [α, eOneI, eOneN, m2plItemInfo_apply, w₀, w₁]; ring
      rw [hmat0, hmat1, hdiag (2 * w₀) w₁ (by positivity) hw1_pos,
        hdiag w₀ (2 * w₁) hw0_pos (by positivity)]
      field_simp [hw0_pos.ne', hw1_pos.ne']; ring
    have hj3_1 : j 3 ω₁ = 0 := by
      have hw0_le : m2plScalarFisher α b 0 θ_top ≤ 1 / 4 := m2plScalarFisher_le_quarter _ _ _ _
      have hw1_eq : m2plScalarFisher α b 1 θ_top = 1 / 4 := by
        simp [m2plScalarFisher_def, m2plProb_def, α, b, θ_top, inner_eOneN, Real.sigmoid_zero]
        norm_num
      have hdiff_lt : weightedAOptCriterion δ (m2plCumInfo α b (j · ω₁) 2 (θ_hat 2 ω₁) +
            m2plItemInfo α b 0 (θ_hat 2 ω₁))⁻¹ -
          weightedAOptCriterion δ (m2plCumInfo α b (j · ω₁) 2 (θ_hat 2 ω₁) +
            m2plItemInfo α b 1 (θ_hat 2 ω₁))⁻¹ < 0 := by
        rw [hstep_diff ω₁ (θ_hat 2 ω₁), hθ_hat1]
        exact div_neg_of_neg_of_pos (by linarith)
          (mul_pos (mul_pos (by norm_num) (m2plScalarFisher_pos α b 0 θ_top))
            (m2plScalarFisher_pos α b 1 θ_top))
      have hstep := (isWeightedAOptStep_iff α b δ (j · ω₁) 2 (θ_hat 2 ω₁) (j 3 ω₁)).mp
        ((hopt_all ω₁).2.2 2 le_rfl)
      by_contra hne
      have hj1_val : j 3 ω₁ = 1 := Fin.ext (by
        have := (j 3 ω₁).isLt
        have h0 : (j 3 ω₁).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        omega)
      linarith [hj1_val ▸ hstep 0]
    have hj3_2 : j 3 ω₂ = 1 := by
      have hexp : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp2 : (6.25 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have hexp_neg2 : Real.exp (-2) < 4 / 25 := by
        rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith
      have hsf_ineq : 4 * m2plScalarFisher α b 1 θ_bot < m2plScalarFisher α b 0 θ_bot := by
        have hs0 : m2plScalarFisher α b 0 θ_bot = Real.exp (-2) / (1 + Real.exp (-2)) ^ 2 := by
          rw [m2plScalarFisher_def, m2plProb_def]
          simp [α, b, θ_bot, inner_eOneI, Real.sigmoid_def, Real.exp_neg]
          field_simp [(by positivity : 0 < 1 + Real.exp 2).ne']
          rw [show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg, inv_inv]]
          field_simp [(Real.exp_pos (-2)).ne']; ring
        have hs1 : m2plScalarFisher α b 1 θ_bot = Real.exp (-4) / (1 + Real.exp (-4)) ^ 2 := by
          rw [m2plScalarFisher_def, m2plProb_def]
          have hi : ⟪α 1, θ_bot⟫_ℝ - b 1 = -4 := by
            simp [α, b, θ_bot, inner_eOneN]; norm_num
          rw [hi, Real.sigmoid_def]
          have he : Real.exp (-(-4 : ℝ)) = (Real.exp (-4))⁻¹ := by
            rw [neg_neg, Real.exp_neg, inv_inv]
          rw [he]; field_simp [(Real.exp_pos (-4)).ne']; ring
        rw [hs0, hs1]
        have he4_eq : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
          rw [show (-4 : ℝ) = -2 + (-2) by norm_num, Real.exp_add]
        have he2_pos : 0 < Real.exp (-2) := Real.exp_pos _
        have he4_pos : 0 < Real.exp (-4) := Real.exp_pos _
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
        have h1 : (1 + Real.exp (-2)) ^ 2 < (29 / 25 : ℝ) ^ 2 := by nlinarith
        have h2 : 4 * Real.exp (-2) * (1 + Real.exp (-2)) ^ 2 <
            4 * (4 / 25) * (29 / 25) ^ 2 := by nlinarith
        have h3 : (4 : ℝ) * (4 / 25) * (29 / 25) ^ 2 < 1 := by norm_num
        have h4 : 1 < (1 + Real.exp (-4)) ^ 2 := by nlinarith
        rw [he4_eq]
        nlinarith [mul_lt_mul_of_pos_left ((h2.trans h3).trans h4) he2_pos]
      have hdiff_pos : 0 < weightedAOptCriterion δ (m2plCumInfo α b (j · ω₂) 2 (θ_hat 2 ω₂) +
            m2plItemInfo α b 0 (θ_hat 2 ω₂))⁻¹ -
          weightedAOptCriterion δ (m2plCumInfo α b (j · ω₂) 2 (θ_hat 2 ω₂) +
            m2plItemInfo α b 1 (θ_hat 2 ω₂))⁻¹ := by
        rw [hstep_diff ω₂ (θ_hat 2 ω₂), hθ_hat2]
        exact div_pos (by linarith)
          (mul_pos (mul_pos (by norm_num) (m2plScalarFisher_pos α b 0 θ_bot))
            (m2plScalarFisher_pos α b 1 θ_bot))
      have hstep := (isWeightedAOptStep_iff α b δ (j · ω₂) 2 (θ_hat 2 ω₂) (j 3 ω₂)).mp
        ((hopt_all ω₂).2.2 2 le_rfl)
      by_contra hne
      have hj2_val : j 3 ω₂ = 0 := Fin.ext (by
        have := (j 3 ω₂).isLt
        have h1 : (j 3 ω₂).val ≠ 1 := fun hv ↦ hne (Fin.ext hv)
        omega)
      linarith [hj2_val ▸ hstep 1]
    exact ⟨ω₁, ω₂, by rw [hj3_1, hj3_2]; decide⟩
  let J_size : ℕ → ℕ := fun r ↦ 2 * (r + 2)
  let T : ℕ → ℕ := fun r ↦ r + 2
  have hR1 : AssR1 2 J_size T :=
    ⟨by norm_num, fun r ↦ ⟨by dsimp [J_size]; omega, ⟨r + 2, rfl⟩, by simp [J_size, T]⟩,
      tendsto_atTop_mono (fun r ↦ show r + 2 ≤ 2 * (r + 2) by omega) (tendsto_add_atTop_nat 2)⟩
  have hT_top : Tendsto T atTop atTop := tendsto_add_atTop_nat 2
  have hT_pos : ∀ r, 1 ≤ T r := fun r ↦ by dsimp [T]; omega
  have hnpd : ¬ (m2plItemInfo α b 0 θ_star).PosDef ∧ ¬ (m2plItemInfo α b 1 θ_star).PosDef := by
    refine ⟨fun hpd ↦ ?_, fun hpd ↦ ?_⟩
    · have h0 := hpd.diag_pos (i := Sum.inr 0)
      simp [m2plItemInfo_apply, α, eOneI] at h0
    · have h0 := hpd.diag_pos (i := Sum.inl 0)
      simp [m2plItemInfo_apply, α, eOneN] at h0
  obtain ⟨π0, π1, hπ_pd, hπ_uniq⟩ := r1_simplex_opt_formula
    (m2plScalarFisher_pos α b 0 θ_star) (m2plScalarFisher_pos α b 1 θ_star) rfl rfl
  set a_sc : ℝ := (Real.sqrt (m2plScalarFisher α b 0 θ_star))⁻¹
  set c_sc : ℝ := (Real.sqrt (4 * m2plScalarFisher α b 1 θ_star))⁻¹
  let π_star : Fin 2 → ℝ := ![a_sc / (a_sc + c_sc), c_sc / (a_sc + c_sc)]
  obtain ⟨_, hUnif, hEigen, M_star, ⟨_, _, _, _, hStab⟩, _⟩ :=
    r1_weightedAOpt_verifies_normality_assumptions α b hδ0 hδ1 hR1 hproc hT_top hcomp hdim
      (ae_of_all _ hopt_all) (fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hemp := (m2pl_weightedAOpt_empFreq_tendsto_ae α b hδ0 hδ1 hR1 hproc hT_top hcomp hdim
    (ae_of_all _ hopt_all) (fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
    π0 π1 hπ_pd hπ_uniq).2
  have hwmse := (m2pl_weightedAOpt_wmse_tendsto_min α b hδ0 hδ1 hR1 hproc hT_top hT_pos hcomp hdim
    (ae_of_all _ hopt_all) (fun r ↦ hθ_meas (T r))
    (fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)).2
  have hratio := (m2pl_weightedAOpt_limsup_wmse_div_le_one α b hδ0 hδ1 hR1 hproc hT_top hT_pos
    hcomp hdim (ae_of_all _ hopt_all) (fun r ↦ hθ_meas (T r))
    (fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)).2
  obtain ⟨_, _, hnorm, _⟩ := m2plMLE_normality_r1 id α b rfl rfl hR1 hproc hT_top hT_pos hcomp
    hEigen hStab (fun r ↦ hθ_meas (T r)) (fun r ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hplug := m2plMLE_plugin_tendstoInDistribution_stdGaussian hproc hT_top hT_pos hcomp hEigen
    hStab hUnif (fun r ↦ hθ_meas (T r)) (fun r ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hstop : ∀ τ : ℝ, 0 < τ → IsStoppingTime ℱ (m2plStoppingTime α b j θ_hat δ τ) ∧
      ∀ᵐ ω ∂prodUniform, m2plStoppingTime α b j θ_hat δ τ ω ≠ ⊤ := fun τ hτ ↦
    ⟨isStoppingTime_m2plStoppingTime α b j θ_hat hj_meas (fun t _ ↦ hθ_adapted t) δ τ,
      ae_ne_top_m2plStoppingTime α b j θ_hat hT_top hT_pos hEigen hδ0.le hτ⟩
  exact ⟨inferInstance, prodUniform, ℱ, α, b, Θ, θ_star, j, Y, J_size, T, θ_hat, π_star, M_star,
    inferInstance, hR1, hT_top, hT_pos, hcomp, hdim, hnpd, hproc, h_adapt, hθ_meas,
    fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _, hopt_all, hUnif, hEigen, hStab, hemp,
    hwmse, hratio, fun {_} ↦ hnorm, fun {_} ↦ hplug, hstop⟩

end R1Witness

section R2Witness

private lemma tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, u k) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu (ε / 2) (half_pos hε))
  let N : ℕ := max N₀ 1
  let C : ℝ := ∑ k ∈ Finset.range N, |u k - L|
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * max C 0 / ε)
  refine eventually_atTop.mpr ⟨max (N + 1) K, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hdiff : (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, u k - L =
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (u k - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  have hsum_split : ∑ k ∈ Finset.range m, |u k - L| =
      C + ∑ k ∈ Finset.Ico N m, |u k - L| := by
    dsimp only [C]
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive (fun k ↦ |u k - L|) (Nat.zero_le N) hmN]
  have htail : ∑ k ∈ Finset.Ico N m, |u k - L| ≤ ((m : ℝ) - (N : ℝ)) * (ε / 2) := by
    have hterm : ∀ k ∈ Finset.Ico N m, |u k - L| ≤ ε / 2 := fun k hk ↦ by
      have hk_ge : N₀ ≤ k := (le_max_left _ _).trans (Finset.mem_Ico.mp hk).1
      simpa [Real.dist_eq] using (hN₀ k hk_ge).le
    calc ∑ k ∈ Finset.Ico N m, |u k - L|
        ≤ ∑ _k ∈ Finset.Ico N m, (ε / 2) := Finset.sum_le_sum hterm
      _ = ((m - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ = ((m : ℝ) - (N : ℝ)) * (ε / 2) := by rw [Nat.cast_sub hmN]
  have hC_lt : (m : ℝ)⁻¹ * C < ε / 2 := by
    have hm_gt : 2 * max C 0 / ε < (m : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast (le_max_right _ _).trans hm)
    have hC_mul : max C 0 < (ε / 2) * (m : ℝ) := by
      have h1 := (div_lt_iff₀ hε).mp hm_gt; linarith
    have hC_lt2 : C < (ε / 2) * (m : ℝ) := (le_max_left C 0).trans_lt hC_mul
    calc (m : ℝ)⁻¹ * C < (m : ℝ)⁻¹ * ((ε / 2) * (m : ℝ)) :=
          mul_lt_mul_of_pos_left hC_lt2 (inv_pos.mpr hm_pos)
      _ = ε / 2 := by field_simp [hm_pos.ne']
  have htail_le : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico N m, |u k - L| ≤ ε / 2 := by
    have h1 : ((m : ℝ) - (N : ℝ)) * (ε / 2) ≤ (m : ℝ) * (ε / 2) := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N, hε]
    calc (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico N m, |u k - L|
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (htail.trans h1) (inv_nonneg.mpr hm_pos.le)
      _ = ε / 2 := by field_simp [hm_pos.ne']
  have htri := Finset.abs_sum_le_sum_abs (fun k ↦ u k - L) (Finset.range m)
  have hmul_tri := mul_le_mul_of_nonneg_left (htri.trans_eq hsum_split) (inv_nonneg.mpr hm_pos.le)
  linarith

/-- **Intended-domain R2 distinct-items witness**: constructs a genuinely adaptive MCAT process on
`J = ℕ` (`d_I = 1`, `d_N = 1`) with pairwise distinct calibrated items `(α k, b k)`, injective
operational selection within `Finset.Icc 1 (J_size r)`, genuine response adaptivity
(`∃ ω₁ ω₂, j 3 ω₁ ≠ j 3 ω₂`), `AssR2`, `AssCompact`, `AssUniformBounds`, `AssEigenGrowth`,
`AssInfoStabilization ... ((1 / 8 : ℝ) • 1)`, Theorem 4.2, and Remarks 4.5--4.6. -/
theorem exists_intended_r2_distinct_items_witness :
    Nontrivial (ℕ → ℝ) ∧
    ∃ (P : Measure (ℕ → ℝ))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (α : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (b : ℕ → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (j : ℕ → (ℕ → ℝ) → ℕ) (Y : ℕ → (ℕ → ℝ) → Bool)
      (J_size T : ℕ → ℕ)
      (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      IsProbabilityMeasure P ∧
      (∀ k₁ k₂ : ℕ, (α k₁, b k₁) = (α k₂, b k₂) → k₁ = k₂) ∧
      AssR2 J_size T ∧ Tendsto T atTop atTop ∧ (∀ r, 1 ≤ T r) ∧
      AssCompact Θ θ_star ∧
      IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y ∧
      (∃ ω₁ ω₂ : ℕ → ℝ, j 3 ω₁ ≠ j 3 ω₂) ∧
      (∀ r ω, Set.InjOn (j · ω) (Finset.Icc 1 (T r)) ∧
        ∀ s ∈ Finset.Icc 1 (T r), j s ω ∈ Finset.Icc 1 (J_size r)) ∧
      (∀ t, Measurable (θ_hat t)) ∧
      (∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) ∧
      AssUniformBounds α b ∧ AssEigenGrowth α b P j T θ_hat ∧
      AssInfoStabilization α b P j T θ_hat ((1 / 8 : ℝ) • 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) ∧
      (∀ [IsProbabilityMeasure P], TendstoInDistribution
        (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
        atTop (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (fun _ ↦ P) (multivariateGaussian 0 ((1 / 8 : ℝ) • 1)⁻¹)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
          atTop (𝓝 (weightedAOptCriterion δ
            ((1 / 8 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))⁻¹))) ∧
      (∀ [IsProbabilityMeasure P], TendstoInDistribution
        (fun r ω ↦ (CFC.sqrt ((T r : ℝ)⁻¹ •
          m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))).toEuclideanLin
            (Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)))
        atTop (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (fun _ ↦ P) (multivariateGaussian 0 1)) ∧
      (∀ δ τ : ℝ, 0 ≤ δ → 0 < τ → IsStoppingTime ℱ (m2plStoppingTime α b j θ_hat δ τ) ∧
        ∀ᵐ ω ∂P, m2plStoppingTime α b j θ_hat δ τ ω ≠ ⊤) := by
  have _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  have _ : IsProbabilityMeasure prodUniform := isProbabilityMeasure_prodUniform
  let U : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.natural U (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
  have hU_meas_le : ∀ {k n : ℕ}, k ≤ n → Measurable[ℱ n] (U k) := fun {k n} hkn ↦ by
    change Measurable[⨆ i ≤ n, MeasurableSpace.comap (U i) inferInstance] (U k)
    exact (comap_measurable (U k)).mono
      (le_iSup₂ (f := fun i (_ : i ≤ n) ↦ MeasurableSpace.comap (U i) inferInstance) k hkn) le_rfl
  let α : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun k ↦ if k % 2 = 0 then eOneI else eOneN
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)
  have hdist : ∀ k₁ k₂ : ℕ, (α k₁, b k₁) = (α k₂, b k₂) → k₁ = k₂ := fun k₁ k₂ heq ↦ by
    have hb : (1 / 2 : ℝ) / ((k₁ : ℝ) + 1) = (1 / 2 : ℝ) / ((k₂ : ℝ) + 1) :=
      congrArg Prod.snd heq
    have hnat : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
      have hmul := congrArg (fun x ↦ x * (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1))) hb
      field_simp [h1.ne', h2.ne'] at hmul
      linarith
    exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  let Θ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := {θ | ∀ i, θ i ∈ Set.Icc (-2 : ℝ) 2}
  let θ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
  obtain ⟨hΘ_ne, hΘ_cpt, hΘ_conv, hθ_int⟩ := boxTwo_compact_convex_zero_interior
  have hcomp : AssCompact Θ θ_star := ⟨hΘ_ne, hΘ_cpt, hΘ_conv, hθ_int⟩
  let Y₁ : (ℕ → ℝ) → Bool := fun ω ↦ decide (ω 1 ≤ m2plProb α b 1 θ_star)
  have hY₁_meas : Measurable[ℱ 1] Y₁ := by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱ 1
    have hS : MeasurableSet[ℱ 1] {ω | U 1 ω ≤ m2plProb α b 1 θ_star} :=
      measurableSet_le (hU_meas_le le_rfl) measurable_const
    have h_eq : Y₁ = fun ω ↦ if ω ∈ {ω | U 1 ω ≤ m2plProb α b 1 θ_star} then true else false := by
      ext ω; simp [Y₁, U]
    rw [h_eq]; exact measurable_const.ite hS measurable_const
  let j : ℕ → (ℕ → ℝ) → ℕ := fun s ω ↦
    if s = 3 then (if Y₁ ω then 3 else 4)
    else if s = 4 then (if Y₁ ω then 4 else 3) else s
  have hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s) := fun s hs ↦ by
    dsimp only [j]
    split_ifs with h3 h4
    · subst h3; exact measurable_const.ite
        ((hY₁_meas.mono (ℱ.mono (by omega)) le_rfl) (measurableSet_singleton true)) measurable_const
    · subst h4; exact measurable_const.ite
        ((hY₁_meas.mono (ℱ.mono (by omega)) le_rfl) (measurableSet_singleton true)) measurable_const
    · exact measurable_const
  let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ decide (ω s ≤ m2plProb α b (j s ω) θ_star)
  have hp_mem : ∀ a, m2plProb α b a θ_star ∈ Set.Icc (0 : ℝ) 1 := fun a ↦
    ⟨(m2plProb_pos α b a θ_star).le, (m2plProb_lt_one α b a θ_star).le⟩
  obtain ⟨hY_meas, hproc⟩ := isAdaptiveBernoulliProcess_of_threshold
    (fun a ↦ m2plProb α b a θ_star) hp_mem j hj_meas
  let J_size : ℕ → ℕ := fun r ↦ 2 * (r + 2)
  let T : ℕ → ℕ := fun r ↦ 2 * (r + 2)
  have hR2 : AssR2 J_size T := ⟨fun _ _ h ↦ by dsimp [J_size]; omega,
    tendsto_atTop_mono (fun r ↦ show r + 2 ≤ 2 * (r + 2) by omega) (tendsto_add_atTop_nat 2),
    fun _ ↦ le_rfl⟩
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun r ↦ show r + 2 ≤ 2 * (r + 2) by omega) (tendsto_add_atTop_nat 2)
  have hT_pos : ∀ r, 1 ≤ T r := fun r ↦ by dsimp [T]; omega
  have h_adapt : ∃ ω₁ ω₂ : ℕ → ℝ, j 3 ω₁ ≠ j 3 ω₂ := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    have h0 : Y₁ (fun _ ↦ 0) = true := by
      simp [Y₁, (m2plProb_pos α b 1 θ_star).le]
    have h1 : Y₁ (fun _ ↦ 1) = false := by
      simp [Y₁, not_le.mpr (m2plProb_lt_one α b 1 θ_star)]
    simp [j, h0, h1]
  have h_inj : ∀ r ω, Set.InjOn (j · ω) (Finset.Icc 1 (T r)) ∧
      ∀ s ∈ Finset.Icc 1 (T r), j s ω ∈ Finset.Icc 1 (J_size r) := fun r ω ↦ by
    have hmem : ∀ s ∈ Finset.Icc 1 (T r), j s ω ∈ Finset.Icc 1 (J_size r) := fun s hs ↦ by
      have hs' := Finset.mem_Icc.mp hs
      have h4 : 4 ≤ J_size r := by dsimp [J_size]; omega
      dsimp only [j]
      split_ifs <;> simp only [Finset.mem_Icc] <;> omega
    refine ⟨fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, hmem⟩
    dsimp only [j] at heq
    by_cases hy : Y₁ ω = true <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at heq <;>
      split_ifs at heq <;> omega
  let θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun t ω ↦
    m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (j · ω) (Y · ω) t
  have hθ_adapted : ∀ t, Measurable[ℱ t] (θ_hat t) := fun t ↦
    measurable_m2plCanonMLE α b Θ hΘ_ne hΘ_cpt (ℱ t) j Y t
      (fun s hs ↦ (hj_meas s (Finset.mem_Icc.mp hs).1).mono
        (ℱ.mono (by have := (Finset.mem_Icc.mp hs).2; omega)) le_rfl)
      (fun s hs ↦ (hY_meas s (Finset.mem_Icc.mp hs).1).mono
        (ℱ.mono (Finset.mem_Icc.mp hs).2) le_rfl)
  have hθ_meas : ∀ t, Measurable (θ_hat t) := fun t ↦ (hθ_adapted t).mono (ℱ.le t) le_rfl
  have hα_bdd : ∀ k, ‖α k‖ ≤ 1 := fun k ↦ by
    dsimp only [α]; split_ifs <;> [exact norm_eOneI.le; exact norm_eOneN.le]
  have hb_bdd : ∀ k, |b k| ≤ 1 / 2 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    rw [abs_of_nonneg (by dsimp [b]; positivity)]
    exact div_le_self (by norm_num) hk1
  have hUnif : AssUniformBounds α b := ⟨1, 1 / 2, zero_le_one, by norm_num, hα_bdd, hb_bdd⟩
  obtain ⟨m₁, m₂, hm₁_pos, _, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_cpt hα_bdd hb_bdd
  have hsum_swap : ∀ (f : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (ω : ℕ → ℝ) (m : ℕ),
      2 ≤ m → ∑ s ∈ Finset.Icc 1 (2 * m), f (j s ω) = ∑ s ∈ Finset.Icc 1 (2 * m), f s :=
    fun f ω m hm ↦ by
      refine Finset.sum_bij (fun s _ ↦ j s ω) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
        (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      · have hs' := Finset.mem_Icc.mp hs; dsimp only [j]
        split_ifs <;> simp only [Finset.mem_Icc] <;> omega
      · exact (h_inj (m - 2) ω).1 (by simpa [T, show m - 2 + 2 = m by omega] using hs₁)
          (by simpa [T, show m - 2 + 2 = m by omega] using hs₂) heq
      · have ht' := Finset.mem_Icc.mp ht
        by_cases hy : Y₁ ω = true
        · refine ⟨t, ht, ?_⟩; dsimp only [j]; split_ifs <;> simp [*]
        · have hyf : Y₁ ω = false := Bool.eq_false_iff.mpr hy
          by_cases ht3 : t = 3
          · subst ht3; refine ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [j, hyf]⟩
          · by_cases ht4 : t = 4
            · subst ht4; refine ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [j, hyf]⟩
            · refine ⟨t, ht, by simp [j, ht3, ht4]⟩
  have hvec_pair : ∀ k, Matrix.vecMulVec (α (2 * k + 1)).ofLp (α (2 * k + 1)).ofLp +
      Matrix.vecMulVec (α (2 * k + 2)).ofLp (α (2 * k + 2)).ofLp = 1 := fun k ↦ by
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 2) % 2 = 0 := by omega
    simp only [α, h1, h2, ↓reduceIte]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [eOneI, eOneN, Matrix.vecMulVec_apply]
  have hsum_Icc_pair : ∀ (f : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (m : ℕ),
      ∑ s ∈ Finset.Icc 1 (2 * m), f s = ∑ k ∈ Finset.range m, (f (2 * k + 1) + f (2 * k + 2)) :=
    fun f m ↦ by
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (2 * (n + 1)) =
            insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 1 (2 * n))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_Icc]),
          Finset.sum_insert (by simp [Finset.mem_Icc]), ih, Finset.sum_range_succ]
        abel
  have hEigen : AssEigenGrowth α b prodUniform j T θ_hat := by
    refine ⟨m₁ / 2, half_pos hm₁_pos, 0, fun r _ ↦ ae_of_all _ fun ω ↦ ?_⟩
    have hlow : (m₁ / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ≤
        (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω) := by
      have hcum_ge : m₁ • ∑ s ∈ Finset.Icc 1 (T r),
            Matrix.vecMulVec (α (j s ω)).ofLp (α (j s ω)).ofLp ≤
          m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω) := by
        rw [Matrix.le_iff, m2plCumInfo_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Matrix.posSemidef_sum _ fun s _ ↦ ?_
        rw [m2plItemInfo_def, ← sub_smul]
        exact (Matrix.posSemidef_vecMulVec_self_star _).smul
          (sub_nonneg.mpr (hm_bounds _ _ (m2plCanonMLE_mem _ _ _ _ _ _ _ _)).1)
      have hsum_vec : ∑ s ∈ Finset.Icc 1 (T r),
            Matrix.vecMulVec (α (j s ω)).ofLp (α (j s ω)).ofLp =
          ((r + 2 : ℕ) : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
        dsimp only [T]
        rw [hsum_swap (fun k ↦ Matrix.vecMulVec (α k).ofLp (α k).ofLp) ω (r + 2) (by omega),
          hsum_Icc_pair]
        simp_rw [hvec_pair, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
      have hscale := smul_le_smul_of_nonneg_left hcum_ge
        (inv_nonneg.mpr (Nat.cast_nonneg (T r) : (0 : ℝ) ≤ (T r : ℝ)))
      rw [hsum_vec, smul_smul, smul_smul] at hscale
      have hid : (T r : ℝ)⁻¹ * m₁ * ((r + 2 : ℕ) : ℝ) = m₁ / 2 := by
        have hr_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [T]; push_cast; field_simp [hr_ne]
      rwa [hid] at hscale
    exact le_minEig_of_smul_one_le
      ((m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul (star_trivial _)) hlow
  have hcons := m2plMLE_consistency_r2 hR2 hproc hT_top hT_pos hcomp hEigen hUnif
    (fun r ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hinfo_det : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ))⁻¹ •
      ∑ s ∈ Finset.Icc 1 (2 * m), m2plItemInfo α b s θ_star) atTop (𝓝 ((1 / 8 : ℝ) • 1)) := by
    have hb_lim : Tendsto b atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [b, div_eq_mul_inv] using h1.const_mul (1 / 2 : ℝ)
    have hsf_lim : Tendsto (fun k : ℕ ↦ m2plScalarFisher α b k θ_star) atTop (𝓝 (1 / 4 : ℝ)) := by
      have hp : Tendsto (fun k : ℕ ↦ Real.sigmoid (⟪α k, θ_star⟫_ℝ - b k))
          atTop (𝓝 (1 / 2 : ℝ)) := by
        have heq : (fun k : ℕ ↦ Real.sigmoid (⟪α k, θ_star⟫_ℝ - b k)) =
            fun k ↦ Real.sigmoid (-b k) := by ext k; simp [θ_star]
        have hs0 : Real.sigmoid 0 = (1 / 2 : ℝ) := by rw [Real.sigmoid_zero]; norm_num
        rw [heq]
        exact (continuous_sigmoid.tendsto' 0 (1 / 2 : ℝ) hs0).comp
          (by simpa using hb_lim.neg)
      have hm := hp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at hm
      simpa only [m2plScalarFisher_def, m2plProb_def] using hm
    have hces1 := tendsto_cesaro_of_tendsto (hsf_lim.comp (by
      exact tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k + 1 by omega) tendsto_id))
    have hces2 := tendsto_cesaro_of_tendsto (hsf_lim.comp (by
      exact tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k + 2 by omega) tendsto_id))
    have h_eq : (fun m : ℕ ↦ (2 * (m : ℝ))⁻¹ •
          ∑ s ∈ Finset.Icc 1 (2 * m), m2plItemInfo α b s θ_star) =
        fun m : ℕ ↦
          ((1 / 2 : ℝ) * ((m : ℝ)⁻¹ *
            ∑ k ∈ Finset.range m, m2plScalarFisher α b (2 * k + 2) θ_star)) •
            Matrix.vecMulVec eOneI.ofLp eOneI.ofLp +
          ((1 / 2 : ℝ) * ((m : ℝ)⁻¹ *
            ∑ k ∈ Finset.range m, m2plScalarFisher α b (2 * k + 1) θ_star)) •
            Matrix.vecMulVec eOneN.ofLp eOneN.ofLp := by
      ext m r s
      rw [hsum_Icc_pair]
      have hpair : ∀ k, m2plItemInfo α b (2 * k + 1) θ_star +
            m2plItemInfo α b (2 * k + 2) θ_star =
          m2plScalarFisher α b (2 * k + 2) θ_star • Matrix.vecMulVec eOneI.ofLp eOneI.ofLp +
            m2plScalarFisher α b (2 * k + 1) θ_star • Matrix.vecMulVec eOneN.ofLp eOneN.ofLp :=
        fun k ↦ by
          have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * k + 2) % 2 = 0 := by omega
          rw [m2plItemInfo_def, m2plItemInfo_def]
          dsimp only [α]
          simp only [h1, h2, ↓reduceIte]
          rw [add_comm]
      simp_rw [hpair, Finset.sum_add_distrib, ← Finset.sum_smul, smul_add, smul_smul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h_eq]
    have h1 := ((hces2.const_mul (1 / 2 : ℝ)).smul_const (Matrix.vecMulVec eOneI.ofLp eOneI.ofLp))
    have h2 := ((hces1.const_mul (1 / 2 : ℝ)).smul_const (Matrix.vecMulVec eOneN.ofLp eOneN.ofLp))
    have hlim_sum := h1.add h2
    have hmat_id : ((1 / 2 : ℝ) * (1 / 4 : ℝ)) • Matrix.vecMulVec eOneI.ofLp eOneI.ofLp +
        ((1 / 2 : ℝ) * (1 / 4 : ℝ)) • Matrix.vecMulVec eOneN.ofLp eOneN.ofLp =
        (1 / 8 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
      have hsum1 : Matrix.vecMulVec eOneI.ofLp eOneI.ofLp +
          Matrix.vecMulVec eOneN.ofLp eOneN.ofLp = 1 := by
        simpa [α, add_comm] using hvec_pair 0
      rw [show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num, ← smul_add, hsum1]
    rwa [hmat_id] at hlim_sum
  have hStab : AssInfoStabilization α b prodUniform j T θ_hat ((1 / 8 : ℝ) • 1) := by
    refine ⟨Matrix.PosDef.one.smul (by norm_num), ?_⟩
    filter_upwards [hcons.2] with ω hω_cons
    have hstar_lim : Tendsto (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star)
        atTop (𝓝 ((1 / 8 : ℝ) • 1)) := by
      have heq : (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star) =
          fun r ↦ (2 * ((r + 2 : ℕ) : ℝ))⁻¹ •
            ∑ s ∈ Finset.Icc 1 (2 * (r + 2)), m2plItemInfo α b s θ_star := by
        ext r
        rw [m2plCumInfo_def]
        dsimp only [T]
        rw [hsum_swap (fun k ↦ m2plItemInfo α b k θ_star) ω (r + 2) (by omega)]
        push_cast; rfl
      rw [heq]
      exact hinfo_det.comp (tendsto_add_atTop_nat 2)
    have hdiff_zero : Tendsto (fun r ↦
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω)) -
          ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star)) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
      rw [Metric.tendsto_nhds]; intro ε hε
      have hnorm_lim : Tendsto (fun r ↦ ‖θ_hat (T r) ω - θ_star‖) atTop (𝓝 0) := by
        simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hω_cons
      have hbound_lim : Tendsto (fun r ↦ (1 / 4 : ℝ) * ‖θ_hat (T r) ω - θ_star‖)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hnorm_lim.const_mul (1 / 4 : ℝ)
      filter_upwards [(Metric.tendsto_nhds.mp hbound_lim) ε hε] with r hr_bnd
      simp only [Real.dist_eq, Matrix.zero_apply, sub_zero] at hr_bnd ⊢
      have hT_pos_r : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
      have hle : |(((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω)) -
          ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star)) a c| ≤
          (1 / 4 : ℝ) * ‖θ_hat (T r) ω - θ_star‖ := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m2plCumInfo_def,
          Matrix.sum_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hT_pos_r.le)]
        calc (T r : ℝ)⁻¹ * |∑ s ∈ Finset.Icc 1 (T r),
              (m2plItemInfo α b (j s ω) (θ_hat (T r) ω) a c -
                m2plItemInfo α b (j s ω) θ_star a c)|
            ≤ (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
                |(m2plItemInfo α b (j s ω) (θ_hat (T r) ω) -
                  m2plItemInfo α b (j s ω) θ_star) a c| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr hT_pos_r.le)
          _ ≤ (T r : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 (T r),
                ((1 / 4 : ℝ) * ‖θ_hat (T r) ω - θ_star‖) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
                (inv_nonneg.mpr hT_pos_r.le)
              simpa [hα_bdd] using (abs_m2plItemInfo_sub_apply_le α b (j s ω)
                (θ_hat (T r) ω) θ_star a c).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hα_bdd (j s ω)))
                    (by positivity)) (norm_nonneg _))
          _ = (1 / 4 : ℝ) * ‖θ_hat (T r) ω - θ_star‖ := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
                ← mul_assoc, inv_mul_cancel₀ hT_pos_r.ne', one_mul]
      exact hle.trans_lt ((le_abs_self _).trans_lt hr_bnd)
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hstar_lim
  obtain ⟨_, _, hnorm, hwmse⟩ := m2plMLE_normality_r2 hR2 hproc hT_top hT_pos hcomp hEigen hStab
    hUnif (fun r ↦ hθ_meas (T r)) (fun r ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hplug := m2plMLE_plugin_tendstoInDistribution_stdGaussian hproc hT_top hT_pos hcomp hEigen
    hStab hUnif (fun r ↦ hθ_meas (T r)) (fun r ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _)
  have hstop : ∀ δ τ : ℝ, 0 ≤ δ → 0 < τ → IsStoppingTime ℱ (m2plStoppingTime α b j θ_hat δ τ) ∧
      ∀ᵐ ω ∂prodUniform, m2plStoppingTime α b j θ_hat δ τ ω ≠ ⊤ := fun δ τ hδ hτ ↦
    ⟨isStoppingTime_m2plStoppingTime α b j θ_hat hj_meas (fun t _ ↦ hθ_adapted t) δ τ,
      ae_ne_top_m2plStoppingTime α b j θ_hat hT_top hT_pos hEigen hδ hτ⟩
  exact ⟨inferInstance, prodUniform, ℱ, α, b, Θ, θ_star, j, Y, J_size, T, θ_hat, inferInstance,
    hdist, hR2, hT_top, hT_pos, hcomp, hproc, h_adapt, h_inj, hθ_meas,
    fun t ω ↦ isM2PLMaxLik_m2plCanonMLE _ _ _ _ _ _ _ _, hUnif, hEigen, hStab, hcons.2,
    fun {_} ↦ hnorm, hwmse, fun {_} ↦ hplug, hstop⟩

end R2Witness

end Papers.arxiv_2608_00201
