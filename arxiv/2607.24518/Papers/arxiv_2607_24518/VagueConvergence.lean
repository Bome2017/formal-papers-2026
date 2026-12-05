module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.Vague
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import Papers.arxiv_2607_24518.RegularVariation

/-!
# Vague Convergence on the Punctured Positive Orthant and Resnick's Equivalence

Formalizes vague convergence of Radon measures on the punctured positive orthant
$[0, \infty)^n \setminus \{0\}$, angular tail uniqueness, and Resnick's Theorem 6.1 bidirectional
equivalence between upper-corner tail convergence and vague convergence plus uniform radial tail
tightness, supporting Section 3.2 of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and Roman Yokunda
Enzmann, *"Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix
Factorization"* (`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24518».PuncturedPosOrthant`,
  `Papers.«arxiv-2607.24518».toPuncturedMeasure`: punctured non-negative orthant and pullback
  Radon measure.
* `Papers.«arxiv-2607.24518».tendsto_upperCornerSet_implies_tendstoVaguely`,
  `Papers.«arxiv-2607.24518».eq_of_angularTailMeasure_eq`,
  `Papers.«arxiv-2607.24518».tendsto_upperCornerSet_iff_tendstoVaguely`: angular uniqueness and
  Resnick Theorem 6.1 bidirectional equivalence with `MeasureTheory.TendstoVaguely`.

## Source correspondence

* Section 3.2 (`\label{regvar}`, `\label{max_regvar}`, lines 339–360): punctured-orthant vague
  convergence infrastructure for multivariate regular variation.
-/
public section
namespace Papers.arxiv_2607_24518
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology CompactlySupported
/-! ## Vague Convergence on the Punctured Positive Orthant and Resnick's Equivalence -/
/-- Punctured non-negative Euclidean orthant $[0, \infty)^n \setminus \{0\}$. -/
abbrev PuncturedPosOrthant (n : Type*) : Type _ :=
  {y : EuclideanSpace ℝ n // (∀ i, 0 ≤ y i) ∧ y ≠ 0}
/-- Pullback of a Borel measure on `EuclideanSpace ℝ n` to `PuncturedPosOrthant n`. -/
noncomputable def toPuncturedMeasure {n : Type*}
    (μ : Measure (EuclideanSpace ℝ n)) : Measure (PuncturedPosOrthant n) := μ.comap Subtype.val
theorem toPuncturedMeasure_def {n : Type*} (μ : Measure (EuclideanSpace ℝ n)) :
    toPuncturedMeasure μ = μ.comap Subtype.val := by rfl
private theorem measurableSet_puncturedSet {n : Type*} [Finite n] :
    MeasurableSet {y : EuclideanSpace ℝ n | (∀ i, 0 ≤ y i) ∧ y ≠ 0} :=
  (by ext y; simp : {y : EuclideanSpace ℝ n | (∀ i, 0 ≤ y i) ∧ y ≠ 0} =
    {y | ¬ ∀ i, 0 ≤ y i}ᶜ ∩ ({0} : Set _)ᶜ) ▸
      measurableSet_not_nonneg.compl.inter isClosed_singleton.measurableSet.compl
private theorem measurableEmbedding_puncturedVal {n : Type*} [Finite n] :
    MeasurableEmbedding (Subtype.val : {y : EuclideanSpace ℝ n // (∀ i, 0 ≤ y i) ∧ y ≠ 0} → _) :=
  MeasurableEmbedding.subtype_coe measurableSet_puncturedSet
private theorem integral_toPuncturedMeasure {n : Type*} [Finite n]
    (μ : Measure (EuclideanSpace ℝ n)) (g : EuclideanSpace ℝ n → ℝ) :
    (∫ y : PuncturedPosOrthant n, g y.1 ∂toPuncturedMeasure μ) =
      ∫ z in {z : EuclideanSpace ℝ n | (∀ i, 0 ≤ z i) ∧ z ≠ 0}, g z ∂μ := by
  have hmap : (toPuncturedMeasure μ).map Subtype.val =
      μ.restrict {z : EuclideanSpace ℝ n | (∀ i, 0 ≤ z i) ∧ z ≠ 0} := by
    rw [toPuncturedMeasure_def, measurableEmbedding_puncturedVal.map_comap]; simp
  rw [← hmap, measurableEmbedding_puncturedVal.integral_map]
private theorem tendsto_integral_restrict_upperCornerSet {n : Type*} [Finite n]
    {μs : ℕ → Measure (EuclideanSpace ℝ n)} {ν : Measure (EuclideanSpace ℝ n)}
    (hsupp_μ : ∀ N, μs N {y | ¬ ∀ i, 0 ≤ y i} = 0) (hsupp_ν : ν {y | ¬ ∀ i, 0 ≤ y i} = 0)
    (hfin_μ : ∀ N, ∀ x : n → ℝ, (∀ i, 0 < x i) → μs N (upperCornerSet x) ≠ ⊤)
    (hfin_ν : ∀ x : n → ℝ, (∀ i, 0 < x i) → ν (upperCornerSet x) ≠ ⊤)
    (htail : ∀ x : n → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun N ↦ (μs N).real (upperCornerSet x)) atTop (𝓝 (ν.real (upperCornerSet x))))
    {ε : ℝ} (hε : 0 < ε) (g : BoundedContinuousFunction (EuclideanSpace ℝ n) ℝ) :
    Tendsto (fun N ↦ ∫ z in upperCornerSet (fun _ : n ↦ ε), g z ∂μs N) atTop
      (𝓝 (∫ z in upperCornerSet (fun _ : n ↦ ε), g z ∂ν)) := by
  cases nonempty_fintype n
  let d := Fintype.card n; let e : n ≃ Fin d := Fintype.equivFin n
  let Φ : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin d) := fun y ↦ WithLp.toLp 2 (y ∘ e.symm)
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ n := fun z ↦ WithLp.toLp 2 (z ∘ e)
  have hΦc : Continuous Φ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (e.symm j))
  have hΨc : Continuous Ψ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (e i))
  have hp_uc (x : Fin d → ℝ) : Φ ⁻¹' upperCornerSet x = upperCornerSet (x ∘ e) := by
    ext y; simp only [mem_preimage, mem_upperCornerSet_iff, Φ, comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩
  have hp_sp : Φ ⁻¹' {z : EuclideanSpace ℝ (Fin d) | ¬ ∀ j, 0 ≤ z j} =
      {y : EuclideanSpace ℝ n | ¬ ∀ i, 0 ≤ y i} := by
    ext y; exact not_congr ⟨fun h i ↦ by simpa [Φ] using h (e i), fun h j ↦ h (e.symm j)⟩
  let g' := g.compContinuous ⟨Ψ, hΨc⟩
  let μs' (N : ℕ) := (μs N).map Φ; let ν' := ν.map Φ
  let S : Set (EuclideanSpace ℝ (Fin d)) := upperCornerSet (fun _ ↦ ε)
  have hS_pos : ∀ _ : Fin d, 0 < ε := fun _ ↦ hε
  have hsp' {ρ : Measure (EuclideanSpace ℝ n)} (hρ : ρ {y | ¬ ∀ i, 0 ≤ y i} = 0) :
      (ρ.map Φ) {z | ¬ ∀ j, 0 ≤ z j} = 0 := by
    rw [Measure.map_apply hΦc.measurable measurableSet_not_nonneg, hp_sp]; exact hρ
  have hfn' {ρ : Measure (EuclideanSpace ℝ n)}
      (hρ : ∀ x : n → ℝ, (∀ i, 0 < x i) → ρ (upperCornerSet x) ≠ ⊤)
      (x : Fin d → ℝ) (hx : ∀ j, 0 < x j) : (ρ.map Φ) (upperCornerSet x) ≠ ⊤ := by
    rw [Measure.map_apply hΦc.measurable (measurableSet_upperCornerSet x), hp_uc]
    exact hρ _ fun i ↦ hx (e i)
  have htl' (x : Fin d → ℝ) (hx : ∀ j, 0 < x j) :
      Tendsto (fun N ↦ (μs' N).real (upperCornerSet x)) atTop (𝓝 (ν'.real (upperCornerSet x))) := by
    have hr (ρ : Measure (EuclideanSpace ℝ n)) :
        (ρ.map Φ).real (upperCornerSet x) = ρ.real (upperCornerSet (x ∘ e)) := by
      rw [Measure.real, Measure.map_apply hΦc.measurable (measurableSet_upperCornerSet x), hp_uc]
      rfl
    simp_rw [μs', ν', hr]; exact htail _ fun i ↦ hx (e i)
  have hi_eq (ρ : Measure (EuclideanSpace ℝ n)) :
      ∫ z in S, g' z ∂ρ.map Φ = ∫ y in upperCornerSet (fun _ : n ↦ ε), g y ∂ρ := by
    rw [Measure.restrict_map hΦc.measurable (measurableSet_upperCornerSet _), hp_uc,
      integral_map hΦc.measurable.aemeasurable g'.continuous.aestronglyMeasurable]
    exact setIntegral_congr_fun (measurableSet_upperCornerSet _) fun y _ ↦ by
      have hΨΦ : Ψ (Φ y) = y := by ext i; simp [Φ, Ψ]
      simp [g', hΨΦ]
  simp_rw [← hi_eq]; change Tendsto (fun N ↦ ∫ z in S, g' z ∂μs' N) atTop (𝓝 (∫ z in S, g' z ∂ν'))
  have _ (N : ℕ) : IsFiniteMeasure ((μs' N).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hfn' (hfin_μ N) _ hS_pos).lt_top⟩
  have _ : IsFiniteMeasure (ν'.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hfn' hfin_ν _ hS_pos).lt_top⟩
  have hm_t : Tendsto (fun N ↦ (μs' N).real S) atTop (𝓝 (ν'.real S)) := htl' _ hS_pos
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ ν'.real S) with hm0 | hm_pos
  · rw [Measure.restrict_eq_zero.mpr
      (((ENNReal.toReal_eq_zero_iff (ν' S)).mp hm0.symm).resolve_right (hfn' hfin_ν _ hS_pos)),
      integral_zero_measure]
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [← hm0, mul_zero] using hm_t.const_mul ‖g'‖)
    exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
      (g'.integrable (μ := (μs' N).restrict S)).norm (integrable_const ‖g'‖)
      (Eventually.of_forall g'.norm_coe_le_norm)).trans_eq <| by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm]; rfl
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hm_t).1 0 hm_pos)
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hprob (ρ : Measure (EuclideanSpace ℝ (Fin d))) (hf : ρ S ≠ ⊤) (hp : 0 < ρ.real S) :
        IsProbabilityMeasure (ENNReal.ofReal (ρ.real S)⁻¹ • ρ.restrict S) := ⟨by
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ENNReal.ofReal_toReal hf,
        ← Measure.real, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne',
        ENNReal.ofReal_one]⟩
    let P_seq (k : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨_, hprob (μs' (k + N₀)) (hfn' (hfin_μ (k + N₀)) _ hS_pos)
        (hN₀ (k + N₀) (Nat.le_add_left _ _))⟩
    let P_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨_, hprob ν' (hfn' hfin_ν _ hS_pos) hm_pos⟩
    have hcdf (ρ : Measure (EuclideanSpace ℝ (Fin d)))
        (hf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → ρ (upperCornerSet z) ≠ ⊤) (hp : 0 < ρ.real S)
        {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, 0 < x i) :
        multivariateCdf (ENNReal.ofReal (ρ.real S)⁻¹ • ρ.restrict S) x = (ρ.real S)⁻¹ *
          (ρ.real (upperCornerSet (fun i ↦ min ε (x i))) - ρ.real (upperCornerSet x)) := by
      have hunion : (S ∩ lowerOrthant x) ∪ upperCornerSet x =
          upperCornerSet (fun i ↦ min ε (x i)) := by
        ext y; simp only [S, mem_union, mem_inter_iff, mem_upperCornerSet_iff, mem_lowerOrthant_iff]
        by_cases hy : ∃ i, x i < y i
        · obtain ⟨i₀, hi₀⟩ := hy
          exact ⟨fun _ ↦ ⟨i₀, (min_le_right ε (x i₀)).trans_lt hi₀⟩, fun _ ↦ Or.inr ⟨i₀, hi₀⟩⟩
        · have hle : ∀ i, y i ≤ x i := fun i ↦ not_lt.mp fun hlt ↦ hy ⟨i, hlt⟩
          refine ⟨?_, fun ⟨i, hi⟩ ↦
            Or.inl ⟨⟨i, (min_lt_iff.mp hi).resolve_right (not_lt.mpr (hle i))⟩, hle⟩⟩
          rintro (⟨⟨i, hi⟩, _⟩ | ⟨i, hi⟩)
          · exact ⟨i, (min_le_left _ _).trans_lt hi⟩
          · exact absurd hi (not_lt.mpr (hle i))
      have hdisj : Disjoint (S ∩ lowerOrthant x) (upperCornerSet x) :=
        disjoint_left.mpr fun y hy hmem ↦
          let ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hmem
          not_lt_of_ge ((mem_lowerOrthant_iff.mp hy.2) i) hi
      have hu := measureReal_union hdisj (measurableSet_upperCornerSet x)
        (ne_top_of_le_ne_top (hf _ hS_pos) (measure_mono inter_subset_left)) (hf x hx)
      rw [hunion] at hu; rw [multivariateCdf_def, Measure.real, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
        Measure.restrict_apply (measurableSet_lowerOrthant x), inter_comm]
      change (ρ.real S)⁻¹ * ρ.real (S ∩ lowerOrthant x) = _; congr 1; linarith
    have hP : Tendsto P_seq atTop (𝓝 P_inf) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_multivariateCdf_of_forall_dense
        (D := fun _ ↦ ({0}ᶜ : Set ℝ)) (fun _ ↦ dense_compl_singleton 0) fun x hx ↦ ?_
      change Tendsto (fun k ↦ multivariateCdf
          (ENNReal.ofReal ((μs' (k + N₀)).real S)⁻¹ • (μs' (k + N₀)).restrict S) x)
        atTop (𝓝 (multivariateCdf (ENNReal.ofReal (ν'.real S)⁻¹ • ν'.restrict S) x))
      by_cases hneg : ∃ i₀, x i₀ < 0
      · obtain ⟨i₀, hi₀⟩ := hneg
        have hz (ρ : Measure (EuclideanSpace ℝ (Fin d))) (hρ : ρ {y | ¬ ∀ i, 0 ≤ y i} = 0) (c : ℝ) :
            multivariateCdf (ENNReal.ofReal c • ρ.restrict S) x = 0 := by
          have hn : (ρ.restrict S) (lowerOrthant x) = 0 := by
            rw [Measure.restrict_apply (measurableSet_lowerOrthant x)]
            exact measure_mono_null (t := {y | ¬ ∀ i, 0 ≤ y i}) (fun y hy hall ↦
              not_lt_of_ge (hall i₀) (((mem_lowerOrthant_iff.mp hy.1) i₀).trans_lt hi₀)) hρ
          rw [multivariateCdf_def, Measure.real, smul_apply, hn, smul_zero, ENNReal.toReal_zero]
        dsimp only [μs', ν']; simp_rw [hz _ (hsp' (hsupp_μ _)), hz _ (hsp' hsupp_ν)]
        exact tendsto_const_nhds
      · have hxp : ∀ i, 0 < x i := fun i ↦
          lt_of_le_of_ne (not_lt.mp fun hlt ↦ hneg ⟨i, hlt⟩) (Ne.symm (hx i))
        have hp := (((tendsto_add_atTop_iff_nat N₀).mpr hm_t).inv₀ hm_pos.ne').mul
          (((tendsto_add_atTop_iff_nat N₀).mpr (htl' _ fun i ↦ lt_min hε (hxp i))).sub
            ((tendsto_add_atTop_iff_nat N₀).mpr (htl' x hxp)))
        rw [hcdf ν' (hfn' hfin_ν) hm_pos hxp]
        exact hp.congr fun k ↦ (hcdf (μs' (k + N₀)) (hfn' (hfin_μ (k + N₀)))
          (hN₀ (k + N₀) (Nat.le_add_left _ _)) hxp).symm
    have hmul := ((tendsto_add_atTop_iff_nat N₀).mpr hm_t).mul
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) g')
    have hsc (ρ : Measure (EuclideanSpace ℝ (Fin d))) (hp : 0 < ρ.real S) :
        ρ.real S * ∫ z, g' z ∂(ENNReal.ofReal (ρ.real S)⁻¹ • ρ.restrict S) = ∫ z in S, g' z ∂ρ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hp).le, smul_eq_mul,
        mul_inv_cancel_left₀ hp.ne']
    rw [show ν'.real S * ∫ z, g' z ∂(P_inf : Measure _) = ∫ z in S, g' z ∂ν' from hsc ν' hm_pos]
      at hmul
    exact hmul.congr fun k ↦ hsc (μs' (k + N₀)) (hN₀ (k + N₀) (Nat.le_add_left _ _))
private theorem weaklyLocallyCompactSpace_punctured {n : Type*} [Finite n] :
    WeaklyLocallyCompactSpace (PuncturedPosOrthant n) := by
  cases nonempty_fintype n
  refine ⟨fun y ↦ ⟨Metric.closedBall y (‖y.1‖ / 2), ?_,
    Metric.closedBall_mem_nhds y (half_pos (norm_pos_iff.mpr y.2.2))⟩⟩
  rw [Subtype.isCompact_iff]
  have himg : Subtype.val '' Metric.closedBall y (‖y.1‖ / 2) =
      (⋂ i : n, (fun z : EuclideanSpace ℝ n ↦ z i) ⁻¹' Ici (0 : ℝ)) ∩
        Metric.closedBall y.1 (‖y.1‖ / 2) := by
    ext z; simp only [mem_image, Metric.mem_closedBall, Subtype.dist_eq, mem_inter_iff,
      mem_iInter, mem_preimage, mem_Ici]
    refine ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u.2.1, hu⟩,
      fun ⟨hz_nn, hz_d⟩ ↦ ⟨⟨z, hz_nn, fun h0 ↦ ?_⟩, hz_d, rfl⟩⟩
    rw [h0, dist_zero_left] at hz_d; linarith [norm_pos_iff.mpr y.2.2]
  exact himg ▸ (isCompact_closedBall y.1 _).of_isClosed_subset
    ((isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)).inter
      Metric.isClosed_closedBall) inter_subset_right
private theorem isLocallyFiniteMeasure_toPunctured {n : Type*} [Finite n]
    {μ : Measure (EuclideanSpace ℝ n)}
    (hfin : ∀ x : n → ℝ, (∀ i, 0 < x i) → μ (upperCornerSet x) ≠ ⊤) :
    IsLocallyFiniteMeasure (toPuncturedMeasure μ) := by
  cases nonempty_fintype n
  refine ⟨fun y ↦ ?_⟩
  have hw : ‖y.1‖⁻¹ • y.1 ∈ posOrthantSphere n := mem_posOrthantSphere_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (y.2.1 i), by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2.2)]⟩
  obtain ⟨i₀, hi₀⟩ := exists_coord_pos_of_mem_posOrthantSphere hw
  have hyi₀ : 0 < y.1 i₀ := (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr y.2.2))).mp hi₀
  refine ⟨{z | y.1 i₀ / 2 < z.1 i₀}, (isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ i₀).comp continuous_subtype_val)).mem_nhds (half_lt_self hyi₀), ?_⟩
  rw [toPuncturedMeasure_def, measurableEmbedding_puncturedVal.comap_apply]
  refine lt_of_le_of_lt (measure_mono ?_) (hfin (fun _ ↦ y.1 i₀ / 2) fun _ ↦ half_pos hyi₀).lt_top
  rintro z ⟨u, hu, rfl⟩; exact mem_upperCornerSet_iff.mpr ⟨i₀, hu⟩
/-- Resnick's Theorem 6.1 (forward direction): convergence of finite upper-corner tail masses
$\mu_N([0, \bm{x}]^c) \to \nu([0, \bm{x}]^c)$ ($\bm{x} > 0$) implies
`MeasureTheory.TendstoVaguely`. -/
theorem tendsto_upperCornerSet_implies_tendstoVaguely {n : Type*} [Finite n] [Nonempty n]
    {μs : ℕ → Measure (EuclideanSpace ℝ n)} {ν : Measure (EuclideanSpace ℝ n)}
    (hsupp_μ : ∀ N, μs N {y | ¬ ∀ i, 0 ≤ y i} = 0) (hsupp_ν : ν {y | ¬ ∀ i, 0 ≤ y i} = 0)
    (hfin_μ : ∀ N, ∀ x : n → ℝ, (∀ i, 0 < x i) → μs N (upperCornerSet x) ≠ ⊤)
    (hfin_ν : ∀ x : n → ℝ, (∀ i, 0 < x i) → ν (upperCornerSet x) ≠ ⊤)
    (htail : ∀ x : n → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun N ↦ (μs N).real (upperCornerSet x)) atTop (𝓝 (ν.real (upperCornerSet x)))) :
    MeasureTheory.TendstoVaguely (fun N ↦ toPuncturedMeasure (μs N)) atTop
      (toPuncturedMeasure ν) := by
  cases nonempty_fintype n
  classical
  have _ := isLocallyFiniteMeasure_toPunctured hfin_ν
  have _ (N : ℕ) := isLocallyFiniteMeasure_toPunctured (hfin_μ N)
  rw [MeasureTheory.tendstoVaguely_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, fun f ↦ ?_⟩
  obtain ⟨r₀, hr₀, hf_supp⟩ : ∃ r₀ > 0, ∀ y : PuncturedPosOrthant n, ‖y.1‖ < r₀ → f y = 0 := by
    by_cases hK : (tsupport f).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := f.hasCompactSupport.exists_isMinOn hK
        (continuous_norm.comp continuous_subtype_val).continuousOn
      refine ⟨‖y₀.1‖ / 2, half_pos (norm_pos_iff.mpr y₀.2.2),
        fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
      have hmin : ‖y₀.1‖ ≤ ‖y.1‖ := hy₀ hm; linarith [norm_pos_iff.mpr y₀.2.2]
    · exact ⟨1, zero_lt_one, fun y _ ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hK ⟨y, hm⟩⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : PuncturedPosOrthant n, ‖f y‖ ≤ M := by
    obtain ⟨M, _, hMm⟩ :=
      ((f.hasCompactSupport.image f.continuous.norm).union isCompact_singleton).exists_isMaxOn
        (union_nonempty.mpr (Or.inr (singleton_nonempty 0))) continuousOn_id
    refine ⟨M, hMm (Or.inr rfl), fun y ↦ ?_⟩; by_cases hy : y ∈ tsupport f
    · exact hMm (Or.inl ⟨y, hy, rfl⟩)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hMm (Or.inr rfl)
  let π : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun z ↦ WithLp.toLp 2 (fun i ↦ max (z i) 0)
  have hπc : Continuous π := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).max continuous_const)
  let g₀ : EuclideanSpace ℝ n → ℝ := fun z ↦
    if h : π z ≠ 0 then f ⟨π z, fun i ↦ le_max_right _ _, h⟩ else 0
  have hg₀_cont : Continuous g₀ := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    by_cases hz₀ : π z₀ = 0
    · refine (continuousAt_const : ContinuousAt (fun _ : EuclideanSpace ℝ n ↦ (0 : ℝ)) z₀).congr ?_
      filter_upwards [(tendsto_order.mp (hπc.norm.tendsto z₀)).2 r₀
        (by rw [hz₀, norm_zero]; exact hr₀)] with z hz
      dsimp only [g₀]; split_ifs with h
      · exact (hf_supp ⟨π z, fun i ↦ le_max_right _ _, h⟩ hz).symm
      · rfl
    · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt
        ((isOpen_compl_singleton.preimage hπc).mem_nhds hz₀)
      have hsub : Continuous (fun u : {z | π z ≠ 0} ↦
          (⟨π u.1, fun i ↦ le_max_right _ _, u.2⟩ : PuncturedPosOrthant n)) :=
        Continuous.subtype_mk (hπc.comp continuous_subtype_val)
          fun u ↦ ⟨fun i ↦ le_max_right _ _, u.2⟩
      refine (f.continuous.comp hsub).congr fun u ↦ ?_
      change f ⟨π u.1, fun i ↦ le_max_right _ _, u.2⟩ = g₀ u.1
      dsimp only [g₀]; split_ifs with h; exacts [rfl, absurd u.2 h]
  let g : BoundedContinuousFunction (EuclideanSpace ℝ n) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g₀ hg₀_cont M fun z ↦ by
      dsimp only [g₀]; split_ifs with h; exacts [hM _, by simp [hM0]]
  have hc_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let δ := r₀ / (2 * Real.sqrt (Fintype.card n : ℝ))
  have hδ : 0 < δ := div_pos hr₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hc_pos))
  have hg_out {z : EuclideanSpace ℝ n} (hz : z ∉ upperCornerSet (fun _ ↦ δ)) : g z = 0 := by
    have hle : ∀ i, max (z i) 0 ≤ δ :=
      fun i ↦ max_le (not_lt.mp fun hlt ↦ hz (mem_upperCornerSet_iff.mpr ⟨i, hlt⟩)) hδ.le
    have hsq : ‖π z‖ ^ 2 ≤ r₀ ^ 2 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : n, ‖(π z) i‖ ^ 2 ≤ ∑ _ : n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_of_nonneg (le_max_right _ _)]; nlinarith [hle i, le_max_right (z i) 0]
        _ = (Fintype.card n : ℝ) * δ ^ 2 := by simp
        _ = r₀ ^ 2 / 4 := by
            dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt hc_pos.le]
            field_simp [hc_pos.ne']; ring
    change g₀ z = 0; dsimp only [g₀]; split_ifs with h
    · exact hf_supp _ (by nlinarith [norm_nonneg (π z), hr₀])
    · rfl
  have hg_punct (y : PuncturedPosOrthant n) : g y.1 = f y := by
    have hπy : π y.1 = y.1 := by ext i; exact max_eq_left (y.2.1 i)
    change g₀ y.1 = f y; dsimp only [g₀]; split_ifs with h
    · exact congrArg f (Subtype.ext hπy)
    · exact absurd (hπy.symm ▸ y.2.2) h
  have hint_eq (ρ : Measure (EuclideanSpace ℝ n)) (hρ : ρ {z | ¬ ∀ i, 0 ≤ z i} = 0) :
      (∫ y, f y ∂toPuncturedMeasure ρ) = ∫ z in upperCornerSet (fun _ : n ↦ δ), g z ∂ρ := by
    let P_set : Set (EuclideanSpace ℝ n) := {z | (∀ i, 0 ≤ z i) ∧ z ≠ 0}
    let S_δ : Set (EuclideanSpace ℝ n) := upperCornerSet (fun _ : n ↦ δ)
    rw [(by simp_rw [← hg_punct]; exact integral_toPuncturedMeasure ρ g :
      (∫ y, f y ∂toPuncturedMeasure ρ) = ∫ z in P_set, g z ∂ρ)]
    have h1 : ∫ z in P_set, g z ∂ρ = ∫ z in P_set ∩ S_δ, g z ∂ρ :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_puncturedSet.nullMeasurableSet
        inter_subset_left (Eventually.of_forall fun z hz ↦ hg_out fun hm ↦ hz.2 ⟨hz.1, hm⟩)
    have h2 : ∫ z in S_δ, g z ∂ρ = ∫ z in P_set ∩ S_δ, g z ∂ρ := by
      rw [inter_comm]; refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_upperCornerSet _).nullMeasurableSet inter_subset_left ?_
      refine ae_iff.mpr (measure_mono_null (t := {z | ¬ ∀ i, 0 ≤ z i})
        (fun z hz hall ↦ hz fun hm ↦ ?_) hρ)
      refine absurd ⟨hm.1, hall, ?_⟩ hm.2
      rintro rfl; obtain ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hm.1; exact not_lt_of_ge hδ.le hi
    rw [h1, h2]
  simp_rw [hint_eq (μs _) (hsupp_μ _), hint_eq ν hsupp_ν]
  exact tendsto_integral_restrict_upperCornerSet hsupp_μ hsupp_ν hfin_μ hfin_ν htail hδ g
/-- Angular measure uniqueness from upper-corner tail values ($\bm{x} > 0$). -/
theorem eq_of_angularTailMeasure_eq {n : Type*} [Fintype n] [Nonempty n]
    {H₁ H₂ : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : H₁ (posOrthantSphere n)ᶜ = 0) (hH₂ : H₂ (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α)
    (heq : ∀ x : n → ℝ, (∀ i, 0 < x i) → angularTailMeasure H₁ α x = angularTailMeasure H₂ α x) :
    H₁ = H₂ := by
  have hc_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let ε := (2 * Real.sqrt (Fintype.card n : ℝ))⁻¹
  have hε : 0 < ε := inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hc_pos))
  let S_ε : Set (EuclideanSpace ℝ n) := upperCornerSet (fun _ ↦ ε)
  let ν₁ := polarExponentMeasure H₁ α; let ν₂ := polarExponentMeasure H₂ α
  have hfin (H : Measure (EuclideanSpace ℝ n)) [IsFiniteMeasure H]
      (hH : H (posOrthantSphere n)ᶜ = 0) (x : n → ℝ) (hx : ∀ i, 0 < x i) :
      polarExponentMeasure H α (upperCornerSet x) ≠ ⊤ := by
    rw [polarExponentMeasure_upperCornerSet_ennreal hH hα hx]; exact ENNReal.ofReal_ne_top
  have hint_eq (g : BoundedContinuousFunction (EuclideanSpace ℝ n) ℝ) :
      ∫ z in S_ε, g z ∂ν₁ = ∫ z in S_ε, g z ∂ν₂ :=
    tendsto_nhds_unique tendsto_const_nhds <|
      tendsto_integral_restrict_upperCornerSet (μs := fun _ ↦ ν₁) (ν := ν₂)
        (fun _ ↦ polarExponentMeasure_not_nonneg_eq_zero hH₁ α)
        (polarExponentMeasure_not_nonneg_eq_zero hH₂ α) (fun _ ↦ hfin H₁ hH₁) (hfin H₂ hH₂)
        (fun x hx ↦ by
          rw [polarExponentMeasure_upperCornerSet hH₁ hα hx,
            polarExponentMeasure_upperCornerSet hH₂ hα hx, heq x hx]
          exact tendsto_const_nhds) hε g
  have hm_eq : ν₁.real S_ε = ν₂.real S_ε := by
    rw [polarExponentMeasure_upperCornerSet hH₁ hα (fun _ ↦ hε),
      polarExponentMeasure_upperCornerSet hH₂ hα (fun _ ↦ hε), heq _ (fun _ ↦ hε)]
  have hres_eq : ν₁.restrict S_ε = ν₂.restrict S_ε := by
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ ν₂.real S_ε) with hm0 | hm_pos
    · rw [Measure.restrict_eq_zero.mpr
          (((ENNReal.toReal_eq_zero_iff _).mp (hm_eq.trans hm0.symm)).resolve_right
            (hfin H₁ hH₁ _ fun _ ↦ hε)),
        Measure.restrict_eq_zero.mpr
          (((ENNReal.toReal_eq_zero_iff _).mp hm0.symm).resolve_right (hfin H₂ hH₂ _ fun _ ↦ hε))]
    · let m := ν₂.real S_ε
      have hprob (ρ : Measure (EuclideanSpace ℝ n)) (hf : ρ S_ε ≠ ⊤) (hm : ρ.real S_ε = m) :
          IsProbabilityMeasure (ENNReal.ofReal m⁻¹ • ρ.restrict S_ε) := ⟨by
        rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ENNReal.ofReal_toReal hf,
          ← Measure.real, hm, ← ENNReal.ofReal_mul (inv_pos.mpr hm_pos).le,
          inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]⟩
      let P₁ : ProbabilityMeasure (EuclideanSpace ℝ n) :=
        ⟨_, hprob ν₁ (hfin H₁ hH₁ _ fun _ ↦ hε) hm_eq⟩
      let P₂ : ProbabilityMeasure (EuclideanSpace ℝ n) :=
        ⟨_, hprob ν₂ (hfin H₂ hH₂ _ fun _ ↦ hε) rfl⟩
      have hPt : Tendsto (fun _ : ℕ ↦ P₁) atTop (𝓝 P₂) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ by
          have heq_p : ∫ z, g z ∂(P₁ : Measure _) = ∫ z, g z ∂(P₂ : Measure _) := by
            change ∫ z, g z ∂(ENNReal.ofReal m⁻¹ • ν₁.restrict S_ε) =
              ∫ z, g z ∂(ENNReal.ofReal m⁻¹ • ν₂.restrict S_ε)
            rw [integral_smul_measure, integral_smul_measure, hint_eq g]
          simp_rw [heq_p]; exact tendsto_const_nhds
      have hPeq : P₁ = P₂ := tendsto_nhds_unique tendsto_const_nhds hPt
      have hval : ENNReal.ofReal m⁻¹ • ν₁.restrict S_ε = ENNReal.ofReal m⁻¹ • ν₂.restrict S_ε :=
        congrArg Subtype.val hPeq
      have hsm := congrArg (ENNReal.ofReal m • ·) hval
      rwa [smul_smul, smul_smul, ← ENNReal.ofReal_mul hm_pos.le,
        mul_inv_cancel₀ hm_pos.ne', ENNReal.ofReal_one, one_smul, one_smul] at hsm
  ext B hB; let B' := B ∩ posOrthantSphere n
  have hB'm : MeasurableSet B' := hB.inter (measurableSet_posOrthantSphere n)
  have hsub : polarCone 1 B' ⊆ S_ε := fun z hz ↦ by
    obtain ⟨hz1, hzB'⟩ := mem_polarCone_iff.mp hz
    by_contra hnot
    have hle : ∀ i, z i ≤ ε :=
      fun i ↦ not_lt.mp fun hlt ↦ hnot (mem_upperCornerSet_iff.mpr ⟨i, hlt⟩)
    have hznn : ∀ i, 0 ≤ z i := fun i ↦ nonneg_of_mul_nonneg_right
      ((mem_posOrthantSphere_iff.mp hzB'.2).1 i) (inv_pos.mpr (zero_lt_one.trans hz1))
    have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : n, ‖z i‖ ^ 2 ≤ ∑ _ : n, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_of_nonneg (hznn i)]; nlinarith [hznn i, hle i]
        _ = (Fintype.card n : ℝ) * ε ^ 2 := by simp
        _ = 1 / 4 := by
            dsimp only [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hc_pos.le]
            field_simp [hc_pos.ne']; ring
    nlinarith
  have hHB (H : Measure (EuclideanSpace ℝ n)) [IsFiniteMeasure H]
      (hH : H (posOrthantSphere n)ᶜ = 0) :
      H B = ((polarExponentMeasure H α).restrict S_ε) (polarCone 1 B') := by
    have hd := measure_inter_add_sdiff B (measurableSet_posOrthantSphere n) (μ := H)
    have hdiff : H (B \ posOrthantSphere n) = 0 := measure_mono_null (fun _ hz ↦ hz.2) hH
    have hc := polarExponentMeasure_polarCone hH hα zero_lt_one hB'm
    rw [hdiff, add_zero] at hd; rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at hc
    rw [← hd, ← hc, Measure.restrict_apply (measurableSet_polarCone 1 hB'm),
      inter_eq_self_of_subset_left hsub]
  rw [hHB H₁ hH₁, hres_eq, ← hHB H₂ hH₂]
/-- Bidirectional Resnick Theorem 6.1 equivalence: upper-corner tail convergence holds for all
$\bm{x} > 0$ iff `MeasureTheory.TendstoVaguely` holds together with uniform radial tail
tightness. -/
theorem tendsto_upperCornerSet_iff_tendstoVaguely {n : Type*} [Fintype n] [Nonempty n]
    {μs : ℕ → Measure (EuclideanSpace ℝ n)} {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α)
    (hsupp_μ : ∀ N, μs N {y | ¬ ∀ i, 0 ≤ y i} = 0)
    (hfin_μ : ∀ N, ∀ x : n → ℝ, (∀ i, 0 < x i) → μs N (upperCornerSet x) ≠ ⊤) :
    (∀ x : n → ℝ, (∀ i, 0 < x i) → Tendsto (fun N ↦ (μs N).real (upperCornerSet x)) atTop
      (𝓝 ((polarExponentMeasure H α).real (upperCornerSet x)))) ↔
    (MeasureTheory.TendstoVaguely (fun N ↦ toPuncturedMeasure (μs N)) atTop
        (toPuncturedMeasure (polarExponentMeasure H α)) ∧
      ∀ ε > 0, ∃ M > 0, ∀ᶠ N in atTop, (μs N).real (upperCornerSet (fun _ ↦ M)) < ε) := by
  let ν := polarExponentMeasure H α
  have hfin_ν (x : n → ℝ) (hx : ∀ i, 0 < x i) : ν (upperCornerSet x) ≠ ⊤ := by
    rw [polarExponentMeasure_upperCornerSet_ennreal hH hα hx]; exact ENNReal.ofReal_ne_top
  have hsupp_ν : ν {y | ¬ ∀ i, 0 ≤ y i} = 0 := polarExponentMeasure_not_nonneg_eq_zero hH α
  have hν_dec : Tendsto (fun M : ℝ ↦ ν.real (upperCornerSet (fun _ ↦ M))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℝ ↦ M ^ (-α) * angularTailMeasure H α (fun _ ↦ 1)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_rpow_neg_atTop hα).mul_const _
    refine h0.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [polarExponentMeasure_upperCornerSet hH hα (fun _ ↦ hM)]
    simpa only [mul_one] using (angularTailMeasure_smul_vec H α (fun _ ↦ zero_lt_one) hM).symm
  refine ⟨fun htail ↦ ⟨tendsto_upperCornerSet_implies_tendstoVaguely
    hsupp_μ hsupp_ν hfin_μ hfin_ν htail, fun ε hε ↦ ?_⟩, fun ⟨hvague, htight⟩ x hx ↦ ?_⟩
  · obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hν_dec).2 ε hε)
    have hM1 : 0 < max 1 M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact ⟨max 1 M₀, hM1, (tendsto_order.mp (htail _ fun _ ↦ hM1)).2 ε (hM₀ _ (le_max_right _ _))⟩
  · have _ := weaklyLocallyCompactSpace_punctured (n := n)
    have _ : LocallyCompactSpace (PuncturedPosOrthant n) := inferInstance
    have _ (N : ℕ) := isLocallyFiniteMeasure_toPunctured (hfin_μ N)
    have _ := isLocallyFiniteMeasure_toPunctured hfin_ν
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨M₁, hM₁_pos, hM₁_ev⟩ := htight (δ / 3) (by linarith)
    obtain ⟨M₂, hM₂_ev⟩ := eventually_atTop.mp ((tendsto_order.mp hν_dec).2 (δ / 3) (by linarith))
    let M : ℝ := max (max M₁ M₂) (Finset.univ.sup' Finset.univ_nonempty x + 1)
    have hM_gt (i : n) : x i < M := lt_of_le_of_lt (Finset.le_sup' x (Finset.mem_univ i))
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have hM_pos : 0 < M := (hx (Classical.arbitrary n)).trans (hM_gt _)
    let T_E : Set (EuclideanSpace ℝ n) :=
      upperCornerSet x ∩ ⋂ i : n, (fun z : EuclideanSpace ℝ n ↦ z i) ⁻¹' Iic M
    let T_P : Set (PuncturedPosOrthant n) := Subtype.val ⁻¹' T_E
    have hTE_m : MeasurableSet T_E := (measurableSet_upperCornerSet x).inter
      (MeasurableSet.iInter fun i ↦ (PiLp.continuous_apply 2 _ i).measurable measurableSet_Iic)
    have hTP_comp : IsCompact (closure T_P) := by
      let mx := Finset.univ.inf' Finset.univ_nonempty x
      have hmx : 0 < mx := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hx i
      let K_E : Set (EuclideanSpace ℝ n) :=
        (⋂ i : n, (fun z : EuclideanSpace ℝ n ↦ z i) ⁻¹' Icc 0 M) ∩ {z | mx ≤ ‖z‖}
      have hKE_cl : IsClosed K_E :=
        (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).inter
          (isClosed_le continuous_const continuous_norm)
      have hKE_cp : IsCompact K_E := (isCompact_closedBall (0 : EuclideanSpace ℝ n)
        (Real.sqrt (Fintype.card n : ℝ) * M)).of_isClosed_subset hKE_cl fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM_pos.le)]
        refine Real.sqrt_le_sqrt ?_
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ i : n, ‖z i‖ ^ 2 ≤ ∑ _ : n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hzi := mem_iInter.mp hz.1 i
              rw [Real.norm_of_nonneg hzi.1]; nlinarith [hzi.1, hzi.2]
          _ = (Fintype.card n : ℝ) * M ^ 2 := by simp
      have hKP_img : Subtype.val '' (Subtype.val ⁻¹' K_E : Set (PuncturedPosOrthant n)) = K_E := by
        ext z; exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hz ↦ ⟨⟨z,
          fun i ↦ (mem_iInter.mp hz.1 i).1, norm_ne_zero_iff.mp (hmx.trans_le hz.2).ne'⟩, hz, rfl⟩⟩
      refine (Subtype.isCompact_iff.mpr (hKP_img.symm ▸ hKE_cp)).of_isClosed_subset isClosed_closure
        (closure_minimal (s := T_P) (t := Subtype.val ⁻¹' K_E) (fun y hy ↦
          ⟨mem_iInter.mpr fun i ↦ ⟨y.2.1 i, mem_iInter.mp hy.2 i⟩, ?_⟩)
          (hKE_cl.preimage continuous_subtype_val))
      obtain ⟨i₀, hi₀⟩ := mem_upperCornerSet_iff.mp hy.1
      exact ((Finset.inf'_le x (Finset.mem_univ i₀)).trans_lt hi₀).le.trans
        ((Real.norm_of_nonneg (y.2.1 i₀)).symm ▸ PiLp.norm_apply_le y.1 i₀)
    have hTP_fr : (toPuncturedMeasure ν) (frontier T_P) = 0 := by
      let U_P : Set (PuncturedPosOrthant n) := Subtype.val ⁻¹' upperCornerSet x ∩
        ⋂ i : n, ((fun y : EuclideanSpace ℝ n ↦ y i) ∘ Subtype.val) ⁻¹' Iio M
      let C_P : Set (PuncturedPosOrthant n) :=
        (⋃ i : n, ((fun y : EuclideanSpace ℝ n ↦ y i) ∘ Subtype.val) ⁻¹' Ici (x i)) ∩
        ⋂ i : n, ((fun y : EuclideanSpace ℝ n ↦ y i) ∘ Subtype.val) ⁻¹' Iic M
      have hUo : IsOpen U_P := ((isOpen_upperCornerSet x).preimage continuous_subtype_val).inter
        (isOpen_iInter_of_finite fun i ↦
          isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val))
      have hCc : IsClosed C_P :=
        (isClosed_iUnion_of_finite fun i ↦
          isClosed_Ici.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)).inter
          (isClosed_iInter fun i ↦
            isClosed_Iic.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val))
      have hsub : Subtype.val '' frontier T_P ⊆
          (⋃ i : n, {z : EuclideanSpace ℝ n | z i = x i}) ∪
            (⋃ i : n, {z : EuclideanSpace ℝ n | z i = M}) := by
        rintro z ⟨y, hy_fr, rfl⟩
        have hyC : y ∈ C_P := closure_minimal (s := T_P) (t := C_P) (fun u ⟨hu1, hM⟩ ↦
          let ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hu1
          ⟨mem_iUnion.mpr ⟨i, hi.le⟩, mem_iInter.mpr fun j ↦ mem_iInter.mp hM j⟩) hCc hy_fr.1
        have hyU : y ∉ U_P := fun hU ↦ hy_fr.2 (interior_maximal (s := T_P) (t := U_P) (fun u hu ↦
          ⟨hu.1, mem_iInter.mpr fun i ↦ (mem_iInter.mp hu.2 i : u.1 i < M).le⟩) hUo hU)
        by_cases h1 : ∃ i, x i < y.1 i
        · have hn : ¬ ∀ i, y.1 i < M :=
            fun hall ↦ hyU ⟨mem_upperCornerSet_iff.mpr h1, mem_iInter.mpr hall⟩
          push Not at hn; obtain ⟨i, hi⟩ := hn
          exact Or.inr (mem_iUnion.mpr ⟨i, le_antisymm (mem_iInter.mp hyC.2 i) hi⟩)
        · push Not at h1; obtain ⟨i, hi⟩ := mem_iUnion.mp hyC.1
          exact Or.inl (mem_iUnion.mpr ⟨i, le_antisymm (h1 i) hi⟩)
      rw [toPuncturedMeasure_def, measurableEmbedding_puncturedVal.comap_apply]
      exact measure_mono_null hsub (measure_union_null
        (measure_iUnion_null fun i ↦ polarExponentMeasure_coord_eq_zero H α i (hx i))
        (measure_iUnion_null fun i ↦ polarExponentMeasure_coord_eq_zero H α i hM_pos))
    have hTP_eq (ρ : Measure (EuclideanSpace ℝ n)) (hρ : ρ {z | ¬ ∀ i, 0 ≤ z i} = 0) :
        (toPuncturedMeasure ρ) T_P = ρ T_E := by
      rw [toPuncturedMeasure_def, measurableEmbedding_puncturedVal.comap_apply]
      have himg : Subtype.val '' T_P = T_E ∩ {z | (∀ i, 0 ≤ z i) ∧ z ≠ 0} := by
        ext z; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨z, h2⟩, h1, rfl⟩⟩
      have hd : ρ (T_E \ {z | (∀ i, 0 ≤ z i) ∧ z ≠ 0}) = 0 := by
        refine measure_mono_null (t := {z | ¬ ∀ i, 0 ≤ z i}) (fun z hz hall ↦ hz.2 ⟨hall, ?_⟩) hρ
        rintro rfl; obtain ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hz.1.1
        exact not_lt_of_ge (hx i).le hi
      have h1 := measure_inter_add_sdiff T_E measurableSet_puncturedSet (μ := ρ)
      rw [hd, add_zero] at h1; rw [himg, h1]
    have hv_T := Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
      (MeasureTheory.tendstoVaguely_iff.mp hvague).2.2 (measurable_subtype_coe hTE_m)
      hTP_comp hTP_fr
    rw [show (fun N ↦ (toPuncturedMeasure (μs N)) T_P) = fun N ↦ (μs N) T_E from
      funext fun N ↦ hTP_eq (μs N) (hsupp_μ N), hTP_eq ν hsupp_ν] at hv_T
    have hr_T : Tendsto (fun N ↦ (μs N).real T_E) atTop (𝓝 (ν.real T_E)) :=
      (ENNReal.tendsto_toReal
        (ne_top_of_le_ne_top (hfin_ν x hx) (measure_mono inter_subset_left))).comp hv_T
    have hbds (ρ : Measure (EuclideanSpace ℝ n))
        (hf : ∀ z : n → ℝ, (∀ i, 0 < z i) → ρ (upperCornerSet z) ≠ ⊤) :
        ρ.real T_E ≤ ρ.real (upperCornerSet x) ∧
          ρ.real (upperCornerSet x) ≤ ρ.real T_E + ρ.real (upperCornerSet (fun _ ↦ M)) := by
      refine ⟨measureReal_mono inter_subset_left (hf x hx), ?_⟩
      have hcov : upperCornerSet x ⊆ T_E ∪ upperCornerSet (fun _ ↦ M) := fun z hz ↦ by
        by_cases hle : ∀ i, z i ≤ M
        · exact Or.inl ⟨hz, mem_iInter.mpr hle⟩
        · push Not at hle; exact Or.inr (mem_upperCornerSet_iff.mpr hle)
      exact (measureReal_mono hcov (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top (hf x hx) (measure_mono inter_subset_left),
          hf _ fun _ ↦ hM_pos⟩) (measure_union_le _ _))).trans (measureReal_union_le _ _)
    have hνM : ν.real (upperCornerSet (fun _ ↦ M)) < δ / 3 :=
      hM₂_ev M ((le_max_right M₁ M₂).trans (le_max_left _ _))
    have hμM : ∀ᶠ N in atTop, (μs N).real (upperCornerSet (fun _ ↦ M)) < δ / 3 := by
      filter_upwards [hM₁_ev] with N hN
      exact (measureReal_mono (s₁ := upperCornerSet (fun _ ↦ M))
        (s₂ := upperCornerSet (fun _ ↦ M₁))
        (fun z hz ↦ let ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hz
          mem_upperCornerSet_iff.mpr ⟨i, ((le_max_left M₁ M₂).trans (le_max_left _ _)).trans_lt hi⟩)
        (hfin_μ N _ fun _ ↦ hM₁_pos)).trans_lt hN
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hμM
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hr_T (δ / 3) (by linarith)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have hb_μ := hbds (μs N) (hfin_μ N); have hb_ν := hbds ν hfin_ν
    have hd_T := hN₂ N ((le_max_right N₁ N₂).trans hN)
    have h_μN := hN₁ N ((le_max_left N₁ N₂).trans hN)
    rw [Real.dist_eq, abs_lt] at hd_T ⊢
    exact ⟨by linarith [hb_μ.1, hb_ν.2], by linarith [hb_μ.2, hb_ν.1]⟩
end Papers.arxiv_2607_24518
