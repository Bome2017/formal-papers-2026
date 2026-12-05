module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.MarkovKernelExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The $D_1$ Metric on $\hat{\mathcal{C}}_{m+1}$ and Characterization of Complete Dependence

This module formalizes the $D_1$ metric on the linkage family $\hat{\mathcal{C}}_{m+1}$ from
Section 2 of Kokol Bukovšek, Stopar, and Trutschnig (`arXiv:2608.18286`), proves its metric
properties and diameter bound $D_1(A, B) \le 1 / 2$, proves the Griessenberger–Junker–Trutschnig
(`[GJT]`) upper bound $D_1(A, \Pi_{m+1}) \le 1 / 3$ with equality if and only if $A$ is
completely dependent, and establishes the extremal distance $\Delta_{D_1}$ over
$\mathcal{C}_{m+1}^{\Pi_m}$.

## Main declarations

* `Papers.arxiv_2608_18286.d1Dist`, `Papers.arxiv_2608_18286.d1Dist_nonneg`,
  `Papers.arxiv_2608_18286.d1Dist_self`, `Papers.arxiv_2608_18286.d1Dist_symm`,
  `Papers.arxiv_2608_18286.d1Dist_triangle`, `Papers.arxiv_2608_18286.d1Dist_eq_zero_iff`,
  `Papers.arxiv_2608_18286.d1Dist_le_half`: the $D_1$ metric on $\hat{\mathcal{C}}_{m+1}$ and
  its diameter bound $1 / 2$.
* `Papers.arxiv_2608_18286.d1Dist_indep_le_one_third`,
  `Papers.arxiv_2608_18286.d1Dist_indep_eq_one_third_iff`: the $1 / 3$ upper bound from
  independence and its characterization via complete dependence.
* `Papers.arxiv_2608_18286.supD1DistIndep`,
  `Papers.arxiv_2608_18286.supD1DistIndep_le_one_third`,
  `Papers.arxiv_2608_18286.supD1DistIndep_eq_one_third_of_exists`,
  `Papers.arxiv_2608_18286.exists_d1Dist_indep_eq_supD1DistIndep_of_exists`: extremal $D_1$
  distance $\Delta_{D_1}$ over $\mathcal{C}_{m+1}^{\Pi_m}$.

## Source correspondence

* Section 2 (`\label{sec:2}`, `manuscript.tex`): metric $D_1$ on
  $\hat{\mathcal{C}}_d$, diameter $1 / 2$, bound $D_1(A, \Pi_d) \le 1 / 3$ with equality iff
  $A$ is completely dependent, and $\Delta_{D_1}$ (Section 3, eq. (4)).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. The $D_1$ Metric on $\hat{\mathcal{C}}_{m+1}$ -/

/-- The $D_1$ distance between two copulas `A, B : MultivariateCopula (m + 1)` in the linkage
family $\hat{\mathcal{C}}_{m+1}$, defined by integrating the $L^1(\lambda_m)$ distance between
their `(d - 1)`-Markov kernels over `y ∈ [0, 1]`. -/
def d1Dist {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) 1,
    ∫ x, |copulaMarkovKernel hA x y - copulaMarkovKernel hB x y| ∂(unitCubeMeasure m)

/-- Definitional unfolding of `d1Dist`. -/
theorem d1Dist_def {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) :
    d1Dist hA hB =
      ∫ y in Set.Icc (0 : ℝ) 1,
        ∫ x, |copulaMarkovKernel hA x y - copulaMarkovKernel hB x y| ∂(unitCubeMeasure m) :=
  (rfl)

/-- `d1Dist hA hB` can be evaluated using any pair of `(d - 1)`-Markov kernels `KA, KB` for `A`
and `B`. -/
theorem d1Dist_eq_integral_of_isCopulaMarkovKernel {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B)
    {KA KB : (Fin m → ℝ) → ℝ → ℝ}
    (hKA : IsCopulaMarkovKernel A KA) (hKB : IsCopulaMarkovKernel B KB) :
    d1Dist hA hB =
      ∫ y in Set.Icc (0 : ℝ) 1, ∫ x, |KA x y - KB x y| ∂(unitCubeMeasure m) := by
  rw [d1Dist_def]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [isCopulaMarkovKernel_ae_eq (isCopulaMarkovKernel_copulaMarkovKernel hA) hKA,
    isCopulaMarkovKernel_ae_eq (isCopulaMarkovKernel_copulaMarkovKernel hB) hKB] with x hxA hxB
  rw [hxA y, hxB y]

private lemma integrable_kernel_left {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} (hK : IsCopulaMarkovKernel C K) (y : ℝ) :
    Integrable (fun x ↦ K x y) (unitCubeMeasure m) :=
  Integrable.of_bound (hK.measurable_left y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hK.isUnitCdf x).mem_Icc y).1]
      exact ((hK.isUnitCdf x).mem_Icc y).2)

private lemma integrable_kernel_abs_sub {m : ℕ} {A B : MultivariateCopula (m + 1)}
    {KA KB : (Fin m → ℝ) → ℝ → ℝ}
    (hKA : IsCopulaMarkovKernel A KA) (hKB : IsCopulaMarkovKernel B KB) (y : ℝ) :
    Integrable (fun x ↦ |KA x y - KB x y|) (unitCubeMeasure m) :=
  ((integrable_kernel_left hKA y).sub (integrable_kernel_left hKB y)).abs

private lemma measurable_kernel_uncurry {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} (hK : IsCopulaMarkovKernel C K) :
    Measurable (Function.uncurry K) := by
  let qRight (y : ℝ) (n : ℕ) : ℚ := ((Nat.floor (max 0 y * (2 : ℝ) ^ n) + 1 : ℕ) : ℚ) / (2 ^ n)
  have hlim : Tendsto (fun n (p : (Fin m → ℝ) × ℝ) ↦
      if p.2 < 0 then (0 : ℝ) else if 1 ≤ p.2 then 1 else K p.1 (qRight p.2 n))
      atTop (𝓝 (Function.uncurry K)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨x, y⟩
    dsimp only [Function.uncurry]
    split_ifs with hy0 hy1
    · rw [(hK.isUnitCdf x).eq_zero_of_lt_zero hy0]; exact tendsto_const_nhds
    · rw [(hK.isUnitCdf x).eq_one_of_one_le hy1]; exact tendsto_const_nhds
    · have hge (n : ℕ) : y ≤ (qRight y n : ℝ) := by
        dsimp only [qRight]; push_cast
        rw [le_div_iff₀ (by positivity), max_eq_right (not_lt.mp hy0)]
        exact (Nat.lt_floor_add_one _).le
      have hle (n : ℕ) : (qRight y n : ℝ) ≤ y + (1 / (2 : ℝ)) ^ n := by
        dsimp only [qRight]; push_cast
        rw [max_eq_right (not_lt.mp hy0)]
        calc ((Nat.floor (y * (2 : ℝ) ^ n) : ℝ) + 1) / (2 ^ n : ℝ)
            ≤ (y * (2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) := by
              gcongr; exact Nat.floor_le (mul_nonneg (not_lt.mp hy0) (by positivity))
          _ = y + (1 / (2 : ℝ)) ^ n := by
              rw [add_div, mul_div_cancel_right₀ _ (by positivity), one_div, one_div, ← inv_pow]
      have h_upper : Tendsto (fun n : ℕ ↦ y + (1 / (2 : ℝ)) ^ n) atTop (𝓝 y) := by
        simpa using (tendsto_const_nhds (x := y)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / (2 : ℝ)) < 1))
      have hq_lim : Tendsto (fun n ↦ (qRight y n : ℝ)) atTop (𝓝 y) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y)) h_upper hge hle
      exact ((hK.isUnitCdf x).continuousWithinAt y).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
          (Filter.Eventually.of_forall hge))
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_) hlim
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const ?_)
  have hrew : (fun p : (Fin m → ℝ) × ℝ ↦ K p.1 (qRight p.2 n)) =
      fun p ↦ ⨆ r : ℚ, if qRight p.2 n = r then K p.1 r else 0 := by
    ext p
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if qRight p.2 n = r then K p.1 r else 0) := by
      refine ⟨1, fun _ ⟨r, hr⟩ ↦ hr ▸ ?_⟩
      dsimp only; split_ifs
      · exact ((hK.isUnitCdf p.1).mem_Icc r).2
      · exact zero_le_one
    refine le_antisymm ?_ (ciSup_le fun r ↦ ?_)
    · have : (if qRight p.2 n = qRight p.2 n then K p.1 (qRight p.2 n) else 0) =
          K p.1 (qRight p.2 n) := by simp only [↓reduceIte]
      rw [← this]; exact le_ciSup hbdd (qRight p.2 n)
    · split_ifs with hr
      · rw [hr]
      · exact ((hK.isUnitCdf p.1).mem_Icc (qRight p.2 n)).1
  rw [hrew]
  refine Measurable.iSup fun r ↦ ?_
  have hfloor_mono : Monotone (fun y : ℝ ↦ Nat.floor (max 0 y * (2 : ℝ) ^ n)) := fun a b hab ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le_max_left 0 hab) (by positivity))
  have hq_meas : Measurable (fun y : ℝ ↦ qRight y n) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ) / (2 ^ n))).comp
      hfloor_mono.measurable
  exact Measurable.ite (measurableSet_eq_fun (hq_meas.comp measurable_snd) measurable_const)
    ((hK.measurable_left r).comp measurable_fst) measurable_const

private lemma integrableOn_kernel_abs_sub_inner {m : ℕ} {A B : MultivariateCopula (m + 1)}
    {KA KB : (Fin m → ℝ) → ℝ → ℝ}
    (hKA : IsCopulaMarkovKernel A KA) (hKB : IsCopulaMarkovKernel B KB) :
    IntegrableOn (fun y ↦ ∫ x, |KA x y - KB x y| ∂(unitCubeMeasure m)) (Set.Icc (0 : ℝ) 1) := by
  have hjoint : StronglyMeasurable (fun p : ℝ × (Fin m → ℝ) ↦ |KA p.2 p.1 - KB p.2 p.1|) := by
    have hswap : (fun p : ℝ × (Fin m → ℝ) ↦ |KA p.2 p.1 - KB p.2 p.1|) =
        (fun q : (Fin m → ℝ) × ℝ ↦ |KA q.1 q.2 - KB q.1 q.2|) ∘ Prod.swap := rfl
    rw [hswap]
    exact (((measurable_kernel_uncurry hKA).sub
      (measurable_kernel_uncurry hKB)).norm.comp measurable_swap).stronglyMeasurable
  refine Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
    hjoint.integral_prod_right'.aestronglyMeasurable (M := 2) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc (∫ x, |KA x y - KB x y| ∂(unitCubeMeasure m))
      ≤ ∫ _, (2 : ℝ) ∂(unitCubeMeasure m) :=
        integral_mono (integrable_kernel_abs_sub hKA hKB y) (integrable_const 2) fun x ↦ by
          calc |KA x y - KB x y| ≤ |KA x y| + |KB x y| := abs_sub _ _
            _ = KA x y + KB x y := by
                rw [abs_of_nonneg ((hKA.isUnitCdf x).mem_Icc y).1,
                  abs_of_nonneg ((hKB.isUnitCdf x).mem_Icc y).1]
            _ ≤ 1 + 1 := add_le_add ((hKA.isUnitCdf x).mem_Icc y).2
                ((hKB.isUnitCdf x).mem_Icc y).2
            _ = 2 := by norm_num
    _ = 2 := by simp

private lemma exists_seq_tendsto_nhdsWithin_Ici_of_ae_eq_zero {f : ℝ → ℝ}
    (hf_ae : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), f y = 0)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∃ y : ℕ → ℝ, (∀ n, y n ∈ Set.Ioo v 1) ∧ Tendsto y atTop (𝓝[Set.Ici v] v) ∧
      ∀ n, f (y n) = 0 := by
  have hy_ex : ∀ n : ℕ, ∃ y : ℝ,
      y ∈ Set.Ioo v (min 1 (v + 1 / ((n : ℝ) + 1))) ∧ f y = 0 := by
    intro n
    let I := Set.Ioo v (min 1 (v + 1 / ((n : ℝ) + 1)))
    have hpos_restr : (0 : ℝ≥0∞) < (volume.restrict (Set.Icc (0 : ℝ) 1)) I := by
      have hI_sub : I ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨hv0.trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hI_sub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hv1 (lt_add_of_pos_right v
        (div_pos one_pos (by positivity)))))
    have hnot_null : ¬ (volume.restrict (Set.Icc (0 : ℝ) 1)) (I ∩ {y | f y = 0}) = 0 := by
      intro hnull
      have hle : (volume.restrict (Set.Icc (0 : ℝ) 1)) I ≤
          (volume.restrict (Set.Icc (0 : ℝ) 1)) (I ∩ {y | f y = 0}) +
            (volume.restrict (Set.Icc (0 : ℝ) 1)) {y | f y ≠ 0} :=
        (measure_mono fun y hy ↦ by
          by_cases hfy : f y = 0
          · exact Or.inl ⟨hy, hfy⟩
          · exact Or.inr hfy).trans (measure_union_le _ _)
      rw [hnull, ae_iff.mp hf_ae, add_zero] at hle
      exact not_lt_of_ge hle hpos_restr
    have hne : (I ∩ {y | f y = 0}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hnot_null (by rw [hemp, measure_empty])
    obtain ⟨y, hyI, hfy⟩ := hne
    exact ⟨y, hyI, hfy⟩
  choose y hyI hfy using hy_ex
  have h_upper : Tendsto (fun n : ℕ ↦ v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hy_lim : Tendsto y atTop (𝓝 v) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := v)) h_upper
      (fun n ↦ (hyI n).1.le) (fun n ↦ (hyI n).2.le.trans (min_le_right _ _))
  exact ⟨y, fun n ↦ ⟨(hyI n).1, (hyI n).2.trans_le (min_le_left _ _)⟩,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
      (Filter.Eventually.of_forall fun n ↦ (hyI n).1.le), hfy⟩

private lemma cdf_unitUniformMeasure_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    cdf unitUniformMeasure y = y := by
  rw [cdf_unitUniformMeasure, min_eq_left hy.2, max_eq_right hy.1]

/-- Nonnegativity of `d1Dist`. -/
theorem d1Dist_nonneg {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) :
    0 ≤ d1Dist hA hB :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- Reflexivity of `d1Dist`. -/
@[simp]
theorem d1Dist_self {m : ℕ} {A : MultivariateCopula (m + 1)} (hA : IsLinkageCopula A) :
    d1Dist hA hA = 0 := by simp [d1Dist_def]

/-- Symmetry of `d1Dist`. -/
theorem d1Dist_symm {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) :
    d1Dist hA hB = d1Dist hB hA := by simp only [d1Dist_def, abs_sub_comm]

/-- Triangle inequality for `d1Dist`. -/
theorem d1Dist_triangle {m : ℕ} {A B C : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) (hC : IsLinkageCopula C) :
    d1Dist hA hC ≤ d1Dist hA hB + d1Dist hB hC := by
  let KA := copulaMarkovKernel hA
  let KB := copulaMarkovKernel hB
  let KC := copulaMarkovKernel hC
  have hKA := isCopulaMarkovKernel_copulaMarkovKernel hA
  have hKB := isCopulaMarkovKernel_copulaMarkovKernel hB
  have hKC := isCopulaMarkovKernel_copulaMarkovKernel hC
  rw [d1Dist_def, d1Dist_def, d1Dist_def,
    ← integral_add (integrableOn_kernel_abs_sub_inner hKA hKB)
      (integrableOn_kernel_abs_sub_inner hKB hKC)]
  refine setIntegral_mono_on (integrableOn_kernel_abs_sub_inner hKA hKC)
    ((integrableOn_kernel_abs_sub_inner hKA hKB).add
      (integrableOn_kernel_abs_sub_inner hKB hKC)) measurableSet_Icc fun y _ ↦ ?_
  rw [← integral_add (integrable_kernel_abs_sub hKA hKB y)
    (integrable_kernel_abs_sub hKB hKC y)]
  exact integral_mono (integrable_kernel_abs_sub hKA hKC y)
    ((integrable_kernel_abs_sub hKA hKB y).add (integrable_kernel_abs_sub hKB hKC y))
    fun x ↦ abs_sub_le _ _ _

/-- Definiteness of `d1Dist` on $\hat{\mathcal{C}}_{m+1}$: `d1Dist hA hB = 0 ↔ A = B`. -/
theorem d1Dist_eq_zero_iff {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) :
    d1Dist hA hB = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun hAB ↦ by subst hAB; exact d1Dist_self hA⟩
  let KA := copulaMarkovKernel hA
  let KB := copulaMarkovKernel hB
  have hKA := isCopulaMarkovKernel_copulaMarkovKernel hA
  have hKB := isCopulaMarkovKernel_copulaMarkovKernel hB
  have hf_ae : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫ x, |KA x y - KB x y| ∂(unitCubeMeasure m)) = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (integrableOn_kernel_abs_sub_inner hKA hKB)).mp h0
  ext w
  rw [← Fin.snoc_init_self w]
  let u : Fin m → unitInterval := Fin.init w
  let v : unitInterval := w (Fin.last m)
  rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
  · have hv_eq : v = 1 := Subtype.ext hv1
    change A (Fin.snoc u v) = B (Fin.snoc u v)
    rw [hv_eq]
    rw [isLinkageCopula_def] at hA hB
    simpa [MultivariateCopula.marginalLast_apply] using
      (congrArg (fun D : MultivariateCopula m ↦ D u) hA).trans
        (congrArg (fun D : MultivariateCopula m ↦ D u) hB).symm
  · obtain ⟨y, _, hy_nhds, hfy⟩ := exists_seq_tendsto_nhdsWithin_Ici_of_ae_eq_zero hf_ae v.2.1 hv1
    have hK_ae_n (n : ℕ) : ∀ᵐ x ∂(unitCubeMeasure m), KA x (y n) = KB x (y n) := by
      have habs_ae : ∀ᵐ x ∂(unitCubeMeasure m), |KA x (y n) - KB x (y n)| = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_kernel_abs_sub hKA hKB (y n))).mp (hfy n)
      filter_upwards [habs_ae] with x hx
      exact sub_eq_zero.mp (abs_eq_zero.mp hx)
    have hK_ae_v : ∀ᵐ x ∂(unitCubeMeasure m), KA x (v : ℝ) = KB x (v : ℝ) := by
      filter_upwards [ae_all_iff.mpr hK_ae_n] with x hx
      have h1 : Tendsto (fun n ↦ KA x (y n)) atTop (𝓝 (KA x (v : ℝ))) :=
        ((hKA.isUnitCdf x).continuousWithinAt (v : ℝ)).tendsto.comp hy_nhds
      have h2 : Tendsto (fun n ↦ KB x (y n)) atTop (𝓝 (KB x (v : ℝ))) :=
        ((hKB.isUnitCdf x).continuousWithinAt (v : ℝ)).tendsto.comp hy_nhds
      rw [funext hx] at h1
      exact tendsto_nhds_unique h1 h2
    rw [← hKA.integral_eq u v, ← hKB.integral_eq u v]
    exact setIntegral_congr_ae (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
      (hK_ae_v.mono fun _ hx _ ↦ hx)

/-! ### 2. Diameter Bound $1 / 2$ and Maximal Distance $1 / 3$ from Independence -/

private lemma abs_sub_le_min_add_two_sub {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |p - q| ≤ min (p + q) (2 - p - q) :=
  le_min (abs_le.mpr ⟨by linarith [hp.1, hq.1], by linarith [hp.1, hq.1]⟩)
    (abs_le.mpr ⟨by linarith [hp.2, hq.2], by linarith [hp.2, hq.2]⟩)

private lemma setIntegral_min_two_mul_two_sub :
    (∫ y in Set.Icc (0 : ℝ) 1, min (2 * y) (2 - 2 * y)) = 1 / 2 := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun y : ℝ ↦ min (2 * y) (2 - 2 * y)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : (∫ y in (0 : ℝ)..(1 / 2), min (2 * y) (2 - 2 * y)) =
      ∫ y in (0 : ℝ)..(1 / 2), (2 : ℝ) * y :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hy; exact min_eq_left (by linarith [hy.2]))
  have h2 : (∫ y in (1 / 2 : ℝ)..1, min (2 * y) (2 - 2 * y)) =
      ∫ y in (1 / 2 : ℝ)..1, ((2 : ℝ) - (2 : ℝ) * y) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hy; exact min_eq_right (by linarith [hy.1]))
  rw [h1, h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id' (X := ℝ)).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; norm_num

/-- **Diameter bound $1 / 2$ on $(\hat{\mathcal{C}}_{m+1}, D_1)$**: for any two copulas
`A, B : MultivariateCopula (m + 1)` in the linkage family $\hat{\mathcal{C}}_{m+1}$,
`d1Dist hA hB ≤ 1 / 2`. -/
theorem d1Dist_le_half {m : ℕ} {A B : MultivariateCopula (m + 1)}
    (hA : IsLinkageCopula A) (hB : IsLinkageCopula B) :
    d1Dist hA hB ≤ 1 / 2 := by
  let KA := copulaMarkovKernel hA
  let KB := copulaMarkovKernel hB
  have hKA := isCopulaMarkovKernel_copulaMarkovKernel hA
  have hKB := isCopulaMarkovKernel_copulaMarkovKernel hB
  rw [d1Dist_def, ← setIntegral_min_two_mul_two_sub]
  refine setIntegral_mono_on (integrableOn_kernel_abs_sub_inner hKA hKB)
    (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun y hy ↦ ?_
  have hKA_int := integrable_kernel_left hKA y
  have hKB_int := integrable_kernel_left hKB y
  have hmin_int := (hKA_int.add hKB_int).inf (((integrable_const 2).sub hKA_int).sub hKB_int)
  have hle_min : (∫ x, |KA x y - KB x y| ∂(unitCubeMeasure m)) ≤
      ∫ x, min (KA x y + KB x y) (2 - KA x y - KB x y) ∂(unitCubeMeasure m) :=
    integral_mono (integrable_kernel_abs_sub hKA hKB y) hmin_int fun x ↦
      abs_sub_le_min_add_two_sub ((hKA.isUnitCdf x).mem_Icc y) ((hKB.isUnitCdf x).mem_Icc y)
  refine hle_min.trans (le_min ?_ ?_)
  · calc (∫ x, min (KA x y + KB x y) (2 - KA x y - KB x y) ∂(unitCubeMeasure m))
        ≤ ∫ x, (KA x y + KB x y) ∂(unitCubeMeasure m) :=
          integral_mono hmin_int (hKA_int.add hKB_int) fun _ ↦ min_le_left _ _
      _ = 2 * y := by
          rw [integral_add hKA_int hKB_int, hKA.integral_eq_cdf y, hKB.integral_eq_cdf y,
            cdf_unitUniformMeasure_of_mem_Icc hy]; ring
  · calc (∫ x, min (KA x y + KB x y) (2 - KA x y - KB x y) ∂(unitCubeMeasure m))
        ≤ ∫ x, (2 - KA x y - KB x y) ∂(unitCubeMeasure m) :=
          integral_mono hmin_int (((integrable_const 2).sub hKA_int).sub hKB_int)
            fun _ ↦ min_le_right _ _
      _ = 2 - 2 * y := by
          have hsub1 : (∫ x, (2 - KA x y - KB x y) ∂(unitCubeMeasure m)) =
              (∫ x, (2 - KA x y) ∂(unitCubeMeasure m)) - (∫ x, KB x y ∂(unitCubeMeasure m)) :=
            integral_sub ((integrable_const 2).sub hKA_int) hKB_int
          have hsub2 : (∫ x, (2 - KA x y) ∂(unitCubeMeasure m)) =
              (∫ _, (2 : ℝ) ∂(unitCubeMeasure m)) - (∫ x, KA x y ∂(unitCubeMeasure m)) :=
            integral_sub (integrable_const 2) hKA_int
          rw [hsub1, hsub2, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
            smul_eq_mul, one_mul, hKA.integral_eq_cdf y, hKB.integral_eq_cdf y,
            cdf_unitUniformMeasure_of_mem_Icc hy]; ring

private lemma abs_sub_le_linear_of_mem_Icc {p y : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |p - y| ≤ (1 - 2 * y) * p + y := by
  rcases le_total y p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith [hp.2, hy.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith [hp.1, hy.2]

private lemma abs_sub_eq_linear_iff {p y : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |p - y| = (1 - 2 * y) * p + y ↔ p = 0 ∨ p = 1 := by
  rcases le_total y p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨fun heq ↦ ?_, fun hp01 ↦ by rcases hp01 with rfl | rfl <;> linarith [hy.1]⟩
    rcases mul_eq_zero.mp (by linarith : y * (1 - p) = 0) with hy0 | hp1
    · linarith [hy.1]
    · exact Or.inr (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine ⟨fun heq ↦ ?_, fun hp01 ↦ by rcases hp01 with rfl | rfl <;> linarith [hy.2]⟩
    rcases mul_eq_zero.mp (by linarith : p * (1 - y) = 0) with hp0 | hy1
    · exact Or.inl hp0
    · linarith [hy.2]

private lemma setIntegral_two_mul_one_sub :
    (∫ y in Set.Icc (0 : ℝ) 1, 2 * y * (1 - y)) = 1 / 3 := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  have hrew : (fun y : ℝ ↦ 2 * y * (1 - y)) = fun y ↦ (2 : ℝ) * y - (2 : ℝ) * y ^ 2 := by
    ext y; ring
  rw [hrew, intervalIntegral.integral_sub
    ((continuous_id' (X := ℝ)).intervalIntegrable _ _ |>.const_mul _)
    ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

private lemma integrable_linear_kernel {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} (hK : IsCopulaMarkovKernel C K) (y : ℝ) :
    Integrable (fun x ↦ (1 - 2 * y) * K x y + y) (unitCubeMeasure m) :=
  ((integrable_kernel_left hK y).const_mul (1 - 2 * y)).add (integrable_const y)

private lemma integral_linear_kernel {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} (hK : IsCopulaMarkovKernel C K)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, ((1 - 2 * y) * K x y + y) ∂(unitCubeMeasure m)) = 2 * y * (1 - y) := by
  rw [integral_add ((integrable_kernel_left hK y).const_mul _) (integrable_const y),
    integral_const_mul, hK.integral_eq_cdf y, cdf_unitUniformMeasure_of_mem_Icc hy,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  ring

private lemma isUnitCdf_step_kernel {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    IsUnitCdf (fun y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) := by
  rw [isUnitCdf_def]
  refine ⟨fun y₁ y₂ h12 ↦ by dsimp only; split_ifs <;> linarith, fun y ↦ ?_,
    fun y hy ↦ by simp [hy], fun y hy ↦ by simp [(by linarith : ¬ y < 0), hy]⟩
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact ((continuousAt_const (x := y) (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hy0) fun z hz ↦ by
        have hz' : z < 0 := mem_Iio.mp hz; split_ifs; linarith)).continuousWithinAt
  · rcases le_or_gt 1 y with hy1 | hy1
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun z hz ↦ by have hz' := mem_Ici.mp hz; split_ifs <;> linarith)
        (by split_ifs <;> linarith)
    · by_cases hgy : g x ≤ y
      · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun z hz ↦ by have hz' := mem_Ici.mp hz; split_ifs <;> linarith)
          (by split_ifs <;> linarith)
      · push Not at hgy
        exact ((continuousAt_const (x := y) (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Iio_mem_nhds (lt_min hy1 hgy)) fun z hz ↦ by
            have hz' := mem_Iio.mp hz
            split_ifs
            · rfl
            · linarith [lt_of_lt_of_le hz' (min_le_left 1 (g x))]
            · linarith [lt_of_lt_of_le hz' (min_le_right 1 (g x))]
            · rfl)).continuousWithinAt

/-- **Universal $1 / 3$ upper bound from independence (`[GJT]`)**: every copula
`C : MultivariateCopula (m + 1)` in the linkage family $\hat{\mathcal{C}}_{m+1}$ satisfies
`d1Dist hC (isLinkageCopula_indep m) ≤ 1 / 3`. -/
theorem d1Dist_indep_le_one_third {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) :
    d1Dist hC (isLinkageCopula_indep m) ≤ 1 / 3 := by
  let K := copulaMarkovKernel hC
  have hK := isCopulaMarkovKernel_copulaMarkovKernel hC
  rw [d1Dist_eq_integral_of_isCopulaMarkovKernel hC (isLinkageCopula_indep m)
    hK (isCopulaMarkovKernel_indep m), ← setIntegral_two_mul_one_sub]
  refine setIntegral_mono_on
    (integrableOn_kernel_abs_sub_inner hK (isCopulaMarkovKernel_indep m))
    (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun y hy ↦ ?_
  calc (∫ x, |K x y - cdf unitUniformMeasure y| ∂(unitCubeMeasure m))
      ≤ ∫ x, ((1 - 2 * y) * K x y + y) ∂(unitCubeMeasure m) :=
        integral_mono (integrable_kernel_abs_sub hK (isCopulaMarkovKernel_indep m) y)
          (integrable_linear_kernel hK y) fun x ↦ by
            rw [cdf_unitUniformMeasure_of_mem_Icc hy]
            exact abs_sub_le_linear_of_mem_Icc ((hK.isUnitCdf x).mem_Icc y) hy
    _ = 2 * y * (1 - y) := integral_linear_kernel hK hy

/-- **Characterization of maximal $D_1$-distance from independence (`[GJT]`)**: for any copula
`C : MultivariateCopula (m + 1)` in the linkage family $\hat{\mathcal{C}}_{m+1}$,
`d1Dist hC (isLinkageCopula_indep m) = 1 / 3` if and only if `C` is completely dependent. -/
theorem d1Dist_indep_eq_one_third_iff {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) :
    d1Dist hC (isLinkageCopula_indep m) = 1 / 3 ↔ IsCompletelyDependent C := by
  rw [isCompletelyDependent_def]
  refine ⟨fun heq ↦ ?_, fun ⟨g, _, _, hKg⟩ ↦ ?_⟩
  · let K := copulaMarkovKernel hC
    have hK := isCopulaMarkovKernel_copulaMarkovKernel hC
    let δ : ℝ → ℝ := fun y ↦
      2 * y * (1 - y) - ∫ x, |K x y - cdf unitUniformMeasure y| ∂(unitCubeMeasure m)
    have hδ_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ δ y := fun y hy ↦ by
      have hle : (∫ x, |K x y - cdf unitUniformMeasure y| ∂(unitCubeMeasure m)) ≤
          ∫ x, ((1 - 2 * y) * K x y + y) ∂(unitCubeMeasure m) :=
        integral_mono (integrable_kernel_abs_sub hK (isCopulaMarkovKernel_indep m) y)
          (integrable_linear_kernel hK y) fun x ↦ by
            rw [cdf_unitUniformMeasure_of_mem_Icc hy]
            exact abs_sub_le_linear_of_mem_Icc ((hK.isUnitCdf x).mem_Icc y) hy
      rw [integral_linear_kernel hK hy] at hle; dsimp only [δ]; linarith
    have hδ_int : IntegrableOn δ (Set.Icc (0 : ℝ) 1) :=
      (Continuous.integrableOn_Icc (by fun_prop)).sub
        (integrableOn_kernel_abs_sub_inner hK (isCopulaMarkovKernel_indep m))
    have hδ_zero : (∫ y in Set.Icc (0 : ℝ) 1, δ y) = 0 := by
      rw [integral_sub (Continuous.integrableOn_Icc (by fun_prop))
        (integrableOn_kernel_abs_sub_inner hK (isCopulaMarkovKernel_indep m)),
        setIntegral_two_mul_one_sub,
        ← d1Dist_eq_integral_of_isCopulaMarkovKernel hC (isLinkageCopula_indep m)
          hK (isCopulaMarkovKernel_indep m), heq, sub_self]
    have hδ_ae : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), δ y = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc hδ_nonneg) hδ_int).mp hδ_zero
    have h_ae_y01 : ∀ {y : ℝ}, y ∈ Set.Ioo (0 : ℝ) 1 → δ y = 0 →
        ∀ᵐ x ∂(unitCubeMeasure m), K x y = 0 ∨ K x y = 1 := by
      intro y hy hδy
      have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hint_abs : Integrable (fun x ↦ |K x y - y|) (unitCubeMeasure m) := by
        convert integrable_kernel_abs_sub hK (isCopulaMarkovKernel_indep m) y using 1
        ext x; rw [cdf_unitUniformMeasure_of_mem_Icc hy_icc]
      have hint_diff :
          (∫ x, (((1 - 2 * y) * K x y + y) - |K x y - y|) ∂(unitCubeMeasure m)) = 0 := by
        have hrew : (fun x ↦ |K x y - cdf unitUniformMeasure y|) = fun x ↦ |K x y - y| := by
          ext x; rw [cdf_unitUniformMeasure_of_mem_Icc hy_icc]
        rw [integral_sub (integrable_linear_kernel hK y) hint_abs, integral_linear_kernel hK hy_icc]
        dsimp only [δ] at hδy; rw [hrew] at hδy; linarith
      have hae_diff : ∀ᵐ x ∂(unitCubeMeasure m),
          ((1 - 2 * y) * K x y + y) - |K x y - y| = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr
            (abs_sub_le_linear_of_mem_Icc ((hK.isUnitCdf x).mem_Icc y) hy_icc))
          ((integrable_linear_kernel hK y).sub hint_abs)).mp hint_diff
      filter_upwards [hae_diff] with x hx
      exact (abs_sub_eq_linear_iff ((hK.isUnitCdf x).mem_Icc y) hy).mp (sub_eq_zero.mp hx).symm
    have hrat_01 : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 →
        ∀ᵐ x ∂(unitCubeMeasure m), K x q = 0 ∨ K x q = 1 := by
      intro q hq0 hq1
      obtain ⟨y, hy_mem, hy_nhds, hδy⟩ :=
        exists_seq_tendsto_nhdsWithin_Ici_of_ae_eq_zero hδ_ae hq0.le hq1
      have hae_n (n : ℕ) : ∀ᵐ x ∂(unitCubeMeasure m), K x (y n) = 0 ∨ K x (y n) = 1 :=
        h_ae_y01 ⟨hq0.trans (hy_mem n).1, (hy_mem n).2⟩ (hδy n)
      filter_upwards [ae_all_iff.mpr hae_n] with x hx
      have ht : Tendsto (fun n ↦ K x (y n)) atTop (𝓝 (K x (q : ℝ))) :=
        ((hK.isUnitCdf x).continuousWithinAt (q : ℝ)).tendsto.comp hy_nhds
      exact (isClosed_singleton.union isClosed_singleton).mem_of_tendsto ht
        (Filter.Eventually.of_forall fun n ↦ hx n)
    have hae_all_rat : ∀ᵐ x ∂(unitCubeMeasure m),
        ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → K x q = 0 ∨ K x q = 1 := by
      rw [ae_all_iff]; intro q
      by_cases hq0 : 0 < (q : ℝ)
      · by_cases hq1 : (q : ℝ) < 1
        · filter_upwards [hrat_01 q hq0 hq1] with x hx _ _; exact hx
        · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h hq1
      · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd h hq0
    let g₀ : (Fin m → ℝ) → ℝ := fun x ↦ unitQuantile (K x) (1 / 2)
    have hg₀_meas : Measurable g₀ :=
      (measurable_unitQuantile_uncurry hK.isUnitCdf hK.measurable_left).comp
        (measurable_id.prodMk measurable_const)
    have hae_step : ∀ᵐ x ∂(unitCubeMeasure m),
        ∀ y : ℝ, K x y = (if y < 0 then 0 else if 1 ≤ y then 1 else if g₀ x ≤ y then 1 else 0) := by
      filter_upwards [hae_all_rat] with x hx y
      rcases lt_or_ge y 0 with hy0 | hy0
      · simp only [hy0, ↓reduceIte]; exact (hK.isUnitCdf x).eq_zero_of_lt_zero hy0
      · rcases le_or_gt 1 y with hy1 | hy1
        · simp only [not_lt.mpr hy0, hy1, ↓reduceIte]
          exact (hK.isUnitCdf x).eq_one_of_one_le hy1
        · simp only [not_lt.mpr hy0, not_le.mpr hy1, ↓reduceIte]
          by_cases hgy : g₀ x ≤ y
          · simp only [hgy, ↓reduceIte]
            have hhalf : (1 / 2 : ℝ) ≤ K x y :=
              (unitQuantile_le_iff (hK.isUnitCdf x) (by norm_num) ⟨hy0, hy1.le⟩).mp hgy
            have hq_ex : ∀ n : ℕ, ∃ q : ℚ,
                y < (q : ℝ) ∧ (q : ℝ) < min 1 (y + 1 / ((n : ℝ) + 1)) :=
              fun n ↦ exists_rat_btwn (lt_min hy1 (lt_add_of_pos_right y
                (div_pos one_pos (by positivity))))
            choose q hqv hqlt using hq_ex
            have h_upper : Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) atTop (𝓝 y) := by
              simpa using (tendsto_const_nhds (x := y)).add
                ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 y) :=
              tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y)) h_upper
                (fun n ↦ (hqv n).le) (fun n ↦ (hqlt n).le.trans (min_le_right _ _))
            have hq_nhds : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Set.Ici y] y) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
                (Filter.Eventually.of_forall fun n ↦ (hqv n).le)
            have ht : Tendsto (fun n ↦ K x (q n)) atTop (𝓝 (K x y)) :=
              ((hK.isUnitCdf x).continuousWithinAt y).tendsto.comp hq_nhds
            have hone_seq : (fun n ↦ K x (q n)) = fun _ ↦ (1 : ℝ) := by
              ext n
              have h01 := hx (q n) (hy0.trans_lt (hqv n)) ((hqlt n).trans_le (min_le_left _ _))
              have hge_half := hhalf.trans ((hK.isUnitCdf x).monotone (hqv n).le)
              rcases h01 with h0 | h1
              · linarith
              · exact h1
            rw [hone_seq] at ht
            exact tendsto_nhds_unique ht (tendsto_const_nhds (x := (1 : ℝ)))
          · simp only [hgy, ↓reduceIte]
            have hlt_half : K x y < 1 / 2 := by
              by_contra hge; push Not at hge
              exact hgy ((unitQuantile_le_iff (hK.isUnitCdf x) (by norm_num) ⟨hy0, hy1.le⟩).mpr hge)
            have hlim_r : Tendsto (K x) (𝓝[>] y) (𝓝 (K x y)) :=
              ((hK.isUnitCdf x).continuousWithinAt y).tendsto.mono_left
                (nhdsWithin_mono y Ioi_subset_Ici_self)
            obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := Metric.eventually_nhds_iff.mp
              (eventually_nhdsWithin_iff.mp (hlim_r.eventually (gt_mem_nhds hlt_half)))
            obtain ⟨q, hqy, hqlt⟩ := exists_rat_btwn (lt_min hy1 (lt_add_of_pos_right y hδ'_pos))
            have hq_dist : dist (q : ℝ) y < δ' := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqy.le)]
              linarith [lt_of_lt_of_le hqlt (min_le_right _ _)]
            have hKq_zero : K x q = 0 := by
              rcases hx q (hy0.trans_lt hqy) (hqlt.trans_le (min_le_left _ _)) with h0 | h1
              · exact h0
              · have := hδ'_lt hq_dist hqy; linarith
            exact le_antisymm (((hK.isUnitCdf x).monotone hqy.le).trans_eq hKq_zero)
              ((hK.isUnitCdf x).mem_Icc y).1
    have hg₀_map : (unitCubeMeasure m).map g₀ = unitUniformMeasure := by
      refine measure_eq_of_isPiSystem isPiSystem_Iic (borel_eq_generateFrom_Iic ℝ)
        (by simp [Measure.map_apply hg₀_meas MeasurableSet.univ]) ?_
      rintro _ ⟨y, rfl⟩
      rcases lt_or_ge y 0 with hy0 | hy0
      · have hemp : g₀ ⁻¹' Set.Iic y = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          not_lt.mpr (unitQuantile_mem_Icc (hK.isUnitCdf x) (1 / 2)).1 (lt_of_le_of_lt hx hy0)
        have hinter : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦
          by simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc] at ht; linarith [ht.1, ht.2.1]
        rw [Measure.map_apply hg₀_meas measurableSet_Iic, hemp, measure_empty,
          unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic, hinter, measure_empty]
      · rcases le_or_gt 1 y with hy1 | hy1
        · have huniv : g₀ ⁻¹' Set.Iic y = Set.univ := Set.eq_univ_of_forall fun x ↦
            (unitQuantile_mem_Icc (hK.isUnitCdf x) (1 / 2)).2.trans hy1
          rw [Measure.map_apply hg₀_meas measurableSet_Iic, huniv, measure_univ,
            unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic,
            Set.inter_eq_right.mpr (Set.Icc_subset_Iic_iff zero_le_one |>.mpr hy1)]
          simp
        · have hset_eq : (fun x : Fin m → ℝ ↦
              if y < 0 then 0 else if 1 ≤ y then 1 else if g₀ x ≤ y then 1 else 0) =
              (g₀ ⁻¹' Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp only [not_lt.mpr hy0, not_le.mpr hy1, ↓reduceIte]
            by_cases hgx : g₀ x ≤ y <;> simp [hgx]
          have hreal_eq : ((unitCubeMeasure m).map g₀).real (Set.Iic y) =
              unitUniformMeasure.real (Set.Iic y) := by
            rw [measureReal_def, Measure.map_apply hg₀_meas measurableSet_Iic, ← measureReal_def,
              ← mul_one ((unitCubeMeasure m).real _), ← smul_eq_mul, ← setIntegral_const,
              ← integral_indicator (measurableSet_Iic.preimage hg₀_meas), ← hset_eq,
              ← integral_congr_ae (hae_step.mono fun x hx ↦ hx y), hK.integral_eq_cdf y,
              cdf_unitUniformMeasure_of_mem_Icc ⟨hy0, hy1.le⟩,
              measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hy0, hy1.le⟩]
          rw [measureReal_def, measureReal_def] at hreal_eq
          exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
            (measure_ne_top _ _)).mp hreal_eq
    refine ⟨g₀, hg₀_meas, hg₀_map, ?_⟩
    rw [isCopulaMarkovKernel_def]
    refine ⟨isUnitCdf_step_kernel g₀, fun y ↦ ?_, fun u v ↦ ?_⟩
    · split_ifs
      · exact measurable_const
      · exact measurable_const
      · exact Measurable.ite (measurableSet_le hg₀_meas measurable_const)
          measurable_const measurable_const
    · rw [← hK.integral_eq u v]
      exact setIntegral_congr_ae (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
        (hae_step.mono fun x hx _ ↦ (hx (v : ℝ)).symm)
  · rw [d1Dist_eq_integral_of_isCopulaMarkovKernel hC (isLinkageCopula_indep m)
      hKg (isCopulaMarkovKernel_indep m), ← setIntegral_two_mul_one_sub]
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ ∫ x, |(if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) -
          cdf unitUniformMeasure y| ∂(unitCubeMeasure m))
        (fun y : ℝ ↦ 2 * y * (1 - y)) (Set.Ioo (0 : ℝ) 1) := by
      intro y hy
      have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hpt : ∀ x,
          |(if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) -
            cdf unitUniformMeasure y| =
            (1 - 2 * y) *
              (if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) + y := by
        intro x; rw [cdf_unitUniformMeasure_of_mem_Icc hy_icc]
        refine (abs_sub_eq_linear_iff ((hKg.isUnitCdf x).mem_Icc y) hy).mpr ?_
        split_ifs <;> simp
      simp_rw [hpt]
      exact integral_linear_kernel hKg hy_icc
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr

/-! ### 3. Extremal $D_1$-Distance $\Delta_{D_1}$ over $\mathcal{C}_{m+1}^{\Pi_m}$ -/

/-- The supremum $D_1$-distance $\Delta_{D_1} = \sup\{D_1(A, \Pi_{m+1}) :
A \in \mathcal{C}_{m+1}^{\Pi_m}\}$ for dimension `d = m + 1`. -/
def supD1DistIndep (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
    d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) = r}

/-- Definitional unfolding of `supD1DistIndep`. -/
theorem supD1DistIndep_def (m : ℕ) :
    supD1DistIndep m =
      sSup {r : ℝ | ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
        d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) = r} := (rfl)

private lemma bddAbove_d1Dist_set (m : ℕ) :
    BddAbove {r : ℝ | ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) = r} :=
  ⟨1 / 3, by rintro r ⟨_, hC, rfl⟩; exact d1Dist_indep_le_one_third hC.isLinkageCopula⟩

/-- Universal $1 / 3$ upper bound on $\Delta_{D_1}$: `supD1DistIndep m ≤ 1 / 3`. -/
theorem supD1DistIndep_le_one_third (m : ℕ) : supD1DistIndep m ≤ 1 / 3 :=
  csSup_le ⟨0, MultivariateCopula.indep (m + 1), hasUniformSubmarginals_indep m, d1Dist_self _⟩
    (by rintro r ⟨_, hC, rfl⟩; exact d1Dist_indep_le_one_third _)

/-- Every copula `C` in $\mathcal{C}_{m+1}^{\Pi_m}$ satisfies
`d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) ≤ supD1DistIndep m`. -/
theorem d1Dist_indep_le_supD1DistIndep {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : HasUniformSubmarginals C) :
    d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) ≤ supD1DistIndep m :=
  le_csSup (bddAbove_d1Dist_set m) ⟨C, hC, rfl⟩

/-- Whenever there exists a completely dependent copula in $\mathcal{C}_{m+1}^{\Pi_m}$,
`supD1DistIndep m = 1 / 3`. -/
theorem supD1DistIndep_eq_one_third_of_exists {m : ℕ}
    (h : ∃ C : MultivariateCopula (m + 1),
      HasUniformSubmarginals C ∧ IsCompletelyDependent C) :
    supD1DistIndep m = 1 / 3 := by
  obtain ⟨C, hC_unif, hC_cd⟩ := h
  exact le_antisymm (supD1DistIndep_le_one_third m)
    (((d1Dist_indep_eq_one_third_iff hC_unif.isLinkageCopula).mpr hC_cd) ▸
      d1Dist_indep_le_supD1DistIndep hC_unif)

/-- Whenever there exists a completely dependent copula in $\mathcal{C}_{m+1}^{\Pi_m}$, the
supremum `supD1DistIndep m` is attained. -/
theorem exists_d1Dist_indep_eq_supD1DistIndep_of_exists {m : ℕ}
    (h : ∃ C : MultivariateCopula (m + 1),
      HasUniformSubmarginals C ∧ IsCompletelyDependent C) :
    ∃ (C : MultivariateCopula (m + 1)) (hC : HasUniformSubmarginals C),
      d1Dist hC.isLinkageCopula (isLinkageCopula_indep m) = supD1DistIndep m := by
  obtain ⟨C, hC_unif, hC_cd⟩ := h
  exact ⟨C, hC_unif, (supD1DistIndep_eq_one_third_of_exists ⟨C, hC_unif, hC_cd⟩).symm ▸
    (d1Dist_indep_eq_one_third_iff hC_unif.isLinkageCopula).mpr hC_cd⟩

end Papers.arxiv_2608_18286
