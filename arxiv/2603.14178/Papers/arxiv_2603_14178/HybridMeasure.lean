module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import «Papers».arxiv_2603_14178.HybridDomain

/-!
# Product Hybrid Measure, $L^2(\mathbb{T}, \mu)$ Splitting, and Mean-Value Decomposition

This module formalizes the product-measure decomposition on $\mathbb{T} \times \mathbb{T}$, the
Hilbert-space isometric splitting $L^2(\mathbb{T}, \mu) \simeq L^2(0, 1) \times \mathbb{R}^N$,
and the variance decomposition around the continuous mean $\bar v = \int_0^1 v(x)\,dx$ from
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- **Product-measure decomposition on $\mathbb{T} \times \mathbb{T}$**:
  - `Papers.«arxiv-2603.14178».integrable_prod_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».lintegral_prod_hybridMeasure`,
    `Papers.«arxiv-2603.14178».lintegral_prod_hybridMeasure_symm_zero_diag`,
    `Papers.«arxiv-2603.14178».integral_prod_hybridMeasure`,
    `Papers.«arxiv-2603.14178».integral_prod_hybridMeasure_symm_zero_diag`.
- **$L^2(\mathbb{T}, \mu)$ isometric splitting and phase reconstruction**:
  - `Papers.«arxiv-2603.14178».hybridCombine`, `Papers.«arxiv-2603.14178».memLp_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».memLp_hybridCombine_iff`, `Papers.«arxiv-2603.14178».hybridL2Cont`,
    `Papers.«arxiv-2603.14178».hybridL2Disc`, `Papers.«arxiv-2603.14178».hybridL2Equiv`,
    `Papers.«arxiv-2603.14178».norm_sq_hybridL2`, `Papers.«arxiv-2603.14178».inner_hybridL2`.
- **Unit-interval mean value, Jensen estimate, and variance decomposition**:
  - `Papers.«arxiv-2603.14178».integrableOn_Ioo_of_memLp_two`,
    `Papers.«arxiv-2603.14178».intervalMean`, `Papers.«arxiv-2603.14178».unitIntervalMean`,
    `Papers.«arxiv-2603.14178».unitIntervalConstLp`,
    `Papers.«arxiv-2603.14178».sq_integral_Ioo_le_integral_sq`,
    `Papers.«arxiv-2603.14178».abs_unitIntervalMean_sq_le_norm_sq`,
    `Papers.«arxiv-2603.14178».abs_unitIntervalMean_sq_le_hybridL2_norm_sq`,
    `Papers.«arxiv-2603.14178».integral_Ioo_abs_sub_sq_eq_mean_decomposition`,
    `Papers.«arxiv-2603.14178».integral_Ioo_abs_sub_sq_eq_unitIntervalMean`,
    `Papers.«arxiv-2603.14178».sum_fin_integral_Ioo_abs_sub_sq_eq`,
    `Papers.«arxiv-2603.14178».sum_hybridDiscreteNodes_integral_Ioo_abs_sub_sq_eq`,
    `Papers.«arxiv-2603.14178».sum_fin_integral_Ioo_abs_sub_sq_eq_unitIntervalMean`.

## Source correspondence

Formalizes the product-measure, $L^2(\mathbb{T}, \mu)$, and mean-decomposition results of Hafida
Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`):

- Section 2.1 (`u = (v, a_2, \dots, a_{N+1})`, lines 120–128): `hybridCombine`, `hybridL2Cont`,
  `hybridL2Disc`, `hybridL2Equiv`, `norm_sq_hybridL2`, `inner_hybridL2`.
- Section 2.2 (`\label{prop:decomposition}`, lines 220–246) and Section 3.3 (`\label{thm:weak-EL}`,
  lines 504–586): `lintegral_prod_hybridMeasure_symm_zero_diag`,
  `integral_prod_hybridMeasure_symm_zero_diag`.
- Section 2.2 (`\label{lem:mean-decomposition}`, `\eqref{eq:single-mean-decomposition}`,
  `\eqref{eq:sum-mean-decomposition}`, lines 282–318) and Section 3.2
  (`\label{thm:existence-uniqueness}`, lines 437–467): `intervalMean`, `unitIntervalMean`,
  `sq_integral_Ioo_le_integral_sq`, `abs_unitIntervalMean_sq_le_hybridL2_norm_sq`,
  `integral_Ioo_abs_sub_sq_eq_mean_decomposition`,
  `sum_hybridDiscreteNodes_integral_Ioo_abs_sub_sq_eq`.
-/

public section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Product measure decomposition on $\mathbb{T} \times \mathbb{T}$ -/

private lemma measurableEmbedding_prodMk_right (c : ℝ) :
    MeasurableEmbedding (fun x : ℝ ↦ (x, c)) := by
  have hcomp : (fun x : ℝ ↦ (x, c)) = Prod.swap ∘ Prod.mk c := rfl
  rw [hcomp]
  exact MeasurableEquiv.prodComm.measurableEmbedding.comp (measurableEmbedding_prodMk_left c)

private lemma isFiniteMeasure_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

private lemma prod_finset_sum_right {ι : Type*} (μ : Measure ℝ) [SFinite μ]
    (s : Finset ι) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h_fin : IsFiniteMeasure (∑ i ∈ s, ν i) := isFiniteMeasure_finset_sum s ν
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.prod_add, ih]

private lemma finset_sum_prod_left {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h_fin : IsFiniteMeasure (∑ i ∈ s, μ i) := isFiniteMeasure_finset_sum s μ
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]

private lemma prod_hybridMeasure_decomp (N : ℕ) :
    (hybridMeasure N).prod (hybridMeasure N) =
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) +
        ∑ k ∈ hybridDiscreteNodes N,
          Measure.map (fun x : ℝ ↦ (x, (k : ℝ)))
            ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) +
      ((∑ k ∈ hybridDiscreteNodes N,
          Measure.map (Prod.mk (k : ℝ))
            ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) +
        ∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N,
          Measure.dirac ((i : ℝ), (j : ℝ))) := by
  have hfinIoo : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  set μc : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  set μd : Measure ℝ := ∑ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ)
  have hμd_fin : IsFiniteMeasure μd := isFiniteMeasure_finset_sum _ _
  have hμ : hybridMeasure N = μc + μd := hybridMeasure_eq_restrict_Ioo_add_sum N
  rw [hμ, Measure.add_prod, Measure.prod_add, Measure.prod_add]
  congr 1
  · congr 1
    rw [prod_finset_sum_right]
    exact Finset.sum_congr rfl fun k _ ↦ Measure.prod_dirac (k : ℝ)
  · congr 1
    · rw [finset_sum_prod_left]
      exact Finset.sum_congr rfl fun k _ ↦ Measure.dirac_prod (k : ℝ)
    · rw [finset_sum_prod_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prod_finset_sum_right]
      exact Finset.sum_congr rfl fun j _ ↦ Measure.dirac_prod_dirac

private lemma integrable_finset_sum_measure_iff {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Finset ι} {μ : ι → Measure α} {f : α → E} :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, integrable_add_measure, ih, Finset.forall_mem_insert]

private lemma integral_finset_sum_measure {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h_head : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
      have h_tail : ∀ i ∈ s, Integrable f (μ i) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure h_head (integrable_finset_sum_measure_iff.mpr h_tail), ih h_tail]

/-- Exact characterization of integrability on $(\mathbb{R} \times \mathbb{R}, \mu \otimes \mu)$ in
terms of the continuous square $(0, 1) \times (0, 1)$ and the horizontal and vertical interface
fibers. -/
theorem integrable_prod_hybridMeasure_iff {N : ℕ} {F : ℝ × ℝ → ℝ} :
    Integrable F ((hybridMeasure N).prod (hybridMeasure N)) ↔
      Integrable F (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) ∧
        (∀ k ∈ hybridDiscreteNodes N, IntegrableOn (fun x ↦ F (x, (k : ℝ)))
          (Set.Ioo (0 : ℝ) 1) volume) ∧
        (∀ k ∈ hybridDiscreteNodes N, IntegrableOn (fun y ↦ F ((k : ℝ), y))
          (Set.Ioo (0 : ℝ) 1) volume) := by
  rw [prod_hybridMeasure_decomp, integrable_add_measure, integrable_add_measure,
    integrable_add_measure, integrable_finset_sum_measure_iff,
    integrable_finset_sum_measure_iff, integrable_finset_sum_measure_iff]
  have hdd : ∀ i ∈ hybridDiscreteNodes N,
      Integrable F (∑ j ∈ hybridDiscreteNodes N, Measure.dirac ((i : ℝ), (j : ℝ))) := fun _ _ ↦
    integrable_finset_sum_measure_iff.mpr fun _ _ ↦ integrable_dirac eNorm_lt_top
  have hcd : (∀ k ∈ hybridDiscreteNodes N,
        Integrable F (Measure.map (fun x : ℝ ↦ (x, (k : ℝ)))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) ↔
      ∀ k ∈ hybridDiscreteNodes N,
        IntegrableOn (fun x ↦ F (x, (k : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
    forall₂_congr fun k _ ↦ (measurableEmbedding_prodMk_right (k : ℝ)).integrable_map_iff
  have hdc : (∀ k ∈ hybridDiscreteNodes N,
        Integrable F (Measure.map (Prod.mk (k : ℝ))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) ↔
      ∀ k ∈ hybridDiscreteNodes N,
        IntegrableOn (fun y ↦ F ((k : ℝ), y)) (Set.Ioo (0 : ℝ) 1) volume :=
    forall₂_congr fun k _ ↦ (measurableEmbedding_prodMk_left (k : ℝ)).integrable_map_iff
  rw [hcd, hdc, and_iff_left hdd, and_assoc]

private lemma lintegral_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma memLp_finset_sum_dirac {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → ℝ) (p : ℝ≥0∞) (f : ℝ → E) :
    MemLp f p (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (memLp_dirac eNorm_lt_top).add_measure ih

/-- Four-part Tonelli decomposition of the lower Lebesgue integral over $\mu \otimes \mu$. -/
theorem lintegral_prod_hybridMeasure {N : ℕ} (F : ℝ × ℝ → ℝ≥0∞)
    (hF : AEMeasurable F (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) :
    ∫⁻ p, F p ∂((hybridMeasure N).prod (hybridMeasure N)) =
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) 1, F (x, y)) +
        (∑ k ∈ hybridDiscreteNodes N, ∫⁻ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ))) +
        (∑ k ∈ hybridDiscreteNodes N, ∫⁻ y in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), y)) +
        ∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ)) := by
  rw [prod_hybridMeasure_decomp, lintegral_add_measure, lintegral_add_measure,
    lintegral_add_measure, lintegral_prod F hF, lintegral_finset_sum_measure,
    lintegral_finset_sum_measure, lintegral_finset_sum_measure]
  have hcd : ∀ k ∈ hybridDiscreteNodes N,
      ∫⁻ p, F p ∂Measure.map (fun x : ℝ ↦ (x, (k : ℝ)))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ)) := fun k _ ↦
    (measurableEmbedding_prodMk_right (k : ℝ)).lintegral_map F
  have hdc : ∀ k ∈ hybridDiscreteNodes N,
      ∫⁻ p, F p ∂Measure.map (Prod.mk (k : ℝ))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
        ∫⁻ y in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), y) := fun k _ ↦
    (measurableEmbedding_prodMk_left (k : ℝ)).lintegral_map F
  have hdd : ∀ i ∈ hybridDiscreteNodes N,
      ∫⁻ p, F p ∂(∑ j ∈ hybridDiscreteNodes N, Measure.dirac ((i : ℝ), (j : ℝ))) =
        ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ)) := by
    intro i _
    rw [lintegral_finset_sum_measure]
    exact Finset.sum_congr rfl fun j _ ↦ lintegral_dirac ((i : ℝ), (j : ℝ)) F
  rw [Finset.sum_congr rfl hcd, Finset.sum_congr rfl hdc, Finset.sum_congr rfl hdd]
  ac_rfl

/-- Specialization of `lintegral_prod_hybridMeasure` under `AEMeasurable F (μ.prod μ)`. -/
theorem lintegral_prod_hybridMeasure_of_aemeasurable {N : ℕ} (F : ℝ × ℝ → ℝ≥0∞)
    (hF : AEMeasurable F ((hybridMeasure N).prod (hybridMeasure N))) :
    ∫⁻ p, F p ∂((hybridMeasure N).prod (hybridMeasure N)) =
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) 1, F (x, y)) +
        (∑ k ∈ hybridDiscreteNodes N, ∫⁻ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ))) +
        (∑ k ∈ hybridDiscreteNodes N, ∫⁻ y in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), y)) +
        ∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ)) := by
  refine lintegral_prod_hybridMeasure F (hF.mono_measure ?_)
  rw [prod_hybridMeasure_decomp]
  exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)

/-- Symmetric vanishing-diagonal specialization of `lintegral_prod_hybridMeasure`, combining the
two mixed interface sums and removing the discrete diagonal. -/
theorem lintegral_prod_hybridMeasure_symm_zero_diag {N : ℕ} (F : ℝ × ℝ → ℝ≥0∞)
    (hF : AEMeasurable F (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))))
    (hsymm : ∀ x y : ℝ, F (x, y) = F (y, x))
    (hdiag : ∀ x : ℝ, F (x, x) = 0) :
    ∫⁻ p, F p ∂((hybridMeasure N).prod (hybridMeasure N)) =
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) 1, F (x, y)) +
        2 * (∑ k ∈ hybridDiscreteNodes N, ∫⁻ x in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), x)) +
        ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
          F ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [lintegral_prod_hybridMeasure F hF]
  have hmix : (∑ k ∈ hybridDiscreteNodes N, ∫⁻ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ))) =
      ∑ k ∈ hybridDiscreteNodes N, ∫⁻ x in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1 with x
    exact hsymm x (k : ℝ)
  have hdd : (∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ))) =
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        F ((p.1 : ℝ), (p.2 : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    rw [hnot hp, hdiag]
  rw [hmix, hdd, two_mul, ← add_assoc]

/-- Four-part Fubini decomposition of the Bochner integral over $\mu \otimes \mu$. -/
theorem integral_prod_hybridMeasure {N : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((hybridMeasure N).prod (hybridMeasure N))) :
    ∫ p, F p ∂((hybridMeasure N).prod (hybridMeasure N)) =
      (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, F (x, y)) +
        (∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ))) +
        (∑ k ∈ hybridDiscreteNodes N, ∫ y in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), y)) +
        ∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ)) := by
  rcases integrable_prod_hybridMeasure_iff.mp hF with ⟨hcc, hcd, hdc⟩
  have hcd' : ∀ k ∈ hybridDiscreteNodes N,
      Integrable F (Measure.map (fun x : ℝ ↦ (x, (k : ℝ)))
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun k hk ↦ (measurableEmbedding_prodMk_right (k : ℝ)).integrable_map_iff.mpr (hcd k hk)
  have hdc' : ∀ k ∈ hybridDiscreteNodes N,
      Integrable F (Measure.map (Prod.mk (k : ℝ))
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun k hk ↦ (measurableEmbedding_prodMk_left (k : ℝ)).integrable_map_iff.mpr (hdc k hk)
  have hdd' : ∀ i ∈ hybridDiscreteNodes N,
      Integrable F (∑ j ∈ hybridDiscreteNodes N, Measure.dirac ((i : ℝ), (j : ℝ))) := fun _ _ ↦
    integrable_finset_sum_measure_iff.mpr fun _ _ ↦ integrable_dirac eNorm_lt_top
  rw [prod_hybridMeasure_decomp,
    integral_add_measure
      (hcc.add_measure (integrable_finset_sum_measure_iff.mpr hcd'))
      ((integrable_finset_sum_measure_iff.mpr hdc').add_measure
        (integrable_finset_sum_measure_iff.mpr hdd')),
    integral_add_measure hcc (integrable_finset_sum_measure_iff.mpr hcd'),
    integral_add_measure (integrable_finset_sum_measure_iff.mpr hdc')
      (integrable_finset_sum_measure_iff.mpr hdd'),
    integral_prod F hcc, integral_finset_sum_measure hcd',
    integral_finset_sum_measure hdc', integral_finset_sum_measure hdd']
  have hcd_eq : ∀ k ∈ hybridDiscreteNodes N,
      ∫ p, F p ∂Measure.map (fun x : ℝ ↦ (x, (k : ℝ)))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ)) := fun k _ ↦
    (measurableEmbedding_prodMk_right (k : ℝ)).integral_map F
  have hdc_eq : ∀ k ∈ hybridDiscreteNodes N,
      ∫ p, F p ∂Measure.map (Prod.mk (k : ℝ))
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
        ∫ y in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), y) := fun k _ ↦
    (measurableEmbedding_prodMk_left (k : ℝ)).integral_map F
  have hdd_eq : ∀ i ∈ hybridDiscreteNodes N,
      ∫ p, F p ∂(∑ j ∈ hybridDiscreteNodes N, Measure.dirac ((i : ℝ), (j : ℝ))) =
        ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ)) := by
    intro i _
    rw [integral_finset_sum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_dirac F ((i : ℝ), (j : ℝ))
  rw [Finset.sum_congr rfl hcd_eq, Finset.sum_congr rfl hdc_eq, Finset.sum_congr rfl hdd_eq]
  ring

/-- Symmetric vanishing-diagonal specialization of `integral_prod_hybridMeasure`: for kernels
satisfying $F(x, y) = F(y, x)$ and $F(x, x) = 0$, the mixed interface integrals double and the
discrete double sum restricts to off-diagonal pairs $i \ne j$. -/
theorem integral_prod_hybridMeasure_symm_zero_diag {N : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((hybridMeasure N).prod (hybridMeasure N)))
    (hsymm : ∀ x y : ℝ, F (x, y) = F (y, x))
    (hdiag : ∀ x : ℝ, F (x, x) = 0) :
    ∫ p, F p ∂((hybridMeasure N).prod (hybridMeasure N)) =
      (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, F (x, y)) +
        2 * (∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), x)) +
        ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
          F ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [integral_prod_hybridMeasure hF]
  have hmix : (∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1, F (x, (k : ℝ))) =
      ∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1, F ((k : ℝ), x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1 with x
    exact hsymm x (k : ℝ)
  have hdd : (∑ i ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N, F ((i : ℝ), (j : ℝ))) =
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        F ((p.1 : ℝ), (p.2 : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    rw [hnot hp, hdiag]
  rw [hmix, hdd]
  ring

/-! ### 2. Phase reconstruction `hybridCombine` and isometric splitting of $L^2(\mathbb{T}, \mu)$ -/

/-- Pointwise reconstruction of a function $u : \mathbb{R} \to \mathbb{R}$ from its continuous
profile $v : \mathbb{R} \to \mathbb{R}$ outside $\{2, \dots, N + 1\}$ and its discrete nodal values
$a : \mathrm{Fin}\,N \to \mathbb{R}$ at $(i : \mathbb{N}) + 2$. -/
noncomputable def hybridCombine (N : ℕ) (v : ℝ → ℝ) (a : Fin N → ℝ) : ℝ → ℝ :=
  Function.extend (hybridNode (N := N)) a v

theorem hybridCombine_def (N : ℕ) (v : ℝ → ℝ) (a : Fin N → ℝ) :
    hybridCombine N v a = Function.extend (hybridNode (N := N)) a v := by rfl

theorem hybridCombine_hybridNode (N : ℕ) (v : ℝ → ℝ) (a : Fin N → ℝ) (i : Fin N) :
    hybridCombine N v a (hybridNode i) = a i :=
  (hybridNode_injective N).extend_apply a v i

@[simp, grind =]
theorem hybridCombine_natCast_add_two (N : ℕ) (v : ℝ → ℝ) (a : Fin N → ℝ) (i : Fin N) :
    hybridCombine N v a (((i : ℕ) : ℝ) + 2) = a i := by
  rw [← hybridNode_def]
  exact hybridCombine_hybridNode N v a i

/-- Nodal evaluation of `hybridCombine N v a` at $k \in \{2, \dots, N + 1\}$. -/
theorem hybridCombine_of_mem_hybridDiscreteNodes {N k : ℕ} (v : ℝ → ℝ) (a : Fin N → ℝ)
    (hk : k ∈ hybridDiscreteNodes N) :
    hybridCombine N v a (k : ℝ) =
      a ⟨k - 2, by have hk' := mem_hybridDiscreteNodes.mp hk; omega⟩ := by
  have hk' := mem_hybridDiscreteNodes.mp hk
  let i : Fin N := ⟨k - 2, by omega⟩
  have hnode : (k : ℝ) = hybridNode i := by
    simp only [hybridNode_apply, i]
    exact_mod_cast (by omega : k = k - 2 + 2)
  rw [hnode, hybridCombine_hybridNode]

theorem hybridCombine_of_notMem_hybridDiscretePhase {N : ℕ} (v : ℝ → ℝ) (a : Fin N → ℝ)
    {x : ℝ} (hx : x ∉ hybridDiscretePhase N) :
    hybridCombine N v a x = v x := by
  rw [hybridCombine_def]
  refine Function.extend_apply' a v x ?_
  rwa [← mem_hybridDiscretePhase_iff_fin]

@[simp]
theorem hybridCombine_of_mem_Icc {N : ℕ} (v : ℝ → ℝ) (a : Fin N → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hybridCombine N v a x = v x :=
  hybridCombine_of_notMem_hybridDiscretePhase v a (notMem_hybridDiscretePhase_of_mem_Icc hx)

@[simp]
theorem hybridCombine_of_mem_Ioo {N : ℕ} (v : ℝ → ℝ) (a : Fin N → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    hybridCombine N v a x = v x :=
  hybridCombine_of_mem_Icc v a (Set.Ioo_subset_Icc_self hx)

/-- `hybridCombine N v a` agrees with `v` almost everywhere on $(0, 1)$. -/
theorem hybridCombine_ae_eq_restrict_Ioo (N : ℕ) (v : ℝ → ℝ) (a : Fin N → ℝ) :
    hybridCombine N v a =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hybridCombine_of_mem_Ioo v a hx

@[simp]
theorem hybridCombine_zero (N : ℕ) : hybridCombine N 0 0 = 0 := by
  ext x
  by_cases hx : x ∈ hybridDiscretePhase N
  · rcases mem_hybridDiscretePhase_iff_fin.mp hx with ⟨i, rfl⟩; simp
  · simp [hybridCombine_of_notMem_hybridDiscretePhase _ _ hx]

@[simp]
theorem hybridCombine_add (N : ℕ) (v₁ v₂ : ℝ → ℝ) (a₁ a₂ : Fin N → ℝ) :
    hybridCombine N (v₁ + v₂) (a₁ + a₂) = hybridCombine N v₁ a₁ + hybridCombine N v₂ a₂ := by
  ext x
  by_cases hx : x ∈ hybridDiscretePhase N
  · rcases mem_hybridDiscretePhase_iff_fin.mp hx with ⟨i, rfl⟩; simp
  · simp [hybridCombine_of_notMem_hybridDiscretePhase _ _ hx]

@[simp]
theorem hybridCombine_sub (N : ℕ) (v₁ v₂ : ℝ → ℝ) (a₁ a₂ : Fin N → ℝ) :
    hybridCombine N (v₁ - v₂) (a₁ - a₂) = hybridCombine N v₁ a₁ - hybridCombine N v₂ a₂ := by
  ext x
  by_cases hx : x ∈ hybridDiscretePhase N
  · rcases mem_hybridDiscretePhase_iff_fin.mp hx with ⟨i, rfl⟩; simp
  · simp [hybridCombine_of_notMem_hybridDiscretePhase _ _ hx]

@[simp]
theorem hybridCombine_smul (N : ℕ) (c : ℝ) (v : ℝ → ℝ) (a : Fin N → ℝ) :
    hybridCombine N (c • v) (c • a) = c • hybridCombine N v a := by
  ext x
  by_cases hx : x ∈ hybridDiscretePhase N
  · rcases mem_hybridDiscretePhase_iff_fin.mp hx with ⟨i, rfl⟩; simp
  · simp [hybridCombine_of_notMem_hybridDiscretePhase _ _ hx]

/-- Reconstructing a function from its own restriction and nodal values recovers it $\mu$-almost
everywhere. -/
theorem hybridCombine_self_ae_eq (N : ℕ) (u : ℝ → ℝ) :
    hybridCombine N u (fun i : Fin N ↦ u (hybridNode i)) =ᵐ[hybridMeasure N] u :=
  ae_eq_hybridMeasure_iff.mpr
    ⟨hybridCombine_ae_eq_restrict_Ioo N u _, fun i ↦ hybridCombine_hybridNode N u _ i⟩

/-- Membership in $L^p(\mathbb{T}, \mu)$ depends only on membership of the restriction to $(0, 1)$
in $L^p(0, 1)$. -/
@[simp, grind =]
theorem memLp_hybridMeasure_iff {N : ℕ} {p : ℝ≥0∞} {u : ℝ → ℝ} :
    MemLp u p (hybridMeasure N) ↔
      MemLp u p ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum, memLp_add_measure]
  exact and_iff_left (memLp_finset_sum_dirac _ _ p u)

/-- `hybridCombine N v a` belongs to $L^p(0, 1)$ if and only if $v \in L^p(0, 1)$. -/
@[simp, grind =]
theorem memLp_hybridCombine_restrict_Ioo_iff {N : ℕ} {p : ℝ≥0∞} {v : ℝ → ℝ} {a : Fin N → ℝ} :
    MemLp (hybridCombine N v a) p ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ↔
      MemLp v p ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_congr_ae (hybridCombine_ae_eq_restrict_Ioo N v a)

/-- `hybridCombine N v a` belongs to $L^p(\mathbb{T}, \mu)$ if and only if $v \in L^p(0, 1)$. -/
@[grind =]
theorem memLp_hybridCombine_iff {N : ℕ} {p : ℝ≥0∞} {v : ℝ → ℝ} {a : Fin N → ℝ} :
    MemLp (hybridCombine N v a) p (hybridMeasure N) ↔
      MemLp v p ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [memLp_hybridMeasure_iff, memLp_hybridCombine_restrict_Ioo_iff]

/-- Continuous-phase restriction from $L^2(\mathbb{T}, \mu)$ to $L^2(0, 1)$. -/
noncomputable def hybridL2Cont (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_hybridMeasure_iff.mp (Lp.memLp u)).toLp (u : ℝ → ℝ)

theorem hybridL2Cont_def (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    hybridL2Cont N u = (memLp_hybridMeasure_iff.mp (Lp.memLp u)).toLp (u : ℝ → ℝ) := by rfl

theorem hybridL2Cont_coeFn (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    (hybridL2Cont N u : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      (u : ℝ → ℝ) :=
  MemLp.coeFn_toLp (memLp_hybridMeasure_iff.mp (Lp.memLp u))

/-- Discrete-phase evaluation map from $L^2(\mathbb{T}, \mu)$ to the Euclidean space
$\mathbb{R}^N$. Because every discrete node carries positive $\mu$-mass $1$, nodal evaluation is
independent of the representative in $L^2(\mathbb{T}, \mu)$. -/
noncomputable def hybridL2Disc (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ (u : ℝ → ℝ) (hybridNode i)

theorem hybridL2Disc_def (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    hybridL2Disc N u = WithLp.toLp 2 fun i : Fin N ↦ (u : ℝ → ℝ) (hybridNode i) := by rfl

@[simp, grind =]
theorem hybridL2Disc_apply (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) (i : Fin N) :
    hybridL2Disc N u i = (u : ℝ → ℝ) (((i : ℕ) : ℝ) + 2) := by
  rw [hybridL2Disc_def, WithLp.ofLp_toLp, hybridNode_def]

theorem hybridL2Disc_apply_hybridNode (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) (i : Fin N) :
    hybridL2Disc N u i = (u : ℝ → ℝ) (hybridNode i) := by rfl

private lemma inner_hybridL2_phases (N : ℕ) (u w : Lp ℝ 2 (hybridMeasure N)) :
    ⟪u, w⟫_ℝ = ⟪hybridL2Cont N u, hybridL2Cont N w⟫_ℝ + ⟪hybridL2Disc N u, hybridL2Disc N w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, PiLp.inner_apply]
  have huw_int : Integrable (fun x : ℝ ↦ ⟪(u : ℝ → ℝ) x, (w : ℝ → ℝ) x⟫_ℝ) (hybridMeasure N) := by
    refine ((Lp.memLp u).integrable_mul (Lp.memLp w)).congr ?_
    filter_upwards with x; simp [mul_comm]
  rw [integral_hybridMeasure_fin (integrable_hybridMeasure_iff.mp huw_int)]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hybridL2Cont_coeFn N u, hybridL2Cont_coeFn N w] with x hux hwx
    rw [hux, hwx]

/-- Canonical Hilbert-space linear isometric equivalence
$L^2(\mathbb{T}, \mu) \simeq_{\ell^2} L^2(0, 1) \times \mathbb{R}^N$ identifying $u$ with its
continuous restriction $v = u|_{(0, 1)}$ and discrete nodal vector $a_i = u(i + 2)$. -/
noncomputable def hybridL2Equiv (N : ℕ) :
    Lp ℝ 2 (hybridMeasure N) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ×
        EuclideanSpace ℝ (Fin N)) where
  toFun u := WithLp.toLp 2 (hybridL2Cont N u, hybridL2Disc N u)
  invFun p :=
    (memLp_hybridCombine_iff.mpr (Lp.memLp p.fst)).toLp
      (hybridCombine N (p.fst : ℝ → ℝ) p.snd.ofLp)
  map_add' u w := by
    rcases ae_eq_hybridMeasure_iff.mp (Lp.coeFn_add u w) with ⟨h_cont, h_disc⟩
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · rw [Lp.ext_iff]
      refine (hybridL2Cont_coeFn N (u + w)).trans (h_cont.trans ?_)
      exact (Filter.EventuallyEq.add (hybridL2Cont_coeFn N u).symm
        (hybridL2Cont_coeFn N w).symm).trans (Lp.coeFn_add _ _).symm
    · ext i; exact h_disc i
  map_smul' c u := by
    rcases ae_eq_hybridMeasure_iff.mp (Lp.coeFn_smul c u) with ⟨h_cont, h_disc⟩
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · rw [Lp.ext_iff]
      refine (hybridL2Cont_coeFn N (c • u)).trans (h_cont.trans ?_)
      exact ((hybridL2Cont_coeFn N u).symm.const_smul c).trans (Lp.coeFn_smul c _).symm
    · ext i; exact h_disc i
  left_inv u := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp (memLp_hybridCombine_iff.mpr (Lp.memLp _))).trans ?_
    exact ae_eq_hybridMeasure_iff.mpr
      ⟨(hybridCombine_ae_eq_restrict_Ioo N _ _).trans (hybridL2Cont_coeFn N u),
        fun i ↦ hybridCombine_hybridNode N _ _ i⟩
  right_inv p := by
    have hmem : MemLp (hybridCombine N (p.fst : ℝ → ℝ) p.snd.ofLp) 2 (hybridMeasure N) :=
      memLp_hybridCombine_iff.mpr (Lp.memLp p.fst)
    rcases ae_eq_hybridMeasure_iff.mp (MemLp.coeFn_toLp hmem) with ⟨hu_cont, hu_disc⟩
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · rw [Lp.ext_iff]
      exact (hybridL2Cont_coeFn N (hmem.toLp _)).trans
        (hu_cont.trans (hybridCombine_ae_eq_restrict_Ioo N _ _))
    · ext i; exact (hu_disc i).trans (hybridCombine_hybridNode N _ _ i)
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      inner_hybridL2_phases]; rfl

@[simp]
theorem hybridL2Equiv_fst (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    (hybridL2Equiv N u).fst = hybridL2Cont N u := by rfl

@[simp]
theorem hybridL2Equiv_snd (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    (hybridL2Equiv N u).snd = hybridL2Disc N u := by rfl

/-- Almost-everywhere characterization of the inverse `(hybridL2Equiv N).symm` via
`hybridCombine`. -/
theorem hybridL2Equiv_symm_coeFn (N : ℕ)
    (p : WithLp 2 (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ×
      EuclideanSpace ℝ (Fin N))) :
    ((hybridL2Equiv N).symm p : ℝ → ℝ) =ᵐ[hybridMeasure N]
      hybridCombine N (p.fst : ℝ → ℝ) p.snd.ofLp :=
  MemLp.coeFn_toLp (memLp_hybridCombine_iff.mpr (Lp.memLp p.fst))

@[simp]
theorem hybridL2Equiv_symm_natCast_add_two (N : ℕ)
    (p : WithLp 2 (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ×
      EuclideanSpace ℝ (Fin N))) (i : Fin N) :
    ((hybridL2Equiv N).symm p : ℝ → ℝ) (((i : ℕ) : ℝ) + 2) = p.snd i := by
  have h := (ae_eq_hybridMeasure_iff.mp (hybridL2Equiv_symm_coeFn N p)).2 i
  simpa [hybridNode_def] using h

/-- Squared $L^2(\mathbb{T}, \mu)$ norm decomposition into continuous $L^2(0, 1)$ norm squared and
discrete $\ell^2$ sum of squares. -/
theorem norm_sq_hybridL2 (N : ℕ) (u : Lp ℝ 2 (hybridMeasure N)) :
    ‖u‖ ^ 2 = ‖(hybridL2Equiv N u).fst‖ ^ 2 + ∑ i : Fin N, |(hybridL2Equiv N u).snd i| ^ 2 := by
  rw [← (hybridL2Equiv N).norm_map u, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
  congr 1

/-- Inner product decomposition on $L^2(\mathbb{T}, \mu)$ into continuous and discrete inner
products. -/
theorem inner_hybridL2 (N : ℕ) (u w : Lp ℝ 2 (hybridMeasure N)) :
    ⟪u, w⟫_ℝ =
      ⟪(hybridL2Equiv N u).fst, (hybridL2Equiv N w).fst⟫_ℝ +
        ∑ i : Fin N, (hybridL2Equiv N u).snd i * (hybridL2Equiv N w).snd i := by
  rw [inner_hybridL2_phases, PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-! ### 3. Mean value on $(0, 1)$, Jensen's inequality, and variance decomposition -/

private lemma volume_real_Ioo_zero_one :
    (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) = 1 := by
  simp [Measure.real, Real.volume_Ioo]

/-- Every square-integrable function on $(0, 1)$ is integrable on $(0, 1)$. -/
theorem integrableOn_Ioo_of_memLp_two {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn v (Set.Ioo (0 : ℝ) 1) volume := by
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact hv.integrable one_le_two

/-- Mean value $\bar v = \int_0^1 v(x)\,dx$ of a real-valued function on $(0, 1)$. -/
noncomputable def intervalMean (v : ℝ → ℝ) : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, v x

theorem intervalMean_def (v : ℝ → ℝ) : intervalMean v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

private lemma volume_restrict_Icc_eq_Ioo :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

theorem intervalMean_eq_Icc (v : ℝ → ℝ) : intervalMean v = ∫ x in Set.Icc (0 : ℝ) 1, v x := by
  rw [intervalMean_def, volume_restrict_Icc_eq_Ioo]

theorem intervalMean_eq_intervalIntegral (v : ℝ → ℝ) :
    intervalMean v = ∫ x in (0 : ℝ)..1, v x := by
  rw [intervalMean_eq_Icc, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

@[simp]
theorem intervalMean_const (c : ℝ) : intervalMean (fun _ ↦ c) = c := by
  rw [intervalMean_def, setIntegral_const, volume_real_Ioo_zero_one, one_smul]

theorem intervalMean_congr_ae {v₁ v₂ : ℝ → ℝ}
    (h : v₁ =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] v₂) :
    intervalMean v₁ = intervalMean v₂ :=
  integral_congr_ae h

/-- Mean value $\bar v = \int_0^1 v(x)\,dx$ of an element $v \in L^2(0, 1)$. -/
noncomputable def unitIntervalMean
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, v x

theorem unitIntervalMean_def
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    unitIntervalMean v = ∫ x in Set.Ioo (0 : ℝ) 1, v x := by rfl

theorem unitIntervalMean_eq_intervalMean
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    unitIntervalMean v = intervalMean v := by rfl

@[simp]
theorem unitIntervalMean_toLp {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    unitIntervalMean (hv.toLp v) = intervalMean v :=
  integral_congr_ae (MemLp.coeFn_toLp hv)

/-- Constant function $x \mapsto c$ viewed as an element of $L^2(0, 1)$. -/
noncomputable def unitIntervalConstLp (c : ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  (memLp_const c).toLp (fun _ ↦ c)

theorem unitIntervalConstLp_coeFn (c : ℝ) :
    (unitIntervalConstLp c : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun _ ↦ c := by
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact MemLp.coeFn_toLp (memLp_const c)

@[simp]
theorem unitIntervalMean_constLp (c : ℝ) : unitIntervalMean (unitIntervalConstLp c) = c := by
  rw [unitIntervalMean_def, integral_congr_ae (unitIntervalConstLp_coeFn c),
    ← intervalMean_def, intervalMean_const]

private lemma norm_sq_unitIntervalL2
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖v‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, |(v : ℝ → ℝ) x| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [sq_abs]; simp [sq]

/-- Squared $L^2(0, 1)$ distance from $v$ to a constant profile $c$. -/
theorem norm_sq_sub_unitIntervalConstLp
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    ‖v - unitIntervalConstLp c‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, |(v : ℝ → ℝ) x - c| ^ 2 := by
  rw [norm_sq_unitIntervalL2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v (unitIntervalConstLp c), unitIntervalConstLp_coeFn c] with x hx hc
  rw [hx, Pi.sub_apply, hc]

/-- Single-node algebraic variance decomposition around the mean $\bar v = \int_0^1 v(x)\,dx$:
for every $v \in L^2(0, 1)$ and $c \in \mathbb{R}$,
$\int_0^1 |c - v(x)|^2\,dx = |c - \bar v|^2 + \int_0^1 |v(x) - \bar v|^2\,dx$. -/
theorem integral_Ioo_abs_sub_sq_eq_mean_decomposition {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |c - v x| ^ 2 =
      |c - ∫ x in Set.Ioo (0 : ℝ) 1, v x| ^ 2 +
        ∫ x in Set.Ioo (0 : ℝ) 1, |v x - ∫ y in Set.Ioo (0 : ℝ) 1, v y| ^ 2 := by
  set m : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, v x
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hv_int : Integrable v ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    hv.integrable one_le_two
  have hv_sub_sq : Integrable (fun x ↦ (v x - m) ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    (hv.sub (memLp_const m)).integrable_sq
  have hconst_int : Integrable (fun _ : ℝ ↦ (c - m) ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := integrable_const _
  have hsum_int : Integrable (fun x ↦ (c - m) ^ 2 + (v x - m) ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := hconst_int.add hv_sub_sq
  have hcross_int : Integrable (fun x ↦ 2 * (c - m) * (m - v x))
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((integrable_const m).sub hv_int).const_mul (2 * (c - m))
  have h_expand : (fun x : ℝ ↦ |c - v x| ^ 2) =
      fun x ↦ ((c - m) ^ 2 + (v x - m) ^ 2) + 2 * (c - m) * (m - v x) := by
    ext x; rw [sq_abs]; ring
  have h_rhs_abs : (fun x : ℝ ↦ |v x - m| ^ 2) = fun x : ℝ ↦ (v x - m) ^ 2 := by
    ext x; exact sq_abs _
  rw [h_expand, h_rhs_abs, sq_abs,
    integral_add hsum_int hcross_int,
    integral_add hconst_int hv_sub_sq,
    setIntegral_const, volume_real_Ioo_zero_one, one_smul,
    integral_const_mul, integral_sub (integrable_const m) hv_int,
    setIntegral_const, volume_real_Ioo_zero_one, one_smul]
  have hm_zero : m - ∫ x in Set.Ioo (0 : ℝ) 1, v x = 0 := sub_self m
  rw [hm_zero, mul_zero, add_zero]

/-- `intervalMean` spelling of `integral_Ioo_abs_sub_sq_eq_mean_decomposition`. -/
theorem integral_Ioo_abs_sub_sq_eq_intervalMean {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |c - v x| ^ 2 =
      |c - intervalMean v| ^ 2 + ∫ x in Set.Ioo (0 : ℝ) 1, |v x - intervalMean v| ^ 2 :=
  integral_Ioo_abs_sub_sq_eq_mean_decomposition hv c

/-- `Lp`-norm spelling of the single-node mean decomposition on $L^2(0, 1)$. -/
theorem integral_Ioo_abs_sub_sq_eq_unitIntervalMean
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |c - (v : ℝ → ℝ) x| ^ 2 =
      |c - unitIntervalMean v| ^ 2 + ‖v - unitIntervalConstLp (unitIntervalMean v)‖ ^ 2 := by
  rw [norm_sq_sub_unitIntervalConstLp, unitIntervalMean_def]
  exact integral_Ioo_abs_sub_sq_eq_mean_decomposition (Lp.memLp v) c

/-- Jensen / Cauchy–Schwarz inequality on $(0, 1)$: for every $v \in L^2(0, 1)$,
$\bigl(\int_0^1 v(x)\,dx\bigr)^2 \le \int_0^1 v(x)^2\,dx$. -/
theorem sq_integral_Ioo_le_integral_sq {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    (∫ x in Set.Ioo (0 : ℝ) 1, v x) ^ 2 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (v x) ^ 2 := by
  have h0 := integral_Ioo_abs_sub_sq_eq_mean_decomposition hv 0
  have h_lhs : (∫ x in Set.Ioo (0 : ℝ) 1, |(0 : ℝ) - v x| ^ 2) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (v x) ^ 2 := by
    congr 1 with x; rw [zero_sub, abs_neg, sq_abs]
  have h_nonneg : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
      |v x - ∫ y in Set.Ioo (0 : ℝ) 1, v y| ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [h_lhs, zero_sub, abs_neg, sq_abs] at h0
  linarith

/-- For every $v \in L^2(0, 1)$, $|\bar v|^2 \le \|v\|_{L^2(0, 1)}^2$. -/
theorem abs_unitIntervalMean_sq_le_norm_sq
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    |unitIntervalMean v| ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [sq_abs, unitIntervalMean_def, norm_sq_unitIntervalL2]
  refine (sq_integral_Ioo_le_integral_sq (Lp.memLp v)).trans_eq ?_
  congr 1 with x
  exact (sq_abs _).symm

/-- For every $u \in L^2(\mathbb{T}, \mu)$ with continuous phase $v$, one has
$|\bar v|^2 \le \|u\|_{L^2(\mathbb{T}, \mu)}^2$. -/
theorem abs_unitIntervalMean_sq_le_hybridL2_norm_sq {N : ℕ}
    (u : Lp ℝ 2 (hybridMeasure N)) :
    |unitIntervalMean (hybridL2Equiv N u).fst| ^ 2 ≤ ‖u‖ ^ 2 := by
  refine (abs_unitIntervalMean_sq_le_norm_sq (hybridL2Equiv N u).fst).trans ?_
  rw [norm_sq_hybridL2]
  have hsum : 0 ≤ ∑ i : Fin N, |(hybridL2Equiv N u).snd i| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Summed mean-value variance decomposition indexed over `Fin N`:
$\sum_{i=0}^{N-1} \int_0^1 |a_i - v(x)|^2\,dx = \sum_{i=0}^{N-1} |a_i - \bar v|^2 +
N \int_0^1 |v(x) - \bar v|^2\,dx$. -/
theorem sum_fin_integral_Ioo_abs_sub_sq_eq {N : ℕ} {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (a : Fin N → ℝ) :
    ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |a i - v x| ^ 2 =
      (∑ i : Fin N, |a i - intervalMean v| ^ 2) +
        (N : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1, |v x - intervalMean v| ^ 2 := by
  have hterm : ∀ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |a i - v x| ^ 2 =
      |a i - intervalMean v| ^ 2 + ∫ x in Set.Ioo (0 : ℝ) 1, |v x - intervalMean v| ^ 2 :=
    fun i ↦ integral_Ioo_abs_sub_sq_eq_intervalMean hv (a i)
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Summed mean-value variance decomposition indexed over $\{2, \dots, N + 1\}$:
$\sum_{k=2}^{N+1} \int_0^1 |a_k - v(x)|^2\,dx = \sum_{k=2}^{N+1} |a_k - \bar v|^2 +
N \int_0^1 |v(x) - \bar v|^2\,dx$. -/
theorem sum_hybridDiscreteNodes_integral_Ioo_abs_sub_sq_eq {N : ℕ} {v : ℝ → ℝ}
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (a : ℕ → ℝ) :
    ∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1, |a k - v x| ^ 2 =
      (∑ k ∈ hybridDiscreteNodes N, |a k - intervalMean v| ^ 2) +
        (N : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1, |v x - intervalMean v| ^ 2 := by
  have hterm : ∀ k ∈ hybridDiscreteNodes N,
      ∫ x in Set.Ioo (0 : ℝ) 1, |a k - v x| ^ 2 =
        |a k - intervalMean v| ^ 2 + ∫ x in Set.Ioo (0 : ℝ) 1, |v x - intervalMean v| ^ 2 :=
    fun k _ ↦ integral_Ioo_abs_sub_sq_eq_intervalMean hv (a k)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    card_hybridDiscreteNodes, nsmul_eq_mul]

/-- `Lp` and `EuclideanSpace` form of the summed mean-value variance decomposition. -/
theorem sum_fin_integral_Ioo_abs_sub_sq_eq_unitIntervalMean {N : ℕ}
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (a : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |a i - (v : ℝ → ℝ) x| ^ 2 =
      (∑ i : Fin N, |a i - unitIntervalMean v| ^ 2) +
        (N : ℝ) * ‖v - unitIntervalConstLp (unitIntervalMean v)‖ ^ 2 := by
  rw [norm_sq_sub_unitIntervalConstLp, unitIntervalMean_eq_intervalMean]
  exact sum_fin_integral_Ioo_abs_sub_sq_eq (Lp.memLp v) a

end Papers.arxiv_2603_14178
