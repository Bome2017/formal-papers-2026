module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, "One-parameter Filled Function Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2603.29338, https://arxiv.org/abs/2603.29338. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_29338.CriticalityF2
public import Papers.arxiv_2603_29338.ExistenceF3

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# OMFFM Algorithmic Components and Joint Non-Convex Witness

This module formalizes the mathematical properties of the algorithmic building blocks in
Subsection 3.1 (`\label{sec_alg}`, `\label{alg1}`, lines 1060–1182) and Section 4.1
(`\label{subsec_impl_omffm}`, lines 1192–1301) of Bikram Adhikary and Md Abu Talhamainuddin Ansary,
*"One-parameter Filled Function Method for Non-convex Multi-objective Optimization Problems"*
(`arXiv:2603.29338`, `3rd_paper_OMAS.tex`), together with a concrete non-convex bi-objective
intended-domain witness exercising all standing assumptions and main filled-function theorems
simultaneously:

- **Non-dominated front extraction**: `extractParetoFront` modeling extraction of `PF` from `WPF`
  and `PFF` from `WPFF` (Steps 3(j)–3(k) of Algorithm 1), with subset, idempotence, nonemptiness,
  and finite external stability (`exists_dominating_mem_extractParetoFront_finset`).
- **Geometric parameter schedule**: `geomParam` ($\mu_k = \hat{\mu}^k \mu_{\mathrm{ini}}$) with
  positivity, strict monotonicity, and finite termination (`exists_geomParam_lt`, Step 3(i)).
- **Descent-enforcement step**: `exists_step2d_exponent` proving existence of an exponent
  $l \in \mathbb{N}$ in Step 3(e) (`\label{step_2d}`) ensuring both
  $\|\nabla \mathcal{F}_{j, y^\dagger, \mu_l}(y_{\mathrm{cur}})\| \ge \kappa$ and
  $\langle y_{\mathrm{cur}} - y^\dagger, \nabla \mathcal{F}_{j, y^\dagger, \mu_l}(y_{\mathrm{cur}})
  \rangle < 0$ across all components whenever $\mathcal{Q}_2 = \emptyset$ and
  $0 < \kappa < 2 \|y_{\mathrm{cur}} - y^\dagger\|$.
- **Adaptive lower bound update**: `adaptiveMuLower` (Section 4.1, lines 1247–1252) with exact
  positivity and cap preservation bounds.
- **Joint non-convex witness**: `nonconvex_biobjective_omffm_witness` on a polynomial non-convex
  bi-objective problem over $[-1, 3]$ with two disjoint local Pareto fronts, jointly inhabiting
  Assumptions 1 and 2, front separation, first-order necessity, condition (F1), uniform condition
  (F2) on `dominatedBasin`, and repaired condition (F3) at a strictly efficient non-ideal point.

## Main declarations

- `extractParetoFront`, `extractParetoFront_def`, `mem_extractParetoFront_iff`,
  `extractParetoFront_subset`, `extractParetoFront_idempotent`,
  `exists_dominating_mem_extractParetoFront_finset`, `extractParetoFront_finset_nonempty`.
- `geomParam`, `geomParam_def`, `geomParam_zero`, `geomParam_succ`, `geomParam_pos`,
  `geomParam_strictAnti`, `exists_geomParam_lt`.
- `exists_step2d_exponent`.
- `adaptiveMuLower`, `adaptiveMuLower_def`, `le_adaptiveMuLower`, `adaptiveMuLower_pos`,
  `adaptiveMuLower_lt_cap`.
- `nonconvexWitnessObj`, `nonconvex_biobjective_omffm_witness`.

## Source correspondence

Anchored to `3rd_paper_OMAS.tex`, Subsection 3.1 (`\label{sec_alg}`,
`\label{alg1}`, lines 1060–1182) and Section 4.1 (`\label{subsec_impl_omffm}`, lines 1192–1301):

- Steps 1(c), 1(e), 3(i) (geometric decay & outer loop termination): `geomParam`,
  `exists_geomParam_lt`.
- Step 3(e) (`\label{step_2d}`, gradient norm and radial descent enforcement):
  `exists_step2d_exponent`.
- Steps 3(j)–3(k) (non-dominated front extraction from `WPF`/`WPFF`): `extractParetoFront`,
  `extractParetoFront_idempotent`, `exists_dominating_mem_extractParetoFront_finset`.
- Section 4.1, lines 1247–1252 (adaptive lower bound update for $\mu_L$): `adaptiveMuLower`,
  `le_adaptiveMuLower`, `adaptiveMuLower_lt_cap`.
-/

public section

namespace Papers.arxiv_2603_29338

open Filter Function Multiobjective Topology
open scoped RealInnerProductSpace

/-! ### Non-dominated front extraction (`PF` from `WPF`, `PFF` from `WPFF`) -/

section FrontExtraction

/-- Extraction of all non-dominated (Pareto-efficient) objective vectors from a set
`S : Set (Fin m → ℝ)`. -/
def extractParetoFront {m : ℕ} (S : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {v ∈ S | IsEfficient S id v}

/-- Definitional equality for `extractParetoFront`. -/
theorem extractParetoFront_def {m : ℕ} (S : Set (Fin m → ℝ)) :
    extractParetoFront S = {v ∈ S | IsEfficient S id v} := by
  rfl

/-- Membership characterization for `extractParetoFront`. -/
@[simp, grind =]
theorem mem_extractParetoFront_iff {m : ℕ} {S : Set (Fin m → ℝ)} {v : Fin m → ℝ} :
    v ∈ extractParetoFront S ↔ v ∈ S ∧ IsEfficient S id v := by
  rfl

/-- Extracted non-dominated vectors form a subset of the archive `S`. -/
theorem extractParetoFront_subset {m : ℕ} (S : Set (Fin m → ℝ)) :
    extractParetoFront S ⊆ S := by
  exact fun _ hv ↦ hv.1

/-- Extracting non-dominated vectors is idempotent on every archive `S`. -/
theorem extractParetoFront_idempotent {m : ℕ} (S : Set (Fin m → ℝ)) :
    extractParetoFront (extractParetoFront S) = extractParetoFront S := by
  ext v
  constructor
  · intro hv
    exact (mem_extractParetoFront_iff.mp hv).1
  · intro hv
    obtain ⟨hvS, hvEff⟩ := mem_extractParetoFront_iff.mp hv
    refine mem_extractParetoFront_iff.mpr ⟨hv, ?_⟩
    exact hvEff.of_subset (extractParetoFront_subset S) hv

/-- Finite external stability: every vector `v` in a finite archive `S : Finset (Fin m → ℝ)` is
coordinatewise bounded below by some vector `u ∈ extractParetoFront (S : Set (Fin m → ℝ))`. -/
theorem exists_dominating_mem_extractParetoFront_finset {m : ℕ} (S : Finset (Fin m → ℝ))
    {v : Fin m → ℝ} (hv : v ∈ S) :
    ∃ u ∈ extractParetoFront (S : Set (Fin m → ℝ)), u ≤ v := by
  classical
  let sub : Finset (Fin m → ℝ) := S.filter fun u ↦ u ≤ v
  have hsub_ne : sub.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩
  obtain ⟨u, hu_sub, hu_min⟩ := sub.exists_min_image (fun x ↦ ∑ j : Fin m, x j) hsub_ne
  obtain ⟨huS, huv⟩ := Finset.mem_filter.mp hu_sub
  refine ⟨u, mem_extractParetoFront_iff.mpr ⟨huS, ?_⟩, huv⟩
  refine isEfficient_iff_eq_of_le.mpr ⟨huS, fun w hw hwu ↦ ?_⟩
  have hw_sub : w ∈ sub := Finset.mem_filter.mpr ⟨hw, hwu.trans huv⟩
  have hsum_le : ∑ j : Fin m, u j ≤ ∑ j : Fin m, w j := hu_min w hw_sub
  have hsum_ge : ∑ j : Fin m, w j ≤ ∑ j : Fin m, u j := Finset.sum_le_sum fun j _ ↦ hwu j
  have hsum_eq : ∑ j : Fin m, (u j - w j) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiff_zero : ∀ j ∈ (Finset.univ : Finset (Fin m)), u j - w j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hwu j)).mp hsum_eq
  funext j
  exact (sub_eq_zero.mp (hdiff_zero j (Finset.mem_univ j))).symm

/-- Every nonempty finite archive admits at least one extracted non-dominated vector. -/
theorem extractParetoFront_finset_nonempty {m : ℕ} {S : Finset (Fin m → ℝ)} (hS : S.Nonempty) :
    (extractParetoFront (S : Set (Fin m → ℝ))).Nonempty := by
  obtain ⟨v, hv⟩ := hS
  obtain ⟨u, hu, _⟩ := exists_dominating_mem_extractParetoFront_finset S hv
  exact ⟨u, hu⟩

end FrontExtraction

/-! ### Geometric parameter schedule and descent enforcement -/

section ParameterSchedule

/-- Geometric parameter schedule `μ_k = μHat^k * μInit` after `k` reduction steps. -/
def geomParam (μInit μHat : ℝ) (k : ℕ) : ℝ :=
  μHat ^ k * μInit

/-- Definitional equality for `geomParam`. -/
theorem geomParam_def (μInit μHat : ℝ) (k : ℕ) :
    geomParam μInit μHat k = μHat ^ k * μInit := by
  rfl

/-- At step `0`, `geomParam μInit μHat 0 = μInit`. -/
@[simp]
theorem geomParam_zero (μInit μHat : ℝ) : geomParam μInit μHat 0 = μInit := by
  simp [geomParam_def]

/-- Recurrence `geomParam μInit μHat (k + 1) = μHat * geomParam μInit μHat k`. -/
theorem geomParam_succ (μInit μHat : ℝ) (k : ℕ) :
    geomParam μInit μHat (k + 1) = μHat * geomParam μInit μHat k := by
  simp [geomParam_def, pow_succ', mul_assoc]

/-- Positivity of `geomParam` for positive initial parameter and decay factor. -/
theorem geomParam_pos {μInit μHat : ℝ} (hInit : 0 < μInit) (hHat : 0 < μHat) (k : ℕ) :
    0 < geomParam μInit μHat k := by
  rw [geomParam_def]
  exact mul_pos (pow_pos hHat k) hInit

/-- Strict antitone decay of `geomParam` when `0 < μInit` and `0 < μHat < 1`. -/
theorem geomParam_strictAnti {μInit μHat : ℝ} (hInit : 0 < μInit) (hHat0 : 0 < μHat)
    (hHat1 : μHat < 1) : StrictAnti (geomParam μInit μHat) := by
  intro a b hab
  simp only [geomParam_def]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hHat0 hHat1 hab) hInit

/-- Finite termination of the outer geometric reduction loop: for `0 < μHat < 1` and any positive
threshold `μL > 0`, there exists `N : ℕ` with `geomParam μInit μHat N < μL`. -/
theorem exists_geomParam_lt {μInit μHat μL : ℝ} (hHat0 : 0 < μHat)
    (hHat1 : μHat < 1) (hμL : 0 < μL) :
    ∃ N : ℕ, geomParam μInit μHat N < μL := by
  have htend : Tendsto (fun k : ℕ ↦ μHat ^ k * μInit) atTop (𝓝 (0 * μInit)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hHat0.le hHat1).mul_const μInit
  rw [zero_mul] at htend
  have hev : ∀ᶠ k : ℕ in atTop, μHat ^ k * μInit < μL :=
    htend.eventually (gt_mem_nhds hμL)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨N, by simpa [geomParam_def] using hN⟩

/-- Descent-enforcement guarantee: at any point `yCur ≠ yStar` where every objective component is
differentiable and `idxLtPos Φ yStar yCur (yCur - yStar) = ∅`, for any `0 < μ`, `0 < μHat < 1`,
and `κ < 2 * ‖yCur - yStar‖`, there exists an exponent `l : ℕ` such that `μ_l = μHat^l * μ`
enforces both `κ ≤ ‖∇ F_{j, yStar, μ_l}(yCur)‖` and
`⟪yCur - yStar, ∇ F_{j, yStar, μ_l}(yCur)⟫ < 0` simultaneously for all `j : Fin m`. -/
theorem exists_step2d_exponent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yCur : E} {μ μHat κ : ℝ}
    (hne : yCur ≠ yStar) (hdiff : ∀ j, DifferentiableAt ℝ (fun z ↦ Φ z j) yCur)
    (hQ2 : idxLtPos Φ yStar yCur (yCur - yStar) = ∅) (hμ : 0 < μ) (hHat0 : 0 < μHat)
    (hHat1 : μHat < 1) (hκ : κ < 2 * ‖yCur - yStar‖) :
    ∃ l : ℕ, ∀ j,
      κ ≤ ‖gradient (fun z ↦ filledFunc Φ yStar (geomParam μ μHat l) z j) yCur‖ ∧
      ⟪yCur - yStar, gradient (fun z ↦ filledFunc Φ yStar (geomParam μ μHat l) z j) yCur⟫ < 0 := by
  set s : E := yCur - yStar
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs_inner_pos : 0 < ⟪s, s⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hs_norm_pos
  have hμL_zero : muLower Φ yStar yCur s = 0 := muLower_eq_zero_of_eq_empty hQ2
  have hμU_pos : 0 < muUpper Φ yStar yCur s := muUpper_pos hs_inner_pos
  let B : ℝ := ∑ j : Fin m, (Φ yCur j - Φ yStar j) ^ 2 * ‖gradient (fun z ↦ Φ z j) yCur‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)
  let thresh : ℝ := min (muUpper Φ yStar yCur s) ((2 * ‖s‖ - κ) / (3 * B + 1))
  have hthresh_pos : 0 < thresh :=
    lt_min hμU_pos (div_pos (sub_pos.mpr hκ) (by linarith))
  obtain ⟨l, hl⟩ := exists_geomParam_lt (μInit := μ) hHat0 hHat1 hthresh_pos
  let μl : ℝ := geomParam μ μHat l
  have hμl_pos : 0 < μl := geomParam_pos hμ hHat0 l
  have hμl_lt_U : μl < muUpper Φ yStar yCur s := lt_of_lt_of_le hl (min_le_left _ _)
  have hμl_lt_B : μl < (2 * ‖s‖ - κ) / (3 * B + 1) := lt_of_lt_of_le hl (min_le_right _ _)
  have hdesc : ∀ j, ⟪s, gradient (fun z ↦ filledFunc Φ yStar μl z j) yCur⟫ < 0 :=
    filledFunc_descent_of_mem_admissible_interval hs_inner_pos hdiff
      ⟨by rw [hμL_zero]; exact hμl_pos, hμl_lt_U⟩
  refine ⟨l, fun j ↦ ⟨?_, hdesc j⟩⟩
  rcases lt_trichotomy (Φ yCur j) (Φ yStar j) with hlt | heq | hgt
  · have hgrad_le : ⟪s, gradient (fun z ↦ Φ z j) yCur⟫ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hjQ2 : j ∈ idxLtPos Φ yStar yCur s := mem_idxLtPos_iff.mpr ⟨hlt, hpos⟩
      rw [hQ2] at hjQ2
      exact Finset.notMem_empty j hjQ2
    have hcoeff_pos : 0 < -(2 / μl) * (Φ yCur j - Φ yStar j) :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos two_pos hμl_pos)) (sub_neg.mpr hlt)
    have hinner_le : ⟪s, gradient (fun z ↦ filledFunc Φ yStar μl z j) yCur⟫ ≤ -2 * ‖s‖ ^ 2 := by
      rw [inner_gradient_filledFunc_component (hdiff j),
        filledTransformDeriv_of_neg μl (sub_neg.mpr hlt), real_inner_self_eq_norm_sq]
      nlinarith
    have hcs := abs_real_inner_le_norm s (gradient (fun z ↦ filledFunc Φ yStar μl z j) yCur)
    have habs : 2 * ‖s‖ ^ 2 ≤ |⟪s, gradient (fun z ↦ filledFunc Φ yStar μl z j) yCur⟫| := by
      rw [abs_of_neg (hdesc j)]
      linarith
    have hnorm_ge : 2 * ‖s‖ ≤ ‖gradient (fun z ↦ filledFunc Φ yStar μl z j) yCur‖ := by
      nlinarith [habs.trans hcs]
    linarith
  · rw [gradient_filledFunc_of_eq (hdiff j) heq, norm_smul, Real.norm_eq_abs]
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith
  · rw [gradient_filledFunc_of_gt (hdiff j) hgt]
    have hbase : ‖(-2 : ℝ) • s‖ = 2 * ‖s‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
    have hterm_le : ‖(-3 * μl * (Φ yCur j - Φ yStar j) ^ 2) • gradient (fun z ↦ Φ z j) yCur‖ ≤
        3 * μl * B := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |-3 * μl * (Φ yCur j - Φ yStar j) ^ 2| =
          3 * μl * (Φ yCur j - Φ yStar j) ^ 2 := by
        rw [show -3 * μl * (Φ yCur j - Φ yStar j) ^ 2 = -(3 * μl * (Φ yCur j - Φ yStar j) ^ 2) by
          ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs, mul_assoc]
      have hjB : (Φ yCur j - Φ yStar j) ^ 2 * ‖gradient (fun z ↦ Φ z j) yCur‖ ≤ B :=
        Finset.single_le_sum
          (f := fun i : Fin m ↦ (Φ yCur i - Φ yStar i) ^ 2 * ‖gradient (fun z ↦ Φ z i) yCur‖)
          (fun i _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left hjB (by positivity)
    have hμB : 3 * μl * B < 2 * ‖s‖ - κ := by
      have h1 : μl * (3 * B + 1) < 2 * ‖s‖ - κ := (lt_div_iff₀ (by linarith)).mp hμl_lt_B
      nlinarith
    have htri := norm_add_le
      (((-2 : ℝ) • s) + (-3 * μl * (Φ yCur j - Φ yStar j) ^ 2) • gradient (fun z ↦ Φ z j) yCur)
      (-((-3 * μl * (Φ yCur j - Φ yStar j) ^ 2) • gradient (fun z ↦ Φ z j) yCur))
    rw [add_neg_cancel_right, hbase, norm_neg] at htri
    linarith

/-- Adaptive lower bound update for `μ_L` with safety tolerance `tol` and upper cap `μCap`. -/
noncomputable def adaptiveMuLower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) (μCap tol : ℝ) : ℝ := by
  classical
  exact
    let raw := if (idxLtPos Φ yStar yBar s).Nonempty then muLower Φ yStar yBar s + tol else tol
    if raw < μCap then raw else tol

/-- Definitional equality for `adaptiveMuLower`. -/
theorem adaptiveMuLower_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) (μCap tol : ℝ) :
    adaptiveMuLower Φ yStar yBar s μCap tol = by
      classical
      exact
        let raw := if (idxLtPos Φ yStar yBar s).Nonempty then muLower Φ yStar yBar s + tol else tol
        if raw < μCap then raw else tol := by
  rfl

/-- `adaptiveMuLower` is always bounded below by `tol`. -/
theorem le_adaptiveMuLower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) (μCap tol : ℝ) :
    tol ≤ adaptiveMuLower Φ yStar yBar s μCap tol := by
  classical
  rw [adaptiveMuLower_def]
  dsimp only
  split_ifs with h1 h2
  · linarith [muLower_nonneg Φ yStar yBar s]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- Positivity of `adaptiveMuLower` whenever `0 < tol`. -/
theorem adaptiveMuLower_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) (μCap : ℝ) {tol : ℝ}
    (htol : 0 < tol) : 0 < adaptiveMuLower Φ yStar yBar s μCap tol :=
  lt_of_lt_of_le htol (le_adaptiveMuLower Φ yStar yBar s μCap tol)

/-- `adaptiveMuLower` remains strictly below `μCap` whenever `tol < μCap`. -/
theorem adaptiveMuLower_lt_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) {μCap tol : ℝ}
    (htol : tol < μCap) : adaptiveMuLower Φ yStar yBar s μCap tol < μCap := by
  classical
  rw [adaptiveMuLower_def]
  dsimp only
  split_ifs with h1 h2
  · exact h2
  · exact htol
  · exact htol

end ParameterSchedule

/-! ### Joint non-convex bi-objective intended-domain witness -/

section JointWitness

/-- Polynomial non-convex bi-objective map on `ℝ`:
`Φ(y) = (9 y^4 - 16 y^3 + 6 y^2, (y - 11/10)^2 - 121/100)`, with two disjoint local weak Pareto
fronts `[0, 1/3)` and `[1, 11/10]` inside `Ω = [-1, 3]`. -/
noncomputable def nonconvexWitnessObj (y : ℝ) : Fin 2 → ℝ :=
  ![9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2, (y - 11 / 10) ^ 2 - 121 / 100]

/-- Definitional equality for `nonconvexWitnessObj`. -/
theorem nonconvexWitnessObj_def (y : ℝ) :
    nonconvexWitnessObj y =
      ![9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2, (y - 11 / 10) ^ 2 - 121 / 100] := by
  rfl

private lemma witness_hasDerivAt_zero (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ nonconvexWitnessObj z 0) (36 * y ^ 3 - 48 * y ^ 2 + 12 * y) y := by
  have hfun : (fun z : ℝ ↦ nonconvexWitnessObj z 0) =
      fun z : ℝ ↦ 9 * z ^ 4 - 16 * z ^ 3 + 6 * z ^ 2 := by
    ext z; simp [nonconvexWitnessObj_def]
  rw [hfun]
  have h4 := (hasDerivAt_pow 4 y).const_mul (9 : ℝ)
  have h3 := (hasDerivAt_pow 3 y).const_mul (16 : ℝ)
  have h2 := (hasDerivAt_pow 2 y).const_mul (6 : ℝ)
  convert (h4.sub h3).add h2 using 1
  ring

private lemma witness_hasDerivAt_one (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ nonconvexWitnessObj z 1) (2 * (y - 11 / 10)) y := by
  have hfun : (fun z : ℝ ↦ nonconvexWitnessObj z 1) =
      fun z : ℝ ↦ (z - 11 / 10) ^ 2 - 121 / 100 := by
    ext z; simp [nonconvexWitnessObj_def]
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℝ ↦ (z - 11 / 10) ^ 2) (2 * (y - 11 / 10)) y := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 2 (y - 11 / 10)).comp y ((hasDerivAt_id y).sub_const (11 / 10 : ℝ))
  exact h1.sub_const (121 / 100 : ℝ)

private lemma witness_not_locWeak_of_neg_deriv {Ω : Set ℝ} {y : ℝ}
    (hy_right : ∃ δ > 0, Set.Ioo y (y + δ) ⊆ Ω)
    (h0 : deriv (fun z ↦ nonconvexWitnessObj z 0) y < 0)
    (h1 : deriv (fun z ↦ nonconvexWitnessObj z 1) y < 0) :
    ¬ IsLocallyWeaklyEfficient Ω nonconvexWitnessObj y := by
  intro hloc
  obtain ⟨_, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  obtain ⟨δ, hδ, hsub⟩ := hy_right
  have htend0 := (witness_hasDerivAt_zero y).tendsto_slope_zero_right
  have htend1 := (witness_hasDerivAt_one y).tendsto_slope_zero_right
  rw [← (witness_hasDerivAt_zero y).deriv] at htend0
  rw [← (witness_hasDerivAt_one y).deriv] at htend1
  have hev0 : ∀ᶠ t : ℝ in 𝓝[>] 0, nonconvexWitnessObj (y + t) 0 < nonconvexWitnessObj y 0 := by
    filter_upwards [htend0.eventually (gt_mem_nhds h0), self_mem_nhdsWithin] with t ht htpos
    have hpos : 0 < t := htpos
    simp only [smul_eq_mul] at ht
    have hmul : t * (t⁻¹ * (nonconvexWitnessObj (y + t) 0 - nonconvexWitnessObj y 0)) < 0 :=
      mul_neg_of_pos_of_neg hpos ht
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, nonconvexWitnessObj (y + t) 1 < nonconvexWitnessObj y 1 := by
    filter_upwards [htend1.eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with t ht htpos
    have hpos : 0 < t := htpos
    simp only [smul_eq_mul] at ht
    have hmul : t * (t⁻¹ * (nonconvexWitnessObj (y + t) 1 - nonconvexWitnessObj y 1)) < 0 :=
      mul_neg_of_pos_of_neg hpos ht
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min r δ :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hr hδ))
  obtain ⟨t, ht0, ht1, ht_small, ht_pos⟩ :=
    (hev0.and (hev1.and (hsmall.and self_mem_nhdsWithin))).exists
  have ht_pos' : 0 < t := ht_pos
  have hyt_mem : y + t ∈ Ω ∩ Metric.ball y r := by
    refine ⟨hsub ⟨by linarith, by linarith [min_le_right r δ]⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, show y + t - y = t by ring, abs_of_pos ht_pos']
    exact lt_of_lt_of_le ht_small (min_le_left r δ)
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 (y + t) hyt_mem
  fin_cases j
  · exact not_lt_of_ge hj ht0
  · exact not_lt_of_ge hj ht1

private lemma witness_not_locWeak_of_pos_deriv {Ω : Set ℝ} {y : ℝ}
    (hy_left : ∃ δ > 0, Set.Ioo (y - δ) y ⊆ Ω)
    (h0 : 0 < deriv (fun z ↦ nonconvexWitnessObj z 0) y)
    (h1 : 0 < deriv (fun z ↦ nonconvexWitnessObj z 1) y) :
    ¬ IsLocallyWeaklyEfficient Ω nonconvexWitnessObj y := by
  intro hloc
  obtain ⟨_, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  obtain ⟨δ, hδ, hsub⟩ := hy_left
  have htend0 := (witness_hasDerivAt_zero y).tendsto_slope_zero_left
  have htend1 := (witness_hasDerivAt_one y).tendsto_slope_zero_left
  rw [← (witness_hasDerivAt_zero y).deriv] at htend0
  rw [← (witness_hasDerivAt_one y).deriv] at htend1
  have hev0 : ∀ᶠ t : ℝ in 𝓝[<] 0, nonconvexWitnessObj (y + t) 0 < nonconvexWitnessObj y 0 := by
    filter_upwards [htend0.eventually (lt_mem_nhds h0), self_mem_nhdsWithin] with t ht htneg
    have hneg : t < 0 := htneg
    simp only [smul_eq_mul] at ht
    have hmul : t * (t⁻¹ * (nonconvexWitnessObj (y + t) 0 - nonconvexWitnessObj y 0)) < 0 :=
      mul_neg_of_neg_of_pos hneg ht
    rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul
    linarith
  have hev1 : ∀ᶠ t : ℝ in 𝓝[<] 0, nonconvexWitnessObj (y + t) 1 < nonconvexWitnessObj y 1 := by
    filter_upwards [htend1.eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with t ht htneg
    have hneg : t < 0 := htneg
    simp only [smul_eq_mul] at ht
    have hmul : t * (t⁻¹ * (nonconvexWitnessObj (y + t) 1 - nonconvexWitnessObj y 1)) < 0 :=
      mul_neg_of_neg_of_pos hneg ht
    rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul
    linarith
  have hsmall : ∀ᶠ t : ℝ in 𝓝[<] 0, -min r δ < t :=
    nhdsWithin_le_nhds (lt_mem_nhds (neg_lt_zero.mpr (lt_min hr hδ)))
  obtain ⟨t, ht0, ht1, ht_small, ht_neg⟩ :=
    (hev0.and (hev1.and (hsmall.and self_mem_nhdsWithin))).exists
  have ht_neg' : t < 0 := ht_neg
  have hyt_mem : y + t ∈ Ω ∩ Metric.ball y r := by
    refine ⟨hsub ⟨by linarith [min_le_right r δ], by linarith⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, show y + t - y = t by ring, abs_of_neg ht_neg']
    linarith [min_le_left r δ]
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 (y + t) hyt_mem
  fin_cases j
  · exact not_lt_of_ge hj ht0
  · exact not_lt_of_ge hj ht1

private lemma witness_phi0_strictMono_Icc_zero_third :
    StrictMonoOn (fun z : ℝ ↦ nonconvexWitnessObj z 0) (Set.Icc 0 (1 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3)) ?_ ?_
  · exact (fun z _ ↦ (witness_hasDerivAt_zero z).continuousAt.continuousWithinAt)
  · intro z hz
    rw [interior_Icc] at hz
    rw [(witness_hasDerivAt_zero z).deriv]
    have hfac : 36 * z ^ 3 - 48 * z ^ 2 + 12 * z = 12 * z * (3 * z - 1) * (z - 1) := by ring
    rw [hfac]
    have h1 : 0 < 12 * z := by linarith [hz.1]
    have h2 : 3 * z - 1 < 0 := by linarith [hz.2]
    have h3 : z - 1 < 0 := by linarith [hz.2]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3

private lemma witness_phi0_strictMono_Ici_one :
    StrictMonoOn (fun z : ℝ ↦ nonconvexWitnessObj z 0) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · exact (fun z _ ↦ (witness_hasDerivAt_zero z).continuousAt.continuousWithinAt)
  · intro z hz
    rw [interior_Ici, Set.mem_Ioi] at hz
    rw [(witness_hasDerivAt_zero z).deriv]
    have hfac : 36 * z ^ 3 - 48 * z ^ 2 + 12 * z = 12 * z * (3 * z - 1) * (z - 1) := by ring
    rw [hfac]
    have h1 : 0 < 12 * z := by linarith [hz]
    have h2 : 0 < 3 * z - 1 := by linarith [hz]
    have h3 : 0 < z - 1 := by linarith [hz]
    exact mul_pos (mul_pos h1 h2) h3

private lemma witness_phi0_ge_neg_one (y : ℝ) : -1 ≤ nonconvexWitnessObj y 0 := by
  simp only [nonconvexWitnessObj_def, Matrix.cons_val_zero]
  have h : 9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2 + 1 = (y - 1) ^ 2 * (9 * y ^ 2 + 2 * y + 1) := by
    ring
  have hq : 0 ≤ 9 * y ^ 2 + 2 * y + 1 := by
    have : 9 * y ^ 2 + 2 * y + 1 = (3 * y + 1 / 3) ^ 2 + 8 / 9 := by ring
    nlinarith [sq_nonneg (3 * y + 1 / 3)]
  nlinarith [sq_nonneg (y - 1)]

/-- Concrete non-convex bi-objective intended-domain witness on `Ω = [-1, 3]` with two disjoint
local weak Pareto fronts `P 0 = [0, 1/3)` and `P 1 = [1, 11/10]` and front separation `τ = 1/4`:
all standing assumptions hold jointly, first-order necessity holds at `0`, condition (F1) holds at
`0`, uniform condition (F2) holds on `dominatedBasin Ω Φ 0`, and repaired condition (F3) produces a
local weak efficient solution of `filledFunc Φ 0 μ` near the non-ideal strictly locally efficient
point `1 ∈ P 1 ∩ strictImproveRegion Ω Φ 0`. -/
theorem nonconvex_biobjective_omffm_witness :
    let Ω : Set ℝ := Set.Icc (-1 : ℝ) 3
    let Φ : ℝ → Fin 2 → ℝ := nonconvexWitnessObj
    let P : Fin 2 → Set ℝ := ![Set.Ico 0 (1 / 3), Set.Icc 1 (11 / 10)]
    IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
    (∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j)) ∧
    HasFiniteLocalWeakParetoFronts Ω Φ 2 P ∧
    GlobalEfficientInInterior Ω Φ ∧
    IsFrontSeparation Φ P (1 / 4) ∧
    (0 : ℝ) ∈ P 0 ∧ (1 : ℝ) ∈ P 1 ∩ strictImproveRegion Ω Φ 0 ∧
    ¬ IsIdealSolution Ω Φ 1 ∧
    (∃ η ∈ nonnegOrthant 2, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) 0 = 0) ∧
    (∀ μ > 0, IsLocallyWeaklyEfficient Ω (fun y j ↦ -filledFunc Φ 0 μ y j) 0) ∧
    (∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀, ∀ yBar ∈ dominatedBasin Ω Φ 0,
      ¬ IsInteriorCriticalPoint Ω (filledFunc Φ 0 μ) yBar) ∧
    (∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      Metric.ball (1 : ℝ) ε ⊆ Ω ∧
      (∀ y ∈ Metric.ball (1 : ℝ) ε, ∀ j, Φ y j < Φ 0 j - 1 / 4) ∧
      ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
        ∃ y' ∈ Metric.ball (1 : ℝ) ε,
          IsLocallyWeaklyEfficient Ω (filledFunc Φ 0 μ) y' ∧
          ∀ j, Φ y' j < Φ 0 j - 1 / 4) := by
  intro Ω Φ P
  have hΩ_comp : IsCompact Ω := isCompact_Icc
  have hΩ_conn : IsConnected Ω := isConnected_Icc (by norm_num)
  have hΩ_int_eq : interior Ω = Set.Ioo (-1 : ℝ) 3 := interior_Icc
  have hΩ_int_ne : (interior Ω).Nonempty := ⟨0, by rw [hΩ_int_eq]; norm_num⟩
  have hcd : ∀ j : Fin 2, ContDiff ℝ 1 (fun y : ℝ ↦ Φ y j) := fun j ↦ by
    fin_cases j
    · change ContDiff ℝ 1 (fun y : ℝ ↦ Φ y 0)
      have hfun : (fun y : ℝ ↦ Φ y 0) = fun y : ℝ ↦ 9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2 := by
        ext y; simp [Φ, nonconvexWitnessObj_def]
      rw [hfun]
      exact (((contDiff_const.mul (contDiff_id.pow 4)).sub
        (contDiff_const.mul (contDiff_id.pow 3))).add
        (contDiff_const.mul (contDiff_id.pow 2))).of_le le_top
    · change ContDiff ℝ 1 (fun y : ℝ ↦ Φ y 1)
      have hfun : (fun y : ℝ ↦ Φ y 1) = fun y : ℝ ↦ (y - 11 / 10) ^ 2 - 121 / 100 := by
        ext y; simp [Φ, nonconvexWitnessObj_def]
      rw [hfun]
      exact (((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).of_le le_top
  have h0_loc : IsLocallyWeaklyEfficient Ω Φ 0 := by
    refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
      ⟨by norm_num [Ω], 1 / 4, by norm_num,
        isWeaklyEfficient_iff_exists_le.mpr ⟨⟨by norm_num [Ω], Metric.mem_ball_self (by norm_num)⟩,
          fun y hy ↦ ⟨0, ?_⟩⟩⟩
    have hyb : |y| < 1 / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy.2
    have hlo : -(1 / 4 : ℝ) < y := (abs_lt.mp hyb).1
    have hhi : y < 1 / 4 := (abs_lt.mp hyb).2
    simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_zero]
    have hfac : 9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2 = y ^ 2 * (9 * y ^ 2 - 16 * y + 6) := by ring
    have hpos : 0 < 9 * y ^ 2 - 16 * y + 6 := by nlinarith [sq_nonneg y]
    nlinarith [sq_nonneg y]
  have hP0_loc : ∀ y ∈ Set.Ico (0 : ℝ) (1 / 3), IsLocallyWeaklyEfficient Ω Φ y := by
    intro y ⟨hy0, hy3⟩
    by_cases h0 : y = 0
    · subst h0; exact h0_loc
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
      let r : ℝ := min y (1 / 3 - y)
      have hr : 0 < r := lt_min hy_pos (by linarith)
      refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
        ⟨⟨by linarith, by linarith⟩, r, hr, isWeaklyEfficient_iff_exists_le.mpr
          ⟨⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr⟩, fun z hz ↦ ?_⟩⟩
      have hzb : |z - y| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz.2
      have hz_lo : 0 < z := by linarith [(abs_lt.mp hzb).1, min_le_left y (1 / 3 - y)]
      have hz_hi : z < 1 / 3 := by linarith [(abs_lt.mp hzb).2, min_le_right y (1 / 3 - y)]
      by_cases hzy : y ≤ z
      · exact ⟨0, (witness_phi0_strictMono_Icc_zero_third.monotoneOn ⟨hy0, hy3.le⟩
          ⟨hz_lo.le, hz_hi.le⟩ hzy)⟩
      · push Not at hzy
        refine ⟨1, ?_⟩
        simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
  have h1_strict : IsStrictlyLocallyEfficient Ω Φ 1 := by
    refine isStrictlyLocallyEfficient_iff.mpr ⟨by norm_num [Ω], 1 / 4, by norm_num,
      fun y hy hne ↦ ⟨0, ?_⟩⟩
    simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_zero]
    have hfac : 9 * y ^ 4 - 16 * y ^ 3 + 6 * y ^ 2 - (9 * 1 ^ 4 - 16 * 1 ^ 3 + 6 * 1 ^ 2) =
        (y - 1) ^ 2 * (9 * y ^ 2 + 2 * y + 1) := by ring
    have hq : 0 < 9 * y ^ 2 + 2 * y + 1 := by
      have : 9 * y ^ 2 + 2 * y + 1 = (3 * y + 1 / 3) ^ 2 + 8 / 9 := by ring
      nlinarith [sq_nonneg (3 * y + 1 / 3)]
    have hsq : 0 < (y - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hP1_eff : ∀ y ∈ Set.Icc (1 : ℝ) (11 / 10), IsEfficient Ω Φ y := by
    intro y ⟨hy1, hy11⟩
    refine isEfficient_iff_eq_of_le.mpr ⟨⟨by linarith, by linarith⟩, fun z hz hle ↦ ?_⟩
    have h0le : Φ z 0 ≤ Φ y 0 := hle 0
    have h1le : Φ z 1 ≤ Φ y 1 := hle 1
    by_cases hz1 : z < 1
    · exfalso
      simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1le
      nlinarith
    · push Not at hz1
      by_cases hzy : z < y
      · exfalso
        simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1le
        nlinarith
      · push Not at hzy
        by_cases hgt : y < z
        · exfalso
          exact not_lt_of_ge h0le (witness_phi0_strictMono_Ici_one hy1 hz1 hgt)
        · have heq : z = y := le_antisymm (not_lt.mp hgt) hzy
          subst heq; rfl
  have hFronts : HasFiniteLocalWeakParetoFronts Ω Φ 2 P := by
    refine hasFiniteLocalWeakParetoFronts_iff.mpr ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k
      · intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1]
      · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.1, hy2.2]
      · exact (hij rfl).elim
    · ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_fin_two, P, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · intro hloc
        have hyΩ := hloc.mem
        by_cases hlt0 : y < 0
        · exfalso
          refine witness_not_locWeak_of_neg_deriv (Ω := Ω) (y := y) ⟨-y, by linarith, fun z hz ↦
            ⟨by linarith [hz.1, hyΩ.1], by linarith [hz.2]⟩⟩ ?_ ?_ hloc
          · rw [(witness_hasDerivAt_zero y).deriv]
            have hfac : 36 * y ^ 3 - 48 * y ^ 2 + 12 * y = 12 * y * (3 * y - 1) * (y - 1) := by
              ring
            rw [hfac]
            exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
              (by linarith)
          · rw [(witness_hasDerivAt_one y).deriv]; linarith
        · push Not at hlt0
          by_cases hlt3 : y < 1 / 3
          · exact Or.inl ⟨hlt0, hlt3⟩
          · push Not at hlt3
            by_cases hlt1 : y < 1
            · exfalso
              by_cases heq3 : y = 1 / 3
              · subst heq3
                obtain ⟨_, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
                let t : ℝ := min (r / 2) (1 / 6)
                have ht : 0 < t := lt_min (half_pos hr) (by norm_num)
                have hmem : (1 / 3 : ℝ) + t ∈ Ω ∩ Metric.ball (1 / 3 : ℝ) r := by
                  refine ⟨⟨by linarith, by linarith [min_le_right (r / 2) (1 / 6 : ℝ)]⟩, ?_⟩
                  rw [Metric.mem_ball, Real.dist_eq, show (1 / 3 : ℝ) + t - 1 / 3 = t by ring,
                    abs_of_pos ht]
                  linarith [min_le_left (r / 2) (1 / 6 : ℝ)]
                obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 (1 / 3 + t) hmem
                have ht_hi : t ≤ 1 / 6 := min_le_right _ _
                fin_cases j
                · change Φ (1 / 3) 0 ≤ Φ (1 / 3 + t) 0 at hj
                  simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_zero] at hj
                  have hdiff : 9 * (1 / 3 + t) ^ 4 - 16 * (1 / 3 + t) ^ 3 +
                      6 * (1 / 3 + t) ^ 2 -
                      (9 * (1 / 3 : ℝ) ^ 4 - 16 * (1 / 3 : ℝ) ^ 3 + 6 * (1 / 3 : ℝ) ^ 2) =
                      t ^ 2 * (9 * t ^ 2 - 4 * t - 4) := by ring
                  have hneg : 9 * t ^ 2 - 4 * t - 4 < 0 := by nlinarith
                  nlinarith [sq_pos_of_pos ht]
                · change Φ (1 / 3) 1 ≤ Φ (1 / 3 + t) 1 at hj
                  simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hj
                  nlinarith
              · have hgt3 : 1 / 3 < y := lt_of_le_of_ne hlt3 (Ne.symm heq3)
                refine witness_not_locWeak_of_neg_deriv (Ω := Ω) (y := y) ⟨1 - y, by linarith,
                  fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩ ?_ ?_ hloc
                · rw [(witness_hasDerivAt_zero y).deriv]
                  have hfac : 36 * y ^ 3 - 48 * y ^ 2 + 12 * y =
                      12 * y * (3 * y - 1) * (y - 1) := by ring
                  rw [hfac]
                  have h1 : 0 < 12 * y := by linarith
                  have h2 : 0 < 3 * y - 1 := by linarith
                  have h3 : y - 1 < 0 := by linarith
                  exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
                · rw [(witness_hasDerivAt_one y).deriv]; linarith
            · push Not at hlt1
              by_cases hle11 : y ≤ 11 / 10
              · exact Or.inr ⟨hlt1, hle11⟩
              · push Not at hle11
                exfalso
                refine witness_not_locWeak_of_pos_deriv (Ω := Ω) (y := y) ⟨y - 11 / 10,
                  by linarith, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2, hyΩ.2]⟩⟩
                  ?_ ?_ hloc
                · rw [(witness_hasDerivAt_zero y).deriv]
                  have hfac : 36 * y ^ 3 - 48 * y ^ 2 + 12 * y =
                      12 * y * (3 * y - 1) * (y - 1) := by ring
                  rw [hfac]
                  have h1 : 0 < 12 * y := by linarith
                  have h2 : 0 < 3 * y - 1 := by linarith
                  have h3 : 0 < y - 1 := by linarith
                  exact mul_pos (mul_pos h1 h2) h3
                · rw [(witness_hasDerivAt_one y).deriv]; linarith
      · rintro (hy | hy)
        · exact hP0_loc y hy
        · exact (hP1_eff y hy).isLocallyEfficient.isLocallyWeaklyEfficient
  have hGlobInt : GlobalEfficientInInterior Ω Φ := by
    refine globalEfficientInInterior_iff.mpr fun y hy ↦ ?_
    have hloc : IsLocallyWeaklyEfficient Ω Φ y :=
      (mem_paretoSet_iff.mp hy).isWeaklyEfficient.isLocallyWeaklyEfficient
    have hyU : y ∈ ⋃ k, P k := (hasFiniteLocalWeakParetoFronts_iff.mp hFronts).2.2 ▸ hloc
    rw [Set.mem_iUnion, Fin.exists_fin_two] at hyU
    rw [hΩ_int_eq]
    rcases hyU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hSep : IsFrontSeparation Φ P (1 / 4) := by
    refine isFrontSeparation_iff.mpr ⟨by norm_num, fun a b hab y₁ hy₁ y₂ hy₂ j ↦ ?_⟩
    have hvals0 : ∀ z ∈ Set.Ico (0 : ℝ) (1 / 3),
        0 ≤ Φ z 0 ∧ -(28 / 45 : ℝ) < Φ z 1 := fun z ⟨hz0, hz3⟩ ↦ by
      refine ⟨?_, ?_⟩
      · have h0 : Φ 0 0 = 0 := by simp [Φ, nonconvexWitnessObj_def]
        rw [← h0]
        exact witness_phi0_strictMono_Icc_zero_third.monotoneOn ⟨le_rfl, by norm_num⟩
          ⟨hz0, hz3.le⟩ hz0
      · simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
    have hvals1 : ∀ z ∈ Set.Icc (1 : ℝ) (11 / 10),
        Φ z 0 ≤ -(4 / 5 : ℝ) ∧ Φ z 1 ≤ -(6 / 5 : ℝ) := fun z ⟨hz1, hz11⟩ ↦ by
      refine ⟨?_, ?_⟩
      · have h11 : Φ (11 / 10) 0 ≤ -(4 / 5 : ℝ) := by
          simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_zero]; norm_num
        exact (witness_phi0_strictMono_Ici_one.monotoneOn hz1 (by norm_num) hz11).trans h11
      · simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · obtain ⟨h0a, h1a⟩ := hvals0 y₁ hy₁
      obtain ⟨h0b, h1b⟩ := hvals1 y₂ hy₂
      fin_cases j
      · change (1 / 4 : ℝ) < |Φ y₁ 0 - Φ y₂ 0|
        rw [abs_of_pos (by linarith)]; linarith
      · change (1 / 4 : ℝ) < |Φ y₁ 1 - Φ y₂ 1|
        rw [abs_of_pos (by linarith)]; linarith
    · obtain ⟨h0b, h1b⟩ := hvals1 y₁ hy₁
      obtain ⟨h0a, h1a⟩ := hvals0 y₂ hy₂
      fin_cases j
      · change (1 / 4 : ℝ) < |Φ y₁ 0 - Φ y₂ 0|
        rw [abs_of_neg (by linarith)]; linarith
      · change (1 / 4 : ℝ) < |Φ y₁ 1 - Φ y₂ 1|
        rw [abs_of_neg (by linarith)]; linarith
    · exact (hab rfl).elim
  have h0_P0 : (0 : ℝ) ∈ P 0 := by simp [P]
  have h1_P1 : (1 : ℝ) ∈ P 1 := by simp [P]; norm_num
  have h1_U2 : (1 : ℝ) ∈ strictImproveRegion Ω Φ 0 := by
    refine mem_strictImproveRegion_iff.mpr ⟨by rw [hΩ_int_eq]; norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp [Φ, nonconvexWitnessObj_def] <;> norm_num
  have h1_not_ideal : ¬ IsIdealSolution Ω Φ 1 := by
    intro hId
    have hmin : Φ 1 1 ≤ Φ (11 / 10) 1 := (hId.isMinOn 1) (by norm_num [Ω])
    simp only [Φ, nonconvexWitnessObj_def, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmin
    norm_num at hmin
  have h0_int : (0 : ℝ) ∈ interior Ω := by rw [hΩ_int_eq]; norm_num
  have hNec0 := firstOrder_necessary_localWeaklyEfficient_of_contDiff (by decide : 2 ≤ 2) h0_int
    h0_loc hcd
  have hF1 : ∀ μ > 0, IsLocallyWeaklyEfficient Ω (fun y j ↦ -filledFunc Φ 0 μ y j) 0 :=
    fun μ hμ ↦ filledFunc_satisfies_F1_of_isLocallyWeaklyEfficient hμ h0_loc
  obtain ⟨μF2, hμF2_pos, hF2⟩ := filledFunc_no_critical_on_dominatedBasin (yStar := 0) hΩ_comp hcd
  obtain ⟨ε₀, hε₀_pos, hF3⟩ := filledFunc_satisfies_F3_of_frontSeparation (by decide : 0 < 2)
    (fun j ↦ (hcd j).continuous) hSep (by decide : (0 : Fin 2) ≠ 1) h0_P0 ⟨h1_P1, h1_U2⟩ h1_strict
  refine ⟨hΩ_comp, hΩ_conn, hΩ_int_ne, hcd, hFronts, hGlobInt, hSep, h0_P0, ⟨h1_P1, h1_U2⟩,
    h1_not_ideal, hNec0, hF1, ⟨μF2, hμF2_pos, fun μ hμ yBar hyBar ↦ (hF2 μ hμ yBar hyBar).2⟩,
    ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩⟩
  obtain ⟨hsub, hltτ, _, μ₀, hμ₀_pos, hy'⟩ := hF3 ε hε
  exact ⟨hsub, hltτ, μ₀, hμ₀_pos, hy'⟩

end JointWitness

end Papers.arxiv_2603_29338
