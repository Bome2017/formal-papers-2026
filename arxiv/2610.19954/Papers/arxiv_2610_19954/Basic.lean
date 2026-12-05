module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Expansivity.Basic
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fréchet Seminorms, Canonical Fréchet Metrics, and Metric–Seminorm Expansivity Bridges

This module establishes the foundational metric and locally convex definitions and bridges from
Section 1 of Antoni López-Martínez and Quentin Menet, *Expansive operators on Fréchet spaces
without continuous norm* (`arXiv:2610.19954`):

- The canonical increasing seminorm families `omegaBanachSeminorm` on `ℕ → X` and `omegaSeminorm`
  on `ω = ℕ → 𝕜`, generating the standard product topology (`withSeminorms_omegaBanachSeminorm`,
  `withSeminorms_omegaSeminorm`).
- The canonical Fréchet metric `frechetDist p x y = ∑' k, min 1 (p k (x - y)) / 2 ^ (k + 1)`
  associated with a sequence of seminorms `p`, together with its induced `MetricSpace` structure
  (`frechetMetricSpace`) compatible with the topology of `E`
  (`frechetMetricSpace_toTopologicalSpace`).
- Bridges connecting metric positive and two-sided expansivity (`Dynamics.IsPositivelyExpansive`,
  `Dynamics.IsTwoSidedExpansive`) to seminorm orbit unboundedness
  (`Dynamics.IsPositivelyExpansiveCLM`, `Dynamics.IsExpansiveCLM`):
  1. Unboundedness of a single continuous seminorm along every nonzero forward orbit implies
     metric positive expansivity with respect to every translation-invariant metric inducing the
     topology (`isPositivelyExpansive_of_exists_fixed_seminorm_unbounded`).
  2. Failure of `Dynamics.IsPositivelyExpansiveCLM` (respectively `Dynamics.IsExpansiveCLM`)
     implies failure of metric positive expansivity (respectively metric two-sided expansivity)
     with respect to every metric inducing the topology
     (`not_isPositivelyExpansive_of_not_isPositivelyExpansiveCLM`,
     `not_isTwoSidedExpansive_of_not_isExpansiveCLM`).
- The introductory observation that every Fréchet space admitting a continuous norm supports the
  expansive operator `2 • id` (`exists_expansive_of_continuous_norm`), whereas `ℕ → X` (for
  nontrivial `X`) and `X × (ℕ → 𝕜)` admit no continuous norm (`not_exists_continuous_norm_pi_nat`,
  `not_exists_continuous_norm_prod_pi_nat`).

## Main declarations

- `Papers.arxiv_2610_19954.omegaBanachSeminorm`, `Papers.arxiv_2610_19954.omegaSeminorm`,
  `Papers.arxiv_2610_19954.withSeminorms_omegaBanachSeminorm`,
  `Papers.arxiv_2610_19954.withSeminorms_omegaSeminorm`: canonical seminorms on `ℕ → X` and `ω`.
- `Papers.arxiv_2610_19954.frechetDist`, `Papers.arxiv_2610_19954.frechetMetricSpace`,
  `Papers.arxiv_2610_19954.frechetMetricSpace_toTopologicalSpace`: canonical Fréchet metric and
  topological compatibility.
- `Papers.arxiv_2610_19954.isPositivelyExpansive_of_exists_fixed_seminorm_unbounded`,
  `Papers.arxiv_2610_19954.isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded`,
  `Papers.arxiv_2610_19954.not_isPositivelyExpansive_of_not_isPositivelyExpansiveCLM`,
  `Papers.arxiv_2610_19954.not_isTwoSidedExpansive_of_not_isExpansiveCLM`: metric–seminorm
  expansivity bridges.
- `Papers.arxiv_2610_19954.exists_expansive_of_continuous_norm`,
  `Papers.arxiv_2610_19954.not_exists_continuous_norm_pi_nat`,
  `Papers.arxiv_2610_19954.not_exists_continuous_norm_prod_pi_nat`: continuous-norm dichotomy.

## Source correspondence

Corresponds to Section 1 (`\label{eq:metric}`, `\label{Ques:expansive}`) and Section 2
(`\label{eq:omega.seminorms}`) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Topology
open scoped NNReal

section OmegaSeminorms

variable (𝕜 X : Type*) [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The canonical `k`-th Fréchet seminorm on `ℕ → X`, defined as
`p_k(x) = max_{0 ≤ j ≤ k} ‖x j‖` (corresponding to `max_{1 ≤ j ≤ k} ‖x^{(j)}‖` in 1-indexed
notation). -/
noncomputable def omegaBanachSeminorm (k : ℕ) : Seminorm 𝕜 (ℕ → X) :=
  (Finset.range (k + 1)).sup fun j ↦ (normSeminorm 𝕜 X).comp (LinearMap.proj j)

/-- Definitional formula for `omegaBanachSeminorm 𝕜 X k`. -/
lemma omegaBanachSeminorm_def (k : ℕ) :
    omegaBanachSeminorm 𝕜 X k =
      (Finset.range (k + 1)).sup fun j ↦ (normSeminorm 𝕜 X).comp (LinearMap.proj j) :=
  rfl

/-- Lower bound `‖x j‖ ≤ omegaBanachSeminorm 𝕜 X k x` for `j ≤ k`. -/
lemma norm_apply_le_omegaBanachSeminorm {k j : ℕ} (hj : j ≤ k) (x : ℕ → X) :
    ‖x j‖ ≤ omegaBanachSeminorm 𝕜 X k x := by
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle : ((normSeminorm 𝕜 X).comp (LinearMap.proj j)) x ≤ omegaBanachSeminorm 𝕜 X k x :=
    (Finset.le_sup (f := fun i ↦ (normSeminorm 𝕜 X).comp (LinearMap.proj i)) hmem) x
  simpa using hle

/-- Characterization of `omegaBanachSeminorm 𝕜 X k x ≤ r` for `0 ≤ r`. -/
lemma omegaBanachSeminorm_apply_le_iff {k : ℕ} {x : ℕ → X} {r : ℝ} (hr : 0 ≤ r) :
    omegaBanachSeminorm 𝕜 X k x ≤ r ↔ ∀ j ≤ k, ‖x j‖ ≤ r := by
  refine ⟨fun h j hj ↦ (norm_apply_le_omegaBanachSeminorm 𝕜 X hj x).trans h, fun h ↦ ?_⟩
  rw [omegaBanachSeminorm_def]
  refine Seminorm.finset_sup_apply_le hr fun j hj ↦ ?_
  simpa using h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- The seminorms `omegaBanachSeminorm 𝕜 X k` are non-decreasing in `k`. -/
theorem monotone_omegaBanachSeminorm : Monotone (omegaBanachSeminorm 𝕜 X) := by
  intro m n hmn x
  rw [omegaBanachSeminorm_apply_le_iff 𝕜 X (apply_nonneg _ _)]
  intro j hj
  exact norm_apply_le_omegaBanachSeminorm 𝕜 X (hj.trans hmn) x

/-- The canonical `k`-th Fréchet seminorm on `ω = ℕ → 𝕜`. -/
noncomputable def omegaSeminorm (k : ℕ) : Seminorm 𝕜 (ℕ → 𝕜) :=
  omegaBanachSeminorm 𝕜 𝕜 k

/-- Definitional equality relating `omegaSeminorm` and `omegaBanachSeminorm`. -/
lemma omegaSeminorm_def (k : ℕ) : omegaSeminorm 𝕜 k = omegaBanachSeminorm 𝕜 𝕜 k :=
  rfl

/-- Characterization of `omegaSeminorm 𝕜 k x ≤ r` for `0 ≤ r`. -/
lemma omegaSeminorm_apply_le_iff {k : ℕ} {x : ℕ → 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    omegaSeminorm 𝕜 k x ≤ r ↔ ∀ j ≤ k, ‖x j‖ ≤ r :=
  omegaBanachSeminorm_apply_le_iff 𝕜 𝕜 hr

/-- Lower bound `‖x j‖ ≤ omegaSeminorm 𝕜 k x` for `j ≤ k`. -/
lemma norm_apply_le_omegaSeminorm {k j : ℕ} (hj : j ≤ k) (x : ℕ → 𝕜) :
    ‖x j‖ ≤ omegaSeminorm 𝕜 k x :=
  norm_apply_le_omegaBanachSeminorm 𝕜 𝕜 hj x

/-- The seminorms `omegaSeminorm 𝕜 k` are non-decreasing in `k`. -/
theorem monotone_omegaSeminorm : Monotone (omegaSeminorm 𝕜) :=
  monotone_omegaBanachSeminorm 𝕜 𝕜

end OmegaSeminorms

section WithSeminormsPi

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma comap_omegaBanachSeminorm_le_comap_norm (j : ℕ) :
    (𝓝 (0 : ℝ)).comap (omegaBanachSeminorm 𝕜 X j) ≤
      (𝓝 (0 : ℝ)).comap ((normSeminorm 𝕜 X).comp (LinearMap.proj j)) := by
  rw [Filter.le_def]
  intro U hU
  rw [Filter.mem_comap] at hU ⊢
  obtain ⟨V, hV, hVU⟩ := hU
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ hVU (hball ?_)⟩
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (apply_nonneg _ _)] at hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
  exact lt_of_le_of_lt (norm_apply_le_omegaBanachSeminorm 𝕜 X le_rfl x) hx

private lemma iInf_comap_pi_le_comap_omegaBanachSeminorm (k : ℕ) :
    (⨅ j : ℕ, (𝓝 (0 : ℝ)).comap ((normSeminorm 𝕜 X).comp (LinearMap.proj j))) ≤
      (𝓝 (0 : ℝ)).comap (omegaBanachSeminorm 𝕜 X k) := by
  rw [Filter.le_def]
  intro U hU
  rw [Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  have hmem : (⋂ j ∈ Finset.range (k + 1),
      {x : ℕ → X | ((normSeminorm 𝕜 X).comp (LinearMap.proj j)) x < ε}) ∈
      ⨅ j : ℕ, (𝓝 (0 : ℝ)).comap ((normSeminorm 𝕜 X).comp (LinearMap.proj j)) := by
    refine (Filter.biInter_finset_mem (Finset.range (k + 1))).mpr fun j _ ↦ ?_
    refine Filter.mem_iInf_of_mem j (Filter.mem_comap.mpr ⟨Metric.ball 0 ε,
      Metric.ball_mem_nhds 0 hε, fun x hx ↦ ?_⟩)
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (apply_nonneg _ _)] at hx
    exact hx
  refine Filter.mem_of_superset hmem fun x hx ↦ hVU (hball ?_)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
  rw [omegaBanachSeminorm_def]
  refine Seminorm.finset_sup_apply_lt hε fun j hj ↦ ?_
  exact Set.mem_iInter₂.mp hx j hj

/-- The product topology on `ℕ → X` is induced by the seminorm family `omegaBanachSeminorm 𝕜 X`. -/
theorem withSeminorms_omegaBanachSeminorm : WithSeminorms (omegaBanachSeminorm 𝕜 X) := by
  let p_pi := SeminormFamily.sigma
    fun j : ℕ ↦ SeminormFamily.comp (fun _ : Unit ↦ normSeminorm 𝕜 X) (LinearMap.proj j)
  have hpi : WithSeminorms p_pi := withSeminorms_pi fun _ ↦ norm_withSeminorms 𝕜 X
  refine (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mpr ?_
  rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf p_pi).mp hpi]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun k ↦ ?_
    refine le_trans (le_iInf fun j ↦ ?_) (iInf_comap_pi_le_comap_omegaBanachSeminorm 𝕜 X k)
    exact iInf_le (fun ik : (j : ℕ) × Unit ↦ (𝓝 (0 : ℝ)).comap (p_pi ik)) ⟨j, ()⟩
  · refine le_iInf fun ⟨j, _⟩ ↦ ?_
    exact (iInf_le (fun i : ℕ ↦ (𝓝 (0 : ℝ)).comap (omegaBanachSeminorm 𝕜 X i)) j).trans
      (comap_omegaBanachSeminorm_le_comap_norm 𝕜 X j)

/-- The product topology on `ω = ℕ → 𝕜` is induced by the seminorm family `omegaSeminorm 𝕜`. -/
theorem withSeminorms_omegaSeminorm : WithSeminorms (omegaSeminorm 𝕜) :=
  withSeminorms_omegaBanachSeminorm 𝕜 𝕜

end WithSeminormsPi

section FrechetMetric

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The `k`-th series term `min 1 (p k (x - y)) / 2 ^ (k + 1)` in the canonical Fréchet metric
induced by a sequence of seminorms `p : SeminormFamily 𝕜 E ℕ`. -/
noncomputable def frechetDistTerm (p : SeminormFamily 𝕜 E ℕ) (x y : E) (k : ℕ) : ℝ :=
  min 1 (p k (x - y)) / (2 : ℝ) ^ (k + 1)

/-- Definitional formula for `frechetDistTerm`. -/
lemma frechetDistTerm_def (p : SeminormFamily 𝕜 E ℕ) (x y : E) (k : ℕ) :
    frechetDistTerm p x y k = min 1 (p k (x - y)) / (2 : ℝ) ^ (k + 1) :=
  rfl

private lemma frechetDistTerm_nonneg (p : SeminormFamily 𝕜 E ℕ) (x y : E) (k : ℕ) :
    0 ≤ frechetDistTerm p x y k := by
  have h1 : 0 ≤ min 1 (p k (x - y)) := le_min zero_le_one (apply_nonneg (p k) (x - y))
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
  exact div_nonneg h1 h2

private lemma frechetDistTerm_le_half_pow (p : SeminormFamily 𝕜 E ℕ) (x y : E) (k : ℕ) :
    frechetDistTerm p x y k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [frechetDistTerm_def, div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg zero_le_two (k + 1))) (min_le_left _ _)

/-- Summability of the canonical Fréchet metric series terms. -/
theorem summable_frechetDistTerm (p : SeminormFamily 𝕜 E ℕ) (x y : E) :
    Summable (frechetDistTerm p x y) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)
  exact Summable.of_nonneg_of_le (frechetDistTerm_nonneg p x y)
    (frechetDistTerm_le_half_pow p x y) hgeom

/-- The canonical Fréchet distance `d(x, y) = ∑' k, min 1 (p k (x - y)) / 2 ^ (k + 1)`
associated with a sequence of seminorms `p : SeminormFamily 𝕜 E ℕ`. -/
noncomputable def frechetDist (p : SeminormFamily 𝕜 E ℕ) (x y : E) : ℝ :=
  ∑' k : ℕ, frechetDistTerm p x y k

/-- Definitional formula for `frechetDist`. -/
lemma frechetDist_def (p : SeminormFamily 𝕜 E ℕ) (x y : E) :
    frechetDist p x y = ∑' k : ℕ, min 1 (p k (x - y)) / (2 : ℝ) ^ (k + 1) :=
  rfl

/-- Nonnegativity of `frechetDist`. -/
theorem frechetDist_nonneg (p : SeminormFamily 𝕜 E ℕ) (x y : E) : 0 ≤ frechetDist p x y :=
  tsum_nonneg (frechetDistTerm_nonneg p x y)

/-- Self-distance vanishes for `frechetDist`. -/
@[simp]
theorem frechetDist_self (p : SeminormFamily 𝕜 E ℕ) (x : E) : frechetDist p x x = 0 := by
  simp [frechetDist_def]

/-- Symmetry of `frechetDist`. -/
theorem frechetDist_comm (p : SeminormFamily 𝕜 E ℕ) (x y : E) :
    frechetDist p x y = frechetDist p y x := by
  simp only [frechetDist_def]
  refine tsum_congr fun k ↦ ?_
  rw [← neg_sub x y, map_neg_eq_map]

private lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with ha1 | ha1
  · rw [min_eq_left ha1]
    linarith [min_le_left (1 : ℝ) (a + b), le_min zero_le_one hb]
  · rcases le_total 1 b with hb1 | hb1
    · rw [min_eq_left hb1]
      linarith [min_le_left (1 : ℝ) (a + b), le_min zero_le_one ha]
    · rw [min_eq_right ha1, min_eq_right hb1]
      exact min_le_right _ _

/-- Triangle inequality for `frechetDist`. -/
theorem frechetDist_triangle (p : SeminormFamily 𝕜 E ℕ) (x y z : E) :
    frechetDist p x z ≤ frechetDist p x y + frechetDist p y z := by
  rw [frechetDist, frechetDist, frechetDist,
    ← (summable_frechetDistTerm p x y).tsum_add (summable_frechetDistTerm p y z)]
  refine (summable_frechetDistTerm p x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_frechetDistTerm p x y).add (summable_frechetDistTerm p y z))
  simp only [frechetDistTerm_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : p k (x - z) ≤ p k (x - y) + p k (y - z) := by
    simpa [sub_add_sub_cancel] using map_add_le_add (p k) (x - y) (y - z)
  exact (min_le_min_left 1 hsub).trans
    (min_one_add_le (apply_nonneg (p k) (x - y)) (apply_nonneg (p k) (y - z)))

/-- Translation invariance of `frechetDist`. -/
@[simp]
theorem frechetDist_add_right (p : SeminormFamily 𝕜 E ℕ) (x y z : E) :
    frechetDist p (x + z) (y + z) = frechetDist p x y := by
  simp [frechetDist_def]

/-- Distance to `0` rewrite for `frechetDist`. -/
theorem frechetDist_sub_zero (p : SeminormFamily 𝕜 E ℕ) (x y : E) :
    frechetDist p x y = frechetDist p (x - y) 0 := by
  simp [frechetDist_def]

/-- Lower bound on `frechetDist` from a single seminorm term. -/
theorem term_le_frechetDist (p : SeminormFamily 𝕜 E ℕ) (x y : E) (k : ℕ) :
    min 1 (p k (x - y)) / (2 : ℝ) ^ (k + 1) ≤ frechetDist p x y :=
  (summable_frechetDistTerm p x y).le_tsum k (fun j _ ↦ frechetDistTerm_nonneg p x y j)

/-- Tail bound on `frechetDist`: `∑_{k ≥ m} (1/2)^{k+1} = (1/2)^m`. -/
theorem tsum_half_pow_ge (m : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + m + 1)) = (1 / 2 : ℝ) ^ m := by
  have hgeom := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hmul := hgeom.mul_left ((1 / 2 : ℝ) ^ (m + 1))
  have h1 : ((1 / 2 : ℝ) ^ (m + 1)) * (1 - 1 / 2)⁻¹ = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']
    ring
  rw [h1] at hmul
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + m + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  exact hmul.tsum_eq

/-- Upper bound on `frechetDist p x 0` when the first `m` seminorms are bounded by `ε`. -/
theorem frechetDist_le_of_forall_lt_le (p : SeminormFamily 𝕜 E ℕ) (x : E) (m : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hx : ∀ k < m, p k x ≤ ε) :
    frechetDist p x 0 ≤ ε + (1 / 2 : ℝ) ^ m := by
  rw [frechetDist]
  have hsplit := (summable_frechetDistTerm p x 0).sum_add_tsum_nat_add m
  rw [← hsplit]
  have hhead : ∑ i ∈ Finset.range m, frechetDistTerm p x 0 i ≤ ε := by
    calc ∑ i ∈ Finset.range m, frechetDistTerm p x 0 i
        ≤ ∑ i ∈ Finset.range m, ε * (1 / 2 : ℝ) ^ (i + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [frechetDistTerm_def, sub_zero, one_div, inv_pow, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact min_le_of_right_le (hx i (Finset.mem_range.mp hi))
      _ = ε * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by rw [← Finset.mul_sum]
      _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          have hsum_le : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) ≤
              ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) :=
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
              (fun _ _ h ↦ Nat.succ.inj h)).sum_le_tsum (Finset.range m)
              (fun _ _ ↦ by positivity)
          have htsum1 : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
            simpa using tsum_half_pow_ge 0
          linarith
      _ = ε := mul_one ε
  have htail : ∑' i : ℕ, frechetDistTerm p x 0 (i + m) ≤ (1 / 2 : ℝ) ^ m := by
    rw [← tsum_half_pow_ge m]
    have hsum_shift : Summable (fun i : ℕ ↦ frechetDistTerm p x 0 (i + m)) :=
      (summable_frechetDistTerm p x 0).comp_injective fun a b (h : a + m = b + m) ↦ by omega
    have hgeom_shift : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + m + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        fun a b (h : a + m + 1 = b + m + 1) ↦ by omega
    exact hsum_shift.tsum_le_tsum (fun i ↦ frechetDistTerm_le_half_pow p x 0 (i + m)) hgeom_shift
  linarith

/-- If `WithSeminorms p` holds on a Hausdorff space `E`, `frechetDist p x y = 0` iff `x = y`. -/
theorem frechetDist_eq_zero_iff [TopologicalSpace E] [T2Space E]
    {p : SeminormFamily 𝕜 E ℕ} (hp : WithSeminorms p) (x y : E) :
    frechetDist p x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ frechetDist_self p x⟩
  by_contra hne
  obtain ⟨k, hk⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hne)
  have hk_pos : 0 < p k (x - y) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hk)
  have hterm : 0 < min 1 (p k (x - y)) / (2 : ℝ) ^ (k + 1) :=
    div_pos (lt_min zero_lt_one hk_pos) (by positivity)
  linarith [term_le_frechetDist p x y k]

/-- The canonical `MetricSpace` structure induced by `frechetDist p` on a Hausdorff space
whose topology is generated by `p : SeminormFamily 𝕜 E ℕ`. -/
@[instance_reducible]
noncomputable def frechetMetricSpace [TopologicalSpace E] [T2Space E]
    {p : SeminormFamily 𝕜 E ℕ} (hp : WithSeminorms p) : MetricSpace E where
  dist := frechetDist p
  dist_self := frechetDist_self p
  dist_comm := frechetDist_comm p
  dist_triangle := frechetDist_triangle p
  eq_of_dist_eq_zero h := (frechetDist_eq_zero_iff hp _ _).mp h
  edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (frechetDist_nonneg p x y)).symm

/-- The topology induced by `frechetMetricSpace hp` coincides with the original topology on `E`. -/
theorem frechetMetricSpace_toTopologicalSpace [t : TopologicalSpace E] [T2Space E]
    {p : SeminormFamily 𝕜 E ℕ} (hp : WithSeminorms p) :
    (frechetMetricSpace hp).toUniformSpace.toTopologicalSpace = t := by
  let pm : PseudoMetricSpace E := (frechetMetricSpace hp).toPseudoMetricSpace
  let _ : PseudoMetricSpace E := pm
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  ext U
  rw [@Metric.mem_nhds_iff E pm, hp.mem_nhds_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : ℝ := min 1 (ε / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
    refine ⟨Finset.range m, δ, hδ, fun y hy ↦ hball ?_⟩
    rw [@Metric.mem_ball E pm]
    change frechetDist p y x < ε
    rw [frechetDist_sub_zero]
    have hle := frechetDist_le_of_forall_lt_le p (y - x) m hδ.le fun k hk ↦ by
      rw [Seminorm.mem_ball] at hy
      exact le_trans (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr hk)) hy.le
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    linarith
  · rintro ⟨s, r, hr, hball⟩
    by_cases hs : s.Nonempty
    · let M : ℕ := s.sup id
      let ε : ℝ := min 1 r / (2 : ℝ) ^ (M + 1)
      have hε : 0 < ε := div_pos (lt_min zero_lt_one hr) (by positivity)
      refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
      rw [@Metric.mem_ball E pm] at hy
      rw [Seminorm.mem_ball]
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hkM : k ≤ M := Finset.le_sup (f := id) hk
      have hterm := term_le_frechetDist p y x k
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (M + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkM)
      have hmin_lt : min 1 (p k (y - x)) < min 1 r := by
        have h1 : min 1 (p k (y - x)) / (2 : ℝ) ^ (M + 1) ≤
            min 1 (p k (y - x)) / (2 : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_left (le_min zero_le_one (apply_nonneg _ _)) (by positivity) hpow
        have h2 : min 1 (p k (y - x)) / (2 : ℝ) ^ (M + 1) < min 1 r / (2 : ℝ) ^ (M + 1) :=
          lt_of_le_of_lt (h1.trans hterm) hy
        exact (div_lt_div_iff_of_pos_right (by positivity)).mp h2
      rcases lt_min_iff.mp hmin_lt with ⟨hlt1, hltr⟩
      by_cases hp1 : p k (y - x) ≤ 1
      · rwa [min_eq_right hp1] at hltr
      · push Not at hp1
        rw [min_eq_left hp1.le] at hlt1
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hball
      refine ⟨1, zero_lt_one, fun y _ ↦ hball ?_⟩
      simp [hr]

end FrechetMetric

section CleToHomeomorph

private lemma cle_pow_aux {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (f : E ≃ₜ E) (U : E ≃L[𝕜] E) (hf : ∀ y, f y = U y)
    (m : ℕ) (y : E) : (f ^ m) y = (U ^ m) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, Homeomorph.mul_apply, hf, ih]
    rfl

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Transport a continuous linear equivalence `T : E ≃L[𝕜] E` to a self-homeomorphism with respect
to any topology `t'` equal to `t`. -/
def cleToHomeomorph {t : TopologicalSpace E} (T : E ≃L[𝕜] E) (t' : TopologicalSpace E)
    (htop : t' = t) : @Homeomorph E E t' t' where
  toEquiv := T.toEquiv
  continuous_toFun := by cases htop; exact T.continuous
  continuous_invFun := by cases htop; exact T.symm.continuous

@[simp]
lemma cleToHomeomorph_apply {t : TopologicalSpace E} (T : E ≃L[𝕜] E) [t' : TopologicalSpace E]
    (htop : t' = t) (x : E) : cleToHomeomorph T t' htop x = T x :=
  rfl

lemma cleToHomeomorph_zpow_apply {t : TopologicalSpace E} (T : E ≃L[𝕜] E) [t' : TopologicalSpace E]
    (htop : t' = t) (n : ℤ) (x : E) : ((cleToHomeomorph T t' htop) ^ n) x = (T ^ n) x := by
  cases htop
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact cle_pow_aux (cleToHomeomorph T t rfl) T (fun _ ↦ rfl) m x
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact cle_pow_aux (cleToHomeomorph T t rfl).symm T.symm (fun _ ↦ rfl) (m + 1) x

end CleToHomeomorph

section ExpansivityBridges

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [t : TopologicalSpace E]

/-- **Single-seminorm divergence implies metric positive expansivity** (Section 1): if `q` is a
continuous seminorm on a topological `𝕜`-module `E` such that `{q ((S ^ n) x) | n : ℕ}` is
unbounded above for every `x ≠ 0`, then `S` satisfies `Dynamics.IsPositivelyExpansiveCLM S`, and
for **every** translation-invariant pseudometric inducing the topology of `E`, `S` is metrically
positively expansive (`Dynamics.IsPositivelyExpansive ⇑S`). -/
theorem isPositivelyExpansive_of_exists_fixed_seminorm_unbounded
    {q : Seminorm 𝕜 E} (hq : Continuous q) {S : E →L[𝕜] E}
    (hunb : ∀ x : E, x ≠ 0 → ¬ BddAbove (Set.range fun n : ℕ ↦ q ((S ^ n) x))) :
    Dynamics.IsPositivelyExpansiveCLM S ∧
      ∀ (pm : PseudoMetricSpace E), pm.toUniformSpace.toTopologicalSpace = t →
        (∀ x y z : E, @dist E pm.toDist (x + z) (y + z) = @dist E pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive E pm ⇑S := by
  refine ⟨fun x hx ↦ ⟨q, hq, hunb x hx⟩, fun pm htop hinv ↦ ?_⟩
  let _ : PseudoMetricSpace E := pm
  have hball_nhds : {w : E | q w < 1} ∈ @nhds E t 0 := by
    have h1 : q.ball 0 1 ∈ @nhds E t 0 := Seminorm.ball_mem_nhds hq zero_lt_one
    have h2 : q.ball 0 1 = {w : E | q w < 1} := by ext w; simp
    rwa [h2] at h1
  rw [← htop, Metric.mem_nhds_iff] at hball_nhds
  obtain ⟨c, hc, hsub⟩ := hball_nhds
  rw [Dynamics.isPositivelyExpansive_iff]
  refine ⟨c / 2, Dynamics.isPositivelyExpansiveWith_iff_exists_gt.mpr
    ⟨half_pos hc, fun x y hxy ↦ ?_⟩⟩
  have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  by_contra! hle
  refine hunb (x - y) hdiff_ne ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_contra! hgt
  have hmem : (S ^ n) (x - y) ∈ Metric.ball (0 : E) c := by
    rw [Metric.mem_ball]
    have hdist_eq : dist ((S ^ n) (x - y)) 0 = dist ((⇑S)^[n] x) ((⇑S)^[n] y) := by
      have h1 : (S ^ n) (x - y) = (⇑S)^[n] x - (⇑S)^[n] y := by
        rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate, map_sub]
      rw [h1, ← hinv ((⇑S)^[n] x - (⇑S)^[n] y) 0 ((⇑S)^[n] y), sub_add_cancel, zero_add]
    rw [hdist_eq]
    exact lt_of_le_of_lt (hle n) (half_lt_self hc)
  have hlt1 : q ((S ^ n) (x - y)) < 1 := hsub hmem
  linarith

/-- For a continuous linear automorphism `T : E ≃L[𝕜] E`, single-seminorm forward divergence also
implies metric two-sided expansivity (`Dynamics.IsTwoSidedExpansive`) for every
translation-invariant pseudometric inducing the topology of `E`, as well as
`Dynamics.IsExpansiveCLM T`. -/
theorem isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded
    {q : Seminorm 𝕜 E} (hq : Continuous q) {T : E ≃L[𝕜] E}
    (hunb : ∀ x : E, x ≠ 0 → ¬ BddAbove (Set.range fun n : ℕ ↦ q (((T : E →L[𝕜] E) ^ n) x))) :
    Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace E) (htop : pm.toUniformSpace.toTopologicalSpace = t),
        (∀ x y z : E, @dist E pm.toDist (x + z) (y + z) = @dist E pm.toDist x y) →
        @Dynamics.IsTwoSidedExpansive E pm
          (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  obtain ⟨hpos_clm, hpos_met⟩ :=
    isPositivelyExpansive_of_exists_fixed_seminorm_unbounded hq hunb
  refine ⟨hpos_clm.isExpansiveCLM, fun pm htop hinv ↦ ?_⟩
  let _ : PseudoMetricSpace E := pm
  exact @Dynamics.IsPositivelyExpansive.isTwoSidedExpansive E pm
    (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) (hpos_met pm htop hinv)

/-- **Failure of `IsPositivelyExpansiveCLM` rules out metric positive expansivity for ANY metric
inducing the topology** (Section 1): if `WithSeminorms p` holds on `E` and
`¬ Dynamics.IsPositivelyExpansiveCLM S`, then `¬ Dynamics.IsPositivelyExpansive ⇑S` with respect
to every pseudometric inducing the topology of `E`. -/
theorem not_isPositivelyExpansive_of_not_isPositivelyExpansiveCLM
    {ι : Type*} {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) {S : E →L[𝕜] E}
    (hnot : ¬ Dynamics.IsPositivelyExpansiveCLM S)
    (pm : PseudoMetricSpace E) (htop : pm.toUniformSpace.toTopologicalSpace = t) :
    ¬ @Dynamics.IsPositivelyExpansive E pm ⇑S := by
  let _ : PseudoMetricSpace E := pm
  intro hexp
  obtain ⟨c, hexp_c⟩ := hexp
  obtain ⟨hc, hsep⟩ := Dynamics.isPositivelyExpansiveWith_iff_exists_gt.mp hexp_c
  have hball_nhds : Metric.ball (0 : E) c ∈ @nhds E t 0 := by
    rw [← htop]
    exact Metric.ball_mem_nhds 0 hc
  obtain ⟨⟨s, ε⟩, hε, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hball_nhds
  refine hnot fun x hx ↦ ?_
  by_contra! hbdd
  have hbdd_i : ∀ i : ι, ∃ M : ℝ, i ∈ s → ∀ n : ℕ, p i ((S ^ n) x) ≤ M := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨M, hM⟩ := hbdd (p i) (hp.continuous_seminorm i)
      exact ⟨max M 0, fun _ n ↦ (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose M hM using hbdd_i
  let B : ℝ := ∑ i ∈ s, M i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi ↦
    le_trans (apply_nonneg (p i) ((S ^ 0) x)) (hM i hi 0)
  obtain ⟨lam, hlam_pos, hlam_lt⟩ :=
    NormedField.exists_norm_lt 𝕜 (div_pos hε (by positivity : 0 < B + 1))
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hlamx_ne : lam • x ≠ 0 := smul_ne_zero hlam_ne hx
  obtain ⟨n, hn⟩ := hsep (y := 0) hlamx_ne
  nth_rw 2 [← Dynamics.clm_pow_apply_eq_iterate] at hn
  rw [map_zero] at hn
  have hmem : (⇑S)^[n] (lam • x) ∈ Metric.ball (0 : E) c := by
    refine hsub ?_
    rw [Seminorm.mem_ball_zero, ← Dynamics.clm_pow_apply_eq_iterate, map_smul, map_smul_eq_mul]
    have hsup_le : (s.sup p) ((S ^ n) x) ≤ B := by
      refine Seminorm.finset_sup_apply_le hB fun i hi ↦ ?_
      exact (hM i hi n).trans (Finset.single_le_sum (fun j hj ↦
        le_trans (apply_nonneg (p j) ((S ^ 0) x)) (hM j hj 0)) hi)
    calc ‖lam‖ * (s.sup p) ((S ^ n) x)
        ≤ ‖lam‖ * B := mul_le_mul_of_nonneg_left hsup_le hlam_pos.le
      _ ≤ ‖lam‖ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlam_lt (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [Metric.mem_ball] at hmem
  linarith

/-- **Failure of `IsExpansiveCLM` rules out metric two-sided expansivity for ANY metric inducing
the topology** (Section 1): if `WithSeminorms p` holds on `E` and
`¬ Dynamics.IsExpansiveCLM T`, then `¬ Dynamics.IsTwoSidedExpansive` with respect to every
pseudometric inducing the topology of `E`. -/
theorem not_isTwoSidedExpansive_of_not_isExpansiveCLM
    {ι : Type*} {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) {T : E ≃L[𝕜] E}
    (hnot : ¬ Dynamics.IsExpansiveCLM T)
    (pm : PseudoMetricSpace E) (htop : pm.toUniformSpace.toTopologicalSpace = t) :
    ¬ @Dynamics.IsTwoSidedExpansive E pm
      (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  let _ : PseudoMetricSpace E := pm
  intro hexp
  obtain ⟨c, hexp_c⟩ := hexp
  obtain ⟨hc, hsep⟩ := Dynamics.isTwoSidedExpansiveWith_iff_exists_gt.mp hexp_c
  have hball_nhds : Metric.ball (0 : E) c ∈ @nhds E t 0 := by
    rw [← htop]
    exact Metric.ball_mem_nhds 0 hc
  obtain ⟨⟨s, ε⟩, hε, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hball_nhds
  refine hnot fun x hx ↦ ?_
  by_contra! hbdd
  have hbdd_i : ∀ i : ι, ∃ M : ℝ, i ∈ s → ∀ n : ℤ, p i ((T ^ n) x) ≤ M := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨M, hM⟩ := hbdd (p i) (hp.continuous_seminorm i)
      exact ⟨max M 0, fun _ n ↦ (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose M hM using hbdd_i
  let B : ℝ := ∑ i ∈ s, M i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi ↦
    le_trans (apply_nonneg (p i) ((T ^ (0 : ℤ)) x)) (hM i hi 0)
  obtain ⟨lam, hlam_pos, hlam_lt⟩ :=
    NormedField.exists_norm_lt 𝕜 (div_pos hε (by positivity : 0 < B + 1))
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hlamx_ne : lam • x ≠ 0 := smul_ne_zero hlam_ne hx
  obtain ⟨n, hn⟩ := hsep (y := 0) hlamx_ne
  nth_rw 2 [cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop] at hn
  rw [map_zero] at hn
  have hmem :
      ((cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) ^ n) (lam • x) ∈
        Metric.ball (0 : E) c := by
    refine hsub ?_
    rw [Seminorm.mem_ball_zero,
      cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop, map_smul,
      map_smul_eq_mul]
    have hsup_le : (s.sup p) ((T ^ n) x) ≤ B := by
      refine Seminorm.finset_sup_apply_le hB fun i hi ↦ ?_
      exact (hM i hi n).trans (Finset.single_le_sum (fun j hj ↦
        le_trans (apply_nonneg (p j) ((T ^ (0 : ℤ)) x)) (hM j hj 0)) hi)
    calc ‖lam‖ * (s.sup p) ((T ^ n) x)
        ≤ ‖lam‖ * B := mul_le_mul_of_nonneg_left hsup_le hlam_pos.le
      _ ≤ ‖lam‖ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlam_lt (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [Metric.mem_ball] at hmem
  linarith

end ExpansivityBridges

section ContinuousNormDichotomy

/-- **Continuous-norm positive observation** (Section 1): if a locally convex space `E` over an
`RCLike` field `𝕜` admits a continuous norm `q : Seminorm 𝕜 E`, then `T := 2 • id` is an
invertible continuous linear operator that is positively expansive and two-sided expansive (both in
the seminorm sense and with respect to every translation-invariant pseudometric inducing the
topology of `E`). -/
theorem exists_expansive_of_continuous_norm
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [t : TopologicalSpace E]
    [ContinuousConstSMul 𝕜 E] {q : Seminorm 𝕜 E} (hq_cont : Continuous q)
    (hq_norm : ∀ x : E, q x = 0 → x = 0) :
    ∃ T : E ≃L[𝕜] E,
      Dynamics.IsPositivelyExpansiveCLM (T : E →L[𝕜] E) ∧
      Dynamics.IsExpansiveCLM T ∧
      (∀ (pm : PseudoMetricSpace E) (htop : pm.toUniformSpace.toTopologicalSpace = t),
        (∀ x y z : E, @dist E pm.toDist (x + z) (y + z) = @dist E pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive E pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive E pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop)) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  let T : E ≃L[𝕜] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero 𝕜 E (2 : 𝕜) h2
      continuous_toFun := continuous_const_smul (2 : 𝕜)
      continuous_invFun := continuous_const_smul (2 : 𝕜)⁻¹ }
  have hT_pow (n : ℕ) (x : E) : (((T : E →L[𝕜] E) ^ n) x) = (2 : 𝕜) ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T (((T : E →L[𝕜] E) ^ n) x) = (2 : 𝕜) ^ (n + 1) • x
      rw [ih]
      change (2 : 𝕜) • ((2 : 𝕜) ^ n • x) = (2 : 𝕜) ^ (n + 1) • x
      rw [smul_smul, ← pow_succ']
  have hunb : ∀ x : E, x ≠ 0 → ¬ BddAbove (Set.range fun n : ℕ ↦ q (((T : E →L[𝕜] E) ^ n) x)) := by
    intro x hx ⟨M, hM⟩
    have hqx : 0 < q x := lt_of_le_of_ne (apply_nonneg q x) fun h0 ↦ hx (hq_norm x h0.symm)
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * q x) atTop atTop :=
      Tendsto.atTop_mul_const hqx (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (M + 1)).exists
    have hqn : q (((T : E →L[𝕜] E) ^ n) x) = (2 : ℝ) ^ n * q x := by
      rw [hT_pow, map_smul_eq_mul, norm_pow]
      norm_num
    linarith [hM ⟨n, rfl⟩]
  obtain ⟨hpos_clm, hpos_met⟩ :=
    isPositivelyExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  obtain ⟨hexp_clm, hexp_met⟩ :=
    isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  exact ⟨T, hpos_clm, hexp_clm, fun pm htop hinv ↦ ⟨hpos_met pm htop hinv, hexp_met pm htop hinv⟩⟩

/-- **Absence of continuous norm on `ω(X) = ℕ → X`**: for any nontrivial normed space `X` over a
nontrivially normed field `𝕜`, the Fréchet space `ℕ → X` admits no continuous norm. -/
theorem not_exists_continuous_norm_pi_nat
    (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] :
    ¬ ∃ q : Seminorm 𝕜 (ℕ → X), Continuous q ∧ ∀ x : ℕ → X, q x = 0 → x = 0 := by
  classical
  rintro ⟨q, hq_cont, hq_norm⟩
  obtain ⟨s, C, _, hq_le⟩ :=
    Seminorm.bound_of_continuous (withSeminorms_omegaBanachSeminorm 𝕜 X) q hq_cont
  let N : ℕ := s.sup id + 1
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let x : ℕ → X := Pi.single N v
  have hx_ne : x ≠ 0 := by
    intro h0
    have hN := congrFun h0 N
    simp only [x, Pi.single_eq_same] at hN
    exact hv hN
  have hsup0 : (s.sup (omegaBanachSeminorm 𝕜 X)) x = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    refine Seminorm.finset_sup_apply_le le_rfl fun k hk ↦ ?_
    have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    rw [omegaBanachSeminorm_apply_le_iff 𝕜 X le_rfl]
    intro j hj
    have hjN : j ≠ N := by omega
    simp [x, hjN]
  have hqx0 : q x = 0 := by
    refine le_antisymm ?_ (apply_nonneg q x)
    calc q x ≤ (C • s.sup (omegaBanachSeminorm 𝕜 X)) x := hq_le x
      _ = (C : ℝ) * (s.sup (omegaBanachSeminorm 𝕜 X)) x := rfl
      _ = 0 := by rw [hsup0, mul_zero]
  exact hx_ne (hq_norm x hqx0)

/-- **Absence of continuous norm on `X × (ℕ → 𝕜)`**: for any normed space `X` over a nontrivially
normed field `𝕜`, the direct sum `X × (ℕ → 𝕜)` admits no continuous norm. -/
theorem not_exists_continuous_norm_prod_pi_nat
    (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ¬ ∃ q : Seminorm 𝕜 (X × (ℕ → 𝕜)), Continuous q ∧ ∀ z : X × (ℕ → 𝕜), q z = 0 → z = 0 := by
  rintro ⟨q, hq_cont, hq_norm⟩
  let inr : (ℕ → 𝕜) →ₗ[𝕜] X × (ℕ → 𝕜) := LinearMap.inr 𝕜 X (ℕ → 𝕜)
  have hinr_cont : Continuous inr := continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩
  refine not_exists_continuous_norm_pi_nat 𝕜 𝕜 ⟨q.comp inr, hq_cont.comp hinr_cont, fun x hx ↦ ?_⟩
  have h0 : (0, x) = (0 : X × (ℕ → 𝕜)) := hq_norm (0, x) hx
  exact congrArg Prod.snd h0

end ContinuousNormDichotomy

end Papers.arxiv_2610_19954
