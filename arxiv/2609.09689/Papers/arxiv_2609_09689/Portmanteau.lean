module

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2609_09689.Preliminaries

import Mathlib.Tactic.TFAE

/-
Source: "A Self-Contained Proof of the Portmanteau Theorem" by Benjamin Smith
(https://arxiv.org/abs/2609.09689v1).
Copyright (c) 2026 Benjamin Smith.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This work is provided without warranties of any kind.
Modifications: adapted and formalized in Lean 4 from the original LaTeX source;
no endorsement by the original author is implied.
-/

/-!
# The Portmanteau Theorem and Cyclic Probabilistic Proof

This module formalizes under standard Lean axioms Section 2 ("The Portmanteau Theorem and Proof")
of Benjamin Smith, *"A Self-Contained Proof of the Portmanteau Theorem"* (`arXiv:2609.09689v1`).
Every arrow of the seven-statement cyclic proof is proved following the paper's probabilistic
arguments and invoking the Section 1 preliminaries
(`skorokhod_representation_tendstoInDistribution`, `bounded_convergence_integral`,
`monotone_convergence_integral`, and `monotone_convergence_lintegral_ofReal`) from
`Papers.arxiv_2609_09689.Preliminaries`.

## Main declarations

* `Papers.arxiv_2609_09689.openSetLipApprox`, `Papers.arxiv_2609_09689.openSetLipApprox_def`,
  `openSetLipApprox_zero`, `openSetLipApprox_univ_of_pos`,
  `Papers.arxiv_2609_09689.openSetLipApprox_eq_min_mul_infDist`,
  `openSetLipApprox_nonneg`, `openSetLipApprox_le_one`,
  `Papers.arxiv_2609_09689.abs_openSetLipApprox_le_one`,
  `Papers.arxiv_2609_09689.openSetLipApprox_le_indicator`,
  `Papers.arxiv_2609_09689.lipschitzWith_openSetLipApprox`,
  `Papers.arxiv_2609_09689.continuous_openSetLipApprox`,
  `Papers.arxiv_2609_09689.monotone_openSetLipApprox`,
  `Papers.arxiv_2609_09689.tendsto_openSetLipApprox_indicator`:
  extended-metric Lipschitz approximants `x ↦ (min 1 (m * Metric.infEDist x Gᶜ)).toReal` to the
  indicator of an open set `G`, handling `G = Set.univ` faithfully without totalization distortion.
* `Papers.arxiv_2609_09689.exists_lipschitzWith_iff_exists_abs_sub_le`: equivalence between
  `∃ K : ℝ≥0, LipschitzWith K g` and the classical real-constant Lipschitz condition
  `∃ K : ℝ, ∀ x y, |g x - g y| ≤ K * dist x y`.
* `Papers.arxiv_2609_09689.portmanteau_i_imp_ii`, `Papers.arxiv_2609_09689.portmanteau_ii_imp_iii`,
  `Papers.arxiv_2609_09689.portmanteau_iii_imp_v`, `Papers.arxiv_2609_09689.portmanteau_v_imp_vi`,
  `Papers.arxiv_2609_09689.portmanteau_v_and_vi_imp_vii`,
  `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_real`,
  `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_randomVector`,
  `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_polish`,
  `Papers.arxiv_2609_09689.portmanteau_ii_imp_iv`, `Papers.arxiv_2609_09689.portmanteau_iv_imp_ii`:
  each individual implication in the cyclic proof graph connecting the seven Portmanteau statements.
* `Papers.arxiv_2609_09689.upperOrthant_frontier_discrepancy_dim_two`: explicit two-dimensional
  counterexample on `(0, 1)` showing why the one-dimensional upper-ray argument in `(vii) => (i)`
  does not generalize verbatim via strict upper orthants in dimension `d ≥ 2`.
* `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector_cdf`,
  `portmanteau_tfae_real`, `portmanteau_tfae_real_cdf`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_polish`:
  seven-statement `List.TFAE` Portmanteau equivalences for random vectors in
  `EuclideanSpace ℝ (Fin d)`, real random variables on `ℝ` (both via `TendstoInDistribution` and
  directly via `multivariateCdf` / `cdf`), and random elements in separable complete metric spaces.
* `Papers.arxiv_2609_09689.portmanteau_randomVector_convergent_witness`,
  `Papers.arxiv_2609_09689.portmanteau_randomVector_nonconvergent_witness`:
  concrete non-degenerate atomless planar witnesses where all seven Portmanteau conditions hold
  simultaneously and where all seven fail simultaneously.

## Source correspondence

Corresponds to Section 2 ("The Portmanteau Theorem and Proof", `main.tex`, lines 58–183) of
`arXiv:2609.09689v1`:
* `\begin{portmanteautheorem}` (`main.tex`, lines 61–74):
  `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector_cdf`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_real`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_real_cdf`,
  `Papers.arxiv_2609_09689.portmanteau_tfae_polish`.
* Footnote 1 (`main.tex`, lines 66–68):
  `Papers.arxiv_2609_09689.exists_lipschitzWith_iff_exists_abs_sub_le`.
* Figure 1 (`main.tex`, lines 80–119) and `\begin{Proof}` (`main.tex`, lines 122–183):
  * `(i) => (ii)` (`main.tex`, lines 125–126): `Papers.arxiv_2609_09689.portmanteau_i_imp_ii`.
  * `(ii) => (iii)` (`main.tex`, line 127): `Papers.arxiv_2609_09689.portmanteau_ii_imp_iii`.
  * `(iii) => (v)` (`main.tex`, lines 128–141): `openSetLipApprox` and its API,
    `Papers.arxiv_2609_09689.portmanteau_iii_imp_v`.
  * `(v) => (vi)` (`main.tex`, lines 142–145): `Papers.arxiv_2609_09689.portmanteau_v_imp_vi`.
  * `(v) + (vi) => (vii)` (`main.tex`, lines 146–157):
    `Papers.arxiv_2609_09689.portmanteau_v_and_vi_imp_vii`.
  * `(vii) => (i)` (`main.tex`, lines 158–162): `portmanteau_vii_imp_i_real`,
    `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_randomVector`,
    `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_polish`, and
    `Papers.arxiv_2609_09689.upperOrthant_frontier_discrepancy_dim_two`.
  * `(ii) <=> (iv)` (`main.tex`, lines 163–181): `Papers.arxiv_2609_09689.portmanteau_ii_imp_iv` and
    `Papers.arxiv_2609_09689.portmanteau_iv_imp_ii`.

## Implementation notes

* Open-set Lipschitz approximants `openSetLipApprox G m x` are defined via `Metric.infEDist x Gᶜ`
  in `[0, ∞]` so that for `G = Set.univ` (`Gᶜ = ∅`) and `m > 0` they evaluate to `1`, matching the
  standard convention $\inf_{y \in \emptyset} d(y, x) = +\infty$.
* Expectations of arbitrary (possibly unbounded) nonnegative continuous functions in statement
  `(iv)` take values in `[0, ∞]` via `lintegral` and `ENNReal.ofReal`; both directions
  `(ii) => (iv)` (`portmanteau_ii_imp_iv`) and `(iv) => (ii)` (`portmanteau_iv_imp_ii`) of Figure 1
  are proved explicitly.

## Formalization notes

* The seven-statement Portmanteau Theorem itself (`\begin{portmanteautheorem}`, `main.tex`,
  lines 61–74) holds unconditionally in all dimensions. In step `(vii) => (i)` of the proof
  (`main.tex`, lines 158–162), the choice $A = (x, +\infty)$ with $\partial A = \{x\}$ and
  $P(X_n \le x) = 1 - P(X_n \in A)$ is specialized to dimension $d = 1$
  (`portmanteau_vii_imp_i_real`). For random vectors in $\mathbb{R}^d$ with $d \ge 2$, continuity of
  $t \mapsto P(X \le t)$ at $x$ and $P(X = x) = 0$ do not imply $P(X \in \partial A) = 0$ or
  $P(X \le x) = 1 - P(X \in A)$ for the strict upper orthant $A = \prod_{i=1}^d (x_i, +\infty)$
  (`upperOrthant_frontier_discrepancy_dim_two`). Applying `(vii)` directly to the closed lower
  orthant $\prod_{i=1}^d (-\infty, x_i]$ establishes `(vii) => (i)` in every dimension $d \ge 0$
  (`portmanteau_vii_imp_i_randomVector`). See `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_09689

/-! ### Private Measure-Theoretic and Order Helpers -/

private lemma integral_indicator_one_comp_aemeasurable {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P)
    {s : Set E} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (1 : E → ℝ) (X ω) ∂P = P.real {ω | X ω ∈ s} := by
  let Y : Ω → E := hX.mk X
  have hY_meas : Measurable Y := hX.measurable_mk
  have hXY : X =ᵐ[P] Y := hX.ae_eq_mk
  have hfun : (fun ω ↦ s.indicator (1 : E → ℝ) (X ω)) =ᵐ[P] (Y ⁻¹' s).indicator (1 : Ω → ℝ) := by
    filter_upwards [hXY] with ω hω
    by_cases hmem : Y ω ∈ s
    · simp [hω, hmem, Y]
    · simp [hω, hmem, Y]
  have hset : ({ω | X ω ∈ s} : Set Ω) =ᵐ[P] Y ⁻¹' s := by
    filter_upwards [hXY] with ω hω
    exact iff_of_eq (congrArg (· ∈ s) hω)
  rw [integral_congr_ae hfun, integral_indicator_one (hY_meas hs), measureReal_congr hset]

private lemma integrable_indicator_one_comp_aemeasurable {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : AEMeasurable X P)
    {s : Set E} (hs : MeasurableSet s) :
    Integrable (fun ω ↦ s.indicator (1 : E → ℝ) (X ω)) P := by
  let Y : Ω → E := hX.mk X
  have hfun : (Y ⁻¹' s).indicator (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ s.indicator (1 : E → ℝ) (X ω) := by
    filter_upwards [hX.ae_eq_mk] with ω hω
    by_cases hmem : Y ω ∈ s
    · simp [hω, hmem, Y]
    · simp [hω, hmem, Y]
  exact ((integrable_const (1 : ℝ)).indicator (hX.measurable_mk hs)).congr hfun

private lemma probReal_preimage_compl_eq_one_sub {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEMeasurable X P) {s : Set E} (hs : MeasurableSet s) :
    P.real {ω | X ω ∈ sᶜ} = 1 - P.real {ω | X ω ∈ s} := by
  have hmap1 : P.real {ω | X ω ∈ sᶜ} = (P.map X).real sᶜ :=
    (map_measureReal_apply_of_aemeasurable hX hs.compl).symm
  have hmap2 : P.real {ω | X ω ∈ s} = (P.map X).real s :=
    (map_measureReal_apply_of_aemeasurable hX hs).symm
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  rw [hmap1, hmap2, probReal_compl_eq_one_sub hs]

private lemma isBoundedUnder_ge_of_ge {u : ℕ → ℝ} {A : ℝ} (hA : ∀ n, A ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨A, eventually_map.2 (Eventually.of_forall hA)⟩

private lemma isBoundedUnder_le_of_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ n, u n ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨B, eventually_map.2 (Eventually.of_forall hB)⟩

private lemma isCoboundedUnder_ge_of_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ n, u n ≤ B) :
    IsCoboundedUnder (· ≥ ·) atTop u :=
  (isBoundedUnder_le_of_le hB).isCoboundedUnder_ge

private lemma isCoboundedUnder_le_of_ge {u : ℕ → ℝ} {A : ℝ} (hA : ∀ n, A ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  (isBoundedUnder_ge_of_ge hA).isCobounded_flip

private lemma liminf_const_sub_eq {u : ℕ → ℝ} {c A B : ℝ} (hA : ∀ n, A ≤ u n) (hB : ∀ n, u n ≤ B) :
    liminf (fun n ↦ c - u n) atTop = c - limsup u atTop := by
  have hanti : Antitone (fun t : ℝ ↦ c - t) := fun _ _ hab ↦ sub_le_sub_left hab c
  have hcont : ContinuousAt (fun t : ℝ ↦ c - t) (limsup u atTop) :=
    (continuous_const.sub continuous_id).continuousAt
  exact (hanti.map_limsup_of_continuousAt u hcont
    (isBoundedUnder_le_of_le hB) (isCoboundedUnder_le_of_ge hA)).symm

private lemma liminf_add_const_eq {u : ℕ → ℝ} {c A B : ℝ} (hA : ∀ n, A ≤ u n) (hB : ∀ n, u n ≤ B) :
    liminf (fun n ↦ u n + c) atTop = liminf u atTop + c := by
  have hmono : Monotone (fun t : ℝ ↦ t + c) := fun _ _ hab ↦ add_le_add_left hab c
  have hcont : ContinuousAt (fun t : ℝ ↦ t + c) (liminf u atTop) :=
    (continuous_id.add continuous_const).continuousAt
  exact (hmono.map_liminf_of_continuousAt u hcont
    (isCoboundedUnder_ge_of_le hB) (isBoundedUnder_ge_of_ge hA)).symm

private lemma integrable_of_continuous_bounded_comp {E Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → E} (hX : AEMeasurable X P) {g : E → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun ω ↦ g (X ω)) P :=
  (integrable_const M).mono' (hg.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM (X ω)))

/-! ### Lipschitz Open-Set Approximants -/

section OpenSetLipApprox

variable {E : Type*} [PseudoMetricSpace E]

/-- Extended-metric Lipschitz approximant `x ↦ (min 1 (m * Metric.infEDist x Gᶜ)).toReal` to the
indicator function of a set `G`. Using `Metric.infEDist` preserves the value `1` on `G = Set.univ`
for `m > 0`, where `Metric.infEDist x ∅ = ⊤`. -/
noncomputable def openSetLipApprox (G : Set E) (m : ℕ) (x : E) : ℝ :=
  (min 1 ((m : ℝ≥0∞) * Metric.infEDist x Gᶜ)).toReal

/-- Definitional unfolding of `ProbabilityTheory.openSetLipApprox`. -/
theorem openSetLipApprox_def (G : Set E) (m : ℕ) (x : E) :
    openSetLipApprox G m x = (min 1 ((m : ℝ≥0∞) * Metric.infEDist x Gᶜ)).toReal :=
  (rfl)

/-- At `m = 0`, `openSetLipApprox G 0 x` vanishes identically. -/
@[simp, grind =]
theorem openSetLipApprox_zero (G : Set E) (x : E) : openSetLipApprox G 0 x = 0 := by
  simp [openSetLipApprox_def]

/-- For positive `m`, `openSetLipApprox Set.univ m x` equals `1` everywhere. -/
theorem openSetLipApprox_univ_of_pos {m : ℕ} (hm : 0 < m) (x : E) :
    openSetLipApprox (Set.univ : Set E) m x = 1 := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [openSetLipApprox_def, ENNReal.mul_top hm0]

/-- Whenever `Gᶜ` is nonempty, `openSetLipApprox G m x` agrees with the real-distance truncation
`min 1 (m * Metric.infDist x Gᶜ)`. -/
theorem openSetLipApprox_eq_min_mul_infDist {G : Set E} (hne : Gᶜ.Nonempty) (m : ℕ) (x : E) :
    openSetLipApprox G m x = min 1 ((m : ℝ) * Metric.infDist x Gᶜ) := by
  have hfin : Metric.infEDist x Gᶜ ≠ ⊤ := Metric.infEDist_ne_top hne
  have hmul : (m : ℝ≥0∞) * Metric.infEDist x Gᶜ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hfin
  rw [openSetLipApprox_def, ENNReal.toReal_min ENNReal.one_ne_top hmul, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Metric.infDist]

/-- `openSetLipApprox G m x` is everywhere nonnegative. -/
theorem openSetLipApprox_nonneg (G : Set E) (m : ℕ) (x : E) : 0 ≤ openSetLipApprox G m x :=
  ENNReal.toReal_nonneg

/-- `openSetLipApprox G m x` is bounded above by `1`. -/
theorem openSetLipApprox_le_one (G : Set E) (m : ℕ) (x : E) : openSetLipApprox G m x ≤ 1 := by
  rw [openSetLipApprox_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

/-- `|openSetLipApprox G m x| ≤ 1` for every `G`, `m`, and `x`. -/
theorem abs_openSetLipApprox_le_one (G : Set E) (m : ℕ) (x : E) : |openSetLipApprox G m x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [openSetLipApprox_nonneg G m x], openSetLipApprox_le_one G m x⟩

/-- Pointwise domination `openSetLipApprox G m x ≤ G.indicator 1 x`. -/
theorem openSetLipApprox_le_indicator (G : Set E) (m : ℕ) (x : E) :
    openSetLipApprox G m x ≤ G.indicator (1 : E → ℝ) x := by
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact openSetLipApprox_le_one G m x
  · rw [indicator_of_notMem hx, openSetLipApprox_def,
      Metric.infEDist_zero_of_mem (mem_compl hx)]
    simp

/-- For every set `G` and `m : ℕ`, `openSetLipApprox G m` is `m`-Lipschitz. -/
theorem lipschitzWith_openSetLipApprox (G : Set E) (m : ℕ) :
    LipschitzWith m (openSetLipApprox G m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hfn : openSetLipApprox G 0 = fun _ ↦ (0 : ℝ) := funext (openSetLipApprox_zero G)
    rw [hfn]
    simpa only [Nat.cast_zero] using (LipschitzWith.const (α := E) (0 : ℝ))
  · rcases Gᶜ.eq_empty_or_nonempty with hemp | hne
    · have hG : G = Set.univ := compl_empty_iff.mp hemp
      have hfn : openSetLipApprox G m = fun _ ↦ (1 : ℝ) :=
        funext fun x ↦ hG ▸ openSetLipApprox_univ_of_pos hm x
      rw [hfn]
      exact (LipschitzWith.const (α := E) (1 : ℝ)).weaken (zero_le (a := (m : ℝ≥0)))
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [openSetLipApprox_eq_min_mul_infDist hne m x,
        openSetLipApprox_eq_min_mul_infDist hne m y, Real.dist_eq]
      have hmin :
          |min (1 : ℝ) ((m : ℝ) * Metric.infDist x Gᶜ) -
              min (1 : ℝ) ((m : ℝ) * Metric.infDist y Gᶜ)| ≤
            |(m : ℝ) * Metric.infDist x Gᶜ - (m : ℝ) * Metric.infDist y Gᶜ| := by
        rcases le_total 1 ((m : ℝ) * Metric.infDist x Gᶜ) with hx | hx <;>
        rcases le_total 1 ((m : ℝ) * Metric.infDist y Gᶜ) with hy | hy
        · simp [min_eq_left hx, min_eq_left hy]
        · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rw [min_eq_right hx, min_eq_right hy]
      have hlip := (Metric.lipschitz_infDist_pt Gᶜ).dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      calc |min (1 : ℝ) ((m : ℝ) * Metric.infDist x Gᶜ) -
              min (1 : ℝ) ((m : ℝ) * Metric.infDist y Gᶜ)|
          ≤ |(m : ℝ) * Metric.infDist x Gᶜ - (m : ℝ) * Metric.infDist y Gᶜ| := hmin
        _ = (m : ℝ) * |Metric.infDist x Gᶜ - Metric.infDist y Gᶜ| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ (m : ℝ) * dist x y := mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg m)
        _ = ((m : ℝ≥0) : ℝ) * dist x y := by simp

/-- For every set `G` and `m : ℕ`, `openSetLipApprox G m` is continuous. -/
theorem continuous_openSetLipApprox (G : Set E) (m : ℕ) : Continuous (openSetLipApprox G m) :=
  (lipschitzWith_openSetLipApprox G m).continuous

/-- For fixed `G` and `x`, `m ↦ openSetLipApprox G m x` is monotone nondecreasing. -/
theorem monotone_openSetLipApprox (G : Set E) (x : E) :
    Monotone (fun m ↦ openSetLipApprox G m x) := by
  intro i j hij
  dsimp only
  rw [openSetLipApprox_def, openSetLipApprox_def]
  have hfin : min 1 ((j : ℝ≥0∞) * Metric.infEDist x Gᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  refine ENNReal.toReal_mono hfin (min_le_min_left 1 ?_)
  exact mul_le_mul_left (Nat.cast_le (α := ℝ≥0∞).mpr hij) _

/-- For every open set `G` and point `x`, `openSetLipApprox G m x` converges to `G.indicator 1 x`
as `m → ∞`. -/
theorem tendsto_openSetLipApprox_indicator {G : Set E} (hG : IsOpen G) (x : E) :
    Tendsto (fun m ↦ openSetLipApprox G m x) atTop (𝓝 (G.indicator (1 : E → ℝ) x)) := by
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx, Pi.one_apply]
    rcases Gᶜ.eq_empty_or_nonempty with hemp | hne
    · have hG_univ : G = Set.univ := compl_empty_iff.mp hemp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hG_univ ▸ openSetLipApprox_univ_of_pos hm x).symm
    · have hpos : 0 < Metric.infDist x Gᶜ :=
        (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈(Metric.infDist x Gᶜ)⁻¹⌉₊] with m hm
      rw [openSetLipApprox_eq_min_mul_infDist hne m x]
      have hle : 1 ≤ (m : ℝ) * Metric.infDist x Gᶜ := by
        have h1 : (Metric.infDist x Gᶜ)⁻¹ ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
        calc (1 : ℝ) = (Metric.infDist x Gᶜ)⁻¹ * Metric.infDist x Gᶜ :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ (m : ℝ) * Metric.infDist x Gᶜ := mul_le_mul_of_nonneg_right h1 hpos.le
      exact (min_eq_left hle).symm
  · rw [indicator_of_notMem hx]
    have hzero (m : ℕ) : openSetLipApprox G m x = 0 := by
      rw [openSetLipApprox_def, Metric.infEDist_zero_of_mem (mem_compl hx)]
      simp
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Equivalence between `∃ K : ℝ≥0, LipschitzWith K g` and the classical real-constant Lipschitz
inequality `∃ K : ℝ, ∀ x y, |g x - g y| ≤ K * dist x y` for real-valued functions on a
pseudometric space. -/
theorem exists_lipschitzWith_iff_exists_abs_sub_le {g : E → ℝ} :
    (∃ K : ℝ≥0, LipschitzWith K g) ↔ ∃ K : ℝ, ∀ x y, |g x - g y| ≤ K * dist x y := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun x y ↦ ?_⟩
    simpa only [Real.dist_eq] using hK.dist_le_mul x y
  · rintro ⟨K, hK⟩
    refine ⟨⟨max K 0, le_max_right K 0⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hK x y).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) dist_nonneg)

end OpenSetLipApprox

/-! ### Individual Implications in the Cyclic Proof -/

section IndividualImplications

/-- Convergence in distribution on a Polish Borel space implies convergence of expectations of all
bounded continuous real-valued functions, proved via Skorokhod's representation theorem and the
bounded convergence theorem. -/
theorem portmanteau_i_imp_ii
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (h : TendstoInDistribution X_n atTop X P P₀) :
    ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)) := by
  obtain ⟨Ω', _, P', _, Y_n, Y, hYn_meas, hY_meas, hId_n, hId, hae⟩ :=
    skorokhod_representation_tendstoInDistribution h
  intro g hg ⟨M, hM⟩
  have hae_g : ∀ᵐ ω ∂P', Tendsto (fun n ↦ g (Y_n n ω)) atTop (𝓝 (g (Y ω))) :=
    hae.mono fun ω hω ↦ (hg.tendsto (Y ω)).comp hω
  have hconv := bounded_convergence_integral
    (fun n ↦ (hg.measurable.comp (hYn_meas n)).aemeasurable)
    (fun n ω ↦ hM (Y_n n ω)) hae_g
  have hEq_n (n : ℕ) : ∫ ω, g (Y_n n ω) ∂P' = ∫ ω, g (X_n n ω) ∂(P n) :=
    ((hId_n n).comp hg.measurable).integral_eq
  have hEq : ∫ ω, g (Y ω) ∂P' = ∫ ω, g (X ω) ∂P₀ :=
    (hId.comp hg.measurable).integral_eq
  rw [← hEq]
  exact hconv.congr hEq_n

/-- Convergence of expectations over all bounded continuous functions implies convergence over the
subclass of bounded continuous Lipschitz functions. -/
theorem portmanteau_ii_imp_iii
    {E : Type*} [PseudoMetricSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (h : ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀))) :
    ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)) :=
  fun g hg hbd _ ↦ h g hg hbd

/-- Convergence of expectations of all bounded continuous Lipschitz functions implies the lower
limit inequality `P₀.real {X ∈ G} ≤ liminf (P n).real {X_n ∈ G}` for every open set `G`, proved by
monotone approximation via `openSetLipApprox` and the monotone convergence theorem. -/
theorem portmanteau_iii_imp_v
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (h : ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀))) :
    ∀ G : Set E, IsOpen G →
      P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop := by
  intro G hG
  have hprob_nonneg (n : ℕ) : 0 ≤ (P n).real {ω | X_n n ω ∈ G} := measureReal_nonneg
  have hprob_le_one (n : ℕ) : (P n).real {ω | X_n n ω ∈ G} ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hstep (m : ℕ) :
      ∫ ω, openSetLipApprox G m (X ω) ∂P₀ ≤
        liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop := by
    have hconv := h (openSetLipApprox G m) (continuous_openSetLipApprox G m)
      ⟨1, abs_openSetLipApprox_le_one G m⟩ ⟨m, lipschitzWith_openSetLipApprox G m⟩
    have hle_n (n : ℕ) :
        ∫ ω, openSetLipApprox G m (X_n n ω) ∂(P n) ≤ (P n).real {ω | X_n n ω ∈ G} := by
      rw [← integral_indicator_one_comp_aemeasurable (hXn n) hG.measurableSet]
      exact integral_mono
        (integrable_of_continuous_bounded_comp (hXn n) (continuous_openSetLipApprox G m)
          (abs_openSetLipApprox_le_one G m))
        (integrable_indicator_one_comp_aemeasurable (hXn n) hG.measurableSet)
        (fun ω ↦ openSetLipApprox_le_indicator G m (X_n n ω))
    have hgm_nonneg (n : ℕ) : 0 ≤ ∫ ω, openSetLipApprox G m (X_n n ω) ∂(P n) :=
      integral_nonneg fun ω ↦ openSetLipApprox_nonneg G m (X_n n ω)
    rw [← hconv.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hle_n)
      (isBoundedUnder_ge_of_ge hgm_nonneg) (isCoboundedUnder_ge_of_le hprob_le_one)
  have hmct := (monotone_convergence_integral
    (fun m ↦ (continuous_openSetLipApprox G m).measurable.comp_aemeasurable hX)
    (fun m ω ↦ openSetLipApprox_nonneg G m (X ω))
    (fun ω ↦ monotone_openSetLipApprox G (X ω))
    (fun ω ↦ tendsto_openSetLipApprox_indicator hG (X ω))
    (integrable_indicator_one_comp_aemeasurable hX hG.measurableSet)).2
  rw [integral_indicator_one_comp_aemeasurable hX hG.measurableSet] at hmct
  exact le_of_tendsto' hmct hstep

/-- The open-set lower limit inequality implies the closed-set upper limit inequality by taking
complements of closed sets. -/
theorem portmanteau_v_imp_vi
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (h : ∀ G : Set E, IsOpen G →
      P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop) :
    ∀ K : Set E, IsClosed K →
      limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K} := by
  intro K hK
  have hv := h Kᶜ hK.isOpen_compl
  rw [probReal_preimage_compl_eq_one_sub hX hK.measurableSet] at hv
  simp_rw [fun n ↦ probReal_preimage_compl_eq_one_sub (hXn n) hK.measurableSet] at hv
  rw [liminf_const_sub_eq (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)] at hv
  linarith

/-- Together, the open-set lower limit inequality and closed-set upper limit inequality imply
convergence of probabilities on every Borel set whose topological boundary has zero limit
probability. -/
theorem portmanteau_v_and_vi_imp_vii
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hv : ∀ G : Set E, IsOpen G →
      P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop)
    (hvi : ∀ K : Set E, IsClosed K →
      limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K}) :
    ∀ A : Set E, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
      Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A})) := by
  intro A _ hfr
  have hcl_le_int : P₀.real {ω | X ω ∈ closure A} ≤ P₀.real {ω | X ω ∈ interior A} := by
    have hsub : {ω | X ω ∈ closure A} ⊆ {ω | X ω ∈ interior A} ∪ {ω | X ω ∈ frontier A} := by
      intro ω hω
      by_cases hint : X ω ∈ interior A
      · exact Or.inl hint
      · exact Or.inr ⟨hω, hint⟩
    calc P₀.real {ω | X ω ∈ closure A}
        ≤ P₀.real ({ω | X ω ∈ interior A} ∪ {ω | X ω ∈ frontier A}) := measureReal_mono hsub
      _ ≤ P₀.real {ω | X ω ∈ interior A} + P₀.real {ω | X ω ∈ frontier A} :=
          measureReal_union_le _ _
      _ = P₀.real {ω | X ω ∈ interior A} := by rw [hfr, add_zero]
  have hint_le_A : P₀.real {ω | X ω ∈ interior A} ≤ P₀.real {ω | X ω ∈ A} :=
    measureReal_mono fun _ hω ↦ interior_subset (s := A) hω
  have hA_le_cl : P₀.real {ω | X ω ∈ A} ≤ P₀.real {ω | X ω ∈ closure A} :=
    measureReal_mono fun _ hω ↦ subset_closure (s := A) hω
  have hint_eq : P₀.real {ω | X ω ∈ interior A} = P₀.real {ω | X ω ∈ A} :=
    le_antisymm hint_le_A (hA_le_cl.trans hcl_le_int)
  have hcl_eq : P₀.real {ω | X ω ∈ closure A} = P₀.real {ω | X ω ∈ A} :=
    le_antisymm (hcl_le_int.trans hint_le_A) hA_le_cl
  have hle_liminf :
      P₀.real {ω | X ω ∈ A} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop := by
    calc P₀.real {ω | X ω ∈ A}
        = P₀.real {ω | X ω ∈ interior A} := hint_eq.symm
      _ ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ interior A}) atTop :=
          hv (interior A) isOpen_interior
      _ ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop :=
          liminf_le_liminf
            (Eventually.of_forall fun _ ↦ measureReal_mono fun _ hω ↦ interior_subset (s := A) hω)
            (isBoundedUnder_ge_of_ge fun _ ↦ measureReal_nonneg)
            (isCoboundedUnder_ge_of_le fun _ ↦
              (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hlimsup_le :
      limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop ≤ P₀.real {ω | X ω ∈ A} := by
    calc limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop
        ≤ limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ closure A}) atTop :=
          limsup_le_limsup
            (Eventually.of_forall fun _ ↦ measureReal_mono fun _ hω ↦ subset_closure (s := A) hω)
            (isCoboundedUnder_le_of_ge fun _ ↦ measureReal_nonneg)
            (isBoundedUnder_le_of_le fun _ ↦
              (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
      _ ≤ P₀.real {ω | X ω ∈ closure A} := hvi (closure A) isClosed_closure
      _ = P₀.real {ω | X ω ∈ A} := hcl_eq
  exact tendsto_of_le_liminf_of_limsup_le hle_liminf hlimsup_le
    (isBoundedUnder_le_of_le fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    (isBoundedUnder_ge_of_ge fun _ ↦ measureReal_nonneg)

/-- On the real line, convergence of probabilities on continuity sets implies convergence in
distribution via the open upper ray `A = (x, +∞)` with boundary `{x}` and complement `(-∞, x]`. -/
theorem portmanteau_vii_imp_i_real
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → ℝ} {X : Ω₀ → ℝ}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hvii : ∀ A : Set ℝ, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
      Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))) :
    TendstoInDistribution X_n atTop X P P₀ := by
  rw [tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hXn hX]
  intro x hx
  have _ : IsProbabilityMeasure (P₀.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hsingle : (P₀.map X) {x} = 0 := (Measure.continuousAt_cdf_iff (P₀.map X) x).mp hx
  have hfr : P₀.real {ω | X ω ∈ frontier (Ioi x)} = 0 := by
    rw [frontier_Ioi, show {ω | X ω ∈ ({x} : Set ℝ)} = X ⁻¹' {x} from rfl,
      ← map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton x),
      measureReal_def, hsingle, ENNReal.toReal_zero]
  have hIoi := hvii (Ioi x) measurableSet_Ioi hfr
  have hcdf_n (n : ℕ) : cdf ((P n).map (X_n n)) x = 1 - (P n).real {ω | X_n n ω ∈ Ioi x} := by
    have _ : IsProbabilityMeasure ((P n).map (X_n n)) :=
      (Measure.isProbabilityMeasure_map_iff (hXn n)).2 inferInstance
    rw [cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      map_measureReal_apply_of_aemeasurable (hXn n) measurableSet_Ioi]
    rfl
  have hcdf_0 : cdf (P₀.map X) x = 1 - P₀.real {ω | X ω ∈ Ioi x} := by
    rw [cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
    rfl
  simp_rw [hcdf_n, hcdf_0]
  exact tendsto_const_nhds.sub hIoi

/-- For `EuclideanSpace ℝ (Fin d)`-valued random vectors, convergence of probabilities on continuity
sets implies convergence in distribution by applying the hypothesis to the closed lower orthant
`lowerOrthant x` at every continuity point `x` of `multivariateCdf (P₀.map X)`. -/
theorem portmanteau_vii_imp_i_randomVector {d : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hvii : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P₀.real {ω | X ω ∈ frontier A} = 0 →
      Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))) :
    TendstoInDistribution X_n atTop X P P₀ := by
  rw [tendstoInDistribution_iff_forall_continuousAt_tendsto_multivariateCdf hXn hX]
  intro x hx
  have _ : IsProbabilityMeasure (P₀.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hfr_map : (P₀.map X) (frontier (lowerOrthant x)) = 0 :=
    measure_frontier_lowerOrthant_eq_zero_of_continuousAt_multivariateCdf (P₀.map X) hx
  have hfr : P₀.real {ω | X ω ∈ frontier (lowerOrthant x)} = 0 := by
    rw [show {ω | X ω ∈ frontier (lowerOrthant x)} = X ⁻¹' frontier (lowerOrthant x) from rfl,
      ← map_measureReal_apply_of_aemeasurable hX isClosed_frontier.measurableSet,
      measureReal_def, hfr_map, ENNReal.toReal_zero]
  have hconv := hvii (lowerOrthant x) (measurableSet_lowerOrthant x) hfr
  have hEq_n (n : ℕ) : (P n).real {ω | X_n n ω ∈ lowerOrthant x} =
      multivariateCdf ((P n).map (X_n n)) x := by
    rw [multivariateCdf_map (hXn n) x]
    congr 1
    ext ω
    exact mem_lowerOrthant_iff
  have hEq : P₀.real {ω | X ω ∈ lowerOrthant x} = multivariateCdf (P₀.map X) x := by
    rw [multivariateCdf_map hX x]
    congr 1
    ext ω
    exact mem_lowerOrthant_iff
  rw [← hEq]
  exact hconv.congr hEq_n

/-- **Two-dimensional upper-orthant discrepancy witness.** On `P_unif = volume.restrict (Ioo 0 1)`,
the measurable atomless planar random vector `X ω = (0, 1 + ω)` satisfies `P_unif.real {X = z} = 0`
for every `z`, `multivariateCdf (P_unif.map X)` is continuous at `x = 0`, and
`P_unif.real {X ∈ frontier (lowerOrthant x)} = 0`, yet
`P_unif.real {X ∈ frontier (upperOrthant x)} = 1` and
`P_unif.real {X ∈ lowerOrthant x} ≠ 1 - P_unif.real {X ∈ upperOrthant x}`. -/
theorem upperOrthant_frontier_discrepancy_dim_two :
    let P_unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 + ω]
    let x : EuclideanSpace ℝ (Fin 2) := 0
    IsProbabilityMeasure P_unif ∧
    Measurable X ∧
    (∀ z, P_unif.real {ω | X ω = z} = 0) ∧
    ContinuousAt (multivariateCdf (P_unif.map X)) x ∧
    P_unif.real {ω | X ω ∈ frontier (lowerOrthant x)} = 0 ∧
    P_unif.real {ω | X ω ∈ frontier (upperOrthant x)} = 1 ∧
    P_unif.real {ω | X ω ∈ lowerOrthant x} ≠ 1 - P_unif.real {ω | X ω ∈ upperOrthant x} := by
  intro P_unif X x
  have hP : IsProbabilityMeasure P_unif := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hX_cont : Continuous X :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hX_meas : Measurable X := hX_cont.measurable
  have hX0 (ω : ℝ) : X ω 0 = 0 := rfl
  have hX1 (ω : ℝ) : X ω 1 = 1 + ω := rfl
  refine ⟨hP, hX_meas, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsub : {ω : ℝ | X ω = z} ⊆ {z 1 - 1} := fun ω hω ↦ by
      have h1 : 1 + ω = z 1 := by
        simpa [hX1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hω
      exact mem_singleton_iff.mpr (by linarith)
    have hnull : P_unif {ω : ℝ | X ω = z} = 0 :=
      measure_mono_null hsub <| nonpos_iff_eq_zero.mp <|
        (Measure.restrict_apply_le (Ioo (0 : ℝ) 1) {z 1 - 1}).trans_eq (measure_singleton _)
    simp [measureReal_def, hnull]
  · have hzero_on : ∀ y : EuclideanSpace ℝ (Fin 2), y 1 < 1 →
        multivariateCdf (P_unif.map X) y = 0 := by
      intro y hy1
      rw [multivariateCdf_map hX_meas.aemeasurable, measureReal_def,
        Measure.restrict_apply' measurableSet_Ioo]
      have hempty : {ω : ℝ | ∀ i, X ω i ≤ y i} ∩ Ioo (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨hω_le, hω_Ioo⟩ ↦ by
          linarith [hω_le 1, hX1 ω, hω_Ioo.1]
      rw [hempty]
      simp
    have hopen : IsOpen ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Iio (1 : ℝ)) :=
      isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1)
    have hmem : x ∈ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Iio (1 : ℝ) := by simp [x]
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with y hy using (hzero_on y hy).symm
  · rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
    have hempty : {ω : ℝ | X ω ∈ frontier (lowerOrthant x)} ∩ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hω_fr, hω_Ioo⟩ ↦ by
        rw [mem_ofPred, frontier_lowerOrthant] at hω_fr
        have hle : X ω 1 ≤ 0 := by simpa [x] using (mem_lowerOrthant_iff.mp hω_fr.1) 1
        linarith [hX1 ω, hω_Ioo.1]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  · rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
    have hinter : {ω : ℝ | X ω ∈ frontier (upperOrthant x)} ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      refine Set.inter_eq_right.mpr fun ω hω ↦ ?_
      rw [mem_ofPred, frontier_upperOrthant, Set.mem_sdiff, mem_ofPred, mem_upperOrthant_iff]
      refine ⟨fun i ↦ ?_, fun hup ↦ (lt_irrefl (0 : ℝ)) (by simpa [x, hX0] using hup 0)⟩
      fin_cases i
      · simp [x, hX0]
      · simp only [Fin.mk_one, x, PiLp.zero_apply, hX1]
        linarith [hω.1]
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have hlow : P_unif.real {ω : ℝ | X ω ∈ lowerOrthant x} = 0 := by
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
      have hempty : {ω : ℝ | X ω ∈ lowerOrthant x} ∩ Ioo (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨hω_le, hω_Ioo⟩ ↦ by
          have hle : X ω 1 ≤ 0 := by simpa [x] using (mem_lowerOrthant_iff.mp hω_le) 1
          linarith [hX1 ω, hω_Ioo.1]
      rw [hempty]
      simp
    have hupp : P_unif.real {ω : ℝ | X ω ∈ upperOrthant x} = 0 := by
      have hempty : {ω : ℝ | X ω ∈ upperOrthant x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦
          (lt_irrefl (0 : ℝ)) (by simpa [x, hX0] using (mem_upperOrthant_iff.mp hω) 0)
      rw [hempty, measureReal_empty]
    rw [hlow, hupp, sub_zero]
    exact zero_ne_one

/-- On any pseudometrizable Borel space (in particular any Polish space), convergence of
probabilities on continuity sets implies convergence in distribution. -/
theorem portmanteau_vii_imp_i_polish
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hvii : ∀ A : Set E, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
      Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))) :
    TendstoInDistribution X_n atTop X P P₀ := by
  have _ : ∀ n, IsProbabilityMeasure ((P n).map (X_n n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hXn n)).2 inferInstance
  have _ : IsProbabilityMeasure (P₀.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hvii_enn : ∀ {A : Set E}, MeasurableSet A → (P₀.map X) (frontier A) = 0 →
      Tendsto (fun n ↦ ((P n).map (X_n n)) A) atTop (𝓝 ((P₀.map X) A)) := by
    intro A hA hfr
    have hfr_real : P₀.real {ω | X ω ∈ frontier A} = 0 := by
      rw [show {ω | X ω ∈ frontier A} = X ⁻¹' frontier A from rfl,
        ← map_measureReal_apply_of_aemeasurable hX isClosed_frontier.measurableSet,
        measureReal_def, hfr, ENNReal.toReal_zero]
    have hreal := hvii A hA hfr_real
    have hconv := ENNReal.tendsto_ofReal hreal
    refine hconv.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
    · rw [show {ω | X_n n ω ∈ A} = (X_n n) ⁻¹' A from rfl,
        ← map_measureReal_apply_of_aemeasurable (hXn n) hA,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)]
    · rw [show {ω | X ω ∈ A} = X ⁻¹' A from rfl,
        ← map_measureReal_apply_of_aemeasurable hX hA,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)]
  refine ⟨hXn, hX, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  exact limsup_measure_closed_le_of_forall_tendsto_measure hvii_enn F hF

/-- Convergence of expectations of all bounded continuous functions implies the `[0, ∞]` lower
limit inequality for all nonnegative continuous functions, proved by truncation `min (g x) M` and
the monotone convergence theorem. -/
theorem portmanteau_ii_imp_iv
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hii : ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀))) :
    ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop := by
  intro g hg hg0
  have hstep (M : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (min (g (X ω)) (M : ℝ)) ∂P₀) ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop := by
    let gM : E → ℝ := fun x ↦ min (g x) (M : ℝ)
    have hgM_cont : Continuous gM := hg.min continuous_const
    have hgM_nonneg (x : E) : 0 ≤ gM x := le_min (hg0 x) (Nat.cast_nonneg M)
    have hgM_bd (x : E) : |gM x| ≤ (M : ℝ) := by
      rw [abs_of_nonneg (hgM_nonneg x)]
      exact min_le_right _ _
    have hconv := ENNReal.tendsto_ofReal (hii gM hgM_cont ⟨M, hgM_bd⟩)
    have hEq_n (n : ℕ) :
        ENNReal.ofReal (∫ ω, gM (X_n n ω) ∂(P n)) = ∫⁻ ω, ENNReal.ofReal (gM (X_n n ω)) ∂(P n) :=
      ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_bounded_comp (hXn n) hgM_cont hgM_bd)
        (Eventually.of_forall fun ω ↦ hgM_nonneg (X_n n ω))
    have hEq :
        ENNReal.ofReal (∫ ω, gM (X ω) ∂P₀) = ∫⁻ ω, ENNReal.ofReal (gM (X ω)) ∂P₀ :=
      ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_bounded_comp hX hgM_cont hgM_bd)
        (Eventually.of_forall fun ω ↦ hgM_nonneg (X ω))
    simp_rw [hEq_n, hEq] at hconv
    rw [← hconv.liminf_eq]
    exact liminf_le_liminf <| Eventually.of_forall fun n ↦
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hmct : Tendsto (fun M : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (min (g (X ω)) (M : ℝ)) ∂P₀)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀)) := by
    refine monotone_convergence_lintegral_ofReal
      (fun M ↦ (hg.min continuous_const).measurable.comp_aemeasurable hX)
      (fun M ω ↦ le_min (hg0 (X ω)) (Nat.cast_nonneg M))
      (fun ω _ _ hij ↦ min_le_min_left (g (X ω)) (Nat.cast_le.mpr hij))
      (fun ω ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈g (X ω)⌉₊] with M hM
    exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))).symm
  exact le_of_tendsto' hmct hstep

/-- The `[0, ∞]` lower limit inequality for all nonnegative continuous functions implies
convergence of real-valued expectations for all bounded continuous functions by applying the
inequality to the shifted nonnegative continuous functions `g + M'` and `M' - g`. -/
theorem portmanteau_iv_imp_ii
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hiv : ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop) :
    ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)) := by
  have hreal_liminf {h : E → ℝ} (hh : Continuous h) (hh0 : ∀ x, 0 ≤ h x)
      {B : ℝ} (hhB : ∀ x, h x ≤ B) :
      ∫ ω, h (X ω) ∂P₀ ≤ liminf (fun n ↦ ∫ ω, h (X_n n ω) ∂(P n)) atTop := by
    have hh_abs (x : E) : |h x| ≤ B := by
      rw [abs_of_nonneg (hh0 x)]
      exact hhB x
    have h_iv := hiv h hh hh0
    have hEq_n (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (h (X_n n ω)) ∂(P n) = ENNReal.ofReal (∫ ω, h (X_n n ω) ∂(P n)) :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_bounded_comp (hXn n) hh hh_abs)
        (Eventually.of_forall fun ω ↦ hh0 (X_n n ω))).symm
    have hEq : ∫⁻ ω, ENNReal.ofReal (h (X ω)) ∂P₀ = ENNReal.ofReal (∫ ω, h (X ω) ∂P₀) :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_bounded_comp hX hh hh_abs)
        (Eventually.of_forall fun ω ↦ hh0 (X ω))).symm
    simp_rw [hEq_n, hEq] at h_iv
    have h0_n (n : ℕ) : 0 ≤ ∫ ω, h (X_n n ω) ∂(P n) := integral_nonneg fun ω ↦ hh0 (X_n n ω)
    have hB_n (n : ℕ) : ∫ ω, h (X_n n ω) ∂(P n) ≤ B := by
      calc ∫ ω, h (X_n n ω) ∂(P n)
          ≤ ∫ _, B ∂(P n) := integral_mono
            (integrable_of_continuous_bounded_comp (hXn n) hh hh_abs) (integrable_const B)
            (fun ω ↦ hhB (X_n n ω))
        _ = B := by simp
    have hmap : liminf (fun n ↦ ENNReal.ofReal (∫ ω, h (X_n n ω) ∂(P n))) atTop =
        ENNReal.ofReal (liminf (fun n ↦ ∫ ω, h (X_n n ω) ∂(P n)) atTop) :=
      (ENNReal.ofReal_mono.map_liminf_of_continuousAt
        (fun n ↦ ∫ ω, h (X_n n ω) ∂(P n)) ENNReal.continuous_ofReal.continuousAt
        (isCoboundedUnder_ge_of_le hB_n) (isBoundedUnder_ge_of_ge h0_n)).symm
    rw [hmap] at h_iv
    have hlim_nonneg : 0 ≤ liminf (fun n ↦ ∫ ω, h (X_n n ω) ∂(P n)) atTop :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le hB_n) (Eventually.of_forall h0_n)
    exact (ENNReal.ofReal_le_ofReal_iff hlim_nonneg).mp h_iv
  intro g hg ⟨M, hM⟩
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM' (x : E) : |g x| ≤ M' := (hM x).trans (le_max_left M 0)
  have hg_lo (x : E) : -M' ≤ g x := (abs_le.mp (hM' x)).1
  have hg_hi (x : E) : g x ≤ M' := (abs_le.mp (hM' x)).2
  have hg_int_n (n : ℕ) : Integrable (fun ω ↦ g (X_n n ω)) (P n) :=
    integrable_of_continuous_bounded_comp (hXn n) hg hM'
  have hg_int : Integrable (fun ω ↦ g (X ω)) P₀ :=
    integrable_of_continuous_bounded_comp hX hg hM'
  have hint_lo (n : ℕ) : -M' ≤ ∫ ω, g (X_n n ω) ∂(P n) := by
    calc -M' = ∫ _, (-M') ∂(P n) := by simp
      _ ≤ ∫ ω, g (X_n n ω) ∂(P n) :=
          integral_mono (integrable_const (-M')) (hg_int_n n) fun ω ↦ hg_lo (X_n n ω)
  have hint_hi (n : ℕ) : ∫ ω, g (X_n n ω) ∂(P n) ≤ M' := by
    calc ∫ ω, g (X_n n ω) ∂(P n)
        ≤ ∫ _, M' ∂(P n) :=
          integral_mono (hg_int_n n) (integrable_const M') fun ω ↦ hg_hi (X_n n ω)
      _ = M' := by simp
  have hle_liminf :
      ∫ ω, g (X ω) ∂P₀ ≤ liminf (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop := by
    have h1 := hreal_liminf (h := fun x ↦ g x + M') (hg.add continuous_const)
      (fun x ↦ by linarith [hg_lo x]) (B := 2 * M') (fun x ↦ by linarith [hg_hi x])
    have hEq : ∫ ω, (g (X ω) + M') ∂P₀ = (∫ ω, g (X ω) ∂P₀) + M' := by
      rw [integral_add hg_int (integrable_const M'), integral_const]
      simp
    have hEq_n (n : ℕ) :
        ∫ ω, (g (X_n n ω) + M') ∂(P n) = (∫ ω, g (X_n n ω) ∂(P n)) + M' := by
      rw [integral_add (hg_int_n n) (integrable_const M'), integral_const]
      simp
    simp_rw [hEq, hEq_n] at h1
    rw [liminf_add_const_eq hint_lo hint_hi] at h1
    linarith
  have hlimsup_le :
      limsup (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop ≤ ∫ ω, g (X ω) ∂P₀ := by
    have h2 := hreal_liminf (h := fun x ↦ M' - g x) (continuous_const.sub hg)
      (fun x ↦ by linarith [hg_hi x]) (B := 2 * M') (fun x ↦ by linarith [hg_lo x])
    have hEq : ∫ ω, (M' - g (X ω)) ∂P₀ = M' - ∫ ω, g (X ω) ∂P₀ := by
      rw [integral_sub (integrable_const M') hg_int, integral_const]
      simp
    have hEq_n (n : ℕ) :
        ∫ ω, (M' - g (X_n n ω)) ∂(P n) = M' - ∫ ω, g (X_n n ω) ∂(P n) := by
      rw [integral_sub (integrable_const M') (hg_int_n n), integral_const]
      simp
    simp_rw [hEq, hEq_n] at h2
    rw [liminf_const_sub_eq hint_lo hint_hi] at h2
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hle_liminf hlimsup_le
    (isBoundedUnder_le_of_le hint_hi) (isBoundedUnder_ge_of_ge hint_lo)

end IndividualImplications

/-! ### Seven-Statement Portmanteau Theorems -/

section MainPortmanteauTheorems

private theorem portmanteau_tfae_of_vii_imp_i
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀)
    (hvii_i : (∀ A : Set E, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))) →
      TendstoInDistribution X_n atTop X P P₀) :
    List.TFAE [
      TendstoInDistribution X_n atTop X P P₀,
      ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set E, IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set E, IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set E, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] := by
  tfae_have 1 → 2 := portmanteau_i_imp_ii
  tfae_have 2 → 3 := portmanteau_ii_imp_iii
  tfae_have 3 → 5 := portmanteau_iii_imp_v hXn hX
  tfae_have 5 → 6 := portmanteau_v_imp_vi hXn hX
  tfae_have 6 → 5 := fun hvi G hG ↦ by
    have hcompl := hvi Gᶜ hG.isClosed_compl
    rw [probReal_preimage_compl_eq_one_sub hX hG.measurableSet] at hcompl
    simp_rw [fun n ↦ probReal_preimage_compl_eq_one_sub (hXn n) hG.measurableSet] at hcompl
    have hlim : limsup (fun n ↦ 1 - (P n).real {ω | X_n n ω ∈ G}) atTop =
        1 - liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop := by
      have hanti : Antitone (fun t : ℝ ↦ 1 - t) := fun _ _ hab ↦ sub_le_sub_left hab 1
      exact (hanti.map_liminf_of_continuousAt (fun n ↦ (P n).real {ω | X_n n ω ∈ G})
        (continuous_const.sub continuous_id).continuousAt
        (isCoboundedUnder_ge_of_le fun _ ↦
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
        (isBoundedUnder_ge_of_ge fun _ ↦ measureReal_nonneg)).symm
    rw [hlim] at hcompl
    linarith
  tfae_have 5 → 7 := fun hv ↦ portmanteau_v_and_vi_imp_vii hv (portmanteau_v_imp_vi hXn hX hv)
  tfae_have 7 → 1 := hvii_i
  tfae_have 2 → 4 := portmanteau_ii_imp_iv hXn hX
  tfae_have 4 → 2 := portmanteau_iv_imp_ii hXn hX
  tfae_finish

/-- **Seven-statement Portmanteau theorem for random vectors.** For sequences of almost-everywhere
measurable `EuclideanSpace ℝ (Fin d)`-valued random vectors `X_n` and `X` on probability spaces,
convergence in distribution is equivalent to expectation convergence for bounded continuous
functions, expectation convergence for bounded continuous Lipschitz functions, the `[0, ∞]` lower
limit inequality for nonnegative continuous functions, the open-set lower limit inequality, the
closed-set upper limit inequality, and probability convergence on continuity sets. -/
theorem portmanteau_tfae_randomVector {d : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀) :
    List.TFAE [
      TendstoInDistribution X_n atTop X P P₀,
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set (EuclideanSpace ℝ (Fin d)), IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] :=
  portmanteau_tfae_of_vii_imp_i hXn hX (portmanteau_vii_imp_i_randomVector hXn hX)

/-- **Seven-statement Portmanteau theorem for random vectors (joint distribution function form).**
Equivalent formulation of `portmanteau_tfae_randomVector` expressing convergence in distribution
directly via pointwise convergence of `multivariateCdf` at all continuity points of the limit. -/
theorem portmanteau_tfae_randomVector_cdf {d : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀) :
    List.TFAE [
      ∀ x : EuclideanSpace ℝ (Fin d), ContinuousAt (multivariateCdf (P₀.map X)) x →
        Tendsto (fun n ↦ multivariateCdf ((P n).map (X_n n)) x) atTop
          (𝓝 (multivariateCdf (P₀.map X) x)),
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set (EuclideanSpace ℝ (Fin d)), IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] := by
  have h := portmanteau_tfae_randomVector hXn hX
  rwa [tendstoInDistribution_iff_forall_continuousAt_tendsto_multivariateCdf hXn hX] at h

/-- **Seven-statement Portmanteau theorem for real random variables.** Equivalence of the seven
Portmanteau characterizations for sequences of almost-everywhere measurable real-valued random
variables, closing the cycle via the upper-ray argument `portmanteau_vii_imp_i_real`. -/
theorem portmanteau_tfae_real
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → ℝ} {X : Ω₀ → ℝ}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀) :
    List.TFAE [
      TendstoInDistribution X_n atTop X P P₀,
      ∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set ℝ, IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set ℝ, IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set ℝ, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] :=
  portmanteau_tfae_of_vii_imp_i hXn hX (portmanteau_vii_imp_i_real hXn hX)

/-- **Seven-statement Portmanteau theorem for real random variables (distribution function form).**
Equivalent formulation of `portmanteau_tfae_real` expressing convergence in distribution directly
via pointwise convergence of `cdf` at all continuity points of the limit. -/
theorem portmanteau_tfae_real_cdf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → ℝ} {X : Ω₀ → ℝ}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀) :
    List.TFAE [
      ∀ x : ℝ, ContinuousAt (cdf (P₀.map X)) x →
        Tendsto (fun n ↦ cdf ((P n).map (X_n n)) x) atTop (𝓝 (cdf (P₀.map X) x)),
      ∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : ℝ → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set ℝ, IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set ℝ, IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set ℝ, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] := by
  have h := portmanteau_tfae_real hXn hX
  rwa [tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hXn hX] at h

/-- **Seven-statement Portmanteau theorem on Polish metric spaces.** Equivalence of the seven
Portmanteau characterizations for sequences of almost-everywhere measurable random elements taking
values in any complete second-countable metric Borel space. -/
theorem portmanteau_tfae_polish
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (hXn : ∀ n, AEMeasurable (X_n n) (P n)) (hX : AEMeasurable X P₀) :
    List.TFAE [
      TendstoInDistribution X_n atTop X P P₀,
      ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : E → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) → (∃ K : ℝ≥0, LipschitzWith K g) →
        Tendsto (fun n ↦ ∫ ω, g (X_n n ω) ∂(P n)) atTop (𝓝 (∫ ω, g (X ω) ∂P₀)),
      ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P₀) ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g (X_n n ω)) ∂(P n)) atTop,
      ∀ G : Set E, IsOpen G →
        P₀.real {ω | X ω ∈ G} ≤ liminf (fun n ↦ (P n).real {ω | X_n n ω ∈ G}) atTop,
      ∀ K : Set E, IsClosed K →
        limsup (fun n ↦ (P n).real {ω | X_n n ω ∈ K}) atTop ≤ P₀.real {ω | X ω ∈ K},
      ∀ A : Set E, MeasurableSet A → P₀.real {ω | X ω ∈ frontier A} = 0 →
        Tendsto (fun n ↦ (P n).real {ω | X_n n ω ∈ A}) atTop (𝓝 (P₀.real {ω | X ω ∈ A}))
    ] :=
  portmanteau_tfae_of_vii_imp_i hXn hX (portmanteau_vii_imp_i_polish hXn hX)

end MainPortmanteauTheorems

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- **Convergent planar random-vector witness.** On `P_unif = volume.restrict (Ioo 0 1)`, the
perturbed line sequence `X_n n ω = (ω + 1/(n+1), 2ω - 1/(n+1))` consists of measurable random
vectors converging in distribution to the atomless non-constant planar random vector
`X ω = (ω, 2ω)`, so all seven Portmanteau statements hold simultaneously. -/
theorem portmanteau_randomVector_convergent_witness :
    let P_unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let X_n : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![ω + 1 / ((n : ℝ) + 1), 2 * ω - 1 / ((n : ℝ) + 1)]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ω, 2 * ω]
    ∃ (_ : IsProbabilityMeasure P_unif),
      (∀ n, Measurable (X_n n)) ∧
      Measurable X ∧
      (∀ z, P_unif {ω | X ω = z} = 0) ∧
      TendstoInDistribution X_n atTop X (fun _ ↦ P_unif) P_unif := by
  intro P_unif X_n X
  have hP : IsProbabilityMeasure P_unif := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hXn_meas (n : ℕ) : Measurable (X_n n) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).measurable
  have hX_meas : Measurable X :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).measurable
  have hatomless : ∀ z, P_unif {ω | X ω = z} = 0 := by
    intro z
    have hsub : {ω : ℝ | X ω = z} ⊆ {z 0} := fun ω hω ↦ by
      have h0 : ω = z 0 := by
        simpa [X] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hω
      exact mem_singleton_iff.mpr h0
    exact measure_mono_null hsub <| nonpos_iff_eq_zero.mp <|
      (Measure.restrict_apply_le (Ioo (0 : ℝ) 1) {z 0}).trans_eq (measure_singleton _)
  have hae : ∀ᵐ ω ∂P_unif, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp ?_
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · change Tendsto (fun n : ℕ ↦ ω + 1 / ((n : ℝ) + 1)) atTop (𝓝 ω)
      simpa only [add_zero] using
        (tendsto_const_nhds (x := ω)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · change Tendsto (fun n : ℕ ↦ 2 * ω - 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 * ω))
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := 2 * ω)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨hP, hXn_meas, hX_meas, hatomless,
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hXn_meas n).aemeasurable)
      hX_meas.aemeasurable hae⟩

/-- **Non-convergent planar random-vector witness.** On `P_unif = volume.restrict (Ioo 0 1)`, the
alternating-shift sequence `X_n n ω = (ω + (-1)^n, 2ω)` and target `X ω = (ω + 1, 2ω)` are
measurable planar random vectors that do not converge in distribution, so all seven Portmanteau
statements fail simultaneously. -/
theorem portmanteau_randomVector_nonconvergent_witness :
    let P_unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let X_n : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ω + (-1 : ℝ) ^ n, 2 * ω]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ω + 1, 2 * ω]
    ∃ (_ : IsProbabilityMeasure P_unif),
      (∀ n, Measurable (X_n n)) ∧
      Measurable X ∧
      ¬ TendstoInDistribution X_n atTop X (fun _ ↦ P_unif) P_unif := by
  intro P_unif X_n X
  have hP : IsProbabilityMeasure P_unif := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hXn_meas (n : ℕ) : Measurable (X_n n) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).measurable
  have hX_meas : Measurable X :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).measurable
  refine ⟨hP, hXn_meas, hX_meas, fun htdist ↦ ?_⟩
  have hv := ((portmanteau_tfae_randomVector
    (fun n ↦ (hXn_meas n).aemeasurable) hX_meas.aemeasurable).out 1 5).mp htdist
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 < y 0}
  have hG_open : IsOpen G := isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)
  have hlim_ge := hv G hG_open
  have hX_prob : P_unif.real {ω | X ω ∈ G} = 1 := by
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
    have hinter : {ω : ℝ | X ω ∈ G} ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      refine Set.inter_eq_right.mpr fun ω hω ↦ ?_
      change 1 < ω + 1
      linarith [hω.1]
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hodd_zero (k : ℕ) : P_unif.real {ω | X_n (2 * k + 1) ω ∈ G} = 0 := by
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
    have hempty : {ω : ℝ | X_n (2 * k + 1) ω ∈ G} ∩ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hωG, hωI⟩ ↦ by
        have hlt : 1 < ω + (-1 : ℝ) ^ (2 * k + 1) := hωG
        have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
        linarith [hωI.2]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hliminf_le : liminf (fun n ↦ P_unif.real {ω | X_n n ω ∈ G}) atTop ≤ 0 := by
    refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_of_ge fun _ ↦ measureReal_nonneg)
    rw [frequently_atTop]
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    rw [hodd_zero N]
  linarith

end Witnesses

end Papers.arxiv_2609_09689
