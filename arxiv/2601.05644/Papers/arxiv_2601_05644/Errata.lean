module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05644.Calculus
public import Papers.arxiv_2601_05644.CommonCliques
public import Papers.arxiv_2601_05644.FrankWolfe

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Formal Counterexamples for Source Statement Discrepancies

Self-contained counterexamples on genuine carriers documenting six statement and proof
discrepancies in Immanuel Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso,
*"The Maximum Clique Problem under Adversarial Uncertainty: a min-max approach"*
(`arXiv:2601.05644v1`).

## Main declarations

- Squared diameter of the relaxed feasible domain:
  `Papers.arxiv_2601_05644.diam_sq_gt_card_add_one_fin2`.
- Function Lipschitz constant versus gradient Lipschitz constant and quadratic Taylor remainder:
  `Papers.arxiv_2601_05644.norm_gradG_one_ten_bot_le`,
  `Papers.arxiv_2601_05644.exists_grad_lip_gt_func_lip_fin2`,
  `Papers.arxiv_2601_05644.exists_mem_feasibleDomain_grad_lip_gt_func_lip_fin2`.
- Sup-norm constraint with denominator `√n` versus Euclidean radius `η` in `ℝ^{2n}`:
  `Papers.arxiv_2601_05644.exists_linfty_bound_norm_gt_eta`,
  `Papers.arxiv_2601_05644.exists_mem_feasibleDomain_linfty_bound_norm_gt_eta`.
- Asymptotic exponent sign for the diminishing-tolerance convergence rate:
  `Papers.arxiv_2601_05644.tendsto_rpow_half_one_sub_atTop`,
  `Papers.arxiv_2601_05644.tendsto_rpow_neg_half_one_sub_nhds_zero`.
- Armijo step lower bound `\eqref{eq:alpha_k_bound}` and fixed-`η` rate bound in
  Theorem `\ref{thm:alg_conv}` without `ω` and `effStepRadius`:
  `Papers.arxiv_2601_05644.exists_fin2_alg_conv_errata`.
- Branch threshold `\eqref{eq:thm4_ck*}` in Theorem `\ref{thm:final_convergence}`:
  `Papers.arxiv_2601_05644.exists_fin2_final_convergence_branch_erratum`.

## Source correspondence

Corresponds to `template.tex` Section 3:
- Section 3.1 (`\label{subsec:preliminaries}`, equation `\eqref{eq:L}`, lines 845–846, and
  linearized system `\eqref{system:my_B}`, line 888).
- Section 3.3 (`\label{sec:Convergence Results}`, Theorems `\ref{thm:alg_conv}` and
  `\ref{thm:final_convergence}`, equations `\eqref{eq:descent2}`, line 1143,
  `\eqref{eq:alpha_k_bound}`, line 1172, `\eqref{eq:thm4_ck*}`, line 1221, line 1228, and
  line 1284).

## Formalization Notes

1. **Squared diameter of `Δ^V_ε`** (Theorems `\ref{thm:alg_conv}` and
   `\ref{thm:final_convergence}`): the source sets `D := diam(Δ^V_ε)^2 = n + 1`. On `V = Fin 2`
   (`n = 2`) with `ε = 1 / 2`, two feasible points achieve squared Euclidean distance
   `4 > 3 = n + 1` (`diam_sq_gt_card_add_one_fin2`; the sharp upper bound is `n + 2`, proved in
   `diam_sq_le_card_add_two`).
2. **Gradient Lipschitz bound versus function Lipschitz constant `L`** (Section 3.1, `\eqref{eq:L}`,
   lines 845–846; `\eqref{eq:descent2}`, line 1143): the source states that the function Lipschitz
   constant `L = max_{U ∈ 𝒰, (x, y) ∈ Δ^V_ε} ‖∇ g_U(x, y)‖` dominates the gradient Lipschitz
   constants of the quadratic components `g_U`. On `V = Fin 2` with `𝒰 = {⊥}`, `β = 1`, `γ = 10`,
   and `ε = 1 / 2`, `‖∇ g_⊥(z)‖ ≤ 5 / 2` across `Δ^{Fin 2}_{1/2}`, whereas `∇ g_⊥` has slope `3`
   along `(1, -1)` in the `x`-coordinates and quadratic Taylor remainder `(3 / 2) ‖z₂ - z₁‖^2 >
   (5 / 4) ‖z₂ - z₁‖^2` (`exists_grad_lip_gt_func_lip_fin2`,
   `exists_mem_feasibleDomain_grad_lip_gt_func_lip_fin2`).
3. **Sup-norm scaling in `\eqref{system:my_B}`** (line 888 and line 1284): for `(s, t), (x, y)` in
   `ℝ^n × ℝ^n ≅ ℝ^{2n}`, the box constraint `‖(s, t) - (x, y)‖_∞ ≤ η / √n` yields Euclidean norm up
   to `√(2n) · (η / √n) = √2 · η > η` rather than `≤ η` (`exists_linfty_bound_norm_gt_eta`,
   `exists_mem_feasibleDomain_linfty_bound_norm_gt_eta`).
4. **Rate-of-convergence exponent sign** (Theorem `\ref{thm:final_convergence}`, line 1228): for
   `0 < τ < 1`, `k^{(1 - τ) / 2} → +∞` as `k → ∞` (`tendsto_rpow_half_one_sub_atTop`), whereas the
   derived upper bound decays at rate `(k + 1)^{-(1 - τ) / 2} → 0`
   (`tendsto_rpow_neg_half_one_sub_nhds_zero`).
5. **Armijo step bound and unscaled `η` rate in Theorem `\ref{thm:alg_conv}`** (lines 1066–1085,
   `\eqref{eq:alpha_k_bound}` on line 1172): dropping `ω`, `2 / L_∇`, and `1 / √n` from the
   step lower bound and rate denominator fails on `V = Fin 2` with `𝒰 = {⊤}`, `ε = 1 / 4`,
   `β = 1`, `γ = 1`, `δ = 3 / 10`, `η = 1 / 20`, `σ = 1 / 4`, and `ω = 1 / 10000`
   (`exists_fin2_alg_conv_errata`).
6. **Branch threshold in `\eqref{eq:thm4_ck*}`** (Theorem `\ref{thm:final_convergence}`, line 1221):
   inverting the lower bound `((k + 1)^{1 - τ} - 1) / (1 - τ) ≤ S_k` puts `k = 0` into the first
   branch `c_0^* ≤ ρ / S_0` for every `ρ > 0`, even when `S_0 = 1 ≥ ρ (1 - σ)` and `c_0^* > ρ`
   (`exists_fin2_final_convergence_branch_erratum`).
-/

public section

open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644

/-! ### 1. Squared Diameter of `feasibleDomain (Fin 2) (1 / 2)` Exceeds `n + 1` -/

/-- On `Fin 2` with `ε = 1 / 2`, two explicit points in `feasibleDomain (Fin 2) (1 / 2)` achieve
squared Euclidean distance `4`, strictly exceeding `(Fintype.card (Fin 2) : ℝ) + 1 = 3`. -/
theorem diam_sq_gt_card_add_one_fin2 :
    ∃ z₁ ∈ feasibleDomain (Fin 2) (1 / 2), ∃ z₂ ∈ feasibleDomain (Fin 2) (1 / 2),
      ‖z₁ - z₂‖ ^ 2 = 4 ∧ (Fintype.card (Fin 2) : ℝ) + 1 = 3 ∧
        (Fintype.card (Fin 2) : ℝ) + 1 < ‖z₁ - z₂‖ ^ 2 := by
  let z₁ : StateVec (Fin 2) := WithLp.toLp 2 (charVec ({0} : Finset (Fin 2)),
    indicatorVec ({0} : Finset (Fin 2)))
  let z₂ : StateVec (Fin 2) := WithLp.toLp 2 (charVec ({1} : Finset (Fin 2)),
    indicatorVec ({1} : Finset (Fin 2)))
  have hε : (1 / 2 : ℝ) ≤ 1 / (Fintype.card (Fin 2) : ℝ) := by norm_num
  have hz₁ : z₁ ∈ feasibleDomain (Fin 2) (1 / 2) :=
    charVec_indicatorVec_mem_feasibleDomain (Finset.singleton_nonempty 0) hε
  have hz₂ : z₂ ∈ feasibleDomain (Fin 2) (1 / 2) :=
    charVec_indicatorVec_mem_feasibleDomain (Finset.singleton_nonempty 1) hε
  have hdist : ‖z₁ - z₂‖ ^ 2 = 4 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z₁, z₂, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.sub_apply, charVec_apply,
      indicatorVec_apply, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hcard : (Fintype.card (Fin 2) : ℝ) + 1 = 3 := by norm_num
  exact ⟨z₁, hz₁, z₂, hz₂, hdist, hcard, by linarith⟩

/-! ### 2. Gradient Lipschitz Slope Exceeds Function Lipschitz Constant `L` -/

/-- Coordinate formula for `gradXG 1 ⊥ x` on `Fin 2`. -/
private lemma gradXG_one_bot_fin2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradXG 1 (⊥ : SimpleGraph (Fin 2)) x i =
      if i = 0 then -x 0 + 2 * x 1 else 2 * x 0 - x 1 := by
  rw [gradXG_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, one_smul, Matrix.sub_apply, denseRegAdj_apply,
      ↓reduceIte, regAdj_apply, zero_ne_one, SimpleGraph.bot_adj]
    ring
  · simp only [Fin.mk_one, Fin.isValue, one_smul, Matrix.sub_apply, denseRegAdj_apply,
      one_ne_zero, ↓reduceIte, regAdj_apply, SimpleGraph.bot_adj]
    ring

/-- Anti-diagonal perturbation `((d, -d), (0, 0))` in `StateVec (Fin 2)`. -/
private noncomputable def antiDiagState (d : ℝ) : StateVec (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then d else -d), 0)

private lemma antiDiagState_fst_apply (d : ℝ) (i : Fin 2) :
    (antiDiagState d).fst i = if i = 0 then d else -d := by
  simp [antiDiagState, WithLp.toLp_fst, PiLp.toLp_apply]

private lemma antiDiagState_snd (d : ℝ) :
    (antiDiagState d).snd = 0 := by
  simp [antiDiagState, WithLp.toLp_snd]

private lemma norm_sq_antiDiagState (d : ℝ) :
    ‖antiDiagState d‖ ^ 2 = 2 * d ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, antiDiagState_snd, norm_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    antiDiagState_fst_apply d 0, antiDiagState_fst_apply d 1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_sq_gradG_antiDiagState (d : ℝ) :
    ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) (antiDiagState d)‖ ^ 2 = 18 * d ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, gradG_fst, gradG_snd, antiDiagState_snd,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    gradXG_one_bot_fin2_apply _ 0, gradXG_one_bot_fin2_apply _ 1,
    antiDiagState_fst_apply d 0, antiDiagState_fst_apply d 1, gradYG_apply, gradYG_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.zero_apply, mul_zero,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma gU_one_ten_bot_antiDiagState (d : ℝ) :
    gU 1 10 (⊥ : SimpleGraph (Fin 2)) (antiDiagState d) = -3 * d ^ 2 := by
  rw [gU_eq, antiDiagState_snd, norm_zero, quadForm_eq_sum, quadForm_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, antiDiagState_fst_apply, denseRegAdj_sub_regAdj_apply,
    denseRegAdj_apply, SimpleGraph.bot_adj, not_false_eq_true, and_true, ne_eq, Fin.isValue,
    one_ne_zero, zero_ne_one, not_true_eq_false, ↓reduceIte]
  ring

/-- On `feasibleDomain (Fin 2) (1 / 2)`, the gradient norm `‖gradG 1 10 ⊥ z‖` is bounded above by
`5 / 2` (with `‖gradG 1 10 ⊥ z‖ ^ 2 ≤ 5 + 2 / 100 < (5 / 2) ^ 2`). -/
theorem norm_gradG_one_ten_bot_le {z : StateVec (Fin 2)}
    (hz : z ∈ feasibleDomain (Fin 2) (1 / 2)) :
    ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z‖ ≤ 5 / 2 := by
  rw [mem_feasibleDomain_iff] at hz
  obtain ⟨hx, _, hy⟩ := hz
  rw [Optimization.mem_stdSimplex_iff] at hx
  obtain ⟨hx_nn, hx_sum⟩ := hx
  rw [Fin.sum_univ_two] at hx_sum
  have hx0 : 0 ≤ z.fst 0 := hx_nn 0
  have hx1 : 0 ≤ z.fst 1 := hx_nn 1
  have hy0 := hy 0
  have hy1 := hy 1
  have hsq_x : ‖gradXG 1 (⊥ : SimpleGraph (Fin 2)) z.fst‖ ^ 2 ≤ 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      gradXG_one_bot_fin2_apply z.fst 0, gradXG_one_bot_fin2_apply z.fst 1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hsq_y : ‖gradYG 10 z.snd‖ ^ 2 ≤ 2 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, gradYG_apply, gradYG_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hsq : ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z‖ ^ 2 ≤ 5 + 2 / 100 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, gradG_fst, gradG_snd]
    linarith
  have hlt : ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z‖ ^ 2 < (5 / 2 : ℝ) ^ 2 := by linarith
  nlinarith [norm_nonneg (gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z)]

/-- On `Fin 2` with `β = 1`, `γ = 10`, `G = ⊥`, and `ε = 1 / 2`, every `z` in
`feasibleDomain (Fin 2) (1 / 2)` satisfies `‖gradG 1 10 ⊥ z‖ ≤ 5 / 2`, yet `z₁ = 0` and
`z₂ = ((1, -1), (0, 0))` satisfy `‖z₂ - z₁‖ = √2 > 0`,
`‖gradG 1 10 ⊥ z₂ - gradG 1 10 ⊥ z₁‖ = 3 √2 = 3 ‖z₂ - z₁‖ > (5 / 2) ‖z₂ - z₁‖`, and
`|gU 1 10 ⊥ z₂ - gU 1 10 ⊥ z₁ - ⟪gradG 1 10 ⊥ z₁, z₂ - z₁⟫| = 3 > (5 / 4) ‖z₂ - z₁‖ ^ 2`. -/
theorem exists_grad_lip_gt_func_lip_fin2 :
    (∀ z ∈ feasibleDomain (Fin 2) (1 / 2), ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z‖ ≤ 5 / 2) ∧
    ∃ z₁ z₂ : StateVec (Fin 2),
      ‖z₂ - z₁‖ = Real.sqrt 2 ∧
      0 < ‖z₂ - z₁‖ ∧
      ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁‖ =
        3 * Real.sqrt 2 ∧
      ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁‖ =
        3 * ‖z₂ - z₁‖ ∧
      (5 / 2 : ℝ) * ‖z₂ - z₁‖ <
        ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁‖ ∧
      |gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ -
          ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁, z₂ - z₁⟫| = 3 ∧
      (5 / 4 : ℝ) * ‖z₂ - z₁‖ ^ 2 <
        |gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ -
          ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁, z₂ - z₁⟫| := by
  refine ⟨fun z hz ↦ norm_gradG_one_ten_bot_le hz, ?_⟩
  let z₁ : StateVec (Fin 2) := 0
  let z₂ : StateVec (Fin 2) := antiDiagState 1
  have hsub : z₂ - z₁ = antiDiagState 1 := sub_zero z₂
  have hnorm_sq : ‖z₂ - z₁‖ ^ 2 = 2 := by
    rw [hsub, norm_sq_antiDiagState]
    norm_num
  have hnorm : ‖z₂ - z₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (z₂ - z₁)), hnorm_sq]
  have hpos : 0 < ‖z₂ - z₁‖ := by
    rw [hnorm]
    exact Real.sqrt_pos.2 zero_lt_two
  have hgrad0 : gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ = 0 := by
    have h0 : z₁ = (0 : ℝ) • z₁ := (zero_smul ℝ z₁).symm
    rw [h0, gradG_smul, zero_smul]
  have hgrad_sq :
      ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ -
        gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁‖ ^ 2 = 18 := by
    rw [hgrad0, sub_zero, norm_sq_gradG_antiDiagState]
    norm_num
  have hgrad_eq :
      ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ -
        gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁‖ = 3 * Real.sqrt 2 := by
    have h18 : (18 : ℝ) = (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hgrad_sq, h18,
      Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt 2)]
  have hrem :
      |gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ -
          ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁, z₂ - z₁⟫| = 3 := by
    have hexp := gU_add_eq 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ (z₂ - z₁)
    rw [add_sub_cancel] at hexp
    have hdiff : gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) z₁ -
        ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) z₁, z₂ - z₁⟫ =
        gU 1 10 (⊥ : SimpleGraph (Fin 2)) (z₂ - z₁) := by linarith
    rw [hdiff, hsub, gU_one_ten_bot_antiDiagState]
    norm_num
  refine ⟨z₁, z₂, hnorm, hpos, hgrad_eq, ?_, ?_, hrem, ?_⟩
  · rw [hgrad_eq, hnorm]
  · rw [hgrad_eq, ← hnorm]
    linarith
  · rw [hrem, hnorm_sq]
    norm_num

/-- Even restricting both endpoints `w₁, w₂` to lie inside `feasibleDomain (Fin 2) (1 / 2)`,
`gradG 1 10 ⊥` exceeds the function Lipschitz bound `5 / 2` and `gU 1 10 ⊥` exceeds the quadratic
Taylor remainder bound `(5 / 4) ‖w₂ - w₁‖ ^ 2`. -/
theorem exists_mem_feasibleDomain_grad_lip_gt_func_lip_fin2 :
    ∃ w₁ ∈ feasibleDomain (Fin 2) (1 / 2), ∃ w₂ ∈ feasibleDomain (Fin 2) (1 / 2),
      0 < ‖w₂ - w₁‖ ∧
      (5 / 2 : ℝ) * ‖w₂ - w₁‖ <
        ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ - gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁‖ ∧
      (5 / 4 : ℝ) * ‖w₂ - w₁‖ ^ 2 <
        |gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ -
          ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁, w₂ - w₁⟫| := by
  let w₁ : StateVec (Fin 2) := WithLp.toLp 2
    (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
     WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 1 / 2))
  let w₂ : StateVec (Fin 2) := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4),
     WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 1 / 2))
  have hw₁ : w₁ ∈ feasibleDomain (Fin 2) (1 / 2) := by
    rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, by simp [w₁, WithLp.toLp_fst, PiLp.toLp_apply]⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [w₁, WithLp.toLp_fst, PiLp.toLp_apply]
    · fin_cases i
      · simp only [w₁, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.zero_eta,
          Fin.isValue, ↓reduceIte]
        norm_num
      · simp only [w₁, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
          one_ne_zero, ↓reduceIte]
        norm_num
    · fin_cases i
      · simp [w₁, WithLp.toLp_snd, PiLp.toLp_apply]
      · simp only [w₁, WithLp.toLp_snd, PiLp.toLp_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        norm_num
  have hw₂ : w₂ ∈ feasibleDomain (Fin 2) (1 / 2) := by
    rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [w₂, WithLp.toLp_fst, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte]
        norm_num
      · simp only [w₂, WithLp.toLp_fst, PiLp.toLp_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        norm_num
    · rw [Fin.sum_univ_two]
      simp only [w₂, WithLp.toLp_fst, PiLp.toLp_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    · fin_cases i
      · simp only [w₂, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.zero_eta,
          Fin.isValue, ↓reduceIte]
        norm_num
      · simp only [w₂, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
          one_ne_zero, ↓reduceIte]
        norm_num
    · fin_cases i
      · simp [w₂, WithLp.toLp_snd, PiLp.toLp_apply]
      · simp only [w₂, WithLp.toLp_snd, PiLp.toLp_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        norm_num
  have hdiff_eq : w₂ - w₁ = antiDiagState (1 / 4) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · fin_cases i
      · simp only [w₁, w₂, antiDiagState, WithLp.ofLp_sub, Prod.mk_sub_mk, PiLp.sub_apply,
          PiLp.toLp_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte]
        norm_num
      · simp only [w₁, w₂, antiDiagState, WithLp.ofLp_sub, Prod.mk_sub_mk, PiLp.sub_apply,
          PiLp.toLp_apply, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        norm_num
    · fin_cases i <;> simp [w₁, w₂, antiDiagState]
  have hnorm_sq : ‖w₂ - w₁‖ ^ 2 = 1 / 8 := by
    rw [hdiff_eq, norm_sq_antiDiagState]
    norm_num
  have hpos : 0 < ‖w₂ - w₁‖ := by
    by_contra hle
    have h0 : ‖w₂ - w₁‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    rw [h0] at hnorm_sq
    norm_num at hnorm_sq
  have hgrad_sub :
      gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ - gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ =
        gradG 1 10 (⊥ : SimpleGraph (Fin 2)) (w₂ - w₁) := by
    have h := gradG_add 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ (w₂ - w₁)
    rw [add_sub_cancel] at h
    exact sub_eq_of_eq_add' h
  have hgrad_sq :
      ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ -
        gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁‖ ^ 2 = 9 / 8 := by
    rw [hgrad_sub, hdiff_eq, norm_sq_gradG_antiDiagState]
    norm_num
  have hgrad_lt :
      (5 / 2 : ℝ) * ‖w₂ - w₁‖ <
        ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ -
          gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁‖ := by
    have hsq_lt : ((5 / 2 : ℝ) * ‖w₂ - w₁‖) ^ 2 <
        ‖gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ -
          gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁‖ ^ 2 := by
      rw [mul_pow, hnorm_sq, hgrad_sq]
      norm_num
    nlinarith [norm_nonneg (gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ -
      gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁), hpos]
  have hrem :
      |gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ -
          ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁, w₂ - w₁⟫| = 3 / 16 := by
    have hexp := gU_add_eq 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ (w₂ - w₁)
    rw [add_sub_cancel] at hexp
    have hdiff : gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₂ - gU 1 10 (⊥ : SimpleGraph (Fin 2)) w₁ -
        ⟪gradG 1 10 (⊥ : SimpleGraph (Fin 2)) w₁, w₂ - w₁⟫ =
        gU 1 10 (⊥ : SimpleGraph (Fin 2)) (w₂ - w₁) := by linarith
    rw [hdiff, hdiff_eq, gU_one_ten_bot_antiDiagState]
    norm_num
  refine ⟨w₁, hw₁, w₂, hw₂, hpos, hgrad_lt, ?_⟩
  rw [hrem, hnorm_sq]
  norm_num

/-! ### 3. Coordinatewise `η / √n` Bound Allows Euclidean Norm `√2 · η > η` -/

/-- On `StateVec (Fin 2)` (`n = 2`), for every `η > 0` there exists `w` whose four coordinates all
satisfy `≤ η / √2` in absolute value while `‖w‖ = √2 · η > η`. -/
theorem exists_linfty_bound_norm_gt_eta {η : ℝ} (hη : 0 < η) :
    ∃ w : StateVec (Fin 2),
      (∀ i : Fin 2, |w.fst i| ≤ η / Real.sqrt 2) ∧
      (∀ i : Fin 2, |w.snd i| ≤ η / Real.sqrt 2) ∧
      ‖w‖ = Real.sqrt 2 * η ∧
      η < ‖w‖ := by
  let c : ℝ := η / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hc_nonneg : 0 ≤ c := div_nonneg hη.le hsqrt2_pos.le
  let w : StateVec (Fin 2) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 2 ↦ c), WithLp.toLp 2 (fun _ : Fin 2 ↦ c))
  have hw_sq : ‖w‖ ^ 2 = (Real.sqrt 2 * η) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [w, c, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hw_norm : ‖w‖ = Real.sqrt 2 * η := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq,
      Real.sqrt_sq (mul_nonneg hsqrt2_pos.le hη.le)]
  have hgt1 : 1 < Real.sqrt 2 := by
    have h12 : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  refine ⟨w, fun i ↦ ?_, fun i ↦ ?_, hw_norm, ?_⟩
  · simp only [w, WithLp.toLp_fst, PiLp.toLp_apply]
    rw [abs_of_nonneg hc_nonneg]
  · simp only [w, WithLp.toLp_snd, PiLp.toLp_apply]
    rw [abs_of_nonneg hc_nonneg]
  · rw [hw_norm]
    nlinarith

/-- On `feasibleDomain (Fin 2) (1 / 4)`, for every `0 < η ≤ √2 / 4`, there exist feasible points
`z, z_h ∈ feasibleDomain (Fin 2) (1 / 4)` whose difference `w = z - z_h` satisfies the coordinate
bound `≤ η / √(Fintype.card (Fin 2))` on all four coordinates while `‖z - z_h‖ = √2 · η > η`. -/
theorem exists_mem_feasibleDomain_linfty_bound_norm_gt_eta {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ Real.sqrt 2 / 4) :
    ∃ z ∈ feasibleDomain (Fin 2) (1 / 4), ∃ z_h ∈ feasibleDomain (Fin 2) (1 / 4),
      (∀ i : Fin 2, |(z - z_h).fst i| ≤ η / Real.sqrt (Fintype.card (Fin 2) : ℝ)) ∧
      (∀ i : Fin 2, |(z - z_h).snd i| ≤ η / Real.sqrt (Fintype.card (Fin 2) : ℝ)) ∧
      ‖z - z_h‖ = Real.sqrt 2 * η ∧
      η < ‖z - z_h‖ := by
  let c : ℝ := η / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hc_pos : 0 < c := div_pos hη hsqrt2_pos
  have hc_le : c ≤ 1 / 4 := by
    dsimp only [c]
    rw [div_le_iff₀ hsqrt2_pos]
    linarith
  let z_h : StateVec (Fin 2) := WithLp.toLp 2
    (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
     WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 / 4 : ℝ)))
  let z : StateVec (Fin 2) := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) + c else (1 / 2 : ℝ) - c),
     WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 / 4 : ℝ) + c))
  have hz_h : z_h ∈ feasibleDomain (Fin 2) (1 / 4) := by
    rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, by simp [z_h, WithLp.toLp_fst, PiLp.toLp_apply]⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [z_h, WithLp.toLp_fst, PiLp.toLp_apply]
    · fin_cases i <;>
        simp only [z_h, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply] <;>
        norm_num
    · fin_cases i <;> simp only [z_h, WithLp.toLp_snd, PiLp.toLp_apply] <;> norm_num
  have hz : z ∈ feasibleDomain (Fin 2) (1 / 4) := by
    rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [z, WithLp.toLp_fst, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte]
        linarith
      · simp only [z, WithLp.toLp_fst, PiLp.toLp_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        linarith
    · rw [Fin.sum_univ_two]
      simp only [z, WithLp.toLp_fst, PiLp.toLp_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    · fin_cases i
      · simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.zero_eta,
          Fin.isValue, ↓reduceIte]
        constructor <;> linarith
      · simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
          one_ne_zero, ↓reduceIte]
        constructor <;> linarith
    · fin_cases i <;>
        simp only [z, WithLp.toLp_snd, PiLp.toLp_apply] <;>
        constructor <;> linarith
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hnorm_sq : ‖z - z_h‖ ^ 2 = (Real.sqrt 2 * η) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z, z_h, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.sub_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
    have h4c : ((1 / 2 + c) - 1 / 2) ^ 2 + ((1 / 2 - c) - 1 / 2) ^ 2 +
        (((3 / 4 + c) - 3 / 4) ^ 2 + ((3 / 4 + c) - 3 / 4) ^ 2) = 4 * c ^ 2 := by ring
    rw [h4c]
    dsimp only [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnorm : ‖z - z_h‖ = Real.sqrt 2 * η := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq,
      Real.sqrt_sq (mul_nonneg hsqrt2_pos.le hη.le)]
  have hgt1 : 1 < Real.sqrt 2 := by
    have h12 : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  refine ⟨z, hz, z_h, hz_h, fun i ↦ ?_, fun i ↦ ?_, hnorm, ?_⟩
  · rw [hcard]
    fin_cases i <;> simp only [z, z_h, WithLp.sub_fst, WithLp.toLp_fst, PiLp.sub_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · have heq : (1 / 2 + c) - (1 / 2 : ℝ) = c := by ring
      rw [heq, abs_of_pos hc_pos]
    · have heq : (1 / 2 - c) - (1 / 2 : ℝ) = -c := by ring
      rw [heq, abs_neg, abs_of_pos hc_pos]
  · rw [hcard]
    fin_cases i <;> simp only [z, z_h, WithLp.sub_snd, WithLp.toLp_snd, PiLp.sub_apply]
    · have heq : (3 / 4 + c) - (3 / 4 : ℝ) = c := by ring
      rw [heq, abs_of_pos hc_pos]
    · have heq : (3 / 4 + c) - (3 / 4 : ℝ) = c := by ring
      rw [heq, abs_of_pos hc_pos]
  · rw [hnorm]
    nlinarith

/-! ### 4. Divergence of `k^{(1 - τ) / 2}` Versus Decay of `(k + 1)^{-(1 - τ) / 2}` -/

/-- Divergence `x ^ p → +∞` along natural inputs for any positive real exponent `p > 0`. -/
private lemma tendsto_natCast_rpow_atTop_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  let m : ℝ := max b 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (m ^ (1 / p))
  refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
  have hmk : m ^ (1 / p) ≤ (k : ℝ) := hN.trans (Nat.cast_le.2 hk)
  have hrpow : (m ^ (1 / p)) ^ p ≤ (k : ℝ) ^ p :=
    Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hmk hp.le
  rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow
  exact (le_max_left b 1).trans hrpow

/-- For every `τ ∈ (0, 1)`, the positive-exponent sequence `k ↦ (k : ℝ) ^ ((1 - τ) / 2)` diverges
to `+∞` as `k → ∞`. -/
theorem tendsto_rpow_half_one_sub_atTop {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((1 - τ) / 2)) atTop atTop := by
  have hexp : 0 < (1 - τ) / 2 := by
    rw [Set.mem_Ioo] at hτ
    linarith
  exact tendsto_natCast_rpow_atTop_of_pos hexp

/-- For every `τ ∈ (0, 1)`, the negative-exponent sequence `k ↦ ((k : ℝ) + 1) ^ (-((1 - τ) / 2))`
converges to `0` as `k → ∞`. -/
theorem tendsto_rpow_neg_half_one_sub_nhds_zero {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-((1 - τ) / 2))) atTop (𝓝 0) := by
  have hexp : 0 < (1 - τ) / 2 := by
    rw [Set.mem_Ioo] at hτ
    linarith
  have hdiv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ ((1 - τ) / 2)) atTop atTop := by
    have hcomp := (tendsto_natCast_rpow_atTop_of_pos hexp).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ ((1 - τ) / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  refine hinv.congr fun k ↦ ?_
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

/-! ### 5. Singleton Complete-Graph Helpers on `Fin 2` -/

private abbrev topFin2 : Finset (SimpleGraph (Fin 2)) :=
  {(⊤ : SimpleGraph (Fin 2))}

private lemma topFin2_eq : topFin2 = {(⊤ : SimpleGraph (Fin 2))} := rfl

private lemma topFin2_nonempty : topFin2.Nonempty :=
  Finset.singleton_nonempty _

private noncomputable def linePt (t : ℝ) : StateVec (Fin 2) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) + t else (1 / 2 : ℝ) - t),
     WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))

private lemma linePt_fst_apply (t : ℝ) (i : Fin 2) :
    (linePt t).fst i = if i = 0 then (1 / 2 : ℝ) + t else (1 / 2 : ℝ) - t := by
  simp [linePt, WithLp.toLp_fst, PiLp.toLp_apply]

private lemma linePt_snd_apply (t : ℝ) (i : Fin 2) : (linePt t).snd i = 1 := by
  simp [linePt, WithLp.toLp_snd, PiLp.toLp_apply]

private lemma linePt_mem_feasibleDomain {t : ℝ} (ht_lo : -(1 / 4 : ℝ) ≤ t)
    (ht_hi : t ≤ 1 / 4) : linePt t ∈ feasibleDomain (Fin 2) (1 / 4) := by
  rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp only [linePt_fst_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, one_ne_zero] <;> linarith
  · rw [Fin.sum_univ_two, linePt_fst_apply, linePt_fst_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  · fin_cases i <;> simp only [linePt_fst_apply, linePt_snd_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, one_ne_zero] <;> constructor <;> linarith
  · simp [linePt_snd_apply]

private lemma objG_topFin2_eq (z : StateVec (Fin 2)) :
    objG topFin2 topFin2_nonempty 1 1 z =
      (1 / 2 : ℝ) * (z.fst 0 ^ 2 + z.fst 1 ^ 2) - (z.fst 0 + z.fst 1) ^ 2 -
        (1 / 2 : ℝ) * (z.snd 0 ^ 2 + z.snd 1 ^ 2) := by
  rw [objG_def]
  change (({(⊤ : SimpleGraph (Fin 2))} : Finset _).sup' _ fun G ↦ gU 1 1 G z) = _
  rw [Finset.sup'_singleton, gU_eq,
    show denseRegAdj (Fin 2) - regAdj (⊤ : SimpleGraph (Fin 2)) = 0 from by
      rw [denseRegAdj_def, sub_self],
    quadForm_def, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_sub,
    quadForm_denseRegAdj, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  ring

private lemma objG_topFin2_linePt (t : ℝ) :
    objG topFin2 topFin2_nonempty 1 1 (linePt t) = t ^ 2 - 7 / 4 := by
  rw [objG_topFin2_eq, linePt_fst_apply, linePt_fst_apply, linePt_snd_apply, linePt_snd_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma isMinOn_objG_topFin2_linePt_zero :
    IsMinOn (objG topFin2 topFin2_nonempty 1 1) (feasibleDomain (Fin 2) (1 / 4)) (linePt 0) := by
  intro z hz
  change objG topFin2 topFin2_nonempty 1 1 (linePt 0) ≤ objG topFin2 topFin2_nonempty 1 1 z
  rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff] at hz
  have hx_sum : z.fst 0 + z.fst 1 = 1 := by simpa [Fin.sum_univ_two] using hz.1.2
  have hy0 := hz.2.2 0
  have hy1 := hz.2.2 1
  rw [objG_topFin2_linePt, objG_topFin2_eq, hx_sum]
  have hsq_x : (1 / 2 : ℝ) ≤ z.fst 0 ^ 2 + z.fst 1 ^ 2 := by
    nlinarith [sq_nonneg (z.fst 0 - z.fst 1)]
  have hsq_y : z.snd 0 ^ 2 + z.snd 1 ^ 2 ≤ 2 := by nlinarith
  linarith

private lemma gradXG_one_top_fin2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradXG 1 (⊤ : SimpleGraph (Fin 2)) x i =
      if i = 0 then -(x 0 + 2 * x 1) else -(2 * x 0 + x 1) := by
  rw [gradXG_apply, denseRegAdj_def, sub_self, smul_zero, zero_sub, Matrix.neg_mulVec,
    Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, regAdj_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, SimpleGraph.top_adj, ne_eq, not_false_eq_true] <;> ring

private lemma lipschitzConst_topFin2_le :
    lipschitzConst topFin2 topFin2_nonempty 1 1 (1 / 4) ≤ 3 := by
  rw [lipschitzConst_def]
  change (({(⊤ : SimpleGraph (Fin 2))} : Finset _).sup' _ _) ≤ 3
  rw [Finset.sup'_singleton]
  obtain ⟨z₀, hz₀⟩ := feasibleDomain_nonempty (V := Fin 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  refine csSup_le ⟨_, z₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_feasibleDomain_iff, Optimization.mem_stdSimplex_iff] at hz
  have hx0 := hz.1.1 0
  have hx1 := hz.1.1 1
  have hx_sum : z.fst 0 + z.fst 1 = 1 := by simpa [Fin.sum_univ_two] using hz.1.2
  have hy0 := hz.2.2 0
  have hy1 := hz.2.2 1
  have hsq : ‖gradG 1 1 (⊤ : SimpleGraph (Fin 2)) z‖ ^ 2 ≤ 9 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, gradG_fst, gradG_snd,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two,
      gradXG_one_top_fin2_apply _ 0, gradXG_one_top_fin2_apply _ 1,
      gradYG_apply, gradYG_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.fst 0), sq_nonneg (z.fst 1)]
  nlinarith [norm_nonneg (gradG 1 1 (⊤ : SimpleGraph (Fin 2)) z)]

private lemma approxLocalActiveSet_topFin2 {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {z : StateVec (Fin 2)} (hz : z ∈ feasibleDomain (Fin 2) (1 / 4)) :
    approxLocalActiveSet topFin2 topFin2_nonempty 1 1 (1 / 4) δ η z = topFin2 := by
  refine Finset.Subset.antisymm (approxLocalActiveSet_subset _ _ _ _ _ _ _ z) ?_
  obtain ⟨G, hG⟩ := activeMatrices_nonempty topFin2 topFin2_nonempty 1 1 z
  have hG_top : G = ⊤ := Finset.mem_singleton.1 (activeMatrices_subset _ _ _ _ z hG)
  rw [Finset.singleton_subset_iff, ← hG_top]
  exact activeMatrices_subset_approxLocalActiveSet topFin2 topFin2_nonempty 1 1 hz hδ hη hG

private lemma sup'_approxLocalActiveSet_topFin2 {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {z : StateVec (Fin 2)} (hz : z ∈ feasibleDomain (Fin 2) (1 / 4))
    (f : SimpleGraph (Fin 2) → ℝ) :
    (approxLocalActiveSet topFin2 topFin2_nonempty 1 1 (1 / 4) δ η z).sup'
      (approxLocalActiveSet_nonempty topFin2 topFin2_nonempty 1 1 hz hδ hη) f = f ⊤ := by
  refine le_antisymm (Finset.sup'_le _ _ fun G hG ↦ ?_) (Finset.le_sup' f ?_)
  · have hG' : G ∈ topFin2 := approxLocalActiveSet_subset _ _ _ _ _ _ _ z hG
    rw [topFin2_eq, Finset.mem_singleton] at hG'
    subst hG'
    exact le_rfl
  · rw [approxLocalActiveSet_topFin2 hδ hη hz, topFin2_eq]
    exact Finset.mem_singleton_self ⊤

private lemma inner_gradG_topFin2_linePt (t : ℝ) (w : StateVec (Fin 2))
    (hw_sum : w.fst 0 + w.fst 1 = 1) :
    ⟪gradG 1 1 (⊤ : SimpleGraph (Fin 2)) (linePt t), w - linePt t⟫ =
      -(t / 2 + 2 * t ^ 2) + (t / 2) * (4 * w.fst 0 - w.snd 0) +
        (1 - t / 2) * (1 - w.snd 0) + (1 - w.snd 1) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(gradG 1 1 (⊤ : SimpleGraph (Fin 2)) (linePt t)).fst, (w - linePt t).fst⟫ +
      ⟪(gradG 1 1 (⊤ : SimpleGraph (Fin 2)) (linePt t)).snd, (w - linePt t).snd⟫ = _
  rw [gradG_fst, gradG_snd, WithLp.sub_fst, WithLp.sub_snd,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, gradXG_one_top_fin2_apply,
    gradYG_apply, linePt_fst_apply, linePt_snd_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hw1 : w.fst 1 = 1 - w.fst 0 := by linarith
  rw [hw1]
  ring

private lemma etaGap_topFin2_linePt {δ η t : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / 4) :
    etaGap topFin2 topFin2_nonempty 1 1 (1 / 4) δ η (linePt t) = t / 2 + 2 * t ^ 2 := by
  have hz := linePt_mem_feasibleDomain (by linarith) ht_le
  have hw_bot := linePt_mem_feasibleDomain (t := -(1 / 4)) le_rfl (by norm_num)
  rw [etaGap_def, neg_eq_iff_eq_neg]
  refine IsLeast.csInf_eq ⟨⟨linePt (-(1 / 4)), hw_bot, ?_⟩, ?_⟩
  · dsimp only
    rw [sSup_inner_etaSubdiff_eq_sup' topFin2 topFin2_nonempty 1 1 hz hδ hη,
      sup'_approxLocalActiveSet_topFin2 hδ hη hz,
      inner_gradG_topFin2_linePt t (linePt (-(1 / 4)))
        (by simp [linePt_fst_apply]; ring)]
    simp only [linePt_fst_apply, linePt_snd_apply, Fin.isValue, ↓reduceIte]
    ring
  · rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [sSup_inner_etaSubdiff_eq_sup' topFin2 topFin2_nonempty 1 1 hz hδ hη,
      sup'_approxLocalActiveSet_topFin2 hδ hη hz]
    have hw_m := mem_feasibleDomain_iff.1 hw
    have hw_sum : w.fst 0 + w.fst 1 = 1 := by
      simpa [Fin.sum_univ_two] using (Optimization.mem_stdSimplex_iff.1 hw_m.1).2
    rw [inner_gradG_topFin2_linePt t w hw_sum]
    have h1 : 0 ≤ (t / 2) * (4 * w.fst 0 - w.snd 0) :=
      mul_nonneg (by linarith) (by linarith [(hw_m.2.1 0).1])
    have h2 : 0 ≤ (1 - t / 2) * (1 - w.snd 0) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (hw_m.2.2 0).2)
    have h3 : 0 ≤ 1 - w.snd 1 := sub_nonneg.2 (hw_m.2.2 1).2
    linarith

private lemma isLMOStep_topFin2_linePt_iff {δ η t : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / 4) (wHat : StateVec (Fin 2)) :
    IsLMOStep topFin2 topFin2_nonempty 1 1 (1 / 4) δ η (linePt t) wHat ↔
      wHat = linePt (-(1 / 4)) := by
  have hz := linePt_mem_feasibleDomain (by linarith) ht_le
  rw [isLMOStep_iff]
  constructor
  · rintro ⟨hw_feas, heq⟩
    rw [sSup_inner_etaSubdiff_eq_sup' topFin2 topFin2_nonempty 1 1 hz hδ hη,
      sup'_approxLocalActiveSet_topFin2 hδ hη hz,
      etaGap_topFin2_linePt hδ hη ht_pos ht_le] at heq
    have hw_m := mem_feasibleDomain_iff.1 hw_feas
    have hw_sum : wHat.fst 0 + wHat.fst 1 = 1 := by
      simpa [Fin.sum_univ_two] using (Optimization.mem_stdSimplex_iff.1 hw_m.1).2
    rw [inner_gradG_topFin2_linePt t wHat hw_sum] at heq
    have h1 : 0 ≤ (t / 2) * (4 * wHat.fst 0 - wHat.snd 0) :=
      mul_nonneg (by linarith) (by linarith [(hw_m.2.1 0).1])
    have h2 : 0 ≤ (1 - t / 2) * (1 - wHat.snd 0) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (hw_m.2.2 0).2)
    have h3 : 0 ≤ 1 - wHat.snd 1 := sub_nonneg.2 (hw_m.2.2 1).2
    have h1_0 : (t / 2) * (4 * wHat.fst 0 - wHat.snd 0) = 0 := by linarith
    have h2_0 : (1 - t / 2) * (1 - wHat.snd 0) = 0 := by linarith
    have h3_0 : 1 - wHat.snd 1 = 0 := by linarith
    have hy0_eq : wHat.snd 0 = 1 := by
      have h := (mul_eq_zero.1 h2_0).resolve_left (by linarith)
      linarith
    have hy1_eq : wHat.snd 1 = 1 := by linarith
    have hx0_eq : wHat.fst 0 = 1 / 4 := by
      have h := (mul_eq_zero.1 h1_0).resolve_left (by linarith)
      linarith
    have hx1_eq : wHat.fst 1 = 3 / 4 := by linarith
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · change wHat.fst i = (linePt (-(1 / 4))).fst i
      fin_cases i
      · simp [linePt_fst_apply, hx0_eq]; norm_num
      · simp [linePt_fst_apply, hx1_eq]; norm_num
    · change wHat.snd i = (linePt (-(1 / 4))).snd i
      fin_cases i <;> simp [linePt_snd_apply, hy0_eq, hy1_eq]
  · intro hweq
    subst hweq
    refine ⟨linePt_mem_feasibleDomain le_rfl (by norm_num), ?_⟩
    rw [sSup_inner_etaSubdiff_eq_sup' topFin2 topFin2_nonempty 1 1 hz hδ hη,
      sup'_approxLocalActiveSet_topFin2 hδ hη hz,
      etaGap_topFin2_linePt hδ hη ht_pos ht_le,
      inner_gradG_topFin2_linePt t (linePt (-(1 / 4)))
        (by simp [linePt_fst_apply]; ring)]
    simp only [linePt_fst_apply, linePt_snd_apply, Fin.isValue, ↓reduceIte]
    ring

private lemma linePt_add_smul_sub (t α : ℝ) :
    linePt t + α • (linePt (-(1 / 4)) - linePt t) = linePt (t - α * (1 / 4 + t)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
  · change (linePt t + α • (linePt (-(1 / 4)) - linePt t)).fst i =
      (linePt (t - α * (1 / 4 + t))).fst i
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, linePt_fst_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
      one_ne_zero] <;> ring
  · change (linePt t + α • (linePt (-(1 / 4)) - linePt t)).snd i =
      (linePt (t - α * (1 / 4 + t))).snd i
    simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, linePt_snd_apply]
    ring

private lemma satisfiesArmijoStep_topFin2_iff {δ η σ t α : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / 4) (hα : 0 < α) :
    SatisfiesArmijoStep topFin2 topFin2_nonempty 1 1 (1 / 4) δ η σ
        (linePt t) (linePt (-(1 / 4)) - linePt t) α ↔
      α * (1 / 4 + t) ≤ 2 * (1 - σ) * t := by
  rw [satisfiesArmijoStep_iff, linePt_add_smul_sub, objG_topFin2_linePt, objG_topFin2_linePt,
    etaGap_topFin2_linePt hδ hη ht_pos ht_le]
  have hid : (t - α * (1 / 4 + t)) ^ 2 - 7 / 4 -
      (t ^ 2 - 7 / 4 - σ * α * (t / 2 + 2 * t ^ 2)) =
      α * (1 / 4 + t) * (α * (1 / 4 + t) - 2 * (1 - σ) * t) := by ring
  have hfac_pos : 0 < α * (1 / 4 + t) := mul_pos hα (by linarith)
  constructor
  · intro hle
    have hmul : α * (1 / 4 + t) * (α * (1 / 4 + t) - 2 * (1 - σ) * t) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right hmul hfac_pos]
  · intro hle
    have hmul : α * (1 / 4 + t) * (α * (1 / 4 + t) - 2 * (1 - σ) * t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (sub_nonpos.2 hle)
    linarith

private lemma norm_linePt_bot_sub (t : ℝ) :
    ‖linePt (-(1 / 4)) - linePt t‖ = Real.sqrt 2 * |1 / 4 + t| := by
  have hsq : ‖linePt (-(1 / 4)) - linePt t‖ ^ 2 = (Real.sqrt 2 * |1 / 4 + t|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, linePt_fst_apply, linePt_snd_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg _))]

/-! ### 6. Frank–Wolfe Step-Size and Convergence Errata Counterexamples -/

/-- Counterexample to `\eqref{eq:alpha_k_bound}` (line 1172) and the unscaled `η` convergence
rate of Theorem `\ref{thm:alg_conv}` (lines 1066–1085).

On `V = Fin 2` with `𝒰 = {⊤}`, `ε = 1 / 4`, `β = 1`, `γ = 1`, `δ = 3 / 10`, `η = 1 / 20`,
`σ = 1 / 4`, `ω = 1 / 10000`, `z₀ = ((3 / 4, 1 / 4), (1, 1))`, and
`zStar = ((1 / 2, 1 / 2), (1, 1))`:
1. All stated hypotheses of Algorithm `\ref{Alg. FW}` and Theorem `\ref{thm:alg_conv}` hold
   (`0 < δ`, `0 < η ≤ δ / (2 * L)`, `ω ∈ (0, 1)`, `σ ∈ (0, 1 / 2)`, and `zStar` minimizes `G`).
2. Along every Armijo Frank–Wolfe sequence starting at `z₀`, the accepted step `α₀ = ω ^ m₀` at
   `k = 0` strictly violates `\eqref{eq:alpha_k_bound}` (`α₀ ≤ ω = 1 / 10000 < 3 / 160`).
3. At `k = 900`, `bestGap ... 900 ≥ 9 / 50`, strictly exceeding the literal Theorem
   `\ref{thm:alg_conv}` upper bound for both `D = n + 1 = 3` and `D = n + 2 = 4`. -/
theorem exists_fin2_alg_conv_errata :
    let 𝒰 : Finset (SimpleGraph (Fin 2)) := {(⊤ : SimpleGraph (Fin 2))}
    let h𝒰 : 𝒰.Nonempty := Finset.singleton_nonempty _
    let δ : ℝ := 3 / 10
    let η : ℝ := 1 / 20
    let ω : ℝ := 1 / 10000
    let σ : ℝ := 1 / 4
    let z₀ : StateVec (Fin 2) := WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 4 : ℝ) else 1 / 4),
       WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
    let zStar : StateVec (Fin 2) := WithLp.toLp 2
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
       WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
    0 < δ ∧ 0 < η ∧ η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 4)) ∧
    ω ∈ Set.Ioo (0 : ℝ) 1 ∧ σ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    z₀ ∈ feasibleDomain (Fin 2) (1 / 4) ∧ zStar ∈ feasibleDomain (Fin 2) (1 / 4) ∧
    IsMinOn (objG 𝒰 h𝒰 1 1) (feasibleDomain (Fin 2) (1 / 4)) zStar ∧
    (∃ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ ∧
      IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) δ ω σ (fun _ ↦ η) zSeq) ∧
    (∀ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ →
      IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) δ ω σ (fun _ ↦ η) zSeq →
      (∃ (wHat : StateVec (Fin 2)) (m : ℕ),
        IsLMOStep 𝒰 h𝒰 1 1 (1 / 4) δ η (zSeq 0) wHat ∧
        zSeq 1 = zSeq 0 + (ω ^ m) • (wHat - zSeq 0) ∧
        ω ^ m < min 1 (min (η / ‖wHat - zSeq 0‖)
          (η * (1 - σ) * etaGap 𝒰 h𝒰 1 1 (1 / 4) δ η (zSeq 0) / ‖wHat - zSeq 0‖ ^ 2))) ∧
      (∀ D ∈ ({(Fintype.card (Fin 2) : ℝ) + 1, domainDiamBound (Fin 2)} : Set ℝ),
        let ρ := D * (objG 𝒰 h𝒰 1 1 (zSeq 0) - objG 𝒰 h𝒰 1 1 zStar) / σ
        ¬ (bestGap 𝒰 h𝒰 1 1 (1 / 4) δ (fun _ ↦ η) zSeq 900 ≤
          if (900 : ℝ) < ρ * (1 - σ) / η - 1 then ρ / (((900 : ℝ) + 1) * η)
          else Real.sqrt (ρ / (((900 : ℝ) + 1) * (1 - σ) * η))))) := by
  intro 𝒰 h𝒰 δ η ω σ z₀ zStar
  have hz₀_eq : z₀ = linePt (1 / 4) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · change z₀.fst i = (linePt (1 / 4)).fst i
      fin_cases i <;> simp only [z₀, linePt_fst_apply, WithLp.toLp_fst, PiLp.toLp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;> norm_num
    · change z₀.snd i = (linePt (1 / 4)).snd i
      simp [z₀, linePt_snd_apply, WithLp.toLp_snd, PiLp.toLp_apply]
  have hzStar_eq : zStar = linePt 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · change zStar.fst i = (linePt 0).fst i
      fin_cases i <;> simp only [zStar, linePt_fst_apply, WithLp.toLp_fst, PiLp.toLp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;> norm_num
    · change zStar.snd i = (linePt 0).snd i
      simp [zStar, linePt_snd_apply, WithLp.toLp_snd, PiLp.toLp_apply]
  have hL_le : lipschitzConst 𝒰 h𝒰 1 1 (1 / 4) ≤ 3 := lipschitzConst_topFin2_le
  have hL_pos : 0 < lipschitzConst 𝒰 h𝒰 1 1 (1 / 4) :=
    lipschitzConst_pos 𝒰 h𝒰 1 1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hη_le : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 4)) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp only [δ, η]
    linarith
  have hz₀ : z₀ ∈ feasibleDomain (Fin 2) (1 / 4) :=
    hz₀_eq ▸ linePt_mem_feasibleDomain (by norm_num) le_rfl
  have hzStar : zStar ∈ feasibleDomain (Fin 2) (1 / 4) :=
    hzStar_eq ▸ linePt_mem_feasibleDomain (by norm_num) (by norm_num)
  have hmin : IsMinOn (objG 𝒰 h𝒰 1 1) (feasibleDomain (Fin 2) (1 / 4)) zStar :=
    hzStar_eq ▸ isMinOn_objG_topFin2_linePt_zero
  have hω : ω ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [ω]; norm_num
  have hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [σ]; norm_num
  have hex : ∃ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ ∧
      IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) δ ω σ (fun _ ↦ η) zSeq :=
    exists_isArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) hz₀ (by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ hη_le) hω hσ01
  refine ⟨by norm_num, by norm_num, hη_le, hω, by dsimp only [σ]; norm_num,
    hz₀, hzStar, hmin, hex, fun zSeq hz0 hseq ↦ ?_⟩
  have hstep_pos : ∀ k : ℕ, k ≤ 900 →
      ∃ t : ℝ, 1 / 4 - (k : ℝ) / 20000 ≤ t ∧ t ≤ 1 / 4 ∧ zSeq k = linePt t := by
    intro k hk
    induction k with
    | zero => exact ⟨1 / 4, by norm_num, le_rfl, hz0.trans hz₀_eq⟩
    | succ k ih =>
      obtain ⟨t, ht_lo, ht_hi, hzk⟩ := ih (Nat.le_of_succ_le hk)
      have ht_ge5 : (1 / 5 : ℝ) ≤ t := by
        have hk900 : (k : ℝ) ≤ 900 := by exact_mod_cast (Nat.lt_of_succ_le hk).le
        linarith
      have ht_pos : 0 < t := by linarith
      obtain ⟨wHat, m, hlmo, harm, hmin_m, hnext⟩ :=
        (isArmijoFWSeq_def 𝒰 h𝒰 1 1 (1 / 4) δ ω σ _ _ ▸ hseq).2 k
      rw [hzk] at hlmo harm hmin_m hnext
      have hw_eq : wHat = linePt (-(1 / 4)) :=
        (isLMOStep_topFin2_linePt_iff (by norm_num) (by norm_num) ht_pos ht_hi wHat).1 hlmo
      rw [hw_eq] at harm hmin_m hnext
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero] at harm
        change SatisfiesArmijoStep topFin2 topFin2_nonempty 1 1 (1 / 4) δ η σ
          (linePt t) (linePt (-(1 / 4)) - linePt t) 1 at harm
        rw [satisfiesArmijoStep_topFin2_iff (by norm_num) (by norm_num)
          ht_pos ht_hi zero_lt_one] at harm
        dsimp only [σ] at harm
        linarith
      have hm1 : SatisfiesArmijoStep 𝒰 h𝒰 1 1 (1 / 4) δ η σ
          (linePt t) (linePt (-(1 / 4)) - linePt t) (ω ^ 1) := by
        change SatisfiesArmijoStep topFin2 topFin2_nonempty 1 1 (1 / 4) δ η σ
          (linePt t) (linePt (-(1 / 4)) - linePt t) (ω ^ 1)
        rw [pow_one, satisfiesArmijoStep_topFin2_iff (by norm_num) (by norm_num)
          ht_pos ht_hi (by dsimp only [ω]; norm_num)]
        dsimp only [ω, σ]
        linarith
      have hm_eq1 : m = 1 := by
        have hlt2 : ¬ 1 < m := fun h ↦ hmin_m 1 h hm1
        omega
      rw [hm_eq1, pow_one, linePt_add_smul_sub] at hnext
      refine ⟨t - ω * (1 / 4 + t), ?_, ?_, hnext⟩
      · have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1]
        dsimp only [ω]
        linarith
      · have hmul_nn : 0 ≤ ω * (1 / 4 + t) := mul_nonneg (by dsimp only [ω]; norm_num) (by linarith)
        linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨wHat, m, hlmo, harm, _, hnext⟩ :=
      (isArmijoFWSeq_def 𝒰 h𝒰 1 1 (1 / 4) δ ω σ _ _ ▸ hseq).2 0
    rw [hz0, hz₀_eq] at hlmo harm hnext
    have hw_eq : wHat = linePt (-(1 / 4)) :=
      (isLMOStep_topFin2_linePt_iff (by norm_num) (by norm_num) (by norm_num) le_rfl wHat).1 hlmo
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hw_eq, hm0, pow_zero] at harm
      change SatisfiesArmijoStep topFin2 topFin2_nonempty 1 1 (1 / 4) δ η σ
        (linePt (1 / 4)) (linePt (-(1 / 4)) - linePt (1 / 4)) 1 at harm
      rw [satisfiesArmijoStep_topFin2_iff (by norm_num) (by norm_num)
        (by norm_num) le_rfl zero_lt_one] at harm
      dsimp only [σ] at harm
      linarith
    have hm_le : ω ^ m ≤ 1 / 10000 := by
      have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm_ne0
      exact (pow_le_pow_of_le_one (by dsimp only [ω]; norm_num) (by dsimp only [ω]; norm_num)
        h1).trans_eq (by dsimp only [ω]; norm_num)
    have hnorm : ‖wHat - zSeq 0‖ = Real.sqrt 2 / 2 := by
      rw [hz0, hz₀_eq, hw_eq, norm_linePt_bot_sub,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4 + 1 / 4)]
      ring
    have hnorm_sq : ‖wHat - zSeq 0‖ ^ 2 = 1 / 2 := by
      rw [hnorm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hgap0 : etaGap 𝒰 h𝒰 1 1 (1 / 4) δ η (zSeq 0) = 1 / 4 := by
      have hgap_line : etaGap topFin2 topFin2_nonempty 1 1 (1 / 4) δ η (linePt (1 / 4)) =
          (1 / 4 : ℝ) / 2 + 2 * (1 / 4) ^ 2 :=
        etaGap_topFin2_linePt (by norm_num) (by norm_num) (by norm_num) le_rfl
      rw [hz0, hz₀_eq, hgap_line]
      norm_num
    have hsqrt_ge : (1 : ℝ) < Real.sqrt 2 := by
      have h12 : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hterm1 : (3 / 160 : ℝ) < η / ‖wHat - zSeq 0‖ := by
      rw [hnorm, div_div_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.2 zero_lt_two)]
      dsimp only [η]
      nlinarith
    have hterm2 : (3 / 160 : ℝ) = η * (1 - σ) * etaGap 𝒰 h𝒰 1 1 (1 / 4) δ η (zSeq 0) /
        ‖wHat - zSeq 0‖ ^ 2 := by
      rw [hnorm_sq, hgap0]
      dsimp only [η, σ]
      norm_num
    have hlmo' : IsLMOStep 𝒰 h𝒰 1 1 (1 / 4) δ η (zSeq 0) wHat := (hz0.trans hz₀_eq) ▸ hlmo
    have hnext' : zSeq 1 = zSeq 0 + (ω ^ m) • (wHat - zSeq 0) := (hz0.trans hz₀_eq) ▸ hnext
    refine ⟨wHat, m, hlmo', hnext', lt_of_le_of_lt hm_le (lt_min (by norm_num)
      (lt_min (by linarith) (by linarith)))⟩
  · intro D hD ρ
    have hbg_ge : (9 / 50 : ℝ) ≤ bestGap 𝒰 h𝒰 1 1 (1 / 4) δ (fun _ ↦ η) zSeq 900 := by
      rw [bestGap_def, Finset.le_inf'_iff]
      intro i hi
      have hik : i ≤ 900 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      obtain ⟨t, ht_lo, ht_hi, hzi⟩ := hstep_pos i hik
      have hi900 : (i : ℝ) ≤ 900 := by exact_mod_cast hik
      have ht_ge5 : (1 / 5 : ℝ) ≤ t := by linarith
      rw [hzi]
      have hgap_t := etaGap_topFin2_linePt (by norm_num : (0 : ℝ) ≤ δ)
        (by norm_num : (0 : ℝ) ≤ η) (by linarith) ht_hi
      have hgap_t' : etaGap 𝒰 h𝒰 1 1 (1 / 4) δ η (linePt t) = t / 2 + 2 * t ^ 2 := hgap_t
      rw [hgap_t']
      nlinarith
    have hobj_diff : objG 𝒰 h𝒰 1 1 (zSeq 0) - objG 𝒰 h𝒰 1 1 zStar = 1 / 16 := by
      rw [hz0, hz₀_eq, hzStar_eq, objG_topFin2_linePt, objG_topFin2_linePt]
      norm_num
    have hD_le : D ≤ 4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
      rcases hD with rfl | rfl
      · norm_num
      · rw [domainDiamBound_def, Fintype.card_fin]
        norm_num
    have hρ_le : ρ ≤ 1 := by
      dsimp only [ρ]
      rw [hobj_diff]
      dsimp only [σ]
      linarith
    have hbranch : ¬ ((900 : ℝ) < ρ * (1 - σ) / η - 1) := by
      have hup : ρ * (1 - σ) / η - 1 ≤ 14 := by
        dsimp only [σ, η]
        linarith
      linarith
    simp only [hbranch, ↓reduceIte]
    intro hle
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 50) (hbg_ge.trans hle) 2
    rw [Real.sq_sqrt (by
      have hρ_nn : 0 ≤ ρ := by
        dsimp only [ρ]
        rw [hobj_diff]
        have hD0 : 0 ≤ D := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
          rcases hD with rfl | rfl
          · norm_num
          · rw [domainDiamBound_def, Fintype.card_fin]
            norm_num
        dsimp only [σ]
        positivity
      positivity)] at hsq
    have hup : ρ / (((900 : ℝ) + 1) * (1 - σ) * η) ≤ 1 / (901 * (3 / 4) * (1 / 20)) := by
      dsimp only [σ, η]
      norm_num
      linarith
    linarith

/-- Counterexample to the branch threshold of `\eqref{eq:thm4_ck*}` in Theorem
`\ref{thm:final_convergence}` (line 1221).

On `V = Fin 2` with `𝒰 = {⊤}`, `ε = 1 / 4`, `β = 1`, `γ = 1`, `δ = 3 / 10`, `η₀ = 1 / 20`,
`τ = 1 / 2`, `ω = 1 / 2`, `σ = 1 / 4`, `z₀ = ((5001 / 10000, 4999 / 10000), (1, 1))`, and
`zStar = ((1 / 2, 1 / 2), (1, 1))`:
1. All hypotheses of Theorem `\ref{thm:final_convergence}` (and `δ < ω`) hold, and an infinite
   `IsArmijoFWSeq` starting from `z₀` exists.
2. For `k = 0`, the source threshold condition `0 < (ρ * (1 - σ) * (1 - τ) + 1) ^ (1 / (1 - τ)) - 1`
   holds strictly for both `D = n + 1 = 3` and `D = n + 2 = 4` (and even with `effStepRadius`),
   so `\eqref{eq:thm4_ck*}` selects its first branch `c_0^* ≤ ρ / S_0`.
3. Yet `bestGap ... 0 > 1 / 20000 > ρ / S_0`, violating `\eqref{eq:thm4_ck*}`. -/
theorem exists_fin2_final_convergence_branch_erratum :
    let 𝒰 : Finset (SimpleGraph (Fin 2)) := {(⊤ : SimpleGraph (Fin 2))}
    let h𝒰 : 𝒰.Nonempty := Finset.singleton_nonempty _
    let δ : ℝ := 3 / 10
    let η₀ : ℝ := 1 / 20
    let τ : ℝ := 1 / 2
    let ω : ℝ := 1 / 2
    let σ : ℝ := 1 / 4
    let ηSeq : ℕ → ℝ := fun k ↦ η₀ / ((1 + (k : ℝ)) ^ τ)
    let z₀ : StateVec (Fin 2) := WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (5001 / 10000 : ℝ) else 4999 / 10000),
       WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
    let zStar : StateVec (Fin 2) := WithLp.toLp 2
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
       WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
    0 < δ ∧ δ < ω ∧ 0 < η₀ ∧ η₀ ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 4)) ∧
    τ ∈ Set.Ioo (0 : ℝ) 1 ∧ ω ∈ Set.Ioo (0 : ℝ) 1 ∧ σ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    z₀ ∈ feasibleDomain (Fin 2) (1 / 4) ∧ zStar ∈ feasibleDomain (Fin 2) (1 / 4) ∧
    IsMinOn (objG 𝒰 h𝒰 1 1) (feasibleDomain (Fin 2) (1 / 4)) zStar ∧
    (∃ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ ∧
      IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) δ ω σ ηSeq zSeq) ∧
    (∀ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ →
      ∀ D ∈ ({(Fintype.card (Fin 2) : ℝ) + 1, domainDiamBound (Fin 2)} : Set ℝ),
      ∀ h₀ ∈ ({η₀, effStepRadius 𝒰 h𝒰 1 1 ω η₀} : Set ℝ),
        let ρ := D * (objG 𝒰 h𝒰 1 1 (zSeq 0) - objG 𝒰 h𝒰 1 1 zStar) / (σ * h₀)
        let S₀ : ℝ := ∑ i ∈ Finset.range 1, 1 / (((i : ℝ) + 1) ^ τ)
        (0 : ℝ) < (ρ * (1 - σ) * (1 - τ) + 1) ^ (1 / (1 - τ)) - 1 ∧
        ρ / S₀ < bestGap 𝒰 h𝒰 1 1 (1 / 4) δ ηSeq zSeq 0) := by
  intro 𝒰 h𝒰 δ η₀ τ ω σ ηSeq z₀ zStar
  have hz₀_eq : z₀ = linePt (1 / 10000) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · change z₀.fst i = (linePt (1 / 10000)).fst i
      fin_cases i <;> simp only [z₀, linePt_fst_apply, WithLp.toLp_fst, PiLp.toLp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;> norm_num
    · change z₀.snd i = (linePt (1 / 10000)).snd i
      simp [z₀, linePt_snd_apply, WithLp.toLp_snd, PiLp.toLp_apply]
  have hzStar_eq : zStar = linePt 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · change zStar.fst i = (linePt 0).fst i
      fin_cases i <;> simp only [zStar, linePt_fst_apply, WithLp.toLp_fst, PiLp.toLp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;> norm_num
    · change zStar.snd i = (linePt 0).snd i
      simp [zStar, linePt_snd_apply, WithLp.toLp_snd, PiLp.toLp_apply]
  have hL_le : lipschitzConst 𝒰 h𝒰 1 1 (1 / 4) ≤ 3 := lipschitzConst_topFin2_le
  have hη₀_le : η₀ ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 1 1 (1 / 4)) := by
    have hL_pos : 0 < lipschitzConst 𝒰 h𝒰 1 1 (1 / 4) :=
      lipschitzConst_pos 𝒰 h𝒰 1 1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rw [le_div_iff₀ (by positivity)]
    dsimp only [δ, η₀]
    linarith
  have hz₀ : z₀ ∈ feasibleDomain (Fin 2) (1 / 4) :=
    hz₀_eq ▸ linePt_mem_feasibleDomain (by norm_num) (by norm_num)
  have hzStar : zStar ∈ feasibleDomain (Fin 2) (1 / 4) :=
    hzStar_eq ▸ linePt_mem_feasibleDomain (by norm_num) (by norm_num)
  have hmin : IsMinOn (objG 𝒰 h𝒰 1 1) (feasibleDomain (Fin 2) (1 / 4)) zStar :=
    hzStar_eq ▸ isMinOn_objG_topFin2_linePt_zero
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [τ]; norm_num
  have hω : ω ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [ω]; norm_num
  have hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [σ]; norm_num
  have hp_ge1 : ∀ k : ℕ, 1 ≤ (1 + (k : ℝ)) ^ τ := fun k ↦
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hτ.1.le
  have hex : ∃ zSeq : ℕ → StateVec (Fin 2), zSeq 0 = z₀ ∧
      IsArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) δ ω σ ηSeq zSeq :=
    exists_isArmijoFWSeq 𝒰 h𝒰 1 1 (1 / 4) hz₀ (by norm_num)
      (fun k ↦ div_pos (by dsimp only [η₀]; norm_num) (zero_lt_one.trans_le (hp_ge1 k)))
      (fun k ↦ (div_le_self (by dsimp only [η₀]; norm_num) (hp_ge1 k)).trans hη₀_le)
      hω hσ01
  have hLgrad_le : gradLipschitzConst 𝒰 h𝒰 1 1 ≤ 3 := by
    rw [gradLipschitzConst_def]
    change (({(⊤ : SimpleGraph (Fin 2))} : Finset _).sup' _ _) ≤ 3
    rw [Finset.sup'_singleton]
    refine csSup_le ⟨‖gradG 1 1 (⊤ : SimpleGraph (Fin 2)) 0‖, 0,
      Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hzn : ‖z‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hz 2
      linarith
    have hsq : ‖gradG 1 1 (⊤ : SimpleGraph (Fin 2)) z‖ ^ 2 ≤ 9 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, gradG_fst, gradG_snd,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two,
        gradXG_one_top_fin2_apply _ 0, gradXG_one_top_fin2_apply _ 1,
        gradYG_apply, gradYG_apply] at ⊢
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two] at hzn
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs] at hzn ⊢
      nlinarith [sq_nonneg (z.fst 0 - z.fst 1)]
    nlinarith [norm_nonneg (gradG 1 1 (⊤ : SimpleGraph (Fin 2)) z)]
  have heff_ge : (1 / 60 : ℝ) ≤ effStepRadius 𝒰 h𝒰 1 1 ω η₀ := by
    rw [effStepRadius_def, domainDiamBound_def, Fintype.card_fin]
    have hLgrad_pos : 0 < gradLipschitzConst 𝒰 h𝒰 1 1 := gradLipschitzConst_pos 𝒰 h𝒰 1 1
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hb1 : (1 / 60 : ℝ) ≤ ω * η₀ / Real.sqrt (Fintype.card (Fin 2)) := by
      rw [Fintype.card_fin, Nat.cast_ofNat,
        le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
      dsimp only [ω, η₀]
      norm_num
      linarith
    have hb2 : (1 / 60 : ℝ) ≤ 2 * ω / gradLipschitzConst 𝒰 h𝒰 1 1 := by
      rw [le_div_iff₀ hLgrad_pos]
      dsimp only [ω]
      linarith
    exact le_min (by norm_num) (le_min hb1 hb2)
  refine ⟨by norm_num, by dsimp only [δ, ω]; norm_num, by norm_num, hη₀_le, hτ, hω,
    by dsimp only [σ]; norm_num, hz₀, hzStar, hmin, hex, ?_⟩
  intro zSeq hz0 D hD h₀ hh₀ ρ S₀
  have hS0 : S₀ = 1 := by
    dsimp only [S₀]
    norm_num
  have hh₀_ge : (1 / 60 : ℝ) ≤ h₀ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh₀
    rcases hh₀ with rfl | rfl
    · dsimp only [η₀]; norm_num
    · exact heff_ge
  have hD_pos : (0 : ℝ) < D := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl
    · norm_num
    · rw [domainDiamBound_def, Fintype.card_fin]; norm_num
  have hD_le : D ≤ 4 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl
    · norm_num
    · rw [domainDiamBound_def, Fintype.card_fin]; norm_num
  have hobj_diff : objG 𝒰 h𝒰 1 1 (zSeq 0) - objG 𝒰 h𝒰 1 1 zStar = 1 / 100000000 := by
    rw [hz0, hz₀_eq, hzStar_eq, objG_topFin2_linePt, objG_topFin2_linePt]
    norm_num
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    rw [hobj_diff]
    have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (by norm_num) hh₀_ge
    dsimp only [σ]
    positivity
  have hexp : 1 / (1 - τ) = 2 := by dsimp only [τ]; norm_num
  have hthr_pos : (0 : ℝ) < (ρ * (1 - σ) * (1 - τ) + 1) ^ (1 / (1 - τ)) - 1 := by
    rw [hexp, Real.rpow_two]
    have hinner : 0 < ρ * (1 - σ) * (1 - τ) := by
      dsimp only [σ, τ]
      positivity
    nlinarith
  have hρ_lt : ρ < 1 / 20000 := by
    dsimp only [ρ]
    rw [hobj_diff, div_lt_iff₀ (mul_pos (by dsimp only [σ]; norm_num) (by linarith))]
    have h1 : D * (1 / 100000000 : ℝ) ≤ 4 / 100000000 := by nlinarith
    have h2 : (1 / 20000 : ℝ) * (σ * h₀) ≥ (1 / 20000 : ℝ) * ((1 / 4 : ℝ) * (1 / 60)) := by
      dsimp only [σ]
      nlinarith
    linarith
  have hgap0 : 1 / 20000 < bestGap 𝒰 h𝒰 1 1 (1 / 4) δ ηSeq zSeq 0 := by
    rw [bestGap_def]
    refine lt_of_lt_of_le
      (by norm_num : (1 / 20000 : ℝ) < 1 / 10000 / 2 + 2 * (1 / 10000) ^ 2) ?_
    rw [Finset.le_inf'_iff]
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.1 (Finset.mem_range.1 hi)
    have hη₀_nn : 0 ≤ ηSeq 0 := by dsimp only [ηSeq, η₀, τ]; positivity
    have hgap_line := etaGap_topFin2_linePt (δ := δ) (η := ηSeq 0) (t := 1 / 10000)
      (by norm_num) hη₀_nn (by norm_num) (by norm_num)
    rw [hz0, hz₀_eq]
    exact hgap_line.ge
  refine ⟨hthr_pos, ?_⟩
  rw [hS0, div_one]
  exact hρ_lt.trans hgap0

end Papers.arxiv_2601_05644
