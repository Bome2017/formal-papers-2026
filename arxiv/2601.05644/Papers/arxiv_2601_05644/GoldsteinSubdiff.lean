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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2601_05644.Calculus
public import Papers.arxiv_2601_05644.CommonCliques

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Basic.Real.Basic

/-!
# Clarke and Goldstein-Type `η`-Subdifferentials for the Adversarial Min-Max Objective

Lipschitz and gradient-Lipschitz constants, the Hilbert-space Clarke subdifferential of `objG`,
`approxActiveMatrices`, `approxLinearSystem`, `approxLocalActiveSet`, and `etaSubdiff` from
Immanuel Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso, *"The Maximum Clique
Problem under Adversarial Uncertainty: a min-max approach"* (`arXiv:2601.05644`, `v1`).

## Main declarations

- `Papers.arxiv_2601_05644.lipschitzConst`, `Papers.arxiv_2601_05644.lipschitzConst_pos`,
  `Papers.arxiv_2601_05644.lipschitzOnWith_gU`, `Papers.arxiv_2601_05644.lipschitzOnWith_objG`,
  `Papers.arxiv_2601_05644.gradLipschitzConst`, `Papers.arxiv_2601_05644.hasLipschitzGrad_gU`.
- `Papers.arxiv_2601_05644.clarkeSubdiffG`, `Papers.arxiv_2601_05644.clarkeDirDeriv_objG_eq`,
  `Papers.arxiv_2601_05644.clarkeSubdiffG_eq_convexHull`.
- `Papers.arxiv_2601_05644.approxActiveMatrices`, `Papers.arxiv_2601_05644.approxLinearSystem`,
  `Papers.arxiv_2601_05644.approxLocalActiveSet`, `Papers.arxiv_2601_05644.etaSubdiff`,
  `Papers.arxiv_2601_05644.approxLocalActiveSet_zero_eq_activeMatrices`,
  `Papers.arxiv_2601_05644.etaSubdiff_zero_eq_clarkeSubdiffG`,
  `Papers.arxiv_2601_05644.etaSubdiff_mono`,
  `Papers.arxiv_2601_05644.prop_goldstein_subdiff_upper_semicont`,
  `Papers.arxiv_2601_05644.prop_goldstein_subdiff_iInter`.

## Source correspondence

`template.tex` Section 3.1 (lines 838–966): eq. (25), Clarke subdifferential, `𝒰^δ`,
system (26), Definitions 4 and 5, and Proposition 5.

## Formalization Notes

- Section 3.1 (eq. (25), lines 842–847) defines `L` as the maximum Euclidean norm of
  `∇ g_U(x, y)` on `Δ^V_ε` and states that `L` bounds the gradient Lipschitz constants of `g_U`.
  On `V = Fin 2` with the empty graph, `β = 1 / 2`, and large `γ`, the operator norm `L_∇` of
  `z ↦ ∇ g_U(z)` strictly exceeds `L` even along simplex directions; `lipschitzConst` formalizes
  eq. (25) while `gradLipschitzConst` formalizes `L_∇` in system (26).
- System (26) (lines 881–893) writes `‖(s, t) - (x, y)‖_∞ ≤ η / √n` while prose on line 893 and
  the proof of Proposition 5 require `(s, t) ∈ B_η(x, y) ∩ Δ^V_ε` (`‖w - z‖_2 ≤ η`). Because
  `(s, t) ∈ ℝ^{2n}` has `2n` coordinates, `approxLinearSystem` tightens the linear box radius to
  `η / √(2n)`, keeping system (26) purely linear while implying `‖w - z‖_2 ≤ η`.
-/

public section
open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644
variable {V : Type*} [Fintype V]

/-- Domain Lipschitz constant `L = max_{G ∈ 𝒰} sup_{z ∈ feasibleDomain V ε} ‖gradG β γ G z‖`. -/
noncomputable def lipschitzConst (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ) : ℝ :=
  𝒰.sup' h𝒰 fun G ↦ sSup ((fun z ↦ ‖gradG β γ G z‖) '' feasibleDomain V ε)
/-- Definitional unfolding of `lipschitzConst`. -/
theorem lipschitzConst_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ) :
    lipschitzConst 𝒰 h𝒰 β γ ε =
      𝒰.sup' h𝒰 fun G ↦ sSup ((fun z ↦ ‖gradG β γ G z‖) '' feasibleDomain V ε) := by
  unfold lipschitzConst; rfl
private lemma isCompact_image_norm_gradG (β γ ε : ℝ) (G : SimpleGraph V) :
    IsCompact ((fun z ↦ ‖gradG β γ G z‖) '' feasibleDomain V ε) :=
  (isCompact_feasibleDomain ε).image (continuous_gradG β γ G).norm
/-- Upper bound `‖gradG β γ G z‖ ≤ lipschitzConst 𝒰 h𝒰 β γ ε` on `feasibleDomain V ε`. -/
theorem norm_gradG_le_lipschitzConst {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε : ℝ} {G : SimpleGraph V} (hG : G ∈ 𝒰) {z : StateVec V} (hz : z ∈ feasibleDomain V ε) :
    ‖gradG β γ G z‖ ≤ lipschitzConst 𝒰 h𝒰 β γ ε := by
  rw [lipschitzConst_def]
  exact (le_csSup (isCompact_image_norm_gradG β γ ε G).bddAbove ⟨z, hz, rfl⟩).trans
    (Finset.le_sup' (fun H ↦ sSup ((fun w ↦ ‖gradG β γ H w‖) '' feasibleDomain V ε)) hG)
/-- Nonnegativity of `lipschitzConst 𝒰 h𝒰 β γ ε`. -/
theorem lipschitzConst_nonneg (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ) :
    0 ≤ lipschitzConst 𝒰 h𝒰 β γ ε := by
  rcases (feasibleDomain V ε).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
  · rw [lipschitzConst_def]
    have h0 : sSup ((fun w ↦ ‖gradG β γ h𝒰.choose w‖) '' feasibleDomain V ε) = 0 := by simp [hemp]
    exact h0 ▸ Finset.le_sup'
      (fun H ↦ sSup ((fun w ↦ ‖gradG β γ H w‖) '' feasibleDomain V ε)) h𝒰.choose_spec
  · exact (norm_nonneg _).trans (norm_gradG_le_lipschitzConst h𝒰 β γ h𝒰.choose_spec hz)
/-- Strict positivity `0 < lipschitzConst 𝒰 h𝒰 β γ ε` when `V` is nonempty and `ε ≤ 1`. -/
theorem lipschitzConst_pos [Nonempty V] (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ : ℝ) {ε : ℝ} (hε : ε ≤ 1) : 0 < lipschitzConst 𝒰 h𝒰 β γ ε := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let z : StateVec V := WithLp.toLp 2 (indicatorVec {v₀}, indicatorVec {v₀})
  have hz : z ∈ feasibleDomain V ε := by
    rw [mem_feasibleDomain_iff]
    have he_eq : z.fst = charVec {v₀} := by ext i; simp [z, indicatorVec_apply, charVec_apply]
    refine ⟨he_eq ▸ charVec_mem_stdSimplex (Finset.singleton_nonempty v₀), fun i ↦ ?_, fun i ↦ ?_⟩
    · change ε * indicatorVec {v₀} i ≤ indicatorVec {v₀} i ∧
        indicatorVec {v₀} i ≤ indicatorVec {v₀} i
      by_cases hi : i = v₀ <;> simp [indicatorVec_apply, hi, hε]
    · change 0 ≤ indicatorVec {v₀} i ∧ indicatorVec {v₀} i ≤ 1
      by_cases hi : i = v₀ <;> simp [indicatorVec_apply, hi]
  have hcoord : gradXG β h𝒰.choose z.fst v₀ = -1 := by
    rw [gradXG_apply, Matrix.mulVec, dotProduct]
    have hcongr : ∀ j : V, (β • (denseRegAdj V - regAdj h𝒰.choose) - regAdj h𝒰.choose) v₀ j *
        z.fst j = if j = v₀ then
          (β • (denseRegAdj V - regAdj h𝒰.choose) - regAdj h𝒰.choose) v₀ v₀ else 0 := fun j ↦ by
      change _ * indicatorVec {v₀} j = _; by_cases hj : j = v₀ <;> simp [indicatorVec_apply, hj]
    simp_rw [hcongr]; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, regAdj_apply]
  have h1 : (1 : ℝ) ≤ ‖(gradG β γ h𝒰.choose z).fst‖ := by
    rw [gradG_fst]; have hle := PiLp.norm_apply_le (gradXG β h𝒰.choose z.fst) v₀
    rw [hcoord, Real.norm_eq_abs] at hle; norm_num at hle; exact hle
  have h2 : ‖(gradG β γ h𝒰.choose z).fst‖ ≤ ‖gradG β γ h𝒰.choose z‖ := by
    have hsq : ‖(gradG β γ h𝒰.choose z).fst‖ ^ 2 ≤ ‖gradG β γ h𝒰.choose z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(gradG β γ h𝒰.choose z).snd‖]
    nlinarith [norm_nonneg (gradG β γ h𝒰.choose z).fst, norm_nonneg (gradG β γ h𝒰.choose z)]
  linarith [norm_gradG_le_lipschitzConst h𝒰 β γ h𝒰.choose_spec hz]
private lemma gU_smul_eq (β γ : ℝ) (G : SimpleGraph V) (c : ℝ) (w : StateVec V) :
    gU β γ G (c • w) = c ^ 2 * gU β γ G w := by
  have h1 := inner_gradG_self β γ G (c • w)
  rw [gradG_smul, real_inner_smul_left, real_inner_smul_right, inner_gradG_self] at h1
  linarith [show c * (c * (2 * gU β γ G w)) = 2 * (c ^ 2 * gU β γ G w) by ring]
private lemma gU_sub_eq_inner_midpoint (β γ : ℝ) (G : SimpleGraph V) (z₁ z₂ : StateVec V) :
    gU β γ G z₁ - gU β γ G z₂ =
      ⟪gradG β γ G ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂), z₁ - z₂⟫ := by
  have ha : gU β γ G z₁ = gU β γ G z₂ + ⟪gradG β γ G z₂, z₁ - z₂⟫ + gU β γ G (z₁ - z₂) := by
    simpa [add_sub_cancel] using gU_add_eq β γ G z₂ (z₁ - z₂)
  have hb : gU β γ G z₂ = gU β γ G z₁ + ⟪gradG β γ G z₁, z₂ - z₁⟫ + gU β γ G (z₂ - z₁) := by
    simpa [add_sub_cancel] using gU_add_eq β γ G z₁ (z₂ - z₁)
  have hneg : gU β γ G (z₂ - z₁) = gU β γ G (z₁ - z₂) := by
    have h := gU_smul_eq β γ G (-1) (z₁ - z₂)
    rw [show (-1 : ℝ) • (z₁ - z₂) = z₂ - z₁ by simp [neg_sub]] at h; linarith
  have hinn : ⟪gradG β γ G z₁, z₂ - z₁⟫ = -⟪gradG β γ G z₁, z₁ - z₂⟫ := by
    rw [← neg_sub z₁ z₂, inner_neg_right]
  rw [gradG_add, gradG_smul, gradG_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]; linarith
/-- Explicit Lipschitz bound `|gU β γ G z₁ - gU β γ G z₂| ≤ L * ‖z₁ - z₂‖` on `feasibleDomain`. -/
theorem abs_gU_sub_le_lipschitzConst {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε : ℝ} {G : SimpleGraph V} (hG : G ∈ 𝒰) {z₁ z₂ : StateVec V}
    (hz₁ : z₁ ∈ feasibleDomain V ε) (hz₂ : z₂ ∈ feasibleDomain V ε) :
    |gU β γ G z₁ - gU β γ G z₂| ≤ lipschitzConst 𝒰 h𝒰 β γ ε * ‖z₁ - z₂‖ := by
  have hm := convex_feasibleDomain ε hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [gU_sub_eq_inner_midpoint]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_gradG_le_lipschitzConst h𝒰 β γ hG hm) (norm_nonneg _))
/-- `gU β γ G` is `lipschitzConst 𝒰 h𝒰 β γ ε`-Lipschitz on `feasibleDomain V ε` for `G ∈ 𝒰`. -/
theorem lipschitzOnWith_gU {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ)
    {G : SimpleGraph V} (hG : G ∈ 𝒰) :
    LipschitzOnWith (Real.toNNReal (lipschitzConst 𝒰 h𝒰 β γ ε)) (gU β γ G) (feasibleDomain V ε) :=
  LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (lipschitzConst_nonneg 𝒰 h𝒰 β γ ε)]
    exact abs_gU_sub_le_lipschitzConst h𝒰 β γ hG hz₁ hz₂
/-- Explicit Lipschitz bound `|objG 𝒰 h𝒰 β γ z₁ - objG 𝒰 h𝒰 β γ z₂| ≤ L * ‖z₁ - z₂‖`. -/
theorem abs_objG_sub_le_lipschitzConst (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ)
    {z₁ z₂ : StateVec V} (hz₁ : z₁ ∈ feasibleDomain V ε) (hz₂ : z₂ ∈ feasibleDomain V ε) :
    |objG 𝒰 h𝒰 β γ z₁ - objG 𝒰 h𝒰 β γ z₂| ≤ lipschitzConst 𝒰 h𝒰 β γ ε * ‖z₁ - z₂‖ := by
  have hle : ∀ w₁ ∈ feasibleDomain V ε, ∀ w₂ ∈ feasibleDomain V ε,
      objG 𝒰 h𝒰 β γ w₁ ≤ objG 𝒰 h𝒰 β γ w₂ + lipschitzConst 𝒰 h𝒰 β γ ε * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂; rw [objG_le_iff]; intro G hG
    linarith [(le_abs_self (gU β γ G w₁ - gU β γ G w₂)).trans
      (abs_gU_sub_le_lipschitzConst h𝒰 β γ hG hw₁ hw₂), gU_le_objG h𝒰 β γ hG w₂]
  rw [abs_sub_le_iff]; refine ⟨by linarith [hle z₁ hz₁ z₂ hz₂], ?_⟩
  have hrev := hle z₂ hz₂ z₁ hz₁; rw [norm_sub_rev] at hrev; linarith
/-- `objG 𝒰 h𝒰 β γ` is `lipschitzConst 𝒰 h𝒰 β γ ε`-Lipschitz on `feasibleDomain V ε`. -/
theorem lipschitzOnWith_objG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ) :
    LipschitzOnWith (Real.toNNReal (lipschitzConst 𝒰 h𝒰 β γ ε)) (objG 𝒰 h𝒰 β γ)
      (feasibleDomain V ε) :=
  LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (lipschitzConst_nonneg 𝒰 h𝒰 β γ ε)]
    exact abs_objG_sub_le_lipschitzConst 𝒰 h𝒰 β γ ε hz₁ hz₂
/-- Exact global gradient Lipschitz constant `L_∇ = max_{G ∈ 𝒰} sup_{‖z‖ ≤ 1} ‖gradG β γ G z‖`. -/
noncomputable def gradLipschitzConst (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) :
    ℝ := 𝒰.sup' h𝒰 fun G ↦ sSup ((fun z : StateVec V ↦ ‖gradG β γ G z‖) '' Metric.closedBall 0 1)
/-- Definitional unfolding of `gradLipschitzConst`. -/
theorem gradLipschitzConst_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) :
    gradLipschitzConst 𝒰 h𝒰 β γ = 𝒰.sup' h𝒰 fun G ↦
      sSup ((fun z : StateVec V ↦ ‖gradG β γ G z‖) '' Metric.closedBall 0 1) := by
  unfold gradLipschitzConst; rfl
private lemma isCompact_unitBall_gradG (β γ : ℝ) (G : SimpleGraph V) :
    IsCompact ((fun z : StateVec V ↦ ‖gradG β γ G z‖) '' Metric.closedBall 0 1) :=
  (isCompact_closedBall (0 : StateVec V) 1).image (continuous_gradG β γ G).norm
private lemma gradG_zero (β γ : ℝ) (G : SimpleGraph V) : gradG β γ G 0 = 0 := by
  simpa using gradG_smul β γ G 0 (0 : StateVec V)
private lemma gradG_sub (β γ : ℝ) (G : SimpleGraph V) (z₁ z₂ : StateVec V) :
    gradG β γ G z₁ - gradG β γ G z₂ = gradG β γ G (z₁ - z₂) := by
  have hsm := gradG_smul β γ G (-1) z₂
  rw [sub_eq_add_neg z₁ z₂, gradG_add, sub_eq_add_neg]; congr 1; simpa using hsm.symm
/-- Nonnegativity of `gradLipschitzConst 𝒰 h𝒰 β γ`. -/
theorem gradLipschitzConst_nonneg (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) :
    0 ≤ gradLipschitzConst 𝒰 h𝒰 β γ := by
  rw [gradLipschitzConst_def]
  have hmem : (0 : ℝ) ∈ (fun z : StateVec V ↦ ‖gradG β γ h𝒰.choose z‖) '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [gradG_zero]⟩
  exact (le_csSup (isCompact_unitBall_gradG β γ h𝒰.choose).bddAbove hmem).trans
    (Finset.le_sup' (fun H ↦ sSup ((fun z : StateVec V ↦ ‖gradG β γ H z‖) '' Metric.closedBall 0 1))
      h𝒰.choose_spec)
/-- Global Lipschitz bound `‖gradG β γ G z₁ - gradG β γ G z₂‖ ≤ L_∇ * ‖z₁ - z₂‖` for `G ∈ 𝒰`. -/
theorem norm_gradG_sub_le_gradLipschitzConst {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty)
    (β γ : ℝ) {G : SimpleGraph V} (hG : G ∈ 𝒰) (z₁ z₂ : StateVec V) :
    ‖gradG β γ G z₁ - gradG β γ G z₂‖ ≤ gradLipschitzConst 𝒰 h𝒰 β γ * ‖z₁ - z₂‖ := by
  rw [gradG_sub]; set w := z₁ - z₂
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · simp [norm_eq_zero.1 hw0.symm, gradG_zero]
  · let u : StateVec V := ‖w‖⁻¹ • w
    have hu_mem : u ∈ Metric.closedBall (0 : StateVec V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hu_le : ‖gradG β γ G u‖ ≤ gradLipschitzConst 𝒰 h𝒰 β γ := by
      rw [gradLipschitzConst_def]
      exact (le_csSup (isCompact_unitBall_gradG β γ G).bddAbove ⟨u, hu_mem, rfl⟩).trans
        (Finset.le_sup'
          (fun H ↦ sSup ((fun z : StateVec V ↦ ‖gradG β γ H z‖) '' Metric.closedBall 0 1)) hG)
    have hsm : ‖gradG β γ G u‖ = ‖w‖⁻¹ * ‖gradG β γ G w‖ := by
      rw [gradG_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos)]
    rwa [hsm, inv_mul_le_iff₀ hw_pos, mul_comm] at hu_le
/-- Every component objective `gU β γ G` (`G ∈ 𝒰`) satisfies `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_gU {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {G : SimpleGraph V} (hG : G ∈ 𝒰) :
    TauCeti.HasLipschitzGrad (gradLipschitzConst 𝒰 h𝒰 β γ) (gU β γ G) (gradG β γ G) :=
  TauCeti.hasLipschitzGrad_iff.2 ⟨gradLipschitzConst_nonneg 𝒰 h𝒰 β γ, hasFDerivAt_gU β γ G,
    norm_gradG_sub_le_gradLipschitzConst h𝒰 β γ hG⟩
/-- Minimality of `gradLipschitzConst` among all common `HasLipschitzGrad` constants over `𝒰`. -/
theorem gradLipschitzConst_le_of_forall_hasLipschitzGrad {𝒰 : Finset (SimpleGraph V)}
    (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {K : ℝ}
    (hK : ∀ G ∈ 𝒰, TauCeti.HasLipschitzGrad K (gU β γ G) (gradG β γ G)) :
    gradLipschitzConst 𝒰 h𝒰 β γ ≤ K := by
  rw [gradLipschitzConst_def, Finset.sup'_le_iff]; intro G hG
  refine csSup_le ⟨‖gradG β γ G 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; have hlip := (hK G hG).lipschitz z 0
  rw [gradG_zero, sub_zero, sub_zero] at hlip
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  exact hlip.trans ((mul_le_mul_of_nonneg_left hzn (hK G hG).nonneg).trans_eq (mul_one K))
/-- Clarke subdifferential `∂G(z)` of `objG`, via `VariationalAnalysis.clarkeGradSubdiff`. -/
noncomputable def clarkeSubdiffG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : Set (StateVec V) :=
  VariationalAnalysis.clarkeGradSubdiff (objG 𝒰 h𝒰 β γ) z
/-- Definitional unfolding of `clarkeSubdiffG`. -/
theorem clarkeSubdiffG_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) :
    clarkeSubdiffG 𝒰 h𝒰 β γ z = VariationalAnalysis.clarkeGradSubdiff (objG 𝒰 h𝒰 β γ) z := by
  unfold clarkeSubdiffG; rfl
/-- Membership in `clarkeSubdiffG` via `VariationalAnalysis.clarkeGradSubdiff`. -/
@[simp, grind =]
theorem mem_clarkeSubdiffG_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty} {β γ : ℝ}
    {z g : StateVec V} : g ∈ clarkeSubdiffG 𝒰 h𝒰 β γ z ↔
      g ∈ VariationalAnalysis.clarkeGradSubdiff (objG 𝒰 h𝒰 β γ) z := by rw [clarkeSubdiffG_def]
/-- Clarke generalized directional derivative of `objG` equals the maximum of active gradients. -/
theorem clarkeDirDeriv_objG_eq (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z v : StateVec V) : VariationalAnalysis.clarkeDirDeriv (objG 𝒰 h𝒰 β γ) z v =
      (((activeMatrices 𝒰 h𝒰 β γ z).sup' (activeMatrices_nonempty 𝒰 h𝒰 β γ z)
        fun G ↦ ⟪gradG β γ G z, v⟫ : ℝ) : EReal) := by
  classical
  set A := activeMatrices 𝒰 h𝒰 β γ z; have hA : A.Nonempty := activeMatrices_nonempty 𝒰 h𝒰 β γ z
  set M : ℝ := A.sup' hA fun G ↦ ⟪gradG β γ G z, v⟫
  apply le_antisymm
  · have hopen : ∀ᶠ w in 𝓝 z, activeMatrices 𝒰 h𝒰 β γ w ⊆ A := by
      let I := 𝒰.filter fun G ↦ G ∉ A
      have hI : ∀ G ∈ I, ∀ᶠ w in 𝓝 z, gU β γ G w < objG 𝒰 h𝒰 β γ w := fun G hGI ↦ by
        rw [Finset.mem_filter] at hGI
        exact (isOpen_lt (continuous_gU β γ G) (continuous_objG 𝒰 h𝒰 β γ)).mem_nhds
          (lt_of_le_of_ne (gU_le_objG h𝒰 β γ hGI.1 z) fun heq ↦
            hGI.2 (mem_activeMatrices_iff.2 ⟨hGI.1, heq⟩))
      filter_upwards [(Filter.eventually_all_finset I).2 hI] with w hw G hGw
      by_contra hGA; exact (hw G (Finset.mem_filter.2 ⟨(mem_activeMatrices_iff.1 hGw).1, hGA⟩)).ne
        (mem_activeMatrices_iff.1 hGw).2
    have hev_eps : ∀ ε : ℝ, 0 < ε →
        VariationalAnalysis.clarkeDirDeriv (objG 𝒰 h𝒰 β γ) z v ≤ ((M + ε : ℝ) : EReal) := by
      intro ε hε; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hopen
      have hgev : ∀ G ∈ A, ∀ᶠ y in 𝓝 z, ⟪gradG β γ G y, v⟫ < M + ε / 2 := fun G hGA ↦
        (isOpen_lt ((continuous_gradG β γ G).inner continuous_const) continuous_const).mem_nhds
          (show ⟪gradG β γ G z, v⟫ < M + ε / 2 by
            linarith [Finset.le_sup' (fun H ↦ ⟪gradG β γ H z, v⟫) hGA])
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 ((Filter.eventually_all_finset A).2 hgev)
      let B : ℝ := A.sup' hA fun G ↦ |gU β γ G v|
      have hB_nn : 0 ≤ B :=
        (abs_nonneg _).trans (Finset.le_sup' (fun G ↦ |gU β γ G v|) hA.choose_spec)
      let t₀ : ℝ := min ((r / 2) / (‖v‖ + 1)) ((ε / 2) / (B + 1))
      have ht₀ : 0 < t₀ := lt_min (div_pos (half_pos hr) (by positivity))
        (div_pos (half_pos hε) (by positivity))
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]; refine sInf_le ?_
      filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds z (lt_min (half_pos hr) hr₁))
        (Ioo_mem_nhdsGT ht₀)] with p ⟨hy, ht⟩
      have ht_pos : 0 < p.2 := ht.1
      have hy_r2 : dist p.1 z < r / 2 := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)
      have hy_r1 : p.1 ∈ Metric.ball z r₁ :=
        Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
      have hstep_ball : p.1 + p.2 • v ∈ Metric.ball z r := by
        rw [Metric.mem_ball]
        have htv : ‖p.2 • v‖ < r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          nlinarith [norm_nonneg v,
            (lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_left _ _))]
        have hd : dist (p.1 + p.2 • v) p.1 = ‖p.2 • v‖ := by simp [dist_eq_norm]
        linarith [dist_triangle (p.1 + p.2 • v) p.1 z]
      obtain ⟨Gstar, hGstar⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ (p.1 + p.2 • v)
      have hGstar_A : Gstar ∈ A := hball hstep_ball hGstar
      have hquot_le : (objG 𝒰 h𝒰 β γ (p.1 + p.2 • v) - objG 𝒰 h𝒰 β γ p.1) / p.2 ≤
          (gU β γ Gstar (p.1 + p.2 • v) - gU β γ Gstar p.1) / p.2 := by
        refine div_le_div_of_nonneg_right ?_ ht_pos.le
        have ha := mem_activeMatrices_iff.1 hGstar; linarith [ha.2, gU_le_objG h𝒰 β γ ha.1 p.1]
      have hexp : (gU β γ Gstar (p.1 + p.2 • v) - gU β γ Gstar p.1) / p.2 =
          ⟪gradG β γ Gstar p.1, v⟫ + p.2 * gU β γ Gstar v := by
        rw [gU_add_eq, real_inner_smul_right, gU_smul_eq]; field_simp [ht_pos.ne']; ring
      have hrem : p.2 * gU β γ Gstar v ≤ ε / 2 := by
        nlinarith [Finset.le_sup' (fun G ↦ |gU β γ G v|) hGstar_A, le_abs_self (gU β γ Gstar v),
          (lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_right _ _))]
      rw [EReal.coe_le_coe_iff]; linarith [hball₁ hy_r1 Gstar hGstar_A]
    induction h : VariationalAnalysis.clarkeDirDeriv (objG 𝒰 h𝒰 β γ) z v using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have he := hev_eps ε hε; rwa [h, EReal.coe_le_coe_iff] at he
    | top =>
      have he := hev_eps 1 zero_lt_one; rw [h] at he
      exact absurd (top_le_iff.1 he) (EReal.coe_ne_top _)
  · obtain ⟨G₀, hG₀A, hG₀_eq⟩ := Finset.exists_mem_eq_sup' hA fun G ↦ ⟪gradG β γ G z, v⟫
    rw [show M = ⟪gradG β γ G₀ z, v⟫ from hG₀_eq, VariationalAnalysis.clarkeDirDeriv_def,
      Filter.limsup_eq]; refine le_sInf fun a ha ↦ ?_
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 ha
    have hzP : P z := mem_of_mem_nhds hP; have hG₀_mem := mem_activeMatrices_iff.1 hG₀A
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (((⟪gradG β γ G₀ z, v⟫ + t * gU β γ G₀ v : ℝ)) : EReal) ≤ a := by
      filter_upwards [hQ, self_mem_nhdsWithin] with t htQ ht_pos
      have ht_pos' : 0 < t := ht_pos
      have hle_div : (gU β γ G₀ (z + t • v) - gU β γ G₀ z) / t ≤
          (objG 𝒰 h𝒰 β γ (z + t • v) - objG 𝒰 h𝒰 β γ z) / t :=
        div_le_div_of_nonneg_right
          (by linarith [gU_le_objG h𝒰 β γ hG₀_mem.1 (z + t • v), hG₀_mem.2]) ht_pos'.le
      have hexp : (gU β γ G₀ (z + t • v) - gU β γ G₀ z) / t =
          ⟪gradG β γ G₀ z, v⟫ + t * gU β γ G₀ v := by
        rw [gU_add_eq, real_inner_smul_right, gU_smul_eq]; field_simp [ht_pos'.ne']; ring
      exact (EReal.coe_le_coe_iff.2 (hexp ▸ hle_div)).trans (hPQ hzP htQ)
    have hcont_line : Continuous fun t : ℝ ↦
        (((⟪gradG β γ G₀ z, v⟫ + t * gU β γ G₀ v : ℝ)) : EReal) :=
      continuous_coe_real_ereal.comp (continuous_const.add (continuous_id.mul continuous_const))
    exact le_of_tendsto (by simpa using (hcont_line.tendsto 0).mono_left nhdsWithin_le_nhds) hev_t
/-- Polytope characterization of `clarkeSubdiffG` as the convex hull of active gradients. -/
theorem clarkeSubdiffG_eq_convexHull (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : clarkeSubdiffG 𝒰 h𝒰 β γ z =
      convexHull ℝ ((fun G ↦ gradG β γ G z) '' activeMatrices 𝒰 h𝒰 β γ z) := by
  let S : Set (StateVec V) := (fun G ↦ gradG β γ G z) '' activeMatrices 𝒰 h𝒰 β γ z
  apply Set.Subset.antisymm
  · intro g hg; by_contra hnot
    have hfin : S.Finite := (activeMatrices 𝒰 h𝒰 β γ z).finite_toSet.image _
    obtain ⟨f, u, hfu, hug⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (hfin.isCompact_convexHull ℝ).isClosed hnot
    let v : StateVec V := (InnerProductSpace.toDual ℝ (StateVec V)).symm f
    have hfv : ∀ w : StateVec V, f w = ⟪w, v⟫ := fun w ↦ by
      have h2 := DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (StateVec V)).apply_symm_apply f) w
      change ⟪v, w⟫ = f w at h2; rw [real_inner_comm] at h2; exact h2.symm
    have hsup_lt : (activeMatrices 𝒰 h𝒰 β γ z).sup' (activeMatrices_nonempty 𝒰 h𝒰 β γ z)
        (fun G ↦ ⟪gradG β γ G z, v⟫) < u := by
      rw [Finset.sup'_lt_iff]; exact fun G hG ↦ hfv _ ▸ hfu _ (subset_convexHull ℝ S ⟨G, hG, rfl⟩)
    rw [mem_clarkeSubdiffG_iff,
      VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le] at hg
    have hgv := hg v
    rw [clarkeDirDeriv_objG_eq, EReal.coe_le_coe_iff] at hgv; rw [hfv] at hug; linarith
  · refine convexHull_min ?_ (by rw [clarkeSubdiffG_def]; exact
      VariationalAnalysis.convex_clarkeGradSubdiff _ _)
    rintro _ ⟨G, hG, rfl⟩
    rw [mem_clarkeSubdiffG_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v; rw [clarkeDirDeriv_objG_eq, EReal.coe_le_coe_iff]
    exact Finset.le_sup' (fun H ↦ ⟪gradG β γ H z, v⟫) hG
/-- `clarkeSubdiffG 𝒰 h𝒰 β γ z` is always nonempty. -/
theorem clarkeSubdiffG_nonempty (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : (clarkeSubdiffG 𝒰 h𝒰 β γ z).Nonempty := by
  obtain ⟨G, hG⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ z
  rw [clarkeSubdiffG_eq_convexHull]; exact ⟨gradG β γ G z, subset_convexHull ℝ _ ⟨G, hG, rfl⟩⟩
/-- `clarkeSubdiffG 𝒰 h𝒰 β γ z` is convex. -/
theorem convex_clarkeSubdiffG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : Convex ℝ (clarkeSubdiffG 𝒰 h𝒰 β γ z) := by
  rw [clarkeSubdiffG_def]; exact VariationalAnalysis.convex_clarkeGradSubdiff _ _
/-- `clarkeSubdiffG 𝒰 h𝒰 β γ z` is compact. -/
theorem isCompact_clarkeSubdiffG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : IsCompact (clarkeSubdiffG 𝒰 h𝒰 β γ z) := by
  rw [clarkeSubdiffG_eq_convexHull]
  exact ((activeMatrices 𝒰 h𝒰 β γ z).finite_toSet.image _).isCompact_convexHull ℝ
/-- Set `𝒰^δ(z)` of `δ`-approximately active matrices `{G ∈ 𝒰 | objG z - δ ≤ gU G z}`. -/
noncomputable def approxActiveMatrices (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ δ : ℝ)
    (z : StateVec V) : Finset (SimpleGraph V) := by
  classical exact 𝒰.filter fun G ↦ objG 𝒰 h𝒰 β γ z - δ ≤ gU β γ G z
/-- Definitional unfolding of `approxActiveMatrices`. -/
theorem approxActiveMatrices_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ δ : ℝ)
    (z : StateVec V) : approxActiveMatrices 𝒰 h𝒰 β γ δ z = by
      classical exact 𝒰.filter fun G ↦ objG 𝒰 h𝒰 β γ z - δ ≤ gU β γ G z := by
  unfold approxActiveMatrices; rfl
/-- Membership characterization for `approxActiveMatrices`. -/
@[simp, grind =]
theorem mem_approxActiveMatrices_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty} {β γ δ : ℝ}
    {z : StateVec V} {G : SimpleGraph V} :
    G ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z ↔ G ∈ 𝒰 ∧ objG 𝒰 h𝒰 β γ z - δ ≤ gU β γ G z := by
  classical rw [approxActiveMatrices_def, Finset.mem_filter]
/-- `approxActiveMatrices` is a subset of `𝒰`. -/
theorem approxActiveMatrices_subset (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ δ : ℝ)
    (z : StateVec V) : approxActiveMatrices 𝒰 h𝒰 β γ δ z ⊆ 𝒰 :=
  fun _ h ↦ (mem_approxActiveMatrices_iff.1 h).1
/-- For `0 ≤ δ`, every active matrix at `z` is `δ`-approximately active at `z`. -/
theorem activeMatrices_subset_approxActiveMatrices_of_nonneg (𝒰 : Finset (SimpleGraph V))
    (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : StateVec V) :
    activeMatrices 𝒰 h𝒰 β γ z ⊆ approxActiveMatrices 𝒰 h𝒰 β γ δ z := fun _ hG ↦
  let ⟨hG𝒰, heq⟩ := mem_activeMatrices_iff.1 hG; mem_approxActiveMatrices_iff.2 ⟨hG𝒰, by linarith⟩
/-- For `0 ≤ δ`, `approxActiveMatrices 𝒰 h𝒰 β γ δ z` is nonempty. -/
theorem approxActiveMatrices_nonempty (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : StateVec V) : (approxActiveMatrices 𝒰 h𝒰 β γ δ z).Nonempty :=
  (activeMatrices_nonempty 𝒰 h𝒰 β γ z).mono
    (activeMatrices_subset_approxActiveMatrices_of_nonneg 𝒰 h𝒰 β γ hδ z)
private lemma two_mul_lipschitzConst_le_of_le_div (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ ε : ℝ) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) :
    2 * lipschitzConst 𝒰 h𝒰 β γ ε * η ≤ δ := by
  rcases eq_or_lt_of_le (lipschitzConst_nonneg 𝒰 h𝒰 β γ ε) with hL0 | hL_pos
  · rw [← hL0, mul_zero, zero_mul]; exact hδ
  · linarith [(le_div_iff₀ (by positivity : 0 < 2 * lipschitzConst 𝒰 h𝒰 β γ ε)).1 hη]
/-- Active-set perturbation stability under `0 ≤ δ` and `‖z' - z‖ ≤ η ≤ δ / (2 * L)`. -/
theorem activeMatrices_subset_approxActiveMatrices (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ ε : ℝ) {δ η : ℝ} {z z' : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hz' : z' ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) (hdist : ‖z' - z‖ ≤ η)
    (hη : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) :
    activeMatrices 𝒰 h𝒰 β γ z' ⊆ approxActiveMatrices 𝒰 h𝒰 β γ δ z := by
  intro G hG; obtain ⟨hG𝒰, heq⟩ := mem_activeMatrices_iff.1 hG
  refine mem_approxActiveMatrices_iff.2 ⟨hG𝒰, ?_⟩
  have h2L := two_mul_lipschitzConst_le_of_le_div 𝒰 h𝒰 β γ ε hδ hη
  have hL_nn := lipschitzConst_nonneg 𝒰 h𝒰 β γ ε
  have h1 : gU β γ G z' - gU β γ G z ≤ lipschitzConst 𝒰 h𝒰 β γ ε * η :=
    ((le_abs_self _).trans (abs_gU_sub_le_lipschitzConst h𝒰 β γ hG𝒰 hz' hz)).trans
      (mul_le_mul_of_nonneg_left hdist hL_nn)
  have h2 : objG 𝒰 h𝒰 β γ z - objG 𝒰 h𝒰 β γ z' ≤ lipschitzConst 𝒰 h𝒰 β γ ε * η := by
    have hobj := (le_abs_self _).trans (abs_objG_sub_le_lipschitzConst 𝒰 h𝒰 β γ ε hz hz')
    rw [norm_sub_rev] at hobj; exact hobj.trans (mul_le_mul_of_nonneg_left hdist hL_nn)
  linarith
private lemma nonempty_of_mem_feasibleDomain {ε : ℝ} {w : StateVec V}
    (hw : w ∈ feasibleDomain V ε) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.1 hne
  have hsum := (Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 hw).1).2
  simp at hsum
private lemma nonneg_of_linfty_two_card {z w : StateVec V} {ε η : ℝ} (hw : w ∈ feasibleDomain V ε)
    (hfst : ∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V)) : 0 ≤ η := by
  obtain ⟨i⟩ := nonempty_of_mem_feasibleDomain hw
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hsq : 0 < Real.sqrt (2 * (Fintype.card V : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rcases div_nonneg_iff.1 ((abs_nonneg (w.fst i - z.fst i)).trans (hfst i)) with h | h
  · exact h.1
  · exact absurd h.2 hsq.not_ge
private lemma norm_sub_le_of_linfty_two_card {z w : StateVec V} {η : ℝ} (hη : 0 ≤ η)
    (hfst : ∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V))
    (hsnd : ∀ i : V, |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V)) :
    ‖w - z‖ ≤ η := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have h0 : w - z = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext isEmptyElim) (PiLp.ext isEmptyElim))
    rw [h0, norm_zero]; exact hη
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Nat.pos_of_ne_zero hV)
    have hnorm_sq : ‖w - z‖ ^ 2 ≤ η ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : V, ‖(w - z).fst i‖ ^ 2 ≤
          (Fintype.card V : ℝ) * (η / Real.sqrt (2 * Fintype.card V)) ^ 2 := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        rw [Real.norm_eq_abs, WithLp.sub_fst, PiLp.sub_apply]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfst i) 2
      have h2 : ∑ i : V, ‖(w - z).snd i‖ ^ 2 ≤
          (Fintype.card V : ℝ) * (η / Real.sqrt (2 * Fintype.card V)) ^ 2 := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        rw [Real.norm_eq_abs, WithLp.sub_snd, PiLp.sub_apply]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsnd i) 2
      have hid :
          2 * ((Fintype.card V : ℝ) * (η / Real.sqrt (2 * Fintype.card V)) ^ 2) = η ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne']
      linarith
    exact le_of_sq_le_sq hnorm_sq hη
/-- Linearized Taylor feasibility system testing approximate local activity of `Gbar` near `z`. -/
def approxLinearSystem (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) (Gbar : SimpleGraph V) (w : StateVec V) : Prop :=
  (∀ G ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z, ⟪gradG β γ G z - gradG β γ Gbar z, w - z⟫ ≤
    gU β γ Gbar z - gU β γ G z + gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2) ∧
  (∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
  (∀ i : V, |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
  w ∈ feasibleDomain V ε
/-- Definitional unfolding of `approxLinearSystem`. -/
theorem approxLinearSystem_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) (Gbar : SimpleGraph V) (w : StateVec V) :
    approxLinearSystem 𝒰 h𝒰 β γ ε δ η z Gbar w =
      ((∀ G ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z, ⟪gradG β γ G z - gradG β γ Gbar z, w - z⟫ ≤
        gU β γ Gbar z - gU β γ G z + gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2) ∧
      (∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
      (∀ i : V, |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
      w ∈ feasibleDomain V ε) := by unfold approxLinearSystem; rfl
/-- Logical characterization of `approxLinearSystem`. -/
@[simp, grind =]
theorem approxLinearSystem_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty} {β γ ε δ η : ℝ}
    {z : StateVec V} {Gbar : SimpleGraph V} {w : StateVec V} :
    approxLinearSystem 𝒰 h𝒰 β γ ε δ η z Gbar w ↔
      (∀ G ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z, ⟪gradG β γ G z - gradG β γ Gbar z, w - z⟫ ≤
        gU β γ Gbar z - gU β γ G z + gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2) ∧
      (∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
      (∀ i : V, |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V)) ∧
      w ∈ feasibleDomain V ε := by rw [approxLinearSystem_def]
/-- Approximate local active set `𝒰_η(z)` of matrices in `𝒰^δ(z)` admitting a feasible `w`. -/
noncomputable def approxLocalActiveSet (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ ε δ η : ℝ) (z : StateVec V) : Finset (SimpleGraph V) := by
  classical exact (approxActiveMatrices 𝒰 h𝒰 β γ δ z).filter fun Gbar ↦
    ∃ w : StateVec V, approxLinearSystem 𝒰 h𝒰 β γ ε δ η z Gbar w
/-- Definitional unfolding of `approxLocalActiveSet`. -/
theorem approxLocalActiveSet_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z = by
      classical exact (approxActiveMatrices 𝒰 h𝒰 β γ δ z).filter fun Gbar ↦
        ∃ w : StateVec V, approxLinearSystem 𝒰 h𝒰 β γ ε δ η z Gbar w := by
  unfold approxLocalActiveSet; rfl
/-- Membership characterization for `approxLocalActiveSet`. -/
@[simp, grind =]
theorem mem_approxLocalActiveSet_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty}
    {β γ ε δ η : ℝ} {z : StateVec V} {Gbar : SimpleGraph V} :
    Gbar ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z ↔ Gbar ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z ∧
      ∃ w : StateVec V, approxLinearSystem 𝒰 h𝒰 β γ ε δ η z Gbar w := by
  classical rw [approxLocalActiveSet_def, Finset.mem_filter]
/-- `approxLocalActiveSet` is a subset of `approxActiveMatrices`. -/
theorem approxLocalActiveSet_subset_approxActiveMatrices (𝒰 : Finset (SimpleGraph V))
    (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ) (z : StateVec V) :
    approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z ⊆ approxActiveMatrices 𝒰 h𝒰 β γ δ z :=
  fun _ h ↦ (mem_approxLocalActiveSet_iff.1 h).1
/-- `approxLocalActiveSet` is a subset of `𝒰`. -/
theorem approxLocalActiveSet_subset (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ ε δ η : ℝ) (z : StateVec V) : approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z ⊆ 𝒰 :=
  (approxLocalActiveSet_subset_approxActiveMatrices 𝒰 h𝒰 β γ ε δ η z).trans
    (approxActiveMatrices_subset 𝒰 h𝒰 β γ δ z)
/-- Taylor-activity inclusion for matrices active at a perturbed feasible point `w` near `z`. -/
theorem mem_approxLocalActiveSet_of_mem_activeMatrices {𝒰 : Finset (SimpleGraph V)}
    (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {ε δ η : ℝ} {z w : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hw : w ∈ feasibleDomain V ε) (hδ : 0 ≤ δ)
    (hfst : ∀ i : V, |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V))
    (hsnd : ∀ i : V, |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V))
    (hη : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) {Gbar : SimpleGraph V}
    (hGbar : Gbar ∈ activeMatrices 𝒰 h𝒰 β γ w) : Gbar ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z := by
  have hη0 : 0 ≤ η := nonneg_of_linfty_two_card hw hfst
  have hdist : ‖w - z‖ ≤ η := norm_sub_le_of_linfty_two_card hη0 hfst hsnd
  refine mem_approxLocalActiveSet_iff.2
    ⟨activeMatrices_subset_approxActiveMatrices 𝒰 h𝒰 β γ ε hz hw hδ hdist hη hGbar, w,
      approxLinearSystem_iff.2 ⟨fun G hG ↦ ?_, hfst, hsnd, hw⟩⟩
  have hG𝒰 : G ∈ 𝒰 := (mem_approxActiveMatrices_iff.1 hG).1
  have hGbar𝒰 : Gbar ∈ 𝒰 := (mem_activeMatrices_iff.1 hGbar).1
  have hact : gU β γ G w ≤ gU β γ Gbar w :=
    (mem_activeMatrices_iff.1 hGbar).2 ▸ gU_le_objG h𝒰 β γ hG𝒰 w
  have ht1 := (abs_le.1 ((hasLipschitzGrad_gU h𝒰 β γ hGbar𝒰).abs_sub_sub_inner_le z w)).2
  have ht2 := (abs_le.1 ((hasLipschitzGrad_gU h𝒰 β γ hG𝒰).abs_sub_sub_inner_le z w)).1
  have hrem : gradLipschitzConst 𝒰 h𝒰 β γ * ‖w - z‖ ^ 2 ≤
      gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
      (gradLipschitzConst_nonneg 𝒰 h𝒰 β γ)
  rw [inner_sub_left]; linarith
/-- Goldstein-type `η`-subdifferential `∂_η G(z)` as the convex hull of `𝒰_η(z)` gradients. -/
noncomputable def etaSubdiff (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : Set (StateVec V) :=
  convexHull ℝ ((fun G ↦ gradG β γ G z) '' approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z)
/-- Definitional unfolding of `etaSubdiff`. -/
theorem etaSubdiff_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : etaSubdiff 𝒰 h𝒰 β γ ε δ η z =
      convexHull ℝ ((fun G ↦ gradG β γ G z) '' approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z) := by
  unfold etaSubdiff; rfl
/-- Every matrix in `approxLocalActiveSet` contributes its gradient to `etaSubdiff`. -/
theorem gradG_mem_etaSubdiff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty} {β γ ε δ η : ℝ}
    {z : StateVec V} {G : SimpleGraph V} (hG : G ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z) :
    gradG β γ G z ∈ etaSubdiff 𝒰 h𝒰 β γ ε δ η z := by
  rw [etaSubdiff_def]; exact subset_convexHull ℝ _ ⟨G, hG, rfl⟩
/-- Every matrix active at `z ∈ feasibleDomain V ε` belongs to `approxLocalActiveSet` (`0 ≤ η`). -/
theorem activeMatrices_subset_approxLocalActiveSet (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ : ℝ) {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) : activeMatrices 𝒰 h𝒰 β γ z ⊆ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z := by
  intro Gbar hGbar
  refine mem_approxLocalActiveSet_iff.2
    ⟨activeMatrices_subset_approxActiveMatrices_of_nonneg 𝒰 h𝒰 β γ hδ z hGbar, z, ?_⟩
  rw [approxLinearSystem_iff]
  have hdiv_nn : 0 ≤ η / Real.sqrt (2 * Fintype.card V) := div_nonneg hη (Real.sqrt_nonneg _)
  refine ⟨fun G hG ↦ ?_, fun _ ↦ by rw [sub_self, abs_zero]; exact hdiv_nn,
    fun _ ↦ by rw [sub_self, abs_zero]; exact hdiv_nn, hz⟩
  rw [sub_self, inner_zero_right]
  have hle : gU β γ G z ≤ gU β γ Gbar z :=
    (mem_activeMatrices_iff.1 hGbar).2 ▸ gU_le_objG h𝒰 β γ (mem_approxActiveMatrices_iff.1 hG).1 z
  linarith [mul_nonneg (gradLipschitzConst_nonneg 𝒰 h𝒰 β γ) (sq_nonneg η)]
/-- `approxLocalActiveSet` is nonempty for `z ∈ feasibleDomain V ε`, `0 ≤ δ`, and `0 ≤ η`. -/
theorem approxLocalActiveSet_nonempty (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    (approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z).Nonempty :=
  (activeMatrices_nonempty 𝒰 h𝒰 β γ z).mono
    (activeMatrices_subset_approxLocalActiveSet 𝒰 h𝒰 β γ hz hδ hη)
/-- `etaSubdiff` is nonempty for `z ∈ feasibleDomain V ε`, `0 ≤ δ`, and `0 ≤ η`. -/
theorem etaSubdiff_nonempty (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε δ η : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    (etaSubdiff 𝒰 h𝒰 β γ ε δ η z).Nonempty :=
  let ⟨G, hG⟩ := approxLocalActiveSet_nonempty 𝒰 h𝒰 β γ hz hδ hη
  ⟨gradG β γ G z, gradG_mem_etaSubdiff hG⟩
/-- `etaSubdiff` is convex. -/
theorem convex_etaSubdiff (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : Convex ℝ (etaSubdiff 𝒰 h𝒰 β γ ε δ η z) := by
  rw [etaSubdiff_def]; exact convex_convexHull ℝ _
/-- `etaSubdiff` is compact. -/
theorem isCompact_etaSubdiff (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : IsCompact (etaSubdiff 𝒰 h𝒰 β γ ε δ η z) := by
  rw [etaSubdiff_def]
  exact ((approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z).finite_toSet.image _).isCompact_convexHull ℝ
/-- `etaSubdiff` is closed. -/
theorem isClosed_etaSubdiff (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ η : ℝ)
    (z : StateVec V) : IsClosed (etaSubdiff 𝒰 h𝒰 β γ ε δ η z) :=
  (isCompact_etaSubdiff 𝒰 h𝒰 β γ ε δ η z).isClosed
/-- At radius `η = 0`, `approxLocalActiveSet` equals `activeMatrices`. -/
theorem approxLocalActiveSet_zero_eq_activeMatrices (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ : ℝ) {ε δ : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) :
    approxLocalActiveSet 𝒰 h𝒰 β γ ε δ 0 z = activeMatrices 𝒰 h𝒰 β γ z := by
  apply Finset.Subset.antisymm
  · intro Gbar hGbar; obtain ⟨hGbar_approx, w, hw⟩ := mem_approxLocalActiveSet_iff.1 hGbar
    rw [approxLinearSystem_iff] at hw
    have hw_eq : w = z := sub_eq_zero.1 (norm_le_zero_iff.1 (norm_sub_le_of_linfty_two_card le_rfl
      (by simpa using hw.2.1) (by simpa using hw.2.2.1)))
    obtain ⟨Gstar, hGstar⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ z
    have hineq := hw.1 Gstar
      (activeMatrices_subset_approxActiveMatrices_of_nonneg 𝒰 h𝒰 β γ hδ z hGstar)
    rw [hw_eq] at hineq
    simp only [sub_self, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hineq
    have hGbar𝒰 : Gbar ∈ 𝒰 := (mem_approxActiveMatrices_iff.1 hGbar_approx).1
    exact mem_activeMatrices_iff.2 ⟨hGbar𝒰, le_antisymm (gU_le_objG h𝒰 β γ hGbar𝒰 z)
      (by linarith [(mem_activeMatrices_iff.1 hGstar).2])⟩
  · exact activeMatrices_subset_approxLocalActiveSet 𝒰 h𝒰 β γ hz hδ le_rfl
/-- At radius `η = 0`, `etaSubdiff` coincides with `clarkeSubdiffG`. -/
theorem etaSubdiff_zero_eq_clarkeSubdiffG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ : ℝ) {ε δ : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) :
    etaSubdiff 𝒰 h𝒰 β γ ε δ 0 z = clarkeSubdiffG 𝒰 h𝒰 β γ z := by
  rw [etaSubdiff_def, approxLocalActiveSet_zero_eq_activeMatrices 𝒰 h𝒰 β γ hz hδ,
    clarkeSubdiffG_eq_convexHull]
/-- Monotonicity of `approxLocalActiveSet` in the radius parameter `η₁ ≤ η₂`. -/
theorem approxLocalActiveSet_mono (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (z : StateVec V) :
    approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η₁ z ⊆ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η₂ z := by
  intro Gbar hGbar; obtain ⟨hGbar_approx, w, hw⟩ := mem_approxLocalActiveSet_iff.1 hGbar
  rw [approxLinearSystem_iff] at hw
  have hη₁ : 0 ≤ η₁ := nonneg_of_linfty_two_card hw.2.2.2 hw.2.1
  have hrem : gradLipschitzConst 𝒰 h𝒰 β γ * η₁ ^ 2 ≤ gradLipschitzConst 𝒰 h𝒰 β γ * η₂ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη₁ hη 2) (gradLipschitzConst_nonneg 𝒰 h𝒰 β γ)
  have hdiv : η₁ / Real.sqrt (2 * Fintype.card V) ≤ η₂ / Real.sqrt (2 * Fintype.card V) :=
    div_le_div_of_nonneg_right hη (Real.sqrt_nonneg _)
  exact mem_approxLocalActiveSet_iff.2 ⟨hGbar_approx, w, approxLinearSystem_iff.2
    ⟨fun G hG ↦ (hw.1 G hG).trans (by linarith),
      fun i ↦ (hw.2.1 i).trans hdiv, fun i ↦ (hw.2.2.1 i).trans hdiv, hw.2.2.2⟩⟩
/-- Monotonicity of `etaSubdiff` in the radius parameter `η₁ ≤ η₂`. -/
theorem etaSubdiff_mono (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ ε δ : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (z : StateVec V) :
    etaSubdiff 𝒰 h𝒰 β γ ε δ η₁ z ⊆ etaSubdiff 𝒰 h𝒰 β γ ε δ η₂ z := by
  rw [etaSubdiff_def, etaSubdiff_def]
  exact convexHull_mono (Set.image_mono (approxLocalActiveSet_mono 𝒰 h𝒰 β γ ε δ hη z))
private lemma mem_approxLocalActiveSet_of_frequently {𝒰 : Finset (SimpleGraph V)}
    (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {ε δ η : ℝ} (hδ : 0 < δ)
    (hη : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε)) {zseq : ℕ → StateVec V} {z : StateVec V}
    (hzseq : ∀ k, zseq k ∈ feasibleDomain V ε) (hz_tendsto : Tendsto zseq atTop (𝓝 z))
    {Gbar : SimpleGraph V}
    (hfreq : ∃ᶠ k in atTop, Gbar ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η (zseq k)) :
    Gbar ∈ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z := by
  have hz : z ∈ feasibleDomain V ε :=
    (isClosed_feasibleDomain ε).mem_of_tendsto hz_tendsto (Filter.Eventually.of_forall hzseq)
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose wseq hwseq using fun m ↦ (mem_approxLocalActiveSet_iff.1 (hφ_mem m)).2
  obtain ⟨w, hw_feas, ψ, hψ_mono, hw_tendsto⟩ := (isCompact_feasibleDomain ε).tendsto_subseq
    (fun m ↦ (approxLinearSystem_iff.1 (hwseq m)).2.2.2)
  let θ : ℕ → ℕ := φ ∘ ψ
  have hθ_tendsto : Tendsto (zseq ∘ θ) atTop (𝓝 z) :=
    hz_tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hGbar_approx_seq : ∀ m : ℕ, Gbar ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ (zseq (θ m)) :=
    fun m ↦ (mem_approxLocalActiveSet_iff.1 (hφ_mem (ψ m))).1
  have hGbar𝒰 : Gbar ∈ 𝒰 := (mem_approxActiveMatrices_iff.1 (hGbar_approx_seq 0)).1
  have hGbar_approx : Gbar ∈ approxActiveMatrices 𝒰 h𝒰 β γ δ z :=
    mem_approxActiveMatrices_iff.2 ⟨hGbar𝒰, le_of_tendsto_of_tendsto
      ((((continuous_objG 𝒰 h𝒰 β γ).tendsto z).comp hθ_tendsto).sub tendsto_const_nhds)
      (((continuous_gU β γ Gbar).tendsto z).comp hθ_tendsto)
      (Filter.Eventually.of_forall fun m ↦ (mem_approxActiveMatrices_iff.1 (hGbar_approx_seq m)).2)⟩
  have hsub_tendsto : Tendsto (fun m ↦ wseq (ψ m) - zseq (θ m)) atTop (𝓝 (w - z)) :=
    hw_tendsto.sub hθ_tendsto
  have hfst_le (i : V) : |w.fst i - z.fst i| ≤ η / Real.sqrt (2 * Fintype.card V) := by
    have hpi : Continuous fun u : StateVec V ↦ u.fst i :=
      (PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_fst 2 _ _)
    exact le_of_tendsto ((((hpi.tendsto w).comp hw_tendsto).sub
      ((hpi.tendsto z).comp hθ_tendsto)).abs)
      (Filter.Eventually.of_forall fun m ↦ (approxLinearSystem_iff.1 (hwseq (ψ m))).2.1 i)
  have hsnd_le (i : V) : |w.snd i - z.snd i| ≤ η / Real.sqrt (2 * Fintype.card V) := by
    have hpi : Continuous fun u : StateVec V ↦ u.snd i :=
      (PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_snd 2 _ _)
    exact le_of_tendsto ((((hpi.tendsto w).comp hw_tendsto).sub
      ((hpi.tendsto z).comp hθ_tendsto)).abs)
      (Filter.Eventually.of_forall fun m ↦ (approxLinearSystem_iff.1 (hwseq (ψ m))).2.2.1 i)
  have hnorm_le : ‖w - z‖ ≤ η :=
    norm_sub_le_of_linfty_two_card (nonneg_of_linfty_two_card hw_feas hfst_le) hfst_le hsnd_le
  have hlin_strict : ∀ G ∈ 𝒰, objG 𝒰 h𝒰 β γ z - δ < gU β γ G z →
      ⟪gradG β γ G z - gradG β γ Gbar z, w - z⟫ ≤
        gU β γ Gbar z - gU β γ G z + gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2 := by
    intro G hG𝒰 hstrict
    have hopen := isOpen_lt ((continuous_objG 𝒰 h𝒰 β γ).sub
      (continuous_const : Continuous fun _ : StateVec V ↦ δ)) (continuous_gU β γ G)
    have hev_ineq : ∀ᶠ m in atTop,
        ⟪gradG β γ G (zseq (θ m)) - gradG β γ Gbar (zseq (θ m)), wseq (ψ m) - zseq (θ m)⟫ ≤
          gU β γ Gbar (zseq (θ m)) - gU β γ G (zseq (θ m)) +
            gradLipschitzConst 𝒰 h𝒰 β γ * η ^ 2 := by
      filter_upwards [hθ_tendsto.eventually (hopen.mem_nhds hstrict)] with m hm
      exact (approxLinearSystem_iff.1 (hwseq (ψ m))).1 G
        (mem_approxActiveMatrices_iff.2 ⟨hG𝒰, hm.le⟩)
    exact le_of_tendsto_of_tendsto
      (((((continuous_gradG β γ G).sub (continuous_gradG β γ Gbar)).tendsto z).comp
        hθ_tendsto).inner hsub_tendsto)
      (((((continuous_gU β γ Gbar).sub (continuous_gU β γ G)).tendsto z).comp
        hθ_tendsto).add tendsto_const_nhds) hev_ineq
  refine mem_approxLocalActiveSet_iff.2 ⟨hGbar_approx, w, approxLinearSystem_iff.2
    ⟨fun G hG ↦ ?_, hfst_le, hsnd_le, hw_feas⟩⟩
  obtain ⟨hG𝒰, hG_ge⟩ := mem_approxActiveMatrices_iff.1 hG
  rcases lt_or_eq_of_le hG_ge with hstrict | hbdry
  · exact hlin_strict G hG𝒰 hstrict
  · obtain ⟨Gstar, hGstar⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ z
    obtain ⟨hGstar𝒰, hGstar_eq⟩ := mem_activeMatrices_iff.1 hGstar
    have hstar_ineq := hlin_strict Gstar hGstar𝒰 (by linarith)
    have h2Lη := two_mul_lipschitzConst_le_of_le_div 𝒰 h𝒰 β γ ε hδ.le hη
    have hcs1 : ⟪gradG β γ G z, w - z⟫ ≤ lipschitzConst 𝒰 h𝒰 β γ ε * η :=
      (real_inner_le_norm _ _).trans (mul_le_mul (norm_gradG_le_lipschitzConst h𝒰 β γ hG𝒰 hz)
        hnorm_le (norm_nonneg _) (lipschitzConst_nonneg 𝒰 h𝒰 β γ ε))
    have hcs2 : -⟪gradG β γ Gstar z, w - z⟫ ≤ lipschitzConst 𝒰 h𝒰 β γ ε * η := by
      rw [← inner_neg_left]
      have hneg_norm : ‖-gradG β γ Gstar z‖ * ‖w - z‖ ≤ lipschitzConst 𝒰 h𝒰 β γ ε * η := by
        rw [norm_neg]; exact mul_le_mul (norm_gradG_le_lipschitzConst h𝒰 β γ hGstar𝒰 hz)
          hnorm_le (norm_nonneg _) (lipschitzConst_nonneg 𝒰 h𝒰 β γ ε)
      exact (real_inner_le_norm _ _).trans hneg_norm
    have hsplit : ⟪gradG β γ G z - gradG β γ Gbar z, w - z⟫ =
        ⟪gradG β γ Gstar z - gradG β γ Gbar z, w - z⟫ +
          ⟪gradG β γ G z, w - z⟫ - ⟪gradG β γ Gstar z, w - z⟫ := by
      rw [inner_sub_left, inner_sub_left]; ring
    linarith
/-- Sequential closed-graph (upper semicontinuity) property of `etaSubdiff` on
`feasibleDomain V ε`. -/
theorem prop_goldstein_subdiff_upper_semicont (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty)
    (β γ ε : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : η ≤ δ / (2 * lipschitzConst 𝒰 h𝒰 β γ ε))
    {zseq hseq : ℕ → StateVec V} {z h : StateVec V}
    (hzseq : ∀ k : ℕ, zseq k ∈ feasibleDomain V ε) (hz_tendsto : Tendsto zseq atTop (𝓝 z))
    (hhseq : ∀ k : ℕ, hseq k ∈ etaSubdiff 𝒰 h𝒰 β γ ε δ η (zseq k))
    (hh_tendsto : Tendsto hseq atTop (𝓝 h)) : h ∈ etaSubdiff 𝒰 h𝒰 β γ ε δ η z := by
  classical
  let Sz := approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z
  have hev_sub : ∀ᶠ k in atTop, approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η (zseq k) ⊆ Sz := by
    have hnot : ∀ G ∈ 𝒰 \ Sz,
        ∀ᶠ k in atTop, G ∉ approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η (zseq k) := fun G hG ↦ by
      rw [Finset.mem_sdiff] at hG; by_contra hfreq
      simp only [Filter.not_eventually, not_not] at hfreq
      exact hG.2 (mem_approxLocalActiveSet_of_frequently h𝒰 β γ hδ hη hzseq hz_tendsto hfreq)
    filter_upwards [(Filter.eventually_all_finset (𝒰 \ Sz)).2 hnot] with k hk G hGk
    by_contra hGSz
    exact hk G (Finset.mem_sdiff.2
      ⟨approxLocalActiveSet_subset 𝒰 h𝒰 β γ ε δ η (zseq k) hGk, hGSz⟩) hGk
  by_contra hh_not
  obtain ⟨f, u, hfu, huh⟩ := geometric_hahn_banach_closed_point
    (convex_etaSubdiff 𝒰 h𝒰 β γ ε δ η z) (isClosed_etaSubdiff 𝒰 h𝒰 β γ ε δ η z) hh_not
  have hev_grad : ∀ G ∈ Sz, ∀ᶠ k in atTop, f (gradG β γ G (zseq k)) ≤ u := fun G hGSz ↦ by
    have hopen := isOpen_lt (f.continuous.comp (continuous_gradG β γ G))
      (continuous_const : Continuous fun _ : StateVec V ↦ u)
    filter_upwards [hz_tendsto.eventually (hopen.mem_nhds (hfu _ (gradG_mem_etaSubdiff hGSz)))]
      with _ hk; exact hk.le
  have hev_f : ∀ᶠ k in atTop, f (hseq k) ≤ u := by
    filter_upwards [hev_sub, (Filter.eventually_all_finset Sz).2 hev_grad] with k hsub hgrad
    have hmem_hull : hseq k ∈ convexHull ℝ ((fun G ↦ gradG β γ G (zseq k)) '' (Sz : Set _)) :=
      convexHull_mono (Set.image_mono hsub) (by simpa [etaSubdiff_def] using hhseq k)
    refine convexHull_min ?_ ((convex_Iic u).linear_preimage f.toLinearMap) hmem_hull
    rintro _ ⟨G, hGSz, rfl⟩; exact hgrad G hGSz
  linarith [le_of_tendsto ((f.continuous.tendsto h).comp hh_tendsto) hev_f]
/-- Existence of `ηBar > 0` below which `approxLocalActiveSet` stabilizes to `activeMatrices`. -/
theorem exists_pos_approxLocalActiveSet_eq_activeMatrices (𝒰 : Finset (SimpleGraph V))
    (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {ε δ : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε)
    (hδ : 0 ≤ δ) : ∃ ηBar > 0, ∀ η : ℝ, 0 ≤ η → η ≤ ηBar →
      approxLocalActiveSet 𝒰 h𝒰 β γ ε δ η z = activeMatrices 𝒰 h𝒰 β γ z := by
  classical
  let A := activeMatrices 𝒰 h𝒰 β γ z
  rcases (𝒰 \ A).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun η hη0 _ ↦ Finset.Subset.antisymm ?_
      (activeMatrices_subset_approxLocalActiveSet 𝒰 h𝒰 β γ hz hδ hη0)⟩
    intro G hG; by_contra hGA
    have hmem : G ∈ 𝒰 \ A :=
      Finset.mem_sdiff.2 ⟨approxLocalActiveSet_subset 𝒰 h𝒰 β γ ε δ η z hG, hGA⟩
    rw [hemp] at hmem; exact Finset.notMem_empty G hmem
  · let gap : ℝ := (𝒰 \ A).inf' hne fun G ↦ objG 𝒰 h𝒰 β γ z - gU β γ G z
    have hgap_pos : 0 < gap := by
      rw [Finset.lt_inf'_iff]; intro G hG; rw [Finset.mem_sdiff] at hG
      linarith [lt_of_le_of_ne (gU_le_objG h𝒰 β γ hG.1 z) fun heq ↦
        hG.2 (mem_activeMatrices_iff.2 ⟨hG.1, heq⟩)]
    let L := lipschitzConst 𝒰 h𝒰 β γ ε; let Lgrad := gradLipschitzConst 𝒰 h𝒰 β γ
    have hL_nn := lipschitzConst_nonneg 𝒰 h𝒰 β γ ε
    have hLgrad_nn := gradLipschitzConst_nonneg 𝒰 h𝒰 β γ
    have hden_pos : 0 < 2 * (2 * L + Lgrad + 1) := by positivity
    let ηBar : ℝ := min 1 (gap / (2 * (2 * L + Lgrad + 1)))
    refine ⟨ηBar, lt_min zero_lt_one (div_pos hgap_pos hden_pos), fun η hη0 hη_le ↦
      Finset.Subset.antisymm ?_ (activeMatrices_subset_approxLocalActiveSet 𝒰 h𝒰 β γ hz hδ hη0)⟩
    intro Gbar hGbar; obtain ⟨hGbar_approx, w, hw⟩ := mem_approxLocalActiveSet_iff.1 hGbar
    rw [approxLinearSystem_iff] at hw
    have hGbar𝒰 : Gbar ∈ 𝒰 := (mem_approxActiveMatrices_iff.1 hGbar_approx).1
    by_contra hGbarA
    have hgap_le : gap ≤ objG 𝒰 h𝒰 β γ z - gU β γ Gbar z :=
      Finset.inf'_le (fun G ↦ objG 𝒰 h𝒰 β γ z - gU β γ G z) (Finset.mem_sdiff.2 ⟨hGbar𝒰, hGbarA⟩)
    obtain ⟨Gstar, hGstar⟩ := activeMatrices_nonempty 𝒰 h𝒰 β γ z
    obtain ⟨hGstar𝒰, hGstar_eq⟩ := mem_activeMatrices_iff.1 hGstar
    have hineq := hw.1 Gstar
      (activeMatrices_subset_approxActiveMatrices_of_nonneg 𝒰 h𝒰 β γ hδ z hGstar)
    have hnorm_le : ‖w - z‖ ≤ η := norm_sub_le_of_linfty_two_card hη0 hw.2.1 hw.2.2.1
    have hcs : ⟪gradG β γ Gbar z - gradG β γ Gstar z, w - z⟫ ≤ 2 * L * η := by
      have h1 : ‖gradG β γ Gbar z - gradG β γ Gstar z‖ ≤ 2 * L := by
        linarith [norm_gradG_le_lipschitzConst h𝒰 β γ hGbar𝒰 hz,
          norm_gradG_le_lipschitzConst h𝒰 β γ hGstar𝒰 hz,
          norm_sub_le (gradG β γ Gbar z) (gradG β γ Gstar z)]
      exact (real_inner_le_norm _ _).trans (mul_le_mul h1 hnorm_le (norm_nonneg _) (by positivity))
    have hη_le_one : η ≤ 1 := hη_le.trans (min_le_left _ _)
    have hquad_le : Lgrad * η ^ 2 ≤ Lgrad * η :=
      mul_le_mul_of_nonneg_left (by nlinarith) hLgrad_nn
    have hprod_bound : η * (2 * (2 * L + Lgrad + 1)) ≤ gap :=
      (le_div_iff₀ hden_pos).1 (hη_le.trans (min_le_right _ _))
    have hrev : ⟪gradG β γ Gstar z - gradG β γ Gbar z, w - z⟫ =
        -⟪gradG β γ Gbar z - gradG β γ Gstar z, w - z⟫ := by
      rw [← neg_sub (gradG β γ Gbar z), inner_neg_left]
    rw [hGstar_eq, hrev] at hineq; nlinarith
/-- Intersection of `etaSubdiff` over all `η > 0` equals `etaSubdiff` at `η = 0`. -/
theorem iInter_etaSubdiff_eq_zero (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε δ : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) :
    (⋂ (η : ℝ) (_ : 0 < η), etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = etaSubdiff 𝒰 h𝒰 β γ ε δ 0 z := by
  apply Set.Subset.antisymm
  · obtain ⟨ηBar, hηBar_pos, hEq⟩ :=
      exists_pos_approxLocalActiveSet_eq_activeMatrices 𝒰 h𝒰 β γ hz hδ
    intro g hg; have hgBar := Set.mem_iInter₂.1 hg ηBar hηBar_pos
    rwa [etaSubdiff_def, hEq ηBar hηBar_pos.le le_rfl,
      ← approxLocalActiveSet_zero_eq_activeMatrices 𝒰 h𝒰 β γ hz hδ, ← etaSubdiff_def] at hgBar
  · exact Set.subset_iInter₂ fun η hη ↦ etaSubdiff_mono 𝒰 h𝒰 β γ ε δ hη.le z
/-- Vanishing-radius intersection identity `(⋂_{η > 0} ∂_η G(z)) = ∂_0 G(z) = ∂G(z)`. -/
theorem prop_goldstein_subdiff_iInter (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε δ : ℝ} {z : StateVec V} (hz : z ∈ feasibleDomain V ε) (hδ : 0 ≤ δ) :
    (⋂ (η : ℝ) (_ : 0 < η), etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = etaSubdiff 𝒰 h𝒰 β γ ε δ 0 z ∧
      (⋂ (η : ℝ) (_ : 0 < η), etaSubdiff 𝒰 h𝒰 β γ ε δ η z) = clarkeSubdiffG 𝒰 h𝒰 β γ z := by
  have h0 := iInter_etaSubdiff_eq_zero 𝒰 h𝒰 β γ hz hδ
  exact ⟨h0, h0.trans (etaSubdiff_zero_eq_clarkeSubdiffG 𝒰 h𝒰 β γ hz hδ)⟩
end Papers.arxiv_2601_05644
