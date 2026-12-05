module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.AuxLemmas
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stochastic Approximation Framework and Contraction Reformulation

Core definitions, strong-monotonicity and Lipschitz assumptions, fixed-point contraction
reformulation, and noise-averaging auxiliary iterates for finite-time stochastic approximation.

## Main declarations

* `Papers.arxiv_2603_19648.saStepSize`, `Papers.arxiv_2603_19648.saIter`: harmonic stepsize
  `β / (k + K₀)` and Robbins–Monro iteration `x_{k+1} = x_k - β_k (F(x_k) + η_k)`.
* `Papers.arxiv_2603_19648.IsStronglyMonotoneLipschitz`: strong monotonicity and Lipschitz
  continuity of `F`, with unique root `existsUnique_zero_of_isStronglyMonotoneLipschitz`.
* `Papers.arxiv_2603_19648.contractionStep`, `Papers.arxiv_2603_19648.contractionMap`,
  `Papers.arxiv_2603_19648.contractionFactor`, `Papers.arxiv_2603_19648.tildeStepSize`,
  `Papers.arxiv_2603_19648.tildeNoise`: contraction map `G(x) = x - (μ / L^2) F(x)` and
  rescaled iteration.
* `Papers.arxiv_2603_19648.avgNoise`, `Papers.arxiv_2603_19648.auxIter`,
  `Papers.arxiv_2603_19648.auxDelta`: averaged noise `U_k`, modified iterate `z_k = x_k - U_k`,
  moment-splitting bound, and error perturbation `Δ_k`.

## Source correspondence

* `\label{eqn:iter}` (`main.tex:128-133`, `arXiv:2603.19648v1`): `saStepSize`, `saIter`.
* `\label{assu:monotone}` (`main.tex:136-143`, `arXiv:2603.19648v1`):
  `IsStronglyMonotoneLipschitz`, `existsUnique_zero_of_isStronglyMonotoneLipschitz`.
* `\label{lemma:contrac}` (`main.tex:242-252`, `arXiv:2603.19648v1`):
  `norm_contractionMap_sub_le`, `contractionMap_fixedPoint_iff`, `saIter_succ_contraction`.
* `\label{lemma:noise_avg}` (`main.tex:254-267`, `arXiv:2603.19648v1`):
  `integral_norm_saIter_sub_rpow_le`, `auxIter_succ`, `norm_auxDelta_le`.

## Formalization Notes

* `\label{assu:monotone}` silently assumes positive ambient dimension (`[Nontrivial H]`) so that
  `μ ≤ L` and `contractionFactor μ L < 1` hold; this is included as `[Nontrivial H]`.
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

/-! ### Step-Size Schedule and Robbins–Monro Iteration -/

section Iteration

/-- Harmonic stochastic-approximation step-size sequence `β_k = β / (k + K₀)`. -/
noncomputable def saStepSize (β K₀ : ℝ) : ℕ → ℝ := ProbabilityTheory.polyStepSize β K₀ 1

/-- Definitional expansion of `saStepSize`. -/
theorem saStepSize_def (β K₀ : ℝ) :
    saStepSize β K₀ = ProbabilityTheory.polyStepSize β K₀ 1 := by rfl

/-- Pointwise evaluation of `saStepSize`: `saStepSize β K₀ k = β / (k + K₀)`. -/
@[simp, grind =]
theorem saStepSize_apply (β K₀ : ℝ) (k : ℕ) :
    saStepSize β K₀ k = β / ((k : ℝ) + K₀) := by
  simp [saStepSize_def, ProbabilityTheory.polyStepSize_apply]

/-- Positivity of `saStepSize β K₀ k` when `0 < β` and `0 < K₀`. -/
theorem saStepSize_pos {β K₀ : ℝ} (hβ : 0 < β) (hK₀ : 0 < K₀) (k : ℕ) :
    0 < saStepSize β K₀ k := by
  rw [saStepSize_apply]; positivity

/-- Nonnegativity of `saStepSize β K₀ k` when `0 ≤ β` and `0 < K₀`. -/
theorem saStepSize_nonneg {β K₀ : ℝ} (hβ : 0 ≤ β) (hK₀ : 0 < K₀) (k : ℕ) :
    0 ≤ saStepSize β K₀ k := by
  rw [saStepSize_apply]; positivity

/-- Monotonicity bound `saStepSize β K₀ k ≤ β / K₀` for `0 ≤ β`, `0 < K₀`. -/
theorem saStepSize_le_init {β K₀ : ℝ} (hβ : 0 ≤ β) (hK₀ : 0 < K₀) (k : ℕ) :
    saStepSize β K₀ k ≤ β / K₀ := by
  rw [saStepSize_apply]
  exact div_le_div_of_nonneg_left hβ hK₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Stochastic approximation iterates `x_{k+1} = x_k - β_k • (F x_k + η_k)`. -/
noncomputable def saIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) : ℕ → H :=
  ProbabilityTheory.robbinsMonroIter F (saStepSize β K₀) η x₀

/-- Definitional equality for `saIter`. -/
theorem saIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    saIter F β K₀ η x₀ = ProbabilityTheory.robbinsMonroIter F (saStepSize β K₀) η x₀ := by rfl

/-- Initial value `saIter F β K₀ η x₀ 0 = x₀`. -/
@[simp, grind =]
theorem saIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    saIter F β K₀ η x₀ 0 = x₀ := by
  rw [saIter_def, ProbabilityTheory.robbinsMonroIter_zero]

/-- One-step recursion `saIter F β K₀ η x₀ (k + 1)`. -/
@[simp, grind =]
theorem saIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    saIter F β K₀ η x₀ (k + 1) =
      saIter F β K₀ η x₀ k - saStepSize β K₀ k • (F (saIter F β K₀ η x₀ k) + η k) := by
  rw [saIter_def, ProbabilityTheory.robbinsMonroIter_succ]

end Iteration

/-! ### Strong Monotonicity, Lipschitz Continuity, and Contraction Reformulation -/

section MonotoneContraction

/-- Assumption 1: `F : H → H` is `μ`-strongly monotone (`μ > 0`) and `L`-Lipschitz (`L > 0`). -/
def IsStronglyMonotoneLipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (μ L : ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ F ∧
    ∀ x₁ x₂ : H, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖

/-- Definitional equality for `IsStronglyMonotoneLipschitz`. -/
theorem isStronglyMonotoneLipschitz_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (μ L : ℝ) :
    IsStronglyMonotoneLipschitz F μ L =
      (0 < μ ∧ 0 < L ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ F ∧
        ∀ x₁ x₂ : H, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖) := by rfl

/-- Characterization of `IsStronglyMonotoneLipschitz`. -/
@[simp, grind =]
theorem isStronglyMonotoneLipschitz_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {μ L : ℝ} :
    IsStronglyMonotoneLipschitz F μ L ↔
      0 < μ ∧ 0 < L ∧ (∀ x₁ x₂ : H, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ) ∧
        (∀ x₁ x₂ : H, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖) := by
  simp only [isStronglyMonotoneLipschitz_def, GameTheory.isStronglyMonotoneOperatorOn_iff,
    Set.mem_univ, forall_true_left]

/-- Strong monotonicity constant `μ` is strictly positive. -/
theorem IsStronglyMonotoneLipschitz.mu_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L) :
    0 < μ := hF.1

/-- Lipschitz constant `L` is strictly positive. -/
theorem IsStronglyMonotoneLipschitz.L_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L) :
    0 < L := hF.2.1

/-- Strong monotonicity inequality `μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ`. -/
theorem IsStronglyMonotoneLipschitz.strongMono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    (x₁ x₂ : H) : μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ :=
  hF.2.2.1 x₁ trivial x₂ trivial

/-- Lipschitz inequality `‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖`. -/
theorem IsStronglyMonotoneLipschitz.lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    (x₁ x₂ : H) : ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  hF.2.2.2 x₁ x₂

/-- Continuity of a Lipschitz strongly monotone operator. -/
theorem IsStronglyMonotoneLipschitz.continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L) :
    Continuous F :=
  (lipschitzWith_iff_norm_sub_le (C := ⟨L, hF.L_pos.le⟩).mpr hF.lipschitz).continuous

/-- On any nontrivial inner product space, `μ ≤ L`. -/
theorem IsStronglyMonotoneLipschitz.mu_le_L {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {F : H → H} {μ L : ℝ}
    (hF : IsStronglyMonotoneLipschitz F μ L) : μ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖v - 0‖ := norm_sub_pos_iff.mpr hv
  have hmono := hF.strongMono v 0
  have hcs := real_inner_le_norm (F v - F 0) (v - 0)
  have hlip := hF.lipschitz v 0
  have hle : μ * ‖v - 0‖ ^ 2 ≤ L * ‖v - 0‖ ^ 2 := by
    calc
      μ * ‖v - 0‖ ^ 2 ≤ ⟪F v - F 0, v - 0⟫_ℝ := hmono
      _ ≤ ‖F v - F 0‖ * ‖v - 0‖ := hcs
      _ ≤ (L * ‖v - 0‖) * ‖v - 0‖ :=
          mul_le_mul_of_nonneg_right hlip hnorm_pos.le
      _ = L * ‖v - 0‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hle (sq_pos_of_pos hnorm_pos)

/-- Contraction step parameter `ζ = μ / L ^ 2`. -/
noncomputable def contractionStep (μ L : ℝ) : ℝ := μ / L ^ 2

/-- Definitional equality for `contractionStep`. -/
theorem contractionStep_def (μ L : ℝ) : contractionStep μ L = μ / L ^ 2 := by rfl

/-- Positivity of `contractionStep μ L` when `0 < μ` and `0 < L`. -/
theorem contractionStep_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < contractionStep μ L := by
  rw [contractionStep_def]; positivity

/-- Contraction factor `λ = √(1 - μ ^ 2 / L ^ 2)`. -/
noncomputable def contractionFactor (μ L : ℝ) : ℝ := √(1 - μ ^ 2 / L ^ 2)

/-- Definitional equality for `contractionFactor`. -/
theorem contractionFactor_def (μ L : ℝ) :
    contractionFactor μ L = √(1 - μ ^ 2 / L ^ 2) := by rfl

/-- Nonnegativity of `contractionFactor μ L`. -/
theorem contractionFactor_nonneg (μ L : ℝ) : 0 ≤ contractionFactor μ L := by
  rw [contractionFactor_def]; exact Real.sqrt_nonneg _

/-- Strict bound `contractionFactor μ L < 1` when `0 < μ ≤ L`. -/
theorem contractionFactor_lt_one {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    contractionFactor μ L < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hratio_pos : 0 < μ ^ 2 / L ^ 2 := by positivity
  rw [contractionFactor_def, Real.sqrt_lt' zero_lt_one]
  linarith

/-- Associated contraction operator `G(x) = x - (μ / L ^ 2) • F(x)`. -/
noncomputable def contractionMap {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (μ L : ℝ) (x : H) : H :=
  x - contractionStep μ L • F x

/-- Definitional equality for `contractionMap`. -/
theorem contractionMap_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (μ L : ℝ) :
    contractionMap F μ L = fun x ↦ x - contractionStep μ L • F x := by rfl

/-- Pointwise evaluation of `contractionMap`. -/
@[simp, grind =]
theorem contractionMap_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (μ L : ℝ) (x : H) :
    contractionMap F μ L x = x - contractionStep μ L • F x := by rfl

/-- Fixed-point equivalence `contractionMap F μ L x = x ↔ F x = 0` when `0 < μ, L`. -/
theorem contractionMap_fixedPoint_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {F : H → H} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (x : H) :
    contractionMap F μ L x = x ↔ F x = 0 := by
  rw [contractionMap_apply, sub_eq_self, smul_eq_zero,
    or_iff_right (contractionStep_pos hμ hL).ne']

/-- Lemma 1(a): `contractionMap F μ L` is `contractionFactor μ L`-contractive. -/
theorem norm_contractionMap_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    (x₁ x₂ : H) :
    ‖contractionMap F μ L x₁ - contractionMap F μ L x₂‖ ≤
      contractionFactor μ L * ‖x₁ - x₂‖ := by
  let ζ : ℝ := contractionStep μ L
  have hζ_nn : 0 ≤ ζ := (contractionStep_pos hF.mu_pos hF.L_pos).le
  have hdiff : contractionMap F μ L x₁ - contractionMap F μ L x₂ =
      (x₁ - x₂) - ζ • (F x₁ - F x₂) := by
    simp only [contractionMap_apply, ζ]; rw [smul_sub]; abel
  have hsq : ‖contractionMap F μ L x₁ - contractionMap F μ L x₂‖ ^ 2 ≤
      (1 - μ ^ 2 / L ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ_nn,
      real_inner_smul_right]
    have hmono := hF.strongMono x₁ x₂
    have hlip := hF.lipschitz x₁ x₂
    have hlip_sq : ‖F x₁ - F x₂‖ ^ 2 ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have h1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg zero_le_two hζ_nn)
    have h2 := mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg ζ)
    have hinner_comm : ⟪x₁ - x₂, F x₁ - F x₂⟫_ℝ = ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ :=
      real_inner_comm _ _
    have hid : (1 + ζ ^ 2 * L ^ 2 - 2 * μ * ζ) = 1 - μ ^ 2 / L ^ 2 := by
      dsimp only [ζ]; rw [contractionStep_def]; field_simp [hF.L_pos.ne']; ring
    rw [← hid]
    calc
      ‖x₁ - x₂‖ ^ 2 - 2 * (ζ * ⟪x₁ - x₂, F x₁ - F x₂⟫_ℝ) + (ζ * ‖F x₁ - F x₂‖) ^ 2
        = ‖x₁ - x₂‖ ^ 2 - 2 * ζ * ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ + ζ ^ 2 * ‖F x₁ - F x₂‖ ^ 2 := by
          rw [hinner_comm]; ring
      _ ≤ ‖x₁ - x₂‖ ^ 2 - 2 * ζ * (μ * ‖x₁ - x₂‖ ^ 2) +
            ζ ^ 2 * (L ^ 2 * ‖x₁ - x₂‖ ^ 2) := by linarith
      _ = (1 + ζ ^ 2 * L ^ 2 - 2 * μ * ζ) * ‖x₁ - x₂‖ ^ 2 := by ring
  have h1sub_nn : 0 ≤ 1 - μ ^ 2 / L ^ 2 := by
    have hle : μ ^ 2 ≤ L ^ 2 := by nlinarith [hF.mu_pos, hF.mu_le_L]
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hF.L_pos)]
    exact hle
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h1sub_nn, Real.sqrt_sq (norm_nonneg _),
    ← contractionFactor_def] at hsqrt
  exact hsqrt

/-- Existence and uniqueness of the root `xStar` of a Lipschitz strongly monotone operator on a
nontrivial complete real inner product space (Banach fixed-point theorem on `contractionMap`). -/
theorem existsUnique_zero_of_isStronglyMonotoneLipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {F : H → H} {μ L : ℝ}
    (hF : IsStronglyMonotoneLipschitz F μ L) :
    ∃! xStar : H, F xStar = 0 := by
  let lam : ℝ≥0 := ⟨contractionFactor μ L, contractionFactor_nonneg μ L⟩
  have hlam_lt : lam < 1 := contractionFactor_lt_one hF.mu_pos hF.mu_le_L
  have hlip : LipschitzWith lam (contractionMap F μ L) := by
    rw [lipschitzWith_iff_norm_sub_le]
    exact norm_contractionMap_sub_le hF
  have hcontract : ContractingWith lam (contractionMap F μ L) := ⟨hlam_lt, hlip⟩
  obtain ⟨xStar, hx_fix, -, -⟩ := ContractingWith.exists_fixedPoint hcontract 0 (edist_ne_top _ _)
  have hx_root : F xStar = 0 := (contractionMap_fixedPoint_iff hF.mu_pos hF.L_pos xStar).mp hx_fix
  refine ⟨xStar, hx_root, fun y hy ↦ ?_⟩
  have hy_fix : contractionMap F μ L y = y :=
    (contractionMap_fixedPoint_iff hF.mu_pos hF.L_pos y).mpr hy
  have hdist : ‖y - xStar‖ ≤ contractionFactor μ L * ‖y - xStar‖ := by
    simpa only [hy_fix, hx_fix.eq] using norm_contractionMap_sub_le hF y xStar
  have hzero : ‖y - xStar‖ ≤ 0 := by
    nlinarith [contractionFactor_lt_one hF.mu_pos hF.mu_le_L, norm_nonneg (y - xStar)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Rescaled stepsize numerator `β̃ = β / ζ`. -/
noncomputable def tildeBeta (β μ L : ℝ) : ℝ := β / contractionStep μ L

/-- Definitional equality for `tildeBeta`. -/
theorem tildeBeta_def (β μ L : ℝ) : tildeBeta β μ L = β / contractionStep μ L := by rfl

/-- Rescaled stepsize `β̃_k = β̃ / (k + K₀)`. -/
noncomputable def tildeStepSize (β μ L K₀ : ℝ) : ℕ → ℝ :=
  ProbabilityTheory.polyStepSize (tildeBeta β μ L) K₀ 1

/-- Definitional equality for `tildeStepSize`. -/
theorem tildeStepSize_def (β μ L K₀ : ℝ) :
    tildeStepSize β μ L K₀ = ProbabilityTheory.polyStepSize (tildeBeta β μ L) K₀ 1 := by rfl

/-- Pointwise evaluation of `tildeStepSize`. -/
@[simp, grind =]
theorem tildeStepSize_apply (β μ L K₀ : ℝ) (k : ℕ) :
    tildeStepSize β μ L K₀ k = tildeBeta β μ L / ((k : ℝ) + K₀) := by
  simp [tildeStepSize_def, ProbabilityTheory.polyStepSize_apply]

/-- Relation `tildeStepSize β μ L K₀ k = saStepSize β K₀ k / contractionStep μ L`. -/
theorem tildeStepSize_eq_div (β μ L K₀ : ℝ) (k : ℕ) :
    tildeStepSize β μ L K₀ k = saStepSize β K₀ k / contractionStep μ L := by
  rw [tildeStepSize_apply, saStepSize_apply, tildeBeta_def]
  ring

/-- Positivity of `tildeStepSize β μ L K₀ k`. -/
theorem tildeStepSize_pos {β μ L K₀ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hL : 0 < L)
    (hK₀ : 0 < K₀) (k : ℕ) : 0 < tildeStepSize β μ L K₀ k := by
  rw [tildeStepSize_apply, tildeBeta_def]
  have hζ := contractionStep_pos hμ hL
  positivity

/-- Rescaled noise `η̃_k = -ζ • η_k`. -/
noncomputable def tildeNoise {H : Type*} [AddCommGroup H] [Module ℝ H]
    (μ L : ℝ) (η : ℕ → H) (k : ℕ) : H :=
  -(contractionStep μ L) • η k

/-- Definitional equality for `tildeNoise`. -/
theorem tildeNoise_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (μ L : ℝ) (η : ℕ → H) :
    tildeNoise μ L η = fun k ↦ -(contractionStep μ L) • η k := by rfl

/-- Pointwise evaluation of `tildeNoise`. -/
@[simp, grind =]
theorem tildeNoise_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (μ L : ℝ) (η : ℕ → H) (k : ℕ) :
    tildeNoise μ L η k = -(contractionStep μ L) • η k := by rfl

/-- Lemma 1(b): contraction-form rewrite of `saIter`:
`x_{k+1} = x_k + β̃_k • (G(x_k) - x_k + η̃_k)`. -/
theorem saIter_succ_contraction {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β K₀ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    saIter F β K₀ η x₀ (k + 1) =
      saIter F β K₀ η x₀ k +
        tildeStepSize β μ L K₀ k •
          (contractionMap F μ L (saIter F β K₀ η x₀ k) - saIter F β K₀ η x₀ k +
            tildeNoise μ L η k) := by
  have hζ : contractionStep μ L ≠ 0 := (contractionStep_pos hμ hL).ne'
  rw [saIter_succ, contractionMap_apply, tildeNoise_apply, tildeStepSize_eq_div]
  have hGsub :
      (saIter F β K₀ η x₀ k - contractionStep μ L • F (saIter F β K₀ η x₀ k)) -
          saIter F β K₀ η x₀ k + (-(contractionStep μ L) • η k) =
        -(contractionStep μ L) • (F (saIter F β K₀ η x₀ k) + η k) := by
    rw [sub_sub_cancel_left, neg_smul, neg_smul, smul_add]; abel
  rw [hGsub, neg_smul, smul_neg, smul_smul, div_mul_cancel₀ _ hζ, ← sub_eq_add_neg]

end MonotoneContraction

/-! ### Averaged Noise and Modified Iterates -/

section NoiseAveraging

/-- Averaged noise sequence `U_0 = 0`, `U_{k+1} = (1 - a_k) • U_k + a_k • ξ_k`. -/
def avgNoise {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℕ → ℝ) (ξ : ℕ → H) : ℕ → H
  | 0 => 0
  | k + 1 => (1 - a k) • avgNoise a ξ k + a k • ξ k

/-- Definitional equality for `avgNoise`. -/
theorem avgNoise_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : ℕ → ℝ) (ξ : ℕ → H) (k : ℕ) :
    avgNoise a ξ k = match k with
      | 0 => 0
      | m + 1 => (1 - a m) • avgNoise a ξ m + a m • ξ m := by
  cases k <;> rfl

/-- Base case `avgNoise a ξ 0 = 0`. -/
@[simp, grind =]
theorem avgNoise_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : ℕ → ℝ) (ξ : ℕ → H) : avgNoise a ξ 0 = 0 := by rfl

/-- Step recurrence `avgNoise a ξ (k + 1) = (1 - a k) • avgNoise a ξ k + a k • ξ k`. -/
@[simp, grind =]
theorem avgNoise_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : ℕ → ℝ) (ξ : ℕ → H) (k : ℕ) :
    avgNoise a ξ (k + 1) = (1 - a k) • avgNoise a ξ k + a k • ξ k := by rfl

/-- Closed-form sum expansion of `avgNoise`:
`U_k = ∑_{i=0}^{k-1} (a_i ∏_{j=i+1}^{k-1} (1 - a_j)) • ξ_i`. -/
theorem avgNoise_eq_sum {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : ℕ → ℝ) (ξ : ℕ → H) (k : ℕ) :
    avgNoise a ξ k =
      ∑ i ∈ Finset.range k,
        (a i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - a j)) • ξ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [avgNoise_succ, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    rw [Finset.prod_Ico_succ_top (by omega), smul_smul]
    ring_nf

/-- Modified iterate `z_k = x_k - U_k`. -/
noncomputable def auxIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) : H :=
  saIter F β K₀ η x₀ k - avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k

/-- Definitional equality for `auxIter`. -/
theorem auxIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    auxIter F β μ L K₀ η x₀ =
      fun k ↦ saIter F β K₀ η x₀ k - avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k := by
  rfl

/-- Pointwise evaluation of `auxIter`. -/
@[simp, grind =]
theorem auxIter_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    auxIter F β μ L K₀ η x₀ k =
      saIter F β K₀ η x₀ k - avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k := by rfl

/-- Initial modified iterate `z_0 = x₀`. -/
@[grind =]
theorem auxIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    auxIter F β μ L K₀ η x₀ 0 = x₀ := by
  simp

/-- Error perturbation `Δ_k = G(x_k) - G(z_k)`. -/
noncomputable def auxDelta {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) : H :=
  contractionMap F μ L (saIter F β K₀ η x₀ k) -
    contractionMap F μ L (auxIter F β μ L K₀ η x₀ k)

/-- Definitional equality for `auxDelta`. -/
theorem auxDelta_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    auxDelta F β μ L K₀ η x₀ =
      fun k ↦ contractionMap F μ L (saIter F β K₀ η x₀ k) -
        contractionMap F μ L (auxIter F β μ L K₀ η x₀ k) := by rfl

/-- Pointwise evaluation of `auxDelta`. -/
@[simp, grind =]
theorem auxDelta_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    auxDelta F β μ L K₀ η x₀ k =
      contractionMap F μ L (saIter F β K₀ η x₀ k) -
        contractionMap F μ L (auxIter F β μ L K₀ η x₀ k) := by rfl

/-- Lemma 2(b), part 1: modified recursion `z_{k+1} = z_k + β̃_k • (G(z_k) - z_k + Δ_k)`. -/
theorem auxIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (β : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (K₀ : ℝ)
    (η : ℕ → H) (x₀ : H) (k : ℕ) :
    auxIter F β μ L K₀ η x₀ (k + 1) =
      auxIter F β μ L K₀ η x₀ k +
        tildeStepSize β μ L K₀ k •
          (contractionMap F μ L (auxIter F β μ L K₀ η x₀ k) - auxIter F β μ L K₀ η x₀ k +
            auxDelta F β μ L K₀ η x₀ k) := by
  let b : ℝ := tildeStepSize β μ L K₀ k
  let x : H := saIter F β K₀ η x₀ k
  let U : H := avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k
  let z : H := auxIter F β μ L K₀ η x₀ k
  let G : H → H := contractionMap F μ L
  have hz_eq : z = x - U := auxIter_apply F β μ L K₀ η x₀ k
  have hx1 : saIter F β K₀ η x₀ (k + 1) = x + b • (G x - x + tildeNoise μ L η k) :=
    saIter_succ_contraction F β K₀ hμ hL η x₀ k
  have hU1 : avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) (k + 1) =
      (1 - b) • U + b • tildeNoise μ L η k := avgNoise_succ _ _ k
  calc
    auxIter F β μ L K₀ η x₀ (k + 1)
      = (x + b • (G x - x + tildeNoise μ L η k)) - ((1 - b) • U + b • tildeNoise μ L η k) := by
        rw [auxIter_apply, hx1, hU1]
    _ = (x - U) + b • (G x - (x - U)) := by
        simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
    _ = z + b • (G z - z + (G x - G z)) := by
        rw [← hz_eq]
        have : G z - z + (G x - G z) = G x - z := by abel
        rw [this]

/-- Lemma 2(b), part 2: `‖Δ_k‖ ≤ contractionFactor μ L * ‖U_k‖ ≤ ‖U_k‖`. -/
theorem norm_auxDelta_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    ‖auxDelta F β μ L K₀ η x₀ k‖ ≤
      ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k‖ := by
  rw [auxDelta_apply]
  have hlip := norm_contractionMap_sub_le hF (saIter F β K₀ η x₀ k)
    (auxIter F β μ L K₀ η x₀ k)
  have hdiff : saIter F β K₀ η x₀ k - auxIter F β μ L K₀ η x₀ k =
      avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) k := by
    rw [auxIter_apply]; abel
  rw [hdiff] at hlip
  have hlam : contractionFactor μ L ≤ 1 :=
    (contractionFactor_lt_one hF.mu_pos hF.mu_le_L).le
  exact hlip.trans (mul_le_of_le_one_left (norm_nonneg _) hlam)

/-- Lemma 2(a): `∫ ‖x_k - xStar‖ ^ q ∂P ≤ 2 * ∫ ‖z_k - xStar‖ ^ q ∂P + 2 * ∫ ‖U_k‖ ^ q ∂P`. -/
theorem integral_norm_saIter_sub_rpow_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [Module ℝ H] {P : Measure Ω}
    (F : H → H) (β μ L K₀ : ℝ) (η : ℕ → Ω → H) (x₀ xStar : H) (k : ℕ) {q : ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hx_int : Integrable (fun ω ↦ ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q) P)
    (hz_int : Integrable (fun ω ↦ ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q) P)
    (hU_int : Integrable (fun ω ↦
      ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ q) P) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q ∂P ≤
      2 * ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q ∂P +
      2 * ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ q ∂P := by
  have hpt : ∀ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q ≤
      2 * ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q +
      2 * ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ q := by
    intro ω
    have hsplit : saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar =
        (auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar) +
        avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k := by
      rw [auxIter_apply]; abel
    have hnorm : ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ≤
        ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ +
        ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hpow : ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q ≤
        (‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ +
          ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
    have hconv := add_rpow_le_two_mul_rpow hq₁ hq₂
      (norm_nonneg (auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar))
      (norm_nonneg (avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k))
    linarith [hpow.trans hconv]
  have hsum : Integrable (fun ω ↦
      2 * ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ q +
      2 * ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ q) P :=
    (hz_int.const_mul 2).add (hU_int.const_mul 2)
  have hint := integral_mono hx_int hsum hpt
  rw [integral_add (hz_int.const_mul 2) (hU_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hint
  exact hint

end NoiseAveraging

end Papers.arxiv_2603_19648
