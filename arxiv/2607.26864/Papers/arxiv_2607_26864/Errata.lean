module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "A Relaxed Gradient
   Step Denoiser for Splitting Methods in Poisson Inverse Problems", arXiv:2607.26864 (v2),
   https://arxiv.org/abs/2607.26864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26864.RelaxedGSD

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Standing-Assumption Counterexamples for Statement Discrepancies in `arXiv:2607.26864v2`

Formalizes compiling counterexamples on genuine Euclidean carriers satisfying **all** standing
assumptions of Alessandro Benfenati, *A Relaxed Gradient Step Denoiser for Splitting Methods in
Poisson Inverse Problems*, `arXiv:2607.26864v2` (`IsBlurMatrix H`, `0 < b`, `g ∈ nonnegOrthant m`,
`0 < γ`, `0 < α`, `α * L ≤ 1`, and globally convex `L`-smooth potential `ψ_ϑ`):

1. **Omitted `+ b` background shift in `w₁^{k+1}` and `λ^{k+1}`
   (Algorithms 1–3)**:
   `Papers.arxiv_2607_26864.erratum_printed_step_not_fixedPt_at_b_pos` constructs a `1 × 1`
   blur matrix `H = [[1]]`, `b = 1 > 0`, `g = (1)`, `γ = 1`, `α = 1`, and `ψ = 0` where
   `(x★, w★, λ★) = ((0), ((1), (0), (0)), 0)` is an exact primal zero fixed by the repaired step
   `gsdSplitPlusStep`, whereas the literally printed update `gsdSplitPlusPrintedStep` fails to fix
   `(x★, w★, λ★)` because `klProxScalar 1 1 0 = (-1 + √5) / 2 ≠ 1`.
2. **Missing `γ⁻¹` scaling on `A` / `G_{ϑ,α}` when `γ ≠ 1` (Proposition 2.2,
   Corollary 2.4)**:
   `Papers.arxiv_2607_26864.erratum_unscaled_inclusion_fails_for_gamma_ne_one` constructs
   `H = [[1]]`, `b = 1 > 0`, `g = (3)`, `γ = 2`, `α = 1`, and `ψ(x) = (1 / 4) ‖x‖²`
   (`G_{ϑ,1}(x) = {x}`) where every `GSDSplit⁺` trajectory converges to `x̃ = (1)` satisfying the
   `γ⁻¹`-scaled inclusion `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + (1 / 2) G_{ϑ,1}(x̃) + N_{ℝ_+}(x̃)`, whereas the
   unscaled inclusion `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + G_{ϑ,1}(x̃) + N_{ℝ_+}(x̃)` fails (`1 / 2 ≠ 0`).
3. **Necessity of primal zero-set nonemptiness (Proposition 2.2,
   Corollary 2.4)**:
   `Papers.arxiv_2607_26864.erratum_divergent_when_zeroSet_empty` constructs `H = [[1]]`,
   `b = 1 > 0`, `g = (0) ∈ nonnegOrthant 1`, `γ = 1`, `α = 1`, and `ψ(x) = -2 x` (`1`-smooth,
   convex, `D_{ϑ,1}(x) = x + 2`, `G_{ϑ,1}(x) = {-2}`) where every standing hypothesis and the
   uniqueness condition Equation (6) hold, yet the primal inclusion has empty zero set and
   the `GSDSplit⁺` primal iterate satisfies `x^{k+2} = (k + 2) / 3 → +∞`.

## Main declarations

- `Papers.arxiv_2607_26864.erratum_printed_step_not_fixedPt_at_b_pos`
- `Papers.arxiv_2607_26864.erratum_unscaled_inclusion_fails_for_gamma_ne_one`
- `Papers.arxiv_2607_26864.erratum_divergent_when_zeroSet_empty`

## Source correspondence

Read against `ARXIV.tex` (`arXiv:2607.26864v2`):
- Algorithms 1–3: `erratum_printed_step_not_fixedPt_at_b_pos`.
- Proposition 2.2 and Corollary 2.4 (`γ⁻¹` scaling):
  `erratum_unscaled_inclusion_fails_for_gamma_ne_one`.
- Proposition 2.2 and Corollary 2.4 (primal zero-set nonemptiness):
  `erratum_divergent_when_zeroSet_empty`.

All three items above are documented with sharp repaired statements in
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26864

/-! ### 1. Omitted `+ b` Background Shift in `w₁^{k+1}` and `λ^{k+1}` (Algorithms 1–3) -/

/-- **Counterexample to the literally printed `w₁^{k+1}` / `λ^{k+1}` formulas (Algorithms 1–3)**:
for `H = [[1]]` (`IsBlurMatrix H`), `b = 1 > 0`, `g = (1) ∈ nonnegOrthant 1`,
`γ = 1 > 0`, `α = 1`, and `ψ = 0`, the exact stationary triple `(x★, w★, λ★) = (0, (1, 0, 0), 0)`
satisfies `pnpPrimalZeroAt` and is fixed by `gsdSplitPlusStep`, but is **not** fixed by
`gsdSplitPlusPrintedStep`. -/
theorem erratum_printed_step_not_fixedPt_at_b_pos :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (b γ α : ℝ) (g : EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (wStar lamStar : SplitSpace 1 1),
      IsBlurMatrix H ∧
      0 < b ∧
      0 < γ ∧
      0 < α ∧
      g ∈ nonnegOrthant 1 ∧
      pnpPrimalZeroAt H b g γ (gsdMaximalOp α (fun _ ↦ 0)) xStar ∧
      gsdSplitPlusStep H b g γ α (fun _ ↦ 0) wStar lamStar = (xStar, wStar, lamStar) ∧
      gsdSplitPlusPrintedStep H b g γ α (fun _ ↦ 0) wStar lamStar ≠ (xStar, wStar, lamStar) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : ℝ := 1
  let γ : ℝ := 1
  let α : ℝ := 1
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  let wStar : SplitSpace 1 1 := mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 0
  let lamStar : SplitSpace 1 1 := mkSplit 0 0 0
  have hH : IsBlurMatrix H := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j; norm_num [H]
    · ext j; fin_cases j; simp [H]
  have hg : g ∈ nonnegOrthant 1 := fun _ ↦ zero_le_one
  have hxStar_mem : xStar ∈ nonnegOrthant 1 := fun _ ↦ le_rfl
  have hzero : pnpPrimalZeroAt H b g γ (gsdMaximalOp α (fun _ ↦ 0)) xStar := by
    refine ⟨hxStar_mem, 0, ?_, 0, VariationalAnalysis.zero_mem_convexNormalCone hxStar_mem, ?_⟩
    · rw [zero_mem_gsdMaximalOp_iff one_ne_zero]
    · ext j
      fin_cases j
      simp [poissonDataGrad_def, H, b, g, xStar]
  have hx_upd : pidsplitXUpdate H b wStar lamStar = xStar := by
    ext j
    fin_cases j
    simp [pidsplitXUpdate_def, H, b, wStar, lamStar, xStar]
  have hrep : gsdSplitPlusStep H b g γ α (fun _ ↦ 0) wStar lamStar = (xStar, wStar, lamStar) := by
    simp only [gsdSplitPlusStep_def, pnpSplitPlusStep_def, hx_upd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply splitSpace_ext
      · ext j
        fin_cases j
        simp only [blurCLM_apply, splitFst_mkSplit, Fin.zero_eta, Fin.isValue, klProxVec_apply,
          PiLp.add_apply]
        dsimp [klProxScalar_def, H, b, g, γ, xStar, lamStar, wStar]
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      · ext j; fin_cases j; simp [relaxedGsdOp_def, xStar, lamStar, wStar]
      · ext j; fin_cases j; simp [orthantProj_apply, xStar, lamStar, wStar]
    · apply splitSpace_ext
      · ext j
        fin_cases j
        simp only [splitOp_apply, blurCLM_apply, splitFst_sub, splitFst_add, splitFst_mkSplit,
          splitFst_splitShift, Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.add_apply,
          klProxVec_apply]
        dsimp [klProxScalar_def, H, b, g, γ, xStar, lamStar, splitShift_def]
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      · ext j; fin_cases j; simp [relaxedGsdOp_def, xStar, lamStar, splitShift_def]
      · ext j; fin_cases j; simp [orthantProj_apply, xStar, lamStar, splitShift_def]
  refine ⟨H, b, γ, α, g, xStar, wStar, lamStar, hH, zero_lt_one, zero_lt_one, zero_lt_one, hg,
    hzero, hrep, ?_⟩
  intro hprint
  have hw1_eq : splitFst (gsdSplitPlusPrintedStep H b g γ α (fun _ ↦ 0) wStar lamStar).2.1 0 =
      splitFst wStar 0 :=
    congrArg (fun p ↦ splitFst p.2.1 0) hprint
  simp only [gsdSplitPlusPrintedStep_def, pnpSplitPlusPrintedStep_def, hx_upd, splitFst_mkSplit,
    klProxVec_apply, klProxScalar_def] at hw1_eq
  norm_num [H, b, g, γ, xStar, lamStar, wStar] at hw1_eq
  have hsqrt : Real.sqrt 5 = 3 := by linarith
  have hsq : (Real.sqrt 5) ^ 2 = 3 ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

/-! ### 2. Missing `γ⁻¹` Scaling on `G_{ϑ,α}` When `γ ≠ 1` (Proposition 2.2, Corollary 2.4) -/

/-- **Counterexample to the unscaled inclusion
`0 ∈ Hᵀ ∇KL(H x̃ + b, g) + G_{ϑ,α}(x̃) + N_{ℝ_+^n}(x̃)` (Proposition 2.2, Corollary 2.4) when
`γ ≠ 1`**:
for `H = [[1]]`, `b = 1 > 0`, `g = (3) ∈ nonnegOrthant 1`, `γ = 2 > 0`, `α = 1`, and convex
`1`-smooth `ψ(x) = (1 / 4) ‖x‖²` (`G_{ϑ,1}(x) = {x}`), every `GSDSplit⁺` trajectory converges to
`x̃ = (1)` satisfying the `γ⁻¹`-scaled inclusion (`γ⁻¹ = 1 / 2`), whereas the unscaled inclusion
fails at `x̃`. -/
theorem erratum_unscaled_inclusion_fails_for_gamma_ne_one :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (b γ α L : ℝ) (g : EuclideanSpace ℝ (Fin 1))
      (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradPsi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xTilde : EuclideanSpace ℝ (Fin 1)),
      IsBlurMatrix H ∧
      0 < b ∧
      0 < γ ∧
      0 < α ∧
      0 < L ∧
      α * L ≤ 1 ∧
      g ∈ nonnegOrthant 1 ∧
      ConvexOn ℝ univ ψ ∧
      TauCeti.HasLipschitzGrad L ψ gradPsi ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (w lam : ℕ → SplitSpace 1 1),
        IsGSDSplitPlusTrajectory H b g γ α gradPsi x w lam →
        Tendsto x atTop (𝓝 xTilde)) ∧
      pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xTilde ∧
      ¬ (xTilde ∈ nonnegOrthant 1 ∧
        ∃ uG ∈ gsdMaximalOp α gradPsi xTilde,
        ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant 1) xTilde,
          poissonDataGrad H b g xTilde + uG + uN = 0) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : ℝ := 1
  let γ : ℝ := 2
  let α : ℝ := 1
  let L : ℝ := 1
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
  let gradPsi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (1 / 2 : ℝ) • x
  let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hH : IsBlurMatrix H := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j; norm_num [H]
    · ext j; fin_cases j; simp [H]
  have hg : g ∈ nonnegOrthant 1 := fun _ ↦ by norm_num [g]
  have hconv : ConvexOn ℝ univ ψ := by
    have h1 := (convexOn_norm convex_univ).pow
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ ↦ norm_nonneg x) 2
    have h2 := h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine ⟨convex_univ, fun x hx y hy u v hu hv huv ↦ ?_⟩
    simpa only [ψ, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] using h2.2 hx hy hu hv huv
  have hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hf := (hasFDerivAt_id x).norm_sq
      have hsm := hf.const_mul (1 / 4 : ℝ)
      refine hsm.congr_fderiv ?_
      ext v
      simp only [gradPsi, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, id_eq]
      ring
    · have hsub : gradPsi x - gradPsi y = (1 / 2 : ℝ) • (x - y) := by
        dsimp only [gradPsi]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [L]
      linarith [norm_nonneg (x - y)]
  have hG_iff : ∀ (z u : EuclideanSpace ℝ (Fin 1)),
      u ∈ gsdMaximalOp α gradPsi z ↔ u = z := fun z u ↦ by
    rw [gsdMaximalOp_def, MonotoneOperator.mem_opInv_ofFun_sub_id_iff]
    simp only [relaxedGsdOp_def, α, gradPsi, one_smul]
    constructor
    · intro h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • v - z) h
      have hlin : (2 : ℝ) • ((z + u) - (1 / 2 : ℝ) • (z + u)) - z = u := by module
      have hrhs : (2 : ℝ) • z - z = z := by module
      rwa [hlin, hrhs] at h2
    · rintro rfl
      module
  have hxTilde_mem : xTilde ∈ nonnegOrthant 1 := fun _ ↦ zero_le_one
  have hN_zero : ∀ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant 1) xTilde, uN = 0 := by
    intro uN huN
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at huN
    have h0 := huN.2 0 (fun _ ↦ le_rfl)
    have h2 := huN.2 ((2 : ℝ) • xTilde) (fun _ ↦ by norm_num [xTilde])
    rw [PiLp.inner_apply, Fin.sum_univ_one] at h0 h2
    simp only [xTilde, zero_sub, RCLike.inner_apply, conj_trivial] at h0 h2
    ext j
    fin_cases j
    norm_num at h0 h2
    exact le_antisymm h2 h0
  have hzero : pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xTilde := by
    refine ⟨hxTilde_mem, xTilde, (hG_iff xTilde xTilde).mpr rfl, 0,
      VariationalAnalysis.zero_mem_convexNormalCone hxTilde_mem, ?_⟩
    ext j
    fin_cases j
    simp [poissonDataGrad_def, H, b, g, γ, xTilde]
    norm_num
  refine ⟨H, b, γ, α, L, g, ψ, gradPsi, xTilde, hH, zero_lt_one, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, hg, hconv, hsmooth, ?_, hzero, ?_⟩
  · intro x w lam htraj
    obtain ⟨_, _, xLim, _, _, hx_lim, _, _, _, _, _,
        (hzero_lim : pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xLim)⟩ :=
      gsdSplitPlus_convergence hH zero_lt_one hg (by norm_num : (0 : ℝ) < 2)
        hconv hsmooth zero_lt_one (by norm_num) ⟨xTilde, hzero⟩ htraj
    have heq : xLim = xTilde := by
      obtain ⟨hxLim_mem, uG, huG, uN, huN, hsum⟩ := hzero_lim
      rw [hG_iff] at huG
      rw [huG] at hsum
      have hcoord := congrFun (congrArg WithLp.ofLp hsum) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonDataGrad_def, H,
        Matrix.transpose_one, Matrix.one_mulVec, PiLp.zero_apply] at hcoord
      have huN_le : uN 0 ≤ 0 := by
        rw [VariationalAnalysis.mem_convexNormalCone_iff] at huN
        have h1 := huN.2 (xTilde + xLim)
          (fun j ↦ by fin_cases j; exact add_nonneg zero_le_one (hxLim_mem 0))
        rw [PiLp.inner_apply, Fin.sum_univ_one] at h1
        simp only [xTilde, RCLike.inner_apply, conj_trivial] at h1
        norm_num at h1
        linarith
      have hxLim_nn : 0 ≤ xLim 0 := hxLim_mem 0
      have hden : 0 < xLim 0 + 1 := by linarith
      have h1 : (1 - 3 / (xLim 0 + 1)) + (2 : ℝ)⁻¹ * xLim 0 + uN 0 = 0 := hcoord
      have hmul := congrArg (fun t : ℝ ↦ t * (xLim 0 + 1)) h1
      dsimp only at hmul
      rw [zero_mul] at hmul
      have hpoly : (xLim 0 + 1 - 3) + (2 : ℝ)⁻¹ * xLim 0 * (xLim 0 + 1) +
          uN 0 * (xLim 0 + 1) = 0 := by
        have hdiv : (3 / (xLim 0 + 1)) * (xLim 0 + 1) = 3 := div_mul_cancel₀ 3 hden.ne'
        linarith
      have huN_prod : uN 0 * (xLim 0 + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg huN_le hden.le
      ext j
      fin_cases j
      change xLim 0 = 1
      have hquad : xLim 0 + 1 - 3 + 2⁻¹ * xLim 0 * (xLim 0 + 1) = -(uN 0 * (xLim 0 + 1)) := by
        linarith
      have hring : (xLim 0 - 1) * (xLim 0 + 4) = 2 * (-(uN 0 * (xLim 0 + 1))) := by
        rw [← hquad]; ring
      have hx_ge : 1 ≤ xLim 0 := by
        by_contra! h
        have hprod : (xLim 0 - 1) * (xLim 0 + 4) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith
      have huN_ge : 0 ≤ uN 0 := by
        rw [VariationalAnalysis.mem_convexNormalCone_iff] at huN
        have h0 := huN.2 0 (fun j ↦ by fin_cases j; simp)
        rw [PiLp.inner_apply, Fin.sum_univ_one] at h0
        simp only [RCLike.inner_apply, conj_trivial, zero_sub, WithLp.ofLp_neg, Pi.neg_apply,
          neg_mul] at h0
        exact nonneg_of_mul_nonneg_right (neg_nonpos.mp h0) (by linarith : (0 : ℝ) < xLim 0)
      have huN_zero : uN 0 = 0 := le_antisymm huN_le huN_ge
      have hx_le : xLim 0 ≤ 1 := by
        by_contra! h
        have hprod : 0 < (xLim 0 - 1) * (xLim 0 + 4) :=
          mul_pos (by linarith) (by linarith)
        rw [huN_zero, zero_mul, neg_zero, mul_zero] at hring
        linarith
      exact le_antisymm hx_le hx_ge
    rwa [heq] at hx_lim
  · rintro ⟨_, uG, huG, uN, huN, hsum⟩
    rw [hG_iff] at huG
    subst huG
    rw [hN_zero uN huN, add_zero] at hsum
    have h0 := congrFun (congrArg WithLp.ofLp hsum) 0
    simp [poissonDataGrad_def, H, b, g, xTilde] at h0
    norm_num at h0

/-! ### 3. Necessity of Primal Zero-Set Nonemptiness (Proposition 2.2, Corollary 2.4) -/

/-- **Counterexample showing that primal zero-set nonemptiness cannot be omitted from
Proposition 2.2 or Corollary 2.4**: for `H = [[1]]`, `b = 1 > 0`,
`g = (0) ∈ nonnegOrthant 1`, `γ = 1 > 0`, `α = 1`, and convex `1`-smooth `ψ(x) = -2 x 0`
(`D_{ϑ,1}(x) = x + (2)`, `G_{ϑ,1}(x) = {(-2)}`), all standing hypotheses and Equation (6)
hold, yet the primal inclusion has empty zero set and the `GSDSplit⁺` primal iterate diverges
(`(x (k + 2)) 0 = (k + 2 : ℝ) / 3 → +∞`). -/
theorem erratum_divergent_when_zeroSet_empty :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (b γ α L : ℝ) (g : EuclideanSpace ℝ (Fin 1))
      (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradPsi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (w lam : ℕ → SplitSpace 1 1),
      IsBlurMatrix H ∧
      0 < b ∧
      0 < γ ∧
      0 < α ∧
      0 < L ∧
      α * L ≤ 1 ∧
      g ∈ nonnegOrthant 1 ∧
      ConvexOn ℝ univ ψ ∧
      TauCeti.HasLipschitzGrad L ψ gradPsi ∧
      (∀ wHat lamHat : SplitSpace 1 1,
        ∃! y : EuclideanSpace ℝ (Fin 1),
          IsMinOn
            (fun v : EuclideanSpace ℝ (Fin 1) ↦
              (1 / (2 * γ)) * ‖splitOp H v - ((wHat - splitShift b) - lamHat)‖ ^ 2)
            univ y) ∧
      (¬ ∃ xBar : EuclideanSpace ℝ (Fin 1),
        pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xBar) ∧
      IsGSDSplitPlusTrajectory H b g γ α gradPsi x w lam ∧
      Tendsto (fun k : ℕ ↦ (x k) 0) atTop atTop := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : ℝ := 1
  let γ : ℝ := 1
  let α : ℝ := 1
  let L : ℝ := 1
  let g : EuclideanSpace ℝ (Fin 1) := 0
  let cVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -2 * x 0
  let gradPsi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ cVec
  have hH : IsBlurMatrix H := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j; norm_num [H]
    · ext j; fin_cases j; simp [H]
  have hg : g ∈ nonnegOrthant 1 := fun _ ↦ le_rfl
  have hconv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun x _ y _ u v _ _ _ ↦ ?_⟩
    simp only [ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun _ _ ↦ by simp [L, gradPsi]⟩
    let lin : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := ψ
          map_add' := fun u v ↦ by simp [ψ]; ring
          map_smul' := fun r u ↦ by simp [ψ]; ring }
    have hlin_eq : lin = innerSL ℝ cVec := by
      ext v
      simp [lin, ψ, cVec, innerSL_apply_apply, PiLp.inner_apply, mul_comm]
    exact (lin.hasFDerivAt (x := x)).congr_fderiv hlin_eq
  have hno_sol : ¬ ∃ xBar : EuclideanSpace ℝ (Fin 1),
      pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xBar := by
    rintro ⟨xBar, hxBar_mem, uG, huG, uN, huN, hsum⟩
    rw [gsdMaximalOp_def, MonotoneOperator.mem_opInv_ofFun_sub_id_iff] at huG
    have huG_eq : uG = cVec := by
      have h1 : (xBar + uG) - cVec = xBar := by
        simpa only [relaxedGsdOp_def, α, gradPsi, one_smul] using huG
      calc uG = ((xBar + uG) - cVec) + cVec - xBar := by abel
        _ = xBar + cVec - xBar := by rw [h1]
        _ = cVec := add_sub_cancel_left xBar cVec
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at huN
    have huN_le : uN 0 ≤ 0 := by
      have h1 := huN.2 (xBar + WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
        (fun j ↦ by fin_cases j; exact add_nonneg (hxBar_mem 0) zero_le_one)
      rw [PiLp.inner_apply, Fin.sum_univ_one] at h1
      simp only [add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h1
      linarith
    have h0 := congrFun (congrArg WithLp.ofLp hsum) 0
    simp only [huG_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonDataGrad_def, H, b, g,
      γ, cVec, Matrix.transpose_one, Matrix.one_mulVec, PiLp.zero_apply] at h0
    norm_num at h0
    linarith
  have hupd_fin1 : ∀ (w' lam' : SplitSpace 1 1),
      (pidsplitXUpdate H b w' lam').ofLp 0 =
        (((splitFst w').ofLp 0 - 1 - (splitFst lam').ofLp 0) +
          ((splitSnd w').ofLp 0 - (splitSnd lam').ofLp 0) +
          ((splitTrd w').ofLp 0 - (splitTrd lam').ofLp 0)) / 3 :=
    fun w' lam' ↦ by
      simp [pidsplitXUpdate_def, H, b, Matrix.add_apply, Matrix.ofNat_apply]
      norm_num
      ring_nf
  obtain ⟨x, w, lam, hx0, hw0, hlam0, htraj⟩ :=
    gsdSplitPlusTrajectory_exists H b g γ α gradPsi 0
      (mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 0) 0
  have hlam0' : lam 0 = mkSplit 0 0 0 := hlam0
  have hx1 : x 1 = 0 := by
    have h0 := congrArg Prod.fst (htraj 0)
    rw [hw0, hlam0', pnpSplitPlusStep_def] at h0
    dsimp only at h0
    ext j; fin_cases j
    simp [h0, hupd_fin1]
  have hw1 : w 1 = mkSplit 0 (WithLp.toLp 2 (fun _ ↦ (2 : ℝ))) 0 := by
    have h0 := congrArg (fun p ↦ p.2.1) (htraj 0)
    rw [hw0, hlam0', pnpSplitPlusStep_def] at h0
    dsimp only at h0
    apply splitSpace_ext
    · ext j; fin_cases j
      simp [h0, hupd_fin1, klProxVec_apply, klProxScalar_def, H, b, g, γ]
    · ext j; fin_cases j
      simp [h0, hupd_fin1, relaxedGsdOp_def, α, gradPsi, cVec]
    · ext j; fin_cases j
      simp [h0, hupd_fin1, orthantProj_apply]
  have hlam1 : lam 1 = mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
      (WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))) 0 := by
    have h0_fst := congrArg Prod.fst (htraj 0)
    have h0 := congrArg (fun p ↦ p.2.2) (htraj 0)
    rw [hw0, hlam0', pnpSplitPlusStep_def] at h0_fst h0
    dsimp only at h0_fst h0
    rw [← h0_fst, hx1] at h0
    apply splitSpace_ext
    · ext j; fin_cases j
      rw [h0]
      simp [klProxVec_apply, klProxScalar_def, splitShift_def, H, b, g, γ]
    · ext j; fin_cases j
      rw [h0]
      simp [relaxedGsdOp_def, splitShift_def, α, gradPsi, cVec]
    · ext j; fin_cases j
      rw [h0]
      simp [orthantProj_apply, splitShift_def]
  have hx2 : x 2 = WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ)) := by
    have h1 := congrArg Prod.fst (htraj 1)
    rw [hw1, hlam1, pnpSplitPlusStep_def] at h1
    dsimp only at h1
    ext j; fin_cases j
    simp [h1, hupd_fin1]
    norm_num
  have hw2 : w 2 = mkSplit (WithLp.toLp 2 (fun _ ↦ (5 / 3 : ℝ)))
      (WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ))) (WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ))) := by
    have hx1_upd : pidsplitXUpdate H b (mkSplit 0 (WithLp.toLp 2 (fun _ ↦ (2 : ℝ))) 0)
        (mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) (WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))) 0) =
        WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ)) := by
      ext j; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue]
      rw [hupd_fin1]
      simp only [splitFst_mkSplit, splitSnd_mkSplit, splitTrd_mkSplit,
        PiLp.toLp_apply, PiLp.zero_apply]
      norm_num
    have h1 := congrArg (fun p ↦ p.2.1) (htraj 1)
    rw [hw1, hlam1, pnpSplitPlusStep_def] at h1
    dsimp only at h1
    rw [hx1_upd] at h1
    apply splitSpace_ext
    · ext j; fin_cases j
      simp only [h1, Fin.zero_eta, Fin.isValue, splitFst_mkSplit, klProxVec_apply,
        klProxScalar_def, H, b, g, γ, WithLp.ofLp_add, Pi.add_apply, PiLp.toLp_apply,
        PiLp.zero_apply]
      norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
    · ext j; fin_cases j
      simp only [h1, Fin.zero_eta, Fin.isValue, splitSnd_mkSplit, relaxedGsdOp_def,
        α, gradPsi, cVec, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply]
      norm_num
    · ext j; fin_cases j
      simp only [h1, Fin.zero_eta, Fin.isValue, splitTrd_mkSplit, orthantProj_apply,
        WithLp.ofLp_add, Pi.add_apply, PiLp.toLp_apply, PiLp.zero_apply]
      rw [Real.relu_of_nonneg (by norm_num)]
      norm_num
  have hind : ∀ k : ℕ,
      x (k + 2) = WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 2) / 3) ∧
      w (k + 2) = mkSplit (WithLp.toLp 2 (fun _ ↦ 1 + ((k : ℝ) + 2) / 3))
        (WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 2) / 3))
        (WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 2) / 3)) ∧
      lam (k + 1) = mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
        (WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))) 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, hlam1⟩
      · simpa using hx2
      · convert hw2 using 3 <;> ext j <;> fin_cases j <;> norm_num
    | succ k ih =>
      obtain ⟨hxk, hwk, hlamk⟩ := ih
      have hlam_succ : lam (k + 2) = mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
          (WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))) 0 := by
        have hx_s := congrArg Prod.fst (htraj (k + 1))
        have hw_s := congrArg (fun p ↦ p.2.1) (htraj (k + 1))
        have hs := congrArg (fun p ↦ p.2.2) (htraj (k + 1))
        rw [pnpSplitPlusStep_def] at hx_s hw_s hs
        dsimp only at hx_s hw_s hs
        rw [← hw_s, ← hx_s, hxk, hwk, hlamk] at hs
        apply splitSpace_ext
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitFst_add, splitFst_sub,
            splitFst_mkSplit, splitOp_apply, blurCLM_apply, splitShift_def, H, b,
            WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, PiLp.toLp_apply,
            Matrix.one_mulVec]
          ring
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitSnd_add, splitSnd_sub,
            splitSnd_mkSplit, splitOp_apply, splitShift_def, WithLp.ofLp_add, WithLp.ofLp_sub,
            Pi.add_apply, Pi.sub_apply, PiLp.toLp_apply, PiLp.zero_apply]
          ring
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitTrd_add, splitTrd_sub,
            splitTrd_mkSplit, splitOp_apply, splitShift_def, WithLp.ofLp_add, WithLp.ofLp_sub,
            Pi.add_apply, Pi.sub_apply, PiLp.zero_apply]
          ring
      have hx_upd_succ : pidsplitXUpdate H b
          (mkSplit (WithLp.toLp 2 (fun _ ↦ 1 + ((k : ℝ) + 2) / 3))
            (WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 2) / 3))
            (WithLp.toLp 2 (fun _ ↦ ((k : ℝ) + 2) / 3)))
          (mkSplit (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) (WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))) 0) =
          WithLp.toLp 2 (fun _ ↦ (((k + 1 : ℕ) : ℝ) + 2) / 3) := by
        ext j; fin_cases j
        simp only [Fin.zero_eta, Fin.isValue]
        rw [hupd_fin1]
        simp only [splitFst_mkSplit, splitSnd_mkSplit, splitTrd_mkSplit,
          PiLp.toLp_apply, PiLp.zero_apply]
        push_cast
        ring
      have hx_succ : x (k + 3) = WithLp.toLp 2 (fun _ ↦ (((k + 1 : ℕ) : ℝ) + 2) / 3) := by
        have hs := congrArg Prod.fst (htraj (k + 2))
        rw [hwk, hlam_succ, pnpSplitPlusStep_def] at hs
        dsimp only at hs
        rw [hs, hx_upd_succ]
      have hw_succ : w (k + 3) = mkSplit
          (WithLp.toLp 2 (fun _ ↦ 1 + (((k + 1 : ℕ) : ℝ) + 2) / 3))
          (WithLp.toLp 2 (fun _ ↦ (((k + 1 : ℕ) : ℝ) + 2) / 3))
          (WithLp.toLp 2 (fun _ ↦ (((k + 1 : ℕ) : ℝ) + 2) / 3)) := by
        have hs := congrArg (fun p ↦ p.2.1) (htraj (k + 2))
        rw [hwk, hlam_succ, pnpSplitPlusStep_def] at hs
        dsimp only at hs
        rw [hx_upd_succ] at hs
        have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
        apply splitSpace_ext
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitFst_mkSplit, klProxVec_apply,
            WithLp.ofLp_zero, Pi.zero_apply, klProxScalar_zero_data, blurCLM_apply, H, b, g, γ,
            WithLp.ofLp_add, Pi.add_apply, PiLp.toLp_apply, Matrix.one_mulVec]
          rw [Real.relu_of_nonneg (by linarith)]
          push_cast
          ring
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitSnd_mkSplit, relaxedGsdOp_def,
            α, gradPsi, cVec, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply]
          push_cast
          ring
        · ext j; fin_cases j
          simp only [hs, Fin.zero_eta, Fin.isValue, splitTrd_mkSplit, orthantProj_apply,
            WithLp.ofLp_add, Pi.add_apply, PiLp.toLp_apply, PiLp.zero_apply]
          rw [Real.relu_of_nonneg (by linarith)]
          push_cast
          ring
      exact ⟨hx_succ, hw_succ, hlam_succ⟩
  refine ⟨H, b, γ, α, L, g, ψ, gradPsi, x, w, lam, hH, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, hg, hconv, hsmooth,
    fun wHat lamHat ↦ existsUnique_isMinOn_mineProp H b zero_lt_one wHat lamHat,
    hno_sol, htraj, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 2]
  have hform : (fun k : ℕ ↦ (x (k + 2)) 0) = fun k : ℕ ↦ ((k : ℝ) + 2) / 3 :=
    funext fun k ↦ by rw [(hind k).1]
  rw [hform]
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
    (by norm_num : (0 : ℝ) < 3)

end Papers.arxiv_2607_26864
