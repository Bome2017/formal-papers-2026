module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_26041.CoefficientRealization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Finite-Section Operators, Total-Degree Reduction, and Monotone Lower Bounds

This module formalizes the positive coefficient and output Gram operators, total-degree Hilbert
space reduction, finite-section and Dirichlet-truncated matrices, and monotone finite-section
eigenvalue lower bounds for finite-prime composition operators on the Hardy–Hilbert space
$\mathcal{H}^2$ of Dirichlet series under standard Lean axioms.

Starting from the positive coefficient operator $T_{\sigma, \boldsymbol{r}}^+$ and positive output
Gram operator $A_{\sigma, \boldsymbol{r}}^+ = T_{\sigma, \boldsymbol{r}}^+
(T_{\sigma, \boldsymbol{r}}^+)^*$, we prove the unitary reduction of $A_{\sigma, \boldsymbol{r}}^+$
to $B_{\sigma, \boldsymbol{r}} \oplus 0$ on $\ell^2(\mathbb{N}_0)$, identify $\|C_\varphi\|^2 =
\|B_{\sigma, \boldsymbol{r}}\|$, introduce the finite-section matrices
$B_{\sigma, \boldsymbol{r}}^{(N)}$ and Dirichlet-truncated matrices
$B_{\sigma, \boldsymbol{r}}^{(N, M)}$ along with their maximum eigenvalues
$\lambda_N(\sigma, \boldsymbol{r})$ and $\lambda_{N, M}(\sigma, \boldsymbol{r})$, and establish
their operator-norm compression identity and monotone lower bounds.

## Main declarations

* `Papers.«arxiv-2608.26041».degreeSignUnitary`, `posCoeffOp`, `posGramOp`, `zetaLogMoment`,
  `layerCoeffNorm`: positive coefficient operator, positive Gram operator, logarithmic zeta moments,
  and total-degree layer weights.
* `Papers.«arxiv-2608.26041».totalDegreeGramOp`, `posGramOp_unitaryEquiv_totalDegreeGramOp`,
  `norm_finitePrimeCompositionOp_sq_eq_norm_totalDegreeGramOp`: total-degree Gram operator on
  $\ell^2(\mathbb{N}_0)$, unitary equivalence with $A_{\sigma, \boldsymbol{r}}^+$, and exact norm
  identity $\|C_\varphi\|^2 = \|B_{\sigma, \boldsymbol{r}}\|$.
* `Papers.«arxiv-2608.26041».truncZetaLogMoment`, `finiteSectionMatrix`,
  `truncFiniteSectionMatrix`, `finiteSectionMaxEig`, `truncFiniteSectionMaxEig`, `coordProjNat`,
  `finiteSectionMaxEig_eq_norm_compression`: finite-section and Dirichlet-truncated matrices, their
  maximum eigenvalues, and identification with $\|P_N B_{\sigma, \boldsymbol{r}} P_N\|$.
* `Papers.«arxiv-2608.26041».truncFiniteSectionMaxEig_le_finiteSectionMaxEig_le_norm_sq`: monotone
  lower bounds $0 \le \lambda_{N, M}(\sigma, \boldsymbol{r}) \le \lambda_N(\sigma, \boldsymbol{r})
  \le \|C_\varphi\|^2$.

## Source correspondence

In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`, Section 5):
* Lines 2686–2716: `degreeSignUnitary`, `posCoeffOp`, `posGramOp`, `zetaLogMoment`,
  `zetaLogMoment_eq_iteratedDeriv_riemannZeta`, `layerCoeffNorm`.
* Proposition 5.1: `totalDegreeGramOp`, `posGramOp_unitaryEquiv_totalDegreeGramOp`,
  `norm_finitePrimeCompositionOp_sq_eq_norm_totalDegreeGramOp`.
* Lines 2838–2880: `truncZetaLogMoment`, `finiteSectionMatrix`, `truncFiniteSectionMatrix`,
  `finiteSectionMaxEig`, `truncFiniteSectionMaxEig`, `coordProjNat`,
  `finiteSectionMaxEig_eq_norm_compression`.
* Lemma 5.2: `truncFiniteSectionMaxEig_le_finiteSectionMaxEig_le_norm_sq`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Filter Finset Matrix
open scoped Topology ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2608_26041

/-! ### 1. Positive coefficient operator, zeta log-moments, and layer weights -/

private def pnatSuccEquivNat : ℕ ≃ ℕ+ :=
  ⟨fun k ↦ ⟨k + 1, k.succ_pos⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ by simp,
    fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩

@[simp] private lemma coe_pnatSuccEquivNat (k : ℕ) : (pnatSuccEquivNat k : ℕ) = k + 1 := rfl

private lemma norm_neg_one_pow_complex (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-- The diagonal unitary operator $U : \ell^2(\mathbb{N}_0^d) \simeq_{\mathbb{C}}
\ell^2(\mathbb{N}_0^d)$ acting by $(U x)_\alpha = (-1)^{|\alpha|} x_\alpha$. -/
noncomputable def degreeSignUnitary {d : ℕ} :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 where
  toFun x := ⟨fun α ↦ (-1 : ℂ) ^ multiDeg α * x α, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    exact memℓp_gen <| ((lp.memℓp x).summable h2).congr fun α ↦ by
      rw [norm_mul, norm_neg_one_pow_complex, one_mul]⟩
  invFun x := ⟨fun α ↦ (-1 : ℂ) ^ multiDeg α * x α, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    exact memℓp_gen <| ((lp.memℓp x).summable h2).congr fun α ↦ by
      rw [norm_mul, norm_neg_one_pow_complex, one_mul]⟩
  left_inv x := by
    ext α; change (-1 : ℂ) ^ multiDeg α * ((-1 : ℂ) ^ multiDeg α * x α) = x α
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  right_inv x := by
    ext α; change (-1 : ℂ) ^ multiDeg α * ((-1 : ℂ) ^ multiDeg α * x α) = x α
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  map_add' x y := by
    ext α
    change (-1 : ℂ) ^ multiDeg α * (x α + y α) =
      (-1 : ℂ) ^ multiDeg α * x α + (-1 : ℂ) ^ multiDeg α * y α
    ring
  map_smul' c x := by
    ext α
    change (-1 : ℂ) ^ multiDeg α * (c * x α) = c * ((-1 : ℂ) ^ multiDeg α * x α)
    ring
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    exact tsum_congr fun α ↦ by
      change ‖(-1 : ℂ) ^ multiDeg α * x α‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_mul, norm_neg_one_pow_complex, one_mul]

/-- Coordinatewise formula for `degreeSignUnitary`. -/
@[simp, grind =]
theorem degreeSignUnitary_apply {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (α : Fin d → ℕ) :
    (degreeSignUnitary x) α = (-1 : ℂ) ^ multiDeg α * x α := rfl

/-- `degreeSignUnitary` is involutive: `degreeSignUnitary.symm = degreeSignUnitary`. -/
@[simp]
theorem degreeSignUnitary_symm {d : ℕ} :
    (degreeSignUnitary (d := d)).symm = degreeSignUnitary := rfl

/-- The positive finite-prime coefficient operator $T_{\sigma, \boldsymbol{r}}^+ = U
T_{\sigma, \boldsymbol{r}} : \ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}_0^d)$ obtained by removing
the alternating total-degree signs. -/
noncomputable def posCoeffOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  ((degreeSignUnitary (d := d)).toContinuousLinearEquiv : _ →L[ℂ] _).comp (coeffOp σ r hσ hr0 hr)

/-- Unfolding lemma for `posCoeffOp`. -/
theorem posCoeffOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    posCoeffOp σ r hσ hr0 hr =
      ((degreeSignUnitary (d := d)).toContinuousLinearEquiv : _ →L[ℂ] _).comp
        (coeffOp σ r hσ hr0 hr) := rfl

/-- Explicit series formula for $(T_{\sigma, \boldsymbol{r}}^+ a)_\alpha$. -/
@[simp, grind =]
theorem posCoeffOp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (α : Fin d → ℕ) :
    (posCoeffOp σ r hσ hr0 hr a) α = ∑' n : ℕ+, a n * (n : ℂ) ^ (-(σ : ℂ)) *
      (((Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ) := by
  rw [posCoeffOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, degreeSignUnitary_apply, coeffOp_apply,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hsign : (-1 : ℂ) ^ multiDeg α * (-(Complex.log (n : ℕ))) ^ multiDeg α =
      (Complex.log (n : ℕ)) ^ multiDeg α := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  push_cast
  calc (-1 : ℂ) ^ multiDeg α * (a n * (n : ℂ) ^ (-(σ : ℂ)) *
          ((-(Complex.log (n : ℕ))) ^ multiDeg α * (multiPow r α : ℂ) / (multiFact α : ℂ)))
      = a n * (n : ℂ) ^ (-(σ : ℂ)) *
          (((-1 : ℂ) ^ multiDeg α * (-(Complex.log (n : ℕ))) ^ multiDeg α) *
            (multiPow r α : ℂ) / (multiFact α : ℂ)) := by ring
    _ = a n * (n : ℂ) ^ (-(σ : ℂ)) *
          ((Complex.log (n : ℕ)) ^ multiDeg α * (multiPow r α : ℂ) / (multiFact α : ℂ)) := by
          rw [hsign]

/-- Since `degreeSignUnitary` is an isometric equivalence, `‖posCoeffOp‖ = ‖coeffOp‖`. -/
theorem norm_posCoeffOp_eq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ‖posCoeffOp σ r hσ hr0 hr‖ = ‖coeffOp σ r hσ hr0 hr‖ := by
  rw [posCoeffOp_def]
  exact degreeSignUnitary.toLinearIsometry.norm_toContinuousLinearMap_comp

/-- The positive output Gram operator $A_{\sigma, \boldsymbol{r}}^+ =
T_{\sigma, \boldsymbol{r}}^+ (T_{\sigma, \boldsymbol{r}}^+)^*$ on $\ell^2(\mathbb{N}_0^d)$. -/
noncomputable def posGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  (posCoeffOp σ r hσ hr0 hr).comp (posCoeffOp σ r hσ hr0 hr).adjoint

/-- Unfolding lemma for `posGramOp`. -/
theorem posGramOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    posGramOp σ r hσ hr0 hr =
      (posCoeffOp σ r hσ hr0 hr).comp (posCoeffOp σ r hσ hr0 hr).adjoint := rfl

/-- By the $C^*$-identity, `‖posGramOp‖ = ‖posCoeffOp‖ ^ 2`. -/
theorem norm_posGramOp_eq_sq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ‖posGramOp σ r hσ hr0 hr‖ = ‖posCoeffOp σ r hσ hr0 hr‖ ^ 2 := by
  rw [posGramOp_def]
  set T := posCoeffOp σ r hσ hr0 hr
  calc ‖T.comp T.adjoint‖
      = ‖(T.adjoint).adjoint.comp T.adjoint‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
    _ = ‖T.adjoint‖ * ‖T.adjoint‖ := ContinuousLinearMap.norm_adjoint_comp_self T.adjoint
    _ = ‖T‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]

/-- Logarithmic Dirichlet moment $m_k(\sigma) = \sum_{n=1}^\infty n^{-2\sigma} (\log n)^k$. -/
noncomputable def zetaLogMoment (σ : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ k

/-- Unfolding lemma for `zetaLogMoment`. -/
theorem zetaLogMoment_def (σ : ℝ) (k : ℕ) :
    zetaLogMoment σ k = ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ k := rfl

private lemma exp_bound_log_pow {ε : ℝ} (hε : 0 < ε) (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ (k.factorial : ℝ) / ε ^ k * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : (ε * Real.log x) ^ k / (k.factorial : ℝ) ≤ Real.exp (ε * Real.log x) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hε.le hlog) (k + 1)
    have hsingle : (ε * Real.log x) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (ε * Real.log x) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hε.le hlog) i)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  rw [mul_comm ε, ← Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x), mul_pow] at hterm
  have hfk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hεk : 0 < ε ^ k := pow_pos hε k
  rw [div_le_iff₀ hfk] at hterm
  rw [div_mul_eq_mul_div, le_div_iff₀ hεk]
  linarith

/-- Summability of the Dirichlet series defining `zetaLogMoment σ k` for $\sigma > 1/2$. -/
theorem summable_zetaLogMoment_term {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ) :
    Summable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ k) := by
  set ε : ℝ := σ - 1 / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs : 1 < 2 * σ - ε := by dsimp [ε]; linarith
  have hz := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).summable
  have hpnat : Summable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-(2 * σ - ε))) := by
    rw [← pnatSuccEquivNat.summable_iff]
    refine hz.congr fun m ↦ ?_
    simp [Function.comp_apply]
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)) k)) (fun n ↦ ?_)
    (hpnat.mul_left ((k.factorial : ℝ) / ε ^ k))
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) < (n : ℕ) := by positivity
  calc ((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ k
      ≤ ((n : ℕ) : ℝ) ^ (-2 * σ) * ((k.factorial : ℝ) / ε ^ k * ((n : ℕ) : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (exp_bound_log_pow hε k (n : ℕ) hn1) (by positivity)
    _ = ((k.factorial : ℝ) / ε ^ k) * (((n : ℕ) : ℝ) ^ (-2 * σ) * ((n : ℕ) : ℝ) ^ ε) := by ring
    _ = ((k.factorial : ℝ) / ε ^ k) * ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by
        rw [← Real.rpow_add hn0]; congr 2; ring

/-- Nonnegativity of the logarithmic zeta moment $m_k(\sigma) \ge 0$. -/
theorem zetaLogMoment_nonneg (σ : ℝ) (k : ℕ) : 0 ≤ zetaLogMoment σ k :=
  tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (pow_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)) k)

/-- Relation between `zetaLogMoment` and derivatives of the Riemann zeta function:
$m_k(\sigma) = (-1)^k \zeta^{(k)}(2\sigma)$ for $\sigma > 1/2$. -/
theorem zetaLogMoment_eq_iteratedDeriv_riemannZeta {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ) :
    (zetaLogMoment σ k : ℂ) = (-1 : ℂ) ^ k * iteratedDeriv k riemannZeta (2 * (σ : ℂ)) := by
  have h2σ : 1 < (2 * (σ : ℂ)).re := by simp; linarith
  rw [zetaLogMoment_def, ofReal_tsum, iteratedDeriv_riemannZeta_eq_tsum k h2σ, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  rw [ofReal_mul, ofReal_cpow hn_nn, ofReal_pow, natCast_log,
    show ((-2 * σ : ℝ) : ℂ) = -(2 * (σ : ℂ)) by push_cast; ring,
    show (((n : ℕ) : ℝ) : ℂ) = (n : ℂ) by norm_cast]
  calc (n : ℂ) ^ (-(2 * (σ : ℂ))) * (Complex.log (n : ℕ)) ^ k
      = ((-1 : ℂ) * (-Complex.log (n : ℕ))) ^ k * (n : ℂ) ^ (-(2 * (σ : ℂ))) := by ring
    _ = (-1 : ℂ) ^ k * ((-Complex.log (n : ℕ)) ^ k * (n : ℂ) ^ (-(2 * (σ : ℂ)))) := by
        rw [mul_pow, mul_assoc]

/-- Total-degree layer norm $a_N(\boldsymbol{r}) = \left(\sum_{|\alpha| = N}
\frac{\boldsymbol{r}^{2\alpha}}{(\alpha!)^2}\right)^{1/2}$. -/
noncomputable def layerCoeffNorm {d : ℕ} (r : Fin d → ℝ) (N : ℕ) : ℝ :=
  √(∑ α ∈ multiDegFinset d N, multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2)

/-- Unfolding lemma for `layerCoeffNorm`. -/
theorem layerCoeffNorm_def {d : ℕ} (r : Fin d → ℝ) (N : ℕ) :
    layerCoeffNorm r N =
      √(∑ α ∈ multiDegFinset d N, multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2) := rfl

/-- Nonnegativity of `layerCoeffNorm`. -/
theorem layerCoeffNorm_nonneg {d : ℕ} (r : Fin d → ℝ) (N : ℕ) : 0 ≤ layerCoeffNorm r N :=
  Real.sqrt_nonneg _

/-- Exact square of `layerCoeffNorm`: $a_N(\boldsymbol{r})^2 = \sum_{|\alpha| = N}
\frac{\boldsymbol{r}^{2\alpha}}{(\alpha!)^2}$. -/
theorem sq_layerCoeffNorm {d : ℕ} (r : Fin d → ℝ) (N : ℕ) :
    layerCoeffNorm r N ^ 2 =
      ∑ α ∈ multiDegFinset d N, multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2 :=
  Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### 2. Total-degree reduction of $A_{\sigma, \boldsymbol{r}}^+$ -/

private lemma layerCoeffNorm_zero_eq_one {d : ℕ} (r : Fin d → ℝ) : layerCoeffNorm r 0 = 1 := by
  have h0set : multiDegFinset d 0 = {0} := by
    ext α; simp only [mem_multiDegFinset_iff, Finset.mem_singleton, multiDeg_def,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    exact ⟨funext, fun h j ↦ by rw [h]; rfl⟩
  rw [layerCoeffNorm_def, h0set, Finset.sum_singleton]; simp

/-- Multinomial upper bound $a_N(\boldsymbol{r}) \le R^N / N!$ where $R = \sum_j r_j$. -/
theorem layerCoeffNorm_le_sum_pow_div_fact {d : ℕ} {r : Fin d → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (N : ℕ) : layerCoeffNorm r N ≤ (∑ j, r j) ^ N / (N.factorial : ℝ) := by
  have hpow := sum_multiDeg_eq_pow r N
  change (∑ j, r j) ^ N = ∑ α ∈ multiDegFinset d N, _ at hpow
  have hfN : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsum_eq : (∑ j, r j) ^ N / (N.factorial : ℝ) =
      ∑ α ∈ multiDegFinset d N, multiPow r α / (multiFact α : ℝ) := by
    rw [div_eq_iff hfN.ne', hpow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by
      have := (Nat.cast_pos.mpr (multiFact_pos α) : (0 : ℝ) < multiFact α).ne'; field_simp
  have hsq : layerCoeffNorm r N ^ 2 ≤ ((∑ j, r j) ^ N / (N.factorial : ℝ)) ^ 2 := by
    rw [sq_layerCoeffNorm, hsum_eq]
    refine (Finset.sum_congr rfl fun _ _ ↦ (div_pow _ _ 2).symm).trans_le ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦
      div_nonneg (multiPow_nonneg hr0 α) (Nat.cast_nonneg _)
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq
    (div_nonneg (pow_nonneg (Finset.sum_nonneg fun j _ ↦ hr0 j) N) hfN.le) hsq

private lemma layerCoeffNorm_pos {d : ℕ} {r : Fin d → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hR : 0 < ∑ j, r j) (N : ℕ) : 0 < layerCoeffNorm r N := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, 0 < r j := by
    by_contra! hall
    linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (hall j) (hr0 j)]
  have hmem : Pi.single j₀ N ∈ multiDegFinset d N :=
    mem_multiDegFinset_iff.mpr (multiDeg_single j₀ N)
  have hpow : multiPow r (Pi.single j₀ N) = (r j₀) ^ N := by
    rw [multiPow_def, Finset.prod_eq_single j₀
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp)]; simp
  have hterm_pos : 0 < multiPow r (Pi.single j₀ N) ^ 2 / (multiFact (Pi.single j₀ N) : ℝ) ^ 2 := by
    rw [hpow, multiFact_single]
    have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
  exact Real.sqrt_pos.mpr <| lt_of_lt_of_le hterm_pos <| Finset.single_le_sum
    (f := fun α ↦ multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2)
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hmem

/-- Factorial-zeta moment bound $m_k(\sigma) \le k! \varepsilon^{-k} \zeta(2\sigma - \varepsilon)$
for $0 < \varepsilon < 2\sigma - 1$. -/
theorem zetaLogMoment_le_factorial_mul_zeta {σ ε : ℝ} (hε : 0 < ε) (hσε : ε < 2 * σ - 1)
    (k : ℕ) : zetaLogMoment σ k ≤
      (k.factorial : ℝ) / ε ^ k * (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re := by
  have hz := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by linarith : 1 < 2 * σ - ε)
  have hpnat : HasSum (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)))
      (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re :=
    pnatSuccEquivNat.hasSum_iff.mp <| hz.congr_fun fun m ↦ by simp [Function.comp_apply]
  rw [zetaLogMoment_def, ← hpnat.tsum_eq, ← tsum_mul_left]
  refine (summable_zetaLogMoment_term (by linarith) k).tsum_le_tsum (fun n ↦ ?_)
    (hpnat.summable.mul_left _)
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) < (n : ℕ) := by positivity
  calc ((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ k
      ≤ ((n : ℕ) : ℝ) ^ (-2 * σ) * ((k.factorial : ℝ) / ε ^ k * ((n : ℕ) : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (exp_bound_log_pow hε k (n : ℕ) hn1) (by positivity)
    _ = ((k.factorial : ℝ) / ε ^ k) * (((n : ℕ) : ℝ) ^ (-2 * σ) * ((n : ℕ) : ℝ) ^ ε) := by ring
    _ = ((k.factorial : ℝ) / ε ^ k) * ((n : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by
        rw [← Real.rpow_add hn0]; congr 2; ring

/-- Positivity of $\mathrm{Re}\,\zeta(s)$ on the real half-line $s > 1$. -/
theorem zeta_re_pos_of_one_lt {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta (s : ℂ)).re := by
  have hz := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have h0 : (1 : ℝ) ≤ ∑ i ∈ ({0} : Finset ℕ), ((i : ℝ) + 1) ^ (-s) := by simp
  exact lt_of_lt_of_le zero_lt_one <| h0.trans <|
    (hz.summable.sum_le_tsum {0} fun _ _ ↦ by positivity).trans_eq hz.tsum_eq

private lemma summable_totalDegreeGram_hs {d : ℕ} {σ : ℝ} (hσ : 1 / 2 < σ) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ N : ℕ, Summable fun M : ℕ ↦
        (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ∧
      Summable (fun N : ℕ ↦ ∑' M : ℕ,
        (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ∧
      (∑' N : ℕ, ∑' M : ℕ,
        (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ≤ K := by
  set R := ∑ j, r j
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  set ε : ℝ := R + (σ - 1 / 2)
  have h2R_lt : 2 * R < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 2 * σ - 1 := by dsimp [ε]; linarith
  have hε_pos : 0 < ε := by linarith
  set q : ℝ := 2 * R / ε
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; rwa [div_lt_one hε_pos]
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_pos : 0 < Z := zeta_re_pos_of_one_lt (by linarith)
  have hentry : ∀ N M : ℕ,
      0 ≤ zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M ∧
      zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M ≤
        Z * q ^ N * q ^ M := fun N M ↦ by
    refine ⟨mul_nonneg (mul_nonneg (zetaLogMoment_nonneg σ _) (layerCoeffNorm_nonneg r N))
      (layerCoeffNorm_nonneg r M), ?_⟩
    have hm := zetaLogMoment_le_factorial_mul_zeta (σ := σ) hε_pos hε_lt (N + M)
    have hbin : ((N + M).factorial : ℝ) / ((N.factorial : ℝ) * (M.factorial : ℝ)) ≤
        (2 : ℝ) ^ (N + M) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N M)
      rw [Nat.add_sub_cancel_left, mul_assoc] at h1
      have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hfM : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      have hceq : ((N + M).choose N : ℝ) =
          ((N + M).factorial : ℝ) / ((N.factorial : ℝ) * (M.factorial : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero hfN hfM)]; exact_mod_cast h1
      rw [← hceq]; exact_mod_cast Nat.choose_le_two_pow (N + M) N
    have h12 : zetaLogMoment σ (N + M) * layerCoeffNorm r N ≤
        (((N + M).factorial : ℝ) / ε ^ (N + M) * Z) * (R ^ N / (N.factorial : ℝ)) :=
      mul_le_mul hm (layerCoeffNorm_le_sum_pow_div_fact hr0 N) (layerCoeffNorm_nonneg r N)
        (by positivity)
    have h123 : (zetaLogMoment σ (N + M) * layerCoeffNorm r N) * layerCoeffNorm r M ≤
        ((((N + M).factorial : ℝ) / ε ^ (N + M) * Z) * (R ^ N / (N.factorial : ℝ))) *
          (R ^ M / (M.factorial : ℝ)) :=
      mul_le_mul h12 (layerCoeffNorm_le_sum_pow_div_fact hr0 M) (layerCoeffNorm_nonneg r M)
        (by positivity)
    calc zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M
        ≤ (((N + M).factorial : ℝ) / ε ^ (N + M) * Z) *
            (R ^ N / (N.factorial : ℝ)) * (R ^ M / (M.factorial : ℝ)) := h123
      _ = Z * (((N + M).factorial : ℝ) / ((N.factorial : ℝ) * (M.factorial : ℝ))) *
            ((R / ε) ^ N * (R / ε) ^ M) := by
          rw [pow_add ε N M, div_pow, div_pow]
          field_simp [hε_pos.ne',
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N) : (N.factorial : ℝ) ≠ 0),
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M) : (M.factorial : ℝ) ≠ 0)]
      _ ≤ Z * (2 : ℝ) ^ (N + M) * ((R / ε) ^ N * (R / ε) ^ M) := by gcongr
      _ = Z * q ^ N * q ^ M := by
          dsimp [q]; rw [pow_add (2 : ℝ) N M, div_eq_mul_inv, mul_pow, mul_pow]; ring
  have hgeom : Summable (fun k : ℕ ↦ (q ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)
  have hrow : ∀ N : ℕ, Summable (fun M : ℕ ↦
      (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ∧
      (∑' M : ℕ, (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ≤
        Z ^ 2 * (q ^ 2) ^ N * (∑' M : ℕ, (q ^ 2) ^ M) := fun N ↦ by
    have hpt : ∀ M : ℕ, (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2 ≤
        (Z ^ 2 * (q ^ 2) ^ N) * (q ^ 2) ^ M := fun M ↦
      (pow_le_pow_left₀ (hentry N M).1 (hentry N M).2 2).trans_eq <| by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm M 2, pow_mul, pow_mul]
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hgeom.mul_left _)
    exact ⟨hs, (hs.tsum_le_tsum hpt (hgeom.mul_left _)).trans_eq tsum_mul_left⟩
  set S := ∑' M : ℕ, (q ^ 2) ^ M
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hcol_bound : ∀ N : ℕ,
      (∑' M : ℕ, (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) ≤
        (Z ^ 2 * S) * (q ^ 2) ^ N := fun N ↦ (hrow N).2.trans_eq (by ring)
  have hcol_sum := Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    hcol_bound (hgeom.mul_left _)
  refine ⟨Z ^ 2 * S ^ 2, by positivity, fun N ↦ (hrow N).1, hcol_sum, ?_⟩
  exact (hcol_sum.tsum_le_tsum hcol_bound (hgeom.mul_left _)).trans_eq
    (by rw [tsum_mul_left]; dsimp [S]; ring)

/-- The $N$-th row of $B_{\sigma, \boldsymbol{r}}$ as an element of $\ell^2(\mathbb{N}_0)$. -/
noncomputable def totalDegreeRowLp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun M ↦ ((zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M : ℝ) : ℂ), by
    obtain ⟨_, _, hrow, _, _⟩ := summable_totalDegreeGram_hs hσ hr0 hr
    refine memℓp_gen ((hrow N).congr fun M ↦ ?_)
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩

@[simp] private lemma totalDegreeRowLp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N M : ℕ) :
    (totalDegreeRowLp σ r hσ hr0 hr N) M =
      ((zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M : ℝ) : ℂ) := rfl

private lemma inner_totalDegreeRowLp_right {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪totalDegreeRowLp σ r hσ hr0 hr N, x⟫_ℂ = ∑' M : ℕ,
      ((zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M : ℝ) : ℂ) * x M := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun M ↦ by
    simp only [RCLike.inner_apply, totalDegreeRowLp_apply, conj_ofReal]; ring

private lemma norm_totalDegreeRowLp_sq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    ‖totalDegreeRowLp σ r hσ hr0 hr N‖ ^ 2 = ∑' M : ℕ,
      (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (totalDegreeRowLp σ r hσ hr0 hr N)
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  exact h.trans <| tsum_congr fun M ↦ by
    rw [Real.rpow_natCast, totalDegreeRowLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Algebraic linear map underlying `totalDegreeGramOp`. -/
noncomputable def totalDegreeGramLinearMap {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun N ↦ ⟪totalDegreeRowLp σ r hσ hr0 hr N, x⟫_ℂ, by
    obtain ⟨_, _, _, hcol, _⟩ := summable_totalDegreeGram_hs hσ hr0 hr
    refine memℓp_gen ?_
    simp only [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun N ↦ ?_) (hcol.mul_right (‖x‖ ^ 2))
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := ℂ) (totalDegreeRowLp σ r hσ hr0 hr N) x) 2
    rwa [mul_pow, norm_totalDegreeRowLp_sq] at hsq⟩
  map_add' x y := by ext N; exact inner_add_right _ _ _
  map_smul' c x := by ext N; exact inner_smul_right _ _ _

/-- The total-degree Gram operator $B_{\sigma, \boldsymbol{r}} : \ell^2(\mathbb{N}_0) \to
\ell^2(\mathbb{N}_0)$ with matrix entries $m_{N+M}(\sigma) a_N(\boldsymbol{r})
a_M(\boldsymbol{r})$. -/
noncomputable def totalDegreeGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuousOfExistsBound (totalDegreeGramLinearMap σ r hσ hr0 hr) (by
    obtain ⟨K, hK0, _, hcol, hK⟩ := summable_totalDegreeGram_hs hσ hr0 hr
    refine ⟨√K, fun x ↦ lp.norm_le_of_forall_sum_le (by simp)
      (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg x)) fun F ↦ ?_⟩
    simp only [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
      Real.sq_sqrt hK0, totalDegreeGramLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ N ∈ F, ‖⟪totalDegreeRowLp σ r hσ hr0 hr N, x⟫_ℂ‖ ^ 2
        ≤ ∑ N ∈ F, ‖totalDegreeRowLp σ r hσ hr0 hr N‖ ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun N _ ↦ by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = (∑ N ∈ F, ∑' M : ℕ,
            (zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M) ^ 2) * ‖x‖ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun N _ ↦ by rw [norm_totalDegreeRowLp_sq]
      _ ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right
          ((hcol.sum_le_tsum F fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _).trans hK) (sq_nonneg _))

/-- Row-series formula for `totalDegreeGramOp`. -/
@[simp, grind =]
theorem totalDegreeGramOp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    (totalDegreeGramOp σ r hσ hr0 hr x) N = ∑' M : ℕ,
      ((zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M : ℝ) : ℂ) * x M := by
  change ⟪totalDegreeRowLp σ r hσ hr0 hr N, x⟫_ℂ = _
  exact inner_totalDegreeRowLp_right σ r hσ hr0 hr N x

attribute [irreducible] totalDegreeGramOp

/-- Matrix entries of `totalDegreeGramOp` on standard basis vectors of $\ell^2(\mathbb{N}_0)$. -/
theorem totalDegreeGramOp_single {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N M : ℕ) :
    (totalDegreeGramOp σ r hσ hr0 hr (lp.single 2 M 1)) N =
      ((zetaLogMoment σ (N + M) * layerCoeffNorm r N * layerCoeffNorm r M : ℝ) : ℂ) := by
  rw [totalDegreeGramOp_apply, tsum_eq_single M fun k hk ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hk, mul_zero], lp.single_apply, Pi.single_eq_same,
    mul_one]

private noncomputable def lpCoordCLM {ι : Type*} (i : ι) : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x i‖ ≤ 1 * ‖x‖; rw [one_mul]; exact lp.norm_apply_le_norm (by simp) x i

@[simp] private lemma lpCoordCLM_apply {ι : Type*} (i : ι) (x : lp (fun _ : ι ↦ ℂ) 2) :
    lpCoordCLM i x = x i := rfl

private lemma posGramOp_matrix_entry {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (α β : Fin d → ℕ) :
    (posGramOp σ r hσ hr0 hr (lp.single 2 β (1 : ℂ))) α =
      ((zetaLogMoment σ (multiDeg α + multiDeg β) *
        (multiPow r α / (multiFact α : ℝ)) * (multiPow r β / (multiFact β : ℝ)) : ℝ) : ℂ) := by
  let U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
    (degreeSignUnitary (d := d)).toContinuousLinearEquiv
  have hU_adj : U.adjoint = U := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun γ ↦ ?_
    simp only [U, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      degreeSignUnitary_apply, RCLike.inner_apply, map_mul, map_pow, map_neg, map_one]; ring
  have hUsingle : U (lp.single 2 β (1 : ℂ)) = (-1 : ℂ) ^ multiDeg β • lp.single 2 β (1 : ℂ) := by
    ext γ
    simp only [U, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      degreeSignUnitary_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hγ : γ = β
    · subst hγ; simp
    · simp [Pi.single_eq_of_ne hγ]
  have hpos_eq : posGramOp σ r hσ hr0 hr = U.comp ((outputGramOp σ r hσ hr0 hr).comp U) := by
    rw [posGramOp_def, posCoeffOp_def, ContinuousLinearMap.adjoint_comp, hU_adj, outputGramOp_def]
    rfl
  rw [hpos_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hUsingle,
    map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (-1 : ℂ) ^ multiDeg β *
      ((-1 : ℂ) ^ multiDeg α * (outputGramOp σ r hσ hr0 hr (lp.single 2 β (1 : ℂ))) α) = _
  rw [outputGramOp_matrix_entry]
  have h1 : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k ↦ by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hiter : iteratedDeriv (multiDeg α + multiDeg β) riemannZeta (2 * (σ : ℂ)) =
      (-1 : ℂ) ^ (multiDeg α + multiDeg β) * (zetaLogMoment σ (multiDeg α + multiDeg β) : ℂ) := by
    rw [zetaLogMoment_eq_iteratedDeriv_riemannZeta hσ, ← mul_assoc, h1, one_mul]
  rw [hiter, multiPow_add, pow_add (-1 : ℂ) (multiDeg α) (multiDeg β)]
  push_cast
  calc (-1 : ℂ) ^ multiDeg β * ((-1 : ℂ) ^ multiDeg α *
          ((multiPow r α : ℂ) * (multiPow r β : ℂ) / ((multiFact α : ℂ) * (multiFact β : ℂ)) *
            ((-1 : ℂ) ^ multiDeg α * (-1 : ℂ) ^ multiDeg β *
              (zetaLogMoment σ (multiDeg α + multiDeg β) : ℂ))))
      = ((-1 : ℂ) ^ multiDeg α * (-1 : ℂ) ^ multiDeg α) *
          ((-1 : ℂ) ^ multiDeg β * (-1 : ℂ) ^ multiDeg β) *
          ((zetaLogMoment σ (multiDeg α + multiDeg β) : ℂ) *
            ((multiPow r α : ℂ) / (multiFact α : ℂ)) *
            ((multiPow r β : ℂ) / (multiFact β : ℂ))) := by ring
    _ = _ := by rw [h1, h1, one_mul, one_mul]

/-- Unit vector $\omega_N \in \ell^2(\mathbb{N}_0^d)$ along the total-degree-$N$ slice
$|\alpha| = N$ (taking a standard unit vector when $\boldsymbol{r} = 0$). -/
noncomputable def layerUnitVec {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) (N : ℕ) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  if ∑ j, r j = 0 then lp.single 2 (Pi.single ⟨0, hd⟩ N) 1
  else ⟨fun α ↦ if multiDeg α = N then
      (((multiPow r α / (multiFact α : ℝ)) / layerCoeffNorm r N : ℝ) : ℂ) else 0,
    memℓp_gen <| summable_of_ne_finset_zero (s := multiDegFinset d N) fun α hα ↦ by
      have hne : multiDeg α ≠ N := fun h ↦ hα (mem_multiDegFinset_iff.mpr h); simp [hne]⟩

/-- `layerUnitVec hd r N` vanishes outside the homogeneous slice $|\alpha| = N$. -/
theorem layerUnitVec_apply_of_ne {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) {N : ℕ}
    {α : Fin d → ℕ} (hα : multiDeg α ≠ N) : layerUnitVec hd r N α = 0 := by
  dsimp only [layerUnitVec]; split_ifs with hR0
  · have hne : α ≠ Pi.single ⟨0, hd⟩ N := fun h ↦ hα (h ▸ multiDeg_single ⟨0, hd⟩ N)
    simp [lp.single_apply, Pi.single_eq_of_ne hne]
  · simp [hα]

/-- Orthonormality of the total-degree slice unit vectors `layerUnitVec hd r`. -/
theorem orthonormal_layerUnitVec {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) : Orthonormal ℂ (layerUnitVec hd r) := by
  rw [orthonormal_iff_ite]; intro N M
  by_cases hNM : N = M
  · subst hNM; simp only [↓reduceIte]; dsimp only [layerUnitVec]
    split_ifs with hR0
    · rw [lp.inner_single_left]; simp
    · have ha_pos : 0 < layerCoeffNorm r N := layerCoeffNorm_pos hr0
        (lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hr0 j) (Ne.symm hR0)) N
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := multiDegFinset d N)]
      · have hsum : ∑ α ∈ multiDegFinset d N,
            ⟪if multiDeg α = N then
                (((multiPow r α / (multiFact α : ℝ)) / layerCoeffNorm r N : ℝ) : ℂ) else 0,
              if multiDeg α = N then
                (((multiPow r α / (multiFact α : ℝ)) / layerCoeffNorm r N : ℝ) : ℂ) else 0⟫_ℂ =
            ((∑ α ∈ multiDegFinset d N,
              (multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2) / layerCoeffNorm r N ^ 2 : ℝ) : ℂ) := by
          rw [ofReal_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [mem_multiDegFinset_iff] at hα
          simp only [hα, ↓reduceIte, RCLike.inner_apply, conj_ofReal, ← ofReal_mul]
          congr 1; ring
        rw [hsum, ← Finset.sum_div, ← sq_layerCoeffNorm, div_self (pow_ne_zero 2 ha_pos.ne'),
          ofReal_one]
      · intro α hα; rw [mem_multiDegFinset_iff] at hα; simp [hα]
  · simp only [hNM, ↓reduceIte]; rw [lp.inner_eq_tsum]
    refine (tsum_congr fun α ↦ ?_).trans tsum_zero
    by_cases hα : multiDeg α = N
    · rw [layerUnitVec_apply_of_ne hd r (fun h ↦ hNM (hα.symm.trans h)), inner_zero_right]
    · rw [layerUnitVec_apply_of_ne hd r hα, inner_zero_left]

/-- Scaling `layerUnitVec hd r N` by `layerCoeffNorm r N` recovers the homogeneous degree-$N$
Taylor weights $\boldsymbol{r}^\alpha / \alpha!$. -/
theorem mul_layerUnitVec_apply {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (N : ℕ) (α : Fin d → ℕ) :
    (layerCoeffNorm r N : ℂ) * layerUnitVec hd r N α =
      if multiDeg α = N then ((multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ) else 0 := by
  by_cases hα : multiDeg α = N
  · simp only [hα, ↓reduceIte]
    by_cases hR0 : ∑ j, r j = 0
    · have hvec : layerUnitVec hd r N α =
          (lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 (Pi.single ⟨0, hd⟩ N) 1) α := by
        simp [layerUnitVec, hR0]
      rw [hvec]
      have hr_zero : r = 0 := by
        ext j; exact le_antisymm
          ((Finset.single_le_sum (fun i _ ↦ hr0 i) (Finset.mem_univ j)).trans_eq hR0) (hr0 j)
      subst hr_zero
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · have hα0 : α = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp hα j (Finset.mem_univ j)
        have hps0 : Pi.single (⟨0, hd⟩ : Fin d) 0 = (0 : Fin d → ℕ) := by ext j; simp
        subst hα0; rw [layerCoeffNorm_zero_eq_one, hps0, lp.single_apply, Pi.single_eq_same]; simp
      · have h0_pow : ∀ β : Fin d → ℕ, multiDeg β = N → multiPow (0 : Fin d → ℝ) β = 0 :=
          fun β hβ ↦ by
            obtain ⟨j, hj⟩ : ∃ j, 0 < β j := by
              by_contra! hall
              have : multiDeg β = 0 :=
                Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (Nat.zero_le _)
              omega
            exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj.ne')
        have ha0 : layerCoeffNorm (0 : Fin d → ℝ) N = 0 := by
          rw [layerCoeffNorm_def, Finset.sum_eq_zero fun β hβ ↦ by
            simp [h0_pow β (mem_multiDegFinset_iff.mp hβ)], Real.sqrt_zero]
        simp [ha0, h0_pow α hα]
    · have hvec : layerUnitVec hd r N α =
          (((multiPow r α / (multiFact α : ℝ)) / layerCoeffNorm r N : ℝ) : ℂ) := by
        simp [layerUnitVec, hR0, hα]
      have ha_pos : 0 < layerCoeffNorm r N := layerCoeffNorm_pos hr0
        (lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hr0 j) (Ne.symm hR0)) N
      rw [hvec, ← ofReal_mul, mul_div_cancel₀ _ ha_pos.ne']
  · simp [hα, layerUnitVec_apply_of_ne hd r hα]

private lemma inner_layerUnitVec_left {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (M : ℕ) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    (layerCoeffNorm r M : ℂ) * ⟪layerUnitVec hd r M, x⟫_ℂ =
      ∑ β ∈ multiDegFinset d M, ((multiPow r β / (multiFact β : ℝ) : ℝ) : ℂ) * x β := by
  rw [lp.inner_eq_tsum, ← tsum_mul_left, tsum_eq_sum (s := multiDegFinset d M)]
  · refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hmul := mul_layerUnitVec_apply hd hr0 M β
    simp only [mem_multiDegFinset_iff.mp hβ, ↓reduceIte] at hmul
    have hconj : (layerCoeffNorm r M : ℂ) * conj (layerUnitVec hd r M β) =
        ((multiPow r β / (multiFact β : ℝ) : ℝ) : ℂ) := by
      simpa [map_mul, conj_ofReal] using congrArg conj hmul
    simp only [RCLike.inner_apply]
    calc (layerCoeffNorm r M : ℂ) * (x β * conj (layerUnitVec hd r M β))
        = ((layerCoeffNorm r M : ℂ) * conj (layerUnitVec hd r M β)) * x β := by ring
      _ = ((multiPow r β / (multiFact β : ℝ) : ℝ) : ℂ) * x β := by rw [hconj]
  · intro β hβ; rw [mem_multiDegFinset_iff] at hβ
    rw [layerUnitVec_apply_of_ne hd r hβ, inner_zero_left, mul_zero]

/-- Layer-series formula for `(posGramOp σ r hσ hr0 hr.le x) α`. -/
theorem posGramOp_apply_eq_tsum_layers {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2)
    (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (α : Fin d → ℕ) :
    (posGramOp σ r hσ hr0 hr.le x) α =
      (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) *
        ∑' M : ℕ, ((zetaLogMoment σ (multiDeg α + M) * layerCoeffNorm r M : ℝ) : ℂ) *
          ⟪layerUnitVec hd r M, x⟫_ℂ := by
  let g : (Fin d → ℕ) → ℂ := fun β ↦ (posGramOp σ r hσ hr0 hr.le (lp.single 2 β (x β))) α
  have hsingle : ∀ β : Fin d → ℕ, g β = (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) *
      (((zetaLogMoment σ (multiDeg α + multiDeg β) : ℝ) : ℂ) *
        (((multiPow r β / (multiFact β : ℝ)) : ℝ) : ℂ) * x β) := fun β ↦ by
    have hsmul : lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 β (x β) =
        x β • lp.single 2 β (1 : ℂ) := by ext γ; simp [lp.single_apply, Pi.single_apply]
    dsimp only [g]
    rw [hsmul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, posGramOp_matrix_entry]
    push_cast; ring
  have hmap : HasSum g ((posGramOp σ r hσ hr0 hr.le x) α) :=
    ((lp.hasSum_single ENNReal.ofNat_ne_top x).mapL (posGramOp σ r hσ hr0 hr.le)).mapL
      (lpCoordCLM α)
  have hfib : HasSum (fun M : ℕ ↦ ∑ β ∈ multiDegFinset d M, g β)
      ((posGramOp σ r hσ hr0 hr.le x) α) :=
    (hmap.tsum_fiberwise multiDeg).congr_fun fun M ↦ by
      rw [show multiDeg ⁻¹' {M} = (multiDegFinset d M : Set (Fin d → ℕ)) by
        ext β; simp [mem_multiDegFinset_iff], Finset.tsum_subtype' (f := g)]
  rw [← hfib.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  calc ∑ β ∈ multiDegFinset d M, g β
      = ∑ β ∈ multiDegFinset d M, (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) *
          (((zetaLogMoment σ (multiDeg α + M) : ℝ) : ℂ) *
            (((multiPow r β / (multiFact β : ℝ)) : ℝ) : ℂ) * x β) :=
        Finset.sum_congr rfl fun β hβ ↦ by rw [hsingle β, mem_multiDegFinset_iff.mp hβ]
    _ = (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) *
          (((zetaLogMoment σ (multiDeg α + M) : ℝ) : ℂ) *
            ∑ β ∈ multiDegFinset d M, (((multiPow r β / (multiFact β : ℝ)) : ℝ) : ℂ) * x β) := by
        simp only [← Finset.mul_sum, mul_assoc]
    _ = _ := by rw [← inner_layerUnitVec_left hd hr0 M x]; push_cast; ring

private noncomputable def prodCongrFirstL2 {E E' F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] E') : WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E' × F) where
  toFun p := WithLp.toLp 2 (e p.ofLp.1, p.ofLp.2)
  invFun q := WithLp.toLp 2 (e.symm q.ofLp.1, q.ofLp.2)
  left_inv _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  right_inv _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_add' _ _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  map_smul' _ _ := by apply (WithLp.equiv 2 _).injective; ext <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖e p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2; rw [e.norm_map]

/-- Linear isometry $\Phi : \ell^2(\mathbb{N}_0) \hookrightarrow \ell^2(\mathbb{N}_0^d)$ sending
$c$ to $\sum_{N=0}^\infty c_N \omega_N$. -/
noncomputable def layerIsometry {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  (orthonormal_layerUnitVec hd hr0).orthogonalFamily.linearIsometry

/-- Coordinatewise formula for `layerIsometry`: $(\Phi c)_\alpha = c_{|\alpha|}
(\omega_{|\alpha|})_\alpha$. -/
theorem layerIsometry_apply_coord {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (c : lp (fun _ : ℕ ↦ ℂ) 2) (α : Fin d → ℕ) :
    layerIsometry hd hr0 c α = c (multiDeg α) * layerUnitVec hd r (multiDeg α) α := by
  refine (((orthonormal_layerUnitVec hd hr0).orthogonalFamily.hasSum_linearIsometry c).mapL
    (lpCoordCLM α)).unique ?_
  convert hasSum_ite_eq (multiDeg α) (c (multiDeg α) * layerUnitVec hd r (multiDeg α) α) using 1
  ext N; change (c N • layerUnitVec hd r N) α = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rfl
  · rw [layerUnitVec_apply_of_ne hd r (Ne.symm h), mul_zero]

/-- `layerIsometry` sends the $N$-th standard basis vector of $\ell^2(\mathbb{N}_0)$ to
`layerUnitVec hd r N`. -/
theorem layerIsometry_single {d : ℕ} (hd : 1 ≤ d) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (N : ℕ) :
    layerIsometry hd hr0 (lp.single 2 N 1) = layerUnitVec hd r N := by
  dsimp only [layerIsometry]; rw [OrthogonalFamily.linearIsometry_apply_single]; simp

/-- Unitary equivalence of $A_{\sigma, \boldsymbol{r}}^+$ with
$B_{\sigma, \boldsymbol{r}} \oplus 0$: for $d \ge 1$, there is a closed subspace
$\mathcal{M} \subseteq \ell^2(\mathbb{N}_0^d)$ and a linear isometric equivalence
$U : \ell^2(\mathbb{N}_0^d) \simeq_{\mathbb{C}} \ell^2(\mathbb{N}_0) \oplus_2 \mathcal{M}^\perp$
intertwining `posGramOp` with `(totalDegreeGramOp, 0)`. -/
theorem posGramOp_unitaryEquiv_totalDegreeGramOp {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    ∃ (ℳ : Submodule ℂ (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2))
      (U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ]
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ)),
      IsClosed (ℳ : Set (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)) ∧
      ∀ x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2,
        U (posGramOp σ r hσ hr0 hr.le x) =
          WithLp.toLp 2 (totalDegreeGramOp σ r hσ hr0 hr (U x).ofLp.1, 0) := by
  set Φ := layerIsometry hd hr0
  let ℳ : Submodule ℂ (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) := LinearMap.range Φ.toLinearMap
  have hℳ_closed : IsClosed (ℳ : Set (lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)) :=
    Φ.isometry.isUniformInducing.isComplete_range.isClosed
  let _ : CompleteSpace ℳ := hℳ_closed.completeSpace_coe
  let Φ_equiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] ℳ := Φ.equivRange
  let U : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ) :=
    ℳ.orthogonalDecomposition.trans (prodCongrFirstL2 Φ_equiv.symm)
  have hU_fst_coord : ∀ (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (M : ℕ),
      ((U x).ofLp.1) M = ⟪layerUnitVec hd r M, x⟫_ℂ := fun x M ↦ by
    have hω_mem : layerUnitVec hd r M ∈ ℳ := ⟨lp.single 2 M 1, layerIsometry_single hd hr0 M⟩
    have h1 : ((U x).ofLp.1) M =
        ⟪lp.single 2 M (1 : ℂ), Φ_equiv.symm (ℳ.orthogonalProjectionOnto x)⟫_ℂ := by
      rw [lp.inner_single_left]; simp [U, prodCongrFirstL2, Submodule.orthogonalDecomposition_apply,
        RCLike.inner_apply]
    rw [h1, ← Φ_equiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have hΦM : (Φ_equiv (lp.single 2 M 1) : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) =
        layerUnitVec hd r M := layerIsometry_single hd hr0 M
    change ⟪(Φ_equiv (lp.single 2 M 1) : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2),
      (ℳ.orthogonalProjectionOnto x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)⟫_ℂ = _
    rw [hΦM, Submodule.coe_orthogonalProjectionOnto_apply]
    have hsub' : ⟪layerUnitVec hd r M, x - ℳ.starProjection x⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (K := ℳ) x _ hω_mem)
    rw [inner_sub_right, sub_eq_zero] at hsub'; exact hsub'.symm
  refine ⟨ℳ, U, hℳ_closed, fun x ↦ ?_⟩
  set c := (U x).ofLp.1
  set y := totalDegreeGramOp σ r hσ hr0 hr c
  have hA_eq_Φy : posGramOp σ r hσ hr0 hr.le x = Φ y := by
    ext α
    rw [posGramOp_apply_eq_tsum_layers hd σ r hσ hr0 hr x α, layerIsometry_apply_coord hd hr0 y α]
    set N := multiDeg α
    have hyN : y N = (layerCoeffNorm r N : ℂ) * ∑' M : ℕ,
        ((zetaLogMoment σ (N + M) * layerCoeffNorm r M : ℝ) : ℂ) * c M := by
      rw [show y = totalDegreeGramOp σ r hσ hr0 hr c from rfl, totalDegreeGramOp_apply,
        ← tsum_mul_left]
      exact tsum_congr fun M ↦ by push_cast; ring
    have hmul_ω := mul_layerUnitVec_apply hd hr0 N α
    simp only [show multiDeg α = N from rfl, ↓reduceIte] at hmul_ω
    calc (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) * ∑' M : ℕ,
            ((zetaLogMoment σ (N + M) * layerCoeffNorm r M : ℝ) : ℂ) * ⟪layerUnitVec hd r M, x⟫_ℂ
        = ((layerCoeffNorm r N : ℂ) * layerUnitVec hd r N α) * ∑' M : ℕ,
            ((zetaLogMoment σ (N + M) * layerCoeffNorm r M : ℝ) : ℂ) * c M := by
          rw [hmul_ω]; congr 2; ext M; rw [hU_fst_coord x M]
      _ = y N * layerUnitVec hd r N α := by rw [hyN]; ring
  rw [hA_eq_Φy]
  have hΦy_mem : Φ y ∈ ℳ := ⟨y, rfl⟩
  have hproj_M : ℳ.orthogonalProjectionOnto (Φ y) = Φ_equiv y :=
    Subtype.ext <| (Submodule.coe_orthogonalProjectionOnto_apply _ _).trans <|
      Submodule.starProjection_eq_self_iff.mpr hΦy_mem
  have hproj_perp : ℳᗮ.orthogonalProjectionOnto (Φ y) = 0 := by
    rwa [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  change prodCongrFirstL2 Φ_equiv.symm (ℳ.orthogonalDecomposition (Φ y)) = WithLp.toLp 2 (y, 0)
  rw [Submodule.orthogonalDecomposition_apply, hproj_M, hproj_perp]
  apply (WithLp.equiv 2 _).injective; ext <;> simp [prodCongrFirstL2]

/-- Exact operator-norm reduction for finite-prime composition operators:
$\|C_\varphi\|_{\mathcal{H}^2 \to \mathcal{H}^2}^2 =
\|B_{\sigma, \boldsymbol{r}}\|_{\ell^2 \to \ell^2}$ for every $d \ge 0$ and distinct primes. -/
theorem norm_finitePrimeCompositionOp_sq_eq_norm_totalDegreeGramOp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) :
    ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 =
      ‖totalDegreeGramOp σ r hσ hr0 hr‖ := by
  rw [norm_finitePrimeCompositionOp_eq_norm_coeffOp, ← norm_posCoeffOp_eq, ← norm_posGramOp_eq_sq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniq_zero : ∀ α : Fin 0 → ℕ, α = 0 := fun α ↦ Subsingleton.elim α 0
    have ha_zero : ∀ N : ℕ, 1 ≤ N → layerCoeffNorm r N = 0 := fun N hN ↦ by
      have hempty : multiDegFinset 0 N = ∅ := by
        ext α; simp only [mem_multiDegFinset_iff, Finset.notMem_empty, iff_false]
        rw [huniq_zero α, multiDeg_zero]; omega
      rw [layerCoeffNorm_def, hempty, Finset.sum_empty, Real.sqrt_zero]
    have hA_apply : ∀ x : lp (fun _ : (Fin 0 → ℕ) ↦ ℂ) 2,
        posGramOp σ r hσ hr0 hr.le x = (zetaLogMoment σ 0 : ℂ) • x := fun x ↦ by
      have hx : x = x 0 • lp.single 2 (0 : Fin 0 → ℕ) (1 : ℂ) := by
        ext α; rw [huniq_zero α]; simp [lp.single_apply]
      ext α; rw [huniq_zero α]; conv_lhs => rw [hx, map_smul]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, posGramOp_matrix_entry,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simp [multiDeg_def, multiPow_def, multiFact_def, mul_comm]
    have hB_apply : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, totalDegreeGramOp σ r hσ hr0 hr y =
        ((zetaLogMoment σ 0 : ℂ) * y 0) • lp.single 2 (0 : ℕ) (1 : ℂ) := fun y ↦ by
      ext N; rw [totalDegreeGramOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · rw [tsum_eq_single 0 fun M hM ↦ by
          rw [ha_zero M (Nat.one_le_iff_ne_zero.mpr hM), mul_zero, ofReal_zero, zero_mul]]
        simp [layerCoeffNorm_zero_eq_one, lp.single_apply]
      · have h0 : ∀ M, ((zetaLogMoment σ (N + M) * layerCoeffNorm r N *
            layerCoeffNorm r M : ℝ) : ℂ) * y M = 0 := fun M ↦ by rw [ha_zero N hN]; simp
        simp_rw [h0]; simp [lp.single_apply, Pi.single_eq_of_ne hN.ne']
    have hm0_nn : 0 ≤ zetaLogMoment σ 0 := zetaLogMoment_nonneg σ 0
    have hnormA : ‖posGramOp σ r hσ hr0 hr.le‖ = zetaLogMoment σ 0 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hm0_nn fun x ↦ by
        rw [hA_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hm0_nn]) ?_
      let e0 : lp (fun _ : (Fin 0 → ℕ) ↦ ℂ) 2 := lp.single 2 0 1
      have hle := (posGramOp σ r hσ hr0 hr.le).le_opNorm e0
      rw [hA_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hm0_nn,
        show ‖e0‖ = 1 by simp [e0], mul_one, mul_one] at hle; exact hle
    have hnormB : ‖totalDegreeGramOp σ r hσ hr0 hr‖ = zetaLogMoment σ 0 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hm0_nn fun y ↦ by
        rw [hB_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0_nn,
          lp.norm_single (by norm_num), norm_one, mul_one]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) y 0) hm0_nn) ?_
      let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
      have hle := (totalDegreeGramOp σ r hσ hr0 hr).le_opNorm e0
      rw [hB_apply, show e0 0 = 1 by simp [e0, lp.single_apply], mul_one, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hm0_nn, show ‖e0‖ = 1 by simp [e0],
        mul_one, mul_one] at hle; exact hle
    rw [hnormA, hnormB]
  · obtain ⟨ℳ, U, _, hinter⟩ := posGramOp_unitaryEquiv_totalDegreeGramOp hd σ r hσ hr0 hr
    set A := posGramOp σ r hσ hr0 hr.le
    set B := totalDegreeGramOp σ r hσ hr0 hr
    have hnorm_pair_zero : ∀ w : lp (fun _ : ℕ ↦ ℂ) 2,
        ‖WithLp.toLp 2 (w, (0 : ↥ℳᗮ))‖ = ‖w‖ := fun w ↦ by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (w, (0 : ↥ℳᗮ)))
      change ‖WithLp.toLp 2 (w, (0 : ↥ℳᗮ))‖ ^ 2 = ‖w‖ ^ 2 + ‖(0 : ↥ℳᗮ)‖ ^ 2 at hsq
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) fun x ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound B (norm_nonneg A) fun c ↦ ?_)
    · calc ‖A x‖ = ‖U (A x)‖ := (U.norm_map _).symm
        _ = ‖B (U x).ofLp.1‖ := by rw [hinter x, hnorm_pair_zero]
        _ ≤ ‖B‖ * ‖(U x).ofLp.1‖ := B.le_opNorm _
        _ ≤ ‖B‖ * ‖U x‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
            have hsq := WithLp.prod_norm_sq_eq_of_L2 (U x)
            change ‖U x‖ ^ 2 = ‖(U x).ofLp.1‖ ^ 2 + ‖(U x).ofLp.2‖ ^ 2 at hsq
            linarith [sq_nonneg ‖(U x).ofLp.2‖]
        _ = ‖B‖ * ‖x‖ := by rw [U.norm_map]
    · let z : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ↥ℳᗮ) := WithLp.toLp 2 (c, 0)
      let x := U.symm z
      calc ‖B c‖ = ‖WithLp.toLp 2 (B c, (0 : ↥ℳᗮ))‖ := (hnorm_pair_zero (B c)).symm
        _ = ‖U (A x)‖ := by rw [hinter x, U.apply_symm_apply z]
        _ = ‖A x‖ := U.norm_map _
        _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
        _ = ‖A‖ * ‖c‖ := by rw [LinearIsometryEquiv.norm_map, hnorm_pair_zero]

/-! ### 3. Finite-section matrices, maximum eigenvalues, and monotone lower bounds -/

/-- Truncated logarithmic Dirichlet moment
$m_k^{(M)}(\sigma) = \sum_{n=1}^M n^{-2\sigma} (\log n)^k$. -/
noncomputable def truncZetaLogMoment (σ : ℝ) (M k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) * (Real.log n) ^ k

/-- Unfolding lemma for `truncZetaLogMoment`. -/
theorem truncZetaLogMoment_def (σ : ℝ) (M k : ℕ) :
    truncZetaLogMoment σ M k = ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) * (Real.log n) ^ k := rfl

/-- The $N \times N$ finite-section matrix $B_{\sigma, \boldsymbol{r}}^{(N)}$ ($N \ge 1$) with
entries $m_{p + q}(\sigma) a_p(\boldsymbol{r}) a_q(\boldsymbol{r})$ for $0 \le p, q < N$. -/
noncomputable def finiteSectionMatrix {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ zetaLogMoment σ (p.1 + q.1) * layerCoeffNorm r p.1 * layerCoeffNorm r q.1

/-- Matrix entry formula for `finiteSectionMatrix`. -/
@[simp, grind =]
theorem finiteSectionMatrix_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N : ℕ)
    (p q : Fin N) :
    finiteSectionMatrix σ r N p q =
      zetaLogMoment σ (p.1 + q.1) * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 := rfl

/-- The Dirichlet-truncated $N \times N$ finite-section matrix
$B_{\sigma, \boldsymbol{r}}^{(N, M)}$ with entries
$m_{p + q}^{(M)}(\sigma) a_p(\boldsymbol{r}) a_q(\boldsymbol{r})$ for $0 \le p, q < N$. -/
noncomputable def truncFiniteSectionMatrix {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦
    truncZetaLogMoment σ M (p.1 + q.1) * layerCoeffNorm r p.1 * layerCoeffNorm r q.1

/-- Matrix entry formula for `truncFiniteSectionMatrix`. -/
@[simp, grind =]
theorem truncFiniteSectionMatrix_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ)
    (p q : Fin N) :
    truncFiniteSectionMatrix σ r N M p q =
      truncZetaLogMoment σ M (p.1 + q.1) * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 := rfl

/-- Symmetry (`IsHermitian`) of `finiteSectionMatrix`. -/
theorem isHermitian_finiteSectionMatrix {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N : ℕ) :
    (finiteSectionMatrix σ r N).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, star_trivial, finiteSectionMatrix_apply, add_comm q.1 p.1]
  ring

/-- Symmetry (`IsHermitian`) of `truncFiniteSectionMatrix`. -/
theorem isHermitian_truncFiniteSectionMatrix {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ) :
    (truncFiniteSectionMatrix σ r N M).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, star_trivial, truncFiniteSectionMatrix_apply, add_comm q.1 p.1]
  ring

/-- Dirichlet-series quadratic form identity for `finiteSectionMatrix`. -/
theorem finiteSectionMatrix_quadForm {d : ℕ} {σ : ℝ} (hσ : 1 / 2 < σ)
    (r : Fin d → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    dotProduct x (finiteSectionMatrix σ r N *ᵥ x) =
      ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log (n : ℕ)) ^ p.1) ^ 2 := by
  have hterm_sum : ∀ p q : Fin N,
      Summable (fun n : ℕ+ ↦ x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
        (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1))) := fun p q ↦
    (summable_zetaLogMoment_term hσ (p.1 + q.1)).mul_left _
  have hsum1 : ∀ p : Fin N,
      Summable (fun n : ℕ+ ↦ ∑ q : Fin N,
        x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
          (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1))) :=
    fun p ↦ summable_sum fun q _ ↦ hterm_sum p q
  calc dotProduct x (finiteSectionMatrix σ r N *ᵥ x)
      = ∑ p : Fin N, ∑ q : Fin N,
          (x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1) *
            zetaLogMoment σ (p.1 + q.1) := by
        simp only [dotProduct, mulVec, finiteSectionMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ p : Fin N, ∑ q : Fin N, ∑' n : ℕ+,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1)) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [zetaLogMoment_def, tsum_mul_left]
    _ = ∑ p : Fin N, ∑' n : ℕ+, ∑ q : Fin N,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1)) :=
        Finset.sum_congr rfl fun p _ ↦ (Summable.tsum_finsetSum fun q _ ↦ hterm_sum p q).symm
    _ = ∑' n : ℕ+, ∑ p : Fin N, ∑ q : Fin N,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1)) :=
        (Summable.tsum_finsetSum fun p _ ↦ hsum1 p).symm
    _ = ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * σ) *
          (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log (n : ℕ)) ^ p.1) ^ 2 := by
        refine tsum_congr fun n ↦ ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring

/-- Truncated Dirichlet-sum quadratic form identity for `truncFiniteSectionMatrix`. -/
theorem truncFiniteSectionMatrix_quadForm {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ)
    (x : Fin N → ℝ) :
    dotProduct x (truncFiniteSectionMatrix σ r N M *ᵥ x) =
      ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2 := by
  calc dotProduct x (truncFiniteSectionMatrix σ r N M *ᵥ x)
      = ∑ p : Fin N, ∑ n ∈ Finset.Icc 1 M, ∑ q : Fin N,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            ((n : ℝ) ^ (-2 * σ) * (Real.log n) ^ (p.1 + q.1)) := by
        simp only [dotProduct, mulVec, truncFiniteSectionMatrix_apply, truncZetaLogMoment_def,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ n ∈ Finset.Icc 1 M, ∑ p : Fin N, ∑ q : Fin N,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            ((n : ℝ) ^ (-2 * σ) * (Real.log n) ^ (p.1 + q.1)) := Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) *
          (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring

private lemma posSemidef_finiteSectionMatrix {d : ℕ} {σ : ℝ} (hσ : 1 / 2 < σ)
    (r : Fin d → ℝ) (N : ℕ) : (finiteSectionMatrix σ r N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_finiteSectionMatrix σ r N, fun x ↦ ?_⟩
  rw [star_trivial, finiteSectionMatrix_quadForm hσ]
  exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

private lemma posSemidef_truncFiniteSectionMatrix {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ) :
    (truncFiniteSectionMatrix σ r N M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_truncFiniteSectionMatrix σ r N M, fun x ↦ ?_⟩
  rw [star_trivial, truncFiniteSectionMatrix_quadForm]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- Largest eigenvalue $\lambda_N(\sigma, \boldsymbol{r})$ of the $N \times N$ finite-section matrix
$B_{\sigma, \boldsymbol{r}}^{(N)}$ ($N \ge 1$; equal to $0$ when $N = 0$). -/
noncomputable def finiteSectionMaxEig {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N : ℕ) : ℝ :=
  if hN : 0 < N then
    (isHermitian_finiteSectionMatrix σ r N).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩
  else 0

/-- Unfolding lemma for `finiteSectionMaxEig` when $N \ge 1$. -/
theorem finiteSectionMaxEig_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    finiteSectionMaxEig σ r N =
      (isHermitian_finiteSectionMatrix σ r N).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  have hpos : 0 < N := by omega
  simp [finiteSectionMaxEig, hpos]

/-- When $N = 0$, `finiteSectionMaxEig σ r 0 = 0`. -/
@[simp]
theorem finiteSectionMaxEig_zero {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) :
    finiteSectionMaxEig σ r 0 = 0 := by
  simp [finiteSectionMaxEig]

/-- Largest eigenvalue $\lambda_{N, M}(\sigma, \boldsymbol{r})$ of the $N \times N$
Dirichlet-truncated finite-section matrix $B_{\sigma, \boldsymbol{r}}^{(N, M)}$ ($N \ge 1$; equal
to $0$ when $N = 0$). -/
noncomputable def truncFiniteSectionMaxEig {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (N M : ℕ) : ℝ :=
  if hN : 0 < N then
    (isHermitian_truncFiniteSectionMatrix σ r N M).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hN⟩
  else 0

/-- Unfolding lemma for `truncFiniteSectionMaxEig` when $N \ge 1$. -/
theorem truncFiniteSectionMaxEig_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) :
    truncFiniteSectionMaxEig σ r N M =
      (isHermitian_truncFiniteSectionMatrix σ r N M).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  have hpos : 0 < N := by omega
  simp [truncFiniteSectionMaxEig, hpos]

/-- When $N = 0$, `truncFiniteSectionMaxEig σ r 0 M = 0`. -/
@[simp]
theorem truncFiniteSectionMaxEig_zero {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (M : ℕ) :
    truncFiniteSectionMaxEig σ r 0 M = 0 := by
  simp [truncFiniteSectionMaxEig]

/-- Rayleigh-quotient attainment and upper bound for the top eigenvalue `eigenvalues₀ 0` of a real
symmetric (`IsHermitian`) $N \times N$ matrix with $N \ge 1$. -/
theorem maxEig_hermitian_characterization {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    let lam := hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
    (∃ u : EuclideanSpace ℝ (Fin N), ‖u‖ = 1 ∧ dotProduct u.ofLp (A *ᵥ u.ofLp) = lam) ∧
      ∀ v : EuclideanSpace ℝ (Fin N), dotProduct v.ofLp (A *ᵥ v.ofLp) ≤ lam * ‖v‖ ^ 2 := by
  intro lam
  let idx0 : Fin (Fintype.card (Fin N)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let i₀ : Fin N := eqv idx0
  have hi₀_eig : hA.eigenvalues i₀ = lam := by
    simp [Matrix.IsHermitian.eigenvalues, i₀, eqv, idx0, lam]
  have hmax : ∀ i : Fin N, hA.eigenvalues i ≤ lam := fun i ↦
    hA.eigenvalues₀_antitone (Nat.zero_le _)
  let b := hA.eigenvectorBasis
  refine ⟨⟨b i₀, b.orthonormal.1 i₀, ?_⟩, fun v ↦ ?_⟩
  · have h := hA.eigenvalues_eq i₀
    simp only [star_trivial, RCLike.re_to_real] at h
    linarith [hi₀_eig]
  · have hv_exp : v = ∑ i : Fin N, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hAv : A *ᵥ v.ofLp = ∑ i : Fin N, (⟪b i, v⟫_ℝ * hA.eigenvalues i) • (b i).ofLp := by
      conv_lhs => rw [hv_exp]
      rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
    have hquad : dotProduct v.ofLp (A *ᵥ v.ofLp) =
        ∑ i : Fin N, hA.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
      have h1 : dotProduct v.ofLp (A *ᵥ v.ofLp) = ⟪v, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [h1, hAv, WithLp.toLp_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.toLp_smul, inner_smul_right, WithLp.toLp_ofLp, real_inner_comm v (b i)]
      ring
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin N, ⟪b i, v⟫_ℝ ^ 2 := by
      have hparseval := b.repr.norm_map v
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq] at hparseval
      rw [← hparseval]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [OrthonormalBasis.repr_apply_apply]
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)

/-- Orthogonal coordinate projection $P_N : \ell^2(\mathbb{N}_0) \to \ell^2(\mathbb{N}_0)$ onto
$\mathrm{span}\{e_0, \dots, e_{N-1}\}$ (coordinates $k < N$). -/
noncomputable def coordProjNat (N : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ if k < N then x k else 0, by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        refine memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          ((lp.memℓp x).summable h2)
        split_ifs
        · exact le_rfl
        · simp⟩
      map_add' := fun x y ↦ by
        ext k; change (if k < N then x k + y k else 0) =
          (if k < N then x k else 0) + (if k < N then y k else 0)
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k; change (if k < N then c * x k else 0) = c * (if k < N then x k else 0)
        split_ifs <;> ring }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg x) fun F ↦ ?_
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow h2 x F)
      change ‖if k < N then x k else 0‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x k‖ ^ (2 : ℝ≥0∞).toReal
      split_ifs
      · exact le_rfl
      · simp)

/-- Coordinatewise formula for `coordProjNat`. -/
@[simp, grind =]
theorem coordProjNat_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    coordProjNat N x k = if k < N then x k else 0 := rfl

private lemma compression_quadForm_eq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ)
    (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪x, coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N y))⟫_ℂ =
      ∑ p : Fin N, ∑ q : Fin N,
        (finiteSectionMatrix σ r N p q : ℂ) * conj (x p.1) * y q.1 := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range N)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordProjNat_apply, ite_eq_left p.2, totalDegreeGramOp_apply,
      tsum_eq_sum (s := Finset.range N)]
    · rw [← Fin.sum_univ_eq_sum_range, RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [coordProjNat_apply, ite_eq_left q.2, finiteSectionMatrix_apply]
      ring
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [coordProjNat_apply, ite_eq_right hk, mul_zero]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [coordProjNat_apply, ite_eq_right hk, inner_zero_right]

private lemma isSelfAdjoint_compression_totalDegreeGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    IsSelfAdjoint
      ((coordProjNat N).comp ((totalDegreeGramOp σ r hσ hr0 hr).comp (coordProjNat N))) := by
  set T := (coordProjNat N).comp ((totalDegreeGramOp σ r hσ hr0 hr).comp (coordProjNat N))
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (T y) x]
  change conj ⟪x, coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N y))⟫_ℂ =
    ⟪y, coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N x))⟫_ℂ
  rw [compression_quadForm_eq, compression_quadForm_eq, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsym : finiteSectionMatrix σ r N q p = finiteSectionMatrix σ r N p q := by
    simpa using congrFun (congrFun (isHermitian_finiteSectionMatrix σ r N) p) q
  rw [map_mul, map_mul, conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, hsym]
  ring

/-- The maximum eigenvalue $\lambda_N(\sigma, \boldsymbol{r})$ of $B_{\sigma, \boldsymbol{r}}^{(N)}$
equals the operator norm $\|P_N B_{\sigma, \boldsymbol{r}} P_N\|_{\ell^2 \to \ell^2}$. -/
theorem finiteSectionMaxEig_eq_norm_compression {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    finiteSectionMaxEig σ r N =
      ‖(coordProjNat N).comp ((totalDegreeGramOp σ r hσ hr0 hr).comp (coordProjNat N))‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hP0 : coordProjNat 0 = 0 := by ext x k; simp [coordProjNat_apply]
    simp [finiteSectionMaxEig, hP0]
  have hN : 1 ≤ N := hN_pos
  set T := (coordProjNat N).comp ((totalDegreeGramOp σ r hσ hr0 hr).comp (coordProjNat N))
  set A := finiteSectionMatrix σ r N
  obtain ⟨⟨u, hu_norm, hu_quad⟩, hmax_quad⟩ :=
    maxEig_hermitian_characterization hN (isHermitian_finiteSectionMatrix σ r N)
  have hA_psd := posSemidef_finiteSectionMatrix hσ r N
  set lam := finiteSectionMaxEig σ r N
  have hlam_eq : lam =
      (isHermitian_finiteSectionMatrix σ r N).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ := finiteSectionMaxEig_def σ r hN
  have hu_quad' : dotProduct u.ofLp (A *ᵥ u.ofLp) = lam := hu_quad.trans hlam_eq.symm
  have hmax_quad' : ∀ v : EuclideanSpace ℝ (Fin N),
      dotProduct v.ofLp (A *ᵥ v.ofLp) ≤ lam * ‖v‖ ^ 2 := fun v ↦ by
    rw [hlam_eq]; exact hmax_quad v
  have hlam_nn : 0 ≤ lam := by
    have hnn := hA_psd.re_dotProduct_nonneg u.ofLp
    simp only [star_trivial, RCLike.re_to_real] at hnn
    linarith [hu_quad']
  have hT_symm : T.IsSymmetric :=
    (isSelfAdjoint_compression_totalDegreeGramOp σ r hσ hr0 hr N).isSymmetric
  have hquad_nonneg_le : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      0 ≤ (⟪T x, x⟫_ℂ).re ∧ (⟪T x, x⟫_ℂ).re ≤ lam * ‖x‖ ^ 2 := fun x ↦ by
    have hre_eq : (⟪T x, x⟫_ℂ).re =
        (⟪x, coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N x))⟫_ℂ).re := by
      rw [← inner_conj_symm (T x) x, conj_re]; rfl
    rw [hre_eq, compression_quadForm_eq]
    let vR : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun p ↦ (x p.1).re
    let vI : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun p ↦ (x p.1).im
    have hsplit : (∑ p : Fin N, ∑ q : Fin N,
        (A p q : ℂ) * conj (x p.1) * x q.1).re =
        dotProduct vR.ofLp (A *ᵥ vR.ofLp) + dotProduct vI.ofLp (A *ᵥ vI.ofLp) := by
      rw [re_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [re_sum, mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change ((A p q : ℂ) * conj (x p.1) * x q.1).re =
        (x p.1).re * (A p q * (x q.1).re) + (x p.1).im * (A p q * (x q.1).im)
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hsplit]
    have hnnR := hA_psd.re_dotProduct_nonneg vR.ofLp
    have hnnI := hA_psd.re_dotProduct_nonneg vI.ofLp
    simp only [star_trivial, RCLike.re_to_real] at hnnR hnnI
    refine ⟨add_nonneg hnnR hnnI, ?_⟩
    have hnorm_sum : ‖vR‖ ^ 2 + ‖vI‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      have hfin := lp.sum_rpow_le_norm_rpow h2 x (Finset.range N)
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] at hfin
      refine (le_of_eq ?_).trans hfin
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.rpow_natCast, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change (x p.1).re ^ 2 + (x p.1).im ^ 2 = (x p.1).re * (x p.1).re + (x p.1).im * (x p.1).im
      ring
    calc dotProduct vR.ofLp (A *ᵥ vR.ofLp) + dotProduct vI.ofLp (A *ᵥ vI.ofLp)
        ≤ lam * ‖vR‖ ^ 2 + lam * ‖vI‖ ^ 2 := add_le_add (hmax_quad' vR) (hmax_quad' vI)
      _ = lam * (‖vR‖ ^ 2 + ‖vI‖ ^ 2) := by ring
      _ ≤ lam * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sum hlam_nn
  refine le_antisymm ?_ ?_
  · let xu : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun k ↦ if h : k < N then ((u ⟨k, h⟩ : ℝ) : ℂ) else 0,
        memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
          have hk' : ¬ k < N := by simpa [Finset.mem_range] using hk
          simp [hk']⟩
    have hxu_norm : ‖xu‖ = 1 := by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      have hsq := lp.norm_rpow_eq_tsum h2 xu
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] at hsq
      have htsum : (∑' k : ℕ, ‖xu k‖ ^ ((2 : ℕ) : ℝ)) = 1 := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · rw [← Fin.sum_univ_eq_sum_range]
          have hu_sq : ∑ p : Fin N, (u p) ^ 2 = 1 := by
            rw [← EuclideanSpace.real_norm_sq_eq, hu_norm, one_pow]
          rw [← hu_sq]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Real.rpow_natCast]; simp [xu, p.2, Complex.norm_real, sq_abs]
        · intro k hk
          have hk' : ¬ k < N := by simpa [Finset.mem_range] using hk
          simp [xu, hk']
      have hsq1 : ‖xu‖ ^ 2 = 1 ^ 2 := by rw [hsq, htsum, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1
    have hxu_quad : (⟪xu, T xu⟫_ℂ).re = lam := by
      change (⟪xu, coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N xu))⟫_ℂ).re = lam
      rw [compression_quadForm_eq, ← hu_quad', re_sum]
      simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [xu, p.2, q.2, ↓reduceDIte, conj_ofReal, ← ofReal_mul, ofReal_re]; ring
    calc lam = (⟪xu, T xu⟫_ℂ).re := hxu_quad.symm
      _ ≤ ‖⟪xu, T xu⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖xu‖ * ‖T xu‖ := norm_inner_le_norm _ _
      _ ≤ ‖xu‖ * (‖T‖ * ‖xu‖) := mul_le_mul_of_nonneg_left (T.le_opNorm xu) (norm_nonneg xu)
      _ = ‖T‖ := by rw [hxu_norm, one_mul, mul_one]
  · rw [T.norm_eq_iSup_rayleighQuotient hT_symm]
    refine ciSup_le fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0, hlam_nn]
    · have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      obtain ⟨h1, h2⟩ := hquad_nonneg_le x
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_complex, abs_of_nonneg (div_nonneg h1 hx_pos.le), div_le_iff₀ hx_pos]
      exact h2

/-- Monotone finite-section lower bounds:
$0 \le \lambda_{N, M}(\sigma, \boldsymbol{r}) \le \lambda_N(\sigma, \boldsymbol{r}) \le
\|C_\varphi\|^2$ for every $N, M \in \mathbb{N}_0$. -/
theorem truncFiniteSectionMaxEig_le_finiteSectionMaxEig_le_norm_sq {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N M : ℕ) :
    0 ≤ truncFiniteSectionMaxEig σ r N M ∧
      truncFiniteSectionMaxEig σ r N M ≤ finiteSectionMaxEig σ r N ∧
      finiteSectionMaxEig σ r N ≤
        ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [finiteSectionMaxEig, truncFiniteSectionMaxEig]
  have hN : 1 ≤ N := hN_pos
  have hNM_herm := isHermitian_truncFiniteSectionMatrix σ r N M
  have hNM_psd := posSemidef_truncFiniteSectionMatrix σ r N M
  have hN_herm := isHermitian_finiteSectionMatrix σ r N
  obtain ⟨⟨u, hu_norm, hu_quad⟩, _⟩ := maxEig_hermitian_characterization hN hNM_herm
  obtain ⟨_, hN_max⟩ := maxEig_hermitian_characterization hN hN_herm
  have hu_quad' : dotProduct u.ofLp (truncFiniteSectionMatrix σ r N M *ᵥ u.ofLp) =
      truncFiniteSectionMaxEig σ r N M := hu_quad.trans (truncFiniteSectionMaxEig_def σ r hN M).symm
  have hN_max' : ∀ v : EuclideanSpace ℝ (Fin N),
      dotProduct v.ofLp (finiteSectionMatrix σ r N *ᵥ v.ofLp) ≤
        finiteSectionMaxEig σ r N * ‖v‖ ^ 2 := fun v ↦ by
    rw [finiteSectionMaxEig_def σ r hN]; exact hN_max v
  have h0_le : 0 ≤ truncFiniteSectionMaxEig σ r N M := by
    have hnn := hNM_psd.re_dotProduct_nonneg u.ofLp
    simp only [star_trivial, RCLike.re_to_real] at hnn
    linarith [hu_quad']
  have hdiff_psd : (finiteSectionMatrix σ r N - truncFiniteSectionMatrix σ r N M).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hN_herm.sub hNM_herm, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
      finiteSectionMatrix_quadForm hσ, truncFiniteSectionMatrix_quadForm]
    let g : ℕ+ → ℝ := fun n ↦ ((n : ℕ) : ℝ) ^ (-2 * σ) *
      (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log (n : ℕ)) ^ p.1) ^ 2
    have hg_sum : Summable g := by
      have hexp : g = fun n : ℕ+ ↦ ∑ p : Fin N, ∑ q : Fin N,
          x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
            (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1)) := by
        ext n; dsimp only [g]
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring
      rw [hexp]
      exact summable_sum fun p _ ↦ summable_sum fun q _ ↦
        (summable_zetaLogMoment_term hσ (p.1 + q.1)).mul_left _
    let S : Finset ℕ+ := (Finset.range M).image pnatSuccEquivNat
    have hsum_S : ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2 =
        ∑ n ∈ S, g n := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ pnatSuccEquivNat.injective h)]
      refine Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun k hk ↦ ?_) (fun n hn ↦ ?_)
      · rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · rw [Finset.mem_Icc] at hn
        have hn1 : (n - 1) + 1 = n := by omega
        dsimp only [g]; simp [hn1]
    rw [hsum_S]
    exact hg_sum.sum_le_tsum S fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hNM_le_N : truncFiniteSectionMaxEig σ r N M ≤ finiteSectionMaxEig σ r N := by
    have h1 := hdiff_psd.re_dotProduct_nonneg u.ofLp
    simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub,
      sub_nonneg] at h1
    have h2 := hN_max' u
    rw [hu_norm, one_pow, mul_one] at h2
    linarith [hu_quad']
  have hN_le_op : finiteSectionMaxEig σ r N ≤
      ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 := by
    rw [norm_finitePrimeCompositionOp_sq_eq_norm_totalDegreeGramOp p hp hp_inj σ r hσ hr0 hr,
      finiteSectionMaxEig_eq_norm_compression σ r hσ hr0 hr N]
    have hP_le : ‖coordProjNat N‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    set B := totalDegreeGramOp σ r hσ hr0 hr
    calc ‖(coordProjNat N).comp (B.comp (coordProjNat N))‖
        ≤ ‖coordProjNat N‖ * ‖B.comp (coordProjNat N)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖B‖ * ‖coordProjNat N‖) :=
          mul_le_mul hP_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖B‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le (norm_nonneg B)) zero_le_one
      _ = ‖B‖ := by ring
  exact ⟨h0_le, hNM_le_N, hN_le_op⟩

end Papers.arxiv_2608_26041

