module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.EquilibriaAndR0
public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuStability
public import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fréchet-Derivative Jacobian and Disease-Free Local Stability Analysis

Formalizes the exact Fréchet-derivative Jacobian of the controlled fractional monkeypox drift
and the disease-free local asymptotic stability analysis of Section 5.3 under standard Lean axioms:

1. **Exact Jacobian linearization**: defines the $8 \times 8$ Jacobian matrix `jacobianEndemic`
   (accounting for all $1/N_h$ and $1/N_r$ quotient derivatives), proves $C^1$ regularity
   `contDiffAt_controlledDrift` and exact Fréchet differentiability `hasFDerivAt_controlledDrift`
   whenever $N_h \ne 0$ and $N_r \ne 0$, and specializes to `jacobianDFE` at `dfePoint` and
   `jacobianControlledDFE` at `controlledDfePoint`.
2. **Disease-free characteristic polynomials and local stability**: factors the eighth-degree
   characteristic polynomials of `jacobianDFE` and `jacobianControlledDFE`, proves Hurwitz
   stability holds if and only if $R_0 < 1$ and $R_{0,r} < 1$, verifies the fractional sector
   condition $|\arg(\lambda)| > \alpha \pi / 2$ for $\alpha < 1$, and deduces nonlinear
   `IsLocallyAsymptoticallyStableABC` local asymptotic stability at `controlledDfePoint` and
   `dfePoint`.
3. **Counterexamples to the printed disease-free stability criterion**: constructs explicit
   positive-rate witnesses `thm6_sufficiency_counterexample` and `thm6_necessity_counterexample`
   refuting both directions of the printed quadratic criterion
   $(1 - R_0) k_1 k_2 > \alpha_3^\alpha \beta_3^\alpha$.

## Main declarations

- `Papers.«arxiv-2602.13208».jacobianEndemic`,
  `Papers.«arxiv-2602.13208».contDiffAt_controlledDrift`,
  `Papers.«arxiv-2602.13208».hasFDerivAt_controlledDrift`,
  `Papers.«arxiv-2602.13208».fderiv_controlledDrift`:
  exact Fréchet derivative of `controlledDrift`.
- `Papers.«arxiv-2602.13208».jacobianDFE`, `Papers.«arxiv-2602.13208».jacobianControlledDFE`,
  `Papers.«arxiv-2602.13208».charpoly_jacobianDFE`,
  `Papers.«arxiv-2602.13208».charpoly_jacobianControlledDFE`:
  disease-free Jacobians and eighth-degree characteristic polynomial factorizations.
- `Papers.«arxiv-2602.13208».isHurwitzStable_jacobianDFE_iff`,
  `Papers.«arxiv-2602.13208».isHurwitzStable_jacobianControlledDFE_iff`,
  `Papers.«arxiv-2602.13208».controlledDfe_locallyAsymptoticallyStable_of_lt_one`,
  `Papers.«arxiv-2602.13208».dfe_locallyAsymptoticallyStable_of_lt_one`,
  `Papers.«arxiv-2602.13208».unstable_jacobianControlledDFE_of_gt_one`,
  `Papers.«arxiv-2602.13208».unstable_jacobianDFE_of_gt_one`:
  sharp Hurwitz criteria, nonlinear ABC local asymptotic stability, and positive-eigenvalue
  instability branches at the disease-free equilibria.
- `Papers.«arxiv-2602.13208».thm6_sufficiency_counterexample`,
  `Papers.«arxiv-2602.13208».thm6_necessity_counterexample`:
  two-sided counterexamples to the printed disease-free quadratic condition.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 5 (`\label{sec:5}`, lines 1140–1147): fractional eigenvalue sector condition
    $|\arg(\lambda_i)| > \alpha \pi / 2$.
  - Section 5.3 (Theorem 6, lines 1293–1364): disease-free Jacobian $J_{E_0}$, characteristic
    equation, and local asymptotic stability at $E_0$.

## Formalization notes

- Auxiliary sector bound: `abs_arg_gt_of_isHurwitzStable`.

- Section 5.3 (Theorem 6, lines 1293–1364): pairs $u_1(t) \ne 0$ with the uncontrolled $E_0$
  (instead of `controlledDfePoint` with effective reproduction threshold
  $(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0$), treats $-k_4, -k_5$ as eigenvalues of $J_{E_0}$,
  and subtracts $\alpha_3^\alpha \beta_3^\alpha$ from $(1 - R_0) k_1 k_2$ instead of $k_4 k_5$,
  giving the invalid condition $(1 - R_0) k_1 k_2 > \alpha_3^\alpha \beta_3^\alpha$; see
  `thm6_sufficiency_counterexample` and `thm6_necessity_counterexample`.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Polynomial Set
open scoped NNReal Topology

/-! ### Private Algebraic, Block-Matrix, and Calculus Helpers -/

private lemma charpoly_of_bottomLeft_zero {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (h0 : ∀ (i : Fin n) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd n j) = 0) :
    M.charpoly =
      (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)).charpoly *
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)).charpoly := by
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl))
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inr))
        0 (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [h0]
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm M]
  change (M.submatrix finSumFinEquiv finSumFinEquiv).charpoly = _
  rw [hblk, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma charpoly_of_topRight_zero {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (h0 : ∀ (i : Fin m) (j : Fin n), M (Fin.castAdd n i) (Fin.natAdd m j) = 0) :
    M.charpoly =
      (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)).charpoly *
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)).charpoly := by
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)) 0
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inl))
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [h0]
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm M]
  change (M.submatrix finSumFinEquiv finSumFinEquiv).charpoly = _
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_fin_one_eq (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]; simp [Matrix.charmatrix]

private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

private lemma isHurwitzStable_linear_factor {c : ℝ} (hc : 0 < c) :
    ∀ z : ℂ, aeval z (X + C c) = 0 → z.re < 0 := by
  intro z hz
  simp only [map_add, aeval_X, aeval_C] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  simpa using hc

private lemma isLocallyAsymptoticallyStableABC_of_AB {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {xStar : EuclideanSpace ℝ (Fin 8)}
    (h : MeasureTheory.IsLocallyAsymptoticallyStableAB α B F xStar) :
    IsLocallyAsymptoticallyStableABC α B F xStar := by
  have heq : ∀ x₀ x,
      MeasureTheory.IsABVolterraGlobalSolution α B F x₀ x ↔
        IsGlobalABVolterraSolution α B F x₀ x := fun x₀ x ↦ by
    rw [MeasureTheory.isABVolterraGlobalSolution_iff, isGlobalABVolterraSolution_iff]
  rw [MeasureTheory.isLocallyAsymptoticallyStableAB_iff] at h
  rw [isLocallyAsymptoticallyStableABC_iff]
  simpa only [heq] using h

private lemma rpow_half_sq {q : ℝ} (hq : 0 ≤ q) : (q ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-! ### Part 1: Differentiation of `controlledDrift` and Exact Endemic Jacobian -/

/-- Exact Fréchet-derivative Jacobian matrix of `controlledDrift p α u` at an arbitrary state
$x^* \in \mathbb{R}^8$ (accounting for the $1/N_h$ and $1/N_r$ quotient derivatives). -/
noncomputable def jacobianEndemic (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 8) (Fin 8) ℝ :=
  let Nh := totalHuman xStar
  let Nr := totalRodent xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  let φr := p.β3 ^ α * ir xStar / Nr
  let shRatio := sh xStar / Nh
  let srRatio := sr xStar / Nr
  !![-(φh * (1 - shRatio) + p.μh ^ α + u 0), φh * shRatio,
      -p.β2 ^ α * shRatio + φh * shRatio, p.φ ^ α + φh * shRatio,
      φh * shRatio, 0, 0, -p.β1 ^ α * shRatio;
    φh * (1 - shRatio), -(φh * shRatio + k1 p α),
      p.β2 ^ α * shRatio - φh * shRatio, -(φh * shRatio),
      -(φh * shRatio), 0, 0, p.β1 ^ α * shRatio;
    0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
    0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
    u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
    0, 0, 0, 0, 0, -(φr * (1 - srRatio) + p.μr ^ α),
      φr * srRatio, -p.β3 ^ α * srRatio + φr * srRatio;
    0, 0, 0, 0, 0, φr * (1 - srRatio),
      -(φr * srRatio + k4 p α), p.β3 ^ α * srRatio - φr * srRatio;
    0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `jacobianEndemic`. -/
@[simp] theorem jacobianEndemic_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    jacobianEndemic p α u xStar i j =
      (let Nh := totalHuman xStar
      let Nr := totalRodent xStar
      let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
      let φr := p.β3 ^ α * ir xStar / Nr
      let shRatio := sh xStar / Nh
      let srRatio := sr xStar / Nr
      !![-(φh * (1 - shRatio) + p.μh ^ α + u 0), φh * shRatio,
          -p.β2 ^ α * shRatio + φh * shRatio, p.φ ^ α + φh * shRatio,
          φh * shRatio, 0, 0, -p.β1 ^ α * shRatio;
        φh * (1 - shRatio), -(φh * shRatio + k1 p α),
          p.β2 ^ α * shRatio - φh * shRatio, -(φh * shRatio),
          -(φh * shRatio), 0, 0, p.β1 ^ α * shRatio;
        0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
        0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
        u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
        0, 0, 0, 0, 0, -(φr * (1 - srRatio) + p.μr ^ α),
          φr * srRatio, -p.β3 ^ α * srRatio + φr * srRatio;
        0, 0, 0, 0, 0, φr * (1 - srRatio),
          -(φr * srRatio + k4 p α), p.β3 ^ α * srRatio - φr * srRatio;
        0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]) i j := by rfl

private noncomputable def toPiCLM : (Fin 8 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 ↦ ℝ)).symm.toContinuousLinearMap

private noncomputable def driftCoord (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (i : Fin 8) (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  match i with
  | 0 => p.θh ^ α - (p.β1 ^ α * irCLM x + p.β2 ^ α * ihCLM x) * shCLM x / totalHumanCLM x -
      p.μh ^ α * shCLM x + p.φ ^ α * qhCLM x - u 0 * shCLM x
  | 1 => (p.β1 ^ α * irCLM x + p.β2 ^ α * ihCLM x) * shCLM x / totalHumanCLM x -
      k1 p α * ehCLM x
  | 2 => p.α1 ^ α * ehCLM x - k2 p α u * ihCLM x
  | 3 => p.α2 ^ α * ehCLM x - k3 p α * qhCLM x + u 2 * ihCLM x
  | 4 => p.γ ^ α * ihCLM x + p.τ ^ α * qhCLM x - p.μh ^ α * rhCLM x +
      u 0 * shCLM x + u 1 * ihCLM x
  | 5 => p.θr ^ α - p.β3 ^ α * srCLM x * irCLM x / totalRodentCLM x - p.μr ^ α * srCLM x
  | 6 => p.β3 ^ α * srCLM x * irCLM x / totalRodentCLM x - k4 p α * erCLM x
  | 7 => p.α3 ^ α * erCLM x - k5 p α * irCLM x

private lemma comp_toPiCLM (g : Fin 8 → ℝ) :
    sh (toPiCLM g) = g 0 ∧ eh (toPiCLM g) = g 1 ∧ ih (toPiCLM g) = g 2 ∧
      qh (toPiCLM g) = g 3 ∧ rh (toPiCLM g) = g 4 ∧ sr (toPiCLM g) = g 5 ∧
      er (toPiCLM g) = g 6 ∧ ir (toPiCLM g) = g 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [sh_apply] | rw [eh_apply] | rw [ih_apply] | rw [qh_apply] |
      rw [rh_apply] | rw [sr_apply] | rw [er_apply] | rw [ir_apply]) <;> rfl

private lemma controlledDrift_eq_toPiCLM (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    controlledDrift p α u x = toPiCLM (fun i ↦ driftCoord p α u i x) := by
  have hc := comp_toPiCLM (fun i ↦ driftCoord p α u i x)
  apply compartments_ext
  · rw [hc.1, sh_controlledDrift]
    simp only [driftCoord, shCLM_apply, ihCLM_apply, qhCLM_apply, irCLM_apply,
      totalHumanCLM_apply]
  · rw [hc.2.1, eh_controlledDrift]
    simp only [driftCoord, shCLM_apply, ehCLM_apply, ihCLM_apply, irCLM_apply,
      totalHumanCLM_apply, k1_apply]
  · rw [hc.2.2.1, ih_controlledDrift]
    simp only [driftCoord, ehCLM_apply, ihCLM_apply, k2_apply]; ring
  · rw [hc.2.2.2.1, qh_controlledDrift]
    simp only [driftCoord, ehCLM_apply, ihCLM_apply, qhCLM_apply, k3_apply]
  · rw [hc.2.2.2.2.1, rh_controlledDrift]
    simp only [driftCoord, shCLM_apply, ihCLM_apply, qhCLM_apply, rhCLM_apply]
  · rw [hc.2.2.2.2.2.1, sr_controlledDrift]
    simp only [driftCoord, srCLM_apply, irCLM_apply, totalRodentCLM_apply]
  · rw [hc.2.2.2.2.2.2.1, er_controlledDrift]
    simp only [driftCoord, srCLM_apply, erCLM_apply, irCLM_apply, totalRodentCLM_apply, k4_apply]
  · rw [hc.2.2.2.2.2.2.2, ir_controlledDrift]
    simp only [driftCoord, erCLM_apply, irCLM_apply, k5_apply]

/-- Continuous differentiability ($C^1$) of `controlledDrift` at any state where both total
human and total rodent populations are nonzero. -/
theorem contDiffAt_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hNh : totalHuman xStar ≠ 0)
    (hNr : totalRodent xStar ≠ 0) :
    ContDiffAt ℝ 1 (controlledDrift p α u) xStar := by
  rw [show controlledDrift p α u = fun x ↦ toPiCLM (fun i ↦ driftCoord p α u i x) from
    funext (controlledDrift_eq_toPiCLM p α u)]
  have hsh : ContDiffAt ℝ 1 shCLM xStar := (shCLM.contDiff (n := 1)).contDiffAt
  have heh : ContDiffAt ℝ 1 ehCLM xStar := (ehCLM.contDiff (n := 1)).contDiffAt
  have hih : ContDiffAt ℝ 1 ihCLM xStar := (ihCLM.contDiff (n := 1)).contDiffAt
  have hqh : ContDiffAt ℝ 1 qhCLM xStar := (qhCLM.contDiff (n := 1)).contDiffAt
  have hrh : ContDiffAt ℝ 1 rhCLM xStar := (rhCLM.contDiff (n := 1)).contDiffAt
  have hsr : ContDiffAt ℝ 1 srCLM xStar := (srCLM.contDiff (n := 1)).contDiffAt
  have her : ContDiffAt ℝ 1 erCLM xStar := (erCLM.contDiff (n := 1)).contDiffAt
  have hir : ContDiffAt ℝ 1 irCLM xStar := (irCLM.contDiff (n := 1)).contDiffAt
  have hNh_cd : ContDiffAt ℝ 1 totalHumanCLM xStar := (totalHumanCLM.contDiff (n := 1)).contDiffAt
  have hNr_cd : ContDiffAt ℝ 1 totalRodentCLM xStar :=
    (totalRodentCLM.contDiff (n := 1)).contDiffAt
  have hfh : ContDiffAt ℝ 1
      (fun x ↦ (p.β1 ^ α * irCLM x + p.β2 ^ α * ihCLM x) * shCLM x / totalHumanCLM x)
      xStar :=
    (((hir.const_smul (p.β1 ^ α)).add (hih.const_smul (p.β2 ^ α))).mul hsh).div
      hNh_cd (by simpa [totalHumanCLM_apply] using hNh)
  have hfr : ContDiffAt ℝ 1
      (fun x ↦ p.β3 ^ α * srCLM x * irCLM x / totalRodentCLM x) xStar :=
    ((hsr.const_smul (p.β3 ^ α)).mul hir).div hNr_cd
      (by simpa [totalRodentCLM_apply] using hNr)
  refine (toPiCLM.contDiff (n := 1)).contDiffAt.comp xStar (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (((contDiffAt_const.sub hfh).sub (hsh.const_smul (p.μh ^ α))).add
      (hqh.const_smul (p.φ ^ α))).sub (hsh.const_smul (u 0))
  · exact hfh.sub (heh.const_smul (k1 p α))
  · exact (heh.const_smul (p.α1 ^ α)).sub (hih.const_smul (k2 p α u))
  · exact ((heh.const_smul (p.α2 ^ α)).sub (hqh.const_smul (k3 p α))).add (hih.const_smul (u 2))
  · exact ((((hih.const_smul (p.γ ^ α)).add (hqh.const_smul (p.τ ^ α))).sub
      (hrh.const_smul (p.μh ^ α))).add (hsh.const_smul (u 0))).add (hih.const_smul (u 1))
  · exact (contDiffAt_const.sub hfr).sub (hsr.const_smul (p.μr ^ α))
  · exact hfr.sub (her.const_smul (k4 p α))
  · exact (her.const_smul (p.α3 ^ α)).sub (hir.const_smul (k5 p α))

private lemma hasFDerivAt_div_real {f g : EuclideanSpace ℝ (Fin 8) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      (f x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') + (g x)⁻¹ • f')
      x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') x :=
    (hasFDerivAt_inv hg0).comp x hg
  rw [show (fun y ↦ f y / g y) = (f * fun y ↦ (g y)⁻¹) from
    funext fun y ↦ div_eq_mul_inv (f y) (g y)]
  exact hf.mul hinv

/-- Exact Fréchet derivative of `controlledDrift` at any state where `totalHuman xStar ≠ 0` and
`totalRodent xStar ≠ 0`. -/
theorem hasFDerivAt_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hNh : totalHuman xStar ≠ 0)
    (hNr : totalRodent xStar ≠ 0) :
    HasFDerivAt (controlledDrift p α u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianEndemic p α u xStar)) xStar := by
  rw [show controlledDrift p α u = fun x ↦ toPiCLM (fun i ↦ driftCoord p α u i x) from
    funext (controlledDrift_eq_toPiCLM p α u)]
  let Nh := totalHuman xStar
  let Nr := totalRodent xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  let φr := p.β3 ^ α * ir xStar / Nr
  let shRatio := sh xStar / Nh
  let srRatio := sr xStar / Nr
  let dFh : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    φh • shCLM + shRatio • (p.β1 ^ α • irCLM + p.β2 ^ α • ihCLM) -
      (φh * shRatio) • totalHumanCLM
  let dFr : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    (p.β3 ^ α * ir xStar / Nr) • srCLM + (p.β3 ^ α * srRatio) • irCLM -
      (φr * srRatio) • totalRodentCLM
  have hdFh : HasFDerivAt
      (fun x ↦ (p.β1 ^ α * irCLM x + p.β2 ^ α * ihCLM x) * shCLM x / totalHumanCLM x)
      dFh xStar := by
    have hnum : HasFDerivAt
        (fun x ↦ (p.β1 ^ α * irCLM x + p.β2 ^ α * ihCLM x) * shCLM x)
        ((p.β1 ^ α * irCLM xStar + p.β2 ^ α * ihCLM xStar) • shCLM +
          shCLM xStar • (p.β1 ^ α • irCLM + p.β2 ^ α • ihCLM)) xStar :=
      HasFDerivAt.mul ((irCLM.hasFDerivAt.const_mul (p.β1 ^ α)).add
        (ihCLM.hasFDerivAt.const_mul (p.β2 ^ α))) shCLM.hasFDerivAt
    refine (hasFDerivAt_div_real hnum totalHumanCLM.hasFDerivAt
      (by simpa [totalHumanCLM_apply] using hNh)).congr_fderiv ?_
    ext v
    simp only [dFh, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      irCLM_apply, ihCLM_apply, shCLM_apply, totalHumanCLM_apply, Nh, φh, shRatio]
    field_simp [hNh]; ring
  have hdFr : HasFDerivAt
      (fun x ↦ p.β3 ^ α * srCLM x * irCLM x / totalRodentCLM x) dFr xStar := by
    have hnum : HasFDerivAt (fun x ↦ (p.β3 ^ α * srCLM x) * irCLM x)
        ((p.β3 ^ α * srCLM xStar) • irCLM + irCLM xStar • (p.β3 ^ α • srCLM)) xStar :=
      HasFDerivAt.mul (srCLM.hasFDerivAt.const_mul (p.β3 ^ α)) irCLM.hasFDerivAt
    refine (hasFDerivAt_div_real hnum totalRodentCLM.hasFDerivAt
      (by simpa [totalRodentCLM_apply] using hNr)).congr_fderiv ?_
    ext v
    simp only [dFr, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      srCLM_apply, irCLM_apply, totalRodentCLM_apply, Nr, φr, srRatio]
    field_simp [hNr]; ring
  let g' : Fin 8 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := ![
    (0 : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) - dFh - p.μh ^ α • shCLM +
      p.φ ^ α • qhCLM - u 0 • shCLM,
    dFh - k1 p α • ehCLM,
    p.α1 ^ α • ehCLM - k2 p α u • ihCLM,
    p.α2 ^ α • ehCLM - k3 p α • qhCLM + u 2 • ihCLM,
    p.γ ^ α • ihCLM + p.τ ^ α • qhCLM - p.μh ^ α • rhCLM + u 0 • shCLM + u 1 • ihCLM,
    (0 : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) - dFr - p.μr ^ α • srCLM,
    dFr - k4 p α • erCLM,
    p.α3 ^ α • erCLM - k5 p α • irCLM]
  have hpi : HasFDerivAt (fun x ↦ fun i ↦ driftCoord p α u i x)
      (ContinuousLinearMap.pi g') xStar := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasFDerivAt (driftCoord p α u 0) (g' 0) xStar
      exact ((((hasFDerivAt_const (p.θh ^ α) xStar).sub hdFh).sub
        (shCLM.hasFDerivAt.const_mul (p.μh ^ α))).add
        (qhCLM.hasFDerivAt.const_mul (p.φ ^ α))).sub (shCLM.hasFDerivAt.const_mul (u 0))
    · change HasFDerivAt (driftCoord p α u 1) (g' 1) xStar
      exact hdFh.sub (ehCLM.hasFDerivAt.const_mul (k1 p α))
    · change HasFDerivAt (driftCoord p α u 2) (g' 2) xStar
      exact (ehCLM.hasFDerivAt.const_mul (p.α1 ^ α)).sub (ihCLM.hasFDerivAt.const_mul (k2 p α u))
    · change HasFDerivAt (driftCoord p α u 3) (g' 3) xStar
      exact ((ehCLM.hasFDerivAt.const_mul (p.α2 ^ α)).sub
        (qhCLM.hasFDerivAt.const_mul (k3 p α))).add (ihCLM.hasFDerivAt.const_mul (u 2))
    · change HasFDerivAt (driftCoord p α u 4) (g' 4) xStar
      exact ((((ihCLM.hasFDerivAt.const_mul (p.γ ^ α)).add
        (qhCLM.hasFDerivAt.const_mul (p.τ ^ α))).sub
        (rhCLM.hasFDerivAt.const_mul (p.μh ^ α))).add
        (shCLM.hasFDerivAt.const_mul (u 0))).add (ihCLM.hasFDerivAt.const_mul (u 1))
    · change HasFDerivAt (driftCoord p α u 5) (g' 5) xStar
      exact ((hasFDerivAt_const (p.θr ^ α) xStar).sub hdFr).sub
        (srCLM.hasFDerivAt.const_mul (p.μr ^ α))
    · change HasFDerivAt (driftCoord p α u 6) (g' 6) xStar
      exact hdFr.sub (erCLM.hasFDerivAt.const_mul (k4 p α))
    · change HasFDerivAt (driftCoord p α u 7) (g' 7) xStar
      exact (erCLM.hasFDerivAt.const_mul (p.α3 ^ α)).sub (irCLM.hasFDerivAt.const_mul (k5 p α))
  refine (toPiCLM.hasFDerivAt.comp xStar hpi).congr_fderiv ?_
  ext v k
  have hlhs : ((toPiCLM.comp (ContinuousLinearMap.pi g')) v).ofLp k = g' k v := rfl
  rw [hlhs, Matrix.toEuclideanCLM_apply_apply]
  fin_cases k <;>
    simp [g', dFh, dFr, Nh, Nr, φh, φr, shRatio, srRatio, jacobianEndemic_apply,
      Fin.sum_univ_eight, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply, sr_apply,
      er_apply, ir_apply, totalHuman_apply, totalRodent_apply] <;> ring

/-- Fréchet derivative equality `fderiv ℝ (controlledDrift p α u) xStar = toEuclideanCLM ...`. -/
theorem fderiv_controlledDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hNh : totalHuman xStar ≠ 0)
    (hNr : totalRodent xStar ≠ 0) :
    fderiv ℝ (controlledDrift p α u) xStar =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianEndemic p α u xStar) :=
  (hasFDerivAt_controlledDrift p α u hNh hNr).fderiv

/-! ### Part 2: Disease-Free Jacobian, Local Stability, and Counterexamples -/

/-- Jacobian matrix $J_{E_0}$ of the controlled system at the uncontrolled disease-free
equilibrium $E_0$. -/
noncomputable def jacobianDFE (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  !![-(p.μh ^ α + u 0), 0, -p.β2 ^ α, p.φ ^ α, 0, 0, 0, -p.β1 ^ α;
    0, -k1 p α, p.β2 ^ α, 0, 0, 0, 0, p.β1 ^ α;
    0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
    0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
    u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
    0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
    0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
    0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `jacobianDFE`. -/
@[simp] theorem jacobianDFE_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) (i j : Fin 8) :
    jacobianDFE p α u i j =
      (!![-(p.μh ^ α + u 0), 0, -p.β2 ^ α, p.φ ^ α, 0, 0, 0, -p.β1 ^ α;
        0, -k1 p α, p.β2 ^ α, 0, 0, 0, 0, p.β1 ^ α;
        0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
        0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
        u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
        0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
        0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
        0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]) i j := by rfl

/-- Jacobian matrix of `controlledDrift` at `controlledDfePoint`, where
$S_h^0 / N_h^0 = \mu_h^\alpha / (\mu_h^\alpha + u_1)$. -/
noncomputable def jacobianControlledDFE (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let sRatio := p.μh ^ α / (p.μh ^ α + u 0)
  !![-(p.μh ^ α + u 0), 0, -p.β2 ^ α * sRatio, p.φ ^ α, 0, 0, 0, -p.β1 ^ α * sRatio;
    0, -k1 p α, p.β2 ^ α * sRatio, 0, 0, 0, 0, p.β1 ^ α * sRatio;
    0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
    0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
    u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
    0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
    0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
    0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `jacobianControlledDFE`. -/
@[simp] theorem jacobianControlledDFE_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (i j : Fin 8) :
    jacobianControlledDFE p α u i j =
      (let sRatio := p.μh ^ α / (p.μh ^ α + u 0)
      !![-(p.μh ^ α + u 0), 0, -p.β2 ^ α * sRatio, p.φ ^ α, 0, 0, 0, -p.β1 ^ α * sRatio;
        0, -k1 p α, p.β2 ^ α * sRatio, 0, 0, 0, 0, p.β1 ^ α * sRatio;
        0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
        0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
        u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
        0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
        0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
        0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]) i j := by rfl

/-- At $u_1 = 0$, `jacobianControlledDFE` coincides with `jacobianDFE`. -/
theorem jacobianControlledDFE_zero {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : u 0 = 0) :
    jacobianControlledDFE p α u = jacobianDFE p α u := by
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianControlledDFE_apply, jacobianDFE_apply, hu0, div_self hμh]

/-- At `dfePoint`, `jacobianEndemic` specializes to `jacobianDFE`. -/
theorem jacobianEndemic_dfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) :
    jacobianEndemic p α u (dfePoint p α) = jacobianDFE p α u := by
  have hsh : sh (dfePoint p α) / totalHuman (dfePoint p α) = 1 := by
    rw [sh_dfePoint, totalHuman_dfePoint,
      div_self (div_pos (hp.θh_rpow_pos α) (hp.μh_rpow_pos α)).ne']
  have hsr : sr (dfePoint p α) / totalRodent (dfePoint p α) = 1 := by
    rw [sr_dfePoint, totalRodent_dfePoint,
      div_self (div_pos (hp.θr_rpow_pos α) (hp.μr_rpow_pos α)).ne']
  ext i j
  rw [jacobianEndemic_apply, jacobianDFE_apply]
  dsimp only
  rw [ih_dfePoint, ir_dfePoint, hsh, hsr]
  fin_cases i <;> fin_cases j <;> simp

/-- At `controlledDfePoint`, `jacobianEndemic` specializes to `jacobianControlledDFE`. -/
theorem jacobianEndemic_controlledDfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    jacobianEndemic p α u (controlledDfePoint p α u) = jacobianControlledDFE p α u := by
  have hθh : p.θh ^ α ≠ 0 := (hp.θh_rpow_pos α).ne'
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hden : p.μh ^ α + u 0 ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0).ne'
  have hsh : sh (controlledDfePoint p α u) / totalHuman (controlledDfePoint p α u) =
      p.μh ^ α / (p.μh ^ α + u 0) := by
    rw [sh_controlledDfePoint, totalHuman_controlledDfePoint hp α hu0]
    field_simp [hθh, hμh, hden]
  have hsr : sr (controlledDfePoint p α u) / totalRodent (controlledDfePoint p α u) = 1 := by
    rw [sr_controlledDfePoint, totalRodent_controlledDfePoint,
      div_self (div_pos (hp.θr_rpow_pos α) (hp.μr_rpow_pos α)).ne']
  ext i j
  rw [jacobianEndemic_apply, jacobianControlledDFE_apply]
  dsimp only
  rw [ih_controlledDfePoint, ir_controlledDfePoint, hsh, hsr]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact Fréchet derivative of `controlledDrift` at `dfePoint`. -/
theorem hasFDerivAt_controlledDrift_dfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) :
    HasFDerivAt (controlledDrift p α u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianDFE p α u)) (dfePoint p α) := by
  have hNh : totalHuman (dfePoint p α) ≠ 0 := by
    rw [totalHuman_dfePoint]; exact (div_pos (hp.θh_rpow_pos α) (hp.μh_rpow_pos α)).ne'
  have hNr : totalRodent (dfePoint p α) ≠ 0 := by
    rw [totalRodent_dfePoint]; exact (div_pos (hp.θr_rpow_pos α) (hp.μr_rpow_pos α)).ne'
  rw [← jacobianEndemic_dfePoint hp α u]
  exact hasFDerivAt_controlledDrift p α u hNh hNr

/-- Exact Fréchet derivative of `controlledDrift` at `controlledDfePoint`. -/
theorem hasFDerivAt_controlledDrift_controlledDfePoint {p : MonkeypoxRates} (hp : p.IsPositive)
    (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    HasFDerivAt (controlledDrift p α u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianControlledDFE p α u))
      (controlledDfePoint p α u) := by
  have hNh : totalHuman (controlledDfePoint p α u) ≠ 0 := by
    rw [totalHuman_controlledDfePoint hp α hu0]
    exact (div_pos (hp.θh_rpow_pos α) (hp.μh_rpow_pos α)).ne'
  have hNr : totalRodent (controlledDfePoint p α u) ≠ 0 := by
    rw [totalRodent_controlledDfePoint]
    exact (div_pos (hp.θr_rpow_pos α) (hp.μr_rpow_pos α)).ne'
  rw [← jacobianEndemic_controlledDfePoint hp α hu0]
  exact hasFDerivAt_controlledDrift p α u hNh hNr

private lemma charpoly_dfe_shape (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ b₁₂ b₂₁ b₆₇ b₇₆ c₀₂ c₀₃ c₀₇
    c₁₇ c₃₁ c₃₂ c₄₀ c₄₂ c₄₃ c₅₇ : ℝ) :
    (!![d₀, 0, c₀₂, c₀₃, 0, 0, 0, c₀₇;
        0, d₁, b₁₂, 0, 0, 0, 0, c₁₇;
        0, b₂₁, d₂, 0, 0, 0, 0, 0;
        0, c₃₁, c₃₂, d₃, 0, 0, 0, 0;
        c₄₀, 0, c₄₂, c₄₃, d₄, 0, 0, 0;
        0, 0, 0, 0, 0, d₅, 0, c₅₇;
        0, 0, 0, 0, 0, 0, d₆, b₆₇;
        0, 0, 0, 0, 0, 0, b₇₆, d₇] : Matrix (Fin 8) (Fin 8) ℝ).charpoly =
      (X - C d₀) * (X - C d₃) * (X - C d₄) * (X - C d₅) *
        (X ^ 2 - C (d₁ + d₂) * X + C (d₁ * d₂ - b₁₂ * b₂₁)) *
        (X ^ 2 - C (d₆ + d₇) * X + C (d₆ * d₇ - b₆₇ * b₇₆)) := by
  let M : Matrix (Fin (5 + 3)) (Fin (5 + 3)) ℝ :=
    !![d₀, 0, c₀₂, c₀₃, 0, 0, 0, c₀₇;
      0, d₁, b₁₂, 0, 0, 0, 0, c₁₇;
      0, b₂₁, d₂, 0, 0, 0, 0, 0;
      0, c₃₁, c₃₂, d₃, 0, 0, 0, 0;
      c₄₀, 0, c₄₂, c₄₃, d₄, 0, 0, 0;
      0, 0, 0, 0, 0, d₅, 0, c₅₇;
      0, 0, 0, 0, 0, 0, d₆, b₆₇;
      0, 0, 0, 0, 0, 0, b₇₆, d₇]
  change M.charpoly = _
  rw [charpoly_of_bottomLeft_zero M (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
  let H5 : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
    M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  let R3 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
    M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
  change H5.charpoly * R3.charpoly = _
  rw [charpoly_of_topRight_zero H5 (by intro i j; fin_cases i <;> fin_cases j <;> rfl),
    charpoly_of_bottomLeft_zero R3 (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
  let H4 : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ :=
    H5.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  let H1 : Matrix (Fin 1) (Fin 1) ℝ :=
    H5.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
  let R1 : Matrix (Fin 1) (Fin 1) ℝ :=
    R3.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  let R2 : Matrix (Fin 2) (Fin 2) ℝ :=
    R3.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
  change (H4.charpoly * H1.charpoly) * (R1.charpoly * R2.charpoly) = _
  rw [charpoly_of_bottomLeft_zero H4 (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
  let H0 : Matrix (Fin 1) (Fin 1) ℝ :=
    H4.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  let H3 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ :=
    H4.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
  change ((H0.charpoly * H3.charpoly) * H1.charpoly) * (R1.charpoly * R2.charpoly) = _
  rw [charpoly_of_topRight_zero H3 (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
  let H2 : Matrix (Fin 2) (Fin 2) ℝ :=
    H3.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  let Hq : Matrix (Fin 1) (Fin 1) ℝ :=
    H3.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
  change ((H0.charpoly * (H2.charpoly * Hq.charpoly)) * H1.charpoly) *
    (R1.charpoly * R2.charpoly) = _
  rw [charpoly_fin_one_eq H0, charpoly_fin_one_eq Hq, charpoly_fin_one_eq H1,
    charpoly_fin_one_eq R1, charpoly_fin_two_eq H2, charpoly_fin_two_eq R2]
  change (X - C d₀) * ((X ^ 2 - C (d₁ + d₂) * X + C (d₁ * d₂ - b₁₂ * b₂₁)) * (X - C d₃)) *
    (X - C d₄) * ((X - C d₅) * (X ^ 2 - C (d₆ + d₇) * X + C (d₆ * d₇ - b₆₇ * b₇₆))) = _
  ring

/-- Exact eighth-degree characteristic polynomial factorization of `jacobianDFE`. -/
theorem charpoly_jacobianDFE {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    (jacobianDFE p α u).charpoly =
      (X + C (p.μh ^ α + u 0)) * (X + C (k3 p α)) * (X + C (p.μh ^ α)) *
        (X + C (p.μr ^ α)) *
        (X ^ 2 + C (k1 p α + k2 p α u) * X + C (k1 p α * k2 p α u * (1 - R0 p α u))) *
        (X ^ 2 + C (k4 p α + k5 p α) * X + C (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)) := by
  have hk1 : k1 p α ≠ 0 := (k1_pos hp α).ne'
  have hk2 : k2 p α u ≠ 0 := (k2_pos hp α hu1 hu2).ne'
  have hR0 : (-k1 p α) * (-k2 p α u) - p.β2 ^ α * p.α1 ^ α =
      k1 p α * k2 p α u * (1 - R0 p α u) := by
    rw [R0_apply]; field_simp [hk1, hk2]
  change (!![-(p.μh ^ α + u 0), 0, -p.β2 ^ α, p.φ ^ α, 0, 0, 0, -p.β1 ^ α;
    0, -k1 p α, p.β2 ^ α, 0, 0, 0, 0, p.β1 ^ α;
    0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
    0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
    u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
    0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
    0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
    0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]).charpoly = _
  rw [charpoly_dfe_shape, hR0]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- Exact eighth-degree characteristic polynomial factorization of `jacobianControlledDFE`,
scaling $R_0$ by $S_h^0 / N_h^0 = \mu_h^\alpha / (\mu_h^\alpha + u_1)$. -/
theorem charpoly_jacobianControlledDFE {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    (jacobianControlledDFE p α u).charpoly =
      (X + C (p.μh ^ α + u 0)) * (X + C (k3 p α)) * (X + C (p.μh ^ α)) *
        (X + C (p.μr ^ α)) *
        (X ^ 2 + C (k1 p α + k2 p α u) * X +
          C (k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u))) *
        (X ^ 2 + C (k4 p α + k5 p α) * X + C (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)) := by
  have hk1 : k1 p α ≠ 0 := (k1_pos hp α).ne'
  have hk2 : k2 p α u ≠ 0 := (k2_pos hp α hu1 hu2).ne'
  have hden : p.μh ^ α + u 0 ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0).ne'
  have hR0 : (-k1 p α) * (-k2 p α u) - (p.β2 ^ α * (p.μh ^ α / (p.μh ^ α + u 0))) * p.α1 ^ α =
      k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) := by
    rw [R0_apply]; field_simp [hk1, hk2, hden]
  change (let sRatio := p.μh ^ α / (p.μh ^ α + u 0)
    !![-(p.μh ^ α + u 0), 0, -p.β2 ^ α * sRatio, p.φ ^ α, 0, 0, 0, -p.β1 ^ α * sRatio;
      0, -k1 p α, p.β2 ^ α * sRatio, 0, 0, 0, 0, p.β1 ^ α * sRatio;
      0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
      0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
      u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
      0, 0, 0, 0, 0, -p.μr ^ α, 0, -p.β3 ^ α;
      0, 0, 0, 0, 0, 0, -k4 p α, p.β3 ^ α;
      0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]).charpoly = _
  dsimp only
  rw [charpoly_dfe_shape, hR0]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- Every complex eigenvalue of a Hurwitz-stable matrix satisfies the fractional sector condition
$|\arg(z)| > \alpha \pi / 2$ for every $\alpha < 1$. -/
theorem abs_arg_gt_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) {α : ℝ} (hα : α < 1) {z : ℂ}
    (hz : aeval z M.charpoly = 0) :
    α * Real.pi / 2 < |z.arg| :=
  Complex.abs_arg_gt_of_re_neg (Matrix.isHurwitzStable_iff.mp hM z hz) hα

/-- Repaired disease-free stability criterion: for positive rates and $u_1, u_2, u_3 \ge 0$,
`jacobianDFE p α u` is Hurwitz-stable if and only if both $R_0 < 1$ and $R_{0,r} < 1$. -/
theorem isHurwitzStable_jacobianDFE_iff {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    (jacobianDFE p α u).IsHurwitzStable ↔ R0 p α u < 1 ∧ R0Rodent p α < 1 := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hμhu : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0
  have hμh := hp.μh_rpow_pos α; have hμr := hp.μr_rpow_pos α
  rw [Matrix.isHurwitzStable_iff]
  simp only [charpoly_jacobianDFE hp α hu1 hu2, map_mul, map_add, map_pow, aeval_X, aeval_C,
    mul_eq_zero]
  have hq1 := ODE.forall_re_neg_of_quadratic_iff (k1 p α + k2 p α u)
    (k1 p α * k2 p α u * (1 - R0 p α u))
  have hq2 := ODE.forall_re_neg_of_quadratic_iff (k4 p α + k5 p α)
    (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)
  have hR0_iff : 0 < k1 p α * k2 p α u * (1 - R0 p α u) ↔ R0 p α u < 1 := by
    rw [mul_pos_iff_of_pos_left (mul_pos hk1 hk2), sub_pos]
  have hR0r_iff : 0 < k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α ↔ R0Rodent p α < 1 := by
    rw [R0Rodent_apply, div_lt_one (mul_pos hk4 hk5), sub_pos]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : ∀ z : ℂ, z ^ 2 + (k1 p α + k2 p α u : ℝ) * z +
          (k1 p α * k2 p α u * (1 - R0 p α u) : ℝ) = 0 → z.re < 0 := fun z hz ↦
        h z (Or.inl (Or.inr (by simpa [Polynomial.C_eq_algebraMap] using hz)))
      exact hR0_iff.mp ((hq1.mp h1).2)
    · have h2 : ∀ z : ℂ, z ^ 2 + (k4 p α + k5 p α : ℝ) * z +
          (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α : ℝ) = 0 → z.re < 0 := fun z hz ↦
        h z (Or.inr (by simpa [Polynomial.C_eq_algebraMap] using hz))
      exact hR0r_iff.mp ((hq2.mp h2).2)
  · rintro ⟨hR0, hR0r⟩ z hz
    rcases hz with ((((hz1 | hz2) | hz3) | hz4) | hz5) | hz6
    · exact isHurwitzStable_linear_factor hμhu z (by simpa using hz1)
    · exact isHurwitzStable_linear_factor hk3 z (by simpa using hz2)
    · exact isHurwitzStable_linear_factor hμh z (by simpa using hz3)
    · exact isHurwitzStable_linear_factor hμr z (by simpa using hz4)
    · exact (hq1.mpr ⟨add_pos hk1 hk2, hR0_iff.mpr hR0⟩) z
        (by simpa [Polynomial.C_eq_algebraMap] using hz5)
    · exact (hq2.mpr ⟨add_pos hk4 hk5, hR0r_iff.mpr hR0r⟩) z
        (by simpa [Polynomial.C_eq_algebraMap] using hz6)

/-- Sharp disease-free stability criterion for `jacobianControlledDFE`: for positive rates and
$u_1, u_2, u_3 \ge 0$, `jacobianControlledDFE p α u` is Hurwitz-stable if and only if both
$(p.\mu_h^\alpha / (p.\mu_h^\alpha + u_1)) R_0 < 1$ and $R_{0,r} < 1$. -/
theorem isHurwitzStable_jacobianControlledDFE_iff {p : MonkeypoxRates} (hp : p.IsPositive)
    (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    (jacobianControlledDFE p α u).IsHurwitzStable ↔
      (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u < 1 ∧ R0Rodent p α < 1 := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hμhu : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0
  have hμh := hp.μh_rpow_pos α; have hμr := hp.μr_rpow_pos α
  rw [Matrix.isHurwitzStable_iff]
  simp only [charpoly_jacobianControlledDFE hp α hu0 hu1 hu2, map_mul, map_add, map_pow,
    aeval_X, aeval_C, mul_eq_zero]
  have hq1 := ODE.forall_re_neg_of_quadratic_iff (k1 p α + k2 p α u)
    (k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u))
  have hq2 := ODE.forall_re_neg_of_quadratic_iff (k4 p α + k5 p α)
    (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)
  have hR0_iff :
      0 < k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) ↔
        (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u < 1 := by
    rw [mul_pos_iff_of_pos_left (mul_pos hk1 hk2), sub_pos]
  have hR0r_iff : 0 < k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α ↔ R0Rodent p α < 1 := by
    rw [R0Rodent_apply, div_lt_one (mul_pos hk4 hk5), sub_pos]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : ∀ z : ℂ, z ^ 2 + (k1 p α + k2 p α u : ℝ) * z +
          (k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) : ℝ) = 0 →
          z.re < 0 := fun z hz ↦
        h z (Or.inl (Or.inr (by simpa [Polynomial.C_eq_algebraMap] using hz)))
      exact hR0_iff.mp ((hq1.mp h1).2)
    · have h2 : ∀ z : ℂ, z ^ 2 + (k4 p α + k5 p α : ℝ) * z +
          (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α : ℝ) = 0 → z.re < 0 := fun z hz ↦
        h z (Or.inr (by simpa [Polynomial.C_eq_algebraMap] using hz))
      exact hR0r_iff.mp ((hq2.mp h2).2)
  · rintro ⟨hR0eff, hR0r⟩ z hz
    rcases hz with ((((hz1 | hz2) | hz3) | hz4) | hz5) | hz6
    · exact isHurwitzStable_linear_factor hμhu z (by simpa using hz1)
    · exact isHurwitzStable_linear_factor hk3 z (by simpa using hz2)
    · exact isHurwitzStable_linear_factor hμh z (by simpa using hz3)
    · exact isHurwitzStable_linear_factor hμr z (by simpa using hz4)
    · exact (hq1.mpr ⟨add_pos hk1 hk2, hR0_iff.mpr hR0eff⟩) z
        (by simpa [Polynomial.C_eq_algebraMap] using hz5)
    · exact (hq2.mpr ⟨add_pos hk4 hk5, hR0r_iff.mpr hR0r⟩) z
        (by simpa [Polynomial.C_eq_algebraMap] using hz6)

/-- Hurwitz stability of `jacobianControlledDFE` whenever $R_0 < 1$ and $R_{0,r} < 1$. -/
theorem isHurwitzStable_jacobianControlledDFE_of_lt_one {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (hu2 : 0 ≤ u 2) (hR0 : R0 p α u < 1) (hR0r : R0Rodent p α < 1) :
    (jacobianControlledDFE p α u).IsHurwitzStable := by
  have hμhu : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0
  have hratio_le : p.μh ^ α / (p.μh ^ α + u 0) ≤ 1 :=
    (div_le_one hμhu).mpr (le_add_of_nonneg_right hu0)
  have hprod_lt : (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (R0_pos hp α hu1 hu2).le hratio_le) hR0
  exact (isHurwitzStable_jacobianControlledDFE_iff hp α hu0 hu1 hu2).mpr ⟨hprod_lt, hR0r⟩

/-- Nonlinear local asymptotic stability of `controlledDfePoint` for the ABC fractional system
under the sharp threshold $(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 < 1$ and $R_{0,r} < 1$
(with $0 < \alpha < 1$, $B > 0$, $u_1, u_2, u_3 \ge 0$). -/
theorem controlledDfe_locallyAsymptoticallyStable_of_lt_one {p : MonkeypoxRates}
    (hp : p.IsPositive) {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0 : (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u < 1) (hR0r : R0Rodent p α < 1) :
    IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) (controlledDfePoint p α u) := by
  have hNh : totalHuman (controlledDfePoint p α u) ≠ 0 := by
    rw [totalHuman_controlledDfePoint hp α hu0]
    exact (div_pos (hp.θh_rpow_pos α) (hp.μh_rpow_pos α)).ne'
  have hNr : totalRodent (controlledDfePoint p α u) ≠ 0 := by
    rw [totalRodent_controlledDfePoint]
    exact (div_pos (hp.θr_rpow_pos α) (hp.μr_rpow_pos α)).ne'
  exact isLocallyAsymptoticallyStableABC_of_AB
    (((isHurwitzStable_jacobianControlledDFE_iff hp α hu0 hu1 hu2).mpr ⟨hR0, hR0r⟩)
      |>.isLocallyAsymptoticallyStableAB hα0 hα1 hB
        (controlledDrift_controlledDfePoint hp α hu0)
        (contDiffAt_controlledDrift p α u hNh hNr)
        (hasFDerivAt_controlledDrift_controlledDfePoint hp α hu0).fderiv)

/-- Nonlinear local asymptotic stability of `dfePoint` when $u_1 = 0$, $u_2, u_3 \ge 0$,
$R_0 < 1$, and $R_{0,r} < 1$. -/
theorem dfe_locallyAsymptoticallyStable_of_lt_one {p : MonkeypoxRates}
    (hp : p.IsPositive) {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    {u : Fin 3 → ℝ} (hu0 : u 0 = 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0 : R0 p α u < 1) (hR0r : R0Rodent p α < 1) :
    IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) (dfePoint p α) := by
  rw [← controlledDfePoint_zero p α hu0]
  have hratio : p.μh ^ α / (p.μh ^ α + u 0) = 1 := by
    rw [hu0, add_zero, div_self (hp.μh_rpow_pos α).ne']
  exact controlledDfe_locallyAsymptoticallyStable_of_lt_one hp hα0 hα1 hB
    (by simp [hu0]) hu1 hu2 (by simpa only [hratio, one_mul]) hR0r

private lemma exists_pos_root_quadratic (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    ∃ r : ℝ, 0 < r ∧ a * r ^ 2 + b * r + c = 0 := by
  have hΔ : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hΔ_pos : 0 < b ^ 2 - 4 * a * c := lt_of_le_of_lt (sq_nonneg b) hΔ
  let r : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  have hlt : b < Real.sqrt (b ^ 2 - 4 * a * c) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hΔ_pos.le]; exact hΔ)
  refine ⟨r, div_pos (by linarith) (by positivity), ?_⟩
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hΔ_pos.le
  calc a * r ^ 2 + b * r + c
      = (Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
        dsimp only [r]; field_simp [ha.ne']; ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- Instability branch of Theorem 6 for `jacobianControlledDFE`: whenever
$(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 > 1$ or $R_{0,r} > 1$, the Jacobian admits a strictly
positive real eigenvalue $\lambda > 0$ (violating the sector condition $|\arg(\lambda)| > \alpha
\pi / 2$ for every $\alpha > 0$ and failing Hurwitz stability). -/
theorem unstable_jacobianControlledDFE_of_gt_one {p : MonkeypoxRates} (hp : p.IsPositive)
    (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hgt : 1 < (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u ∨ 1 < R0Rodent p α) :
    (∃ lam : ℝ, 0 < lam ∧ aeval (lam : ℂ) (jacobianControlledDFE p α u).charpoly = 0 ∧
        (∀ α' > 0, ¬ (α' * Real.pi / 2 < |(lam : ℂ).arg|))) ∧
      ¬ (jacobianControlledDFE p α u).IsHurwitzStable := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hnot : ¬ (jacobianControlledDFE p α u).IsHurwitzStable := by
    rw [isHurwitzStable_jacobianControlledDFE_iff hp α hu0 hu1 hu2]
    rintro ⟨h1, h2⟩; rcases hgt with h | h <;> linarith
  refine ⟨?_, hnot⟩
  rcases hgt with hR0eff | hR0r
  · have hc_neg : k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hk1 hk2) (sub_neg.mpr hR0eff)
    obtain ⟨lam, hlam_pos, hroot⟩ :=
      exists_pos_root_quadratic (k1 p α + k2 p α u) one_pos hc_neg
    refine ⟨lam, hlam_pos, ?_, fun α' hα' ↦ ?_⟩
    · rw [charpoly_jacobianControlledDFE hp α hu0 hu1 hu2]
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero]
      refine Or.inl (Or.inr ?_)
      have hroot' : lam ^ 2 + (k1 p α + k2 p α u) * lam +
          k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) = 0 := by
        simpa only [one_mul] using hroot
      have hc : (lam : ℂ) ^ 2 + ((k1 p α + k2 p α u : ℝ) : ℂ) * (lam : ℂ) +
          ((k1 p α * k2 p α u * (1 - (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) : ℝ) : ℂ) = 0 := by
        exact_mod_cast hroot'
      simpa [Polynomial.C_eq_algebraMap] using hc
    · rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero, not_lt]; positivity
  · have hc_neg : k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α < 0 := by
      rw [R0Rodent_apply, one_lt_div (mul_pos hk4 hk5)] at hR0r; linarith
    obtain ⟨lam, hlam_pos, hroot⟩ :=
      exists_pos_root_quadratic (k4 p α + k5 p α) one_pos hc_neg
    refine ⟨lam, hlam_pos, ?_, fun α' hα' ↦ ?_⟩
    · rw [charpoly_jacobianControlledDFE hp α hu0 hu1 hu2]
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero]
      refine Or.inr ?_
      have hroot' : lam ^ 2 + (k4 p α + k5 p α) * lam +
          (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α) = 0 := by
        simpa only [one_mul] using hroot
      have hc : (lam : ℂ) ^ 2 + ((k4 p α + k5 p α : ℝ) : ℂ) * (lam : ℂ) +
          ((k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α : ℝ) : ℂ) = 0 := by
        exact_mod_cast hroot'
      simpa [Polynomial.C_eq_algebraMap] using hc
    · rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero, not_lt]; positivity

/-- Instability branch of Theorem 6 for `jacobianDFE`: whenever $R_0 > 1$ or $R_{0,r} > 1$,
`jacobianDFE` admits a strictly positive real eigenvalue $\lambda > 0$ and fails Hurwitz
stability. -/
theorem unstable_jacobianDFE_of_gt_one {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hgt : 1 < R0 p α u ∨ 1 < R0Rodent p α) :
    (∃ lam : ℝ, 0 < lam ∧ aeval (lam : ℂ) (jacobianDFE p α u).charpoly = 0 ∧
        (∀ α' > 0, ¬ (α' * Real.pi / 2 < |(lam : ℂ).arg|))) ∧
      ¬ (jacobianDFE p α u).IsHurwitzStable := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hnot : ¬ (jacobianDFE p α u).IsHurwitzStable := by
    rw [isHurwitzStable_jacobianDFE_iff hp α hu0 hu1 hu2]
    rintro ⟨h1, h2⟩; rcases hgt with h | h <;> linarith
  refine ⟨?_, hnot⟩
  rcases hgt with hR0 | hR0r
  · have hc_neg : k1 p α * k2 p α u * (1 - R0 p α u) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hk1 hk2) (sub_neg.mpr hR0)
    obtain ⟨lam, hlam_pos, hroot⟩ :=
      exists_pos_root_quadratic (k1 p α + k2 p α u) one_pos hc_neg
    refine ⟨lam, hlam_pos, ?_, fun α' hα' ↦ ?_⟩
    · rw [charpoly_jacobianDFE hp α hu1 hu2]
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero]
      refine Or.inl (Or.inr ?_)
      have hroot' : lam ^ 2 + (k1 p α + k2 p α u) * lam +
          k1 p α * k2 p α u * (1 - R0 p α u) = 0 := by
        simpa only [one_mul] using hroot
      have hc : (lam : ℂ) ^ 2 + ((k1 p α + k2 p α u : ℝ) : ℂ) * (lam : ℂ) +
          ((k1 p α * k2 p α u * (1 - R0 p α u) : ℝ) : ℂ) = 0 := by
        exact_mod_cast hroot'
      simpa [Polynomial.C_eq_algebraMap] using hc
    · rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero, not_lt]; positivity
  · have hc_neg : k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α < 0 := by
      rw [R0Rodent_apply, one_lt_div (mul_pos hk4 hk5)] at hR0r; linarith
    obtain ⟨lam, hlam_pos, hroot⟩ :=
      exists_pos_root_quadratic (k4 p α + k5 p α) one_pos hc_neg
    refine ⟨lam, hlam_pos, ?_, fun α' hα' ↦ ?_⟩
    · rw [charpoly_jacobianDFE hp α hu1 hu2]
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero]
      refine Or.inr ?_
      have hroot' : lam ^ 2 + (k4 p α + k5 p α) * lam +
          (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α) = 0 := by
        simpa only [one_mul] using hroot
      have hc : (lam : ℂ) ^ 2 + ((k4 p α + k5 p α : ℝ) : ℂ) * (lam : ℂ) +
          ((k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α : ℝ) : ℂ) = 0 := by
        exact_mod_cast hroot'
      simpa [Polynomial.C_eq_algebraMap] using hc
    · rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero, not_lt]; positivity

/-- Positive-rate witness at $\alpha = 1/2$, $u = 0$ satisfying $R_0 = 1/3 \le 1$ and the paper's
DFE condition $(1 - R_0) k_1 k_2 = 14 > 12 = \alpha_3^\alpha \beta_3^\alpha$, yet having
$R_{0,r} = 2 > 1$ and an unstable positive real eigenvalue $\lambda = 1$. -/
noncomputable def thm6SufficiencyWitnessRates : MonkeypoxRates :=
  { θh := 1, θr := 1, β1 := 1, β2 := 49, β3 := 36,
    α1 := 1, α2 := 25, α3 := 4, φ := 1, τ := 1, γ := 1,
    μh := 1, μr := 1, δh := 1, δr := 1 }

/-- Positivity of `thm6SufficiencyWitnessRates`. -/
theorem thm6SufficiencyWitnessRates_isPositive : thm6SufficiencyWitnessRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; dsimp [thm6SufficiencyWitnessRates]; norm_num

/-- Sufficiency counterexample for the paper's DFE stability condition: at
`thm6SufficiencyWitnessRates` with $\alpha = 1/2$ and $u = 0$, $R_0 \le 1$ and
$(1 - R_0) k_1 k_2 > \alpha_3^\alpha \beta_3^\alpha$ hold, yet $J_{E_0}$ has the strictly
positive real eigenvalue $\lambda = 1$ (violating both $|\arg(\lambda)| > \alpha \pi / 2$ and
Hurwitz stability). -/
theorem thm6_sufficiency_counterexample :
    let p := thm6SufficiencyWitnessRates
    let α : ℝ := 1 / 2
    p.IsPositive ∧
      R0 p α 0 ≤ 1 ∧
      p.α3 ^ α * p.β3 ^ α < (1 - R0 p α 0) * k1 p α * k2 p α 0 ∧
      1 < R0Rodent p α ∧
      aeval (1 : ℂ) (jacobianDFE p α 0).charpoly = 0 ∧
      ¬ ((α * Real.pi / 2) < |(1 : ℂ).arg|) ∧
      ¬ (jacobianDFE p α 0).IsHurwitzStable := by
  dsimp only
  have hp := thm6SufficiencyWitnessRates_isPositive
  have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have h25 : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have h36 : (36 : ℝ) ^ (1 / 2 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have h49 : (49 : ℝ) ^ (1 / 2 : ℝ) = 7 := by
    rw [show (49 : ℝ) = 7 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have hk1 : k1 thm6SufficiencyWitnessRates (1 / 2) = 7 := by
    rw [k1_apply]; dsimp [thm6SufficiencyWitnessRates]; rw [h1, h25]; norm_num
  have hk2 : k2 thm6SufficiencyWitnessRates (1 / 2) 0 = 3 := by
    rw [k2_apply]; dsimp [thm6SufficiencyWitnessRates]; rw [h1]; norm_num
  have hk4 : k4 thm6SufficiencyWitnessRates (1 / 2) = 3 := by
    rw [k4_apply]; dsimp [thm6SufficiencyWitnessRates]; rw [h1, h4]; norm_num
  have hk5 : k5 thm6SufficiencyWitnessRates (1 / 2) = 2 := by
    rw [k5_apply]; dsimp [thm6SufficiencyWitnessRates]; rw [h1]; norm_num
  have hR0 : R0 thm6SufficiencyWitnessRates (1 / 2) 0 = 1 / 3 := by
    rw [R0_apply, hk1, hk2]; dsimp [thm6SufficiencyWitnessRates]; rw [h1, h49]; norm_num
  have hR0r : R0Rodent thm6SufficiencyWitnessRates (1 / 2) = 2 := by
    rw [R0Rodent_apply, hk4, hk5]; dsimp [thm6SufficiencyWitnessRates]; rw [h4, h36]; norm_num
  have hα3β3 : thm6SufficiencyWitnessRates.α3 ^ (1 / 2 : ℝ) *
      thm6SufficiencyWitnessRates.β3 ^ (1 / 2 : ℝ) = 12 := by
    dsimp [thm6SufficiencyWitnessRates]; rw [h4, h36]; norm_num
  have hquad : (1 - R0 thm6SufficiencyWitnessRates (1 / 2) 0) *
      k1 thm6SufficiencyWitnessRates (1 / 2) * k2 thm6SufficiencyWitnessRates (1 / 2) 0 = 14 := by
    rw [hR0, hk1, hk2]; norm_num
  have heig : aeval (1 : ℂ) (jacobianDFE thm6SufficiencyWitnessRates (1 / 2) 0).charpoly = 0 := by
    rw [charpoly_jacobianDFE hp (1 / 2) le_rfl le_rfl, hk4, hk5, hα3β3]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C]
    norm_num
  have harg : ¬ (((1 / 2 : ℝ) * Real.pi / 2) < |(1 : ℂ).arg|) := by
    simp only [Complex.arg_one, abs_zero, not_lt]; positivity
  have hnot_hurwitz : ¬ (jacobianDFE thm6SufficiencyWitnessRates (1 / 2) 0).IsHurwitzStable := by
    rw [isHurwitzStable_jacobianDFE_iff hp (1 / 2) le_rfl le_rfl le_rfl, hR0r]
    rintro ⟨_, h2⟩; linarith
  exact ⟨hp, by linarith, by linarith, by linarith, heig, harg, hnot_hurwitz⟩

/-- Positive-rate witness at $\alpha = 1/2$, $u = 0$ violating the paper's DFE condition
$(1 - R_0) k_1 k_2 = 3 \le 4 = \alpha_3^\alpha \beta_3^\alpha$, yet having $R_0 = 2/3 < 1$
and $R_{0,r} = 2/3 < 1$ so `dfePoint` is locally asymptotically stable for all $B > 0$. -/
noncomputable def thm6NecessityWitnessRates : MonkeypoxRates :=
  { θh := 1, θr := 1, β1 := 1, β2 := 36, β3 := 4,
    α1 := 1, α2 := 1, α3 := 4, φ := 1, τ := 1, γ := 1,
    μh := 1, μr := 1, δh := 1, δr := 1 }

/-- Positivity of `thm6NecessityWitnessRates`. -/
theorem thm6NecessityWitnessRates_isPositive : thm6NecessityWitnessRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; dsimp [thm6NecessityWitnessRates]; norm_num

/-- Necessity counterexample for the paper's DFE stability condition: at
`thm6NecessityWitnessRates` with $\alpha = 1/2$ and $u = 0$, the condition
$(1 - R_0) k_1 k_2 > \alpha_3^\alpha \beta_3^\alpha$ fails ($3 \le 4$), yet `jacobianDFE` is
Hurwitz-stable and `dfePoint` is locally asymptotically stable for every $B > 0$. -/
theorem thm6_necessity_counterexample :
    let p := thm6NecessityWitnessRates
    let α : ℝ := 1 / 2
    p.IsPositive ∧
      0 < (1 - R0 p α 0) * k1 p α * k2 p α 0 ∧
      (1 - R0 p α 0) * k1 p α * k2 p α 0 ≤ p.α3 ^ α * p.β3 ^ α ∧
      (jacobianDFE p α 0).IsHurwitzStable ∧
      ∀ B > 0, IsLocallyAsymptoticallyStableABC α B (controlledDrift p α 0) (dfePoint p α) := by
  dsimp only
  have hp := thm6NecessityWitnessRates_isPositive
  have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have h36 : (36 : ℝ) ^ (1 / 2 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ (2 : ℕ) by norm_num]; exact rpow_half_sq (by norm_num)
  have hk1 : k1 thm6NecessityWitnessRates (1 / 2) = 3 := by
    rw [k1_apply]; dsimp [thm6NecessityWitnessRates]; rw [h1]; norm_num
  have hk2 : k2 thm6NecessityWitnessRates (1 / 2) 0 = 3 := by
    rw [k2_apply]; dsimp [thm6NecessityWitnessRates]; rw [h1]; norm_num
  have hk4 : k4 thm6NecessityWitnessRates (1 / 2) = 3 := by
    rw [k4_apply]; dsimp [thm6NecessityWitnessRates]; rw [h1, h4]; norm_num
  have hk5 : k5 thm6NecessityWitnessRates (1 / 2) = 2 := by
    rw [k5_apply]; dsimp [thm6NecessityWitnessRates]; rw [h1]; norm_num
  have hR0 : R0 thm6NecessityWitnessRates (1 / 2) 0 = 2 / 3 := by
    rw [R0_apply, hk1, hk2]; dsimp [thm6NecessityWitnessRates]; rw [h1, h36]; norm_num
  have hR0r : R0Rodent thm6NecessityWitnessRates (1 / 2) = 2 / 3 := by
    rw [R0Rodent_apply, hk4, hk5]; dsimp [thm6NecessityWitnessRates]; rw [h4]; norm_num
  have hα3β3 : thm6NecessityWitnessRates.α3 ^ (1 / 2 : ℝ) *
      thm6NecessityWitnessRates.β3 ^ (1 / 2 : ℝ) = 4 := by
    dsimp [thm6NecessityWitnessRates]; rw [h4]; norm_num
  have hquad : (1 - R0 thm6NecessityWitnessRates (1 / 2) 0) *
      k1 thm6NecessityWitnessRates (1 / 2) * k2 thm6NecessityWitnessRates (1 / 2) 0 = 3 := by
    rw [hR0, hk1, hk2]; norm_num
  have hhurw : (jacobianDFE thm6NecessityWitnessRates (1 / 2) 0).IsHurwitzStable :=
    (isHurwitzStable_jacobianDFE_iff hp (1 / 2) le_rfl le_rfl le_rfl).mpr
      ⟨by linarith, by linarith⟩
  refine ⟨hp, by linarith, by linarith, hhurw, fun B hB ↦ ?_⟩
  exact dfe_locallyAsymptoticallyStable_of_lt_one hp (by norm_num) (by norm_num) hB
    rfl le_rfl le_rfl (by linarith) (by linarith)

/-- Any equilibrium $F(x^*) = 0$ defines a constant global classical $C^1$ ABC solution
`IsGlobalABCSolution` on $[0, \infty)$. -/
theorem isGlobalABCSolution_const_of_eq_zero {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)} {xStar : EuclideanSpace ℝ (Fin 8)}
    (hF : F xStar = 0) :
    IsGlobalABCSolution α B F (fun _ ↦ xStar) := by
  rw [isGlobalABCSolution_iff]
  refine ⟨continuousOn_const, fun _ _ ↦ differentiableAt_const xStar, ?_, ?_⟩
  · simpa only [show deriv (fun _ : ℝ ↦ xStar) = fun _ ↦ 0 from funext fun s ↦ deriv_const s xStar]
      using continuousOn_const
  · intro t _; simp [hF]

/-- Every controlled disease-free equilibrium `controlledDfePoint` induces a global classical $C^1$
ABC solution `IsGlobalABCSolution` (and hence a global AB Volterra solution via
`IsGlobalABCSolution.toABVolterra`). -/
theorem isGlobalABCSolution_controlledDfePoint {p : MonkeypoxRates} (hp : p.IsPositive)
    {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    IsGlobalABCSolution α B (controlledDrift p α u) (fun _ ↦ controlledDfePoint p α u) ∧
      IsGlobalABVolterraSolution α B (controlledDrift p α u) (controlledDfePoint p α u)
        (fun _ ↦ controlledDfePoint p α u) := by
  have hsol : IsGlobalABCSolution α B (controlledDrift p α u) (fun _ ↦ controlledDfePoint p α u) :=
    isGlobalABCSolution_const_of_eq_zero (controlledDrift_controlledDfePoint hp α hu0)
  exact ⟨hsol, hsol.toABVolterra hα0 hα1 hB⟩

/-- Non-existence of global classical $C^1$ `IsGlobalABCSolution` trajectories starting at any
non-equilibrium point $F(x_0) \ne 0$ (showing why local asymptotic stability in Section 2 is
formulated via global AB Volterra solutions `IsGlobalABVolterraSolution`). -/
theorem not_exists_isGlobalABCSolution_of_apply_ne_zero {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)} {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hF : F x₀ ≠ 0) :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 8), IsGlobalABCSolution α B F x ∧ x 0 = x₀ := by
  rintro ⟨x, hx, hx0⟩
  rw [isGlobalABCSolution_iff] at hx
  have h0 := hx.2.2.2 0 le_rfl
  rw [MeasureTheory.abcDeriv_same, hx0] at h0
  exact hF h0.symm

end Papers.arxiv_2602_13208
