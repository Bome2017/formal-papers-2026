module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_09686.Calibration
public import Papers.arxiv_2609_09686.PlaneExtension

/-!
# Main Counterexample Theorems for Class $\mathcal C$ and BFGS-Type Methods

Formalization of Theorem 1 (`\label{thm:main}`, lines 74–84; proved in Section 5.2, lines
1197–1213), its specializations to the concrete optimization algorithms of Section 2 (the Broyden
positive family $\theta \ge 0$, full-memory BFGS, DFP, limited-memory BFGS of arbitrary memory
$m \ge 1$, and Hestenes–Stiefel conjugate gradient), the trivial coordinate extension to
$\mathbb R^n$ for all $n \ge 2$ (`line 86`), and concrete non-vacuity instantiations at the
standard Wolfe parameters $(c_1, c_2) = (1/10, 9/10)$ from Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`), proved under standard Lean axioms.

## Main declarations

- **Calibrated Lipschitz constant and constructed planar counterexample**:
  `calibratedLipschitzConst`, `counterexampleObj_main_theorem`, `exists_counterexample_classC`.
- **Concrete Class $\mathcal C$ algorithm nonconvergence theorems on $\mathbb R^2$**:
  `UnitLineSearchStep`, `counterexample_broydenPositive`, `counterexample_bfgs`,
  `counterexample_dfp`, `counterexample_lbfgs`, `counterexample_lbfgs_one`,
  `counterexample_hestenesStiefel`.
- **Coordinate extension to $\mathbb R^n$ for every $n \ge 2$ (`line 86`)**:
  `counterexampleObjRn`, `contDiff_counterexampleObjRn`, `bddBelow_range_counterexampleObjRn`,
  `lipschitzWith_gradient_counterexampleObjRn`, `counterexampleObjRn_orbit_step`,
  `counterexample_rn_concrete_methods`, `exists_counterexample_rn`.
- **Intended-domain benchmark instantiations at $(c_1, c_2) = (1/10, 9/10)$**:
  `counterexample_bfgs_standard_params`, `counterexample_lbfgs_standard_params`,
  `counterexample_rn_standard_params`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- `\label{thm:main}` (`lines 74–84`, proof `lines 1197–1213`): `counterexampleObj_main_theorem`,
  `exists_counterexample_classC`, `UnitLineSearchStep`, `counterexample_broydenPositive`,
  `counterexample_bfgs`, `counterexample_dfp`, `counterexample_lbfgs`,
  `counterexample_lbfgs_one`, `counterexample_hestenesStiefel`.
- Extension to $\mathbb R^n$ for $n \ge 2$ (`line 86`): `counterexampleObjRn`,
  `counterexampleObjRn_orbit_step`, `counterexample_rn_concrete_methods`,
  `exists_counterexample_rn`.
- Benchmark instantiation $(c_1, c_2) = (0.1, 0.9)$ (`Section 6, line 1227`):
  `counterexample_bfgs_standard_params`, `counterexample_lbfgs_standard_params`,
  `counterexample_rn_standard_params`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter Matrix Set
open scoped ContDiff NNReal Topology

/-! ### 1. Main Theorem on `ℝ²` -/

/-- Calibrated nonnegative gradient Lipschitz constant `K / δ²` of `counterexampleObj c₁ c₂`. -/
def calibratedLipschitzConst (c₁ c₂ : ℝ) : ℝ≥0 :=
  ⟨globalHessConst / (calibratedDelta c₁ c₂) ^ 2,
    div_nonneg globalHessConst_pos.le (sq_nonneg _)⟩

/-- Definitional unfolding of `calibratedLipschitzConst`. -/
theorem calibratedLipschitzConst_def (c₁ c₂ : ℝ) :
    calibratedLipschitzConst c₁ c₂ =
      ⟨globalHessConst / (calibratedDelta c₁ c₂) ^ 2,
        div_nonneg globalHessConst_pos.le (sq_nonneg _)⟩ := by
  rw [calibratedLipschitzConst]

@[simp]
theorem coe_calibratedLipschitzConst (c₁ c₂ : ℝ) :
    (calibratedLipschitzConst c₁ c₂ : ℝ) = globalHessConst / (calibratedDelta c₁ c₂) ^ 2 := by
  rw [calibratedLipschitzConst_def]
  rfl

/-- Explicit form of the main theorem on the constructed objective `counterexampleObj c₁ c₂` and
initial iterate `orbitPt 0`: for every `0 < c₁ < c₂ < 1`, `counterexampleObj c₁ c₂` is `C^∞` on
`ℝ²`, bounded below, and has `calibratedLipschitzConst c₁ c₂`-Lipschitz gradient, and every
`IsClassCTrajectory` started at `orbitPt 0` visits `orbitPt k` with unit steps `‖x_{k+1} - x_k‖ = 1`
and unit gradients `‖∇f(x_k)‖ = 1` while satisfying strong Wolfe, weak Wolfe, Armijo, and Goldstein
conditions with constants `(c₁, c₂)` at every step `k ≥ 0`. -/
theorem counterexampleObj_main_theorem {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 1) :
    ContDiff ℝ ∞ (counterexampleObj c₁ c₂) ∧
      BddBelow (Set.range (counterexampleObj c₁ c₂)) ∧
      LipschitzWith (calibratedLipschitzConst c₁ c₂) (gradient (counterexampleObj c₁ c₂)) ∧
      ∀ (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
        IsClassCTrajectory (counterexampleObj c₁ c₂) (orbitPt 0) x d α →
          (∀ k : ℕ,
            x k = orbitPt k ∧
            x (k + 1) - x k = stepDir k ∧
            ‖x (k + 1) - x k‖ = 1 ∧
            ‖gradient (counterexampleObj c₁ c₂) (x k)‖ = 1 ∧
            SatisfiesStrongWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (x k) (x (k + 1) - x k) ∧
            SatisfiesWeakWolfeStep (counterexampleObj c₁ c₂) c₁ c₂ (x k) (x (k + 1) - x k) ∧
            SatisfiesArmijoStep (counterexampleObj c₁ c₂) c₁ (x k) (x (k + 1) - x k) ∧
            SatisfiesGoldsteinStep (counterexampleObj c₁ c₂) c₁ c₂ (x k) (x (k + 1) - x k) ∧
            Optimization.SatisfiesStrongWolfe
              (fun t ↦ counterexampleObj c₁ c₂ (x k + t • d k)) c₁ c₂ (α k)) ∧
          ¬ Tendsto (fun k ↦ ‖gradient (counterexampleObj c₁ c₂) (x k)‖) atTop (𝓝 0) := by
  refine ⟨contDiff_counterexampleObj hc₁ hc₂,
    bddBelow_range_counterexampleObj hc₁ hc₁₂ hc₂,
    lipschitzWith_gradient_counterexampleObj hc₁ hc₁₂ hc₂, ?_⟩
  intro x d α htraj
  refine ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨hxk, hdk, hαk, _⟩ := htraj.counterexampleObj_eq_orbitPt hc₁ hc₁₂ hc₂ k
    have hx_succ : x (k + 1) = orbitPt (k + 1) :=
      (htraj.counterexampleObj_eq_orbitPt hc₁ hc₁₂ hc₂ (k + 1)).1
    have hsub : x (k + 1) - x k = stepDir k := by
      rw [hx_succ, hxk, orbitPt_succ, add_sub_cancel_left]
    obtain ⟨hsw, hww, harm, hgold, hnorm, _, hray_sw⟩ :=
      orbit_step_line_search hc₁ hc₁₂ hc₂ k hdk
    rw [hsub, hxk, hαk]
    exact ⟨rfl, rfl, hnorm, norm_gradient_counterexampleObj_orbitPt hc₁ hc₂ k,
      hsw, hww, harm, hgold, hray_sw⟩
  · have hfn : (fun k ↦ ‖gradient (counterexampleObj c₁ c₂) (x k)‖) =
        fun k ↦ ‖gradient (counterexampleObj c₁ c₂) (orbitPt k)‖ :=
      funext fun k ↦ by rw [(htraj.counterexampleObj_eq_orbitPt hc₁ hc₁₂ hc₂ k).1]
    rw [hfn]
    exact (summable_zoutendijk_counterexampleObj hc₁ hc₂).2.2

/-- **Main counterexample theorem**: for every `0 < c₁ < c₂ < 1`, there exist
a smooth function `f ∈ C^∞(ℝ²)`, bounded below with `L`-Lipschitz gradient, and an initial point
`x₀ ∈ ℝ²` such that every Class $\mathcal C$ trajectory started at `x₀` with first-local-minimizer
line search generates unit steps `‖x_{k+1} - x_k‖ = 1` and unit gradients `‖∇f(x_k)‖ = 1` for all
`k ≥ 0`, with every step satisfying the strong Wolfe, weak Wolfe, Armijo, and Goldstein conditions
with constants `(c₁, c₂)`. -/
theorem exists_counterexample_classC {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (L : ℝ≥0),
      ContDiff ℝ ∞ f ∧
      BddBelow (Set.range f) ∧
      LipschitzWith L (gradient f) ∧
      (∃ x d α, IsClassCTrajectory f x₀ x d α) ∧
      ∀ (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
        IsClassCTrajectory f x₀ x d α →
          (∀ k : ℕ,
            ‖x (k + 1) - x k‖ = 1 ∧
            ‖gradient f (x k)‖ = 1 ∧
            SatisfiesStrongWolfeStep f c₁ c₂ (x k) (x (k + 1) - x k) ∧
            SatisfiesWeakWolfeStep f c₁ c₂ (x k) (x (k + 1) - x k) ∧
            SatisfiesArmijoStep f c₁ (x k) (x (k + 1) - x k) ∧
            SatisfiesGoldsteinStep f c₁ c₂ (x k) (x (k + 1) - x k) ∧
            Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • d k)) c₁ c₂ (α k)) ∧
          ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hmain := counterexampleObj_main_theorem hc₁ hc₁₂ hc₂
  have hhs : IsClassCTrajectory (counterexampleObj c₁ c₂) (orbitPt 0)
      (hsIter (counterexampleObj c₁ c₂) (orbitPt 0))
      (hsDir (counterexampleObj c₁ c₂) (orbitPt 0))
      (hsStepSize (counterexampleObj c₁ c₂) (orbitPt 0)) :=
    hs_isClassCTrajectory (gradient_counterexampleObj_orbitPt hc₁ hc₂)
      (isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂)
  refine ⟨counterexampleObj c₁ c₂, orbitPt 0, calibratedLipschitzConst c₁ c₂,
    hmain.1, hmain.2.1, hmain.2.2.1, ⟨_, _, _, hhs⟩, fun x d α htraj ↦ ?_⟩
  obtain ⟨hsteps, hnot⟩ := hmain.2.2.2 x d α htraj
  exact ⟨fun k ↦ (hsteps k).2.2, hnot⟩

/-! ### 2. Concrete Algorithm Counterexamples on `ℝ²` -/

/-- Transparent bundle of the per-step line-search and unit-norm properties at iterate pair
`(xₖ, xₖ₁)`: unit step length `‖xₖ₁ - xₖ‖ = 1`, unit gradient norm `‖∇f(xₖ)‖ = 1`, and
simultaneous satisfaction of strong Wolfe, weak Wolfe, Armijo, and Goldstein conditions with
constants `(c₁, c₂)`. -/
def UnitLineSearchStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (xₖ xₖ₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖xₖ₁ - xₖ‖ = 1 ∧
    ‖gradient f xₖ‖ = 1 ∧
    SatisfiesStrongWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
    SatisfiesWeakWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
    SatisfiesArmijoStep f c₁ xₖ (xₖ₁ - xₖ) ∧
    SatisfiesGoldsteinStep f c₁ c₂ xₖ (xₖ₁ - xₖ)

/-- Definitional unfolding of `UnitLineSearchStep`. -/
theorem unitLineSearchStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (xₖ xₖ₁ : EuclideanSpace ℝ (Fin n)) :
    UnitLineSearchStep f c₁ c₂ xₖ xₖ₁ =
      (‖xₖ₁ - xₖ‖ = 1 ∧
        ‖gradient f xₖ‖ = 1 ∧
        SatisfiesStrongWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesWeakWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesArmijoStep f c₁ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesGoldsteinStep f c₁ c₂ xₖ (xₖ₁ - xₖ)) := by
  rw [UnitLineSearchStep]

@[simp]
theorem unitLineSearchStep_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (xₖ xₖ₁ : EuclideanSpace ℝ (Fin n)) :
    UnitLineSearchStep f c₁ c₂ xₖ xₖ₁ ↔
      ‖xₖ₁ - xₖ‖ = 1 ∧
        ‖gradient f xₖ‖ = 1 ∧
        SatisfiesStrongWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesWeakWolfeStep f c₁ c₂ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesArmijoStep f c₁ xₖ (xₖ₁ - xₖ) ∧
        SatisfiesGoldsteinStep f c₁ c₂ xₖ (xₖ₁ - xₖ) := by
  rw [unitLineSearchStep_def]

private lemma one_inv_orbit_dir (c₁ c₂ : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      -matApply (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
          (gradient (counterexampleObj c₁ c₂) (orbitPt 0)) =
        c • (-gradient (counterexampleObj c₁ c₂) (orbitPt 0)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [inv_one, one_smul]
  apply WithLp.ofLp_injective 2
  simp

/-- Nonconvergence of the Broyden positive family (`0 ≤ θ`) on `counterexampleObj c₁ c₂` from
`(orbitPt 0, B₀)` for any SPD initial matrix `B₀` whose initial quasi-Newton direction aligns
positively with `-∇f(x₀)`. -/
theorem counterexample_broydenPositive {c₁ c₂ θ : ℝ} {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hθ : 0 ≤ θ) (hB₀ : B₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧
      -matApply B₀⁻¹ (gradient (counterexampleObj c₁ c₂) (orbitPt 0)) =
        c • (-gradient (counterexampleObj c₁ c₂) (orbitPt 0))) :
    let f := counterexampleObj c₁ c₂
    let x := broydenIter f θ (orbitPt 0) B₀
    let B := broydenMat f θ (orbitPt 0) B₀
    let d := broydenDir f θ (orbitPt 0) B₀
    let α := broydenStepSize f θ (orbitPt 0) B₀
    IsClassCTrajectory f (orbitPt 0) x d α ∧
      (∀ k : ℕ,
        x k = orbitPt k ∧
        (B k).PosDef ∧
        UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1)) ∧
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • d k)) c₁ c₂ (α k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hd₀' : ∃ c : ℝ, 0 < c ∧ -matApply B₀⁻¹ (orbitGrad 0) = c • stepDir 0 := by
    obtain ⟨c, hc, heq⟩ := hd₀
    rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ 0, orbitGrad_zero_eq_neg_stepDir,
      neg_neg] at heq
    rw [orbitGrad_zero_eq_neg_stepDir]
    exact ⟨c, hc, heq⟩
  have hgrad := gradient_counterexampleObj_orbitPt hc₁ hc₂
  have hmin := isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂
  have htraj := broyden_isClassCTrajectory hθ hB₀ hd₀' hgrad hmin
  have horb := broyden_orbit_trajectory hθ hB₀ hd₀' hgrad hmin
  obtain ⟨hsteps, hnot⟩ := (counterexampleObj_main_theorem hc₁ hc₁₂ hc₂).2.2.2 _ _ _ htraj
  refine ⟨htraj, fun k ↦ ?_, hnot⟩
  obtain ⟨hx, _, hn, hg, hsw, hww, harm, hgold, hray⟩ := hsteps k
  exact ⟨hx, (horb k).2.1, (unitLineSearchStep_iff _ _ _ _ _).mpr ⟨hn, hg, hsw, hww, harm, hgold⟩,
    hray⟩

/-- Nonconvergence of the standard full-memory BFGS method (`B₀ = 1`) under arbitrary strong Wolfe
constants `0 < c₁ < c₂ < 1`. -/
theorem counterexample_bfgs {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let f := counterexampleObj c₁ c₂
    let x := bfgsIter f (orbitPt 0) 1
    let B := bfgsMat f (orbitPt 0) 1
    (∀ k : ℕ,
      x k = orbitPt k ∧
      (B k).PosDef ∧
      UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1))) ∧
    ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have h := counterexample_broydenPositive hc₁ hc₁₂ hc₂ (le_refl (0 : ℝ)) Matrix.PosDef.one
    (one_inv_orbit_dir c₁ c₂)
  dsimp only
  rw [bfgsIter_def, bfgsMat_def]
  refine ⟨fun k ↦ ?_, h.2.2⟩
  obtain ⟨hx, hpd, hunit, _⟩ := h.2.1 k
  exact ⟨hx, hpd, hunit⟩

/-- Nonconvergence of the full-memory DFP method (`B₀ = 1`) under arbitrary strong Wolfe constants
`0 < c₁ < c₂ < 1`. -/
theorem counterexample_dfp {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let f := counterexampleObj c₁ c₂
    let x := dfpIter f (orbitPt 0) 1
    let B := dfpMat f (orbitPt 0) 1
    (∀ k : ℕ,
      x k = orbitPt k ∧
      (B k).PosDef ∧
      UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1))) ∧
    ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have h := counterexample_broydenPositive hc₁ hc₁₂ hc₂ zero_le_one Matrix.PosDef.one
    (one_inv_orbit_dir c₁ c₂)
  dsimp only
  rw [dfpIter_def, dfpMat_def]
  refine ⟨fun k ↦ ?_, h.2.2⟩
  obtain ⟨hx, hpd, hunit, _⟩ := h.2.1 k
  exact ⟨hx, hpd, hunit⟩

/-- Nonconvergence of limited-memory BFGS (L-BFGS) of any memory `m ≥ 1` on `counterexampleObj`
for any SPD background scaling `H₀` aligned with `-∇f(x₀)`. -/
theorem counterexample_lbfgs {c₁ c₂ : ℝ} {m : ℕ} {H₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hm : 1 ≤ m) (hH₀ : H₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧
      -matApply H₀ (gradient (counterexampleObj c₁ c₂) (orbitPt 0)) =
        c • (-gradient (counterexampleObj c₁ c₂) (orbitPt 0))) :
    let f := counterexampleObj c₁ c₂
    let x := lbfgsIter f m (orbitPt 0) H₀
    let d := lbfgsDir f m (orbitPt 0) H₀
    let α := lbfgsStepSize f m (orbitPt 0) H₀
    IsClassCTrajectory f (orbitPt 0) x d α ∧
      (∀ k : ℕ,
        x k = orbitPt k ∧
        (lbfgsHistory f m (orbitPt 0) H₀ k).length ≤ m ∧
        UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1)) ∧
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • d k)) c₁ c₂ (α k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hd₀' : ∃ c : ℝ, 0 < c ∧ -matApply H₀ (orbitGrad 0) = c • stepDir 0 := by
    obtain ⟨c, hc, heq⟩ := hd₀
    rw [gradient_counterexampleObj_orbitPt hc₁ hc₂ 0, orbitGrad_zero_eq_neg_stepDir,
      neg_neg] at heq
    rw [orbitGrad_zero_eq_neg_stepDir]
    exact ⟨c, hc, heq⟩
  have htraj := lbfgs_isClassCTrajectory hm hH₀ hd₀'
    (gradient_counterexampleObj_orbitPt hc₁ hc₂)
    (isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂)
  obtain ⟨hsteps, hnot⟩ := (counterexampleObj_main_theorem hc₁ hc₁₂ hc₂).2.2.2 _ _ _ htraj
  refine ⟨htraj, fun k ↦ ?_, hnot⟩
  obtain ⟨hx, _, hn, hg, hsw, hww, harm, hgold, hray⟩ := hsteps k
  exact ⟨hx, lbfgsHistory_length_le _ _ _ _ k,
    (unitLineSearchStep_iff _ _ _ _ _).mpr ⟨hn, hg, hsw, hww, harm, hgold⟩, hray⟩

/-- Nonconvergence of standard L-BFGS (`H₀ = 1`) of any memory `m ≥ 1` under arbitrary strong Wolfe
constants `0 < c₁ < c₂ < 1`. -/
theorem counterexample_lbfgs_one {c₁ c₂ : ℝ} {m : ℕ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hm : 1 ≤ m) :
    let f := counterexampleObj c₁ c₂
    let x := lbfgsIter f m (orbitPt 0) 1
    let d := lbfgsDir f m (orbitPt 0) 1
    let α := lbfgsStepSize f m (orbitPt 0) 1
    IsClassCTrajectory f (orbitPt 0) x d α ∧
      (∀ k : ℕ,
        x k = orbitPt k ∧
        (lbfgsHistory f m (orbitPt 0) 1 k).length ≤ m ∧
        UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1)) ∧
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • d k)) c₁ c₂ (α k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hd₀ : ∃ c : ℝ, 0 < c ∧
      -matApply (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (gradient (counterexampleObj c₁ c₂) (orbitPt 0)) =
        c • (-gradient (counterexampleObj c₁ c₂) (orbitPt 0)) := by
    simpa [inv_one] using one_inv_orbit_dir c₁ c₂
  exact counterexample_lbfgs hc₁ hc₁₂ hc₂ hm Matrix.PosDef.one hd₀

/-- Nonconvergence of the Hestenes–Stiefel conjugate gradient method under arbitrary strong Wolfe
constants `0 < c₁ < c₂ < 1`. -/
theorem counterexample_hestenesStiefel {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let f := counterexampleObj c₁ c₂
    let x := hsIter f (orbitPt 0)
    let d := hsDir f (orbitPt 0)
    let α := hsStepSize f (orbitPt 0)
    IsClassCTrajectory f (orbitPt 0) x d α ∧
      (∀ k : ℕ,
        x k = orbitPt k ∧
        UnitLineSearchStep f c₁ c₂ (x k) (x (k + 1)) ∧
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • d k)) c₁ c₂ (α k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have htraj := hs_isClassCTrajectory (gradient_counterexampleObj_orbitPt hc₁ hc₂)
    (isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂)
  obtain ⟨hsteps, hnot⟩ := (counterexampleObj_main_theorem hc₁ hc₁₂ hc₂).2.2.2 _ _ _ htraj
  refine ⟨htraj, fun k ↦ ?_, hnot⟩
  obtain ⟨hx, _, hn, hg, hsw, hww, harm, hgold, hray⟩ := hsteps k
  exact ⟨hx, (unitLineSearchStep_iff _ _ _ _ _).mpr ⟨hn, hg, hsw, hww, harm, hgold⟩, hray⟩

/-! ### 3. Extension to `ℝⁿ` for Arbitrary Dimension `n ≥ 2` (`line 86`) -/

/-- Calibrated smooth counterexample objective on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), defined by
`f_n(x₁, ..., x_n) = counterexampleObj c₁ c₂ (x₁, x₂)`. -/
def counterexampleObjRn (n : ℕ) (hn : 2 ≤ n) (c₁ c₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  extendFromPlane n hn (counterexampleObj c₁ c₂)

/-- Definitional unfolding of `counterexampleObjRn`. -/
theorem counterexampleObjRn_def (n : ℕ) (hn : 2 ≤ n) (c₁ c₂ : ℝ) :
    counterexampleObjRn n hn c₁ c₂ = extendFromPlane n hn (counterexampleObj c₁ c₂) := by
  rw [counterexampleObjRn]

@[simp]
theorem counterexampleObjRn_apply (n : ℕ) (hn : 2 ≤ n) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    counterexampleObjRn n hn c₁ c₂ x = counterexampleObj c₁ c₂ (projPlane n hn x) := by
  rw [counterexampleObjRn_def, extendFromPlane_apply]

/-- Smoothness `counterexampleObjRn n hn c₁ c₂ ∈ C^∞(ℝⁿ)` for `0 < c₁` and `c₂ < 1`. -/
theorem contDiff_counterexampleObjRn {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) {m : ℕ∞} :
    ContDiff ℝ m (counterexampleObjRn n hn c₁ c₂) := by
  rw [counterexampleObjRn_def]
  exact contDiff_extendFromPlane hn (contDiff_counterexampleObj hc₁ hc₂)

/-- Global lower boundedness of `counterexampleObjRn n hn c₁ c₂` on `ℝⁿ`. -/
theorem bddBelow_range_counterexampleObjRn {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    BddBelow (Set.range (counterexampleObjRn n hn c₁ c₂)) := by
  rw [counterexampleObjRn_def]
  exact bddBelow_range_extendFromPlane hn (bddBelow_range_counterexampleObj hc₁ hc₁₂ hc₂)

/-- Global Lipschitz continuity of `gradient (counterexampleObjRn n hn c₁ c₂)` on `ℝⁿ`. -/
theorem lipschitzWith_gradient_counterexampleObjRn {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    LipschitzWith (calibratedLipschitzConst c₁ c₂)
      (gradient (counterexampleObjRn n hn c₁ c₂)) := by
  rw [counterexampleObjRn_def]
  exact lipschitzWith_gradient_extendFromPlane hn
    (differentiable_counterexampleObj hc₁ hc₂)
    (lipschitzWith_gradient_counterexampleObj hc₁ hc₁₂ hc₂)

/-- Along the embedded planar orbit `x_k = embedPlane n hn (orbitPt k)` in `ℝⁿ` (`n ≥ 2`), every
step has unit length and unit gradient norm and satisfies the strong Wolfe, weak Wolfe, Armijo, and
Goldstein conditions with constants `(c₁, c₂)`. -/
theorem counterexampleObjRn_orbit_step {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (k : ℕ) :
    let f := counterexampleObjRn n hn c₁ c₂
    let xk := embedPlane n hn (orbitPt k)
    let xk1 := embedPlane n hn (orbitPt (k + 1))
    ‖xk1 - xk‖ = 1 ∧
      ‖gradient f xk‖ = 1 ∧
      SatisfiesStrongWolfeStep f c₁ c₂ xk (xk1 - xk) ∧
      SatisfiesWeakWolfeStep f c₁ c₂ xk (xk1 - xk) ∧
      SatisfiesArmijoStep f c₁ xk (xk1 - xk) ∧
      SatisfiesGoldsteinStep f c₁ c₂ xk (xk1 - xk) := by
  have hdiff := differentiable_counterexampleObj hc₁ hc₂
  have hsub : embedPlane n hn (orbitPt (k + 1)) - embedPlane n hn (orbitPt k) =
      embedPlane n hn (stepDir k) := by
    rw [← map_sub, orbitPt_succ, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsub, norm_embedPlane, norm_stepDir]
  · rw [counterexampleObjRn_def,
      gradient_extendFromPlane hn (by simpa using hdiff (orbitPt k)),
      projPlane_embedPlane, norm_embedPlane, norm_gradient_counterexampleObj_orbitPt hc₁ hc₂ k]
  · rw [counterexampleObjRn_def, hsub,
      satisfiesStrongWolfeStep_extendFromPlane_iff hn (hdiff _) (hdiff _)]
    exact satisfiesStrongWolfeStep_counterexampleObj hc₁ hc₁₂ hc₂ k
  · rw [counterexampleObjRn_def, hsub,
      satisfiesWeakWolfeStep_extendFromPlane_iff hn (hdiff _) (hdiff _)]
    exact satisfiesWeakWolfeStep_counterexampleObj hc₁ hc₁₂ hc₂ k
  · rw [counterexampleObjRn_def, hsub, satisfiesArmijoStep_extendFromPlane_iff hn (hdiff _)]
    exact satisfiesArmijoStep_counterexampleObj hc₁ hc₁₂ hc₂ k
  · rw [counterexampleObjRn_def, hsub, satisfiesGoldsteinStep_extendFromPlane_iff hn (hdiff _)]
    exact satisfiesGoldsteinStep_counterexampleObj hc₁ hc₁₂ hc₂ k

/-- In every dimension `n ≥ 2`, the Broyden positive family (`θ ≥ 0`, including BFGS at `θ = 0` and
DFP at `θ = 1`), L-BFGS (`m ≥ 1`), and Hestenes–Stiefel started at `embedPlane n hn (orbitPt 0)`
with identity matrix `1` on `counterexampleObjRn n hn c₁ c₂` trace the identical embedded
nonstationary orbit `embedPlane n hn (orbitPt k)` as Class $\mathcal C$ trajectories. -/
theorem counterexample_rn_concrete_methods {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    let f := counterexampleObjRn n hn c₁ c₂
    let x₀ := embedPlane n hn (orbitPt 0)
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ k, broydenIter f θ x₀ 1 k = embedPlane n hn (orbitPt k)) ∧
      IsClassCTrajectory f x₀ (broydenIter f θ x₀ 1) (broydenDir f θ x₀ 1)
        (broydenStepSize f θ x₀ 1)) ∧
    (∀ k, bfgsIter f x₀ 1 k = embedPlane n hn (orbitPt k)) ∧
    (∀ k, dfpIter f x₀ 1 k = embedPlane n hn (orbitPt k)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∀ k, lbfgsIter f m x₀ 1 k = embedPlane n hn (orbitPt k)) ∧
      IsClassCTrajectory f x₀ (lbfgsIter f m x₀ 1) (lbfgsDir f m x₀ 1)
        (lbfgsStepSize f m x₀ 1)) ∧
    ((∀ k, hsIter f x₀ k = embedPlane n hn (orbitPt k)) ∧
      IsClassCTrajectory f x₀ (hsIter f x₀) (hsDir f x₀) (hsStepSize f x₀)) := by
  have hdiff := differentiable_counterexampleObj hc₁ hc₂
  have hgrad := gradient_counterexampleObj_orbitPt hc₁ hc₂
  have hmin := isFirstLocalMin_counterexampleObj_stepDir hc₁ hc₁₂ hc₂
  have hbroy : ∀ θ : ℝ, 0 ≤ θ →
      (∀ k, broydenIter (counterexampleObjRn n hn c₁ c₂) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (orbitPt k)) ∧
      IsClassCTrajectory (counterexampleObjRn n hn c₁ c₂) (embedPlane n hn (orbitPt 0))
        (broydenIter (counterexampleObjRn n hn c₁ c₂) θ (embedPlane n hn (orbitPt 0)) 1)
        (broydenDir (counterexampleObjRn n hn c₁ c₂) θ (embedPlane n hn (orbitPt 0)) 1)
        (broydenStepSize (counterexampleObjRn n hn c₁ c₂) θ (embedPlane n hn (orbitPt 0)) 1) := by
    intro θ hθ
    rw [counterexampleObjRn_def]
    have h := broydenIter_extendFromPlane_orbit hn hdiff hθ hgrad hmin
    exact ⟨fun k ↦ (h.1 k).1, h.2⟩
  refine ⟨hbroy, fun k ↦ by rw [bfgsIter_def]; exact (hbroy 0 le_rfl).1 k,
    fun k ↦ by rw [dfpIter_def]; exact (hbroy 1 zero_le_one).1 k, ?_, ?_⟩
  · intro m hm
    rw [counterexampleObjRn_def]
    have horb2 := lbfgs_one_orbit_trajectory hm hgrad hmin
    have hlift : ∀ k,
        lbfgsIter (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
            (embedPlane n hn (orbitPt 0)) 1 k =
          embedPlane n hn (lbfgsIter (counterexampleObj c₁ c₂) m (orbitPt 0) 1 k) ∧
        lbfgsDir (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
            (embedPlane n hn (orbitPt 0)) 1 k =
          embedPlane n hn (lbfgsDir (counterexampleObj c₁ c₂) m (orbitPt 0) 1 k) ∧
        lbfgsStepSize (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
            (embedPlane n hn (orbitPt 0)) 1 k =
          lbfgsStepSize (counterexampleObj c₁ c₂) m (orbitPt 0) 1 k := by
      intro k
      simpa [blockDiag2_one] using lbfgsIter_extendFromPlane hn hdiff m (orbitPt 0) 1 k
    have hC := horb2.2.lift_extendFromPlane hn hdiff
    have hx_eq : lbfgsIter (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
        (embedPlane n hn (orbitPt 0)) 1 =
        fun k ↦ embedPlane n hn (lbfgsIter (counterexampleObj c₁ c₂) m (orbitPt 0) 1 k) :=
      funext fun k ↦ (hlift k).1
    have hd_eq : lbfgsDir (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
        (embedPlane n hn (orbitPt 0)) 1 =
        fun k ↦ embedPlane n hn (lbfgsDir (counterexampleObj c₁ c₂) m (orbitPt 0) 1 k) :=
      funext fun k ↦ (hlift k).2.1
    have hα_eq : lbfgsStepSize (extendFromPlane n hn (counterexampleObj c₁ c₂)) m
        (embedPlane n hn (orbitPt 0)) 1 =
        lbfgsStepSize (counterexampleObj c₁ c₂) m (orbitPt 0) 1 :=
      funext fun k ↦ (hlift k).2.2
    rw [← hx_eq, ← hd_eq, ← hα_eq] at hC
    exact ⟨fun k ↦ by rw [(hlift k).1, horb2.1 k], hC⟩
  · rw [counterexampleObjRn_def]
    have horb2 := hs_orbit_trajectory hgrad hmin
    have hC2 := hs_isClassCTrajectory hgrad hmin
    have hlift := hsIter_extendFromPlane hn hdiff (orbitPt 0)
    have hC := hC2.lift_extendFromPlane hn hdiff
    have hx_eq : hsIter (extendFromPlane n hn (counterexampleObj c₁ c₂))
        (embedPlane n hn (orbitPt 0)) =
        fun k ↦ embedPlane n hn (hsIter (counterexampleObj c₁ c₂) (orbitPt 0) k) :=
      funext fun k ↦ (hlift k).1
    have hd_eq : hsDir (extendFromPlane n hn (counterexampleObj c₁ c₂))
        (embedPlane n hn (orbitPt 0)) =
        fun k ↦ embedPlane n hn (hsDir (counterexampleObj c₁ c₂) (orbitPt 0) k) :=
      funext fun k ↦ (hlift k).2.1
    have hα_eq : hsStepSize (extendFromPlane n hn (counterexampleObj c₁ c₂))
        (embedPlane n hn (orbitPt 0)) =
        hsStepSize (counterexampleObj c₁ c₂) (orbitPt 0) :=
      funext fun k ↦ (hlift k).2.2
    rw [← hx_eq, ← hd_eq, ← hα_eq] at hC
    exact ⟨fun k ↦ by rw [(hlift k).1, (horb2 k).1], hC⟩

/-- Existential counterexample theorem in arbitrary dimension `n ≥ 2` (`line 86`): for every
`n ≥ 2` and `0 < c₁ < c₂ < 1`, there exist `f ∈ C^∞(ℝⁿ)`, bounded below with `L`-Lipschitz
gradient, and `x₀ ∈ ℝⁿ` on which full-memory BFGS, DFP, the Broyden positive family (`θ ≥ 0`),
L-BFGS (`m ≥ 1`), and Hestenes–Stiefel started at `x₀` with `H₀ = I_n` all generate a common
nonstationary trajectory with `‖x_{k+1} - x_k‖ = 1` and `‖∇f(x_k)‖ = 1` satisfying strong Wolfe,
weak Wolfe, Armijo, and Goldstein conditions with constants `(c₁, c₂)` at every step `k ≥ 0`. -/
theorem exists_counterexample_rn {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ≥0)
        (x : ℕ → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ f ∧
      BddBelow (Set.range f) ∧
      LipschitzWith L (gradient f) ∧
      x 0 = x₀ ∧
      (∀ θ : ℝ, 0 ≤ θ → broydenIter f θ x₀ 1 = x) ∧
      bfgsIter f x₀ 1 = x ∧
      dfpIter f x₀ 1 = x ∧
      (∀ m : ℕ, 1 ≤ m → lbfgsIter f m x₀ 1 = x) ∧
      hsIter f x₀ = x ∧
      (∀ k : ℕ,
        ‖x (k + 1) - x k‖ = 1 ∧
        ‖gradient f (x k)‖ = 1 ∧
        SatisfiesStrongWolfeStep f c₁ c₂ (x k) (x (k + 1) - x k) ∧
        SatisfiesWeakWolfeStep f c₁ c₂ (x k) (x (k + 1) - x k) ∧
        SatisfiesArmijoStep f c₁ (x k) (x (k + 1) - x k) ∧
        SatisfiesGoldsteinStep f c₁ c₂ (x k) (x (k + 1) - x k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hm := counterexample_rn_concrete_methods hn hc₁ hc₁₂ hc₂
  refine ⟨counterexampleObjRn n hn c₁ c₂, embedPlane n hn (orbitPt 0),
    calibratedLipschitzConst c₁ c₂, fun k ↦ embedPlane n hn (orbitPt k),
    contDiff_counterexampleObjRn hn hc₁ hc₂,
    bddBelow_range_counterexampleObjRn hn hc₁ hc₁₂ hc₂,
    lipschitzWith_gradient_counterexampleObjRn hn hc₁ hc₁₂ hc₂, rfl,
    fun θ hθ ↦ funext (hm.1 θ hθ).1,
    funext hm.2.1,
    funext hm.2.2.1,
    fun m hm1 ↦ funext (hm.2.2.2.1 m hm1).1,
    funext hm.2.2.2.2.1,
    fun k ↦ counterexampleObjRn_orbit_step hn hc₁ hc₁₂ hc₂ k, ?_⟩
  intro htend
  have h1 : (fun k ↦ ‖gradient (counterexampleObjRn n hn c₁ c₂) (embedPlane n hn (orbitPt k))‖) =
      fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ (counterexampleObjRn_orbit_step hn hc₁ hc₁₂ hc₂ k).2.1
  rw [h1] at htend
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend tendsto_const_nhds
  norm_num at h01

/-! ### 4. Concrete Benchmark Non-Vacuity Checks at `(c₁, c₂) = (1 / 10, 9 / 10)` -/

/-- Concrete instantiation of `counterexample_bfgs` at the standard strong Wolfe constants
`c₁ = 1 / 10`, `c₂ = 9 / 10` (exceeding Dai's `1 / 84` threshold). -/
theorem counterexample_bfgs_standard_params :
    let f := counterexampleObj (1 / 10) (9 / 10)
    let x := bfgsIter f (orbitPt 0) 1
    ContDiff ℝ ∞ f ∧
      BddBelow (Set.range f) ∧
      (∀ k : ℕ,
        ‖x (k + 1) - x k‖ = 1 ∧
        ‖gradient f (x k)‖ = 1 ∧
        SatisfiesStrongWolfeStep f (1 / 10) (9 / 10) (x k) (x (k + 1) - x k) ∧
        SatisfiesGoldsteinStep f (1 / 10) (9 / 10) (x k) (x (k + 1) - x k)) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hc₁ : (0 : ℝ) < 1 / 10 := by norm_num
  have hc₁₂ : (1 / 10 : ℝ) < 9 / 10 := by norm_num
  have hc₂ : (9 / 10 : ℝ) < 1 := by norm_num
  have h := counterexample_bfgs hc₁ hc₁₂ hc₂
  refine ⟨contDiff_counterexampleObj hc₁ hc₂, bddBelow_range_counterexampleObj hc₁ hc₁₂ hc₂,
    fun k ↦ ?_, h.2⟩
  obtain ⟨_, _, hunit⟩ := h.1 k
  rw [unitLineSearchStep_iff] at hunit
  obtain ⟨hn, hg, hsw, _, _, hgold⟩ := hunit
  exact ⟨hn, hg, hsw, hgold⟩

/-- Concrete instantiation of `counterexample_lbfgs_one` at memory `m = 5` and
`(c₁, c₂) = (1/10, 9/10)` matching the numerical benchmark setup of Section 6. -/
theorem counterexample_lbfgs_standard_params :
    let f := counterexampleObj (1 / 10) (9 / 10)
    let x := lbfgsIter f 5 (orbitPt 0) 1
    (∀ k : ℕ,
      x k = orbitPt k ∧
      ‖x (k + 1) - x k‖ = 1 ∧
      ‖gradient f (x k)‖ = 1 ∧
      SatisfiesStrongWolfeStep f (1 / 10) (9 / 10) (x k) (x (k + 1) - x k) ∧
      SatisfiesGoldsteinStep f (1 / 10) (9 / 10) (x k) (x (k + 1) - x k)) ∧
    ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hc₁ : (0 : ℝ) < 1 / 10 := by norm_num
  have hc₁₂ : (1 / 10 : ℝ) < 9 / 10 := by norm_num
  have hc₂ : (9 / 10 : ℝ) < 1 := by norm_num
  have hm : 1 ≤ 5 := by decide
  have h := counterexample_lbfgs_one hc₁ hc₁₂ hc₂ hm
  refine ⟨fun k ↦ ?_, h.2.2⟩
  obtain ⟨hx, _, hunit, _⟩ := h.2.1 k
  rw [unitLineSearchStep_iff] at hunit
  obtain ⟨hn, hg, hsw, _, _, hgold⟩ := hunit
  exact ⟨hx, hn, hg, hsw, hgold⟩

/-- Concrete 3-dimensional instantiation of `exists_counterexample_rn` at `(c₁, c₂) = (1/10, 9/10)`.
-/
theorem counterexample_rn_standard_params :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (L : ℝ≥0),
      ContDiff ℝ ∞ f ∧
      BddBelow (Set.range f) ∧
      LipschitzWith L (gradient f) ∧
      ∀ k : ℕ,
        ‖bfgsIter f x₀ 1 (k + 1) - bfgsIter f x₀ 1 k‖ = 1 ∧
        ‖gradient f (bfgsIter f x₀ 1 k)‖ = 1 ∧
        SatisfiesStrongWolfeStep f (1 / 10) (9 / 10)
          (bfgsIter f x₀ 1 k) (bfgsIter f x₀ 1 (k + 1) - bfgsIter f x₀ 1 k) := by
  have hn : 2 ≤ 3 := by decide
  have hc₁ : (0 : ℝ) < 1 / 10 := by norm_num
  have hc₁₂ : (1 / 10 : ℝ) < 9 / 10 := by norm_num
  have hc₂ : (9 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨f, x₀, L, x, hf, hbdd, hL, _, _, hbfgs, _, _, _, hsteps, _⟩ :=
    exists_counterexample_rn hn hc₁ hc₁₂ hc₂
  refine ⟨f, x₀, L, hf, hbdd, hL, fun k ↦ ?_⟩
  rw [hbfgs]
  obtain ⟨hstep_norm, hgrad_norm, hsw, _, _, _⟩ := hsteps k
  exact ⟨hstep_norm, hgrad_norm, hsw⟩

end

end Papers.arxiv_2609_09686
