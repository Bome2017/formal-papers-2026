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

public import Papers.arxiv_2609_09686.ClassCMethods
public import Papers.arxiv_2609_09686.Orbit

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Concrete Class $\mathcal C$ Trajectories Along the Discrete Orbit

Formalization of the concrete iterative optimization recurrences equipped with the
first-local-minimizer line search (the Broyden positive family $\theta \ge 0$ including BFGS at
$\theta = 0$ and DFP at $\theta = 1$, limited-memory BFGS of arbitrary memory $m \ge 1$, and
Hestenes–Stiefel conjugate gradient) and their exact orbital realization on $\mathbb R^2$ from
Theorem 1 (`\label{thm:main}`, lines 74–84) and Section 2 (`\label{sec:class}`, lines 124–164) of
Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`), proved under standard Lean axioms.

## Main declarations

- **Unique first-local-minimizer step selector**: `firstLocalMinStep`, `firstLocalMinStep_def`,
  `isFirstLocalMin_firstLocalMinStep`, `firstLocalMinStep_eq_of_isFirstLocalMin`,
  `firstLocalMinStep_ray_rescale`, `IsClassCTrajectory.orbitPt_eq`.
- **Broyden positive family ($\theta \ge 0$), BFGS ($\theta = 0$), and DFP ($\theta = 1$)**:
  `broydenState`, `broydenIter`, `broydenMat`, `broydenDir`, `broydenStepSize`, `bfgsIter`,
  `bfgsMat`, `dfpIter`, `dfpMat`, `broyden_orbit_trajectory`, `broyden_isClassCTrajectory`,
  `broyden_one_orbit_trajectory`, `bfgs_one_orbit_trajectory`, `dfp_one_orbit_trajectory`.
- **Limited-memory BFGS (L-BFGS) for every memory $m \ge 1$**: `truncateHistory`,
  `lbfgsState`, `lbfgsIter`, `lbfgsHistory`, `lbfgsDir`, `lbfgsStepSize`, `lbfgsHistory_succ`,
  `lbfgsHistory_length_le`, `lbfgs_orbit_trajectory`, `lbfgs_isClassCTrajectory`,
  `lbfgs_one_orbit_trajectory`.
- **Hestenes–Stiefel conjugate gradient**: `hsState`, `hsIter`, `hsDir`, `hsStepSize`,
  `hs_orbit_trajectory`, `hs_isClassCTrajectory`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- First-local-minimizer exact line search (`lines 124–126`): `firstLocalMinStep`,
  `isFirstLocalMin_firstLocalMinStep`, `firstLocalMinStep_eq_of_isFirstLocalMin`.
- Concrete Class $\mathcal C$ recurrences and orbital trajectories (`\label{thm:main}`,
  `lines 78–83`, and `\label{sec:class}`, `lines 134–149`): `broydenState`, `bfgsIter`,
  `dfpIter`, `broyden_orbit_trajectory`, `lbfgsState`, `lbfgs_orbit_trajectory`, `hsState`,
  `hs_orbit_trajectory`, `IsClassCTrajectory.orbitPt_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

open Matrix

/-! ### 1. Unique First-Local-Minimizer Step Selector and Abstract Orbit Realization -/

section FirstLocalMinSelector

variable {n : ℕ}

/-- Step-length selector returning the unique first local minimizer of `τ ↦ f (x + τ • d)` on
`[0, ∞)` when one exists, and defaulting to `1` otherwise. -/
noncomputable def firstLocalMinStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ t : ℝ, IsFirstLocalMin (fun τ ↦ f (x + τ • d)) t then Classical.choose h else 1

/-- Definitional unfolding of `firstLocalMinStep`. -/
theorem firstLocalMinStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    firstLocalMinStep f x d =
      let _ := Classical.propDecidable
      if h : ∃ t : ℝ, IsFirstLocalMin (fun τ ↦ f (x + τ • d)) t then Classical.choose h else 1 := by
  rw [firstLocalMinStep]

/-- Whenever a first local minimizer exists along `τ ↦ f (x + τ • d)`, `firstLocalMinStep f x d`
satisfies `IsFirstLocalMin`. -/
theorem isFirstLocalMin_firstLocalMinStep {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ t : ℝ, IsFirstLocalMin (fun τ ↦ f (x + τ • d)) t) :
    IsFirstLocalMin (fun τ ↦ f (x + τ • d)) (firstLocalMinStep f x d) := by
  rw [firstLocalMinStep_def]
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Choice-free characterization of `firstLocalMinStep`: if `t₀` is a first local minimizer of
`τ ↦ f (x + τ • d)`, then `firstLocalMinStep f x d = t₀`. -/
theorem firstLocalMinStep_eq_of_isFirstLocalMin {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmin : IsFirstLocalMin (fun τ ↦ f (x + τ • d)) t₀) :
    firstLocalMinStep f x d = t₀ :=
  (isFirstLocalMin_firstLocalMinStep ⟨t₀, hmin⟩).unique hmin

/-- Along a positively rescaled ray `d = c • s` (`c > 0`) where `τ = 1` is the first local
minimizer along `s`, `firstLocalMinStep f x d = c⁻¹` and the resulting step equals `s`. -/
theorem firstLocalMinStep_ray_rescale {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x s d : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hmin : IsFirstLocalMin (fun τ ↦ f (x + τ • s)) 1) (hc : 0 < c) (hd : d = c • s) :
    firstLocalMinStep f x d = c⁻¹ ∧ firstLocalMinStep f x d • d = s := by
  have hstep := firstLocalMinStep_eq_of_isFirstLocalMin (isFirstLocalMin_ray_rescale hmin hc hd)
  exact ⟨hstep, by rw [hstep, hd, inv_smul_smul₀ hc.ne']⟩

private lemma stepDir_succ_isClassC (k : ℕ) :
    IsClassCDirection (secantDiff k) (orbitGrad (k + 1)) (stepDir (k + 1)) :=
  (isClassCDirection_iff _ _ _).mpr
    ⟨inner_stepDir_succ_secantDiff k, inner_stepDir_succ_orbitGrad_succ k⟩

private lemma eq_pos_smul_stepDir_succ_of_isClassC {k : ℕ} {d : EuclideanSpace ℝ (Fin 2)}
    (hd : IsClassCDirection (secantDiff k) (orbitGrad (k + 1)) d) :
    ∃ c : ℝ, 0 < c ∧ d = c • stepDir (k + 1) :=
  (conjugate_descent_ray_unique (secantDiff_ne_zero k)
    (not_orbitGrad_succ_eq_smul_secantDiff k)).2
    (stepDir (k + 1)) d (stepDir_succ_isClassC k) hd

private lemma orbitGrad_ne_zero (k : ℕ) : orbitGrad k ≠ 0 := by
  intro h0
  have hn := norm_orbitGrad k
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma stepDir_ne_zero (k : ℕ) : stepDir k ≠ 0 := by
  intro h0
  have hn := norm_stepDir k
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Every abstract `IsClassCTrajectory` on `ℝ²` started at `orbitPt 0` on an objective `f`
matching `orbitGrad k` at `orbitPt k` with unit first-local-minimizer steps along `stepDir k`
visits `orbitPt k` with unit step `α k • d k = stepDir k` for all `k`. -/
theorem IsClassCTrajectory.orbitPt_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (hC : IsClassCTrajectory f (orbitPt 0) x d α)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    x k = orbitPt k ∧ (∃ c : ℝ, 0 < c ∧ d k = c • stepDir k) ∧ α k • d k = stepDir k := by
  induction k with
  | zero =>
    obtain ⟨c, hc, hd0⟩ := hC.d_zero
    have hd0' : d 0 = c • stepDir 0 := by
      rw [hd0, hgrad 0, orbitGrad_zero_eq_neg_stepDir, neg_neg]
    have hα0 : α 0 = c⁻¹ :=
      (hC.firstLocalMin 0).unique
        (by rw [hC.x_zero]; exact isFirstLocalMin_ray_rescale (hmin 0) hc hd0')
    exact ⟨hC.x_zero, ⟨c, hc, hd0'⟩, by rw [hα0, hd0', inv_smul_smul₀ hc.ne']⟩
  | succ k ih =>
    rcases ih with ⟨hxk, ⟨c, hc, hdk⟩, hstepk⟩
    have hx_succ : x (k + 1) = orbitPt (k + 1) := by
      rw [hC.x_succ k, hxk, hstepk, orbitPt_succ]
    have horth : inner ℝ (gradient f (x (k + 1))) (d k) = 0 := by
      rw [hx_succ, hgrad (k + 1), hdk, inner_smul_right, inner_orbitGrad_succ_stepDir, mul_zero]
    have hclass : IsClassCDirection (secantDiff k) (orbitGrad (k + 1)) (d (k + 1)) := by
      have hc_step := hC.classC horth
      rwa [hx_succ, hxk, hgrad (k + 1), hgrad k, ← secantDiff_def] at hc_step
    obtain ⟨c', hc', hdk_succ⟩ := eq_pos_smul_stepDir_succ_of_isClassC hclass
    have hα_succ : α (k + 1) = c'⁻¹ :=
      (hC.firstLocalMin (k + 1)).unique
        (by rw [hx_succ]; exact isFirstLocalMin_ray_rescale (hmin (k + 1)) hc' hdk_succ)
    exact ⟨hx_succ, ⟨c', hc', hdk_succ⟩, by rw [hα_succ, hdk_succ, inv_smul_smul₀ hc'.ne']⟩

end FirstLocalMinSelector

/-! ### 2. Broyden Positive Family (`θ ≥ 0`), BFGS (`θ = 0`), and DFP (`θ = 1`) -/

section BroydenTrajectory

variable {n : ℕ}

/-- Bundled iterate-and-Hessian state `(x_k, B_k)` of the Broyden positive family with parameter
`θ` and first-local-minimizer line search starting from `(x₀, B₀)`. -/
noncomputable def broydenState (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (x₀, B₀)
  | k + 1 =>
      let p := broydenState f θ x₀ B₀ k
      let g := gradient f p.1
      let d := -matApply p.2⁻¹ g
      let α := firstLocalMinStep f p.1 d
      let xNext := p.1 + α • d
      let s := xNext - p.1
      let y := gradient f xNext - g
      (xNext, broydenPositiveUpdate p.2 θ s.ofLp y.ofLp)

/-- Iterate sequence `x_k` generated by the Broyden positive-family recurrence. -/
noncomputable def broydenIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (broydenState f θ x₀ B₀ k).1

/-- Primal Hessian approximations `B_k` generated by the Broyden positive-family recurrence. -/
noncomputable def broydenMat (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (broydenState f θ x₀ B₀ k).2

/-- Quasi-Newton search directions `d_k = -B_k⁻¹ ∇f(x_k)` of the Broyden recurrence. -/
noncomputable def broydenDir (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  -matApply (broydenMat f θ x₀ B₀ k)⁻¹ (gradient f (broydenIter f θ x₀ B₀ k))

/-- First-local-minimizer step lengths `α_k` along `broydenDir`. -/
noncomputable def broydenStepSize (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  firstLocalMinStep f (broydenIter f θ x₀ B₀ k) (broydenDir f θ x₀ B₀ k)

/-- Definitional unfolding of `broydenDir`. -/
theorem broydenDir_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    broydenDir f θ x₀ B₀ k =
      -matApply (broydenMat f θ x₀ B₀ k)⁻¹ (gradient f (broydenIter f θ x₀ B₀ k)) := by
  rw [broydenDir]

/-- Definitional unfolding of `broydenStepSize`. -/
theorem broydenStepSize_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    broydenStepSize f θ x₀ B₀ k =
      firstLocalMinStep f (broydenIter f θ x₀ B₀ k) (broydenDir f θ x₀ B₀ k) := by
  rw [broydenStepSize]

/-- Initial iterate `broydenIter f θ x₀ B₀ 0 = x₀`. -/
@[simp]
theorem broydenIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    broydenIter f θ x₀ B₀ 0 = x₀ := by
  rw [broydenIter, broydenState]

/-- Initial Hessian approximation `broydenMat f θ x₀ B₀ 0 = B₀`. -/
@[simp]
theorem broydenMat_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    broydenMat f θ x₀ B₀ 0 = B₀ := by
  rw [broydenMat, broydenState]

/-- Step-update formula for `broydenIter`. -/
theorem broydenIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    broydenIter f θ x₀ B₀ (k + 1) =
      broydenIter f θ x₀ B₀ k + broydenStepSize f θ x₀ B₀ k • broydenDir f θ x₀ B₀ k := by
  rw [broydenIter, broydenState, ← broydenIter, ← broydenMat, ← broydenDir, ← broydenStepSize]

/-- Step-update formula for `broydenMat`. -/
theorem broydenMat_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    broydenMat f θ x₀ B₀ (k + 1) =
      broydenPositiveUpdate (broydenMat f θ x₀ B₀ k) θ
        (broydenIter f θ x₀ B₀ (k + 1) - broydenIter f θ x₀ B₀ k).ofLp
        (gradient f (broydenIter f θ x₀ B₀ (k + 1)) -
          gradient f (broydenIter f θ x₀ B₀ k)).ofLp := by
  rw [broydenIter_succ, broydenMat, broydenState, ← broydenIter, ← broydenMat, ← broydenDir,
    ← broydenStepSize]

/-- Full-memory BFGS iterate sequence (`θ = 0` specialization of `broydenIter`). -/
noncomputable def bfgsIter (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  broydenIter f 0 x₀ B₀

/-- Full-memory BFGS primal Hessian sequence (`θ = 0` specialization of `broydenMat`). -/
noncomputable def bfgsMat (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ :=
  broydenMat f 0 x₀ B₀

/-- Definitional unfolding of `bfgsIter`. -/
theorem bfgsIter_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    bfgsIter f x₀ B₀ = broydenIter f 0 x₀ B₀ := by
  rw [bfgsIter]

/-- Definitional unfolding of `bfgsMat`. -/
theorem bfgsMat_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    bfgsMat f x₀ B₀ = broydenMat f 0 x₀ B₀ := by
  rw [bfgsMat]

/-- Exact step-by-step agreement of `bfgsMat` with `Optimization.bfgsUpdate`. -/
theorem bfgsMat_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    bfgsMat f x₀ B₀ (k + 1) =
      Optimization.bfgsUpdate (bfgsMat f x₀ B₀ k)
        (bfgsIter f x₀ B₀ (k + 1) - bfgsIter f x₀ B₀ k).ofLp
        (gradient f (bfgsIter f x₀ B₀ (k + 1)) - gradient f (bfgsIter f x₀ B₀ k)).ofLp := by
  rw [bfgsMat, bfgsIter, broydenMat_succ, broydenPositiveUpdate_zero]

/-- Full-memory DFP iterate sequence (`θ = 1` specialization of `broydenIter`). -/
noncomputable def dfpIter (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  broydenIter f 1 x₀ B₀

/-- Full-memory DFP primal Hessian sequence (`θ = 1` specialization of `broydenMat`). -/
noncomputable def dfpMat (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ :=
  broydenMat f 1 x₀ B₀

/-- Definitional unfolding of `dfpIter`. -/
theorem dfpIter_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    dfpIter f x₀ B₀ = broydenIter f 1 x₀ B₀ := by
  rw [dfpIter]

/-- Definitional unfolding of `dfpMat`. -/
theorem dfpMat_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    dfpMat f x₀ B₀ = broydenMat f 1 x₀ B₀ := by
  rw [dfpMat]

/-- Orbital realization for the Broyden positive family (`0 ≤ θ`) on `ℝ²`: for any SPD initial
matrix `B₀` whose initial search direction aligns positively with `stepDir 0`, `broydenMat` stays
positive definite, `broydenIter` visits `orbitPt k`, and `broydenDir` lies on the ray `stepDir k`
at every iteration `k`. -/
theorem broyden_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : 0 ≤ θ) (hB₀ : B₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧ -matApply B₀⁻¹ (orbitGrad 0) = c • stepDir 0)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    broydenIter f θ (orbitPt 0) B₀ k = orbitPt k ∧
      (broydenMat f θ (orbitPt 0) B₀ k).PosDef ∧
      (∃ c : ℝ, 0 < c ∧ broydenDir f θ (orbitPt 0) B₀ k = c • stepDir k) ∧
      broydenStepSize f θ (orbitPt 0) B₀ k • broydenDir f θ (orbitPt 0) B₀ k = stepDir k := by
  induction k with
  | zero =>
    obtain ⟨c, hc, hdc⟩ := hd₀
    have hdir0 : broydenDir f θ (orbitPt 0) B₀ 0 = c • stepDir 0 := by
      rw [broydenDir_def, broydenMat_zero, broydenIter_zero, hgrad 0, hdc]
    have hstep0 := firstLocalMinStep_ray_rescale (hmin 0) hc hdir0
    exact ⟨broydenIter_zero _ _ _ _, by simpa using hB₀, ⟨c, hc, hdir0⟩, by
      rw [broydenStepSize_def, broydenIter_zero]; exact hstep0.2⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hBk, ⟨c, hc, hdk⟩, hstepk⟩
    have hx_succ : broydenIter f θ (orbitPt 0) B₀ (k + 1) = orbitPt (k + 1) := by
      rw [broydenIter_succ, hxk, hstepk, orbitPt_succ]
    have hs_eq : broydenIter f θ (orbitPt 0) B₀ (k + 1) - broydenIter f θ (orbitPt 0) B₀ k =
        stepDir k := by
      rw [hx_succ, hxk, orbitPt_succ, add_sub_cancel_left]
    have hy_eq : gradient f (broydenIter f θ (orbitPt 0) B₀ (k + 1)) -
        gradient f (broydenIter f θ (orbitPt 0) B₀ k) = secantDiff k := by
      rw [hx_succ, hxk, hgrad (k + 1), hgrad k, secantDiff_def]
    have hs_ofLp_ne : (stepDir k).ofLp ≠ 0 :=
      fun h ↦ stepDir_ne_zero k (WithLp.ofLp_injective 2 (by simpa using h))
    have hys_pos : 0 < (secantDiff k).ofLp ⬝ᵥ (stepDir k).ofLp := by
      have hcurv := secantCurv_pos k
      rwa [secantCurv_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hcurv
    have hB_succ : (broydenMat f θ (orbitPt 0) B₀ (k + 1)).PosDef := by
      rw [broydenMat_succ, hs_eq, hy_eq]
      exact posDef_broydenPositiveUpdate hBk hθ hs_ofLp_ne hys_pos
    have hclass : IsClassCDirection (secantDiff k) (orbitGrad (k + 1))
        (broydenDir f θ (orbitPt 0) B₀ (k + 1)) := by
      rw [broydenDir_def, broydenMat_succ, hs_eq, hy_eq, hx_succ, hgrad (k + 1)]
      exact broydenPositiveDir_isClassC hθ hBk (stepDir_ne_zero k)
        (by rw [← secantCurv_def]; exact secantCurv_pos k)
        (inner_orbitGrad_succ_stepDir k) (orbitGrad_ne_zero (k + 1))
    obtain ⟨c', hc', hdk_succ⟩ := eq_pos_smul_stepDir_succ_of_isClassC hclass
    have hstep_succ := firstLocalMinStep_ray_rescale (hmin (k + 1)) hc' hdk_succ
    exact ⟨hx_succ, hB_succ, ⟨c', hc', hdk_succ⟩, by
      rw [broydenStepSize_def, hx_succ]; exact hstep_succ.2⟩

/-- The Broyden positive-family recurrence (`0 ≤ θ`) generates a valid `IsClassCTrajectory` along
the planar orbit. -/
theorem broyden_isClassCTrajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : 0 ≤ θ) (hB₀ : B₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧ -matApply B₀⁻¹ (orbitGrad 0) = c • stepDir 0)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    IsClassCTrajectory f (orbitPt 0)
      (broydenIter f θ (orbitPt 0) B₀) (broydenDir f θ (orbitPt 0) B₀)
      (broydenStepSize f θ (orbitPt 0) B₀) := by
  have horb := broyden_orbit_trajectory hθ hB₀ hd₀ hgrad hmin
  rw [isClassCTrajectory_iff]
  refine ⟨broydenIter_zero _ _ _ _, ?_, ?_, broydenIter_succ _ _ _ _, ?_⟩
  · obtain ⟨c, hc, hdir0⟩ := (horb 0).2.2.1
    exact ⟨c, hc, by rw [hdir0, hgrad 0, orbitGrad_zero_eq_neg_stepDir, neg_neg]⟩
  · intro k
    obtain ⟨hxk, _, ⟨c, hc, hdk⟩, _⟩ := horb k
    rw [broydenStepSize_def, hxk]
    have hmin_ray := isFirstLocalMin_ray_rescale (hmin k) hc hdk
    rwa [firstLocalMinStep_eq_of_isFirstLocalMin hmin_ray]
  · intro k _horth
    have hxk := (horb k).1
    have hx_succ := (horb (k + 1)).1
    obtain ⟨c', hc', hdk_succ⟩ := (horb (k + 1)).2.2.1
    rw [hx_succ, hxk, hgrad (k + 1), hgrad k, ← secantDiff_def, hdk_succ, isClassCDirection_iff,
      inner_smul_left, inner_smul_left, conj_trivial, inner_stepDir_succ_secantDiff, mul_zero]
    exact ⟨rfl, mul_neg_of_pos_of_neg hc' (inner_stepDir_succ_orbitGrad_succ k)⟩

private lemma one_init_dir :
    ∃ c : ℝ, 0 < c ∧
      -matApply (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (orbitGrad 0) = c • stepDir 0 := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [inv_one, one_smul, orbitGrad_zero_eq_neg_stepDir]
  apply WithLp.ofLp_injective 2
  simp

/-- Standard identity initialization `B₀ = 1` specialization of `broyden_orbit_trajectory` and
`broyden_isClassCTrajectory`. -/
theorem broyden_one_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    (∀ k, broydenIter f θ (orbitPt 0) 1 k = orbitPt k ∧
      (broydenMat f θ (orbitPt 0) 1 k).PosDef) ∧
      IsClassCTrajectory f (orbitPt 0)
        (broydenIter f θ (orbitPt 0) 1) (broydenDir f θ (orbitPt 0) 1)
        (broydenStepSize f θ (orbitPt 0) 1) :=
  ⟨fun k ↦
    let h := broyden_orbit_trajectory hθ Matrix.PosDef.one one_init_dir hgrad hmin k
    ⟨h.1, h.2.1⟩,
    broyden_isClassCTrajectory hθ Matrix.PosDef.one one_init_dir hgrad hmin⟩

/-- Full-memory BFGS (`θ = 0`, `B₀ = 1`) visits `orbitPt k` for all `k`. -/
theorem bfgs_one_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    bfgsIter f (orbitPt 0) 1 k = orbitPt k :=
  ((broyden_one_orbit_trajectory le_rfl hgrad hmin).1 k).1

/-- Full-memory DFP (`θ = 1`, `B₀ = 1`) visits `orbitPt k` for all `k`. -/
theorem dfp_one_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    dfpIter f (orbitPt 0) 1 k = orbitPt k :=
  ((broyden_one_orbit_trajectory zero_le_one hgrad hmin).1 k).1

end BroydenTrajectory

/-! ### 3. Limited-Memory BFGS (L-BFGS) of Arbitrary Memory `m ≥ 1` -/

section LBFGSTrajectory

variable {n : ℕ}

/-- Sliding-window truncation retaining the last `m` elements of a list `l`. -/
def truncateHistory {α : Type*} (m : ℕ) (l : List α) : List α :=
  if l.length ≤ m then l else l.drop (l.length - m)

/-- Definitional unfolding of `truncateHistory`. -/
theorem truncateHistory_def {α : Type*} (m : ℕ) (l : List α) :
    truncateHistory m l = if l.length ≤ m then l else l.drop (l.length - m) := by
  rw [truncateHistory]

/-- Naturality of `truncateHistory` with respect to `List.map`. -/
theorem truncateHistory_map {α β : Type*} (m : ℕ) (g : α → β) (l : List α) :
    truncateHistory m (l.map g) = (truncateHistory m l).map g := by
  rw [truncateHistory_def, truncateHistory_def, List.length_map]
  split_ifs with h
  · rfl
  · exact List.map_drop.symm

private lemma length_truncateHistory_le {α : Type*} (m : ℕ) (l : List α) :
    (truncateHistory m l).length ≤ m := by
  rw [truncateHistory_def]
  split_ifs with h
  · exact h
  · rw [List.length_drop]; omega

private lemma mem_of_mem_truncateHistory {α : Type*} {m : ℕ} {l : List α} {a : α}
    (ha : a ∈ truncateHistory m l) : a ∈ l := by
  rw [truncateHistory_def] at ha
  split_ifs at ha with h
  · exact ha
  · exact List.mem_of_mem_drop ha

private lemma truncateHistory_concat_ne_nil {α : Type*} {m : ℕ} (hm : 1 ≤ m) (l : List α)
    (a : α) : truncateHistory m (l ++ [a]) ≠ [] := by
  rw [truncateHistory_def]
  split_ifs with h
  · simp
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at hlen
    omega

private lemma getLast_truncateHistory_concat {α : Type*} {m : ℕ} (hm : 1 ≤ m) (l : List α)
    (a : α) :
    (truncateHistory m (l ++ [a])).getLast (truncateHistory_concat_ne_nil hm l a) = a := by
  have hlast_full : (l ++ [a]).getLast (by simp) = a := by simp
  simp only [truncateHistory_def]
  split_ifs with h
  · exact hlast_full
  · rw [List.getLast_eq_getElem]
    rw [List.getLast_eq_getElem] at hlast_full
    rw [List.getElem_drop]
    have hidx : (l ++ [a]).length - m +
        (((l ++ [a]).drop ((l ++ [a]).length - m)).length - 1) = (l ++ [a]).length - 1 := by
      rw [List.length_drop]; omega
    simp only [hidx]
    exact hlast_full

/-- Bundled iterate-and-history state `(x_k, hist_k)` of limited-memory BFGS with memory limit `m`,
background inverse-Hessian scaling `H₀`, and first-local-minimizer line search. -/
noncomputable def lbfgsState (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × List ((Fin n → ℝ) × (Fin n → ℝ))
  | 0 => (x₀, [])
  | k + 1 =>
      let p := lbfgsState f m x₀ H₀ k
      let g := gradient f p.1
      let d := -matApply (lbfgsInvOp H₀ p.2) g
      let α := firstLocalMinStep f p.1 d
      let xNext := p.1 + α • d
      let s := xNext - p.1
      let y := gradient f xNext - g
      (xNext, truncateHistory m (p.2 ++ [(s.ofLp, y.ofLp)]))

/-- Iterate sequence `x_k` generated by limited-memory BFGS of memory `m`. -/
noncomputable def lbfgsIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (lbfgsState f m x₀ H₀ k).1

/-- Curvature-pair history window `hist_k` retained by L-BFGS at iteration `k`. -/
noncomputable def lbfgsHistory (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    List ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (lbfgsState f m x₀ H₀ k).2

/-- Search direction `d_k` generated by L-BFGS at iteration `k`. -/
noncomputable def lbfgsDir (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  -matApply (lbfgsInvOp H₀ (lbfgsHistory f m x₀ H₀ k)) (gradient f (lbfgsIter f m x₀ H₀ k))

/-- First-local-minimizer step length `α_k` along `lbfgsDir`. -/
noncomputable def lbfgsStepSize (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  firstLocalMinStep f (lbfgsIter f m x₀ H₀ k) (lbfgsDir f m x₀ H₀ k)

/-- Definitional unfolding of `lbfgsDir`. -/
theorem lbfgsDir_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    lbfgsDir f m x₀ H₀ k =
      -matApply (lbfgsInvOp H₀ (lbfgsHistory f m x₀ H₀ k))
        (gradient f (lbfgsIter f m x₀ H₀ k)) := by
  rw [lbfgsDir]

/-- Definitional unfolding of `lbfgsStepSize`. -/
theorem lbfgsStepSize_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    lbfgsStepSize f m x₀ H₀ k =
      firstLocalMinStep f (lbfgsIter f m x₀ H₀ k) (lbfgsDir f m x₀ H₀ k) := by
  rw [lbfgsStepSize]

/-- Initial iterate `lbfgsIter f m x₀ H₀ 0 = x₀`. -/
@[simp]
theorem lbfgsIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    lbfgsIter f m x₀ H₀ 0 = x₀ := by
  rw [lbfgsIter, lbfgsState]

/-- Initial empty history `lbfgsHistory f m x₀ H₀ 0 = []`. -/
@[simp]
theorem lbfgsHistory_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) :
    lbfgsHistory f m x₀ H₀ 0 = [] := by
  rw [lbfgsHistory, lbfgsState]

/-- Step-update formula for `lbfgsIter`. -/
theorem lbfgsIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    lbfgsIter f m x₀ H₀ (k + 1) =
      lbfgsIter f m x₀ H₀ k + lbfgsStepSize f m x₀ H₀ k • lbfgsDir f m x₀ H₀ k := by
  rw [lbfgsIter, lbfgsState, ← lbfgsIter, ← lbfgsHistory, ← lbfgsDir, ← lbfgsStepSize]

/-- Step-update formula for `lbfgsHistory`. -/
theorem lbfgsHistory_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    lbfgsHistory f m x₀ H₀ (k + 1) =
      truncateHistory m (lbfgsHistory f m x₀ H₀ k ++
        [((lbfgsIter f m x₀ H₀ (k + 1) - lbfgsIter f m x₀ H₀ k).ofLp,
          (gradient f (lbfgsIter f m x₀ H₀ (k + 1)) -
            gradient f (lbfgsIter f m x₀ H₀ k)).ofLp)]) := by
  rw [lbfgsIter_succ, lbfgsHistory, lbfgsState, ← lbfgsIter, ← lbfgsHistory, ← lbfgsDir,
    ← lbfgsStepSize]

/-- At every iteration `k`, the L-BFGS curvature history retains at most `m` pairs. -/
theorem lbfgsHistory_length_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (H₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (lbfgsHistory f m x₀ H₀ k).length ≤ m := by
  cases k with
  | zero => simp
  | succ k =>
    rw [lbfgsHistory_succ]
    exact length_truncateHistory_le _ _

/-- Orbital realization for L-BFGS of any memory `m ≥ 1` on `ℝ²`: for any SPD background scaling
`H₀` whose initial search direction aligns positively with `stepDir 0`, `lbfgsIter` visits
`orbitPt k` and `lbfgsDir` lies on the ray `stepDir k` at every iteration `k`. -/
theorem lbfgs_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {H₀ : Matrix (Fin 2) (Fin 2) ℝ} (hH₀ : H₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧ -matApply H₀ (orbitGrad 0) = c • stepDir 0)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    lbfgsIter f m (orbitPt 0) H₀ k = orbitPt k ∧
      (∀ p ∈ lbfgsHistory f m (orbitPt 0) H₀ k, 0 < p.2 ⬝ᵥ p.1) ∧
      (∃ c : ℝ, 0 < c ∧ lbfgsDir f m (orbitPt 0) H₀ k = c • stepDir k) ∧
      lbfgsStepSize f m (orbitPt 0) H₀ k • lbfgsDir f m (orbitPt 0) H₀ k = stepDir k := by
  induction k with
  | zero =>
    obtain ⟨c, hc, hdc⟩ := hd₀
    have hdir0 : lbfgsDir f m (orbitPt 0) H₀ 0 = c • stepDir 0 := by
      rw [lbfgsDir_def, lbfgsHistory_zero, lbfgsInvOp_nil, lbfgsIter_zero, hgrad 0, hdc]
    have hstep0 := firstLocalMinStep_ray_rescale (hmin 0) hc hdir0
    exact ⟨lbfgsIter_zero _ _ _ _, by simp, ⟨c, hc, hdir0⟩, by
      rw [lbfgsStepSize_def, lbfgsIter_zero]; exact hstep0.2⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hhist_curv, ⟨c, hc, hdk⟩, hstepk⟩
    have hx_succ : lbfgsIter f m (orbitPt 0) H₀ (k + 1) = orbitPt (k + 1) := by
      rw [lbfgsIter_succ, hxk, hstepk, orbitPt_succ]
    have hs_eq : lbfgsIter f m (orbitPt 0) H₀ (k + 1) - lbfgsIter f m (orbitPt 0) H₀ k =
        stepDir k := by
      rw [hx_succ, hxk, orbitPt_succ, add_sub_cancel_left]
    have hy_eq : gradient f (lbfgsIter f m (orbitPt 0) H₀ (k + 1)) -
        gradient f (lbfgsIter f m (orbitPt 0) H₀ k) = secantDiff k := by
      rw [hx_succ, hxk, hgrad (k + 1), hgrad k, secantDiff_def]
    have hys_pos : 0 < (secantDiff k).ofLp ⬝ᵥ (stepDir k).ofLp := by
      have hcurv := secantCurv_pos k
      rwa [secantCurv_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hcurv
    have hhist_eq : lbfgsHistory f m (orbitPt 0) H₀ (k + 1) =
        truncateHistory m (lbfgsHistory f m (orbitPt 0) H₀ k ++
          [((stepDir k).ofLp, (secantDiff k).ofLp)]) := by
      rw [lbfgsHistory_succ, hs_eq, hy_eq]
    have hhist_curv_succ : ∀ p ∈ lbfgsHistory f m (orbitPt 0) H₀ (k + 1), 0 < p.2 ⬝ᵥ p.1 := by
      intro p hp
      rw [hhist_eq] at hp
      rcases List.mem_append.mp (mem_of_mem_truncateHistory hp) with hold | hnew
      · exact hhist_curv p hold
      · rw [List.mem_singleton] at hnew; simpa [hnew] using hys_pos
    have hne : lbfgsHistory f m (orbitPt 0) H₀ (k + 1) ≠ [] := by
      rw [hhist_eq]; exact truncateHistory_concat_ne_nil hm _ _
    have hlast : (lbfgsHistory f m (orbitPt 0) H₀ (k + 1)).getLast hne =
        ((stepDir k).ofLp, (secantDiff k).ofLp) := by
      have hlast' := getLast_truncateHistory_concat hm (lbfgsHistory f m (orbitPt 0) H₀ k)
        ((stepDir k).ofLp, (secantDiff k).ofLp)
      simpa [hhist_eq] using hlast'
    have hclass : IsClassCDirection (secantDiff k) (orbitGrad (k + 1))
        (lbfgsDir f m (orbitPt 0) H₀ (k + 1)) := by
      rw [lbfgsDir_def, hx_succ, hgrad (k + 1)]
      exact lbfgsDir_isClassC_of_nonempty hne hlast hH₀ hhist_curv_succ
        (inner_orbitGrad_succ_stepDir k) (orbitGrad_ne_zero (k + 1))
    obtain ⟨c', hc', hdk_succ⟩ := eq_pos_smul_stepDir_succ_of_isClassC hclass
    have hstep_succ := firstLocalMinStep_ray_rescale (hmin (k + 1)) hc' hdk_succ
    exact ⟨hx_succ, hhist_curv_succ, ⟨c', hc', hdk_succ⟩, by
      rw [lbfgsStepSize_def, hx_succ]; exact hstep_succ.2⟩

/-- L-BFGS of any memory `m ≥ 1` generates a valid `IsClassCTrajectory` along the planar orbit. -/
theorem lbfgs_isClassCTrajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {H₀ : Matrix (Fin 2) (Fin 2) ℝ} (hH₀ : H₀.PosDef)
    (hd₀ : ∃ c : ℝ, 0 < c ∧ -matApply H₀ (orbitGrad 0) = c • stepDir 0)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    IsClassCTrajectory f (orbitPt 0)
      (lbfgsIter f m (orbitPt 0) H₀) (lbfgsDir f m (orbitPt 0) H₀)
      (lbfgsStepSize f m (orbitPt 0) H₀) := by
  have horb := lbfgs_orbit_trajectory hm hH₀ hd₀ hgrad hmin
  rw [isClassCTrajectory_iff]
  refine ⟨lbfgsIter_zero _ _ _ _, ?_, ?_, lbfgsIter_succ _ _ _ _, ?_⟩
  · obtain ⟨c, hc, hdir0⟩ := (horb 0).2.2.1
    exact ⟨c, hc, by rw [hdir0, hgrad 0, orbitGrad_zero_eq_neg_stepDir, neg_neg]⟩
  · intro k
    obtain ⟨hxk, _, ⟨c, hc, hdk⟩, _⟩ := horb k
    rw [lbfgsStepSize_def, hxk]
    have hmin_ray := isFirstLocalMin_ray_rescale (hmin k) hc hdk
    rwa [firstLocalMinStep_eq_of_isFirstLocalMin hmin_ray]
  · intro k _horth
    have hxk := (horb k).1
    have hx_succ := (horb (k + 1)).1
    obtain ⟨c', hc', hdk_succ⟩ := (horb (k + 1)).2.2.1
    rw [hx_succ, hxk, hgrad (k + 1), hgrad k, ← secantDiff_def, hdk_succ, isClassCDirection_iff,
      inner_smul_left, inner_smul_left, conj_trivial, inner_stepDir_succ_secantDiff, mul_zero]
    exact ⟨rfl, mul_neg_of_pos_of_neg hc' (inner_stepDir_succ_orbitGrad_succ k)⟩

/-- Standard identity scaling `H₀ = 1` specialization for L-BFGS of any memory `m ≥ 1`. -/
theorem lbfgs_one_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    (∀ k, lbfgsIter f m (orbitPt 0) 1 k = orbitPt k) ∧
      IsClassCTrajectory f (orbitPt 0)
        (lbfgsIter f m (orbitPt 0) 1) (lbfgsDir f m (orbitPt 0) 1)
        (lbfgsStepSize f m (orbitPt 0) 1) := by
  have hd₀ : ∃ c : ℝ, 0 < c ∧
      -matApply (1 : Matrix (Fin 2) (Fin 2) ℝ) (orbitGrad 0) = c • stepDir 0 := by
    simpa using one_init_dir
  exact ⟨fun k ↦ (lbfgs_orbit_trajectory hm Matrix.PosDef.one hd₀ hgrad hmin k).1,
    lbfgs_isClassCTrajectory hm Matrix.PosDef.one hd₀ hgrad hmin⟩

end LBFGSTrajectory

/-! ### 4. Hestenes–Stiefel Conjugate Gradient -/

section HestenesStiefelTrajectory

variable {n : ℕ}

/-- Bundled iterate-and-direction state `(x_k, d_k)` of the Hestenes–Stiefel conjugate gradient
method with first-local-minimizer line search starting from `x₀`. -/
noncomputable def hsState (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, -gradient f x₀)
  | k + 1 =>
      let p := hsState f x₀ k
      let α := firstLocalMinStep f p.1 p.2
      let xNext := p.1 + α • p.2
      let gNext := gradient f xNext
      let y := gNext - gradient f p.1
      (xNext, hestenesStiefelDir gNext p.2 y)

/-- Iterate sequence `x_k` generated by Hestenes–Stiefel conjugate gradient. -/
noncomputable def hsIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (hsState f x₀ k).1

/-- Search direction sequence `d_k` generated by Hestenes–Stiefel conjugate gradient. -/
noncomputable def hsDir (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (hsState f x₀ k).2

/-- First-local-minimizer step length `α_k` along `hsDir`. -/
noncomputable def hsStepSize (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : ℝ :=
  firstLocalMinStep f (hsIter f x₀ k) (hsDir f x₀ k)

/-- Definitional unfolding of `hsStepSize`. -/
theorem hsStepSize_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : hsStepSize f x₀ k = firstLocalMinStep f (hsIter f x₀ k) (hsDir f x₀ k) := by
  rw [hsStepSize]

/-- Initial iterate `hsIter f x₀ 0 = x₀`. -/
@[simp]
theorem hsIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    hsIter f x₀ 0 = x₀ := by
  rw [hsIter, hsState]

/-- Initial steepest-descent direction `hsDir f x₀ 0 = -gradient f x₀`. -/
@[simp]
theorem hsDir_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    hsDir f x₀ 0 = -gradient f x₀ := by
  rw [hsDir, hsState]

/-- Step-update formula for `hsIter`. -/
theorem hsIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hsIter f x₀ (k + 1) = hsIter f x₀ k + hsStepSize f x₀ k • hsDir f x₀ k := by
  rw [hsIter, hsState, ← hsIter, ← hsDir, ← hsStepSize]

/-- Step-update formula for `hsDir`. -/
theorem hsDir_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hsDir f x₀ (k + 1) =
      hestenesStiefelDir (gradient f (hsIter f x₀ (k + 1))) (hsDir f x₀ k)
        (gradient f (hsIter f x₀ (k + 1)) - gradient f (hsIter f x₀ k)) := by
  rw [hsIter_succ, hsDir, hsState, ← hsIter, ← hsDir, ← hsStepSize]

/-- Orbital realization for Hestenes–Stiefel conjugate gradient on `ℝ²`: `hsIter` visits `orbitPt k`
and `hsDir` lies on the ray `stepDir k` at every iteration `k`. -/
theorem hs_orbit_trajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) (k : ℕ) :
    hsIter f (orbitPt 0) k = orbitPt k ∧
      (∃ c : ℝ, 0 < c ∧ hsDir f (orbitPt 0) k = c • stepDir k) ∧
      hsStepSize f (orbitPt 0) k • hsDir f (orbitPt 0) k = stepDir k := by
  induction k with
  | zero =>
    have hdir0 : hsDir f (orbitPt 0) 0 = (1 : ℝ) • stepDir 0 := by
      rw [hsDir_zero, hgrad 0, orbitGrad_zero_eq_neg_stepDir, neg_neg, one_smul]
    have hstep0 := firstLocalMinStep_ray_rescale (hmin 0) zero_lt_one hdir0
    exact ⟨hsIter_zero _ _, ⟨1, zero_lt_one, hdir0⟩, by
      rw [hsStepSize_def, hsIter_zero]; exact hstep0.2⟩
  | succ k ih =>
    rcases ih with ⟨hxk, ⟨c, hc, hdk⟩, hstepk⟩
    have hx_succ : hsIter f (orbitPt 0) (k + 1) = orbitPt (k + 1) := by
      rw [hsIter_succ, hxk, hstepk, orbitPt_succ]
    have hexact : inner ℝ (orbitGrad (k + 1)) (hsDir f (orbitPt 0) k) = 0 := by
      rw [hdk, inner_smul_right, inner_orbitGrad_succ_stepDir, mul_zero]
    have hdy : inner ℝ (hsDir f (orbitPt 0) k) (secantDiff k) ≠ 0 := by
      rw [hdk, inner_smul_left, conj_trivial, ← secantCurv_def]
      exact (mul_pos hc (secantCurv_pos k)).ne'
    have hclass : IsClassCDirection (secantDiff k) (orbitGrad (k + 1))
        (hsDir f (orbitPt 0) (k + 1)) := by
      rw [hsDir_succ, hx_succ, hxk, hgrad (k + 1), hgrad k, ← secantDiff_def]
      exact hestenesStiefelDir_isClassC hexact hdy (orbitGrad_ne_zero (k + 1))
    obtain ⟨c', hc', hdk_succ⟩ := eq_pos_smul_stepDir_succ_of_isClassC hclass
    have hstep_succ := firstLocalMinStep_ray_rescale (hmin (k + 1)) hc' hdk_succ
    exact ⟨hx_succ, ⟨c', hc', hdk_succ⟩, by
      rw [hsStepSize_def, hx_succ]; exact hstep_succ.2⟩

/-- Hestenes–Stiefel conjugate gradient generates a valid `IsClassCTrajectory` along the planar
orbit. -/
theorem hs_isClassCTrajectory {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    IsClassCTrajectory f (orbitPt 0)
      (hsIter f (orbitPt 0)) (hsDir f (orbitPt 0)) (hsStepSize f (orbitPt 0)) := by
  have horb := hs_orbit_trajectory hgrad hmin
  rw [isClassCTrajectory_iff]
  refine ⟨hsIter_zero _ _, ⟨1, zero_lt_one, by rw [hsDir_zero, one_smul]⟩, ?_, hsIter_succ _ _, ?_⟩
  · intro k
    obtain ⟨hxk, ⟨c, hc, hdk⟩, _⟩ := horb k
    rw [hsStepSize_def, hxk]
    have hmin_ray := isFirstLocalMin_ray_rescale (hmin k) hc hdk
    rwa [firstLocalMinStep_eq_of_isFirstLocalMin hmin_ray]
  · intro k _horth
    have hxk := (horb k).1
    have hx_succ := (horb (k + 1)).1
    obtain ⟨c', hc', hdk_succ⟩ := (horb (k + 1)).2.1
    rw [hx_succ, hxk, hgrad (k + 1), hgrad k, ← secantDiff_def, hdk_succ, isClassCDirection_iff,
      inner_smul_left, inner_smul_left, conj_trivial, inner_stepDir_succ_secantDiff, mul_zero]
    exact ⟨rfl, mul_neg_of_pos_of_neg hc' (inner_stepDir_succ_orbitGrad_succ k)⟩

end HestenesStiefelTrajectory

end Papers.arxiv_2609_09686
