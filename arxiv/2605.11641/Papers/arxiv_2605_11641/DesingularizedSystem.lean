module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2605_11641.PhasePlane
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Desingularized Phase-Plane System and Critical Linearization

This module formalizes the desingularized planar vector field around the singular critical points
`P₁ = (1 / √3, π / 6)` and `P₂ = (-1 / √3, -π / 6)` in Section 2 of Rafael López, *"The Newton's
problem assuming non-constant density of the fluid"* (`arXiv:2605.11641`).

Multiplying `phasePlaneVec` by the singular denominator `2 x (2 cos(2θ) - 1)` produces the smooth
vector field `desingularizedVec`, whose linearization at `P₁` and `P₂` has trace `0` and
determinant `+9 / 2 > 0` (a linear center with eigenvalues `±i · 3 / √2`). We also formalize the
verbatim printed system `printedDesingularizedVec` from `\eqref{sys2}` and prove that its negated
second component produces hyperbolic saddles with Jacobian determinant `-9 / 2 < 0` and real
eigenvalues `±3 / √2`.

## Main declarations

* `Papers.«arxiv-2605.11641».criticalPointPos`, `Papers.«arxiv-2605.11641».criticalPointNeg`:
  critical equilibria `P₁ = (1 / √3, π / 6)` and `P₂ = -P₁`.
* `Papers.«arxiv-2605.11641».printedDesingularizedVec`,
  `Papers.«arxiv-2605.11641».desingularizedVec`:
  verbatim `\eqref{sys2}` vs. the true product desingularization.
* `Papers.«arxiv-2605.11641».printedCriticalJacobian`,
  `Papers.«arxiv-2605.11641».criticalJacobian`: exact Jacobian matrices at `P₁` and `P₂`.
* `Papers.«arxiv-2605.11641».fderiv_desingularizedVec_criticalPointPos`,
  `Papers.«arxiv-2605.11641».fderiv_desingularizedVec_criticalPointNeg`,
  `Papers.«arxiv-2605.11641».fderiv_desingularizedVec_sq_criticalPointPos`,
  `Papers.«arxiv-2605.11641».fderiv_desingularizedVec_sq_criticalPointNeg`,
  `Papers.«arxiv-2605.11641».printedDesingularizedVec_saddle_eigenvectors`,
  `Papers.«arxiv-2605.11641».printedDesingularizedVec_saddle_eigenvectors_neg`:
  linear center verification at `P₁, P₂` for `desingularizedVec` and explicit saddle
  eigenvectors at `P₁, P₂` for `printedDesingularizedVec`.

## Source correspondence

* Equation `\eqref{sys2}` and critical points `P₁, P₂` (Section 2, lines 223–233 of
  `arXiv:2605.11641v1`).

## Formalization Notes

* **Sign reversal in `\eqref{sys2}`**: Multiplying `\eqref{sys}` by `2 x (2 cos(2θ) - 1)` yields
  `θ' = cos θ (x (2 - cos(2θ)) - sin(2θ))` (`desingularizedVec`), whose Jacobian at `P₁` and `P₂`
  has trace `0` and determinant `+9 / 2 > 0`. In `arXiv:2605.11641v1`, `\eqref{sys2}` prints
  `θ' = cos θ (sin(2θ) + (cos(2θ) - 2) x)` (`printedDesingularizedVec`), which reverses the sign
  of the second component and yields hyperbolic saddles (`det = -9 / 2 < 0`, eigenvalues
  `±3 / √2`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Section 3: Desingularized System, Saddle Counterexample, and Quartic Lyapunov Focus -/

/-- Positive critical equilibrium `P₁ = (1 / √3, π / 6)` on the singular boundary `θ = π / 6`. -/
def criticalPointPos : ℝ × ℝ := (criticalSlope, Real.pi / 6)

theorem criticalPointPos_def : criticalPointPos = (criticalSlope, Real.pi / 6) := rfl
@[simp, grind =] theorem criticalPointPos_fst : criticalPointPos.1 = criticalSlope := rfl
@[simp, grind =] theorem criticalPointPos_snd : criticalPointPos.2 = Real.pi / 6 := rfl

/-- Negative critical equilibrium `P₂ = (-1 / √3, -π / 6) = -P₁` on `θ = -π / 6`. -/
def criticalPointNeg : ℝ × ℝ := (-criticalSlope, -Real.pi / 6)

theorem criticalPointNeg_def : criticalPointNeg = (-criticalSlope, -Real.pi / 6) := rfl
@[simp, grind =] theorem criticalPointNeg_fst : criticalPointNeg.1 = -criticalSlope := rfl
@[simp, grind =] theorem criticalPointNeg_snd : criticalPointNeg.2 = -Real.pi / 6 := rfl

theorem criticalPointNeg_eq_neg : criticalPointNeg = -criticalPointPos := by
  ext <;> simp [criticalPointNeg_def, criticalPointPos_def, neg_div]

/-- Verbatim planar vector field `(2 x (2 cos(2θ) - 1) cos θ, cos θ (sin(2θ) + (cos(2θ) - 2) x))`,
in which the second component has opposite sign to `(2 x (2 cos(2θ) - 1)) • phasePlaneVec`. -/
def printedDesingularizedVec (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
    Real.cos p.2 * (Real.sin (2 * p.2) + (Real.cos (2 * p.2) - 2) * p.1))

theorem printedDesingularizedVec_def (p : ℝ × ℝ) :
    printedDesingularizedVec p = (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
      Real.cos p.2 * (Real.sin (2 * p.2) + (Real.cos (2 * p.2) - 2) * p.1)) := rfl

@[simp, grind =]
theorem printedDesingularizedVec_fst (p : ℝ × ℝ) :
    (printedDesingularizedVec p).1 = 2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2 := rfl

@[simp, grind =]
theorem printedDesingularizedVec_snd (p : ℝ × ℝ) :
    (printedDesingularizedVec p).2 =
      Real.cos p.2 * (Real.sin (2 * p.2) + (Real.cos (2 * p.2) - 2) * p.1) := rfl

/-- Exact desingularized planar vector field
`(2 x (2 cos(2θ) - 1) cos θ, cos θ (x (2 - cos(2θ)) - sin(2θ)))`, obtained by multiplying both
coordinates of `phasePlaneVec` by `2 x (2 cos(2θ) - 1)`. -/
def desingularizedVec (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
    Real.cos p.2 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2)))

theorem desingularizedVec_def (p : ℝ × ℝ) :
    desingularizedVec p = (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
      Real.cos p.2 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2))) := rfl

@[simp, grind =]
theorem desingularizedVec_fst (p : ℝ × ℝ) :
    (desingularizedVec p).1 = 2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2 := rfl

@[simp, grind =]
theorem desingularizedVec_snd (p : ℝ × ℝ) :
    (desingularizedVec p).2 =
      Real.cos p.2 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2)) := rfl

theorem contDiff_desingularizedVec : ContDiff ℝ (⊤ : ℕ∞) desingularizedVec := by
  rw [show desingularizedVec = fun p : ℝ × ℝ ↦
    (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
      Real.cos p.2 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2))) from rfl]; fun_prop

theorem contDiff_printedDesingularizedVec : ContDiff ℝ (⊤ : ℕ∞) printedDesingularizedVec := by
  rw [show printedDesingularizedVec = fun p : ℝ × ℝ ↦
    (2 * p.1 * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2,
      Real.cos p.2 * (Real.sin (2 * p.2) + (Real.cos (2 * p.2) - 2) * p.1)) from rfl]; fun_prop

theorem desingularizedVec_neg (p : ℝ × ℝ) : desingularizedVec (-p) = -desingularizedVec p := by
  ext <;> [simp [desingularizedVec_def, Real.cos_neg];
    (simp [desingularizedVec_def, Real.cos_neg, Real.sin_neg]; ring)]

theorem printedDesingularizedVec_neg (p : ℝ × ℝ) :
    printedDesingularizedVec (-p) = -printedDesingularizedVec p := by
  ext <;> [simp [printedDesingularizedVec_def, Real.cos_neg];
    (simp [printedDesingularizedVec_def, Real.cos_neg, Real.sin_neg]; ring)]

/-- `printedDesingularizedVec` agrees with `desingularizedVec` in the first component and negates
the second component. -/
theorem printedDesingularizedVec_eq (p : ℝ × ℝ) :
    printedDesingularizedVec p = ((desingularizedVec p).1, -(desingularizedVec p).2) := by
  ext <;> [simp [printedDesingularizedVec_def, desingularizedVec_def];
    (simp [printedDesingularizedVec_def, desingularizedVec_def]; ring)]

/-- Exact proportionality `desingularizedVec p = (2 x (2 cos(2θ) - 1)) • phasePlaneVec p` on
`phasePlaneDomain`. -/
theorem desingularizedVec_eq_smul_phasePlaneVec {p : ℝ × ℝ} (hp : p ∈ phasePlaneDomain) :
    desingularizedVec p = (2 * p.1 * (2 * Real.cos (2 * p.2) - 1)) • phasePlaneVec p := by
  have hden : 2 * p.1 * (2 * Real.cos (2 * p.2) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hp.1) hp.2
  ext
  · simp [Prod.smul_fst, smul_eq_mul]
  · simp only [desingularizedVec_snd, Prod.smul_snd, smul_eq_mul, phasePlaneVec_snd,
      phaseCurvatureRate_def]
    exact (mul_div_cancel₀ _ hden).symm

/-- On `phasePlaneDomain`, `printedDesingularizedVec` reverses the vertical component relative to
`(2 x (2 cos(2θ) - 1)) • phasePlaneVec` and fails proportionality (e.g. at `(1, 0)`). -/
theorem printedDesingularizedVec_snd_eq_neg {p : ℝ × ℝ} (hp : p ∈ phasePlaneDomain) :
    (printedDesingularizedVec p).2 =
      -(2 * p.1 * (2 * Real.cos (2 * p.2) - 1)) * (phasePlaneVec p).2 := by
  rw [printedDesingularizedVec_eq, desingularizedVec_eq_smul_phasePlaneVec hp]; simp [smul_eq_mul]

theorem printedDesingularizedVec_not_proportional :
    (1, (0 : ℝ)) ∈ phasePlaneDomain ∧
      printedDesingularizedVec (1, 0) ≠
        (2 * (1 : ℝ) * (2 * Real.cos (2 * (0 : ℝ)) - 1)) • phasePlaneVec (1, 0) := by
  refine ⟨⟨one_ne_zero, by norm_num⟩, fun h ↦ ?_⟩
  have h2 := congr_arg Prod.snd h
  simp [printedDesingularizedVec_def, phasePlaneVec_def] at h2; norm_num at h2

private lemma criticalSlope_mul_three_halves : criticalSlope * (3 / 2) = Real.sqrt 3 / 2 := by
  rw [criticalSlope_def]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

@[simp, grind =]
theorem desingularizedVec_criticalPointPos : desingularizedVec criticalPointPos = (0, 0) := by
  have h2 : (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 := by ring
  ext
  · simp [desingularizedVec_def, criticalPointPos_def, h2, Real.cos_pi_div_three]
  · simp only [desingularizedVec_snd, criticalPointPos_fst, criticalPointPos_snd, h2,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, criticalSlope_mul_three_halves, sub_self,
      mul_zero]

@[simp, grind =]
theorem desingularizedVec_criticalPointNeg : desingularizedVec criticalPointNeg = (0, 0) := by
  rw [criticalPointNeg_eq_neg, desingularizedVec_neg, desingularizedVec_criticalPointPos]
  ext <;> simp

@[simp, grind =]
theorem printedDesingularizedVec_criticalPointPos :
    printedDesingularizedVec criticalPointPos = (0, 0) := by
  rw [printedDesingularizedVec_eq, desingularizedVec_criticalPointPos]; simp

@[simp, grind =]
theorem printedDesingularizedVec_criticalPointNeg :
    printedDesingularizedVec criticalPointNeg = (0, 0) := by
  rw [printedDesingularizedVec_eq, desingularizedVec_criticalPointNeg]; simp

theorem printedDesingularizedVec_eq_zero_iff {p : ℝ × ℝ} :
    printedDesingularizedVec p = (0, 0) ↔ desingularizedVec p = (0, 0) := by
  rw [printedDesingularizedVec_eq, Prod.ext_iff, Prod.ext_iff]; simp

/-- Isolation of the equilibrium `P₁` on `ball criticalPointPos (min criticalSlope (π / 6))` for
both `desingularizedVec` and `printedDesingularizedVec`. -/
theorem eq_criticalPointPos_of_desingularizedVec_eq_zero {p : ℝ × ℝ}
    (hp : p ∈ ball criticalPointPos (min criticalSlope (Real.pi / 6)))
    (h0 : desingularizedVec p = (0, 0)) : p = criticalPointPos := by
  rw [mem_ball, Prod.dist_eq] at hp
  have hx_lt : |p.1 - criticalSlope| < criticalSlope :=
    (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hθ_lt : |p.2 - Real.pi / 6| < Real.pi / 6 :=
    (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
  have hx_pos : 0 < p.1 := by linarith [(abs_lt.1 hx_lt).1]
  have hθ_Ioo : p.2 ∈ Ioo 0 (Real.pi / 3) :=
    ⟨by linarith [(abs_lt.1 hθ_lt).1], by linarith [(abs_lt.1 hθ_lt).2]⟩
  have hcos_pos : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
  have h1 := congr_arg Prod.fst h0; simp only [desingularizedVec_fst] at h1
  have h2 := congr_arg Prod.snd h0; simp only [desingularizedVec_snd] at h2
  have hcos2_eq : 2 * Real.cos (2 * p.2) - 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h1a | hcos0
    · exact (mul_eq_zero.1 h1a).resolve_left (mul_ne_zero two_ne_zero hx_pos.ne')
    · exact absurd hcos0 hcos_pos.ne'
  have hθ_eq : p.2 = Real.pi / 6 := by
    have hc : Real.cos (2 * p.2) = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
    have h2eq := Real.injOn_cos ⟨by linarith [hθ_Ioo.1], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hc
    linarith
  rw [hθ_eq, show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h2
  have hlin := (mul_eq_zero.1 h2).resolve_left (hθ_eq ▸ hcos_pos.ne')
  exact Prod.ext (by simp only [criticalPointPos_fst]; linarith [criticalSlope_mul_three_halves])
    hθ_eq

/-- Isolation of the equilibrium `P₂` on `ball criticalPointNeg (min criticalSlope (π / 6))`. -/
theorem eq_criticalPointNeg_of_desingularizedVec_eq_zero {p : ℝ × ℝ}
    (hp : p ∈ ball criticalPointNeg (min criticalSlope (Real.pi / 6)))
    (h0 : desingularizedVec p = (0, 0)) : p = criticalPointNeg := by
  have hneg_mem : -p ∈ ball criticalPointPos (min criticalSlope (Real.pi / 6)) := by
    rwa [mem_ball, ← dist_neg_neg, neg_neg, ← criticalPointNeg_eq_neg]
  have hneg0 : desingularizedVec (-p) = (0, 0) := by rw [desingularizedVec_neg, h0]; ext <;> simp
  rw [criticalPointNeg_eq_neg, ← eq_criticalPointPos_of_desingularizedVec_eq_zero hneg_mem hneg0,
    neg_neg]

/-- Jacobian matrix of `printedDesingularizedVec` at `P₁` and `P₂` (`det = -9 / 2 < 0`, saddle). -/
def printedCriticalJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -2 * Real.sqrt 3], ![-3 * Real.sqrt 3 / 4, 0]]

theorem printedCriticalJacobian_def :
    printedCriticalJacobian = Matrix.of ![![0, -2 * Real.sqrt 3], ![-3 * Real.sqrt 3 / 4, 0]] := rfl

/-- Jacobian matrix of `desingularizedVec` at `P₁` and `P₂` (`det = +9 / 2 > 0`, linear center). -/
def criticalJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -2 * Real.sqrt 3], ![3 * Real.sqrt 3 / 4, 0]]

theorem criticalJacobian_def :
    criticalJacobian = Matrix.of ![![0, -2 * Real.sqrt 3], ![3 * Real.sqrt 3 / 4, 0]] := rfl

theorem trace_printedCriticalJacobian : Matrix.trace printedCriticalJacobian = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, printedCriticalJacobian_def]

theorem det_printedCriticalJacobian : Matrix.det printedCriticalJacobian = -9 / 2 := by
  rw [printedCriticalJacobian_def, Matrix.det_fin_two_of]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem det_printedCriticalJacobian_neg : Matrix.det printedCriticalJacobian < 0 := by
  rw [det_printedCriticalJacobian]; norm_num

theorem trace_criticalJacobian : Matrix.trace criticalJacobian = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, criticalJacobian_def]

theorem det_criticalJacobian : Matrix.det criticalJacobian = 9 / 2 := by
  rw [criticalJacobian_def, Matrix.det_fin_two_of]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem det_criticalJacobian_pos : 0 < Matrix.det criticalJacobian := by
  rw [det_criticalJacobian]; norm_num

private lemma fderiv_odd_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f) (hodd : ∀ x, f (-x) = -f x) (p : E) :
    fderiv ℝ f (-p) = fderiv ℝ f p := by
  have hd_p' : HasFDerivAt f (fderiv ℝ f p) (-(-p)) := by
    simpa only [neg_neg] using (hf p).hasFDerivAt
  have hd_comp : HasFDerivAt (fun q ↦ -f (-q)) (fderiv ℝ f p) (-p) :=
    (hd_p'.comp (-p) (-ContinuousLinearMap.id ℝ E).hasFDerivAt).neg.congr_fderiv (by ext v; simp)
  rw [show (fun q ↦ -f (-q)) = f from funext fun q ↦ by rw [hodd, neg_neg]] at hd_comp
  exact hd_comp.fderiv

private lemma hasDerivAt_desing_line (w : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ desingularizedVec (criticalPointPos + t • w))
      (-2 * Real.sqrt 3 * w.2, 3 * Real.sqrt 3 / 4 * w.1) 0 := by
  have h2π6 : (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 := by ring
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x : ℝ → ℝ := fun t ↦ criticalSlope + t * w.1
  let θ : ℝ → ℝ := fun t ↦ Real.pi / 6 + t * w.2
  have hx : HasDerivAt x w.1 0 := ((hasDerivAt_const (0 : ℝ) criticalSlope).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const w.1)).congr_deriv (by simp)
  have hθ : HasDerivAt θ w.2 0 := ((hasDerivAt_const (0 : ℝ) (Real.pi / 6)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const w.2)).congr_deriv (by simp)
  have h2θ : HasDerivAt (fun t ↦ 2 * θ t) (2 * w.2) 0 := hθ.const_mul 2
  have hcθ := hθ.cos; have hc2θ := h2θ.cos; have hs2θ := h2θ.sin
  have hd1 := (((hx.const_mul 2).fun_mul ((hc2θ.const_mul 2).sub_const 1)).fun_mul hcθ)
  have hd2 := hcθ.fun_mul ((hx.fun_mul ((hasDerivAt_const 0 (2 : ℝ)).fun_sub hc2θ)).fun_sub hs2θ)
  have heq : (fun t : ℝ ↦ desingularizedVec (criticalPointPos + t • w)) =
      fun t : ℝ ↦ (2 * x t * (2 * Real.cos (2 * θ t) - 1) * Real.cos (θ t),
        Real.cos (θ t) * (x t * (2 - Real.cos (2 * θ t)) - Real.sin (2 * θ t))) := by
    ext t <;> simp [desingularizedVec_def, criticalPointPos_def, x, θ, mul_assoc]
  rw [heq]
  refine (HasDerivAt.prodMk hd1 hd2).congr_deriv ?_
  simp only [x, θ, zero_mul, add_zero, h2π6, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Real.cos_pi_div_three, Real.sin_pi_div_three, criticalSlope_def]
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  ext
  · dsimp only; field_simp [hne]; ring
  · dsimp only; field_simp [hne]; ring_nf; rw [hs3]; ring

/-- Exact linearization of `desingularizedVec` at `P₁`, matching `criticalJacobian`
(`trace = 0`, `det = +9 / 2 > 0`, linear center). -/
theorem fderiv_desingularizedVec_criticalPointPos (v : ℝ × ℝ) :
    fderiv ℝ desingularizedVec criticalPointPos v =
      (criticalJacobian 0 0 * v.1 + criticalJacobian 0 1 * v.2,
        criticalJacobian 1 0 * v.1 + criticalJacobian 1 1 * v.2) := by
  let g : ℝ → ℝ × ℝ := fun t ↦ criticalPointPos + t • v
  have hg : HasDerivAt g v 0 := ((hasDerivAt_const (0 : ℝ) criticalPointPos).add
    ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv (by simp)
  have hdf : HasFDerivAt desingularizedVec (fderiv ℝ desingularizedVec criticalPointPos) (g 0) := by
    simpa only [g, zero_smul, add_zero] using
      ((contDiff_desingularizedVec.differentiable (by norm_num)) criticalPointPos).hasFDerivAt
  have hline : HasDerivAt (fun t ↦ desingularizedVec (g t))
      (fderiv ℝ desingularizedVec criticalPointPos v) 0 := hdf.comp_hasDerivAt 0 hg
  rw [hline.unique (hasDerivAt_desing_line v)]; simp [criticalJacobian_def]

/-- Exact linearization of `desingularizedVec` at `P₂ = -P₁`, identical to `criticalJacobian`. -/
theorem fderiv_desingularizedVec_criticalPointNeg (v : ℝ × ℝ) :
    fderiv ℝ desingularizedVec criticalPointNeg v =
      (criticalJacobian 0 0 * v.1 + criticalJacobian 0 1 * v.2,
        criticalJacobian 1 0 * v.1 + criticalJacobian 1 1 * v.2) := by
  rw [criticalPointNeg_eq_neg,
    fderiv_odd_eq (contDiff_desingularizedVec.differentiable (by norm_num)) desingularizedVec_neg,
    fderiv_desingularizedVec_criticalPointPos]

/-- The square of `fderiv ℝ desingularizedVec criticalPointPos` equals `-(9 / 2) • id`, confirming
purely imaginary eigenvalues `±i · 3 / √2`. -/
theorem fderiv_desingularizedVec_sq_criticalPointPos (v : ℝ × ℝ) :
    fderiv ℝ desingularizedVec criticalPointPos
        (fderiv ℝ desingularizedVec criticalPointPos v) = -(9 / 2 : ℝ) • v := by
  rw [fderiv_desingularizedVec_criticalPointPos, fderiv_desingularizedVec_criticalPointPos]
  simp only [criticalJacobian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, zero_add, add_zero]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination -3 / 2 * v.1 * hs3
  · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -3 / 2 * v.2 * hs3

/-- The square of `fderiv ℝ desingularizedVec criticalPointNeg` equals `-(9 / 2) • id`, confirming
purely imaginary eigenvalues `±i · 3 / √2` at `P₂`. -/
theorem fderiv_desingularizedVec_sq_criticalPointNeg (v : ℝ × ℝ) :
    fderiv ℝ desingularizedVec criticalPointNeg
        (fderiv ℝ desingularizedVec criticalPointNeg v) = -(9 / 2 : ℝ) • v := by
  rw [criticalPointNeg_eq_neg,
    fderiv_odd_eq (contDiff_desingularizedVec.differentiable (by norm_num)) desingularizedVec_neg,
    fderiv_desingularizedVec_sq_criticalPointPos]

/-- Exact linearization of `printedDesingularizedVec` at `P₁`, matching `printedCriticalJacobian`
(`trace = 0`, `det = -9 / 2 < 0`). -/
theorem fderiv_printedDesingularizedVec_criticalPointPos (v : ℝ × ℝ) :
    fderiv ℝ printedDesingularizedVec criticalPointPos v =
      (printedCriticalJacobian 0 0 * v.1 + printedCriticalJacobian 0 1 * v.2,
        printedCriticalJacobian 1 0 * v.1 + printedCriticalJacobian 1 1 * v.2) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have heq : printedDesingularizedVec = S ∘ desingularizedVec := by
    ext p <;> simp [S, printedDesingularizedVec_eq]
  have hd : HasFDerivAt printedDesingularizedVec
      (S.comp (fderiv ℝ desingularizedVec criticalPointPos)) criticalPointPos := by
    rw [heq]; exact S.hasFDerivAt.comp criticalPointPos
      ((contDiff_desingularizedVec.differentiable (by norm_num)) criticalPointPos).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, fderiv_desingularizedVec_criticalPointPos]
  ext <;> [simp [S, criticalJacobian_def, printedCriticalJacobian_def];
    (simp [S, criticalJacobian_def, printedCriticalJacobian_def]; ring)]

/-- Exact linearization of `printedDesingularizedVec` at `P₂ = -P₁`. -/
theorem fderiv_printedDesingularizedVec_criticalPointNeg (v : ℝ × ℝ) :
    fderiv ℝ printedDesingularizedVec criticalPointNeg v =
      (printedCriticalJacobian 0 0 * v.1 + printedCriticalJacobian 0 1 * v.2,
        printedCriticalJacobian 1 0 * v.1 + printedCriticalJacobian 1 1 * v.2) := by
  rw [criticalPointNeg_eq_neg,
    fderiv_odd_eq (contDiff_printedDesingularizedVec.differentiable (by norm_num))
      printedDesingularizedVec_neg, fderiv_printedDesingularizedVec_criticalPointPos]

/-- Saddle counterexample for `printedDesingularizedVec`: its linearization at `P₁` admits explicit
nonzero real eigenvectors with opposite-sign eigenvalues `±3 / √2`, proving that `P₁` and `P₂` are
hyperbolic saddles rather than centers in the verbatim system. -/
theorem printedDesingularizedVec_saddle_eigenvectors :
    let v_pos : ℝ × ℝ := (2 * Real.sqrt 2, -Real.sqrt 3)
    let v_neg : ℝ × ℝ := (2 * Real.sqrt 2, Real.sqrt 3)
    v_pos ≠ 0 ∧ v_neg ≠ 0 ∧ 0 < 3 / Real.sqrt 2 ∧
      fderiv ℝ printedDesingularizedVec criticalPointPos v_pos = (3 / Real.sqrt 2) • v_pos ∧
      fderiv ℝ printedDesingularizedVec criticalPointPos v_neg = -(3 / Real.sqrt 2) • v_neg := by
  dsimp only
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨fun h ↦ by have := congr_arg Prod.fst h; simp at this,
    fun h ↦ by have := congr_arg Prod.fst h; simp at this, by positivity, ?_, ?_⟩
  · rw [fderiv_printedDesingularizedVec_criticalPointPos]
    ext <;> simp only [printedCriticalJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hne2] <;> nlinarith [hs2, hs3]
  · rw [fderiv_printedDesingularizedVec_criticalPointPos]
    ext <;> simp only [printedCriticalJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hne2] <;> nlinarith [hs2, hs3]

/-- Saddle counterexample for `printedDesingularizedVec` at `P₂`: its linearization at `P₂` admits
the same explicit nonzero real eigenvectors with opposite-sign eigenvalues `±3 / √2`. -/
theorem printedDesingularizedVec_saddle_eigenvectors_neg :
    let v_pos : ℝ × ℝ := (2 * Real.sqrt 2, -Real.sqrt 3)
    let v_neg : ℝ × ℝ := (2 * Real.sqrt 2, Real.sqrt 3)
    v_pos ≠ 0 ∧ v_neg ≠ 0 ∧ 0 < 3 / Real.sqrt 2 ∧
      fderiv ℝ printedDesingularizedVec criticalPointNeg v_pos = (3 / Real.sqrt 2) • v_pos ∧
      fderiv ℝ printedDesingularizedVec criticalPointNeg v_neg =
        -(3 / Real.sqrt 2) • v_neg := by
  dsimp only
  rw [criticalPointNeg_eq_neg,
    fderiv_odd_eq (contDiff_printedDesingularizedVec.differentiable (by norm_num))
      printedDesingularizedVec_neg]
  exact printedDesingularizedVec_saddle_eigenvectors

end Papers.arxiv_2605_11641
