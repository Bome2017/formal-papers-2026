module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.LyapunovSufficiency
public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Examples and Applications of Extinction-Based Fixed-Time ISS

This module formalizes the compiled examples, impossibility lemma, and applications illustrating
extinction-based fixed-time input-to-state stability (FxT-ISS):

1. Perturbed Newton method for positive-definite quadratic objectives: additive FxT-ISS Lyapunov
   function, FxT-ISS, and impossibility of any implication-form FxT-ISS Lyapunov function (even
   discontinuous).
2. Perturbed projected gradient descent onto a nonempty closed convex set via
   `TauCeti.IsConvexProj`.
3. Fixed-time optimization of strongly convex smooth functions under an inverse-gradient oracle,
   including the general gradient bijectivity and inverse-Lipschitz theorem
   `grad_bijective_and_inv_lipschitz` and the two-power dissipation specialization.
4. Planar rotational system with saturated radial state-feedback, proved FxT-ISS via joint
   continuity of the closed-loop dynamics and the implication-form Lyapunov criterion.

## Main declarations

- `quadMap`, `quadObjective`, `quadMinimizer`, `perturbedNewtonMap`: quadratic objective and
  perturbed Newton iteration on $\mathbb{R}^n$.
- `hasGradientAt_quadObjective`, `isMinOn_quadObjective_iff`, `existsUnique_isMinOn_quadObjective`:
  gradient and unique minimizer of a positive-definite quadratic objective.
- `perturbedNewton_isFxTISSLyapunov`, `perturbedNewton_isFxTISS`: additive FxT-ISS Lyapunov
  function and FxT-ISS of the perturbed Newton iteration.
- `not_exists_implication_lyapunov_perturbedNewton`: impossibility of an implication-form FxT-ISS
  Lyapunov function for the perturbed Newton iteration.
- `hasGradientAt_half_norm_sub_sq`, `isMinOn_half_norm_sub_sq_proj`, `projGradMap`,
  `projGradMap_isFxTISSLyapunov`, `projGradMap_isFxTISS`, `exists_projGradMap_isFxTISS`: FxT-ISS
  of perturbed projected gradient descent.
- `gradInv`, `grad_bijective_and_inv_lipschitz`: bijectivity and global $(1/\mu)$-Lipschitz
  continuity of the inverse gradient of a $\mu$-strongly convex differentiable function.
- `radialShrink`, `inverseGradMap`, `inverseGrad_isFxTISSLyapunov`, `inverseGrad_isFxTISS`,
  `inverseGrad_twoPower_isFxTISS`: FxT-ISS of the inverse-gradient radial-contraction algorithm.
- `rot2D`, `planarRadialMap`, `continuous_planarRadialMap`, `planarRadialMap_isFxTISSLyapunov`,
  `planarRadialMap_isFxTISS`: planar rotational system with saturated radial state-feedback.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section III.A, Example 1,
  Remark 1, and Lemma 2 (, proof in Section V.C):
  `quadMap`, `quadObjective`, `quadMinimizer`, `perturbedNewtonMap`,
  `hasGradientAt_quadObjective`, `isMinOn_quadObjective_iff`,
  `existsUnique_isMinOn_quadObjective`, `perturbedNewton_isFxTISSLyapunov`,
  `perturbedNewton_isFxTISS`, `not_exists_implication_lyapunov_perturbedNewton`.
- Section III.B.1: `hasGradientAt_half_norm_sub_sq`,
  `isMinOn_half_norm_sub_sq_proj`, `projGradMap`, `projGradMap_isFxTISSLyapunov`,
  `projGradMap_isFxTISS`, `exists_projGradMap_isFxTISS`.
- Section III.B.2:
  `gradInv`, `grad_bijective_and_inv_lipschitz`, `radialShrink`, `inverseGradMap`,
  `inverseGrad_isFxTISSLyapunov`, `inverseGrad_isFxTISS`, `inverseGrad_twoPower_isFxTISS`.
- Section III.B.3 (Planar System with Radial State-Feedback): `rot2D`, `planarRadialMap`,
  `continuous_planarRadialMap`, `planarRadialMap_isFxTISSLyapunov`, `planarRadialMap_isFxTISS`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_00657

/-! ## Perturbed Newton Method and Implication-Form Impossibility -/

/-- Matrix multiplication acting on `EuclideanSpace ℝ (Fin n)`. -/
def quadMap {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Q.mulVec (WithLp.ofLp x))

theorem quadMap_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadMap Q x = WithLp.toLp 2 (Q.mulVec (WithLp.ofLp x)) := by rfl

@[simp]
theorem quadMap_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quadMap Q x i = Q.mulVec (WithLp.ofLp x) i := by rfl

@[simp]
theorem quadMap_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadMap Q 0 = 0 := by
  ext i
  simp [quadMap_apply]

theorem quadMap_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadMap Q (x + y) = quadMap Q x + quadMap Q y := by
  ext i
  simp [quadMap_apply, Matrix.mulVec_add]

theorem quadMap_sub {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadMap Q (x - y) = quadMap Q x - quadMap Q y := by
  ext i
  simp [quadMap_apply, Matrix.mulVec_sub]

theorem quadMap_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadMap Q (-x) = -quadMap Q x := by
  ext i
  simp [quadMap_apply, Matrix.mulVec_neg]

theorem quadMap_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadMap Q (r • x) = r • quadMap Q x := by
  ext i
  simp [quadMap_apply, Matrix.mulVec_smul]

theorem quadMap_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadMap (P * Q) x = quadMap P (quadMap Q x) := by
  ext i
  rw [quadMap_apply, quadMap_apply, quadMap_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

@[simp]
theorem quadMap_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadMap (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [quadMap_apply]

/-- Linear map corresponding to `quadMap Q`. -/
def quadLinearMap {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := quadMap Q
  map_add' := quadMap_add Q
  map_smul' := quadMap_smul Q

theorem inner_quadMap_eq_dotProduct {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, quadMap Q y⟫_ℝ = star (WithLp.ofLp x) ⬝ᵥ Q.mulVec (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, quadMap_apply, dotProduct, Pi.star_apply,
    star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem inner_quadMap_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪quadMap Q x, y⟫_ℝ = ⟪x, quadMap Q y⟫_ℝ := by
  have hT : Q.transpose = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  rw [real_inner_comm, inner_quadMap_eq_dotProduct, inner_quadMap_eq_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- Quadratic objective $f(x) = \frac{1}{2} \langle x, Q x \rangle + \langle b, x \rangle + c$. -/
noncomputable def quadObjective {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, quadMap Q x⟫_ℝ + ⟪b, x⟫_ℝ + c

theorem quadObjective_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObjective Q b c x = (1 / 2 : ℝ) * ⟪x, quadMap Q x⟫_ℝ + ⟪b, x⟫_ℝ + c := by rfl

@[simp]
theorem quadObjective_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObjective Q b c x = (1 / 2 : ℝ) * ⟪x, quadMap Q x⟫_ℝ + ⟪b, x⟫_ℝ + c := by rfl

/-- Minimizer $x^\star = -Q^{-1} b$ of the quadratic objective associated with `(Q, b)`. -/
noncomputable def quadMinimizer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(quadMap Q⁻¹ b)

theorem quadMinimizer_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    quadMinimizer Q b = -(quadMap Q⁻¹ b) := by rfl

/-- For positive-definite `Q`, $x^\star = -Q^{-1} b$ satisfies $Q x^\star + b = 0$. -/
theorem quadMap_quadMinimizer_add {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    quadMap Q (quadMinimizer Q b) + b = 0 := by
  have hdet : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  rw [quadMinimizer_def, quadMap_neg, ← quadMap_mul, Matrix.mul_nonsing_inv Q hdet, quadMap_one]
  exact neg_add_cancel b

/-- Gradient of the quadratic objective $f(x) = \frac{1}{2}\langle x, Q x\rangle + \langle b, x
\rangle + c$ at `x` for positive-definite `Q` is $Q x + b$. -/
theorem hasGradientAt_quadObjective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObjective Q b c) (quadMap Q x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (quadLinearMap Q).toContinuousLinearMap
  have hL_apply : ∀ y, L y = quadMap Q y := fun _ ↦ rfl
  have hinner := (hasFDerivAt_id x).inner ℝ L.hasFDerivAt
  have hlin : HasFDerivAt (fun y ↦ ⟪b, y⟫_ℝ) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have htot := ((hinner.const_mul (1 / 2 : ℝ)).add hlin).add_const c
  convert htot using 1
  · ext v
    simp [quadObjective_apply, hL_apply]
  · ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul, hL_apply]
    rw [inner_add_left, ← inner_quadMap_symm hQ.isHermitian, real_inner_comm v (quadMap Q x)]
    ring

/-- Quadratic completion identity around the minimizer $x^\star = -Q^{-1} b$. -/
theorem quadObjective_sub_minimizer {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    quadObjective Q b c y - quadObjective Q b c (quadMinimizer Q b) =
      (1 / 2 : ℝ) * ⟪y - quadMinimizer Q b, quadMap Q (y - quadMinimizer Q b)⟫_ℝ := by
  set xstar := quadMinimizer Q b
  have hb : b = -quadMap Q xstar := eq_neg_of_add_eq_zero_right (quadMap_quadMinimizer_add hQ b)
  simp only [quadObjective_apply, quadMap_sub, inner_sub_left, inner_sub_right]
  rw [← inner_quadMap_symm hQ.isHermitian xstar y, hb, inner_neg_left, inner_neg_left,
    real_inner_comm (quadMap Q xstar) y, real_inner_comm (quadMap Q xstar) xstar]
  ring

/-- For positive-definite `Q`, $x^\star = -Q^{-1} b$ is a global minimizer of `quadObjective Q b c`.
-/
theorem isMinOn_quadObjective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    IsMinOn (quadObjective Q b c) Set.univ (quadMinimizer Q b) := by
  rw [isMinOn_iff]
  intro y _
  have hsub := quadObjective_sub_minimizer hQ b c y
  have hnonneg : 0 ≤ ⟪y - quadMinimizer Q b, quadMap Q (y - quadMinimizer Q b)⟫_ℝ := by
    rw [inner_quadMap_eq_dotProduct]
    exact hQ.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp (y - quadMinimizer Q b))
  linarith

/-- Characterization of global minimizers of a positive-definite quadratic objective:
$x^\star = -Q^{-1} b$ is the unique global minimizer. -/
theorem isMinOn_quadObjective_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadObjective Q b c) Set.univ y ↔ y = quadMinimizer Q b := by
  constructor
  · intro hy
    by_contra hne
    have hdiff : WithLp.ofLp (y - quadMinimizer Q b) ≠ 0 := by
      intro h0
      apply hne
      apply sub_eq_zero.mp
      exact (WithLp.ofLp_injective 2) h0
    have hpos : 0 < ⟪y - quadMinimizer Q b, quadMap Q (y - quadMinimizer Q b)⟫_ℝ := by
      rw [inner_quadMap_eq_dotProduct]
      exact hQ.dotProduct_mulVec_pos hdiff
    have hsub := quadObjective_sub_minimizer hQ b c y
    have hle : quadObjective Q b c y ≤ quadObjective Q b c (quadMinimizer Q b) := hy trivial
    linarith
  · rintro rfl
    exact isMinOn_quadObjective hQ b c

/-- A positive-definite quadratic objective has a unique global minimizer on $\mathbb{R}^n$. -/
theorem existsUnique_isMinOn_quadObjective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∃! xstar : EuclideanSpace ℝ (Fin n), IsMinOn (quadObjective Q b c) Set.univ xstar :=
  ⟨quadMinimizer Q b, isMinOn_quadObjective hQ b c,
    fun y hy ↦ (isMinOn_quadObjective_iff hQ b c y).mp hy⟩

/-- Perturbed Newton iteration $x^+ = x - Q^{-1}(Q x + b) + u$ for the quadratic objective
associated with `(Q, b)`. -/
noncomputable def perturbedNewtonMap {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - quadMap Q⁻¹ (quadMap Q x + b) + u

theorem perturbedNewtonMap_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x u : EuclideanSpace ℝ (Fin n)) :
    perturbedNewtonMap Q b x u = x - quadMap Q⁻¹ (quadMap Q x + b) + u := by rfl

/-- Reduction of the perturbed Newton step to $x^+ = x^\star + u$ for positive-definite `Q`. -/
theorem perturbedNewtonMap_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b x u : EuclideanSpace ℝ (Fin n)) :
    perturbedNewtonMap Q b x u = quadMinimizer Q b + u := by
  have hdet : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  rw [perturbedNewtonMap_def, quadMinimizer_def, quadMap_add, ← quadMap_mul,
    Matrix.nonsing_inv_mul Q hdet, quadMap_one]
  abel

/-- The Euclidean distance $V(x) = \|x - x^\star\|$ is an extinction-based FxT-ISS Lyapunov
function for the perturbed Newton iteration relative to $\{x^\star\}$. -/
theorem perturbedNewton_isFxTISSLyapunov {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsFxTISSLyapunov (perturbedNewtonMap Q b) {quadMinimizer Q b}
      (fun x ↦ ‖x - quadMinimizer Q b‖) := by
  refine isFxTISSLyapunov_iff.mpr
    ⟨(continuous_id.sub continuous_const).norm, fun x ↦ norm_nonneg _,
      1, id, id, id, (fun s : ℝ ↦ s), ODE.isClassKInf_id, ODE.isClassKInf_id, ODE.isClassKInf_id,
      memFxTExtinction_id, fun x ↦ ?_, fun x u ↦ ?_⟩
  · rw [Metric.infDist_singleton, dist_eq_norm]
    exact ⟨le_rfl, le_rfl⟩
  · rw [perturbedNewtonMap_eq hQ b x u, add_sub_cancel_left, min_self]
    simp only [id_eq]
    linarith

/-- The perturbed Newton iteration is fixed-time input-to-state stable relative to $\{x^\star\}$. -/
theorem perturbedNewton_isFxTISS {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsFxTISS (perturbedNewtonMap Q b) {quadMinimizer Q b} :=
  isFxTISS_of_isFxTISSLyapunov (perturbedNewton_isFxTISSLyapunov hQ b)

/-- Impossibility of an implication-form FxT-ISS Lyapunov function (even discontinuous) for the
perturbed Newton iteration in positive dimension $n \ge 1$. -/
theorem not_exists_implication_lyapunov_perturbedNewton {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    ¬ ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (α₁ α₂ φ ψ : ℝ → ℝ) (M : ℕ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf φ ∧
      MemFxTExtinction M ψ ∧
      (∀ x, α₁ (infDist x {quadMinimizer Q b}) ≤ V x ∧
        V x ≤ α₂ (infDist x {quadMinimizer Q b})) ∧
      (∀ x u, φ ‖u‖ ≤ V x →
        V (perturbedNewtonMap Q b x u) - V x ≤ -min (ψ (V x)) (V x)) := by
  rintro ⟨V, α₁, α₂, φ, ψ, M, hα₁, hα₂, hφ, hψ, hbounds, himp⟩
  obtain ⟨ε, hε, _, hsmall⟩ := hψ.exists_deadZone
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  obtain ⟨δ₁, hδ₁, hα₂_lt⟩ := hα₂.isClassK.exists_pos_forall_lt hε
  let t : ℝ := δ₁ / 2
  have ht_pos : 0 < t := half_pos hδ₁
  have ht_mem : t ∈ Ico (0 : ℝ) δ₁ := ⟨ht_pos.le, half_lt_self hδ₁⟩
  let xbar : EuclideanSpace ℝ (Fin n) := quadMinimizer Q b + t • e
  have hxbar_dist : infDist xbar {quadMinimizer Q b} = t := by
    rw [Metric.infDist_singleton, dist_eq_norm]
    simp [xbar, norm_smul, abs_of_pos ht_pos, he_norm]
  have hVxbar_pos : 0 < V xbar := by
    have h1 := (hbounds xbar).1
    rw [hxbar_dist] at h1
    exact (hα₁.isClassK.pos ht_pos).trans_le h1
  have hVxbar_lt : V xbar < ε := by
    have h2 := (hbounds xbar).2
    rw [hxbar_dist] at h2
    exact h2.trans_lt (hα₂_lt t ht_mem)
  obtain ⟨δ₂, hδ₂, hφ_lt⟩ := hφ.isClassK.exists_pos_forall_lt hVxbar_pos
  let s : ℝ := δ₂ / 2
  have hs_pos : 0 < s := half_pos hδ₂
  have hs_mem : s ∈ Ico (0 : ℝ) δ₂ := ⟨hs_pos.le, half_lt_self hδ₂⟩
  let ubar : EuclideanSpace ℝ (Fin n) := s • e
  have hubar_norm : ‖ubar‖ = s := by
    simp [ubar, norm_smul, abs_of_pos hs_pos, he_norm]
  have hprem : φ ‖ubar‖ ≤ V xbar := by
    rw [hubar_norm]
    exact (hφ_lt s hs_mem).le
  have hmin_eq : min (ψ (V xbar)) (V xbar) = V xbar :=
    min_eq_right (hsmall (V xbar) hVxbar_pos.le hVxbar_lt.le)
  have hdiss := himp xbar ubar hprem
  rw [hmin_eq] at hdiss
  have hVnext_le : V (perturbedNewtonMap Q b xbar ubar) ≤ 0 := by linarith
  have hnext_dist : infDist (perturbedNewtonMap Q b xbar ubar) {quadMinimizer Q b} = s := by
    rw [perturbedNewtonMap_eq hQ b xbar ubar, Metric.infDist_singleton, dist_eq_norm,
      add_sub_cancel_left, hubar_norm]
  have hVnext_pos : 0 < V (perturbedNewtonMap Q b xbar ubar) := by
    have h1 := (hbounds (perturbedNewtonMap Q b xbar ubar)).1
    rw [hnext_dist] at h1
    exact (hα₁.isClassK.pos hs_pos).trans_le h1
  linarith

/-! ## FxT-ISS of Perturbed Projected Gradient Descent -/

/-- Gradient of the squared-distance objective $f(x) = \frac{1}{2}\|x - a\|^2$ at `x` is $x - a$.
-/
theorem hasGradientAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a x : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) (x - a) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsub : HasFDerivAt (fun y : H ↦ y - a) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const a
  have hsq := hsub.inner ℝ hsub
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  have hfun : (fun y : H ↦ (1 / 2 : ℝ) * ⟪y - a, y - a⟫_ℝ) =
      fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2 := by
    ext y
    rw [real_inner_self_eq_norm_sq]
  rw [hfun] at hhalf
  convert hhalf using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm v (x - a)]
  ring

/-- The Euclidean projection `P a` minimizes $f(x) = \frac{1}{2}\|x - a\|^2$ over `C`. -/
theorem isMinOn_half_norm_sub_sq_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P) (a : H) :
    IsMinOn (fun x : H ↦ (1 / 2 : ℝ) * ‖x - a‖ ^ 2) C (P a) := by
  rw [isMinOn_iff]
  intro y hy
  have hsplit : y - a = (y - P a) + (P a - a) := by abel
  have hnorm : ‖y - a‖ ^ 2 =
      ‖y - P a‖ ^ 2 - 2 * ⟪a - P a, y - P a⟫_ℝ + ‖P a - a‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
    have hneg : ⟪y - P a, P a - a⟫_ℝ = -⟪a - P a, y - P a⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    rw [hneg]
    ring
  have hinner : ⟪a - P a, y - P a⟫_ℝ ≤ 0 := hP.inner_nonpos a hy
  have hsq : 0 ≤ ‖y - P a‖ ^ 2 := sq_nonneg _
  linarith

/-- Uniqueness of the constrained minimizer of $f(x) = \frac{1}{2}\|x - a\|^2$ over `C`:
`y ∈ C` minimizes `f` on `C` if and only if `y = P a`. -/
theorem isMinOn_half_norm_sub_sq_proj_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P) (a : H)
    {y : H} (hy : y ∈ C) :
    IsMinOn (fun x : H ↦ (1 / 2 : ℝ) * ‖x - a‖ ^ 2) C y ↔ y = P a := by
  constructor
  · intro hmin
    have hsplit : y - a = (y - P a) + (P a - a) := by abel
    have hnorm : ‖y - a‖ ^ 2 =
        ‖y - P a‖ ^ 2 - 2 * ⟪a - P a, y - P a⟫_ℝ + ‖P a - a‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
      have hneg : ⟪y - P a, P a - a⟫_ℝ = -⟪a - P a, y - P a⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      rw [hneg]
      ring
    have hinner : ⟪a - P a, y - P a⟫_ℝ ≤ 0 := hP.inner_nonpos a hy
    have hle : (1 / 2 : ℝ) * ‖y - a‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖P a - a‖ ^ 2 := hmin (hP.mem a)
    have hsq_le : ‖y - P a‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖y - P a‖ = 0 := by nlinarith [norm_nonneg (y - P a)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    exact isMinOn_half_norm_sub_sq_proj hP a

/-- Perturbed projected gradient map $x^+ = \Pi_C(x - (x - a) + u)$ for $f(x) = \frac{1}{2}
\|x - a\|^2$. -/
def projGradMap {H : Type*} [AddCommGroup H] (P : H → H) (a x u : H) : H :=
  P (x - (x - a) + u)

theorem projGradMap_def {H : Type*} [AddCommGroup H] (P : H → H) (a x u : H) :
    projGradMap P a x u = P (x - (x - a) + u) := by rfl

theorem projGradMap_eq {H : Type*} [AddCommGroup H] (P : H → H) (a x u : H) :
    projGradMap P a x u = P (a + u) := by
  rw [projGradMap_def, sub_sub_cancel]

/-- The distance $V(x) = \|x - \Pi_C(a)\|$ is an extinction-based FxT-ISS Lyapunov function for
the perturbed projected gradient map relative to $\{\Pi_C(a)\}$. -/
theorem projGradMap_isFxTISSLyapunov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P) (a : H) :
    IsFxTISSLyapunov (projGradMap P a) {P a} (fun x ↦ ‖x - P a‖) := by
  refine isFxTISSLyapunov_iff.mpr
    ⟨(continuous_id.sub continuous_const).norm, fun x ↦ norm_nonneg _,
      1, id, id, id, (fun s : ℝ ↦ s), ODE.isClassKInf_id, ODE.isClassKInf_id, ODE.isClassKInf_id,
      memFxTExtinction_id, fun x ↦ ?_, fun x u ↦ ?_⟩
  · rw [Metric.infDist_singleton, dist_eq_norm]
    exact ⟨le_rfl, le_rfl⟩
  · have hnonexp : ‖P (a + u) - P a‖ ≤ ‖u‖ := by
      have h := hP.lipschitzWith.dist_le_mul (a + u) a
      simpa [dist_eq_norm] using h
    rw [projGradMap_eq, min_self]
    simp only [id_eq]
    linarith

/-- Perturbed projected gradient descent is fixed-time input-to-state stable relative to
$\{\Pi_C(a)\}$. -/
theorem projGradMap_isFxTISS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P) (a : H) :
    IsFxTISS (projGradMap P a) {P a} :=
  isFxTISS_of_isFxTISSLyapunov (projGradMap_isFxTISSLyapunov hP a)

/-- For any nonempty closed convex set `C` in a real Hilbert space and target point `a`, there
exists a Euclidean projection `P` onto `C` such that `P a` is the unique constrained minimizer of
$x \mapsto \frac{1}{2}\|x - a\|^2$ on `C` and the perturbed projected gradient map is FxT-ISS
relative to $\{P a\}$. -/
theorem exists_projGradMap_isFxTISS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (a : H) :
    ∃ P : H → H, TauCeti.IsConvexProj C P ∧
      IsMinOn (fun x : H ↦ (1 / 2 : ℝ) * ‖x - a‖ ^ 2) C (P a) ∧
      IsFxTISS (projGradMap P a) {P a} := by
  obtain ⟨P, hP⟩ := TauCeti.exists_isConvexProj hC_ne hC_closed hC_conv
  exact ⟨P, hP, isMinOn_half_norm_sub_sq_proj hP a, projGradMap_isFxTISS hP a⟩

/-! ## Strongly Convex Inverse-Gradient Oracle and Radial Contraction -/

/-- Inverse of a gradient operator $G : H \to H$, defined via `Function.invFun`. -/
noncomputable def gradInv {H : Type*} [Nonempty H] (G : H → H) : H → H :=
  Function.invFun G

theorem gradInv_def {H : Type*} [Nonempty H] (G : H → H) :
    gradInv G = Function.invFun G := by rfl

/-- Strong convexity of `f` with modulus $\mu$ implies the lower Lipschitz bound
$\mu \|x - y\| \le \|G(x) - G(y)\|$ for its gradient $G = \nabla f$. -/
theorem mul_norm_sub_le_norm_grad_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {G : H → H} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hG : ∀ x, HasGradientAt f (G x) x) (x y : H) :
    μ * ‖x - y‖ ≤ ‖G x - G y‖ := by
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hG z)).mp hf y trivial x trivial
  have hcs : ⟪G x - G y, x - y⟫_ℝ ≤ ‖G x - G y‖ * ‖x - y‖ := real_inner_le_norm _ _
  have hsq : μ * ‖x - y‖ ^ 2 ≤ ‖G x - G y‖ * ‖x - y‖ := hmono.trans hcs
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have hmul : (μ * ‖x - y‖) * ‖x - y‖ ≤ ‖G x - G y‖ * ‖x - y‖ := by
      simpa [sq, mul_assoc] using hsq
    exact le_of_mul_le_mul_right hmul hpos

/-- Bijectivity and global $(1/\mu)$-Lipschitz inverse of the gradient of a $\mu$-strongly convex
differentiable function on a finite-dimensional real inner product space. -/
theorem grad_bijective_and_inv_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {G : H → H} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (hG : ∀ x, HasGradientAt f (G x) x) :
    Function.Bijective G ∧
      (∀ x y : H, μ * ‖x - y‖ ≤ ‖G x - G y‖) ∧
      (∀ z : H, G (gradInv G z) = z) ∧
      (∀ x : H, gradInv G (G x) = x) ∧
      (∀ z₁ z₂ : H, ‖gradInv G z₁ - gradInv G z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖) := by
  have hlower : ∀ x y : H, μ * ‖x - y‖ ≤ ‖G x - G y‖ :=
    mul_norm_sub_le_norm_grad_sub hf hG
  have hinj : Function.Injective G := fun x y hxy ↦ by
    have h := hlower x y
    rw [hxy, sub_self, norm_zero] at h
    have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right h hμ
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  have hmono_f := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hG z)).mp hf
  have hsurj : Function.Surjective G := fun y ↦ by
    let fy : H → ℝ := fun x ↦ f x - ⟪y, x⟫_ℝ
    have hGy : ∀ x, HasGradientAt fy (G x - y) x := fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      have hfx : HasFDerivAt f (innerSL ℝ (G x)) x :=
        hasGradientAt_iff_hasFDerivAt_innerSL.mp (hG x)
      have hlin : HasFDerivAt (fun z ↦ ⟪y, z⟫_ℝ) (innerSL ℝ y) x := (innerSL ℝ y).hasFDerivAt
      convert hfx.sub hlin using 1
      ext v
      simp
    have hfy_sc : StrongConvexOn Set.univ μ fy := by
      refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
        (fun z _ ↦ hGy z)).mpr fun x₁ _ x₂ _ ↦ ?_
      simpa [sub_sub_sub_cancel_right] using hmono_f x₁ trivial x₂ trivial
    have hfy_conv : ConvexOn ℝ Set.univ fy := by
      refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
        (fun z _ ↦ hGy z)).mpr fun x₁ _ x₂ _ ↦ ?_
      have h := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
        (fun z _ ↦ hGy z)).mp hfy_sc x₁ trivial x₂ trivial
      exact (mul_nonneg hμ.le (sq_nonneg _)).trans h
    obtain ⟨x, hx_min, _⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hfy_sc
    have hzero : G x - y = 0 :=
      (isMinOn_iff_gradient_eq_zero_of_convexOn hfy_conv hGy x).mp hx_min
    exact ⟨x, sub_eq_zero.mp hzero⟩
  have hbij : Function.Bijective G := ⟨hinj, hsurj⟩
  have hright : ∀ z : H, G (gradInv G z) = z := fun z ↦
    Function.rightInverse_invFun hsurj z
  have hleft : ∀ x : H, gradInv G (G x) = x := fun x ↦
    Function.leftInverse_invFun hinj x
  have hinv_lip : ∀ z₁ z₂ : H, ‖gradInv G z₁ - gradInv G z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by
      have h := hlower (gradInv G z₁) (gradInv G z₂)
      rw [hright z₁, hright z₂] at h
      calc ‖gradInv G z₁ - gradInv G z₂‖
          = (1 / μ) * (μ * ‖gradInv G z₁ - gradInv G z₂‖) := by field_simp [hμ.ne']
        _ ≤ (1 / μ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left h (by positivity)
  exact ⟨hbij, hlower, hright, hleft, hinv_lip⟩

/-- Radial contraction operator $\mathcal{R}(z) = \frac{[\|z\| - \psi(\|z\|)]_+}{\|z\|} z$ for
$z \ne 0$ and $\mathcal{R}(0) = 0$. -/
noncomputable def radialShrink {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : ℝ → ℝ) (z : H) : H :=
  if ‖z‖ = 0 then 0 else (max (‖z‖ - ψ ‖z‖) 0 / ‖z‖) • z

theorem radialShrink_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : ℝ → ℝ) (z : H) :
    radialShrink ψ z = if ‖z‖ = 0 then 0 else (max (‖z‖ - ψ ‖z‖) 0 / ‖z‖) • z := by rfl

@[simp]
theorem radialShrink_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (ψ : ℝ → ℝ) :
    radialShrink ψ (0 : H) = 0 := by
  simp [radialShrink_def]

theorem radialShrink_of_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : ℝ → ℝ) {z : H} (hz : z ≠ 0) :
    radialShrink ψ z = (max (‖z‖ - ψ ‖z‖) 0 / ‖z‖) • z := by
  have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp [radialShrink_def, hne]

/-- Norm identity $\|\mathcal{R}(z)\| = [\|z\| - \psi(\|z\|)]_+$ when $\psi(0) = 0$. -/
theorem norm_radialShrink {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) (z : H) :
    ‖radialShrink ψ z‖ = max (‖z‖ - ψ ‖z‖) 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [hψ0]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [radialShrink_of_ne_zero ψ hz, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_max_right _ _) hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']

/-- Perturbed inverse-gradient radial-contraction algorithm
$x^+ = G^{-1}(\mathcal{R}(G(x))) + u$. -/
noncomputable def inverseGradMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ginv G : H → H) (ψ : ℝ → ℝ) (x u : H) : H :=
  Ginv (radialShrink ψ (G x)) + u

theorem inverseGradMap_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ginv G : H → H) (ψ : ℝ → ℝ) (x u : H) :
    inverseGradMap Ginv G ψ x u = Ginv (radialShrink ψ (G x)) + u := by rfl

@[simp]
theorem inverseGradMap_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ginv G : H → H) (ψ : ℝ → ℝ) (x u : H) :
    inverseGradMap Ginv G ψ x u = Ginv (radialShrink ψ (G x)) + u := by rfl

/-- The gradient norm $V(x) = \|G(x)\|$ is an extinction-based FxT-ISS Lyapunov function for the
perturbed inverse-gradient radial-contraction algorithm relative to $\{x^\star\}$. -/
theorem inverseGrad_isFxTISSLyapunov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {G Ginv : H → H} {μ L : ℝ} {xstar : H} {M : ℕ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGinv : Function.RightInverse Ginv G)
    (hxstar : IsMinOn f Set.univ xstar)
    (hψ : MemFxTExtinction M ψ) :
    IsFxTISSLyapunov (inverseGradMap Ginv G ψ) {xstar} (fun x ↦ ‖G x‖) := by
  have hG_lip : LipschitzWith ⟨L, hL.le⟩ G :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hGLip x y
  have hV_cont : Continuous (fun x ↦ ‖G x‖) := hG_lip.continuous.norm
  have hconv : ConvexOn ℝ Set.univ f := by
    refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mpr fun x _ y _ ↦ ?_
    have h := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mp hf x trivial y trivial
    exact (mul_nonneg hμ.le (sq_nonneg _)).trans h
  have hGxstar : G xstar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv hG xstar).mp hxstar
  have hψ0 : ψ 0 = 0 := (memFxTExtinction_iff.mp hψ).2.1.2.1
  refine isFxTISSLyapunov_iff.mpr
    ⟨hV_cont, fun x ↦ norm_nonneg _, M, (fun s ↦ μ * s), (fun s ↦ L * s), (fun s ↦ L * s), ψ,
      ODE.isClassKInf_mul_left hμ, ODE.isClassKInf_mul_left hL, ODE.isClassKInf_mul_left hL,
      hψ, fun x ↦ ?_, fun x u ↦ ?_⟩
  · rw [Metric.infDist_singleton, dist_eq_norm]
    refine ⟨mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn hf hG hxstar x, ?_⟩
    simpa [hGxstar] using hGLip x xstar
  · set xbar : H := Ginv (radialShrink ψ (G x))
    have hGxbar : G xbar = radialShrink ψ (G x) := hGinv (radialShrink ψ (G x))
    have htri : ‖G (xbar + u)‖ ≤ ‖G (xbar + u) - G xbar‖ + ‖G xbar‖ := by
      have := norm_add_le (G (xbar + u) - G xbar) (G xbar)
      simpa [sub_add_cancel] using this
    have hstep : ‖G (xbar + u) - G xbar‖ ≤ L * ‖u‖ := by
      simpa [add_sub_cancel_left] using hGLip (xbar + u) xbar
    have hrad : ‖G xbar‖ = max (‖G x‖ - ψ ‖G x‖) 0 := by
      rw [hGxbar, norm_radialShrink hψ0]
    have hsub : ‖G x‖ - min (ψ ‖G x‖) ‖G x‖ = max (‖G x‖ - ψ ‖G x‖) 0 :=
      sub_min_eq_posPart ‖G x‖ (ψ ‖G x‖)
    rw [inverseGradMap_apply]
    linarith

/-- The perturbed inverse-gradient radial-contraction algorithm is fixed-time input-to-state
stable relative to $\{x^\star\}$. -/
theorem inverseGrad_isFxTISS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {G Ginv : H → H} {μ L : ℝ} {xstar : H} {M : ℕ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGinv : Function.RightInverse Ginv G)
    (hxstar : IsMinOn f Set.univ xstar)
    (hψ : MemFxTExtinction M ψ) :
    IsFxTISS (inverseGradMap Ginv G ψ) {xstar} :=
  isFxTISS_of_isFxTISSLyapunov
    (inverseGrad_isFxTISSLyapunov hμ hL hf hG hGLip hGinv hxstar hψ)

/-- Explicit two-power specialization of the inverse-gradient radial-contraction algorithm with
canonical inverse `gradInv G` and $\psi(s) = a s^\alpha + b s^\beta$ ($a, b > 0$,
$0 < \alpha < 1 < \beta$). -/
theorem inverseGrad_twoPower_isFxTISS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {G : H → H} {μ L a b α β : ℝ} {xstar : H}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hxstar : IsMinOn f Set.univ xstar)
    (ha : 0 < a) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) :
    IsFxTISS (inverseGradMap (gradInv G) G (fun s : ℝ ↦ a * s ^ α + b * s ^ β)) {xstar} := by
  obtain ⟨_, _, hright, _, _⟩ := grad_bijective_and_inv_lipschitz hμ hf hG
  obtain ⟨M, hM⟩ := hasFxTExtinction_iff.mp (hasFxTExtinction_twoPower ha hb hα0 hα1 hβ1)
  exact inverseGrad_isFxTISS hμ hL hf hG hGLip hright hxstar hM

/-! ## Planar Rotational System with Saturated Radial State-Feedback -/

/-- Orthogonal $2 \times 2$ planar rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

theorem rot2D_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x =
      WithLp.toLp 2
        ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] := by rfl

@[simp]
theorem rot2D_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

@[simp]
theorem rot2D_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

/-- Planar rotation preserves the Euclidean norm. -/
theorem norm_rot2D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2D θ x‖ = ‖x‖ := by
  have hsq : ‖rot2D θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, rot2D_apply_zero, rot2D_apply_one]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [htrig]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Planar rotation is continuous. -/
theorem continuous_rot2D (θ : ℝ) : Continuous (rot2D θ) := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_const.mul (PiLp.continuous_apply 2 _ (0 : Fin 2))).sub
        (continuous_const.mul (PiLp.continuous_apply 2 _ (1 : Fin 2)))
    · exact (continuous_const.mul (PiLp.continuous_apply 2 _ (0 : Fin 2))).add
        (continuous_const.mul (PiLp.continuous_apply 2 _ (1 : Fin 2)))
  exact (PiLp.continuous_toLp 2 _).comp hcoord

/-- Closed-loop planar rotational dynamics with saturated two-power radial feedback and additive
scalar disturbance `u`. -/
noncomputable def planarRadialMap (θ c₂ d₂ a β γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else
    max (1 - c₂ * ‖x‖ ^ (a - 1) - d₂ * ‖x‖ ^ (β - 1) + γ * u) 0 • rot2D θ x

theorem planarRadialMap_def (θ c₂ d₂ a β γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    planarRadialMap θ c₂ d₂ a β γ x u =
      if x = 0 then 0 else
        max (1 - c₂ * ‖x‖ ^ (a - 1) - d₂ * ‖x‖ ^ (β - 1) + γ * u) 0 • rot2D θ x := by rfl

@[simp]
theorem planarRadialMap_zero (θ c₂ d₂ a β γ u : ℝ) :
    planarRadialMap θ c₂ d₂ a β γ 0 u = 0 := by
  simp [planarRadialMap_def]

theorem planarRadialMap_of_ne_zero (θ c₂ d₂ a β γ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (u : ℝ) :
    planarRadialMap θ c₂ d₂ a β γ x u =
      max (1 - c₂ * ‖x‖ ^ (a - 1) - d₂ * ‖x‖ ^ (β - 1) + γ * u) 0 • rot2D θ x := by
  simp [planarRadialMap_def, hx]

/-- Joint continuity of the saturated planar radial closed-loop dynamics on
$\mathbb{R}^2 \times \mathbb{R}$. -/
theorem continuous_planarRadialMap {θ c₂ d₂ a β γ : ℝ}
    (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) (ha1 : a < 1) (hγ : 0 < γ) :
    Continuous (Function.uncurry (planarRadialMap θ c₂ d₂ a β γ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, u₀⟩
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    let M : ℝ := 1 + γ * (|u₀| + 1)
    have hM_pos : 0 < M := by positivity
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    let δ : ℝ := (c₂ / M) ^ (1 / (1 - a))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hc₂ hM_pos) _
    have hU_mem : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ×ˢ Metric.ball u₀ 1 ∈
        𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), u₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds 0 hδ_pos) (Metric.ball_mem_nhds u₀ zero_lt_one)
    have hev : Function.uncurry (planarRadialMap θ c₂ d₂ a β γ) =ᶠ[𝓝 (0, u₀)] fun _ ↦ 0 := by
      refine Filter.mem_of_superset hU_mem ?_
      rintro ⟨x, u⟩ ⟨hx_ball, hu_ball⟩
      change planarRadialMap θ c₂ d₂ a β γ x u = 0
      by_cases hx : x = 0
      · simp [hx]
      · rw [planarRadialMap_of_ne_zero _ _ _ _ _ _ hx]
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hx_lt : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        have hu_lt : u ≤ |u₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu_ball
          linarith [le_abs_self u₀]
        have hpow_le : ‖x‖ ^ (1 - a) ≤ c₂ / M := by
          calc ‖x‖ ^ (1 - a) ≤ δ ^ (1 - a) := Real.rpow_le_rpow hx_pos.le hx_lt.le h1a.le
            _ = c₂ / M := by
                dsimp [δ]
                rw [← Real.rpow_mul (div_pos hc₂ hM_pos).le, one_div_mul_cancel h1a.ne',
                  Real.rpow_one]
        have hinv_le : M / c₂ ≤ ‖x‖ ^ (a - 1) := by
          have hpos_pow : 0 < ‖x‖ ^ (1 - a) := Real.rpow_pos_of_pos hx_pos _
          have hrecip : (c₂ / M)⁻¹ ≤ (‖x‖ ^ (1 - a))⁻¹ :=
            inv_anti₀ hpos_pow hpow_le
          have hexp : (‖x‖ ^ (1 - a))⁻¹ = ‖x‖ ^ (a - 1) := by
            rw [← Real.rpow_neg hx_pos.le, neg_sub]
          rwa [inv_div, hexp] at hrecip
        have hc₂_ge : M ≤ c₂ * ‖x‖ ^ (a - 1) := by
          have hmul := mul_le_mul_of_nonneg_left hinv_le hc₂.le
          rwa [mul_div_cancel₀ _ hc₂.ne'] at hmul
        have hd₂_nonneg : 0 ≤ d₂ * ‖x‖ ^ (β - 1) :=
          mul_nonneg hd₂.le (Real.rpow_nonneg hx_pos.le _)
        have hγu : 1 + γ * u ≤ M := by
          dsimp [M]
          nlinarith
        have harg : 1 - c₂ * ‖x‖ ^ (a - 1) - d₂ * ‖x‖ ^ (β - 1) + γ * u ≤ 0 := by linarith
        rw [max_eq_right harg, zero_smul]
    exact continuousAt_const.congr hev.symm
  · have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    have hmem : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ≠ 0} ∈ 𝓝 (x₀, u₀) :=
      hopen.mem_nhds hx₀
    have hev : Function.uncurry (planarRadialMap θ c₂ d₂ a β γ) =ᶠ[𝓝 (x₀, u₀)]
        fun p ↦ max (1 - c₂ * ‖p.1‖ ^ (a - 1) - d₂ * ‖p.1‖ ^ (β - 1) + γ * p.2) 0 •
          rot2D θ p.1 :=
      Filter.mem_of_superset hmem fun p hp ↦ planarRadialMap_of_ne_zero _ _ _ _ _ _ hp p.2
    have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
    have hnorm_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖) (x₀, u₀) :=
      (continuous_norm.comp continuous_fst).continuousAt
    have hpow_a : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ ^ (a - 1)) (x₀, u₀) :=
      hnorm_cont.rpow_const (Or.inl hnorm_ne)
    have hpow_β : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ ^ (β - 1)) (x₀, u₀) :=
      hnorm_cont.rpow_const (Or.inl hnorm_ne)
    have hcoef : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          max (1 - c₂ * ‖p.1‖ ^ (a - 1) - d₂ * ‖p.1‖ ^ (β - 1) + γ * p.2) 0) (x₀, u₀) :=
      (((continuousAt_const.sub (continuousAt_const.mul hpow_a)).sub
        (continuousAt_const.mul hpow_β)).add
        (continuousAt_const.mul continuous_snd.continuousAt)).max continuousAt_const
    have hrot : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ rot2D θ p.1) (x₀, u₀) :=
      ((continuous_rot2D θ).comp continuous_fst).continuousAt
    exact (hcoef.smul hrot).congr hev.symm

/-- The Euclidean norm $V(x) = \|x\|$ is an extinction-based FxT-ISS Lyapunov function for the
planar rotational system with saturated radial state-feedback relative to $\{0\}$. -/
theorem planarRadialMap_isFxTISSLyapunov {θ c₂ d₂ a β γ : ℝ}
    (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) (ha0 : 0 < a) (ha1 : a < 1) (hβ1 : 1 < β) (hγ : 0 < γ) :
    IsFxTISSLyapunov (planarRadialMap θ c₂ d₂ a β γ) {(0 : EuclideanSpace ℝ (Fin 2))}
      (fun x ↦ ‖x‖) := by
  let c : ℝ := c₂ / 2
  let d : ℝ := d₂ / 2
  have hc : 0 < c := half_pos hc₂
  have hd : 0 < d := half_pos hd₂
  have hdd : 0 < d₂ - d := by dsimp [d]; linarith
  have hβ1_sub : 0 < β - 1 := sub_pos.mpr hβ1
  have hp_pos : 0 < 1 / (β - 1) := one_div_pos.mpr hβ1_sub
  let k : ℝ := γ / (d₂ - d)
  have hk_pos : 0 < k := div_pos hγ hdd
  let φ : ℝ → ℝ := fun s ↦ (γ * s / (d₂ - d)) ^ (1 / (β - 1))
  have hφ_eq : ∀ s : ℝ, φ s = (k * s) ^ (1 / (β - 1)) := fun s ↦ by
    dsimp [φ, k]
    rw [mul_div_right_comm]
  have hφ : ODE.IsClassKInf φ := by
    have hcont : ContinuousOn φ (Ici 0) := by
      have hlin : Continuous (fun s : ℝ ↦ γ * s / (d₂ - d)) :=
        (continuous_const.mul continuous_id).div_const _
      exact (hlin.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn
    have hzero : φ 0 = 0 := by
      dsimp [φ]
      rw [mul_zero, zero_div, Real.zero_rpow hp_pos.ne']
    have hmono : StrictMonoOn φ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      rw [hφ_eq, hφ_eq]
      exact Real.rpow_lt_rpow (mul_nonneg hk_pos.le hr₁)
        (mul_lt_mul_of_pos_left hlt hk_pos) hp_pos
    have htop : Tendsto φ atTop atTop := by
      have hfun : φ = fun s ↦ (k * s) ^ (1 / (β - 1)) := funext hφ_eq
      rw [hfun]
      exact (tendsto_rpow_atTop hp_pos).comp (tendsto_id.const_mul_atTop hk_pos)
    exact ⟨⟨hcont, hzero, hmono⟩, htop⟩
  let ψ : ℝ → ℝ := fun s ↦ c * s ^ a + d * s ^ β
  obtain ⟨M, hψ⟩ := hasFxTExtinction_iff.mp (hasFxTExtinction_twoPower hc hd ha0 ha1 hβ1)
  have hcont_g : Continuous (Function.uncurry (planarRadialMap θ c₂ d₂ a β γ)) :=
    continuous_planarRadialMap hc₂ hd₂ ha1 hγ
  refine isFxTISSLyapunov_of_implication_compact hcont_g (singleton_nonempty 0)
    isCompact_singleton continuous_norm (fun x ↦ norm_nonneg x)
    ODE.isClassKInf_id ODE.isClassKInf_id (fun x ↦ ?_) hφ hψ (fun x u hprem ↦ ?_)
  · rw [Metric.infDist_singleton, dist_zero_right]
    exact ⟨le_rfl, le_rfl⟩
  · by_cases hx : x = 0
    · subst hx
      simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have ha_mul : ‖x‖ ^ (a - 1) * ‖x‖ = ‖x‖ ^ a := by
        calc ‖x‖ ^ (a - 1) * ‖x‖ = ‖x‖ ^ (a - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ ((a - 1) + 1) := (Real.rpow_add hx_pos (a - 1) 1).symm
          _ = ‖x‖ ^ a := by rw [sub_add_cancel]
      have hβ_mul : ‖x‖ ^ (β - 1) * ‖x‖ = ‖x‖ ^ β := by
        calc ‖x‖ ^ (β - 1) * ‖x‖ = ‖x‖ ^ (β - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ ((β - 1) + 1) := (Real.rpow_add hx_pos (β - 1) 1).symm
          _ = ‖x‖ ^ β := by rw [sub_add_cancel]
      have hnorm_next : ‖planarRadialMap θ c₂ d₂ a β γ x u‖ =
          max (‖x‖ - c₂ * ‖x‖ ^ a - d₂ * ‖x‖ ^ β + γ * u * ‖x‖) 0 := by
        rw [planarRadialMap_of_ne_zero _ _ _ _ _ _ hx, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right _ _), norm_rot2D,
          max_mul_of_nonneg _ _ hx_pos.le, zero_mul]
        congr 1
        calc (1 - c₂ * ‖x‖ ^ (a - 1) - d₂ * ‖x‖ ^ (β - 1) + γ * u) * ‖x‖
            = ‖x‖ - c₂ * (‖x‖ ^ (a - 1) * ‖x‖) - d₂ * (‖x‖ ^ (β - 1) * ‖x‖) + γ * u * ‖x‖ := by
              ring
          _ = ‖x‖ - c₂ * ‖x‖ ^ a - d₂ * ‖x‖ ^ β + γ * u * ‖x‖ := by rw [ha_mul, hβ_mul]
      have hφ_nonneg : 0 ≤ φ ‖u‖ := hφ.isClassK.nonneg (norm_nonneg u)
      have hpow_le : (φ ‖u‖) ^ (β - 1) ≤ ‖x‖ ^ (β - 1) :=
        Real.rpow_le_rpow hφ_nonneg hprem hβ1_sub.le
      have hφ_pow : (φ ‖u‖) ^ (β - 1) = γ * ‖u‖ / (d₂ - d) := by
        dsimp [φ]
        rw [← Real.rpow_mul (div_nonneg (mul_nonneg hγ.le (abs_nonneg u)) hdd.le),
          one_div_mul_cancel hβ1_sub.ne', Real.rpow_one]
      have hγu_le : γ * ‖u‖ ≤ (d₂ - d) * ‖x‖ ^ (β - 1) := by
        rw [hφ_pow, div_le_iff₀ hdd] at hpow_le
        linarith
      have hdist_term : γ * u * ‖x‖ ≤ (d₂ - d) * ‖x‖ ^ β := by
        have hu_le : u ≤ ‖u‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self u
        calc γ * u * ‖x‖ ≤ γ * ‖u‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hγ.le) hx_pos.le
          _ ≤ (d₂ - d) * ‖x‖ ^ (β - 1) * ‖x‖ := mul_le_mul_of_nonneg_right hγu_le hx_pos.le
          _ = (d₂ - d) * (‖x‖ ^ (β - 1) * ‖x‖) := by ring
          _ = (d₂ - d) * ‖x‖ ^ β := by rw [hβ_mul]
      have hc_le : c * ‖x‖ ^ a ≤ c₂ * ‖x‖ ^ a := by
        have : c ≤ c₂ := by dsimp [c]; linarith
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx_pos.le a)
      have harg_le : ‖x‖ - c₂ * ‖x‖ ^ a - d₂ * ‖x‖ ^ β + γ * u * ‖x‖ ≤ ‖x‖ - ψ ‖x‖ := by
        dsimp [ψ]
        linarith
      have hmax_le : ‖planarRadialMap θ c₂ d₂ a β γ x u‖ ≤ max (‖x‖ - ψ ‖x‖) 0 := by
        rw [hnorm_next]
        exact max_le_max_right 0 harg_le
      have hsub := sub_min_eq_posPart ‖x‖ (ψ ‖x‖)
      linarith

/-- The planar rotational system with saturated radial state-feedback is fixed-time
input-to-state stable relative to $\{0\}$. -/
theorem planarRadialMap_isFxTISS {θ c₂ d₂ a β γ : ℝ}
    (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) (ha0 : 0 < a) (ha1 : a < 1) (hβ1 : 1 < β) (hγ : 0 < γ) :
    IsFxTISS (planarRadialMap θ c₂ d₂ a β γ) {(0 : EuclideanSpace ℝ (Fin 2))} :=
  isFxTISS_of_isFxTISSLyapunov (planarRadialMap_isFxTISSLyapunov hc₂ hd₂ ha0 ha1 hβ1 hγ)

end Papers.arxiv_2610_00657
