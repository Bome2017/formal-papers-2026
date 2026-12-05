module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38197.Defs

import PaperLib.Analysis.Matrix.TridiagonalSpectrum
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import PaperLib.Optimization.VariationalAnalysis.NearestPoint

/-!
# Dual PGD Ascent, Finite-Depth Progress, and Gershgorin Step Analysis

Theory of fixed-depth zero-initialized block dual projected gradient descent (PGD) for block
halfspace corrections in `EuclideanSpace ℝ (Fin q)`:

- **Dual distance descent and weak duality**: primal-dual distance decrease controlled by
  `dualObj` and `dualProgress`, plus weak duality against arbitrary block-feasible displacements,
  `exactBlockDispNorm`, and `Metric.infDist` to `feasibleSet`.
- **Stable-step PGD ascent**: exact quadratic increment of `dualObj`, per-step ascent under
  `0 < α < 2 / gramMaxEig U`, dual monotonicity and nonnegativity, closed-form first-step progress,
  multi-step Rayleigh/spectral lower bounds, and zero-energy fixed-point invariance.
- **Standard `1 / L_B` step size and finite-depth progress**: per-step and telescoped comparison
  inequalities, finite-depth block progress bound (`progress_at_finite_dual_depth`), and the
  zero-energy branch (`progress_at_finite_dual_depth_zero_energy`).
- **Comparison with exact block projection**: optimal KKT multiplier polyhedron `optMultiplierSet`,
  unique minimum-Euclidean-norm optimal multiplier `minNormOptMultiplier`, KKT primal/energy
  identities, block condition ratio `blockCondNumber`, progress sandwich relative to
  `exactBlockDispNorm`, and finite-depth primal displacement error bounds.
- **Gershgorin step-size rule and amplified-step bounds**: `gramMaxEig_le_gramInfNorm`, unit-row
  infinity-norm bound `gramInfNorm_le_card_of_row_norm_le_one`, amplified Gershgorin progress
  (`dualProgress_ge_gershgorin`), `overshootPenalty`, general stable-step finite-depth comparison,
  amplified finite-depth Rayleigh and exact-projection bounds, and Rayleigh step stability.

## Main declarations

- **Dual descent & weak duality**: `norm_sq_add_smul_primalDisp_sub_le`,
  `norm_sq_add_primalDisp_sub_le`, `dual_descent_feasibleSet`, `dual_descent_full_step`,
  `norm_sq_primalDisp_sub_eq`, `dualProgress_le_norm_sq_of_mem_blockPolyhedron`,
  `dualProgress_le_exactBlockDispNorm_sq`, `dualProgress_le_exactBlockDispNorm_sq_le_infDist_sq`.
- **Stable PGD ascent**: `dualObj_sub_eq`, `dualObj_dualPGDIter_succ_sub_ge`,
  `pgd_step_ascent`, `monotone_dualObj_dualPGDIter`, `dualObj_dualPGDIter_nonneg`,
  `dualProgress_dualPGD_nonneg`, `dualPGDIter_one`, `dualProgress_dualPGDIter_one`,
  `dualProgress_ge_of_stable_step`, `dualPGDIter_eq_zero_of_energy_eq_zero`,
  `dualPGD_eq_zero_of_energy_eq_zero`.
- **Finite-depth progress (`1 / L_B`)**: `dualObj_sub_dualPGDIter_succ_le`,
  `dualObj_sub_dualPGDIter_inv_le`, `dualObj_dualPGDIter_inv_ge`, `dualProgress_inv_step_ge`,
  `progress_at_finite_dual_depth_polyhedron`, `progress_at_finite_dual_depth`,
  `progress_at_finite_dual_depth_zero_energy`.
- **Exact-projection KKT & displacement error**: `optMultiplierSet`, `minNormOptMultiplier`,
  `minNormOptMultiplier_kkt`, `minNormOptMultiplier_min_norm`, `blockCondNumber`,
  `one_le_blockCondNumber`, `dualProgress_inv_step_sandwich`,
  `norm_sq_primalDisp_sub_exactBlockProj`, `finite_depth_displacement_error`.
- **Gershgorin & amplified steps**: `gramMaxEig_le_gramInfNorm`,
  `abs_gramMatrix_apply_le_one`, `gramInfNorm_le_card_of_row_norm_le_one`,
  `dualProgress_ge_gershgorin`, `overshootPenalty`, `overshootPenalty_mono`,
  `overshootPenalty_nine_fifths`, `dualObj_dualPGDIter_ge_of_stable_step`,
  `dualProgress_gershgorin_finite_depth_ge`, `amplifiedBlockCondNumber`,
  `dualProgress_gershgorin_exact_proj_ge`, `rayleigh_step_stable_iff`.

## Source correspondence

Formalizes the finite-depth dual PGD theory of `arXiv:2610.38197v1`
(`sections/05_theory.tex` and
`sections/app_a_theory.tex` Sections `app:dual-proof`, `app:pgd-depth`, `app:gershgorin`):

- `\label{lem:dual-descent}`: `norm_sq_add_smul_primalDisp_sub_le`, `dual_descent_feasibleSet`,
  `dual_descent_full_step`.
- `\label{lem:pgd-ascent}` & weak duality: `dualObj_dualPGDIter_succ_sub_ge`, `pgd_step_ascent`,
  `dualProgress_ge_of_stable_step`, `dualPGDIter_eq_zero_of_energy_eq_zero`,
  `dualProgress_le_exactBlockDispNorm_sq_le_infDist_sq`.
- `\label{thm:inexact-main}`: `dualProgress_inv_step_ge`,
  `progress_at_finite_dual_depth_polyhedron`, `progress_at_finite_dual_depth`,
  `progress_at_finite_dual_depth_zero_energy`.
- Exact-projection comparison & `\label{eq:block-displacement-error}`: `optMultiplierSet`,
  `minNormOptMultiplier`, `minNormOptMultiplier_kkt`, `one_le_blockCondNumber`,
  `dualProgress_inv_step_sandwich`, `finite_depth_displacement_error`.
- `\label{cor:gershgorin}` & amplified-step bounds:
  `gramMaxEig_le_gramInfNorm`, `dualProgress_ge_gershgorin`, `overshootPenalty`,
  `dualObj_dualPGDIter_ge_of_stable_step`, `dualProgress_gershgorin_finite_depth_ge`,
  `dualProgress_gershgorin_exact_proj_ge`, `rayleigh_step_stable_iff`.

## Formalization Notes

None.
-/

public section

open Set BigOperators Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2610_38197

/-! ### 1. Dual Distance Descent and Weak Duality -/

section DualDescentAndWeakDuality

variable {q m b : ℕ}

private lemma inner_primalDisp_sub_le_neg_dotProduct {U : Matrix (Fin b) (Fin q) ℝ}
    {s lam : Fin b → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)}
    (hlam : ∀ j, 0 ≤ lam j) (hcont : zStar - z ∈ blockPolyhedron U s) :
    ⟪primalDisp U lam, z - zStar⟫_ℝ ≤ -(s ⬝ᵥ lam) := by
  have hneg : z - zStar = -(zStar - z) := by abel
  rw [hneg, inner_neg_right, inner_primalDisp, neg_neg]
  have hsum : lam ⬝ᵥ (U *ᵥ (zStar - z).ofLp) + lam ⬝ᵥ s ≤ 0 := by
    rw [← dotProduct_add]
    exact Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (mem_blockPolyhedron_iff.mp hcont j)
  rw [dotProduct_comm lam s] at hsum
  linarith

/-- **Polyhedron dual distance descent**: if `lam ≥ 0`, `0 ≤ η`, and `zStar - z ∈ C_B(z)`, then
`‖z + η • Δ(λ) - zStar‖² ≤ ‖z - zStar‖² - 2 η φ(λ) - η (1 - η) ‖Δ(λ)‖²`. -/
theorem norm_sq_add_smul_primalDisp_sub_le {U : Matrix (Fin b) (Fin q) ℝ}
    {s lam : Fin b → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)} {η : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hη : 0 ≤ η) (hcont : zStar - z ∈ blockPolyhedron U s) :
    ‖z + η • primalDisp U lam - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - 2 * η * dualObj U s lam - η * (1 - η) * ‖primalDisp U lam‖ ^ 2 := by
  set Δ := primalDisp U lam
  have hshift : z + η • Δ - zStar = (z - zStar) + η • Δ := by abel
  have hexp : ‖(z - zStar) + η • Δ‖ ^ 2 =
      ‖z - zStar‖ ^ 2 + 2 * η * ⟪Δ, z - zStar⟫_ℝ + η ^ 2 * ‖Δ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm (z - zStar) Δ, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hinner := inner_primalDisp_sub_le_neg_dotProduct hlam hcont
  have hmul : 2 * η * ⟪Δ, z - zStar⟫_ℝ ≤ 2 * η * -(s ⬝ᵥ lam) :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  rw [hshift, hexp, dualObj_def, ← norm_sq_primalDisp]
  linarith

/-- Full-step (`η = 1`) polyhedron distance descent: if `lam ≥ 0` and `zStar - z ∈ C_B(z)`, then
`‖z + Δ(λ) - zStar‖² ≤ ‖z - zStar‖² - c_B(λ)`. -/
theorem norm_sq_add_primalDisp_sub_le {U : Matrix (Fin b) (Fin q) ℝ}
    {s lam : Fin b → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)}
    (hlam : ∀ j, 0 ≤ lam j) (hcont : zStar - z ∈ blockPolyhedron U s) :
    ‖z + primalDisp U lam - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - dualProgress U s lam := by
  have h1 := norm_sq_add_smul_primalDisp_sub_le hlam zero_le_one hcont
  rw [one_smul, sub_self, mul_zero, zero_mul, sub_zero, mul_one, ← dualProgress_def] at h1
  exact h1

/-- **Dual value controls distance descent** (`lem:dual-descent`): for `lam ≥ 0`, `0 < η ≤ 1`,
subgradients `a_i ∈ ∂h_i(z)`, and any `zStar ∈ Ω`, the relaxed block update `z + η • Δ(λ)`
satisfies both the exact damped bound and the `η c_B(λ)` decrease bound. -/
theorem dual_descent_feasibleSet {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) (idx : Fin b → Fin m) {lam : Fin b → ℝ} {η : ℝ}
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h)
    (hlam : ∀ j, 0 ≤ lam j) (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    let U := blockMatrix (fullRowMatrix ε a) idx
    let s := blockVec (fullResidual ε h a z) idx
    let Δ := primalDisp U lam
    ‖z + η • Δ - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - 2 * η * dualObj U s lam - η * (1 - η) * ‖Δ‖ ^ 2 ∧
      ‖z + η • Δ - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - η * dualProgress U s lam := by
  dsimp only
  have hcont := sub_mem_blockPolyhedron_of_mem_feasibleSet ε idx hsub hzStar
  have hmain := norm_sq_add_smul_primalDisp_sub_le hlam hη₀.le hcont
  have hdamp : 0 ≤ η * (1 - η) * ‖primalDisp (blockMatrix (fullRowMatrix ε a) idx) lam‖ ^ 2 :=
    mul_nonneg (mul_nonneg hη₀.le (sub_nonneg.mpr hη₁)) (sq_nonneg _)
  refine ⟨hmain, ?_⟩
  rw [dualProgress_def]
  linarith

/-- Full-step (`η = 1`) feasible-set distance descent: for `lam ≥ 0`, `a_i ∈ ∂h_i(z)`, and
`zStar ∈ Ω`, `‖z + Δ(λ) - zStar‖² ≤ ‖z - zStar‖² - c_B(λ)`. -/
theorem dual_descent_full_step {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) (idx : Fin b → Fin m) {lam : Fin b → ℝ}
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h)
    (hlam : ∀ j, 0 ≤ lam j) :
    let U := blockMatrix (fullRowMatrix ε a) idx
    let s := blockVec (fullResidual ε h a z) idx
    ‖z + primalDisp U lam - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - dualProgress U s lam :=
  norm_sq_add_primalDisp_sub_le hlam (sub_mem_blockPolyhedron_of_mem_feasibleSet ε idx hsub hzStar)

/-- Exact primal-dual squared-distance identity between `primalDisp U lam` and any displacement
`Δ ∈ ℝ^q`: `‖Δ(λ) - Δ‖² = ‖Δ‖² - c_B(λ) + 2 λᵀ (U Δ + s)`. -/
theorem norm_sq_primalDisp_sub_eq (U : Matrix (Fin b) (Fin q) ℝ) (s lam : Fin b → ℝ)
    (Δ : EuclideanSpace ℝ (Fin q)) :
    ‖primalDisp U lam - Δ‖ ^ 2 =
      ‖Δ‖ ^ 2 - dualProgress U s lam + 2 * (lam ⬝ᵥ (U *ᵥ Δ.ofLp + s)) := by
  rw [norm_sub_sq_real, norm_sq_primalDisp, inner_primalDisp, dualProgress_def, dualObj_def,
    dotProduct_add, dotProduct_comm lam s]
  ring

/-- **Weak duality on `blockPolyhedron`**: for every `lam ≥ 0` and `Δ ∈ C_B(z)`,
`c_B(λ) ≤ ‖Δ‖²`. -/
theorem dualProgress_le_norm_sq_of_mem_blockPolyhedron {U : Matrix (Fin b) (Fin q) ℝ}
    {s lam : Fin b → ℝ} {Δ : EuclideanSpace ℝ (Fin q)}
    (hlam : ∀ j, 0 ≤ lam j) (hΔ : Δ ∈ blockPolyhedron U s) :
    dualProgress U s lam ≤ ‖Δ‖ ^ 2 := by
  have hslack : lam ⬝ᵥ (U *ᵥ Δ.ofLp + s) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (mem_blockPolyhedron_iff.mp hΔ j)
  have hid := norm_sq_primalDisp_sub_eq U s lam Δ
  have hnn : 0 ≤ ‖primalDisp U lam - Δ‖ ^ 2 := sq_nonneg _
  linarith

/-- **Weak duality against exact block displacement**: when `C_B(z)` is nonempty and `lam ≥ 0`,
`c_B(λ) ≤ D_B²`. -/
theorem dualProgress_le_exactBlockDispNorm_sq {U : Matrix (Fin b) (Fin q) ℝ} {s lam : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hlam : ∀ j, 0 ≤ lam j) :
    dualProgress U s lam ≤ (exactBlockDispNorm U s) ^ 2 := by
  rw [exactBlockDispNorm_def]
  exact dualProgress_le_norm_sq_of_mem_blockPolyhedron hlam (exactBlockProj_mem hne)

/-- **Weak duality and feasible-set containment**: if `Ω` is nonempty, `Ω - z ⊆ C_B(z)`, and
`lam ≥ 0`, then `c_B(λ) ≤ D_B²` and `D_B² ≤ dist(z, Ω)²`. -/
theorem dualProgress_le_exactBlockDispNorm_sq_le_infDist_sq
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ} {U : Matrix (Fin b) (Fin q) ℝ}
    {s lam : Fin b → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    (hne : (feasibleSet h).Nonempty)
    (hcont : ∀ zStar ∈ feasibleSet h, zStar - z ∈ blockPolyhedron U s)
    (hlam : ∀ j, 0 ≤ lam j) :
    dualProgress U s lam ≤ (exactBlockDispNorm U s) ^ 2 ∧
      (exactBlockDispNorm U s) ^ 2 ≤ (Metric.infDist z (feasibleSet h)) ^ 2 := by
  rcases hne with ⟨z₀, hz₀⟩
  have hneB : (blockPolyhedron U s).Nonempty := ⟨z₀ - z, hcont z₀ hz₀⟩
  refine ⟨dualProgress_le_exactBlockDispNorm_sq hneB hlam, ?_⟩
  have hdist : exactBlockDispNorm U s ≤ Metric.infDist z (feasibleSet h) := by
    refine (Metric.le_infDist ⟨z₀, hz₀⟩).mpr fun zStar hzStar ↦ ?_
    have hnorm : exactBlockDispNorm U s = Metric.infDist 0 (blockPolyhedron U s) := by
      rw [exactBlockDispNorm_def, exactBlockProj_def]
      simpa only [zero_sub, norm_neg] using
        Metric.norm_sub_nearestPointProj_eq_infDist hneB (isClosed_blockPolyhedron U s)
          (convex_blockPolyhedron U s) 0
    rw [hnorm]
    refine (Metric.infDist_le_dist_of_mem (hcont zStar hzStar)).trans ?_
    rw [dist_zero_left, dist_eq_norm, norm_sub_rev]
  have hnn : 0 ≤ exactBlockDispNorm U s := by
    rw [exactBlockDispNorm_def]
    exact norm_nonneg _
  exact pow_le_pow_left₀ hnn hdist 2

end DualDescentAndWeakDuality

/-! ### 2. Block Progress at a Stable PGD Step Size -/

section StableStepPGD

variable {q b : ℕ}

private lemma dotProduct_gramMatrix_comm (U : Matrix (Fin b) (Fin q) ℝ) (u v : Fin b → ℝ) :
    u ⬝ᵥ (gramMatrix U *ᵥ v) = v ⬝ᵥ (gramMatrix U *ᵥ u) := by
  calc
    u ⬝ᵥ (gramMatrix U *ᵥ v) = (u ᵥ* gramMatrix U) ⬝ᵥ v := Matrix.dotProduct_mulVec u _ v
    _ = ((gramMatrix U)ᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
    _ = (gramMatrix U *ᵥ u) ⬝ᵥ v := by rw [(gramMatrix_isSymm U).eq]
    _ = v ⬝ᵥ (gramMatrix U *ᵥ u) := dotProduct_comm _ _

/-- Exact second-order quadratic increment of `dualObj`:
`φ(p) - φ(x) = (s - G_B x)ᵀ (p - x) - (1 / 2) (p - x)ᵀ G_B (p - x)`. -/
theorem dualObj_sub_eq (U : Matrix (Fin b) (Fin q) ℝ) (s x p : Fin b → ℝ) :
    dualObj U s p - dualObj U s x =
      (s - gramMatrix U *ᵥ x) ⬝ᵥ (p - x) -
        (1 / 2 : ℝ) * ((p - x) ⬝ᵥ (gramMatrix U *ᵥ (p - x))) := by
  have hsym := dotProduct_gramMatrix_comm U x p
  rw [dualObj_def, dualObj_def, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym,
    dotProduct_comm (gramMatrix U *ᵥ x) p, dotProduct_comm (gramMatrix U *ᵥ x) x]
  ring

private lemma dualPGDStep_grad_dotProduct_le (U : Matrix (Fin b) (Fin q) ℝ) (s x : Fin b → ℝ)
    {α : ℝ} (hα : 0 < α) {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    (s - gramMatrix U *ᵥ x) ⬝ᵥ (μ - dualPGDStep U s α x) ≤
      ((x - μ) ⬝ᵥ (x - μ) -
          (dualPGDStep U s α x - μ) ⬝ᵥ (dualPGDStep U s α x - μ) -
          (dualPGDStep U s α x - x) ⬝ᵥ (dualPGDStep U s α x - x)) / (2 * α) := by
  set g := s - gramMatrix U *ᵥ x
  set v := x + α • g
  set p := dualPGDStep U s α x
  have hp : p = posPart v := dualPGDStep_def U s α x
  have hvi : (v - p) ⬝ᵥ (μ - p) ≤ 0 := by
    rw [hp]
    exact dotProduct_sub_posPart_le_zero v μ hμ
  have hvsub : v - p = (x - p) + α • g := by
    dsimp only [v]
    abel
  rw [hvsub, add_dotProduct, smul_dotProduct, smul_eq_mul] at hvi
  have h3pt : -2 * ((x - p) ⬝ᵥ (μ - p)) =
      (x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ) - (p - x) ⬝ᵥ (p - x) := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
  have hcomm : g ⬝ᵥ (μ - p) * (2 * α) = 2 * (α * (g ⬝ᵥ (μ - p))) := by ring
  linarith

/-- General one-step PGD comparison inequality (`app:gershgorin`): for any `0 < α` and `μ ≥ 0`,
with `x = λ^t`, `p = λ^{t+1}`, and `q = p - x`,
`φ(μ) - φ(p) ≤ (‖x - μ‖² - ‖p - μ‖²) / (2 α) + ((ρ_B - 1 / α) / 2) ‖q‖²`. -/
theorem dualObj_sub_dualPGDIter_succ_le [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ)
    (s : Fin b → ℝ) {α : ℝ} (hα : 0 < α) (t : ℕ) {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    let x := dualPGDIter U s α t
    let p := dualPGDIter U s α (t + 1)
    let q := p - x
    dualObj U s μ - dualObj U s p ≤
      ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ)) / (2 * α) +
        ((gramMaxEig U - 1 / α) / 2) * (q ⬝ᵥ q) := by
  dsimp only
  set x := dualPGDIter U s α t
  set p := dualPGDIter U s α (t + 1)
  set q := p - x
  have hp_eq : p = dualPGDStep U s α x := dualPGDIter_succ U s α t
  have hsplit : dualObj U s μ - dualObj U s p =
      (dualObj U s μ - dualObj U s x) - (dualObj U s p - dualObj U s x) := by ring
  rw [hsplit, dualObj_sub_eq U s x μ, dualObj_sub_eq U s x p]
  have hlin : (s - gramMatrix U *ᵥ x) ⬝ᵥ (μ - x) - (s - gramMatrix U *ᵥ x) ⬝ᵥ q =
      (s - gramMatrix U *ᵥ x) ⬝ᵥ (μ - p) := by
    rw [← dotProduct_sub]
    congr 1
    dsimp only [q]
    abel
  have hproj : (s - gramMatrix U *ᵥ x) ⬝ᵥ (μ - p) ≤
      ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ) - q ⬝ᵥ q) / (2 * α) := by
    have hp0 := dualPGDStep_grad_dotProduct_le U s x hα hμ
    rwa [← hp_eq] at hp0
  have hpsd : 0 ≤ (μ - x) ⬝ᵥ (gramMatrix U *ᵥ (μ - x)) := by
    simpa only [star_trivial] using (gramMatrix_posSemidef U).dotProduct_mulVec_nonneg (μ - x)
  have heig : q ⬝ᵥ (gramMatrix U *ᵥ q) ≤ gramMaxEig U * (q ⬝ᵥ q) :=
    dotProduct_gramMatrix_le_maxEig U q
  have halg : ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ) - q ⬝ᵥ q) / (2 * α) +
        (1 / 2 : ℝ) * (gramMaxEig U * (q ⬝ᵥ q)) =
      ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ)) / (2 * α) +
        ((gramMaxEig U - 1 / α) / 2) * (q ⬝ᵥ q) := by
    field_simp [hα.ne']
    ring
  linarith

/-- Per-step PGD quadratic ascent bound: for every `0 < α` and `t : ℕ`, with
`q_t = λ^{t+1} - λ^t`, `φ(λ^{t+1}) - φ(λ^t) ≥ (1 / α - ρ_B / 2) ‖q_t‖²`. -/
theorem dualObj_dualPGDIter_succ_sub_ge [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ)
    (s : Fin b → ℝ) {α : ℝ} (hα : 0 < α) (t : ℕ) :
    let q := dualPGDIter U s α (t + 1) - dualPGDIter U s α t
    (1 / α - gramMaxEig U / 2) * (q ⬝ᵥ q) ≤
      dualObj U s (dualPGDIter U s α (t + 1)) - dualObj U s (dualPGDIter U s α t) := by
  dsimp only
  have hcomp := dualObj_sub_dualPGDIter_succ_le U s hα t (dualPGDIter_nonneg U s α t)
  dsimp only at hcomp
  set x := dualPGDIter U s α t
  set p := dualPGDIter U s α (t + 1)
  set q := p - x
  have hsub_self : (x - x) ⬝ᵥ (x - x) = 0 := by simp
  have hpmx : (p - x) ⬝ᵥ (p - x) = q ⬝ᵥ q := rfl
  rw [hsub_self, hpmx] at hcomp
  have halg : (0 - q ⬝ᵥ q) / (2 * α) + ((gramMaxEig U - 1 / α) / 2) * (q ⬝ᵥ q) =
      -((1 / α - gramMaxEig U / 2) * (q ⬝ᵥ q)) := by
    field_simp [hα.ne']
    ring
  linarith

/-- **Stable-step PGD ascent** (`lem:pgd-ascent`, step bound): when `G_B ≠ 0` and
`0 < α < 2 / ρ_B`, `1 / α - ρ_B / 2 > 0` and
`φ(λ^{t+1}) - φ(λ^t) ≥ (1 / α - ρ_B / 2) ‖λ^{t+1} - λ^t‖²`. -/
theorem pgd_step_ascent [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} (hG : gramMatrix U ≠ 0)
    (s : Fin b → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2 / gramMaxEig U) (t : ℕ) :
    let q := dualPGDIter U s α (t + 1) - dualPGDIter U s α t
    0 < 1 / α - gramMaxEig U / 2 ∧
      (1 / α - gramMaxEig U / 2) * (q ⬝ᵥ q) ≤
        dualObj U s (dualPGDIter U s α (t + 1)) - dualObj U s (dualPGDIter U s α t) := by
  dsimp only
  have hρ : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hmul : α * gramMaxEig U < 2 := (lt_div_iff₀ hρ).mp hα₂
  have hcoef : 0 < 1 / α - gramMaxEig U / 2 := by
    have hdiv : gramMaxEig U / 2 < 1 / α := by
      rw [div_lt_div_iff₀ two_pos hα₀]
      linarith
    linarith
  exact ⟨hcoef, dualObj_dualPGDIter_succ_sub_ge U s hα₀ t⟩

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Dual objective values `t ↦ φ(λ^t)` are nondecreasing whenever `0 < α` and `α * ρ_B ≤ 2`. -/
theorem monotone_dualObj_dualPGDIter [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₂ : α * gramMaxEig U ≤ 2) :
    Monotone (fun t ↦ dualObj U s (dualPGDIter U s α t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hstep := dualObj_dualPGDIter_succ_sub_ge U s hα₀ t
  dsimp only at hstep
  have hcoef : 0 ≤ 1 / α - gramMaxEig U / 2 := by
    have hle : gramMaxEig U / 2 ≤ 1 / α := by
      rw [div_le_div_iff₀ two_pos hα₀]
      linarith
    linarith
  have hnn : 0 ≤ (1 / α - gramMaxEig U / 2) *
      ((dualPGDIter U s α (t + 1) - dualPGDIter U s α t) ⬝ᵥ
        (dualPGDIter U s α (t + 1) - dualPGDIter U s α t)) :=
    mul_nonneg hcoef (dotProduct_self_nonneg _)
  linarith

/-- Every dual PGD iterate satisfies `0 ≤ φ(λ^t)` whenever `0 < α` and `α * ρ_B ≤ 2`. -/
theorem dualObj_dualPGDIter_nonneg [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₂ : α * gramMaxEig U ≤ 2) (t : ℕ) :
    0 ≤ dualObj U s (dualPGDIter U s α t) := by
  have hmono := monotone_dualObj_dualPGDIter U s hα₀ hα₂ (Nat.zero_le t)
  simpa only [dualPGDIter_zero, dualObj_zero] using hmono

/-- Dual progress `c_B(dualPGD U s α T)` is nonnegative whenever `0 < α` and `α * ρ_B ≤ 2`. -/
theorem dualProgress_dualPGD_nonneg [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₂ : α * gramMaxEig U ≤ 2) (T : ℕ) :
    0 ≤ dualProgress U s (dualPGD U s α T) := by
  rw [dualPGD_def]
  split_ifs
  · simp
  · rw [dualProgress_def]
    exact mul_nonneg two_pos.le (dualObj_dualPGDIter_nonneg U s hα₀ hα₂ T)

/-- First dual PGD iterate from zero initialization: `λ^1 = α • [s]_+` for `0 ≤ α`. -/
theorem dualPGDIter_one (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    dualPGDIter U s α 1 = α • posPart s := by
  rw [dualPGDIter_succ, dualPGDIter_zero, dualPGDStep_def, Matrix.mulVec_zero, sub_zero, zero_add,
    posPart_smul_of_nonneg hα]

/-- Closed-form dual progress after one PGD step: for `0 ≤ α` and `0 < E_B`,
`c_B(λ^1) = α (2 - α r_B) E_B`. -/
theorem dualProgress_dualPGDIter_one (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hE : 0 < blockEnergy s) :
    dualProgress U s (dualPGDIter U s α 1) = α * (2 - α * blockRayleigh U s) * blockEnergy s := by
  rw [dualPGDIter_one U s hα, dualProgress_def, dualObj_def, dotProduct_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_posPart_eq_blockEnergy, ← blockRayleigh_mul_energy U hE]
  ring

/-- **Block progress at a stable PGD step size** (`lem:pgd-ascent`, multi-step progress): when
`G_B ≠ 0`, `0 < α < 2 / ρ_B`, `0 < E_B`, and `1 ≤ T`,
`c_{B,T} ≥ α (2 - α r_B) E_B ≥ α (2 - α ρ_B) E_B > 0`. -/
theorem dualProgress_ge_of_stable_step [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) {s : Fin b → ℝ} {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2 / gramMaxEig U) (hE : 0 < blockEnergy s) {T : ℕ} (hT : 1 ≤ T) :
    α * (2 - α * blockRayleigh U s) * blockEnergy s ≤ dualProgress U s (dualPGD U s α T) ∧
      α * (2 - α * gramMaxEig U) * blockEnergy s ≤
        α * (2 - α * blockRayleigh U s) * blockEnergy s ∧
      0 < α * (2 - α * gramMaxEig U) * blockEnergy s := by
  have hρ : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hmul : α * gramMaxEig U < 2 := (lt_div_iff₀ hρ).mp hα₂
  have hmono := monotone_dualObj_dualPGDIter U s hα₀ hmul.le hT
  have h1 : α * (2 - α * blockRayleigh U s) * blockEnergy s ≤
      dualProgress U s (dualPGD U s α T) := by
    rw [dualPGD_of_gram_ne_zero hG, ← dualProgress_dualPGDIter_one U hα₀.le hE,
      dualProgress_def, dualProgress_def]
    linarith
  have hrle : blockRayleigh U s ≤ gramMaxEig U := blockRayleigh_le_maxEig U hE
  have h2 : α * (2 - α * gramMaxEig U) * blockEnergy s ≤
      α * (2 - α * blockRayleigh U s) * blockEnergy s := by
    have hsub : 2 - α * gramMaxEig U ≤ 2 - α * blockRayleigh U s := by
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hα₀.le) hE.le
  have h3 : 0 < α * (2 - α * gramMaxEig U) * blockEnergy s :=
    mul_pos (mul_pos hα₀ (by linarith)) hE
  exact ⟨h1, h2, h3⟩

/-- Zero-energy fixed-point invariance (`lem:pgd-ascent`): when `0 ≤ α` and `E_B = 0`, all dual PGD
iterates remain zero. -/
theorem dualPGDIter_eq_zero_of_energy_eq_zero (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hE : blockEnergy s = 0) (t : ℕ) :
    dualPGDIter U s α t = 0 := by
  have hs : ∀ j, s j ≤ 0 := (blockEnergy_eq_zero_iff s).mp hE
  induction t with
  | zero => exact dualPGDIter_zero U s α
  | succ t ih =>
    rw [dualPGDIter_succ, ih, dualPGDStep_def, Matrix.mulVec_zero, sub_zero, zero_add]
    ext j
    rw [posPart_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hα (hs j))

/-- When `0 ≤ α` and `E_B = 0`, `dualPGD U s α T = 0` for every depth `T`. -/
theorem dualPGD_eq_zero_of_energy_eq_zero (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hE : blockEnergy s = 0) (T : ℕ) :
    dualPGD U s α T = 0 := by
  rw [dualPGD_def]
  split_ifs
  · rfl
  · exact dualPGDIter_eq_zero_of_energy_eq_zero U hα hE T

end StableStepPGD

/-! ### 3. Standard Step Size `1 / L_B` and Theorem `thm:inexact-main` -/

section StandardStepFiniteDepth

variable {q m b : ℕ}

/-- One-step PGD comparison inequality for step size `α = 1 / L_B` with `0 < L_B` and
`ρ_B ≤ L_B`: `φ(μ) - φ(λ^{t+1}) ≤ (L_B / 2) (‖λ^t - μ‖² - ‖λ^{t+1} - μ‖²)`. -/
theorem dualObj_sub_dualPGDIter_inv_le [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ)
    (s : Fin b → ℝ) {L_B : ℝ} (hL₀ : 0 < L_B) (hL : gramMaxEig U ≤ L_B) (t : ℕ)
    {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    let x := dualPGDIter U s (1 / L_B) t
    let p := dualPGDIter U s (1 / L_B) (t + 1)
    dualObj U s μ - dualObj U s p ≤
      (L_B / 2) * ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ)) := by
  dsimp only
  have hα : 0 < 1 / L_B := div_pos one_pos hL₀
  have hcomp := dualObj_sub_dualPGDIter_succ_le U s hα t hμ
  dsimp only at hcomp
  set x := dualPGDIter U s (1 / L_B) t
  set p := dualPGDIter U s (1 / L_B) (t + 1)
  have hinv : 1 / (1 / L_B) = L_B := one_div_one_div L_B
  have hdiv : ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ)) / (2 * (1 / L_B)) =
      (L_B / 2) * ((x - μ) ⬝ᵥ (x - μ) - (p - μ) ⬝ᵥ (p - μ)) := by
    field_simp [hL₀.ne']
  have hnonpos : ((gramMaxEig U - 1 / (1 / L_B)) / 2) * ((p - x) ⬝ᵥ (p - x)) ≤ 0 := by
    rw [hinv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (dotProduct_self_nonneg _)
  linarith

/-- Finite-depth comparison inequality for step size `α = 1 / L_B` (`0 < L_B`, `ρ_B ≤ L_B`,
`1 ≤ T`): `φ(λ^T) ≥ φ(μ) - (L_B / (2 T)) ‖μ‖²` for every `μ ≥ 0`. -/
theorem dualObj_dualPGDIter_inv_ge [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ)
    (s : Fin b → ℝ) {L_B : ℝ} (hL₀ : 0 < L_B) (hL : gramMaxEig U ≤ L_B)
    {T : ℕ} (hT : 1 ≤ T) {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    dualObj U s μ - (L_B / (2 * (T : ℝ))) * (μ ⬝ᵥ μ) ≤
      dualObj U s (dualPGDIter U s (1 / L_B) T) := by
  have hα₀ : 0 < 1 / L_B := div_pos one_pos hL₀
  have hα₂ : (1 / L_B) * gramMaxEig U ≤ 2 := by
    have h1 : (1 / L_B) * gramMaxEig U ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hL₀, mul_one]
      exact hL
    linarith
  have hmono := monotone_dualObj_dualPGDIter U s hα₀ hα₂
  let f : ℕ → ℝ := fun t ↦ (dualPGDIter U s (1 / L_B) t - μ) ⬝ᵥ (dualPGDIter U s (1 / L_B) t - μ)
  have hstep : ∀ t ∈ Finset.range T,
      dualObj U s μ - dualObj U s (dualPGDIter U s (1 / L_B) T) ≤
        (L_B / 2) * (f t - f (t + 1)) := fun t ht ↦ by
    have htT : t + 1 ≤ T := Finset.mem_range.mp ht
    have hm : dualObj U s (dualPGDIter U s (1 / L_B) (t + 1)) ≤
        dualObj U s (dualPGDIter U s (1 / L_B) T) := hmono htT
    have hc := dualObj_sub_dualPGDIter_inv_le U s hL₀ hL t hμ
    dsimp only at hc
    dsimp only [f]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_range_sub' f T] at hsum
  have hf0 : f 0 = μ ⬝ᵥ μ := by
    dsimp only [f]
    rw [dualPGDIter_zero, zero_sub, neg_dotProduct_neg]
  have hfT : 0 ≤ f T := dotProduct_self_nonneg _
  have hle : (T : ℝ) * (dualObj U s μ - dualObj U s (dualPGDIter U s (1 / L_B) T)) ≤
      (L_B / 2) * (μ ⬝ᵥ μ) := by
    nlinarith [hL₀]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hdiv : dualObj U s μ - dualObj U s (dualPGDIter U s (1 / L_B) T) ≤
      ((L_B / 2) * (μ ⬝ᵥ μ)) / (T : ℝ) := (le_div_iff₀' hTpos).mpr hle
  have heq : ((L_B / 2) * (μ ⬝ᵥ μ)) / (T : ℝ) = (L_B / (2 * (T : ℝ))) * (μ ⬝ᵥ μ) := by
    field_simp [hTpos.ne']
  linarith

private lemma dualObj_smul_posPart (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    (hE : 0 < blockEnergy s) (c : ℝ) :
    dualObj U s (c • posPart s) = (c - (1 / 2 : ℝ) * blockRayleigh U s * c ^ 2) * blockEnergy s ∧
      (c • posPart s) ⬝ᵥ (c • posPart s) = c ^ 2 * blockEnergy s := by
  refine ⟨?_, ?_⟩
  · rw [dualObj_def, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_posPart_eq_blockEnergy,
      ← blockRayleigh_mul_energy U hE]
    ring
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← blockEnergy_def]
    ring

/-- Finite-depth dual progress lower bound at step size `1 / L_B` (`thm:inexact-main` progress
bound): when `C_B(z)` is nonempty, `0 < E_B`, `1 ≤ T`, and `ρ_B ≤ L_B`,
`c_{B,T} ≥ E_B * max(L_B⁻¹, (r_B + L_B / T)⁻¹)`. -/
theorem dualProgress_inv_step_ge [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {L_B : ℝ} {T : ℕ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hT : 1 ≤ T) (hL : gramMaxEig U ≤ L_B) :
    blockEnergy s * max (L_B⁻¹) ((blockRayleigh U s + L_B / (T : ℝ))⁻¹) ≤
      dualProgress U s (dualPGD U s (1 / L_B) T) := by
  have hG : gramMatrix U ≠ 0 := gramMatrix_ne_zero_of_energy_pos hne hE
  obtain ⟨hr_pos, hr_le⟩ := blockRayleigh_pos_and_le_maxEig hne hE
  have hL₀ : 0 < L_B := hr_pos.trans_le (hr_le.trans hL)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [dualPGD_of_gram_ne_zero hG, mul_max_of_nonneg _ _ hE.le]
  refine max_le ?_ ?_
  · have hα₀ : 0 < 1 / L_B := div_pos one_pos hL₀
    have hα₂ : 1 / L_B < 2 / gramMaxEig U := by
      have hρ : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
      rw [div_lt_div_iff₀ hL₀ hρ]
      linarith
    have hstep := (dualProgress_ge_of_stable_step hG hα₀ hα₂ hE hT).1
    rw [dualPGD_of_gram_ne_zero hG] at hstep
    have hrL : L_B⁻¹ * blockRayleigh U s ≤ 1 := by
      rw [inv_mul_le_iff₀ hL₀, mul_one]
      exact hr_le.trans hL
    have hbase : blockEnergy s * L_B⁻¹ ≤
        (1 / L_B) * (2 - (1 / L_B) * blockRayleigh U s) * blockEnergy s := by
      have hcoef : L_B⁻¹ ≤ (1 / L_B) * (2 - (1 / L_B) * blockRayleigh U s) := by
        rw [one_div]
        have hsub : 1 ≤ 2 - L_B⁻¹ * blockRayleigh U s := by linarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL₀.le)
      have hm := mul_le_mul_of_nonneg_right hcoef hE.le
      linarith
    exact hbase.trans hstep
  · set d := blockRayleigh U s + L_B / (T : ℝ)
    have hd_pos : 0 < d := add_pos hr_pos (div_pos hL₀ hTpos)
    let c := d⁻¹
    have hc_nn : 0 ≤ c := inv_nonneg.mpr hd_pos.le
    have hμ : ∀ j, 0 ≤ (c • posPart s) j := fun j ↦
      mul_nonneg hc_nn (posPart_nonneg s j)
    have hcomp := dualObj_dualPGDIter_inv_ge U s hL₀ hL hT hμ
    obtain ⟨hphi, hnorm⟩ := dualObj_smul_posPart U hE c
    rw [hphi, hnorm] at hcomp
    have hval : 2 * ((c - (1 / 2 : ℝ) * blockRayleigh U s * c ^ 2) * blockEnergy s -
        (L_B / (2 * (T : ℝ))) * (c ^ 2 * blockEnergy s)) =
        blockEnergy s * (2 * c - d * c ^ 2) := by
      dsimp only [d]
      field_simp [hTpos.ne']
      ring
    have hopt : 2 * c - d * c ^ 2 = d⁻¹ := by
      dsimp only [c]
      field_simp [hd_pos.ne']
      ring
    rw [hopt] at hval
    rw [dualProgress_def]
    linarith

/-- **Progress at finite dual depth on `blockPolyhedron`** (`thm:inexact-main`, polyhedron form):
for `0 < E_B`, `1 ≤ T`, `ρ_B ≤ L_B`, and `zStar - z ∈ C_B(z)`, the full-step update
`z⁺ = z + Δ(λ^T)` satisfies both distance descent and the finite-depth progress bound. -/
theorem progress_at_finite_dual_depth_polyhedron [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    {s : Fin b → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)} {L_B : ℝ} {T : ℕ}
    (hE : 0 < blockEnergy s) (hT : 1 ≤ T) (hL : gramMaxEig U ≤ L_B)
    (hcont : zStar - z ∈ blockPolyhedron U s) :
    let lamT := dualPGD U s (1 / L_B) T
    let cBT := dualProgress U s lamT
    let zPlus := z + primalDisp U lamT
    ‖zPlus - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - cBT ∧
      blockEnergy s * max (L_B⁻¹) ((blockRayleigh U s + L_B / (T : ℝ))⁻¹) ≤ cBT := by
  dsimp only
  exact ⟨norm_sq_add_primalDisp_sub_le (dualPGD_nonneg U s (1 / L_B) T) hcont,
    dualProgress_inv_step_ge ⟨zStar - z, hcont⟩ hE hT hL⟩

/-- **Progress at finite dual depth** (`thm:inexact-main`): for `0 < E_B`, `1 ≤ T`, `ρ_B ≤ L_B`,
subgradients `a_i ∈ ∂h_i(z)`, and any `zStar ∈ Ω`, the update `z⁺ = z + Δ(λ^T)` satisfies
`‖z⁺ - zStar‖² ≤ ‖z - zStar‖² - c_{B,T}` and
`c_{B,T} ≥ E_B * max(L_B⁻¹, (r_B + L_B / T)⁻¹)`. -/
theorem progress_at_finite_dual_depth [NeZero b] {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) (idx : Fin b → Fin m) {L_B : ℝ} {T : ℕ}
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h)
    (hE : 0 < blockEnergy (blockVec (fullResidual ε h a z) idx)) (hT : 1 ≤ T)
    (hL : gramMaxEig (blockMatrix (fullRowMatrix ε a) idx) ≤ L_B) :
    let U := blockMatrix (fullRowMatrix ε a) idx
    let s := blockVec (fullResidual ε h a z) idx
    let lamT := dualPGD U s (1 / L_B) T
    let cBT := dualProgress U s lamT
    let zPlus := z + primalDisp U lamT
    ‖zPlus - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - cBT ∧
      blockEnergy s * max (L_B⁻¹) ((blockRayleigh U s + L_B / (T : ℝ))⁻¹) ≤ cBT :=
  progress_at_finite_dual_depth_polyhedron hE hT hL
    (sub_mem_blockPolyhedron_of_mem_feasibleSet ε idx hsub hzStar)

/-- **Zero-energy branch of finite-depth dual PGD** (`thm:inexact-main`, `E_B = 0` case): when
`blockEnergy s = 0` and `0 ≤ L_B`, `λ^T = 0`, `c_{B,T} = 0`, and `z⁺ = z`. -/
theorem progress_at_finite_dual_depth_zero_energy (U : Matrix (Fin b) (Fin q) ℝ)
    {s : Fin b → ℝ} (z : EuclideanSpace ℝ (Fin q)) {L_B : ℝ} (T : ℕ)
    (hE : blockEnergy s = 0) (hL : 0 ≤ L_B) :
    let lamT := dualPGD U s (1 / L_B) T
    lamT = 0 ∧ dualProgress U s lamT = 0 ∧ z + primalDisp U lamT = z := by
  dsimp only
  have hlam : dualPGD U s (1 / L_B) T = 0 :=
    dualPGD_eq_zero_of_energy_eq_zero U (div_nonneg zero_le_one hL) hE T
  refine ⟨hlam, ?_, ?_⟩
  · rw [hlam, dualProgress_zero]
  · rw [hlam, primalDisp_zero, add_zero]

end StandardStepFiniteDepth

/-! ### 4. Progress Relative to Exact Block Projection and Displacement Error -/

section ExactBlockComparison

variable {q b : ℕ}

/-- Linearity of `primalDisp` under addition of dual multiplier vectors. -/
theorem primalDisp_add (U : Matrix (Fin b) (Fin q) ℝ) (lam₁ lam₂ : Fin b → ℝ) :
    primalDisp U (lam₁ + lam₂) = primalDisp U lam₁ + primalDisp U lam₂ := by
  ext k
  simp only [primalDisp_apply, PiLp.add_apply, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- Linearity of `primalDisp` under scalar multiplication of dual multiplier vectors. -/
theorem primalDisp_smul (U : Matrix (Fin b) (Fin q) ℝ) (c : ℝ) (lam : Fin b → ℝ) :
    primalDisp U (c • lam) = c • primalDisp U lam := by
  ext k
  simp only [primalDisp_apply, PiLp.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Polyhedron of KKT-optimal nonnegative dual multipliers generating `exactBlockProj U s` with
complementary slackness. -/
def optMultiplierSet (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    Set (EuclideanSpace ℝ (Fin b)) :=
  {lam | (∀ j, 0 ≤ lam.ofLp j) ∧ exactBlockProj U s = primalDisp U lam.ofLp ∧
    ∀ j, lam.ofLp j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0}

/-- Definitional unfolding of `optMultiplierSet`. -/
theorem optMultiplierSet_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    optMultiplierSet U s =
      {lam | (∀ j, 0 ≤ lam.ofLp j) ∧ exactBlockProj U s = primalDisp U lam.ofLp ∧
        ∀ j, lam.ofLp j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0} := by rfl

@[simp]
theorem mem_optMultiplierSet_iff {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {lam : EuclideanSpace ℝ (Fin b)} :
    lam ∈ optMultiplierSet U s ↔
      (∀ j, 0 ≤ lam.ofLp j) ∧ exactBlockProj U s = primalDisp U lam.ofLp ∧
        ∀ j, lam.ofLp j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0 := by rfl

private lemma norm_sq_eq_dotProduct_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq]

/-- The set `optMultiplierSet U s` of KKT multipliers for `exactBlockProj U s` is nonempty whenever
`blockPolyhedron U s` is nonempty. -/
theorem nonempty_optMultiplierSet {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) :
    (optMultiplierSet U s).Nonempty := by
  let pStar : Fin q → ℝ := (exactBlockProj U s).ofLp
  have hp_feas : Optimization.IsQPFeasible U (-s) pStar := fun j ↦ by
    have hmem := mem_blockPolyhedron_iff.mp (exactBlockProj_mem hne) j
    simp only [Pi.neg_apply]
    linarith
  have hp_opt : Optimization.IsQPPrimalOpt (1 : Matrix (Fin q) (Fin q) ℝ) 0 U (-s) pStar := by
    refine ⟨hp_feas, fun p hp ↦ ?_⟩
    let Δ : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 p
    have hΔ : Δ ∈ blockPolyhedron U s := by
      rw [mem_blockPolyhedron_iff]
      intro j
      have hj := hp j
      simp only [Pi.neg_apply] at hj
      change (U *ᵥ p) j + s j ≤ 0
      linarith
    have hdist : ‖exactBlockProj U s‖ ≤ ‖Δ‖ := by
      have hinf : ‖(0 : EuclideanSpace ℝ (Fin q)) - exactBlockProj U s‖ =
          Metric.infDist 0 (blockPolyhedron U s) := by
        rw [exactBlockProj_def]
        exact Metric.norm_sub_nearestPointProj_eq_infDist hne (isClosed_blockPolyhedron U s)
          (convex_blockPolyhedron U s) 0
      rw [zero_sub, norm_neg] at hinf
      rw [hinf, ← dist_zero_left]
      exact Metric.infDist_le_dist_of_mem hΔ
    have hsq : ‖exactBlockProj U s‖ ^ 2 ≤ ‖Δ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [norm_sq_eq_dotProduct_ofLp, norm_sq_eq_dotProduct_ofLp] at hsq
    rw [Optimization.qpObj_zero_grad, Optimization.qpObj_zero_grad, Matrix.one_mulVec,
      Matrix.one_mulVec]
    change (1 / 2 : ℝ) * (pStar ⬝ᵥ pStar) ≤ (1 / 2 : ℝ) * (Δ.ofLp ⬝ᵥ Δ.ofLp)
    linarith
  obtain ⟨lam, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt Matrix.isSymm_one hp_opt
  refine ⟨WithLp.toLp 2 lam, hkkt.lam_nonneg, ?_, fun j ↦ ?_⟩
  · have hstat := hkkt.stationarity
    rw [zero_add, Matrix.one_mulVec] at hstat
    have hp_eq : pStar = -(Uᵀ *ᵥ lam) := eq_neg_of_add_eq_zero_left hstat
    ext k
    change pStar k = primalDisp U lam k
    rw [primalDisp_apply, hp_eq]
    rfl
  · have hc := hkkt.comp_slack j
    simpa only [Pi.neg_apply, sub_neg_eq_add] using hc

/-- `optMultiplierSet U s` is closed in `EuclideanSpace ℝ (Fin b)`. -/
theorem isClosed_optMultiplierSet (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    IsClosed (optMultiplierSet U s) := by
  have heq : optMultiplierSet U s =
      (⋂ j : Fin b, {lam : EuclideanSpace ℝ (Fin b) | 0 ≤ lam j}) ∩
      (⋂ k : Fin q, {lam : EuclideanSpace ℝ (Fin b) |
        exactBlockProj U s k = -(∑ j : Fin b, U j k * lam j)}) ∩
      (⋂ j : Fin b, {lam : EuclideanSpace ℝ (Fin b) |
        lam j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0}) := by
    ext lam
    simp only [mem_optMultiplierSet_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun k ↦ ?_⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
    · rw [h2, primalDisp_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply]
    · ext k
      rw [h2 k, primalDisp_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply]
  rw [heq]
  refine ((isClosed_iInter fun j ↦ isClosed_le continuous_const ?_).inter
    (isClosed_iInter fun k ↦ isClosed_eq continuous_const ?_)).inter
    (isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const)
  · fun_prop
  · fun_prop
  · fun_prop

/-- `optMultiplierSet U s` is convex in `EuclideanSpace ℝ (Fin b)`. -/
theorem convex_optMultiplierSet (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    Convex ℝ (optMultiplierSet U s) := by
  intro x hx y hy a c ha hc hac
  rw [mem_optMultiplierSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · change 0 ≤ a * x.ofLp j + c * y.ofLp j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hc (hy.1 j))
  · change exactBlockProj U s = primalDisp U (a • x.ofLp + c • y.ofLp)
    rw [primalDisp_add, primalDisp_smul, primalDisp_smul, ← hx.2.1, ← hy.2.1, ← add_smul, hac,
      one_smul]
  · change (a * x.ofLp j + c * y.ofLp j) * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0
    have hxj := hx.2.2 j
    have hyj := hy.2.2 j
    calc
      (a * x.ofLp j + c * y.ofLp j) * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j)
          = a * (x.ofLp j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j)) +
            c * (y.ofLp j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j)) := by ring
      _ = 0 := by rw [hxj, hyj, mul_zero, mul_zero, add_zero]

/-- Unique minimum-Euclidean-norm optimal KKT multiplier `λ† = P_{optMultiplierSet U s}(0)`. -/
noncomputable def minNormOptMultiplier (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    Fin b → ℝ :=
  (Metric.nearestPointProj (optMultiplierSet U s) 0).ofLp

/-- Definitional unfolding of `minNormOptMultiplier`. -/
theorem minNormOptMultiplier_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    minNormOptMultiplier U s = (Metric.nearestPointProj (optMultiplierSet U s) 0).ofLp := by rfl

/-- Membership of `minNormOptMultiplier U s` in `optMultiplierSet U s` when `C_B(z)` is nonempty. -/
theorem mem_optMultiplierSet_minNormOptMultiplier {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) :
    WithLp.toLp 2 (minNormOptMultiplier U s) ∈ optMultiplierSet U s := by
  rw [minNormOptMultiplier_def]
  exact Metric.nearestPointProj_mem_of_isClosed_convex (nonempty_optMultiplierSet hne)
    (isClosed_optMultiplierSet U s) (convex_optMultiplierSet U s) 0

/-- Minimum-norm optimality and uniqueness of `minNormOptMultiplier U s` over
`optMultiplierSet U s`. -/
theorem minNormOptMultiplier_min_norm {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) {μ : EuclideanSpace ℝ (Fin b)}
    (hμ : μ ∈ optMultiplierSet U s) :
    minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s ≤ μ.ofLp ⬝ᵥ μ.ofLp ∧
      (μ.ofLp ⬝ᵥ μ.ofLp ≤ minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s →
        μ.ofLp = minNormOptMultiplier U s) := by
  set p := Metric.nearestPointProj (optMultiplierSet U s) 0
  have hp_mem : p ∈ optMultiplierSet U s :=
    Metric.nearestPointProj_mem_of_isClosed_convex (nonempty_optMultiplierSet hne)
      (isClosed_optMultiplierSet U s) (convex_optMultiplierSet U s) 0
  have hp_dist : dist (0 : EuclideanSpace ℝ (Fin b)) p =
      Metric.infDist 0 (optMultiplierSet U s) :=
    Metric.dist_nearestPointProj_of_isClosed_convex (nonempty_optMultiplierSet hne)
      (isClosed_optMultiplierSet U s) (convex_optMultiplierSet U s) 0
  have hp_near : p ∈ VariationalAnalysis.nearestPts (optMultiplierSet U s) 0 :=
    VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mpr ⟨hp_mem, hp_dist⟩
  have hle_dist : dist (0 : EuclideanSpace ℝ (Fin b)) p ≤ dist 0 μ := hp_near.2 μ hμ
  have hle_sq : p.ofLp ⬝ᵥ p.ofLp ≤ μ.ofLp ⬝ᵥ μ.ofLp := by
    rw [← norm_sq_eq_dotProduct_ofLp, ← norm_sq_eq_dotProduct_ofLp]
    rw [dist_zero_left, dist_zero_left] at hle_dist
    exact pow_le_pow_left₀ (norm_nonneg p) hle_dist 2
  rw [minNormOptMultiplier_def]
  refine ⟨hle_sq, fun hrev ↦ ?_⟩
  have heq_sq : ‖μ‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_eq_dotProduct_ofLp, norm_sq_eq_dotProduct_ofLp]
    exact le_antisymm hrev hle_sq
  have heq_norm : ‖μ‖ = ‖p‖ := by
    nlinarith [norm_nonneg μ, norm_nonneg p]
  have hμ_near : μ ∈ VariationalAnalysis.nearestPts (optMultiplierSet U s) 0 := by
    refine VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mpr ⟨hμ, ?_⟩
    rw [dist_zero_left, heq_norm, ← dist_zero_left, hp_dist]
  have hμ_eq : μ = p :=
    VariationalAnalysis.subsingleton_nearestPts_of_convex (convex_optMultiplierSet U s) 0
      hμ_near hp_near
  exact congrArg WithLp.ofLp hμ_eq

/-- **KKT identities for `minNormOptMultiplier`** (`app:pgd-depth`): when `C_B(z)` is nonempty,
`λ† ≥ 0`, `Δ_⋆ = -Uᵀ λ†`, `sᵀ λ† = ‖Δ(λ†)‖² = D_B²`, and `c_B(λ†) = D_B²`. -/
theorem minNormOptMultiplier_kkt {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) :
    let lamDag := minNormOptMultiplier U s
    (∀ j, 0 ≤ lamDag j) ∧
      exactBlockProj U s = primalDisp U lamDag ∧
      s ⬝ᵥ lamDag = ‖primalDisp U lamDag‖ ^ 2 ∧
      s ⬝ᵥ lamDag = (exactBlockDispNorm U s) ^ 2 ∧
      dualProgress U s lamDag = (exactBlockDispNorm U s) ^ 2 := by
  dsimp only
  set lamDag := minNormOptMultiplier U s
  have hmem : (∀ j, 0 ≤ lamDag j) ∧ exactBlockProj U s = primalDisp U lamDag ∧
      ∀ j, lamDag j * ((U *ᵥ (exactBlockProj U s).ofLp) j + s j) = 0 :=
    mem_optMultiplierSet_iff.mp (mem_optMultiplierSet_minNormOptMultiplier hne)
  obtain ⟨hnn, hdisp, hcomp⟩ := hmem
  have hsum : lamDag ⬝ᵥ (U *ᵥ (exactBlockProj U s).ofLp + s) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcomp j
  have hsdot : s ⬝ᵥ lamDag = ‖primalDisp U lamDag‖ ^ 2 := by
    rw [dotProduct_add, dotProduct_comm lamDag s] at hsum
    have hinner := inner_primalDisp U lamDag (exactBlockProj U s)
    rw [hdisp, real_inner_self_eq_norm_sq] at hinner
    rw [hdisp] at hsum
    linarith
  have hdnorm : ‖primalDisp U lamDag‖ ^ 2 = (exactBlockDispNorm U s) ^ 2 := by
    rw [exactBlockDispNorm_def, hdisp]
  have hprog : dualProgress U s lamDag = (exactBlockDispNorm U s) ^ 2 := by
    rw [dualProgress_def, dualObj_def, ← norm_sq_primalDisp, hsdot, hdnorm]
    ring
  exact ⟨hnn, hdisp, hsdot, hsdot.trans hdnorm, hprog⟩

/-- Strictly positive exact block displacement norm `0 < D_B` whenever `C_B(z)` is nonempty and
`0 < E_B`. -/
theorem exactBlockDispNorm_pos_of_energy_pos {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    0 < exactBlockDispNorm U s := by
  rw [exactBlockDispNorm_def, norm_pos_iff]
  intro h0
  have hmem := exactBlockProj_mem hne
  rw [h0, mem_blockPolyhedron_iff] at hmem
  have hall : ∀ j, s j ≤ 0 := fun j ↦ by
    simpa only [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add] using hmem j
  have hE0 : blockEnergy s = 0 := (blockEnergy_eq_zero_iff s).mpr hall
  linarith

/-- Block condition-like ratio `χ_B = L_B ‖λ†‖² / D_B²` comparing dual multiplier norm to exact
primal displacement norm. -/
noncomputable def blockCondNumber (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (L_B : ℝ) : ℝ :=
  L_B * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) / (exactBlockDispNorm U s) ^ 2

/-- Definitional unfolding of `blockCondNumber`. -/
theorem blockCondNumber_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (L_B : ℝ) :
    blockCondNumber U s L_B =
      L_B * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) /
        (exactBlockDispNorm U s) ^ 2 := by rfl

/-- When `C_B(z)` is nonempty, `0 < E_B`, and `ρ_B ≤ L_B`, the block ratio satisfies `1 ≤ χ_B`. -/
theorem one_le_blockCondNumber [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {L_B : ℝ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hL : gramMaxEig U ≤ L_B) :
    1 ≤ blockCondNumber U s L_B := by
  have hDpos : 0 < (exactBlockDispNorm U s) ^ 2 :=
    sq_pos_of_pos (exactBlockDispNorm_pos_of_energy_pos hne hE)
  obtain ⟨_, hdisp, _, _, _⟩ := minNormOptMultiplier_kkt hne
  set lamDag := minNormOptMultiplier U s
  have hD_eq : (exactBlockDispNorm U s) ^ 2 = lamDag ⬝ᵥ (gramMatrix U *ᵥ lamDag) := by
    rw [exactBlockDispNorm_def, hdisp, norm_sq_primalDisp]
  have heig := dotProduct_gramMatrix_le_maxEig U lamDag
  have hle : (exactBlockDispNorm U s) ^ 2 ≤ L_B * (lamDag ⬝ᵥ lamDag) := by
    rw [hD_eq]
    exact heig.trans (mul_le_mul_of_nonneg_right hL (dotProduct_self_nonneg lamDag))
  rw [blockCondNumber_def, one_le_div hDpos]
  exact hle

private lemma dualObj_smul_minNormOptMultiplier {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (c : ℝ) :
    dualObj U s (c • minNormOptMultiplier U s) =
      (c - (1 / 2 : ℝ) * c ^ 2) * (exactBlockDispNorm U s) ^ 2 ∧
      (c • minNormOptMultiplier U s) ⬝ᵥ (c • minNormOptMultiplier U s) =
        c ^ 2 * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) := by
  obtain ⟨_, _, hs_norm, hs_D, _⟩ := minNormOptMultiplier_kkt hne
  set lamDag := minNormOptMultiplier U s
  have hquad : lamDag ⬝ᵥ (gramMatrix U *ᵥ lamDag) = (exactBlockDispNorm U s) ^ 2 := by
    rw [← norm_sq_primalDisp, ← hs_norm, hs_D]
  refine ⟨?_, ?_⟩
  · rw [dualObj_def, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hs_D, hquad]
    ring
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- **Progress sandwich relative to exact block projection** (`app:pgd-depth`): for nonempty
`C_B(z)`, `0 < E_B`, `1 ≤ T`, and `ρ_B ≤ L_B`,
`(T / (T + χ_B)) D_B² ≤ c_{B,T} ≤ D_B²`. -/
theorem dualProgress_inv_step_sandwich [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {L_B : ℝ} {T : ℕ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hT : 1 ≤ T) (hL : gramMaxEig U ≤ L_B) :
    ((T : ℝ) / ((T : ℝ) + blockCondNumber U s L_B)) * (exactBlockDispNorm U s) ^ 2 ≤
        dualProgress U s (dualPGD U s (1 / L_B) T) ∧
      dualProgress U s (dualPGD U s (1 / L_B) T) ≤ (exactBlockDispNorm U s) ^ 2 := by
  refine ⟨?_, dualProgress_le_exactBlockDispNorm_sq hne (dualPGD_nonneg U s (1 / L_B) T)⟩
  have hG : gramMatrix U ≠ 0 := gramMatrix_ne_zero_of_energy_pos hne hE
  obtain ⟨hr_pos, hr_le⟩ := blockRayleigh_pos_and_le_maxEig hne hE
  have hL₀ : 0 < L_B := hr_pos.trans_le (hr_le.trans hL)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hχ : 1 ≤ blockCondNumber U s L_B := one_le_blockCondNumber hne hE hL
  have hDpos : 0 < (exactBlockDispNorm U s) ^ 2 :=
    sq_pos_of_pos (exactBlockDispNorm_pos_of_energy_pos hne hE)
  set χ := blockCondNumber U s L_B
  have hden_pos : 0 < (T : ℝ) + χ := by linarith
  let c : ℝ := (T : ℝ) / ((T : ℝ) + χ)
  have hc_nn : 0 ≤ c := div_nonneg hTpos.le hden_pos.le
  obtain ⟨hlam_nn, _, _, _, _⟩ := minNormOptMultiplier_kkt hne
  have hμ : ∀ j, 0 ≤ (c • minNormOptMultiplier U s) j := fun j ↦
    mul_nonneg hc_nn (hlam_nn j)
  have hcomp := dualObj_dualPGDIter_inv_ge U s hL₀ hL hT hμ
  obtain ⟨hphi, hnorm⟩ := dualObj_smul_minNormOptMultiplier hne c
  rw [hphi, hnorm] at hcomp
  have hχ_mul : L_B * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) =
      χ * (exactBlockDispNorm U s) ^ 2 := by
    dsimp only [χ]
    rw [blockCondNumber_def, div_mul_cancel₀ _ hDpos.ne']
  have halg : 2 * ((c - (1 / 2 : ℝ) * c ^ 2) * (exactBlockDispNorm U s) ^ 2 -
      (L_B / (2 * (T : ℝ))) *
        (c ^ 2 * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s))) =
      ((T : ℝ) / ((T : ℝ) + χ)) * (exactBlockDispNorm U s) ^ 2 := by
    have hrew : (L_B / (2 * (T : ℝ))) *
        (c ^ 2 * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s)) =
        (c ^ 2 / (2 * (T : ℝ))) * (L_B * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s)) :=
      by ring
    rw [hrew, hχ_mul]
    dsimp only [c]
    field_simp [hTpos.ne', hden_pos.ne']
    ring
  rw [dualPGD_of_gram_ne_zero hG, dualProgress_def]
  linarith

/-- Primal displacement error identity and upper bound against `exactBlockProj U s` for any
nonnegative multiplier `lam ≥ 0`. -/
theorem norm_sq_primalDisp_sub_exactBlockProj {U : Matrix (Fin b) (Fin q) ℝ} {s lam : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hlam : ∀ j, 0 ≤ lam j) :
    ‖primalDisp U lam - exactBlockProj U s‖ ^ 2 =
        (exactBlockDispNorm U s) ^ 2 - dualProgress U s lam +
          2 * (lam ⬝ᵥ (U *ᵥ (exactBlockProj U s).ofLp + s)) ∧
      ‖primalDisp U lam - exactBlockProj U s‖ ^ 2 ≤
        (exactBlockDispNorm U s) ^ 2 - dualProgress U s lam := by
  have hid := norm_sq_primalDisp_sub_eq U s lam (exactBlockProj U s)
  rw [← exactBlockDispNorm_def] at hid
  have hslack : lam ⬝ᵥ (U *ᵥ (exactBlockProj U s).ofLp + s) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j)
        (mem_blockPolyhedron_iff.mp (exactBlockProj_mem hne) j)
  exact ⟨hid, by linarith⟩

/-- **Finite-depth displacement error** (`eq:block-displacement-error`): for nonempty `C_B(z)`,
`0 < E_B`, `1 ≤ T`, and `ρ_B ≤ L_B`, the finite-depth primal displacement `Δ_T = Δ(λ^T)` satisfies
`‖Δ_T - Δ_⋆‖² ≤ D_B² - c_{B,T} ≤ (χ_B / (T + χ_B)) D_B²`. -/
theorem finite_depth_displacement_error [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {L_B : ℝ} {T : ℕ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hT : 1 ≤ T) (hL : gramMaxEig U ≤ L_B) :
    let ΔT := primalDisp U (dualPGD U s (1 / L_B) T)
    let cBT := dualProgress U s (dualPGD U s (1 / L_B) T)
    ‖ΔT - exactBlockProj U s‖ ^ 2 ≤ (exactBlockDispNorm U s) ^ 2 - cBT ∧
      (exactBlockDispNorm U s) ^ 2 - cBT ≤
        (blockCondNumber U s L_B / ((T : ℝ) + blockCondNumber U s L_B)) *
          (exactBlockDispNorm U s) ^ 2 := by
  dsimp only
  have herr := (norm_sq_primalDisp_sub_exactBlockProj hne (dualPGD_nonneg U s (1 / L_B) T)).2
  have hsand := (dualProgress_inv_step_sandwich hne hE hT hL).1
  have hχ : 1 ≤ blockCondNumber U s L_B := one_le_blockCondNumber hne hE hL
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  set χ := blockCondNumber U s L_B
  have hden_pos : 0 < (T : ℝ) + χ := by linarith
  have hsub : (exactBlockDispNorm U s) ^ 2 -
      ((T : ℝ) / ((T : ℝ) + χ)) * (exactBlockDispNorm U s) ^ 2 =
      (χ / ((T : ℝ) + χ)) * (exactBlockDispNorm U s) ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  exact ⟨herr, by linarith⟩

/-- Zero-energy displacement error collapse: when `blockEnergy s = 0` and `0 ≤ L_B`, both the
finite-depth displacement and `exactBlockProj U s` vanish. -/
theorem finite_depth_displacement_error_zero_energy (U : Matrix (Fin b) (Fin q) ℝ)
    {s : Fin b → ℝ} {L_B : ℝ} (T : ℕ) (hE : blockEnergy s = 0) (hL : 0 ≤ L_B) :
    primalDisp U (dualPGD U s (1 / L_B) T) = 0 ∧ exactBlockProj U s = 0 := by
  rw [dualPGD_eq_zero_of_energy_eq_zero U (div_nonneg zero_le_one hL) hE T, primalDisp_zero]
  exact ⟨rfl, exactBlockProj_eq_zero_of_energy_eq_zero hE⟩

end ExactBlockComparison

/-! ### 5. Gershgorin Step-Size Choice and Amplified-Step Finite-Depth Bounds -/

section GershgorinAndAmplifiedStep

variable {q m b : ℕ}

/-- Gershgorin upper bound on the block Gram spectral norm: `ρ_B ≤ ‖G_B‖_∞`. -/
theorem gramMaxEig_le_gramInfNorm [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) :
    gramMaxEig U ≤ gramInfNorm U := by
  rw [gramMaxEig_def, gramInfNorm_def]
  have hle1 := (gramMatrix_isHermitian U).maxEigenvalue_le_spectralRadius
  have hle2 := (gramMatrix_isHermitian U).spectralRadius_le_sup'_rowAbsSum
  refine (hle1.trans hle2).trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  rw [Finset.add_sum_erase Finset.univ (fun j ↦ |gramMatrix U i j|) (Finset.mem_univ i)]
  exact Finset.le_sup' (fun k : Fin b ↦ ∑ j : Fin b, |gramMatrix U k j|) (Finset.mem_univ i)

/-- Every entry of `gramMatrix U` has absolute value at most `1` whenever every row of `U` has
Euclidean norm at most `1`. -/
theorem abs_gramMatrix_apply_le_one {U : Matrix (Fin b) (Fin q) ℝ}
    (hrow : ∀ r : Fin b, ‖WithLp.toLp 2 (U r)‖ ≤ 1) (i j : Fin b) :
    |gramMatrix U i j| ≤ 1 := by
  have hentry : gramMatrix U i j = ⟪WithLp.toLp 2 (U i), WithLp.toLp 2 (U j)⟫_ℝ := by
    rw [gramMatrix_def, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hentry]
  calc
    |⟪WithLp.toLp 2 (U i), WithLp.toLp 2 (U j)⟫_ℝ|
        ≤ ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (U j)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (hrow i) (hrow j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- When every row of `U` has Euclidean norm at most `1`, `gramInfNorm U ≤ b`. -/
theorem gramInfNorm_le_card_of_row_norm_le_one [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hrow : ∀ r : Fin b, ‖WithLp.toLp 2 (U r)‖ ≤ 1) :
    gramInfNorm U ≤ (b : ℝ) := by
  rw [gramInfNorm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  calc
    ∑ j : Fin b, |gramMatrix U i j| ≤ ∑ _ : Fin b, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ abs_gramMatrix_apply_le_one hrow i j
    _ = (b : ℝ) := by simp

/-- Every normalized row submatrix `blockMatrix (fullRowMatrix ε a) idx` satisfies
`gramInfNorm ≤ b`. -/
theorem gramInfNorm_blockMatrix_fullRowMatrix_le [NeZero b] (ε : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (idx : Fin b → Fin m) :
    gramInfNorm (blockMatrix (fullRowMatrix ε a) idx) ≤ (b : ℝ) := by
  refine gramInfNorm_le_card_of_row_norm_le_one fun r ↦ ?_
  have hrow : WithLp.toLp 2 (blockMatrix (fullRowMatrix ε a) idx r) =
      normalizedRow ε (a (idx r)) := by
    ext k
    simp only [blockMatrix_apply, fullRowMatrix_apply]
  rw [hrow]
  exact norm_normalizedRow_le_one ε (a (idx r))

/-- **Block descent with an amplified Gershgorin step** (`cor:gershgorin`,
`eq:gershgorin-progress`): for nonempty `C_B(z)`, `0 < ω < 2`, `‖G_B‖_∞ ≤ lB`, `0 < lB`, and
`1 ≤ T`, step size `α = ω / lB` guarantees `c_{B,T} ≥ (ω (2 - ω) / lB) E_B`. -/
theorem dualProgress_ge_gershgorin [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {ω lB : ℝ} {T : ℕ} (hne : (blockPolyhedron U s).Nonempty)
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hlB : gramInfNorm U ≤ lB) (hlB₀ : 0 < lB) (hT : 1 ≤ T) :
    (ω * (2 - ω) / lB) * blockEnergy s ≤ dualProgress U s (dualPGD U s (ω / lB) T) := by
  have hα₀ : 0 < ω / lB := div_pos hω₀ hlB₀
  rcases eq_or_lt_of_le (blockEnergy_nonneg s) with hE0 | hEpos
  · rw [← hE0, mul_zero, dualPGD_eq_zero_of_energy_eq_zero U hα₀.le hE0.symm T, dualProgress_zero]
  · have hG : gramMatrix U ≠ 0 := gramMatrix_ne_zero_of_energy_pos hne hEpos
    have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
    have hρ_le : gramMaxEig U ≤ lB := (gramMaxEig_le_gramInfNorm U).trans hlB
    have hα_prod : (ω / lB) * gramMaxEig U ≤ ω := by
      calc
        (ω / lB) * gramMaxEig U ≤ (ω / lB) * lB :=
          mul_le_mul_of_nonneg_left hρ_le hα₀.le
        _ = ω := div_mul_cancel₀ ω hlB₀.ne'
    have hα₂ : ω / lB < 2 / gramMaxEig U := (lt_div_iff₀ hρ_pos).mpr (hα_prod.trans_lt hω₂)
    obtain ⟨h1, h2, _⟩ := dualProgress_ge_of_stable_step hG hα₀ hα₂ hEpos hT
    have hcoef : ω * (2 - ω) / lB ≤ (ω / lB) * (2 - (ω / lB) * gramMaxEig U) := by
      have hsub : 2 - ω ≤ 2 - (ω / lB) * gramMaxEig U := by linarith
      calc
        ω * (2 - ω) / lB = (ω / lB) * (2 - ω) := by ring
        _ ≤ (ω / lB) * (2 - (ω / lB) * gramMaxEig U) := mul_le_mul_of_nonneg_left hsub hα₀.le
    exact (mul_le_mul_of_nonneg_right hcoef hEpos.le).trans (h2.trans h1)

/-- Overshoot penalty `ξ(x) = max 0 (x - 1) / (2 - x)` governing PGD step sizes exceeding
`1 / ρ_B`. -/
noncomputable def overshootPenalty (x : ℝ) : ℝ :=
  max 0 (x - 1) / (2 - x)

/-- Definitional unfolding of `overshootPenalty`. -/
theorem overshootPenalty_def (x : ℝ) :
    overshootPenalty x = max 0 (x - 1) / (2 - x) := by rfl

/-- `overshootPenalty x` is nonnegative for every `x < 2`. -/
theorem overshootPenalty_nonneg {x : ℝ} (hx : x < 2) : 0 ≤ overshootPenalty x := by
  rw [overshootPenalty_def]
  exact div_nonneg (le_max_left 0 _) (by linarith)

/-- `overshootPenalty x = 0` whenever `x ≤ 1`. -/
theorem overshootPenalty_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : overshootPenalty x = 0 := by
  rw [overshootPenalty_def, max_eq_left (by linarith), zero_div]

/-- `overshootPenalty` is monotone on `(-∞, 2)`. -/
theorem overshootPenalty_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 2) :
    overshootPenalty x ≤ overshootPenalty y := by
  rw [overshootPenalty_def, overshootPenalty_def]
  have hx2 : 0 < 2 - x := by linarith
  have hy2 : 0 < 2 - y := by linarith
  rw [div_le_div_iff₀ hx2 hy2]
  exact mul_le_mul (max_le_max_left 0 (by linarith)) (by linarith) hy2.le (le_max_left 0 _)

/-- Numerical benchmark values at `ω = 1.8`: `ξ_{1.8} = 4` and `1.8 * (2 - 1.8) = 0.36`. -/
theorem overshootPenalty_nine_fifths :
    overshootPenalty (1.8 : ℝ) = 4 ∧ (1.8 : ℝ) * (2 - 1.8) = 0.36 := by
  rw [overshootPenalty_def]
  refine ⟨?_, by norm_num⟩
  have hmax : max (0 : ℝ) (1.8 - 1) = 1.8 - 1 := max_eq_right (by norm_num : (0 : ℝ) ≤ 1.8 - 1)
  rw [hmax]
  norm_num

private lemma telesc_stable_step_ineq [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) (s : Fin b → ℝ) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2 / gramMaxEig U) (T : ℕ)
    {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    (T : ℝ) * (dualObj U s μ - dualObj U s (dualPGDIter U s α T)) ≤
      (μ ⬝ᵥ μ) / (2 * α) +
        overshootPenalty (α * gramMaxEig U) * dualObj U s (dualPGDIter U s α T) := by
  set ρ := gramMaxEig U
  have hρ_pos : 0 < ρ := gramMaxEig_pos_of_ne_zero hG
  have hprod : α * ρ < 2 := (lt_div_iff₀ hρ_pos).mp hα₂
  let A : ℝ := 1 / α - ρ / 2
  let B : ℝ := max 0 (ρ - 1 / α) / 2
  have hA_eq : A = (2 - α * ρ) / (2 * α) := by dsimp only [A]; field_simp [hα₀.ne']
  have hA_pos : 0 < A := by rw [hA_eq]; exact div_pos (by linarith) (by positivity)
  have hBA : B / A = overshootPenalty (α * ρ) := by
    have h1 : ρ - 1 / α = α⁻¹ * (α * ρ - 1) := by field_simp [hα₀.ne']
    have hmax : max 0 (ρ - 1 / α) = max 0 (α * ρ - 1) / α := by
      rw [h1, ← mul_zero α⁻¹, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hα₀.le), mul_zero,
        div_eq_inv_mul]
    dsimp only [B]
    rw [hmax, hA_eq, overshootPenalty_def]
    have h2mp : 2 - α * ρ ≠ 0 := by linarith
    field_simp [hα₀.ne', h2mp]
  let q : ℕ → (Fin b → ℝ) := fun t ↦ dualPGDIter U s α (t + 1) - dualPGDIter U s α t
  let g : ℕ → ℝ := fun t ↦ dualObj U s (dualPGDIter U s α t)
  have hq_sum : ∑ t ∈ Finset.range T, (q t ⬝ᵥ q t) ≤ g T / A := by
    have hsum_q := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      dualObj_dualPGDIter_succ_sub_ge U s hα₀ t
    rw [← Finset.mul_sum, Finset.sum_range_sub g T] at hsum_q
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [dualPGDIter_zero, dualObj_zero]
    rw [hg0, sub_zero] at hsum_q
    exact (le_div_iff₀' hA_pos).mpr hsum_q
  have hmono := monotone_dualObj_dualPGDIter U s hα₀ hprod.le
  let f : ℕ → ℝ := fun t ↦ (dualPGDIter U s α t - μ) ⬝ᵥ (dualPGDIter U s α t - μ)
  have hstep : ∀ t ∈ Finset.range T,
      dualObj U s μ - g T ≤ (f t - f (t + 1)) / (2 * α) + B * (q t ⬝ᵥ q t) := fun t ht ↦ by
    have hm : g (t + 1) ≤ g T := hmono (Finset.mem_range.mp ht)
    have hc := dualObj_sub_dualPGDIter_succ_le U s hα₀ t hμ
    dsimp only at hc
    have hB_le : (ρ - 1 / α) / 2 ≤ B :=
      div_le_div_of_nonneg_right (le_max_right 0 _) two_pos.le
    have hq_le : ((ρ - 1 / α) / 2) * (q t ⬝ᵥ q t) ≤ B * (q t ⬝ᵥ q t) :=
      mul_le_mul_of_nonneg_right hB_le (dotProduct_self_nonneg _)
    dsimp only [f, g, q] at hm hc hq_le ⊢
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_range_sub' f T, ← Finset.mul_sum] at hsum
  have hf0 : f 0 = μ ⬝ᵥ μ := by dsimp only [f]; rw [dualPGDIter_zero, zero_sub, neg_dotProduct_neg]
  have hfT : 0 ≤ f T := dotProduct_self_nonneg _
  have hBq : B * ∑ t ∈ Finset.range T, (q t ⬝ᵥ q t) ≤ overshootPenalty (α * ρ) * g T := by
    calc
      B * ∑ t ∈ Finset.range T, (q t ⬝ᵥ q t) ≤ B * (g T / A) :=
        mul_le_mul_of_nonneg_left hq_sum (div_nonneg (le_max_left 0 _) two_pos.le)
      _ = (B / A) * g T := by ring
      _ = overshootPenalty (α * ρ) * g T := by rw [hBA]
  have hdrop : (f 0 - f T) / (2 * α) ≤ (μ ⬝ᵥ μ) / (2 * α) := by
    rw [hf0]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **General stable-step finite-depth comparison inequality** (`app:gershgorin`): when
`G_B ≠ 0`, `0 < α < 2 / ρ_B`, `1 ≤ T`, and `μ ≥ 0`,
`φ(λ^T) ≥ (T / (T + ξ_α)) (φ(μ) - ‖μ‖² / (2 α T))` with `ξ_α = overshootPenalty (α ρ_B)`. -/
theorem dualObj_dualPGDIter_ge_of_stable_step [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) (s : Fin b → ℝ) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2 / gramMaxEig U) {T : ℕ} (hT : 1 ≤ T)
    {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    ((T : ℝ) / ((T : ℝ) + overshootPenalty (α * gramMaxEig U))) *
        (dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α * (T : ℝ))) ≤
      dualObj U s (dualPGDIter U s α T) := by
  have htel := telesc_stable_step_ineq hG s hα₀ hα₂ T hμ
  have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hprod : α * gramMaxEig U < 2 := (lt_div_iff₀ hρ_pos).mp hα₂
  have hξ_nn : 0 ≤ overshootPenalty (α * gramMaxEig U) := overshootPenalty_nonneg hprod
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hden_pos : 0 < (T : ℝ) + overshootPenalty (α * gramMaxEig U) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have halg : (T : ℝ) * (dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α * (T : ℝ))) =
      (T : ℝ) * dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α) := by
    field_simp [hTpos.ne', hα₀.ne']
  linarith

private lemma dualObj_dualPGDIter_ge_of_omega_bound [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) (s : Fin b → ℝ) {α ω : ℝ}
    (hα₀ : 0 < α) (hαω : α * gramMaxEig U ≤ ω) (hω₂ : ω < 2) {T : ℕ} (hT : 1 ≤ T)
    {μ : Fin b → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    ((T : ℝ) / ((T : ℝ) + overshootPenalty ω)) *
        (dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α * (T : ℝ))) ≤
      dualObj U s (dualPGDIter U s α T) := by
  have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hα₂ : α < 2 / gramMaxEig U := (lt_div_iff₀ hρ_pos).mpr (hαω.trans_lt hω₂)
  have htel := telesc_stable_step_ineq hG s hα₀ hα₂ T hμ
  have hphi_nn : 0 ≤ dualObj U s (dualPGDIter U s α T) :=
    dualObj_dualPGDIter_nonneg U s hα₀ (hαω.trans hω₂.le) T
  have hξ_mul : overshootPenalty (α * gramMaxEig U) * dualObj U s (dualPGDIter U s α T) ≤
      overshootPenalty ω * dualObj U s (dualPGDIter U s α T) :=
    mul_le_mul_of_nonneg_right (overshootPenalty_mono hαω hω₂) hphi_nn
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hξ_nn : 0 ≤ overshootPenalty ω := overshootPenalty_nonneg hω₂
  have hden_pos : 0 < (T : ℝ) + overshootPenalty ω := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have halg : (T : ℝ) * (dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α * (T : ℝ))) =
      (T : ℝ) * dualObj U s μ - (μ ⬝ᵥ μ) / (2 * α) := by
    field_simp [hTpos.ne', hα₀.ne']
  linarith

/-- **Amplified Gershgorin finite-depth progress bound** (`app:gershgorin`): for nonempty
`C_B(z)`, `0 < E_B`, `0 < ω < 2`, `‖G_B‖_∞ ≤ lB`, and `1 ≤ T`,
`c_{B,T} ≥ E_B * max(ω (2 - ω) / lB, (T / (T + ξ_ω)) * (r_B + lB / (ω T))⁻¹)`. -/
theorem dualProgress_gershgorin_finite_depth_ge [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    {s : Fin b → ℝ} {ω lB : ℝ} {T : ℕ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hlB : gramInfNorm U ≤ lB) (hT : 1 ≤ T) :
    blockEnergy s *
        max (ω * (2 - ω) / lB)
          (((T : ℝ) / ((T : ℝ) + overshootPenalty ω)) *
            (blockRayleigh U s + lB / (ω * (T : ℝ)))⁻¹) ≤
      dualProgress U s (dualPGD U s (ω / lB) T) := by
  have hG : gramMatrix U ≠ 0 := gramMatrix_ne_zero_of_energy_pos hne hE
  have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hρ_le : gramMaxEig U ≤ lB := (gramMaxEig_le_gramInfNorm U).trans hlB
  have hlB₀ : 0 < lB := hρ_pos.trans_le hρ_le
  rw [mul_max_of_nonneg _ _ hE.le]
  refine max_le ?_ ?_
  · rw [mul_comm]
    exact dualProgress_ge_gershgorin hne hω₀ hω₂ hlB hlB₀ hT
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hr_pos : 0 < blockRayleigh U s := (blockRayleigh_pos_and_le_maxEig hne hE).1
    set d := blockRayleigh U s + lB / (ω * (T : ℝ))
    have hd_pos : 0 < d := add_pos hr_pos (div_pos hlB₀ (mul_pos hω₀ hTpos))
    let c := d⁻¹
    have hμ : ∀ j, 0 ≤ (c • posPart s) j := fun j ↦
      mul_nonneg (inv_nonneg.mpr hd_pos.le) (posPart_nonneg s j)
    have hα₀ : 0 < ω / lB := div_pos hω₀ hlB₀
    have hαω : (ω / lB) * gramMaxEig U ≤ ω := by
      calc
        (ω / lB) * gramMaxEig U ≤ (ω / lB) * lB := mul_le_mul_of_nonneg_left hρ_le hα₀.le
        _ = ω := div_mul_cancel₀ ω hlB₀.ne'
    have hcomp := dualObj_dualPGDIter_ge_of_omega_bound hG s hα₀ hαω hω₂ hT hμ
    obtain ⟨hphi, hnorm⟩ := dualObj_smul_posPart U hE c
    rw [hphi, hnorm] at hcomp
    have hinner : 2 * ((c - (1 / 2 : ℝ) * blockRayleigh U s * c ^ 2) * blockEnergy s -
        (c ^ 2 * blockEnergy s) / (2 * (ω / lB) * (T : ℝ))) = blockEnergy s * d⁻¹ := by
      dsimp only [c, d]
      field_simp [hω₀.ne', hlB₀.ne', hTpos.ne', hd_pos.ne']
      ring
    rw [dualPGD_of_gram_ne_zero hG, dualProgress_def]
    have hmul2 := mul_le_mul_of_nonneg_left hcomp two_pos.le
    rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hinner] at hmul2
    have hcomm : ((T : ℝ) / ((T : ℝ) + overshootPenalty ω)) * (blockEnergy s * d⁻¹) =
        blockEnergy s * (((T : ℝ) / ((T : ℝ) + overshootPenalty ω)) * d⁻¹) := by ring
    rwa [hcomm] at hmul2

/-- Amplified Gershgorin block condition ratio `χ_{ω,B} = lB ‖λ†‖² / (ω D_B²)`. -/
noncomputable def amplifiedBlockCondNumber (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ)
    (lB ω : ℝ) : ℝ :=
  lB * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) /
    (ω * (exactBlockDispNorm U s) ^ 2)

/-- Definitional unfolding of `amplifiedBlockCondNumber`. -/
theorem amplifiedBlockCondNumber_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (lB ω : ℝ) :
    amplifiedBlockCondNumber U s lB ω =
      lB * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) /
        (ω * (exactBlockDispNorm U s) ^ 2) := by rfl

/-- **Exact-projection progress bound for the amplified Gershgorin step** (`app:gershgorin`): for
nonempty `C_B(z)`, `0 < E_B`, `0 < ω < 2`, `‖G_B‖_∞ ≤ lB`, and `1 ≤ T`,
`c_{B,T} ≥ (T / (T + ξ_ω)) * (T / (T + χ_{ω,B})) * D_B²`. -/
theorem dualProgress_gershgorin_exact_proj_ge [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    {s : Fin b → ℝ} {ω lB : ℝ} {T : ℕ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s)
    (hω₀ : 0 < ω) (hω₂ : ω < 2) (hlB : gramInfNorm U ≤ lB) (hT : 1 ≤ T) :
    ((T : ℝ) / ((T : ℝ) + overshootPenalty ω)) *
        ((T : ℝ) / ((T : ℝ) + amplifiedBlockCondNumber U s lB ω)) *
        (exactBlockDispNorm U s) ^ 2 ≤
      dualProgress U s (dualPGD U s (ω / lB) T) := by
  have hG : gramMatrix U ≠ 0 := gramMatrix_ne_zero_of_energy_pos hne hE
  have hρ_pos : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  have hρ_le : gramMaxEig U ≤ lB := (gramMaxEig_le_gramInfNorm U).trans hlB
  have hlB₀ : 0 < lB := hρ_pos.trans_le hρ_le
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hDpos : 0 < (exactBlockDispNorm U s) ^ 2 :=
    sq_pos_of_pos (exactBlockDispNorm_pos_of_energy_pos hne hE)
  set χω := amplifiedBlockCondNumber U s lB ω
  have hχω_nn : 0 ≤ χω := by
    dsimp only [χω]
    rw [amplifiedBlockCondNumber_def]
    exact div_nonneg (mul_nonneg hlB₀.le (dotProduct_self_nonneg _)) (mul_pos hω₀ hDpos).le
  have hden_pos : 0 < (T : ℝ) + χω := by linarith
  let c : ℝ := (T : ℝ) / ((T : ℝ) + χω)
  obtain ⟨hlam_nn, _, _, _, _⟩ := minNormOptMultiplier_kkt hne
  have hμ : ∀ j, 0 ≤ (c • minNormOptMultiplier U s) j := fun j ↦
    mul_nonneg (div_nonneg hTpos.le hden_pos.le) (hlam_nn j)
  have hα₀ : 0 < ω / lB := div_pos hω₀ hlB₀
  have hαω : (ω / lB) * gramMaxEig U ≤ ω := by
    calc
      (ω / lB) * gramMaxEig U ≤ (ω / lB) * lB := mul_le_mul_of_nonneg_left hρ_le hα₀.le
      _ = ω := div_mul_cancel₀ ω hlB₀.ne'
  have hcomp := dualObj_dualPGDIter_ge_of_omega_bound hG s hα₀ hαω hω₂ hT hμ
  obtain ⟨hphi, hnorm⟩ := dualObj_smul_minNormOptMultiplier hne c
  rw [hphi, hnorm] at hcomp
  have hχ_mul : lB * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s) =
      χω * (ω * (exactBlockDispNorm U s) ^ 2) := by
    dsimp only [χω]
    rw [amplifiedBlockCondNumber_def, div_mul_cancel₀ _ (mul_pos hω₀ hDpos).ne']
  have hinner : 2 * ((c - (1 / 2 : ℝ) * c ^ 2) * (exactBlockDispNorm U s) ^ 2 -
      (c ^ 2 * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s)) /
        (2 * (ω / lB) * (T : ℝ))) =
      ((T : ℝ) / ((T : ℝ) + χω)) * (exactBlockDispNorm U s) ^ 2 := by
    have hrew : (c ^ 2 * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s)) /
        (2 * (ω / lB) * (T : ℝ)) =
        (c ^ 2 / (2 * ω * (T : ℝ))) *
          (lB * (minNormOptMultiplier U s ⬝ᵥ minNormOptMultiplier U s)) := by
      field_simp [hω₀.ne', hlB₀.ne', hTpos.ne']
    rw [hrew, hχ_mul]
    dsimp only [c]
    field_simp [hω₀.ne', hTpos.ne', hden_pos.ne']
    ring
  rw [dualPGD_of_gram_ne_zero hG, dualProgress_def]
  have hmul2 := mul_le_mul_of_nonneg_left hcomp two_pos.le
  rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hinner, ← mul_assoc] at hmul2
  exact hmul2

/-- For a nonzero block Gram matrix (`G_B ≠ 0`) and a positive spectral/Rayleigh estimate
`0 < Lhat`, the inverse step size `Lhat⁻¹` satisfies the PGD stability bound
`Lhat⁻¹ < 2 / gramMaxEig U` if and only if `gramMaxEig U / 2 < Lhat`. -/
theorem rayleigh_step_stable_iff [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) {Lhat : ℝ} (hLhat : 0 < Lhat) :
    Lhat⁻¹ < 2 / gramMaxEig U ↔ gramMaxEig U / 2 < Lhat := by
  have hρ : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
  rw [← one_div, div_lt_div_iff₀ hLhat hρ, div_lt_iff₀ two_pos]
  constructor <;> intro h <;> linarith

end GershgorinAndAmplifiedStep

end Papers.arxiv_2610_38197
