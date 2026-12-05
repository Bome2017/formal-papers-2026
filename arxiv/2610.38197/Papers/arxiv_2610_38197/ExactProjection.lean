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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2610_38197.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous

/-!
# Exact Block Projection, Parallel Extrapolation, and Local Quadratic Rate

Analysis of the exact minimum-displacement block projection `Δ_⋆ = P_{C_B(z)}(0)` on finite-
dimensional Euclidean space `EuclideanSpace ℝ (Fin q)`, its geometric Rayleigh and Gram spectral
lower bounds, its exact equivalence along the positive-violation ray to adaptive extrapolated
parallel subgradient projection, and local quadratic decrease of feasibility distance near a
feasible point under active-constraint `C^2` smoothness and a local residual error bound.

## Main declarations

- **Fejér descent & distance bound for exact block projection**:
  `inner_exactBlockProj_sub_le_neg_norm_sq`, `norm_add_smul_exactBlockProj_sub_sq_le`,
  `exactBlockDispNorm_le_infDist`, `exact_block_proj_fejer_descent`.
- **Geometric Rayleigh and spectral lower bounds**:
  `blockEnergy_div_blockRayleigh_le_norm_sq`, `exact_block_proj_gram_lower_bound`.
- **Extrapolated parallel subgradient projection & dual ray maximization**:
  `violatedCount`, `avgViolatedDisp`, `parallelExtrapConst`, `violatedCount_pos_of_energy_pos`,
  `parallelExtrapConst_eq`, `inv_parallelExtrapConst_smul_avgViolatedDisp`,
  `isMaxOn_dualObj_posPart_ray`, `dualObj_posPart_ray_max_eq`,
  `primalDisp_dualPGDIter_one_eq_avgViolatedDisp`.
- **Local quadratic decrease of infeasibility**:
  `eq_gradient_of_mem_hilbertSubdiff_of_hasFDerivAt`,
  `apply_add_le_of_contDiffOn_two_hessian_le`, `activeSet`,
  `local_quadratic_infeasibility_decrease`.
- **Single-row halfspace equivalence, scaling invariance & `b = 1` projection**:
  `mem_linearizationHalfspace_iff_normalized`, `normalizedRow_zero_smul_of_pos`,
  `normalizedResidual_zero_smul_of_pos`, `singleRowSKMDisp_smul_of_pos`,
  `exactBlockProj_singleton_eq_singleRowSKMDisp`, `exactBlockProj_singleRow_eq_singleRowSKMDisp`,
  `add_exactBlockProj_singleRow_eq_nearestPointProj_linearizationHalfspace`,
  `add_singleRowSKMDisp_eq_nearestPointProj_linearizationHalfspace`.

## Source correspondence

Formalizes `04_method.tex` (Section `sec:single-block`, lines 18–36) and Appendices
`lem:exact-fejer`, `lem:gram-bound`, `app:ray-connection`, and `prop:local-quadratic` of
`arXiv:2610.38197v1` (`sections/app_a_theory.tex`, lines 333–380):

- `04_method.tex` (L18–36): `mem_linearizationHalfspace_iff_normalized`,
  `normalizedRow_zero_smul_of_pos`, `normalizedResidual_zero_smul_of_pos`,
  `exactBlockProj_singleRow_eq_singleRowSKMDisp`,
  `add_exactBlockProj_singleRow_eq_nearestPointProj_linearizationHalfspace`,
  `add_singleRowSKMDisp_eq_nearestPointProj_linearizationHalfspace`.
- `\label{lem:exact-fejer}`: `norm_add_smul_exactBlockProj_sub_sq_le`,
  `exactBlockDispNorm_le_infDist`, `exact_block_proj_fejer_descent`.
- `\label{lem:gram-bound}`: `blockEnergy_div_blockRayleigh_le_norm_sq`,
  `exact_block_proj_gram_lower_bound`.
- `\label{app:ray-connection}`: `violatedCount`, `avgViolatedDisp`, `parallelExtrapConst`,
  `parallelExtrapConst_eq`, `inv_parallelExtrapConst_smul_avgViolatedDisp`,
  `isMaxOn_dualObj_posPart_ray`, `dualObj_posPart_ray_max_eq`,
  `primalDisp_dualPGDIter_one_eq_avgViolatedDisp`.
- `\label{prop:local-quadratic}`: `eq_gradient_of_mem_hilbertSubdiff_of_hasFDerivAt`,
  `apply_add_le_of_contDiffOn_two_hessian_le`, `activeSet`,
  `local_quadratic_infeasibility_decrease`.

## Formalization Notes

None.
-/

public section

open Set BigOperators Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38197

/-! ### Descent and Geometric Lower Bounds for Exact Block Projection -/

section ExactFejerAndGramBound

variable {q m b : ℕ}

/-- Projection optimality inner-product bound for `exactBlockProj`: if `zStar - z` lies in the
block polyhedron `blockPolyhedron U s`, then `⟪exactBlockProj U s, z - zStar⟫_ℝ` is at most
`-(exactBlockDispNorm U s) ^ 2`. -/
theorem inner_exactBlockProj_sub_le_neg_norm_sq {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {z zStar : EuclideanSpace ℝ (Fin q)} (hz : zStar - z ∈ blockPolyhedron U s) :
    ⟪exactBlockProj U s, z - zStar⟫_ℝ ≤ -(exactBlockDispNorm U s) ^ 2 := by
  have hne : (blockPolyhedron U s).Nonempty := ⟨zStar - z, hz⟩
  have hvi := Metric.inner_sub_nearestPointProj_le_zero hne (isClosed_blockPolyhedron U s)
    (convex_blockPolyhedron U s) 0 hz
  rw [← exactBlockProj_def, zero_sub, inner_neg_left] at hvi
  have heq : ⟪exactBlockProj U s, zStar - z - exactBlockProj U s⟫_ℝ =
      -⟪exactBlockProj U s, z - zStar⟫_ℝ - (exactBlockDispNorm U s) ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, ← exactBlockDispNorm_def,
      show zStar - z = -(z - zStar) by abel, inner_neg_right]
  linarith

/-- Polyhedral Fejér identity bound for relaxed exact block projection: for any `η ≥ 0` and any
target `zStar` with `zStar - z ∈ blockPolyhedron U s`, the relaxed update
`z + η • exactBlockProj U s` decreases squared distance to `zStar` by at least
`η * (2 - η) * (exactBlockDispNorm U s) ^ 2`. -/
theorem norm_add_smul_exactBlockProj_sub_sq_le {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {z zStar : EuclideanSpace ℝ (Fin q)} {η : ℝ}
    (hz : zStar - z ∈ blockPolyhedron U s) (hη : 0 ≤ η) :
    ‖(z + η • exactBlockProj U s) - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - η * (2 - η) * (exactBlockDispNorm U s) ^ 2 := by
  have hvi := inner_exactBlockProj_sub_le_neg_norm_sq hz
  have hadd : (z + η • exactBlockProj U s) - zStar = (z - zStar) + η • exactBlockProj U s := by
    abel
  rw [hadd, norm_add_sq_real, inner_smul_right, real_inner_comm (exactBlockProj U s), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη, mul_pow, ← exactBlockDispNorm_def]
  have hmul : 2 * (η * ⟪exactBlockProj U s, z - zStar⟫_ℝ) ≤
      2 * (η * -(exactBlockDispNorm U s) ^ 2) := by
    nlinarith
  linarith

/-- Whenever every feasible displacement `zStar - z` (`zStar ∈ feasibleSet h`) lies in
`blockPolyhedron U s` and `feasibleSet h` is nonempty, the exact minimum-displacement norm is
bounded above by the Euclidean distance `Metric.infDist z (feasibleSet h)`. -/
theorem exactBlockDispNorm_le_infDist {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    (hne_feas : (feasibleSet h).Nonempty)
    (hcont : ∀ zStar ∈ feasibleSet h, zStar - z ∈ blockPolyhedron U s) :
    exactBlockDispNorm U s ≤ Metric.infDist z (feasibleSet h) := by
  rcases hne_feas with ⟨w₀, hw₀⟩
  have hne_poly : (blockPolyhedron U s).Nonempty := ⟨w₀ - z, hcont w₀ hw₀⟩
  have hproj_dist : exactBlockDispNorm U s = Metric.infDist 0 (blockPolyhedron U s) := by
    rw [exactBlockDispNorm_def, exactBlockProj_def]
    simpa only [zero_sub, norm_neg] using
      Metric.norm_sub_nearestPointProj_eq_infDist hne_poly (isClosed_blockPolyhedron U s)
        (convex_blockPolyhedron U s) 0
  rw [hproj_dist]
  refine (Metric.le_infDist ⟨w₀, hw₀⟩).mpr fun zStar hzStar ↦ ?_
  calc
    Metric.infDist 0 (blockPolyhedron U s) ≤ dist (0 : EuclideanSpace ℝ (Fin q)) (zStar - z) :=
      Metric.infDist_le_dist_of_mem (hcont zStar hzStar)
    _ = dist z zStar := by
      rw [dist_zero_left, dist_eq_norm, norm_sub_rev]

/-- **Fejér descent and distance bound for exact block projection**: for any relaxation `0 < η < 2`
and feasible point `zStar ∈ feasibleSet h`, the exact block correction
`z + η • exactBlockProj U s` built from subgradients `a i ∈ ∂h_i(z)` decreases squared distance to
`zStar` by `η * (2 - η) * D_B ^ 2`, is Fejér nonexpansive toward `zStar`, and satisfies
`D_B ≤ dist(z, Ω)`. -/
theorem exact_block_proj_fejer_descent {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) (idx : Fin b → Fin m) {η : ℝ}
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z)
    (hzStar : zStar ∈ feasibleSet h) (hη_pos : 0 < η) (hη_lt : η < 2) :
    let U := blockMatrix (fullRowMatrix ε a) idx
    let s := blockVec (fullResidual ε h a z) idx
    ‖(z + η • exactBlockProj U s) - zStar‖ ^ 2 ≤
        ‖z - zStar‖ ^ 2 - η * (2 - η) * (exactBlockDispNorm U s) ^ 2 ∧
      ‖(z + η • exactBlockProj U s) - zStar‖ ≤ ‖z - zStar‖ ∧
      exactBlockDispNorm U s ≤ Metric.infDist z (feasibleSet h) := by
  intro U s
  have hz_poly : zStar - z ∈ blockPolyhedron U s :=
    sub_mem_blockPolyhedron_of_mem_feasibleSet ε idx hsub hzStar
  have hsq := norm_add_smul_exactBlockProj_sub_sq_le hz_poly hη_pos.le
  have hcoeff : 0 < η * (2 - η) := mul_pos hη_pos (sub_pos.mpr hη_lt)
  have hterm : 0 ≤ η * (2 - η) * (exactBlockDispNorm U s) ^ 2 :=
    mul_nonneg hcoeff.le (sq_nonneg _)
  have hsq_le : ‖(z + η • exactBlockProj U s) - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 := by linarith
  have hnorm_le : ‖(z + η • exactBlockProj U s) - zStar‖ ≤ ‖z - zStar‖ := by
    nlinarith [norm_nonneg ((z + η • exactBlockProj U s) - zStar), norm_nonneg (z - zStar)]
  have hdist : exactBlockDispNorm U s ≤ Metric.infDist z (feasibleSet h) :=
    exactBlockDispNorm_le_infDist ⟨zStar, hzStar⟩ fun w hw ↦
      sub_mem_blockPolyhedron_of_mem_feasibleSet ε idx hsub hw
  exact ⟨hsq, hnorm_le, hdist⟩

private lemma blockRayleigh_pos_of_energy_pos {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    0 < blockRayleigh U s := by
  obtain ⟨j₀, _⟩ := (blockEnergy_pos_iff s).mp hE
  have : NeZero b := ⟨Nat.ne_of_gt j₀.pos⟩
  exact (blockRayleigh_pos_and_le_maxEig hne hE).1

/-- Every displacement `Δ ∈ blockPolyhedron U s` satisfies the directional Rayleigh lower bound
`E_B / r_B ≤ ‖Δ‖ ^ 2` whenever `E_B > 0`. -/
theorem blockEnergy_div_blockRayleigh_le_norm_sq {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {Δ : EuclideanSpace ℝ (Fin q)} (hΔ : Δ ∈ blockPolyhedron U s) (hE : 0 < blockEnergy s) :
    blockEnergy s / blockRayleigh U s ≤ ‖Δ‖ ^ 2 := by
  have hr_pos : 0 < blockRayleigh U s := blockRayleigh_pos_of_energy_pos ⟨Δ, hΔ⟩ hE
  have hdot := dotProduct_posPart_mulVec_le_neg_energy hΔ
  have hinner : blockEnergy s ≤ ⟪primalDisp U (posPart s), Δ⟫_ℝ := by
    rw [inner_primalDisp]
    linarith
  have hcs : ⟪primalDisp U (posPart s), Δ⟫_ℝ ≤ ‖primalDisp U (posPart s)‖ * ‖Δ‖ :=
    real_inner_le_norm _ _
  have hle : blockEnergy s ≤ ‖primalDisp U (posPart s)‖ * ‖Δ‖ := hinner.trans hcs
  have hsq : (blockEnergy s) ^ 2 ≤ ‖primalDisp U (posPart s)‖ ^ 2 * ‖Δ‖ ^ 2 := by
    have h1 := mul_self_le_mul_self hE.le hle
    nlinarith
  rw [norm_sq_primalDisp, ← blockRayleigh_mul_energy U hE] at hsq
  rw [div_le_iff₀ hr_pos]
  nlinarith

/-- **Geometric lower bound for exact block projection**: when `blockPolyhedron U s` is nonempty
and `blockEnergy s > 0`, the squared exact projection norm `D_B ^ 2` dominates the directional
Rayleigh ratio `E_B / r_B`, which in turn dominates the spectral ratio `E_B / ρ_B`. -/
theorem exact_block_proj_gram_lower_bound [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    {s : Fin b → ℝ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    blockEnergy s / gramMaxEig U ≤ blockEnergy s / blockRayleigh U s ∧
      blockEnergy s / blockRayleigh U s ≤ (exactBlockDispNorm U s) ^ 2 := by
  obtain ⟨hr_pos, hr_le⟩ := blockRayleigh_pos_and_le_maxEig hne hE
  refine ⟨div_le_div_of_nonneg_left hE.le hr_pos hr_le, ?_⟩
  rw [exactBlockDispNorm_def]
  exact blockEnergy_div_blockRayleigh_le_norm_sq (exactBlockProj_mem hne) hE

end ExactFejerAndGramBound

/-! ### Relation to Extrapolated Parallel Subgradient Projection and Dual Ray Maximization -/

section ParallelProjectionAndRay

variable {q b : ℕ}

/-- Number of strictly violated rows `p = |{i : s_i > 0}|` in a block residual vector `s`. -/
noncomputable def violatedCount (s : Fin b → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < s i).card

/-- Definitional unfolding of `violatedCount`. -/
theorem violatedCount_def (s : Fin b → ℝ) :
    violatedCount s = (Finset.univ.filter fun i ↦ 0 < s i).card := by rfl

/-- Average of the violated-row closed-form corrections `Δ̄ = -p⁻¹ Uᵀ δ_B`. -/
noncomputable def avgViolatedDisp (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  ((violatedCount s : ℝ)⁻¹) • primalDisp U (posPart s)

/-- Definitional unfolding of `avgViolatedDisp`. -/
theorem avgViolatedDisp_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    avgViolatedDisp U s = ((violatedCount s : ℝ)⁻¹) • primalDisp U (posPart s) := by rfl

/-- Adaptive parallel extrapolation constant `L_par = ‖Δ̄‖ ^ 2 / (E_B / p)`. -/
noncomputable def parallelExtrapConst (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) : ℝ :=
  ‖avgViolatedDisp U s‖ ^ 2 / (blockEnergy s / (violatedCount s : ℝ))

/-- Definitional unfolding of `parallelExtrapConst`. -/
theorem parallelExtrapConst_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    parallelExtrapConst U s =
      ‖avgViolatedDisp U s‖ ^ 2 / (blockEnergy s / (violatedCount s : ℝ)) := by rfl

private lemma primalDisp_smul (U : Matrix (Fin b) (Fin q) ℝ) (c : ℝ) (lam : Fin b → ℝ) :
    primalDisp U (c • lam) = c • primalDisp U lam := by
  ext k
  simp only [primalDisp_apply, PiLp.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The violated-row count `violatedCount s` is strictly positive whenever `blockEnergy s > 0`. -/
theorem violatedCount_pos_of_energy_pos {s : Fin b → ℝ} (hE : 0 < blockEnergy s) :
    0 < violatedCount s := by
  obtain ⟨i, hi⟩ := (blockEnergy_pos_iff s).mp hE
  rw [violatedCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Characterization of positive violated-row count via positive block violation energy. -/
theorem violatedCount_pos_iff (s : Fin b → ℝ) :
    0 < violatedCount s ↔ 0 < blockEnergy s := by
  refine ⟨fun hp ↦ ?_, violatedCount_pos_of_energy_pos⟩
  rw [violatedCount_def, Finset.card_pos] at hp
  rcases hp with ⟨i, hi⟩
  exact (blockEnergy_pos_iff s).mpr ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Identity `L_par = r_B / p` relating the parallel extrapolation constant to the directional
Rayleigh quotient when `blockEnergy s > 0`. -/
theorem parallelExtrapConst_eq (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    (hE : 0 < blockEnergy s) :
    parallelExtrapConst U s = blockRayleigh U s / (violatedCount s : ℝ) := by
  have hp_nat : 0 < violatedCount s := violatedCount_pos_of_energy_pos hE
  have hp : (0 : ℝ) < (violatedCount s : ℝ) := Nat.cast_pos.mpr hp_nat
  have hp_ne : (violatedCount s : ℝ) ≠ 0 := hp.ne'
  have hE_ne : blockEnergy s ≠ 0 := hE.ne'
  rw [parallelExtrapConst_def, avgViolatedDisp_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), mul_pow, norm_sq_primalDisp, ← blockRayleigh_mul_energy U hE]
  field_simp

/-- Adaptive extrapolated parallel subgradient step identity `Δ̄ / L_par = -r_B⁻¹ Uᵀ δ_B` for a
nonempty block polyhedron with `blockEnergy s > 0`. -/
theorem inv_parallelExtrapConst_smul_avgViolatedDisp {U : Matrix (Fin b) (Fin q) ℝ}
    {s : Fin b → ℝ} (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    (parallelExtrapConst U s)⁻¹ • avgViolatedDisp U s =
      (blockRayleigh U s)⁻¹ • primalDisp U (posPart s) := by
  have hr_pos : 0 < blockRayleigh U s := blockRayleigh_pos_of_energy_pos hne hE
  have hp_pos : (0 : ℝ) < (violatedCount s : ℝ) :=
    Nat.cast_pos.mpr (violatedCount_pos_of_energy_pos hE)
  rw [parallelExtrapConst_eq U hE, avgViolatedDisp_def, smul_smul]
  congr 1
  have hp_ne : (violatedCount s : ℝ) ≠ 0 := hp_pos.ne'
  have hr_ne : blockRayleigh U s ≠ 0 := hr_pos.ne'
  field_simp

private lemma dualObj_smul_posPart {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hE : 0 < blockEnergy s) (a : ℝ) :
    dualObj U s (a • posPart s) =
      a * blockEnergy s - (1 / 2 : ℝ) * a ^ 2 * (blockRayleigh U s * blockEnergy s) := by
  rw [dualObj_def, dotProduct_smul, smul_eq_mul, dotProduct_posPart_eq_blockEnergy,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← blockRayleigh_mul_energy U hE]
  ring

/-- Along the nonnegative positive-violation ray `λ = a • [s]_+` (`a ≥ 0`), the dual objective
`dualObj U s (a • posPart s)` attains its maximum at `a = (blockRayleigh U s)⁻¹`. -/
theorem isMaxOn_dualObj_posPart_ray {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    IsMaxOn (fun a : ℝ ↦ dualObj U s (a • posPart s)) (Set.Ici 0) (blockRayleigh U s)⁻¹ := by
  have hr_pos : 0 < blockRayleigh U s := blockRayleigh_pos_of_energy_pos hne hE
  have hr_ne : blockRayleigh U s ≠ 0 := hr_pos.ne'
  intro a _
  change dualObj U s (a • posPart s) ≤ dualObj U s ((blockRayleigh U s)⁻¹ • posPart s)
  rw [dualObj_smul_posPart hE a, dualObj_smul_posPart hE (blockRayleigh U s)⁻¹]
  have hdiff :
      ((blockRayleigh U s)⁻¹ * blockEnergy s -
          (1 / 2 : ℝ) * ((blockRayleigh U s)⁻¹) ^ 2 * (blockRayleigh U s * blockEnergy s)) -
        (a * blockEnergy s - (1 / 2 : ℝ) * a ^ 2 * (blockRayleigh U s * blockEnergy s)) =
      (blockRayleigh U s * blockEnergy s / 2) * (a - (blockRayleigh U s)⁻¹) ^ 2 := by
    field_simp
    ring
  have hnonneg :
      0 ≤ (blockRayleigh U s * blockEnergy s / 2) * (a - (blockRayleigh U s)⁻¹) ^ 2 := by
    positivity
  linarith

/-- Optimal value and induced primal displacement of `dualObj` along the ray `λ = a • [s]_+`:
at `a = (blockRayleigh U s)⁻¹`, the dual value is `E_B / (2 * r_B)` and the primal displacement
equals the adaptive parallel extrapolated displacement `(parallelExtrapConst U s)⁻¹ • Δ̄`. -/
theorem dualObj_posPart_ray_max_eq {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    dualObj U s ((blockRayleigh U s)⁻¹ • posPart s) =
        blockEnergy s / (2 * blockRayleigh U s) ∧
      primalDisp U ((blockRayleigh U s)⁻¹ • posPart s) =
        (parallelExtrapConst U s)⁻¹ • avgViolatedDisp U s := by
  have hr_pos : 0 < blockRayleigh U s := blockRayleigh_pos_of_energy_pos hne hE
  have hr_ne : blockRayleigh U s ≠ 0 := hr_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [dualObj_smul_posPart hE]
    field_simp
    ring
  · rw [primalDisp_smul, inv_parallelExtrapConst_smul_avgViolatedDisp hne hE]

/-- First zero-initialized Dual PGD step identity: for any step size `α ≥ 0`, the primal
displacement after one PGD iteration equals `-α Uᵀ δ_B = (α * p) • Δ̄`. -/
theorem primalDisp_dualPGDIter_one_eq_avgViolatedDisp (U : Matrix (Fin b) (Fin q) ℝ)
    (s : Fin b → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    primalDisp U (dualPGDIter U s α 1) = α • primalDisp U (posPart s) ∧
      primalDisp U (dualPGDIter U s α 1) =
        (α * (violatedCount s : ℝ)) • avgViolatedDisp U s := by
  have hstep : dualPGDIter U s α 1 = α • posPart s := by
    rw [dualPGDIter_succ, dualPGDIter_zero, dualPGDStep_def, Matrix.mulVec_zero, sub_zero,
      zero_add, posPart_smul_of_nonneg hα]
  have hfirst : primalDisp U (dualPGDIter U s α 1) = α • primalDisp U (posPart s) := by
    rw [hstep, primalDisp_smul]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, avgViolatedDisp_def, smul_smul]
  by_cases hp : violatedCount s = 0
  · have hE0 : blockEnergy s = 0 := by
      by_contra hE_ne
      have hE_pos : 0 < blockEnergy s :=
        lt_of_le_of_ne (blockEnergy_nonneg s) (Ne.symm hE_ne)
      exact absurd (violatedCount_pos_of_energy_pos hE_pos) (by omega)
    have hpos0 : posPart s = 0 := by
      ext j
      rw [posPart_apply, Pi.zero_apply, max_eq_left ((blockEnergy_eq_zero_iff s).mp hE0 j)]
    rw [hp, Nat.cast_zero, mul_zero, zero_mul, zero_smul, hpos0, primalDisp_zero, smul_zero]
  · have hp_ne : (violatedCount s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]

end ParallelProjectionAndRay

/-! ### Local Quadratic Decrease of Infeasibility -/

section LocalQuadraticRate

/-- If `a` belongs to the Hilbert subdifferential `Optimization.hilbertSubdiff f z` and `f` has
Fréchet derivative `innerSL ℝ g` at `z`, then `a = g`. -/
theorem eq_gradient_of_mem_hilbertSubdiff_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {z a g : E}
    (ha : a ∈ Optimization.hilbertSubdiff f z) (hf : HasFDerivAt f (innerSL ℝ g) z) :
    a = g := by
  have hmin : IsLocalMin (fun w ↦ f w - innerSL ℝ a w) z := by
    have hglobal := Optimization.mem_hilbertSubdiff_iff_isMinOn_sub.mp ha
    exact hglobal.isLocalMin Filter.univ_mem
  have hderiv : HasFDerivAt (fun w ↦ f w - innerSL ℝ a w) (innerSL ℝ g - innerSL ℝ a) z :=
    hf.sub (innerSL ℝ a).hasFDerivAt
  have hzero : innerSL ℝ g - innerSL ℝ a = 0 := IsLocalMin.hasFDerivAt_eq_zero hmin hderiv
  have heval : (innerSL ℝ g - innerSL ℝ a) (g - a) = 0 := by
    rw [hzero, zero_apply]
  simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left,
    real_inner_self_eq_norm_sq] at heval
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp heval))).symm

/-- Second-order Taylor upper bound on an open convex set: if `f` is `C^2` on an open convex set
`U_set` with `‖iteratedFDeriv ℝ 2 f x‖ ≤ L_loc` throughout `U_set`, then
`f y ≤ f x + fderiv ℝ f x (y - x) + (L_loc / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ U_set`. -/
theorem apply_add_le_of_contDiffOn_two_hessian_le {q : ℕ}
    {U_set : Set (EuclideanSpace ℝ (Fin q))} {f : EuclideanSpace ℝ (Fin q) → ℝ} {L_loc : ℝ}
    (hOpen : IsOpen U_set) (hConv : Convex ℝ U_set) (hf : ContDiffOn ℝ 2 f U_set)
    (hHess : ∀ x ∈ U_set, ‖iteratedFDeriv ℝ 2 f x‖ ≤ L_loc)
    {x y : EuclideanSpace ℝ (Fin q)} (hx : x ∈ U_set) (hy : y ∈ U_set) :
    f y ≤ f x + fderiv ℝ f x (y - x) + (L_loc / 2) * ‖y - x‖ ^ 2 := by
  have hf_diff : ∀ u ∈ U_set, DifferentiableAt ℝ f u := fun u hu ↦
    (hf.differentiableOn (by norm_num) u hu).differentiableAt (hOpen.mem_nhds hu)
  have hf'_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) U_set :=
    hf.fderiv_of_isOpen hOpen (by norm_num)
  have hf'_diff : ∀ u ∈ U_set, DifferentiableAt ℝ (fderiv ℝ f) u := fun u hu ↦
    (hf'_c1.differentiableOn one_ne_zero u hu).differentiableAt (hOpen.mem_nhds hu)
  have hf'_lip : ∀ u ∈ U_set, ‖fderiv ℝ f u - fderiv ℝ f x‖ ≤ L_loc * ‖u - x‖ := by
    intro u hu
    refine hConv.norm_image_sub_le_of_norm_fderiv_le hf'_diff (fun w hw ↦ ?_) hx hu
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hHess w hw
  let d : EuclideanSpace ℝ (Fin q) := y - x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ U_set := fun t ht ↦ by
    have heq : x + t • d = (1 - t) • x + t • y := by
      simp only [d, sub_smul, smul_sub, one_smul]
      abel
    rw [heq]
    exact hConv (hx) (hy) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ψ : ℝ → ℝ := fun t ↦
    f (x + t • d) - f x - t * fderiv ℝ f x d - (L_loc / 2) * t ^ 2 * ‖d‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    fderiv ℝ f (x + t • d) d - fderiv ℝ f x d - L_loc * t * ‖d‖ ^ 2
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa only [zero_add, one_smul] using (hasDerivAt_id' t).smul_const d |>.const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f (x + t • d) d) t :=
      HasFDerivAt.comp_hasDerivAt t (hf_diff (x + t • d) (hseg t ht)).hasFDerivAt hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ f x d) (fderiv ℝ f x d) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ f x d)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L_loc / 2) * s ^ 2 * ‖d‖ ^ 2)
        (L_loc * t * ‖d‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hp.const_mul (L_loc / 2)).mul_const (‖d‖ ^ 2) using 1
      ring
    exact ((h1.sub_const (f x)).sub h2).sub h3
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht ↦
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ'_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), ψ' t ≤ 0 := by
    intro t ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hdiff_le : fderiv ℝ f (x + t • d) d - fderiv ℝ f x d ≤
        ‖(fderiv ℝ f (x + t • d) - fderiv ℝ f x) d‖ := by
      rw [sub_apply, Real.norm_eq_abs]
      exact le_abs_self _
    have hop : ‖(fderiv ℝ f (x + t • d) - fderiv ℝ f x) d‖ ≤
        ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ :=
      ContinuousLinearMap.le_opNorm _ d
    have hlip := hf'_lip (x + t • d) (hseg t ht_mem)
    have hnorm_td : ‖(x + t • d) - x‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_mem.1]
    rw [hnorm_td] at hlip
    have hprod : fderiv ℝ f (x + t • d) d - fderiv ℝ f x d ≤ L_loc * t * ‖d‖ ^ 2 := by
      calc
        fderiv ℝ f (x + t • d) d - fderiv ℝ f x d
          ≤ ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ := hdiff_le.trans hop
        _ ≤ (L_loc * (t * ‖d‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
        _ = L_loc * t * ‖d‖ ^ 2 := by ring
    dsimp only [ψ']
    linarith
  have hanti : AntitoneOn ψ (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hψ_cont
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt) hψ'_nonpos
  have h10 : ψ 1 ≤ ψ 0 :=
    hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by
    simp [ψ]
  have hψ1 : ψ 1 = f y - f x - fderiv ℝ f x (y - x) - (L_loc / 2) * ‖y - x‖ ^ 2 := by
    simp [ψ, d]
  linarith

/-- Active constraint index set `I^⋆ = {i | h_i(z^⋆) = 0}` at a point `zStar`. -/
def activeSet {q m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (zStar : EuclideanSpace ℝ (Fin q)) : Set (Fin m) :=
  {i | h i zStar = 0}

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def {q m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (zStar : EuclideanSpace ℝ (Fin q)) :
    activeSet h zStar = {i | h i zStar = 0} := by rfl

/-- Membership characterization for `activeSet`. -/
@[simp]
theorem mem_activeSet_iff {q m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {zStar : EuclideanSpace ℝ (Fin q)} {i : Fin m} :
    i ∈ activeSet h zStar ↔ h i zStar = 0 := by rfl

/-- **Local quadratic decrease of infeasibility for exact block corrections**: near a feasible
point `zStar ∈ feasibleSet h`, if active constraints `i ∈ activeSet h zStar` are `C^2` on
`Metric.ball zStar r0` with Hessian operator norm at most `L_loc` and the local residual error
bound `infDist z (feasibleSet h) ≤ κ_loc * maxViolation h z` holds on `Metric.ball zStar r0`,
then there exists a radius `0 < δ ≤ r0` on which every exact full-step block correction whose
selected block covers `activeSet h zStar` remains inside `Metric.ball zStar δ` and achieves
`infDist zNext (feasibleSet h) ≤ (κ_loc * L_loc / 2) * (infDist z (feasibleSet h)) ^ 2`. -/
theorem local_quadratic_infeasibility_decrease {q m b : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ} {zStar : EuclideanSpace ℝ (Fin q)}
    {r0 L_loc κ_loc : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hzStar : zStar ∈ feasibleSet h)
    (hr0 : 0 < r0) (hL : 0 ≤ L_loc) (hκ : 0 ≤ κ_loc)
    (hC2 : ∀ i ∈ activeSet h zStar, ContDiffOn ℝ 2 (h i) (Metric.ball zStar r0))
    (hHess : ∀ i ∈ activeSet h zStar, ∀ z ∈ Metric.ball zStar r0,
      ‖iteratedFDeriv ℝ 2 (h i) z‖ ≤ L_loc)
    (hEB : ∀ z ∈ Metric.ball zStar r0,
      Metric.infDist z (feasibleSet h) ≤ κ_loc * maxViolation h z) :
    ∃ δ > 0, δ ≤ r0 ∧
      ∀ (z : EuclideanSpace ℝ (Fin q)) (a : Fin m → EuclideanSpace ℝ (Fin q))
        (idx : Fin b → Fin m),
        z ∈ Metric.ball zStar δ →
        (∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) →
        (∀ i ∈ activeSet h zStar, i ∈ Set.range idx) →
        let U := blockMatrix (fullRowMatrix 0 a) idx
        let s := blockVec (fullResidual 0 h a z) idx
        let zNext := z + exactBlockProj U s
        zNext ∈ Metric.ball zStar δ ∧
          Metric.infDist zNext (feasibleSet h) ≤
            (κ_loc * L_loc / 2) * (Metric.infDist z (feasibleSet h)) ^ 2 := by
  classical
  have hcont : ∀ i, Continuous (h i) := fun i ↦
    continuousOn_univ.mp ((hconv i).continuousOn isOpen_univ)
  let V : Set (EuclideanSpace ℝ (Fin q)) :=
    ⋂ i : Fin m, if i ∈ activeSet h zStar then Set.univ else {w | h i w < 0}
  have hV_open : IsOpen V := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    split_ifs
    · exact isOpen_univ
    · exact isOpen_Iio.preimage (hcont i)
  have hzStar_V : zStar ∈ V := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    split_ifs with hi
    · exact Set.mem_univ zStar
    · rw [mem_activeSet_iff] at hi
      exact lt_of_le_of_ne (mem_feasibleSet_iff.mp hzStar i) hi
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hV_open zStar hzStar_V
  let δ : ℝ := min r0 r1
  have hδ_pos : 0 < δ := lt_min hr0 hr1_pos
  have hδ_r0 : δ ≤ r0 := min_le_left r0 r1
  have hδ_r1 : δ ≤ r1 := min_le_right r0 r1
  refine ⟨δ, hδ_pos, hδ_r0, fun z a idx hz hsub hact ↦ ?_⟩
  intro U s zNext
  have hfejer := exact_block_proj_fejer_descent 0 idx hsub hzStar zero_lt_one one_lt_two
  have hzNext_norm : ‖zNext - zStar‖ ≤ ‖z - zStar‖ := by
    simpa only [one_smul] using hfejer.2.1
  have hdisp_le : ‖exactBlockProj U s‖ ≤ Metric.infDist z (feasibleSet h) := by
    rw [← exactBlockDispNorm_def]
    exact hfejer.2.2
  have hz_dist : ‖z - zStar‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzNext_ball : zNext ∈ Metric.ball zStar δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hzNext_norm.trans_lt hz_dist
  refine ⟨hzNext_ball, ?_⟩
  have hz_r0 : z ∈ Metric.ball zStar r0 := Metric.ball_subset_ball hδ_r0 hz
  have hzNext_r0 : zNext ∈ Metric.ball zStar r0 := Metric.ball_subset_ball hδ_r0 hzNext_ball
  have hzNext_V : zNext ∈ V := hr1_sub (Metric.ball_subset_ball hδ_r1 hzNext_ball)
  set Δstar := exactBlockProj U s
  have hrow_bound : ∀ i : Fin m, h i zNext ≤ (L_loc / 2) * ‖Δstar‖ ^ 2 := by
    intro i
    by_cases hi : i ∈ activeSet h zStar
    · have htaylor := apply_add_le_of_contDiffOn_two_hessian_le Metric.isOpen_ball
        (convex_ball zStar r0) (hC2 i hi) (hHess i hi) hz_r0 hzNext_r0
      have hdiff_eq : zNext - z = Δstar := by
        dsimp only [zNext, Δstar]
        abel
      rw [hdiff_eq] at htaylor
      have hdiff_at : DifferentiableAt ℝ (h i) z :=
        ((hC2 i hi).differentiableOn (by norm_num) z hz_r0).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz_r0)
      have hgrad_fderiv : HasFDerivAt (h i) (innerSL ℝ (gradient (h i) z)) z := by
        have hg := hdiff_at.hasGradientAt.hasFDerivAt
        have heq_map : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q))
            (gradient (h i) z) = innerSL ℝ (gradient (h i) z) := by
          ext w
          rfl
        rwa [heq_map] at hg
      have ha_eq : a i = gradient (h i) z :=
        eq_gradient_of_mem_hilbertSubdiff_of_hasFDerivAt (hsub i) hgrad_fderiv
      have hfderiv_eq : fderiv ℝ (h i) z Δstar = ⟪a i, Δstar⟫_ℝ := by
        rw [ha_eq, ← inner_gradient_left]
      have hlin_nonpos : h i z + ⟪a i, Δstar⟫_ℝ ≤ 0 := by
        by_cases ha0 : a i = 0
        · have hiz_nonpos : h i z ≤ 0 := by
            by_contra hpos
            push Not at hpos
            exact subgradient_ne_zero_of_pos hpos (hsub i) ⟨zStar, hzStar⟩ ha0
          rw [ha0, inner_zero_left, add_zero]
          exact hiz_nonpos
        · obtain ⟨r, hr⟩ := hact i hi
          have hne_poly : (blockPolyhedron U s).Nonempty :=
            ⟨zStar - z, sub_mem_blockPolyhedron_of_mem_feasibleSet 0 idx hsub hzStar⟩
          have hmem := (mem_blockPolyhedron_iff.mp (exactBlockProj_mem hne_poly)) r
          have hmul_eq : (U *ᵥ Δstar.ofLp) r = ⟪normalizedRow 0 (a i), Δstar⟫_ℝ := by
            simp only [U, mulVec, dotProduct, blockMatrix_apply, fullRowMatrix_apply, hr,
              PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
          have hs_eq : s r = normalizedResidual 0 (h i z) (a i) := by
            simp only [s, blockVec_apply, fullResidual_apply, hr]
          have hden : 0 < normDenom 0 (a i) := normDenom_pos_of_ne_zero 0 ha0
          rw [hmul_eq, hs_eq, normalizedRow_of_pos hden, normalizedResidual_of_pos (h i z) hden,
            normDenom_zero, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul, ← mul_add]
            at hmem
          have hnorm_pos : 0 < ‖a i‖ := norm_pos_iff.mpr ha0
          have hsum_nonpos : ⟪a i, Δstar⟫_ℝ + h i z ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hprod_pos : 0 < ‖a i‖⁻¹ * (⟪a i, Δstar⟫_ℝ + h i z) :=
              mul_pos (inv_pos.mpr hnorm_pos) hpos
            linarith
          linarith
      linarith [htaylor, hfderiv_eq]
    · have hiV := Set.mem_iInter.mp hzNext_V i
      simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hiV
      have hnonneg : 0 ≤ (L_loc / 2) * ‖Δstar‖ ^ 2 := by positivity
      exact hiV.le.trans hnonneg
  have hv_le : maxViolation h zNext ≤ (L_loc / 2) * ‖Δstar‖ ^ 2 :=
    (maxViolation_le_iff (by positivity)).mpr hrow_bound
  have hdisp_sq_le : ‖Δstar‖ ^ 2 ≤ (Metric.infDist z (feasibleSet h)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg Δstar) hdisp_le 2
  have hv_le_dist :
      maxViolation h zNext ≤ (L_loc / 2) * (Metric.infDist z (feasibleSet h)) ^ 2 := by
    calc
      maxViolation h zNext ≤ (L_loc / 2) * ‖Δstar‖ ^ 2 := hv_le
      _ ≤ (L_loc / 2) * (Metric.infDist z (feasibleSet h)) ^ 2 :=
        mul_le_mul_of_nonneg_left hdisp_sq_le (by positivity)
  calc
    Metric.infDist zNext (feasibleSet h) ≤ κ_loc * maxViolation h zNext :=
      hEB zNext hzNext_r0
    _ ≤ κ_loc * ((L_loc / 2) * (Metric.infDist z (feasibleSet h)) ^ 2) :=
      mul_le_mul_of_nonneg_left hv_le_dist hκ
    _ = (κ_loc * L_loc / 2) * (Metric.infDist z (feasibleSet h)) ^ 2 := by ring

end LocalQuadraticRate

/-! ### Single-Row Halfspace Equivalence, Scaling Invariance, and Exact `b = 1` Projection -/

section SingleRowHalfspaceAndProjection

variable {q m : ℕ}

private lemma eq_nearestPointProj_of_mem_of_inner_le_zero
    {S : Set (EuclideanSpace ℝ (Fin q))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {w p₀ : EuclideanSpace ℝ (Fin q)} (hp₀ : p₀ ∈ S)
    (hvi : ∀ y ∈ S, ⟪w - p₀, y - p₀⟫_ℝ ≤ 0) :
    p₀ = Metric.nearestPointProj S w := by
  have hne : S.Nonempty := ⟨p₀, hp₀⟩
  set p := Metric.nearestPointProj S w
  have hp : p ∈ S := Metric.nearestPointProj_mem_of_isClosed_convex hne hS_closed hS_conv w
  have h1 := Metric.inner_sub_nearestPointProj_le_zero hne hS_closed hS_conv w hp₀
  have h2 := hvi p hp
  have hsum : ‖p₀ - p‖ ^ 2 = ⟪w - p, p₀ - p⟫_ℝ + ⟪w - p₀, p - p₀⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, show p - p₀ = -(p₀ - p) by abel, inner_neg_right,
      ← sub_eq_add_neg, ← inner_sub_left, show (w - p) - (w - p₀) = p₀ - p by abel]
  have hsq0 : ‖p₀ - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Normalized halfspace representation `H_i^k = {w : ⟪u_i, w⟫ ≤ β_i}` when the normalization
denominator `normDenom ε (a i)` is positive (`04_method.tex` L30). -/
theorem mem_linearizationHalfspace_iff_normalized {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z w : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (hpos : 0 < normDenom ε (a i)) :
    w ∈ linearizationHalfspace h a z i ↔
      ⟪normalizedRow ε (a i), w⟫_ℝ ≤ fullOffset ε h a z i := by
  simp only [mem_linearizationHalfspace_iff, normalizedRow_of_pos hpos, fullOffset_apply,
    normalizedResidual_of_pos (h i z) hpos, inner_smul_left, RCLike.conj_to_real,
    inner_sub_right]
  have hpos_inv : 0 < (normDenom ε (a i))⁻¹ := inv_pos.mpr hpos
  constructor
  · intro hw
    have hmul := mul_le_mul_of_nonneg_left hw hpos_inv.le
    rw [mul_zero, mul_add, ← div_eq_inv_mul] at hmul
    linarith
  · intro hw
    have hmul : (normDenom ε (a i))⁻¹ * (h i z + (⟪a i, w⟫_ℝ - ⟪a i, z⟫_ℝ)) ≤ 0 := by
      rw [mul_add, mul_sub, ← div_eq_inv_mul]
      linarith
    exact le_of_mul_le_mul_left (by simpa only [mul_zero] using hmul) hpos_inv

/-- Positive row-scaling invariance of exact row normalization (`04_method.tex` L31). -/
theorem normalizedRow_zero_smul_of_pos {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin q)) :
    normalizedRow 0 (c • a) = normalizedRow 0 a := by
  by_cases ha : a = 0
  · simp [ha, normalizedRow_def]
  · have hca : c • a ≠ 0 := smul_ne_zero hc.ne' ha
    rw [normalizedRow_of_pos (normDenom_pos_of_ne_zero 0 hca),
      normalizedRow_of_pos (normDenom_pos_of_ne_zero 0 ha), normDenom_zero, normDenom_zero,
      norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    have hnorm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    field_simp [hc.ne', hnorm_ne]

/-- Positive row-scaling invariance of exact normalized signed residuals (`04_method.tex` L31). -/
theorem normalizedResidual_zero_smul_of_pos {c : ℝ} (hc : 0 < c) (hval : ℝ)
    (a : EuclideanSpace ℝ (Fin q)) :
    normalizedResidual 0 (c * hval) (c • a) = normalizedResidual 0 hval a := by
  by_cases ha : a = 0
  · simp [ha, normalizedResidual_def]
  · have hca : c • a ≠ 0 := smul_ne_zero hc.ne' ha
    rw [normalizedResidual_of_pos _ (normDenom_pos_of_ne_zero 0 hca),
      normalizedResidual_of_pos _ (normDenom_pos_of_ne_zero 0 ha), normDenom_zero, normDenom_zero,
      norm_smul, Real.norm_of_nonneg hc.le]
    field_simp [hc.ne']

/-- Positive row-scaling invariance of single-row SKM displacement (`04_method.tex` L21, L31). -/
theorem singleRowSKMDisp_smul_of_pos {c : ℝ} (hc : 0 < c) (hval : ℝ)
    (a : EuclideanSpace ℝ (Fin q)) :
    singleRowSKMDisp (c * hval) (c • a) = singleRowSKMDisp hval a := by
  by_cases ha : a = 0
  · simp [ha, singleRowSKMDisp_def]
  · have hca : c • a ≠ 0 := smul_ne_zero hc.ne' ha
    have hmax : max 0 (c * hval) = c * max 0 hval := by
      rw [mul_max_of_nonneg 0 hval hc.le, mul_zero]
    simp only [singleRowSKMDisp_def, ha, ↓reduceIte, hca, norm_smul, Real.norm_of_nonneg hc.le,
      smul_smul, hmax]
    rw [neg_mul]
    congr 2
    have hnorm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    field_simp [hc.ne', hnorm_ne]

/-- For a single inequality row (`b = 1`), `exactBlockProj` equals `singleRowSKMDisp`
unconditionally (`04_method.tex` L21, L35). -/
theorem exactBlockProj_singleton_eq_singleRowSKMDisp (u : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    exactBlockProj (Matrix.of fun _ : Fin 1 ↦ u.ofLp) (fun _ : Fin 1 ↦ r) =
      singleRowSKMDisp r u := by
  set U : Matrix (Fin 1) (Fin q) ℝ := Matrix.of fun _ ↦ u.ofLp
  set s : Fin 1 → ℝ := fun _ ↦ r
  have hmul : ∀ Δ : EuclideanSpace ℝ (Fin q), (U *ᵥ Δ.ofLp) 0 = ⟪u, Δ⟫_ℝ := fun Δ ↦ by
    simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  by_cases hu : u = 0
  · rw [hu, singleRowSKMDisp_def]
    simp only [↓reduceIte]
    by_cases hr : r ≤ 0
    · have hE0 : blockEnergy s = 0 := (blockEnergy_eq_zero_iff s).mpr fun _ ↦ hr
      exact exactBlockProj_eq_zero_of_energy_eq_zero hE0
    · push Not at hr
      have hemp : blockPolyhedron U s = ∅ := by
        ext Δ
        simp only [Set.mem_empty_iff_false, iff_false, mem_blockPolyhedron_iff, not_forall, not_le]
        exact ⟨0, by rw [hmul, hu, inner_zero_left, zero_add]; exact hr⟩
      rw [exactBlockProj_def, hemp, Metric.nearestPointProj_empty]
  · set p₀ : EuclideanSpace ℝ (Fin q) := singleRowSKMDisp r u
    have hp₀_eq : p₀ = -(max 0 r / ‖u‖ ^ 2) • u := by
      change singleRowSKMDisp r u = -(max 0 r / ‖u‖ ^ 2) • u
      rw [singleRowSKMDisp_def]
      simp [hu]
    have hnorm_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hinner_p₀ : ⟪u, p₀⟫_ℝ = -max 0 r := by
      rw [hp₀_eq, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm_sq_ne]
    have hp₀_mem : p₀ ∈ blockPolyhedron U s := by
      rw [mem_blockPolyhedron_iff]
      intro j
      rw [Fin.eq_zero j, hmul, hinner_p₀]
      change -max 0 r + r ≤ 0
      linarith [le_max_right (0 : ℝ) r]
    have hvi : ∀ y ∈ blockPolyhedron U s, ⟪0 - p₀, y - p₀⟫_ℝ ≤ 0 := by
      intro y hy
      have h0p : (0 : EuclideanSpace ℝ (Fin q)) - p₀ = (max 0 r / ‖u‖ ^ 2) • u := by
        rw [zero_sub, hp₀_eq, neg_smul, neg_neg]
      rw [h0p, real_inner_smul_left, inner_sub_right, hinner_p₀]
      have hy0 := (mem_blockPolyhedron_iff.mp hy) 0
      rw [hmul] at hy0
      change ⟪u, y⟫_ℝ + r ≤ 0 at hy0
      by_cases hr : r ≤ 0
      · simp [max_eq_left hr]
      · push Not at hr
        rw [max_eq_right hr.le]
        have hcoef : 0 ≤ r / ‖u‖ ^ 2 := div_nonneg hr.le (sq_nonneg _)
        have hy_le : ⟪u, y⟫_ℝ - -r ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hcoef hy_le
    rw [exactBlockProj_def]
    exact (eq_nearestPointProj_of_mem_of_inner_le_zero (isClosed_blockPolyhedron U s)
      (convex_blockPolyhedron U s) hp₀_mem hvi).symm

/-- For `b = 1` selecting constraint `i` with exact normalization (`ε = 0`), `exactBlockProj`
equals `singleRowSKMDisp (h i z) (a i)` (`04_method.tex` L21, L35). -/
theorem exactBlockProj_singleRow_eq_singleRowSKMDisp (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    exactBlockProj (blockMatrix (fullRowMatrix 0 a) (fun _ : Fin 1 ↦ i))
        (blockVec (fullResidual 0 h a z) (fun _ : Fin 1 ↦ i)) =
      singleRowSKMDisp (h i z) (a i) := by
  have hU : blockMatrix (fullRowMatrix 0 a) (fun _ : Fin 1 ↦ i) =
      Matrix.of fun _ : Fin 1 ↦ (normalizedRow 0 (a i)).ofLp := by
    ext r j
    simp [blockMatrix_apply, fullRowMatrix_apply]
  have hs : blockVec (fullResidual 0 h a z) (fun _ : Fin 1 ↦ i) =
      fun _ : Fin 1 ↦ normalizedResidual 0 (h i z) (a i) := by
    ext r
    simp [blockVec_apply, fullResidual_apply]
  rw [hU, hs, exactBlockProj_singleton_eq_singleRowSKMDisp]
  by_cases ha : a i = 0
  · simp [ha, normalizedRow_def, normalizedResidual_def, singleRowSKMDisp_def]
  · have hnorm_pos : 0 < ‖a i‖ := norm_pos_iff.mpr ha
    have hden : 0 < normDenom 0 (a i) := normDenom_pos_of_ne_zero 0 ha
    rw [normalizedRow_of_pos hden, normalizedResidual_of_pos (h i z) hden, normDenom_zero,
      div_eq_inv_mul]
    exact singleRowSKMDisp_smul_of_pos (inv_pos.mpr hnorm_pos) (h i z) (a i)

private theorem add_singleRowSKMDisp_eq_nearestPointProj_halfspace
    {u : EuclideanSpace ℝ (Fin q)} (hu : u ≠ 0) (β : ℝ) (w : EuclideanSpace ℝ (Fin q)) :
    w + singleRowSKMDisp (⟪u, w⟫_ℝ - β) u =
      Metric.nearestPointProj {y : EuclideanSpace ℝ (Fin q) | ⟪u, y⟫_ℝ ≤ β} w := by
  let H : Set (EuclideanSpace ℝ (Fin q)) := {y | ⟪u, y⟫_ℝ ≤ β}
  have hH_closed : IsClosed H :=
    isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const
  have hH_conv : Convex ℝ H := fun x hx y hy c d hc hd hcd ↦ by
    change ⟪u, c • x + d • y⟫_ℝ ≤ β
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hx hc
    have h2 := mul_le_mul_of_nonneg_left hy hd
    linarith [show c * β + d * β = β by rw [← add_mul, hcd, one_mul]]
  set r : ℝ := ⟪u, w⟫_ℝ - β
  set p₀ : EuclideanSpace ℝ (Fin q) := w + singleRowSKMDisp r u
  have hdisp_eq : singleRowSKMDisp r u = -(max 0 r / ‖u‖ ^ 2) • u := by
    rw [singleRowSKMDisp_def]
    simp [hu]
  have hnorm_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hp₀_inner : ⟪u, p₀⟫_ℝ = ⟪u, w⟫_ℝ - max 0 r := by
    rw [show p₀ = w + singleRowSKMDisp r u from rfl, inner_add_right, hdisp_eq, neg_smul,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_sq_ne]
    ring
  have hp₀_mem : p₀ ∈ H := by
    change ⟪u, p₀⟫_ℝ ≤ β
    rw [hp₀_inner]
    linarith [le_max_right (0 : ℝ) r]
  have hvi : ∀ y ∈ H, ⟪w - p₀, y - p₀⟫_ℝ ≤ 0 := by
    intro y hy
    change ⟪u, y⟫_ℝ ≤ β at hy
    have hsub_eq : w - p₀ = (max 0 r / ‖u‖ ^ 2) • u := by
      rw [show p₀ = w + singleRowSKMDisp r u from rfl, sub_add_cancel_left, hdisp_eq, neg_smul,
        neg_neg]
    rw [hsub_eq, real_inner_smul_left, inner_sub_right, hp₀_inner]
    by_cases hr : r ≤ 0
    · simp [max_eq_left hr]
    · push Not at hr
      rw [max_eq_right hr.le]
      have hcoef : 0 ≤ r / ‖u‖ ^ 2 := div_nonneg hr.le (sq_nonneg _)
      have hy_le : ⟪u, y⟫_ℝ - (⟪u, w⟫_ℝ - r) ≤ 0 := by
        dsimp only [r]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hcoef hy_le
  exact eq_nearestPointProj_of_mem_of_inner_le_zero hH_closed hH_conv hp₀_mem hvi

/-- For `b = 1` at any inner iterate `w` and nonzero subgradient `a_i ≠ 0`, adding the exact
single-row block displacement computes the Euclidean projection from `w` onto `H_i^k`
(`04_method.tex` L30, L35). -/
theorem add_exactBlockProj_singleRow_eq_nearestPointProj_linearizationHalfspace
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z w : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (ha : a i ≠ 0) :
    let u := normalizedRow 0 (a i)
    let β := fullOffset 0 h a z i
    w + exactBlockProj (Matrix.of fun _ : Fin 1 ↦ u.ofLp) (fun _ : Fin 1 ↦ ⟪u, w⟫_ℝ - β) =
      Metric.nearestPointProj (linearizationHalfspace h a z i) w := by
  intro u β
  have hden : 0 < normDenom 0 (a i) := normDenom_pos_of_ne_zero 0 ha
  have hH_eq : linearizationHalfspace h a z i = {y | ⟪u, y⟫_ℝ ≤ β} := by
    ext y
    exact mem_linearizationHalfspace_iff_normalized hden
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 := norm_normalizedRow_zero_eq_one ha
    rw [show normalizedRow 0 (a i) = u from rfl, hu0, norm_zero] at h1
    linarith
  rw [hH_eq, exactBlockProj_singleton_eq_singleRowSKMDisp]
  exact add_singleRowSKMDisp_eq_nearestPointProj_halfspace hu_ne β w

/-- The single-row SKM update `z + singleRowSKMDisp (h i z) (a i)` is the exact Euclidean
projection of `z` onto the linearization halfspace `linearizationHalfspace h a z i` whenever
`a i ≠ 0 ∨ h i z ≤ 0` (in particular whenever `feasibleSet h` is nonempty and
`a i ∈ ∂h_i(z)`). -/
theorem add_singleRowSKMDisp_eq_nearestPointProj_linearizationHalfspace
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (hne_row : a i ≠ 0 ∨ h i z ≤ 0) :
    z + singleRowSKMDisp (h i z) (a i) =
      Metric.nearestPointProj (linearizationHalfspace h a z i) z := by
  rcases hne_row with ha | hz_nonpos
  · have hden : 0 < normDenom 0 (a i) := normDenom_pos_of_ne_zero 0 ha
    have hH_eq : linearizationHalfspace h a z i =
        {y | ⟪normalizedRow 0 (a i), y⟫_ℝ ≤ fullOffset 0 h a z i} := by
      ext y
      exact mem_linearizationHalfspace_iff_normalized hden
    have hu_ne : normalizedRow 0 (a i) ≠ 0 := by
      intro hu0
      have h1 := norm_normalizedRow_zero_eq_one ha
      rw [hu0, norm_zero] at h1
      linarith
    have hs_eq : ⟪normalizedRow 0 (a i), z⟫_ℝ - fullOffset 0 h a z i =
        normalizedResidual 0 (h i z) (a i) := by
      rw [fullOffset_apply]
      ring
    rw [hH_eq, ← add_singleRowSKMDisp_eq_nearestPointProj_halfspace hu_ne (fullOffset 0 h a z i) z,
      hs_eq, normalizedRow_of_pos hden, normalizedResidual_of_pos (h i z) hden, normDenom_zero,
      div_eq_inv_mul]
    rw [singleRowSKMDisp_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha)) (h i z) (a i)]
  · have hz_mem : z ∈ linearizationHalfspace h a z i := by
      rw [mem_linearizationHalfspace_iff, sub_self, inner_zero_right, add_zero]
      exact hz_nonpos
    rw [singleRowSKMDisp_of_nonpos hz_nonpos, add_zero, Metric.nearestPointProj_of_mem hz_mem]

end SingleRowHalfspaceAndProjection

end Papers.arxiv_2610_38197
