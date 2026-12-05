module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.SingularValueGap

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perturbation of One-Dimensional Matrix Nullspaces

For rectangular real matrices `B : Matrix ℓ n ℝ` with one-dimensional column nullspace
(`B.rank + 1 = Fintype.card n`) and unit kernel vector `v`, this module formalizes:

1. **Orthogonal-to-kernel geometric decomposition**:
   decomposition of `v' - v` along `ker B.toEuclideanLin` and `(ker B.toEuclideanLin)ᗮ` yielding
   `‖v' - v‖ ^ 2 ≤ ‖zHat‖ ^ 2 * (1 + ‖zHat‖ ^ 2)` whenever `‖v‖ = ‖v'‖ = 1` and `0 ≤ ⟪v, v'⟫_ℝ`,
   plus automatic coincidence `v' = v` in dimension `Fintype.card n = 1`.
2. **First-order perturbation bounds for one-dimensional matrix nullspaces**:
   explicit small-perturbation bounds with constants `4 √2 / B.minPosSingularValue` (minimum right
   singular vector estimator) and `3 √2 / B.minPosSingularValue` (perturbed nullvector estimator)
   for `2 ≤ Fintype.card n`, unified existential Lipschitz stability bounds valid for all
   `Fintype.card n ≥ 1` across both `Fintype.card n ≤ Fintype.card ℓ` and
   `Fintype.card ℓ < Fintype.card n` regimes, and combined existence-and-stability of aligned
   perturbed estimators.
3. **Non-vacuity witnesses**:
   concrete rank-`1` matrices `tallNullWitness : Matrix (Fin 3) (Fin 2) ℝ` and
   `wideNullWitness : Matrix (Fin 1) (Fin 2) ℝ` with strictly nonzero perturbations inside the
   stability ball in both overdetermined and underdetermined regimes.

All declarations live under `namespace Papers.arxiv_2604_23104` and depend only on standard
Lean axioms.

## Main declarations

* `nullspace_perturbation_ge_explicit`, `nullspace_perturbation_lt_explicit`,
  `nullspace_perturbation_of_isMinRightSingularVector`, `nullspace_perturbation_of_ker`
* `nullspace_perturbation`, `nullspace_perturbation_ge`, `nullspace_perturbation_lt`,
  `nullspace_perturbation_of_natCast_rank_eq`, `nullspace_perturbation_of_rank_eq_sub_one`,
  `exists_aligned_step_two_and_nullspace_perturbation`
* `tallNullWitness`, `wideNullWitness`, `tallNullWitness_perturbation_nonvacuous`,
  `wideNullWitness_perturbation_nonvacuous`

## Source correspondence

* `arXiv:2604.23104v1`:
  - Appendix A, `\label{thm:mx_null_perturb}` and `\label{dv<=C0dB}` ->
    `nullspace_perturbation_ge_explicit`, `nullspace_perturbation_lt_explicit`,
    `nullspace_perturbation_ge`, `nullspace_perturbation_lt`,
    `nullspace_perturbation`, `nullspace_perturbation_of_natCast_rank_eq`,
    `nullspace_perturbation_of_rank_eq_sub_one`,
    `exists_aligned_step_two_and_nullspace_perturbation`

## Formalization Notes

* Formalization note on `\label{thm:mx_null_perturb}` at `n = 1`: the proof in Appendix A writes
  `\Sigma_1 = \mathrm{diag}(\sigma_1, \dots, \sigma_{n-1})` with `\sigma_{n-1} > 0` and takes
  `C_0 = 4\sqrt{2}/\sigma_{n-1}` or `3\sqrt{2}/\sigma_{n-1}`, implicitly assuming `n ≥ 2`. When
  `Fintype.card n = 1`, `B.rank + 1 = 1` forces `B = 0`, and any unit vectors `v, v'` with
  `0 ≤ ⟪v, v'⟫_ℝ` satisfy `v' = v` so `‖v' - v‖ = 0 ≤ C₀ * maxSingularValue δB` holds trivially for
  every `C₀ > 0` and `ε > 0`. Both the explicit `2 ≤ Fintype.card n` bounds and the existential
  bounds valid for all `Fintype.card n ≥ 1` are provided below.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix
open scoped InnerProductSpace

section KerOrthogonalDecomp
variable {ℓ n : Type*} [Fintype n] [DecidableEq n]

/-- Geometric decomposition helper: when `LinearMap.ker B.toEuclideanLin` is `1`-dimensional and
spanned by unit vector `v`, any unit vector `v'` with `0 ≤ ⟪v, v'⟫_ℝ` satisfies
`‖v' - v‖ ^ 2 ≤ ‖zHat‖ ^ 2 * (1 + ‖zHat‖ ^ 2)` for its orthogonal-to-kernel component
`zHat = (v' - v) - ⟪v, v' - v⟫_ℝ • v ∈ (LinearMap.ker B.toEuclideanLin)ᗮ`. -/
private lemma ker_eq_span_and_orthogonal_decomp {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) {v v' : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) (hv'_norm : ‖v'‖ = 1)
    (hinner : 0 ≤ ⟪v, v'⟫_ℝ) :
    let zHat := (v' - v) - ⟪v, v' - v⟫_ℝ • v
    zHat ∈ (LinearMap.ker B.toEuclideanLin)ᗮ ∧
      B.toEuclideanLin zHat = B.toEuclideanLin (v' - v) ∧
      ‖v' - v‖ ^ 2 ≤ ‖zHat‖ ^ 2 * (1 + ‖zHat‖ ^ 2) := by
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv_norm
  have hker_dim : Module.finrank ℝ (LinearMap.ker B.toEuclideanLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
    rw [← B.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hrn
    omega
  have hker_eq : LinearMap.ker B.toEuclideanLin = ℝ ∙ v := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v (LinearMap.ker B.toEuclideanLin)).mpr hv_ker)
      ?_).symm
    rw [finrank_span_singleton hv_ne, hker_dim]
  set δv := v' - v
  set z_n := ⟪v, δv⟫_ℝ
  set zHat := δv - z_n • v
  have hv_zHat : ⟪v, zHat⟫_ℝ = 0 := by
    simp [zHat, z_n, inner_sub_right, inner_smul_right, hv_norm]
  have hzHat_orth : zHat ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [hker_eq, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, RCLike.conj_to_real, hv_zHat, mul_zero]
  have hB_zHat : B.toEuclideanLin zHat = B.toEuclideanLin δv := by
    simp [zHat, hv_ker]
  have hδv_eq : δv = zHat + z_n • v := (sub_add_cancel δv (z_n • v)).symm
  have hv'_eq : v' = zHat + (1 + z_n) • v := by
    calc v' = δv + v := (sub_add_cancel v' v).symm
      _ = (zHat + z_n • v) + (1 : ℝ) • v := by rw [hδv_eq, one_smul]
      _ = zHat + (1 + z_n) • v := by rw [add_assoc, ← add_smul, add_comm z_n 1]
  have h1zn : 1 + z_n = ⟪v, v'⟫_ℝ := by
    simp [z_n, δv, inner_sub_right, hv_norm]
  have hδv_sq : ‖δv‖ ^ 2 = ‖zHat‖ ^ 2 + z_n ^ 2 := by
    rw [hδv_eq, norm_add_sq_real, inner_smul_right, real_inner_comm v zHat, hv_zHat, norm_smul,
      Real.norm_eq_abs, hv_norm]
    ring_nf
    rw [sq_abs]
  have hv'_sq : 1 = ‖zHat‖ ^ 2 + (1 + z_n) ^ 2 := by
    have hsq : ‖v'‖ ^ 2 = 1 := by rw [hv'_norm, one_pow]
    rw [hv'_eq, norm_add_sq_real, inner_smul_right, real_inner_comm v zHat, hv_zHat, norm_smul,
      Real.norm_eq_abs, hv_norm] at hsq
    ring_nf at hsq ⊢
    linarith [sq_abs (1 + z_n)]
  have hzn_nonpos : z_n ≤ 0 := by
    nlinarith [sq_nonneg ‖zHat‖, hinner, h1zn]
  have hzn_abs_le : -z_n ≤ ‖zHat‖ ^ 2 := by
    nlinarith [sq_nonneg ‖zHat‖, hinner, h1zn]
  have hzn_sq_le : z_n ^ 2 ≤ (‖zHat‖ ^ 2) ^ 2 := by
    have hpow : (-z_n) ^ 2 ≤ (‖zHat‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hzn_abs_le 2
    linarith
  refine ⟨hzHat_orth, hB_zHat, ?_⟩
  nlinarith [sq_nonneg ‖zHat‖]

end KerOrthogonalDecomp

/-- In dimension `Fintype.card n = 1`, any two unit vectors `v, v'` with `0 ≤ ⟪v, v'⟫_ℝ`
coincide. -/
private lemma sub_eq_zero_of_card_eq_one {n : Type*} [Fintype n] (hcard : Fintype.card n = 1)
    {v v' : EuclideanSpace ℝ n} (hv_norm : ‖v‖ = 1) (hv'_norm : ‖v'‖ = 1)
    (hinner : 0 ≤ ⟪v, v'⟫_ℝ) : v' - v = 0 := by
  classical
  have h0rank : (0 : Matrix Unit n ℝ).rank + 1 = Fintype.card n := by simp [hcard]
  obtain ⟨hzHat_orth, -, hbound⟩ := ker_eq_span_and_orthogonal_decomp (B := (0 : Matrix Unit n ℝ))
    h0rank (by simp) hv_norm hv'_norm hinner
  have hker_top : LinearMap.ker (0 : Matrix Unit n ℝ).toEuclideanLin = ⊤ := by simp
  rw [hker_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hzHat_orth
  have hsq : ‖v' - v‖ ^ 2 ≤ 0 := by simpa [hzHat_orth] using hbound
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

section NullspacePerturbation
variable {ℓ n : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n]

/-- Quantitative corank-`1` stability helper for `2 ≤ Fintype.card n`: if
`‖B.toEuclideanLin (v' - v)‖ ≤ K * s` with `0 < K` and `0 ≤ s ≤ B.minPosSingularValue / K`, then
`‖v' - v‖ ≤ (K * Real.sqrt 2 / B.minPosSingularValue) * s`. -/
private lemma norm_sub_le_of_norm_toEuclideanLin_sub_le
    {B : Matrix ℓ n ℝ} (hrank : B.rank + 1 = Fintype.card n) (hcard : 2 ≤ Fintype.card n)
    {v v' : EuclideanSpace ℝ n} (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1)
    (hv'_norm : ‖v'‖ = 1) (hinner : 0 ≤ ⟪v, v'⟫_ℝ) {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (hs_le : s ≤ B.minPosSingularValue / K)
    (hy : ‖B.toEuclideanLin (v' - v)‖ ≤ K * s) :
    ‖v' - v‖ ≤ (K * Real.sqrt 2 / B.minPosSingularValue) * s := by
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    omega
  have hσ_pos : 0 < B.minPosSingularValue := B.minPosSingularValue_pos_iff.mpr hB_ne
  obtain ⟨hzHat_orth, hB_zHat, hbound⟩ :=
    ker_eq_span_and_orthogonal_decomp hrank hv_ker hv_norm hv'_norm hinner
  set zHat := (v' - v) - ⟪v, v' - v⟫_ℝ • v
  have hcoerc : B.minPosSingularValue * ‖zHat‖ ≤ K * s := by
    calc B.minPosSingularValue * ‖zHat‖
        ≤ ‖B.toEuclideanLin zHat‖ :=
          B.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hzHat_orth
      _ = ‖B.toEuclideanLin (v' - v)‖ := by rw [hB_zHat]
      _ ≤ K * s := hy
  have hzHat_le_div : ‖zHat‖ ≤ K * s / B.minPosSingularValue :=
    (le_div_iff₀ hσ_pos).mpr (by linarith)
  have hzHat_le_one : ‖zHat‖ ≤ 1 := by
    have hKs : K * s ≤ B.minPosSingularValue := by
      have hdiv := (le_div_iff₀ hK).mp hs_le
      linarith
    exact hzHat_le_div.trans ((div_le_one hσ_pos).mpr hKs)
  have h1_z_sq : 1 + ‖zHat‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg zHat]
  have hsq : ‖v' - v‖ ^ 2 ≤ ((K * Real.sqrt 2 / B.minPosSingularValue) * s) ^ 2 := by
    calc ‖v' - v‖ ^ 2
        ≤ ‖zHat‖ ^ 2 * (1 + ‖zHat‖ ^ 2) := hbound
      _ ≤ ‖zHat‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left h1_z_sq (sq_nonneg _)
      _ ≤ (K * s / B.minPosSingularValue) ^ 2 * 2 := by
          gcongr
      _ = ((K * Real.sqrt 2 / B.minPosSingularValue) * s) ^ 2 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          calc (K * s / B.minPosSingularValue) ^ 2 * 2
              = (K / B.minPosSingularValue * s) ^ 2 * Real.sqrt 2 ^ 2 := by
                rw [h2, div_mul_eq_mul_div]
            _ = ((K * Real.sqrt 2 / B.minPosSingularValue) * s) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Explicit minimum-singular-vector nullspace perturbation bound** (`2 ≤ Fintype.card n`):
for `B : Matrix ℓ n ℝ` with `B.rank + 1 = Fintype.card n`, unit kernel vector `v`, and any
perturbation `δB` with `maxSingularValue δB ≤ B.minPosSingularValue / 4`, every aligned minimum
right singular vector `v'` of `B + δB` (`0 ≤ ⟪v, v'⟫_ℝ`) satisfies
`‖v' - v‖ ≤ (4 * Real.sqrt 2 / B.minPosSingularValue) * maxSingularValue δB`. -/
theorem nullspace_perturbation_ge_explicit {B δB : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) (hcard : 2 ≤ Fintype.card n)
    {v v' : EuclideanSpace ℝ n} (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1)
    (hv' : IsMinRightSingularVector (B + δB) v') (hinner : 0 ≤ ⟪v, v'⟫_ℝ)
    (hδB : maxSingularValue δB ≤ B.minPosSingularValue / 4) :
    ‖v' - v‖ ≤ (4 * Real.sqrt 2 / B.minPosSingularValue) * maxSingularValue δB := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hmin0 : B.minSingularValue = 0 :=
    (minSingularValue_eq_zero_iff_rank_lt B).mpr (by omega)
  have hv'_norm : ‖v'‖ = 1 := hv'.norm_eq_one
  have hσ_le : (B + δB).minSingularValue ≤ maxSingularValue δB := by
    have habs := abs_minSingularValue_sub_le B δB
    rw [hmin0, sub_zero, abs_of_nonneg (B + δB).minSingularValue_nonneg] at habs
    exact habs
  have hBv : B.toEuclideanLin (v' - v) = (B + δB).toEuclideanLin v' - δB.toEuclideanLin v' := by
    rw [map_sub, hv_ker, sub_zero, map_add, LinearMap.add_apply, add_sub_cancel_right]
  have hy : ‖B.toEuclideanLin (v' - v)‖ ≤ 4 * maxSingularValue δB := by
    calc ‖B.toEuclideanLin (v' - v)‖
        = ‖(B + δB).toEuclideanLin v' - δB.toEuclideanLin v'‖ := by rw [hBv]
      _ ≤ ‖(B + δB).toEuclideanLin v'‖ + ‖δB.toEuclideanLin v'‖ := norm_sub_le _ _
      _ ≤ maxSingularValue δB + maxSingularValue δB := by
          refine add_le_add (hv'.norm_toEuclideanLin_eq.trans_le hσ_le) ?_
          simpa [hv'_norm] using norm_toEuclideanLin_le_maxSingularValue δB v'
      _ ≤ 4 * maxSingularValue δB := by linarith [maxSingularValue_nonneg δB]
  exact norm_sub_le_of_norm_toEuclideanLin_sub_le hrank hcard hv_ker hv_norm hv'_norm hinner
    (by norm_num) (maxSingularValue_nonneg δB) hδB hy

/-- **Explicit perturbed-nullvector perturbation bound** (`2 ≤ Fintype.card n`):
for `B : Matrix ℓ n ℝ` with `B.rank + 1 = Fintype.card n`, unit kernel vector `v`, and any
perturbation `δB` with `maxSingularValue δB ≤ B.minPosSingularValue / 3`, every aligned unit vector
`v'` in `ker (B + δB).toEuclideanLin` (`0 ≤ ⟪v, v'⟫_ℝ`) satisfies
`‖v' - v‖ ≤ (3 * Real.sqrt 2 / B.minPosSingularValue) * maxSingularValue δB`. -/
theorem nullspace_perturbation_lt_explicit {B δB : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) (hcard : 2 ≤ Fintype.card n)
    {v v' : EuclideanSpace ℝ n} (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1)
    (hv'_ker : (B + δB).toEuclideanLin v' = 0) (hv'_norm : ‖v'‖ = 1) (hinner : 0 ≤ ⟪v, v'⟫_ℝ)
    (hδB : maxSingularValue δB ≤ B.minPosSingularValue / 3) :
    ‖v' - v‖ ≤ (3 * Real.sqrt 2 / B.minPosSingularValue) * maxSingularValue δB := by
  have hBv : B.toEuclideanLin (v' - v) = -δB.toEuclideanLin v' := by
    calc B.toEuclideanLin (v' - v)
        = (B + δB).toEuclideanLin v' - δB.toEuclideanLin v' := by
          rw [map_sub, hv_ker, sub_zero, map_add, LinearMap.add_apply, add_sub_cancel_right]
      _ = -δB.toEuclideanLin v' := by rw [hv'_ker, zero_sub]
  have hy : ‖B.toEuclideanLin (v' - v)‖ ≤ 3 * maxSingularValue δB := by
    calc ‖B.toEuclideanLin (v' - v)‖
        = ‖δB.toEuclideanLin v'‖ := by rw [hBv, norm_neg]
      _ ≤ maxSingularValue δB := by
          simpa [hv'_norm] using norm_toEuclideanLin_le_maxSingularValue δB v'
      _ ≤ 3 * maxSingularValue δB := by linarith [maxSingularValue_nonneg δB]
  exact norm_sub_le_of_norm_toEuclideanLin_sub_le hrank hcard hv_ker hv_norm hv'_norm hinner
    (by norm_num) (maxSingularValue_nonneg δB) hδB hy

/-- **Minimum-singular-vector nullspace stability** (for all `Fintype.card n ≥ 1` without
row-column dimension restrictions): if `B.rank + 1 = Fintype.card n` and `v` is a unit kernel
vector of `B`, there exist `ε > 0` and `C₀ > 0` such that whenever `maxSingularValue δB < ε`,
every aligned minimum right singular vector `v'` of `B + δB` satisfies
`‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem nullspace_perturbation_of_isMinRightSingularVector {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n, IsMinRightSingularVector (B + δB) v' → 0 ≤ ⟪v, v'⟫_ℝ →
        ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  by_cases hcard : 2 ≤ Fintype.card n
  · have hB_ne : B ≠ 0 := by
      intro h0; rw [h0, Matrix.rank_zero] at hrank; omega
    have hσ_pos : 0 < B.minPosSingularValue := B.minPosSingularValue_pos_iff.mpr hB_ne
    refine ⟨B.minPosSingularValue / 4, by positivity,
      4 * Real.sqrt 2 / B.minPosSingularValue, by positivity,
      fun δB hδB v' hv' hinner ↦
        nullspace_perturbation_ge_explicit hrank hcard hv_ker hv_norm hv' hinner hδB.le⟩
  · have hc1 : Fintype.card n = 1 := by omega
    refine ⟨1, one_pos, 1, one_pos, fun δB _ v' hv' hinner ↦ ?_⟩
    rw [sub_eq_zero_of_card_eq_one hc1 hv_norm hv'.norm_eq_one hinner, norm_zero, one_mul]
    exact maxSingularValue_nonneg δB

/-- **Perturbed-nullvector stability** (for all `Fintype.card n ≥ 1` without row-column dimension
restrictions): if `B.rank + 1 = Fintype.card n` and `v` is a unit kernel vector of `B`, there
exist `ε > 0` and `C₀ > 0` such that whenever `maxSingularValue δB < ε`, every aligned unit vector
`v'` in `ker (B + δB).toEuclideanLin` satisfies `‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem nullspace_perturbation_of_ker {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n, (B + δB).toEuclideanLin v' = 0 → ‖v'‖ = 1 → 0 ≤ ⟪v, v'⟫_ℝ →
        ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  by_cases hcard : 2 ≤ Fintype.card n
  · have hB_ne : B ≠ 0 := by
      intro h0; rw [h0, Matrix.rank_zero] at hrank; omega
    have hσ_pos : 0 < B.minPosSingularValue := B.minPosSingularValue_pos_iff.mpr hB_ne
    refine ⟨B.minPosSingularValue / 3, by positivity,
      3 * Real.sqrt 2 / B.minPosSingularValue, by positivity,
      fun δB hδB v' hv'_ker hv'_norm hinner ↦
        nullspace_perturbation_lt_explicit hrank hcard hv_ker hv_norm hv'_ker hv'_norm
          hinner hδB.le⟩
  · have hc1 : Fintype.card n = 1 := by omega
    refine ⟨1, one_pos, 1, one_pos, fun δB _ v' _ hv'_norm hinner ↦ ?_⟩
    rw [sub_eq_zero_of_card_eq_one hc1 hv_norm hv'_norm hinner, norm_zero, one_mul]
    exact maxSingularValue_nonneg δB

/-- **Unified one-dimensional matrix nullspace perturbation bound**: if
`B.rank + 1 = Fintype.card n` and `v` is a unit vector in `ker B.toEuclideanLin`, there exist
`ε > 0` and `C₀ > 0` such that for every perturbation `δB` with `maxSingularValue δB < ε` and every
sign-aligned vector `v'` (`0 ≤ ⟪v, v'⟫_ℝ`) satisfying `IsMinRightSingularVector (B + δB) v'` when
`Fintype.card n ≤ Fintype.card ℓ` and `(B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1` when
`Fintype.card ℓ < Fintype.card n`, one has `‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem nullspace_perturbation {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n,
        (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
         else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) →
        0 ≤ ⟪v, v'⟫_ℝ → ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  by_cases hle : Fintype.card n ≤ Fintype.card ℓ
  · obtain ⟨ε, hε, C₀, hC₀, hbound⟩ :=
      nullspace_perturbation_of_isMinRightSingularVector hrank hv_ker hv_norm
    refine ⟨ε, hε, C₀, hC₀, fun δB hδB v' hv' hinner ↦ ?_⟩
    simp only [hle, ↓reduceIte] at hv'
    exact hbound δB hδB v' hv' hinner
  · obtain ⟨ε, hε, C₀, hC₀, hbound⟩ :=
      nullspace_perturbation_of_ker hrank hv_ker hv_norm
    refine ⟨ε, hε, C₀, hC₀, fun δB hδB v' hv' hinner ↦ ?_⟩
    simp only [hle, ↓reduceIte] at hv'
    exact hbound δB hδB v' hv'.1 hv'.2 hinner

/-- **Overdetermined / square nullspace perturbation bound** (`Fintype.card n ≤ Fintype.card ℓ`):
for `B : Matrix ℓ n ℝ` with `B.rank + 1 = Fintype.card n` and unit kernel vector `v`, there exist
`ε > 0` and `C₀ > 0` such that whenever `maxSingularValue δB < ε`, every aligned minimum right
singular vector `v'` of `B + δB` (`0 ≤ ⟪v, v'⟫_ℝ`) satisfies
`‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem nullspace_perturbation_ge {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) (hle : Fintype.card n ≤ Fintype.card ℓ)
    {v : EuclideanSpace ℝ n} (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n, IsMinRightSingularVector (B + δB) v' → 0 ≤ ⟪v, v'⟫_ℝ →
        ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  obtain ⟨ε, hε, C₀, hC₀, hbound⟩ := nullspace_perturbation hrank hv_ker hv_norm
  refine ⟨ε, hε, C₀, hC₀, fun δB hδB v' hv' hinner ↦ hbound δB hδB v' ?_ hinner⟩
  simpa only [hle, ↓reduceIte] using hv'

/-- **Underdetermined nullspace perturbation bound** (`Fintype.card ℓ < Fintype.card n`):
for `B : Matrix ℓ n ℝ` with `B.rank + 1 = Fintype.card n` and unit kernel vector `v`, there exist
`ε > 0` and `C₀ > 0` such that whenever `maxSingularValue δB < ε`, every aligned unit vector `v'`
in `ker (B + δB).toEuclideanLin` (`0 ≤ ⟪v, v'⟫_ℝ`) satisfies
`‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem nullspace_perturbation_lt {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) (hlt : Fintype.card ℓ < Fintype.card n)
    {v : EuclideanSpace ℝ n} (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n, (B + δB).toEuclideanLin v' = 0 → ‖v'‖ = 1 → 0 ≤ ⟪v, v'⟫_ℝ →
        ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  obtain ⟨ε, hε, C₀, hC₀, hbound⟩ := nullspace_perturbation hrank hv_ker hv_norm
  have hnot : ¬ Fintype.card n ≤ Fintype.card ℓ := not_le.mpr hlt
  refine ⟨ε, hε, C₀, hC₀, fun δB hδB v' hv'_ker hv'_norm hinner ↦ hbound δB hδB v' ?_ hinner⟩
  simpa only [hnot, ↓reduceIte] using ⟨hv'_ker, hv'_norm⟩

/-- Integer-cast rank variant of `nullspace_perturbation` accepting
`(B.rank : ℤ) = Fintype.card n - 1`. -/
theorem nullspace_perturbation_of_natCast_rank_eq {B : Matrix ℓ n ℝ}
    (hrank : (B.rank : ℤ) = (Fintype.card n : ℤ) - 1) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n,
        (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
         else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) →
        0 ≤ ⟪v, v'⟫_ℝ → ‖v' - v‖ ≤ C₀ * maxSingularValue δB :=
  nullspace_perturbation (by omega) hv_ker hv_norm

/-- Natural-subtraction rank variant of `nullspace_perturbation` accepting `[Nonempty n]` and
`B.rank = Fintype.card n - 1`. -/
theorem nullspace_perturbation_of_rank_eq_sub_one [Nonempty n] {B : Matrix ℓ n ℝ}
    (hrank : B.rank = Fintype.card n - 1) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∀ v' : EuclideanSpace ℝ n,
        (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
         else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) →
        0 ≤ ⟪v, v'⟫_ℝ → ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  exact nullspace_perturbation (by omega) hv_ker hv_norm

/-- Combined existence and perturbation stability: when `B.rank + 1 = Fintype.card n` and `v` is a
unit vector in `ker B.toEuclideanLin`, there exist `ε > 0` and `C₀ > 0` such that for every `δB`
with `maxSingularValue δB < ε`, a sign-aligned perturbed estimator `v'` exists in both dimension
regimes and satisfies `‖v' - v‖ ≤ C₀ * maxSingularValue δB`. -/
theorem exists_aligned_step_two_and_nullspace_perturbation {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) {v : EuclideanSpace ℝ n}
    (hv_ker : B.toEuclideanLin v = 0) (hv_norm : ‖v‖ = 1) :
    ∃ ε > 0, ∃ C₀ > 0, ∀ δB : Matrix ℓ n ℝ, maxSingularValue δB < ε →
      ∃ v' : EuclideanSpace ℝ n,
        (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
         else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) ∧
        0 ≤ ⟪v, v'⟫_ℝ ∧ ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ε, hε, C₀, hC₀, hbound⟩ := nullspace_perturbation hrank hv_ker hv_norm
  refine ⟨ε, hε, C₀, hC₀, fun δB hδB ↦ ?_⟩
  by_cases hle : Fintype.card n ≤ Fintype.card ℓ
  · obtain ⟨v', hv', hinner⟩ := exists_isMinRightSingularVector_inner_nonneg (B + δB) v
    have hcond : (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
        else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) := by
      simpa only [hle, ↓reduceIte] using hv'
    exact ⟨v', hcond, hinner, hbound δB hδB v' hcond hinner⟩
  · obtain ⟨v', hv'_ker, hv'_norm, hinner⟩ :=
      exists_unit_ker_inner_nonneg_of_card_lt (B + δB) (not_le.mp hle) v
    have hcond : (if Fintype.card n ≤ Fintype.card ℓ then IsMinRightSingularVector (B + δB) v'
        else (B + δB).toEuclideanLin v' = 0 ∧ ‖v'‖ = 1) := by
      simpa only [hle, ↓reduceIte] using ⟨hv'_ker, hv'_norm⟩
    exact ⟨v', hcond, hinner, hbound δB hδB v' hcond hinner⟩

end NullspacePerturbation

section Witnesses

/-- Concrete `3 × 2` rank-`1` matrix with `(0, 0)`-entry `2` and all other entries `0`, witnessing
the overdetermined regime `Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)` with `1`-dimensional
nullspace spanned by `e₁`. -/
def tallNullWitness : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0

/-- Definitional expansion of `tallNullWitness`. -/
theorem tallNullWitness_def :
    tallNullWitness = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0 := by rfl

@[simp, grind =]
theorem tallNullWitness_apply (i : Fin 3) (j : Fin 2) :
    tallNullWitness i j = if i = 0 ∧ j = 0 then 2 else 0 := by rfl

/-- Concrete `1 × 2` rank-`1` matrix `[2, 0]`, witnessing the underdetermined regime
`Fintype.card (Fin 1) < Fintype.card (Fin 2)` with `1`-dimensional nullspace spanned by `e₁`. -/
def wideNullWitness : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 2 else 0

/-- Definitional expansion of `wideNullWitness`. -/
theorem wideNullWitness_def :
    wideNullWitness = Matrix.of fun _ j ↦ if j = 0 then 2 else 0 := by rfl

@[simp, grind =]
theorem wideNullWitness_apply (i : Fin 1) (j : Fin 2) :
    wideNullWitness i j = if j = 0 then 2 else 0 := by rfl

private lemma rank_add_one_eq_two_of_ne_zero_of_ker {m : Type*} [Finite m]
    {M : Matrix m (Fin 2) ℝ} (hM : M ≠ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv_ne : v ≠ 0) (hv_ker : M.toEuclideanLin v = 0) :
    M.rank + 1 = Fintype.card (Fin 2) := by
  cases nonempty_fintype m
  have hr_pos : 0 < M.rank := by
    rw [Nat.pos_iff_ne_zero, ne_eq, M.rank_eq_finrank_range_toEuclideanLin,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
    exact hM
  have hk_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker M.toEuclideanLin) := by
    rw [← finrank_span_singleton (K := ℝ) hv_ne]
    exact Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem v (LinearMap.ker M.toEuclideanLin)).mpr hv_ker)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.toEuclideanLin
  rw [← M.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace, Fintype.card_fin] at hrn
  rw [Fintype.card_fin]
  omega

/-- Non-vacuity witness for the overdetermined regime (`Matrix (Fin 3) (Fin 2) ℝ`):
`tallNullWitness` satisfies `rank + 1 = 2 ≤ 3` with unit kernel vector `e₁`, and admits a strictly
nonzero perturbation `δB` inside the stability ball together with an aligned minimum right singular
vector `v'` obeying `‖v' - e₁‖ ≤ C₀ * maxSingularValue δB`. -/
theorem tallNullWitness_perturbation_nonvacuous :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    tallNullWitness.rank + 1 = Fintype.card (Fin 2) ∧
      Fintype.card (Fin 2) ≤ Fintype.card (Fin 3) ∧
      tallNullWitness.toEuclideanLin v = 0 ∧
      ‖v‖ = 1 ∧
      ∃ ε > 0, ∃ C₀ > 0, ∃ δB : Matrix (Fin 3) (Fin 2) ℝ,
        0 < maxSingularValue δB ∧ maxSingularValue δB < ε ∧
        ∃ v' : EuclideanSpace ℝ (Fin 2),
          IsMinRightSingularVector (tallNullWitness + δB) v' ∧
          0 ≤ ⟪v, v'⟫_ℝ ∧
          ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  intro v
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv_norm
  have hv_ker : tallNullWitness.toEuclideanLin v = 0 := by
    ext i
    fin_cases i <;> simp [v, Matrix.toLpLin_apply]
  have hM_ne : tallNullWitness ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have hrank : tallNullWitness.rank + 1 = Fintype.card (Fin 2) :=
    rank_add_one_eq_two_of_ne_zero_of_ker hM_ne hv_ne hv_ker
  have hle : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3) := by decide
  obtain ⟨ε, hε, C₀, hC₀, hbound⟩ := nullspace_perturbation_ge hrank hle hv_ker hv_norm
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hE_ne : E ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [E] at h01
  have hE_pos : 0 < maxSingularValue E := (maxSingularValue_pos_iff E).mpr hE_ne
  let δB : Matrix (Fin 3) (Fin 2) ℝ := (ε / (2 * maxSingularValue E)) • E
  have hδB_val : maxSingularValue δB = ε / 2 := by
    rw [maxSingularValue_smul, abs_of_pos (by positivity)]
    field_simp [hE_pos.ne']
  have hδB_pos : 0 < maxSingularValue δB := by linarith
  have hδB_lt : maxSingularValue δB < ε := by linarith
  obtain ⟨v', hv', hinner⟩ :=
    exists_isMinRightSingularVector_inner_nonneg (tallNullWitness + δB) v
  exact ⟨hrank, hle, hv_ker, hv_norm, ε, hε, C₀, hC₀, δB, hδB_pos, hδB_lt, v', hv', hinner,
    hbound δB hδB_lt v' hv' hinner⟩

/-- Non-vacuity witness for the underdetermined regime (`Matrix (Fin 1) (Fin 2) ℝ`):
`wideNullWitness` satisfies `rank + 1 = 2 > 1` with unit kernel vector `e₁`, and admits a strictly
nonzero perturbation `δB` inside the stability ball together with an aligned unit kernel vector `v'`
of `wideNullWitness + δB` obeying `‖v' - e₁‖ ≤ C₀ * maxSingularValue δB`. -/
theorem wideNullWitness_perturbation_nonvacuous :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    wideNullWitness.rank + 1 = Fintype.card (Fin 2) ∧
      Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      wideNullWitness.toEuclideanLin v = 0 ∧
      ‖v‖ = 1 ∧
      ∃ ε > 0, ∃ C₀ > 0, ∃ δB : Matrix (Fin 1) (Fin 2) ℝ,
        0 < maxSingularValue δB ∧ maxSingularValue δB < ε ∧
        ∃ v' : EuclideanSpace ℝ (Fin 2),
          (wideNullWitness + δB).toEuclideanLin v' = 0 ∧
          ‖v'‖ = 1 ∧
          0 ≤ ⟪v, v'⟫_ℝ ∧
          ‖v' - v‖ ≤ C₀ * maxSingularValue δB := by
  intro v
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv_norm
  have hv_ker : wideNullWitness.toEuclideanLin v = 0 := by
    ext i
    fin_cases i
    simp [v, Matrix.toLpLin_apply]
  have hM_ne : wideNullWitness ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have hrank : wideNullWitness.rank + 1 = Fintype.card (Fin 2) :=
    rank_add_one_eq_two_of_ne_zero_of_ker hM_ne hv_ne hv_ker
  have hlt : Fintype.card (Fin 1) < Fintype.card (Fin 2) := by decide
  obtain ⟨ε, hε, C₀, hC₀, hbound⟩ := nullspace_perturbation_lt hrank hlt hv_ker hv_norm
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hE_ne : E ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [E] at h01
  have hE_pos : 0 < maxSingularValue E := (maxSingularValue_pos_iff E).mpr hE_ne
  let δB : Matrix (Fin 1) (Fin 2) ℝ := (ε / (2 * maxSingularValue E)) • E
  have hδB_val : maxSingularValue δB = ε / 2 := by
    rw [maxSingularValue_smul, abs_of_pos (by positivity)]
    field_simp [hE_pos.ne']
  have hδB_pos : 0 < maxSingularValue δB := by linarith
  have hδB_lt : maxSingularValue δB < ε := by linarith
  obtain ⟨v', hv'_ker, hv'_norm, hinner⟩ :=
    exists_unit_ker_inner_nonneg_of_card_lt (wideNullWitness + δB) hlt v
  exact ⟨hrank, hlt, hv_ker, hv_norm, ε, hε, C₀, hC₀, δB, hδB_pos, hδB_lt, v', hv'_ker, hv'_norm,
    hinner, hbound δB hδB_lt v' hv'_ker hv'_norm hinner⟩

end Witnesses

end Papers.arxiv_2604_23104
