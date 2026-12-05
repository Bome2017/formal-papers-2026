module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedArnoldi

/-!
# Convergence of the Restarted Arnoldi Polynomial Sequences for Restart Length Two

Develops the polynomial convergence theory for the real symmetric restarted Arnoldi iteration
with restart length $s = 2$:

1. **Degree-3 polynomial coefficient norm and spectral upper bound**:
   `Papers.«arxiv-2610.16492».polyNorm3`,
   completeness in `Polynomial.degreeLE ℝ 3`, and
   `Papers.«arxiv-2610.16492».exists_krylovPolyInner_self_le_polyNorm3_sq`.
2. **Shift identities**: `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_succ` and
   `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_add_two`.
3. **Uniform linear lower bound**:
   `Papers.«arxiv-2610.16492».exists_lower_bound_krylovPolyInner_degreeLE_one`.
4. **Difference equations**: `Papers.«arxiv-2610.16492».krylovPolyInner_q_one_eq`,
   `Papers.«arxiv-2610.16492».krylovPolyInner_residualPoly_self_eq`,
   `Papers.«arxiv-2610.16492».krylovPolyInner_mul_residualPoly_eq_zero`, and
   `Papers.«arxiv-2610.16492».krylovPolyInner_polyDiff_eq`.
5. **Polynomial limits and cluster-point identities**:
   `Papers.«arxiv-2610.16492».restartedArnoldi_two_poly_bounds_and_limits`, coefficient and
   pointwise
   evaluation corollaries, and `Papers.«arxiv-2610.16492».restartedArnoldi_two_clusterPt_poly_eq`.

## Main declarations

- `Papers.«arxiv-2610.16492».polyNorm3`, `Papers.«arxiv-2610.16492».polyNorm3_def`,
  `Papers.«arxiv-2610.16492».polyNorm3_sq`,
  `Papers.«arxiv-2610.16492».polyNorm3_zero`, `Papers.«arxiv-2610.16492».polyNorm3_nonneg`,
  `Papers.«arxiv-2610.16492».polyNorm3_add_le`, `Papers.«arxiv-2610.16492».polyNorm3_neg`,
  `Papers.«arxiv-2610.16492».polyNorm3_sub_le`, `Papers.«arxiv-2610.16492».polyNorm3_smul`,
  `Papers.«arxiv-2610.16492».abs_coeff_le_polyNorm3`,
   `Papers.«arxiv-2610.16492».polyNorm3_eq_zero_iff`,
  `Papers.«arxiv-2610.16492».polyNorm3_sub_eq_norm_coeff`,
  `Papers.«arxiv-2610.16492».cauchySeq_of_summable_polyNorm3`,
  `Papers.«arxiv-2610.16492».exists_limit_of_summable_polyNorm3_sub`,
  `Papers.«arxiv-2610.16492».exists_krylovPolyInner_self_le_polyNorm3_sq`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_succ`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_add_two`,
  `Papers.«arxiv-2610.16492».exists_lower_bound_krylovPolyInner_degreeLE_one`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_q_one_eq`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_residualPoly_self_eq`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_mul_residualPoly_eq_zero`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_polyDiff_eq`,
  `Papers.«arxiv-2610.16492».restartedArnoldi_two_poly_bounds_and_limits`,
  `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_even_coeff`,
  `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_even_eval`,
  `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_odd_coeff`,
  `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_odd_eval`,
  `Papers.«arxiv-2610.16492».tendsto_q_coeff`, `Papers.«arxiv-2610.16492».tendsto_q_eval`,
  `Papers.«arxiv-2610.16492».restartedArnoldi_two_clusterPt_poly_eq`.

## Source correspondence

- `arnoldi_s2_new.tex`, Section `\label{sec:polys}`:
  - Coefficient norm and spectral bound: `Papers.«arxiv-2610.16492».polyNorm3`,
    `Papers.«arxiv-2610.16492».exists_krylovPolyInner_self_le_polyNorm3_sq`.
  - `\eqref{eqn:ip1}`--`\eqref{eqn:ip2}`:
    `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_succ`,
    `Papers.«arxiv-2610.16492».krylovPolyInner_restartedArnoldiSeq_add_two`.
  - `\eqref{eq:linear-lower-bound}`:
    `Papers.«arxiv-2610.16492».exists_lower_bound_krylovPolyInner_degreeLE_one`.
  - `\eqref{eqn:qk-1}`, `\eqref{eq:energy}`, `\eqref{eq:double-orthogonality}`,
    `\eqref{eq:factor-difference}`: `Papers.«arxiv-2610.16492».krylovPolyInner_q_one_eq`,
    `Papers.«arxiv-2610.16492».krylovPolyInner_residualPoly_self_eq`,
    `Papers.«arxiv-2610.16492».krylovPolyInner_mul_residualPoly_eq_zero`,
    `Papers.«arxiv-2610.16492».krylovPolyInner_polyDiff_eq`.
  - `\label{lem:polys}`, `\eqref{eq:variation}`, `\eqref{eq:polynomial-limits}`,
    `\eqref{eq:product-limit}`, `\eqref{eq:tail}`, `\eqref{eq:limit-equation}`:
    `Papers.«arxiv-2610.16492».restartedArnoldi_two_poly_bounds_and_limits`,
    `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_even_coeff`,
    `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_even_eval`,
    `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_odd_coeff`,
    `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiPoly_odd_eval`,
    `Papers.«arxiv-2610.16492».tendsto_q_coeff`, `Papers.«arxiv-2610.16492».tendsto_q_eval`,
    `Papers.«arxiv-2610.16492».restartedArnoldi_two_clusterPt_poly_eq`.
-/

public section

open Filter Polynomial Topology

namespace Papers.arxiv_2610_16492

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Degree-3 polynomial coefficient norm and spectral upper bound -/

section PolyNorm3

/-- The Euclidean norm on the first four coefficients $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$
of a real polynomial. -/
noncomputable def polyNorm3 (f : ℝ[X]) : ℝ :=
  ‖WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ))‖

/-- Definitional expansion of `Papers.«arxiv-2610.16492».polyNorm3`. -/
theorem polyNorm3_def (f : ℝ[X]) :
    polyNorm3 f = ‖WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ))‖ := by rfl

/-- Squared coefficient norm identity `polyNorm3 f ^ 2 = ∑ j : Fin 4, f.coeff (j : ℕ) ^ 2`. -/
theorem polyNorm3_sq (f : ℝ[X]) :
    polyNorm3 f ^ 2 = ∑ j : Fin 4, f.coeff (j : ℕ) ^ 2 := by
  rw [polyNorm3_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

/-- `polyNorm3` vanishes at `0`. -/
@[simp] theorem polyNorm3_zero : polyNorm3 0 = 0 := by
  rw [polyNorm3_def, show WithLp.toLp 2 (fun j : Fin 4 ↦ (0 : ℝ[X]).coeff (j : ℕ)) = 0 from
    WithLp.ofLp_injective 2 (by ext j; simp), norm_zero]

/-- `polyNorm3` is nonnegative. -/
theorem polyNorm3_nonneg (f : ℝ[X]) : 0 ≤ polyNorm3 f := by
  rw [polyNorm3_def]; exact norm_nonneg _

/-- Triangle inequality for `Papers.«arxiv-2610.16492».polyNorm3`. -/
theorem polyNorm3_add_le (f g : ℝ[X]) : polyNorm3 (f + g) ≤ polyNorm3 f + polyNorm3 g := by
  rw [polyNorm3_def, polyNorm3_def, polyNorm3_def,
    show WithLp.toLp 2 (fun j : Fin 4 ↦ (f + g).coeff (j : ℕ)) =
      WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ)) +
        WithLp.toLp 2 (fun j : Fin 4 ↦ g.coeff (j : ℕ)) from
      WithLp.ofLp_injective 2 (by ext j; simp)]
  exact norm_add_le _ _

/-- Negation invariance of `Papers.«arxiv-2610.16492».polyNorm3`. -/
@[simp] theorem polyNorm3_neg (f : ℝ[X]) : polyNorm3 (-f) = polyNorm3 f := by
  rw [polyNorm3_def, polyNorm3_def,
    show WithLp.toLp 2 (fun j : Fin 4 ↦ (-f).coeff (j : ℕ)) =
      -WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ)) from
      WithLp.ofLp_injective 2 (by ext j; simp), norm_neg]

/-- Subtraction triangle inequality for `Papers.«arxiv-2610.16492».polyNorm3`. -/
theorem polyNorm3_sub_le (f g : ℝ[X]) : polyNorm3 (f - g) ≤ polyNorm3 f + polyNorm3 g := by
  simpa [sub_eq_add_neg, polyNorm3_neg] using polyNorm3_add_le f (-g)

/-- Positive homogeneity of `Papers.«arxiv-2610.16492».polyNorm3`. -/
@[simp] theorem polyNorm3_smul (c : ℝ) (f : ℝ[X]) : polyNorm3 (c • f) = |c| * polyNorm3 f := by
  rw [polyNorm3_def, polyNorm3_def,
    show WithLp.toLp 2 (fun j : Fin 4 ↦ (c • f).coeff (j : ℕ)) =
      c • WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ)) from
      WithLp.ofLp_injective 2 (by ext j; simp), norm_smul, Real.norm_eq_abs]

/-- Each of the first four coefficients is bounded in absolute value by `polyNorm3`. -/
theorem abs_coeff_le_polyNorm3 {f : ℝ[X]} {j : ℕ} (hj : j < 4) : |f.coeff j| ≤ polyNorm3 f := by
  rw [polyNorm3_def]
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin 4 ↦ f.coeff (i : ℕ))) ⟨j, hj⟩

private lemma coeff_eq_zero_of_degreeLE {f : ℝ[X]} {n j : ℕ}
    (hf : f ∈ Polynomial.degreeLE ℝ n) (hj : n < j) : f.coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    ((Polynomial.mem_degreeLE.mp hf).trans_lt (Nat.cast_lt.mpr hj))

private lemma mem_degreeLE_one_iff {f : ℝ[X]} :
    f ∈ Polynomial.degreeLE ℝ 1 ↔ f ∈ Polynomial.degreeLT ℝ 2 := by
  simpa using SetLike.ext_iff.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 1)).symm f

private lemma mem_degreeLE_three_iff {f : ℝ[X]} :
    f ∈ Polynomial.degreeLE ℝ 3 ↔ f ∈ Polynomial.degreeLT ℝ 4 := by
  simpa using SetLike.ext_iff.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 3)).symm f

/-- On `Polynomial.degreeLE ℝ 3`, `polyNorm3 f = 0` if and only if `f = 0`. -/
theorem polyNorm3_eq_zero_iff {f : ℝ[X]} (hf : f ∈ Polynomial.degreeLE ℝ 3) :
    polyNorm3 f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [polyNorm3_def, norm_eq_zero] at h0; ext j
  by_cases hj : j < 4
  · simpa using congr_arg (fun x : PiLp 2 (fun _ : Fin 4 ↦ ℝ) ↦ x ⟨j, hj⟩) h0
  · rw [coeff_eq_zero_of_degreeLE (n := 3) (by simpa using hf) (by omega), Polynomial.coeff_zero]

/-- `polyNorm3 (f - g)` equals the `L²` norm of the difference of coefficient vectors. -/
theorem polyNorm3_sub_eq_norm_coeff (f g : ℝ[X]) :
    polyNorm3 (f - g) =
      ‖WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ)) -
        WithLp.toLp 2 (fun j : Fin 4 ↦ g.coeff (j : ℕ))‖ := by
  rw [polyNorm3_def, show WithLp.toLp 2 (fun j : Fin 4 ↦ (f - g).coeff (j : ℕ)) =
    WithLp.toLp 2 (fun j : Fin 4 ↦ f.coeff (j : ℕ)) -
      WithLp.toLp 2 (fun j : Fin 4 ↦ g.coeff (j : ℕ)) from
    WithLp.ofLp_injective 2 (by ext j; simp)]

/-- Summability of consecutive `polyNorm3` differences implies the coefficient vectors form a
Cauchy sequence in `EuclideanSpace ℝ (Fin 4)`. -/
theorem cauchySeq_of_summable_polyNorm3 {f : ℕ → ℝ[X]}
    (hf : Summable (fun n ↦ polyNorm3 (f (n + 1) - f n))) :
    CauchySeq (fun n ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ (f n).coeff (j : ℕ))) := by
  refine cauchySeq_of_summable_dist (hf.congr fun n ↦ ?_)
  rw [dist_eq_norm, norm_sub_rev, ← polyNorm3_sub_eq_norm_coeff]

/-- Any sequence of polynomials with summable consecutive `polyNorm3` differences converges in
`polyNorm3` to a polynomial in `Polynomial.degreeLE ℝ 3`. -/
theorem exists_limit_of_summable_polyNorm3_sub {f : ℕ → ℝ[X]}
    (hf : Summable (fun n ↦ polyNorm3 (f (n + 1) - f n))) :
    ∃ fStar ∈ Polynomial.degreeLE ℝ 3,
      Tendsto (fun n ↦ polyNorm3 (f n - fStar)) atTop (𝓝 0) := by
  obtain ⟨cStar, hcStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_polyNorm3 hf)
  let fStar : ℝ[X] := ∑ j : Fin 4, Polynomial.C (cStar j) * Polynomial.X ^ (j : ℕ)
  have hfStar_mem : fStar ∈ Polynomial.degreeLE ℝ 3 := Submodule.sum_mem _ fun j _ ↦
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_C_mul_X_pow_le (j : ℕ) (cStar j)).trans
      (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt))
  have hc_eq : WithLp.toLp 2 (fun j : Fin 4 ↦ fStar.coeff (j : ℕ)) = cStar := by
    apply WithLp.ofLp_injective 2; ext j; dsimp only [fStar]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Fin.val_ne_of_ne hij.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  refine ⟨fStar, hfStar_mem, (tendsto_iff_norm_sub_tendsto_zero.mp hcStar).congr fun n ↦ ?_⟩
  rw [polyNorm3_sub_eq_norm_coeff, hc_eq]

private lemma eval_eq_sum_fin_four {f : ℝ[X]} (hf : f ∈ Polynomial.degreeLE ℝ 3) (x : ℝ) :
    f.eval x = ∑ j : Fin 4, f.coeff (j : ℕ) * x ^ (j : ℕ) := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv (mem_degreeLE_three_iff.mp hf)]; rfl

private lemma krylovPolyInner_self_real {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (f : ℝ[X]) :
    A.krylovPolyInner v f f = ‖aeval A.toEuclideanLin f v‖ ^ 2 := by simp

/-- Uniform spectral upper bound: for any real symmetric matrix `A`, there exists `C > 0` such that
`A.krylovPolyInner v f f ≤ C * polyNorm3 f ^ 2` for every `v` with `‖v‖ ≤ 1` and every
`f ∈ Polynomial.degreeLE ℝ 3`. -/
theorem exists_krylovPolyInner_self_le_polyNorm3_sq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) :
    ∃ C > 0, ∀ v : EuclideanSpace ℝ I, ‖v‖ ≤ 1 →
      ∀ f ∈ Polynomial.degreeLE ℝ 3, A.krylovPolyInner v f f ≤ C * polyNorm3 f ^ 2 := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  by_cases hI : Nonempty I
  · let w : ℝ → ℝ := fun μ ↦ ∑ j : Fin 4, μ ^ (2 * (j : ℕ))
    let C : ℝ := hAh.spectrumFinset.sup' hAh.spectrumFinset_nonempty w
    have hC_ge_one : 1 ≤ C := by
      obtain ⟨μ₀, hμ₀⟩ := hAh.spectrumFinset_nonempty
      have h0 : (1 : ℝ) ≤ w μ₀ := by
        simpa [w] using Finset.single_le_sum (f := fun j : Fin 4 ↦ μ₀ ^ (2 * (j : ℕ)))
          (fun j _ ↦ by rw [mul_comm, pow_mul]; exact sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
      exact h0.trans (Finset.le_sup' w hμ₀)
    refine ⟨C, zero_lt_one.trans_le hC_ge_one, fun v hv f hf ↦ ?_⟩
    rw [krylovPolyInner_self_real]
    have hsup_nonneg : 0 ≤ hAh.spectrumFinset.sup' hAh.spectrumFinset_nonempty
        (fun μ ↦ f.eval μ ^ 2) :=
      let ⟨μ₀, hμ₀⟩ := hAh.spectrumFinset_nonempty
      (sq_nonneg _).trans (Finset.le_sup' (fun μ ↦ f.eval μ ^ 2) hμ₀)
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have h1 : ‖aeval A.toEuclideanLin f v‖ ^ 2 ≤
        hAh.spectrumFinset.sup' hAh.spectrumFinset_nonempty (fun μ ↦ f.eval μ ^ 2) :=
      (hAh.norm_sq_aeval_le_sup_eval_sq_mul_norm_sq f v).trans
        (by simpa using mul_le_mul_of_nonneg_left hv_sq hsup_nonneg)
    refine h1.trans (Finset.sup'_le _ _ fun μ hμ ↦ ?_)
    rw [eval_eq_sum_fin_four hf]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j ↦ f.coeff (j : ℕ)) (fun j ↦ μ ^ (j : ℕ))
    have hpow_sq : (∑ j : Fin 4, (μ ^ (j : ℕ)) ^ 2) = w μ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    rw [← polyNorm3_sq, hpow_sq] at hcs; rw [mul_comm C]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' w hμ) (sq_nonneg _))
  · have : IsEmpty I := not_nonempty_iff.mp hI
    refine ⟨1, one_pos, fun v _ f _ ↦ ?_⟩
    rw [Subsingleton.elim v 0, krylovPolyInner_zero_vec, one_mul]; exact sq_nonneg _

end PolyNorm3

/-! ### 2. Shift identities for `krylovPolyInner` -/

section ShiftIdentities
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma aeval_mul_apply (A : Matrix I I ℝ) (p f : ℝ[X]) (v : EuclideanSpace ℝ I) :
    aeval A.toEuclideanLin f (aeval A.toEuclideanLin p v) =
      aeval A.toEuclideanLin (p * f) v := by
  rw [mul_comm p f, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-- Single-step shift identity `\eqref{eqn:ip1}` for `krylovPolyInner` along
`Matrix.restartedArnoldiSeq`. -/
theorem krylovPolyInner_restartedArnoldiSeq_succ (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) (f g : ℝ[X]) :
    A.krylovPolyInner (A.restartedArnoldiSeq s v₀ (k + 1)) f g =
      A.krylovPolyInner (A.restartedArnoldiSeq s v₀ k)
        (A.restartedArnoldiPoly s v₀ k * f) (A.restartedArnoldiPoly s v₀ k * g) /
        A.restartedArnoldiResidualSq s v₀ k := by
  rw [krylovPolyInner_def, krylovPolyInner_def, A.restartedArnoldiSeq_succ_eq_smul s v₀ k,
    map_smul, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    aeval_mul_apply, aeval_mul_apply, div_eq_inv_mul, ← mul_assoc]
  have hH_nonneg : 0 ≤ A.restartedArnoldiResidualSq s v₀ k := by
    rw [restartedArnoldiResidualSq_def]; exact sq_nonneg _
  rw [← mul_inv, Real.mul_self_sqrt hH_nonneg]

/-- Two-step shift identity `\eqref{eqn:ip2}` for `krylovPolyInner` along
`Matrix.restartedArnoldiSeq`. -/
theorem krylovPolyInner_restartedArnoldiSeq_add_two (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) (f g : ℝ[X]) :
    A.krylovPolyInner (A.restartedArnoldiSeq s v₀ (k + 2)) f g =
      A.krylovPolyInner (A.restartedArnoldiSeq s v₀ k)
        ((A.restartedArnoldiPoly s v₀ (k + 1) * A.restartedArnoldiPoly s v₀ k) * f)
        ((A.restartedArnoldiPoly s v₀ (k + 1) * A.restartedArnoldiPoly s v₀ k) * g) /
        (A.restartedArnoldiResidualSq s v₀ k * A.restartedArnoldiResidualSq s v₀ (k + 1)) := by
  rw [krylovPolyInner_restartedArnoldiSeq_succ A s v₀ (k + 1) f g,
    krylovPolyInner_restartedArnoldiSeq_succ A s v₀ k
      (A.restartedArnoldiPoly s v₀ (k + 1) * f)
      (A.restartedArnoldiPoly s v₀ (k + 1) * g), div_div]
  simp only [← mul_assoc]
  rw [mul_comm (A.restartedArnoldiPoly s v₀ k) (A.restartedArnoldiPoly s v₀ (k + 1))]

end ShiftIdentities

/-! ### 3. Uniform linear lower bound -/

section LowerBound
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma eq_of_tendsto_of_mapClusterPt {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {a b : X} (ha : Tendsto u atTop (𝓝 a)) (hb : MapClusterPt b atTop u) : b = a := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hbU, haV, hdisj⟩ := t2_separation hne
  obtain ⟨n, hnU, hnV⟩ :=
    ((mapClusterPt_iff_frequently.mp hb U (hU.mem_nhds hbU)).and_eventually
      (ha.eventually (hV.mem_nhds haV))).exists
  exact Set.disjoint_left.mp hdisj hnU hnV

private noncomputable def linPoly (α : EuclideanSpace ℝ (Fin 2)) : ℝ[X] :=
  Polynomial.C (α 0) + Polynomial.C (α 1) * Polynomial.X

private lemma linPoly_ne_zero_of_norm_eq_one {α : EuclideanSpace ℝ (Fin 2)} (hα : ‖α‖ = 1) :
    linPoly α ≠ 0 := by
  intro h0
  have hc0 : α 0 = 0 := by simpa [linPoly] using congr_arg (fun p : ℝ[X] ↦ p.coeff 0) h0
  have hc1 : α 1 = 0 := by
    simpa [linPoly, Polynomial.coeff_C] using congr_arg (fun p : ℝ[X] ↦ p.coeff 1) h0
  have hα0 : α = 0 := WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [hc0, hc1])
  rw [hα0, norm_zero] at hα; exact zero_ne_one hα

private noncomputable def linQuadForm (A : Matrix I I ℝ) (w : EuclideanSpace ℝ I)
    (α : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖α 0 • w + α 1 • A.toEuclideanLin w‖ ^ 2

private lemma linQuadForm_eq_krylovPolyInner (A : Matrix I I ℝ) (w : EuclideanSpace ℝ I)
    (α : EuclideanSpace ℝ (Fin 2)) :
    linQuadForm A w α = A.krylovPolyInner w (linPoly α) (linPoly α) := by
  rw [krylovPolyInner_self_real, linQuadForm, linPoly]; simp [Algebra.algebraMap_eq_smul_one]

private lemma linQuadForm_pos (A : Matrix I I ℝ) {w : EuclideanSpace ℝ I}
    (hw : 2 ≤ A.krylovBreakdownIdx w) {α : EuclideanSpace ℝ (Fin 2)}
    (hα : α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 < linQuadForm A w α := by
  rw [Metric.mem_sphere, dist_zero_right] at hα
  rw [linQuadForm_eq_krylovPolyInner, krylovPolyInner_self_real, sq_pos_iff, norm_ne_zero_iff]
  intro hzero
  have hmem : linPoly α ∈ Polynomial.degreeLT ℝ 2 := mem_degreeLE_one_iff.mp (Submodule.add_mem _
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by simp)))
    (Polynomial.mem_degreeLE.mpr ((Polynomial.degree_C_mul_X_le _).trans (by simp))))
  exact linPoly_ne_zero_of_norm_eq_one hα
    ((le_krylovBreakdownIdx_iff_forall_aeval_ne_zero A w 2).mp hw _ hmem hzero)

private lemma exists_pos_linQuadForm_on_sphere (A : Matrix I I ℝ) {w : EuclideanSpace ℝ I}
    (hw : 2 ≤ A.krylovBreakdownIdx w) :
    ∃ c > 0, ∀ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c ≤ linQuadForm A w α := by
  have hcont : Continuous (fun α : EuclideanSpace ℝ (Fin 2) ↦ linQuadForm A w α) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).smul continuous_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).smul continuous_const)).norm.pow 2
  obtain ⟨α₀, hα₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMinOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ hcont.continuousOn
  exact ⟨linQuadForm A w α₀, linQuadForm_pos A hw hα₀, fun α hα ↦ hmin hα⟩

private lemma exists_bad_subseq_linQuadForm {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) (r : ℕ)
    (hnot : ∀ c > 0, ∃ j : ℕ, ∃ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      linQuadForm A (A.restartedArnoldiSeq 2 v₀ (2 * j + r)) α < c) :
    ∃ (j : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin 2)), Tendsto j atTop atTop ∧
      (∀ N : ℕ, α N ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Tendsto (fun N ↦ linQuadForm A (A.restartedArnoldiSeq 2 v₀ (2 * j N + r)) (α N))
        atTop (𝓝 0) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hm : ∀ k : ℕ, ∃ m > 0, ∀ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      m ≤ linQuadForm A (A.restartedArnoldiSeq 2 v₀ (2 * k + r)) α := fun k ↦
    exists_pos_linQuadForm_on_sphere A (le_trans (by omega)
      (hAh.succ_le_krylovBreakdownIdx_restartedArnoldiSeq (by omega) hv₀_grade (2 * k + r)))
  choose m hm_pos hm_le using hm
  have hstep : ∀ N : ℕ, ∃ (k : ℕ) (α : EuclideanSpace ℝ (Fin 2)),
      α ∈ Metric.sphere 0 1 ∧ linQuadForm A (A.restartedArnoldiSeq 2 v₀ (2 * k + r)) α <
        min (1 / (N + 1 : ℝ))
          ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ m) :=
    fun N ↦ hnot _ (lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hm_pos k))
  choose j α hα_mem hlt using hstep
  have hj_gt : ∀ N : ℕ, N < j N := fun N ↦ by
    by_contra! hj_le
    exact ((hlt N).trans_le ((min_le_right _ _).trans
      (Finset.inf'_le m (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))))).not_ge
      (hm_le (j N) (α N) (hα_mem N))
  refine ⟨j, α, tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hMN ↦ (hMN.trans_lt (hj_gt N)).le⟩,
    hα_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ sq_nonneg _) (fun N ↦ ((hlt N).trans_le (min_le_left _ _)).le)⟩

open scoped Matrix.Norms.L2Operator in
private lemma linQuadForm_eq_zero_of_mapClusterPt_prod {A : Matrix I I ℝ}
    {w : ℕ → EuclideanSpace ℝ I} (hw_norm : ∀ N : ℕ, ‖w N‖ = 1)
    {α : ℕ → EuclideanSpace ℝ (Fin 2)} {vStar : EuclideanSpace ℝ I}
    {αStar : EuclideanSpace ℝ (Fin 2)}
    (hclust : MapClusterPt (vStar, αStar) atTop (fun N ↦ (w N, α N)))
    (hzero : Tendsto (fun N ↦ linQuadForm A (w N) (α N)) atTop (𝓝 0)) :
    linQuadForm A vStar αStar = 0 := by
  suffices h0 : ‖αStar 0 • vStar + αStar 1 • A.toEuclideanLin vStar‖ = 0 by
    rw [linQuadForm, h0, sq, mul_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _); rw [zero_add]
  let M : ℝ := 1 + ‖A‖ + |αStar 0| + |αStar 1| * ‖A‖
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hfreq : ∃ᶠ N in atTop, w N ∈ Metric.ball vStar δ ∧ α N ∈ Metric.ball αStar δ :=
    mapClusterPt_iff_frequently.mp hclust _ ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩)
  have hev : ∀ᶠ N in atTop, ‖α N 0 • w N + α N 1 • A.toEuclideanLin (w N)‖ < ε / 2 :=
    (by simpa [linQuadForm, Real.sqrt_sq (norm_nonneg _)] using hzero.sqrt :
      Tendsto (fun N ↦ ‖α N 0 • w N + α N 1 • A.toEuclideanLin (w N)‖) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨N, ⟨hwN, hαN⟩, hnormN⟩ := (hfreq.and_eventually hev).exists
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hwN hαN
  have hα0 : |αStar 0 - α N 0| < δ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (αStar - α N) 0).trans_lt hαN
  have hα1 : |αStar 1 - α N 1| < δ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (αStar - α N) 1).trans_lt hαN
  have hAw : ‖A.toEuclideanLin (w N)‖ ≤ ‖A‖ := by
    simpa [toEuclideanLin, toLpLin_apply, hw_norm N] using A.l2_opNorm_mulVec (w N)
  have hAv : ‖A.toEuclideanLin (vStar - w N)‖ ≤ ‖A‖ * ‖vStar - w N‖ := by
    simpa [toEuclideanLin, toLpLin_apply] using A.l2_opNorm_mulVec (vStar - w N)
  have hdiff : ‖(αStar 0 • vStar + αStar 1 • A.toEuclideanLin vStar) -
      (α N 0 • w N + α N 1 • A.toEuclideanLin (w N))‖ ≤
      |αStar 0 - α N 0| + |αStar 0| * ‖vStar - w N‖ +
        (|αStar 1 - α N 1| * ‖A.toEuclideanLin (w N)‖ +
          |αStar 1| * ‖A.toEuclideanLin (vStar - w N)‖) := by
    rw [show (αStar 0 • vStar + αStar 1 • A.toEuclideanLin vStar) -
        (α N 0 • w N + α N 1 • A.toEuclideanLin (w N)) =
        ((αStar 0 - α N 0) • w N + αStar 0 • (vStar - w N)) +
          ((αStar 1 - α N 1) • A.toEuclideanLin (w N) +
            αStar 1 • A.toEuclideanLin (vStar - w N)) by
      simp only [map_sub, smul_sub, sub_smul]; abel]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    simp only [norm_smul, hw_norm N, mul_one, Real.norm_eq_abs, le_rfl]
  have htot := (norm_le_norm_sub_add _ (α N 0 • w N + α N 1 • A.toEuclideanLin (w N))).trans
    (add_le_add hdiff hnormN.le)
  have hMδ : M * δ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hM_eq : δ + |αStar 0| * δ + (δ * ‖A‖ + |αStar 1| * (‖A‖ * δ)) = M * δ := by
    dsimp only [M]; ring
  linarith [hα0, mul_le_mul hα1.le hAw (norm_nonneg _) hδ_pos.le,
    mul_le_mul_of_nonneg_left (hAv.trans (mul_le_mul_of_nonneg_left hwN.le (norm_nonneg _)))
      (abs_nonneg (αStar 1)),
    mul_le_mul_of_nonneg_left hwN.le (abs_nonneg (αStar 0)), hMδ, hM_eq, htot]

private lemma exists_lower_bound_linQuadForm_parity {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (r : ℕ) :
    ∃ c > 0, ∀ j : ℕ, ∀ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c ≤ linQuadForm A (A.restartedArnoldiSeq 2 v₀ (2 * j + r)) α := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  by_contra! hnot
  obtain ⟨j, α, hj_tendsto, hα_mem, hquad_zero⟩ :=
    exists_bad_subseq_linQuadForm hA hv₀_grade r hnot
  have hw_norm : ∀ N : ℕ, ‖A.restartedArnoldiSeq 2 v₀ (2 * j N + r)‖ = 1 := fun N ↦
    hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (2 * j N + r)
  have htend_K : Tendsto (fun N ↦ (A.restartedArnoldiSeq 2 v₀ (2 * j N + r), α N)) atTop
      (𝓟 (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1)) := tendsto_principal.mpr
    (Eventually.of_forall fun N ↦ ⟨by rw [Metric.mem_sphere, dist_zero_right]; exact hw_norm N,
      hα_mem N⟩)
  obtain ⟨⟨vStar, αStar⟩, hvα_mem, hclust⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).prod
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).exists_mapClusterPt htend_K
  have hv_clust : MapClusterPt vStar atTop (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + r)) :=
    (Filter.mapClusterPt_comp_of_continuousAt hclust continuous_fst.continuousAt).of_comp
      hj_tendsto
  obtain ⟨H, -, hH, -⟩ :=
    hAh.exists_tendsto_restartedArnoldiResidualSq (by omega : 1 ≤ 2) hv₀_norm hv₀_grade
  have hvStar_grade :=
    (hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade r hv_clust hH).2.1
  exact (linQuadForm_pos A (by omega) hvα_mem.2).ne'
    (linQuadForm_eq_zero_of_mapClusterPt_prod hw_norm hclust hquad_zero)

/-- Uniform linear lower bound `\eqref{eq:linear-lower-bound}`: there exists `c > 0` such that
`c * polyNorm3 f ^ 2 ≤ A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) f f` for all `k` and all
polynomials `f ∈ Polynomial.degreeLE ℝ 1`. -/
theorem exists_lower_bound_krylovPolyInner_degreeLE_one {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    ∃ c > 0, ∀ k : ℕ, ∀ f ∈ Polynomial.degreeLE ℝ 1,
      c * polyNorm3 f ^ 2 ≤ A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) f f := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_lower_bound_linQuadForm_parity hA hv₀_norm hv₀_grade 0
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_lower_bound_linQuadForm_parity hA hv₀_norm hv₀_grade 1
  refine ⟨min c₀ c₁, lt_min hc₀_pos hc₁_pos, fun k f hf ↦ ?_⟩
  by_cases hf0 : f = 0
  · subst hf0; simp
  · let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f.coeff 0, f.coeff 1]
    have hβ_sq : ‖β‖ ^ 2 = polyNorm3 f ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, polyNorm3_sq, Fin.sum_univ_two, Fin.sum_univ_four]
      have h2 : f.coeff 2 = 0 := coeff_eq_zero_of_degreeLE (n := 1) (by simpa using hf) (by omega)
      have h3 : f.coeff 3 = 0 := coeff_eq_zero_of_degreeLE (n := 1) (by simpa using hf) (by omega)
      simp [β, Real.norm_eq_abs, h2, h3]
    have hpoly_pos : 0 < polyNorm3 f := lt_of_le_of_ne (polyNorm3_nonneg f) (Ne.symm
      ((polyNorm3_eq_zero_iff (Polynomial.degreeLE_mono (by norm_num) hf)).not.mpr hf0))
    have hβ_pos : 0 < ‖β‖ := by
      rw [← Real.sqrt_sq (norm_nonneg β), hβ_sq, Real.sqrt_sq (polyNorm3_nonneg f)]; exact hpoly_pos
    let α : EuclideanSpace ℝ (Fin 2) := ‖β‖⁻¹ • β
    have hα_sphere : α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hβ_pos.ne']
    have hf_repr : f = ‖β‖ • linPoly α := by
      ext m
      rcases m with _ | _ | m
      · simp [linPoly, α, β, mul_inv_cancel_left₀ hβ_pos.ne']
      · simp [linPoly, α, β, mul_inv_cancel_left₀ hβ_pos.ne']
      · rw [coeff_eq_zero_of_degreeLE (n := 1) (by simpa using hf) (by omega)]; simp [linPoly]
    have hquad_le : min c₀ c₁ ≤ linQuadForm A (A.restartedArnoldiSeq 2 v₀ k) α := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul]; exact (min_le_left c₀ c₁).trans (by simpa using hc₀ m α hα_sphere)
      · exact (min_le_right c₀ c₁).trans (hc₁ m α hα_sphere)
    rw [linQuadForm_eq_krylovPolyInner] at hquad_le
    calc
      min c₀ c₁ * polyNorm3 f ^ 2 = ‖β‖ ^ 2 * min c₀ c₁ := by rw [← hβ_sq, mul_comm]
      _ ≤ ‖β‖ ^ 2 * A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (linPoly α) (linPoly α) :=
        mul_le_mul_of_nonneg_left hquad_le (sq_nonneg _)
      _ = A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) f f := by
        conv_rhs => rw [hf_repr]
        rw [krylovPolyInner_smul_left, krylovPolyInner_smul_right, star_trivial]; ring

end LowerBound

/-! ### 4. Difference equations and orthogonality -/

section DifferenceEquations
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma monic_sub_mem_degreeLT {p q : ℝ[X]} {s : ℕ}
    (hp : p.Monic) (hp_deg : p.natDegree = s) (hq : q.Monic) (hq_deg : q.natDegree = s) :
    p - q ∈ Polynomial.degreeLT ℝ s := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : p - q = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0]
    refine Nat.cast_lt.mpr (Nat.lt_of_le_of_ne ?_ ?_)
    · refine Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_sub_le p q).trans ?_)
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hp_deg,
        Polynomial.degree_eq_natDegree hq.ne_zero, hq_deg]; exact max_le le_rfl le_rfl
    · intro heq
      have hps : p.coeff s = 1 := by rw [← hp_deg]; exact hp.leadingCoeff
      have hqs : q.coeff s = 1 := by rw [← hq_deg]; exact hq.leadingCoeff
      have hlead := Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hps, hqs, sub_self] at hlead
      exact hlead rfl

/-- Inner-product identity `\eqref{eqn:qk-1}`:
$\langle q_k, 1 \rangle_k = H_k$ where $q_k = p_{k+1} p_k$. -/
theorem krylovPolyInner_q_one_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k) 1 =
      A.restartedArnoldiResidualSq 2 v₀ k := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [mul_comm (A.restartedArnoldiPoly 2 v₀ (k + 1)), hAh.krylovPolyInner_mul_one]
  have hdiff_mem : A.restartedArnoldiPoly 2 v₀ (k + 1) - A.restartedArnoldiPoly 2 v₀ k ∈
      Polynomial.degreeLT ℝ 2 := by
    simp only [restartedArnoldiPoly_def]
    exact monic_sub_mem_degreeLT (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _)
      (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _)
  have horth := A.arnoldiPoly_orthog_degreeLT 2 (A.restartedArnoldiSeq 2 v₀ k) hdiff_mem
  rw [← restartedArnoldiPoly_def, sub_eq_add_neg, krylovPolyInner_add_right,
    krylovPolyInner_neg_right, ← sub_eq_add_neg, sub_eq_zero] at horth
  rw [horth, A.restartedArnoldiResidualSq_eq_krylovPolyInner 2 v₀ k]

/-- Energy identity `\eqref{eq:energy}`:
$\langle r_k, r_k \rangle_k = H_k (H_{k+1} - H_k)$ where $r_k = q_k - H_k$. -/
theorem krylovPolyInner_residualPoly_self_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) :
    let p := A.restartedArnoldiPoly 2 v₀
    let H := A.restartedArnoldiResidualSq 2 v₀
    let r := p (k + 1) * p k - Polynomial.C (H k)
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) r r = H k * (H (k + 1) - H k) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hHk_pos := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
  have hHk1_pos := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade (k + 1)
  have hqq : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k) =
      A.restartedArnoldiResidualSq 2 v₀ k * A.restartedArnoldiResidualSq 2 v₀ (k + 1) := by
    have hshift := krylovPolyInner_restartedArnoldiSeq_add_two A 2 v₀ k 1 1
    have hvk2 : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ (k + 2)) 1 1 = 1 := by
      rw [krylovPolyInner_self_real, map_one, one_apply_eq_self,
        hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (k + 2), one_pow]
    rw [hvk2, mul_one] at hshift
    exact ((eq_div_iff (mul_pos hHk_pos hHk1_pos).ne').mp hshift).symm.trans (one_mul _)
  have h11 : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) 1 1 = 1 := by
    rw [krylovPolyInner_self_real, map_one, one_apply_eq_self,
      hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k, one_pow]
  have hq1 := krylovPolyInner_q_one_eq hA v₀ k
  have h1q : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) 1
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k) =
      A.restartedArnoldiResidualSq 2 v₀ k := by rw [hAh.krylovPolyInner_symm, hq1]
  have hC : Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k) =
      A.restartedArnoldiResidualSq 2 v₀ k • (1 : ℝ[X]) := by
    rw [Algebra.smul_def, mul_one]; rfl
  dsimp only
  simp only [sub_eq_add_neg, krylovPolyInner_add_left, krylovPolyInner_add_right,
    krylovPolyInner_neg_left, krylovPolyInner_neg_right, hC, krylovPolyInner_smul_left,
    krylovPolyInner_smul_right, star_trivial, hqq, hq1, h1q, h11]
  ring

/-- Double-step orthogonality `\eqref{eq:double-orthogonality}`:
$\langle p_k f, r_k \rangle_k = 0$ for every $f \in \mathbb{R}[X]_{\le 1}$. -/
theorem krylovPolyInner_mul_residualPoly_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) {f : ℝ[X]} (hf : f ∈ Polynomial.degreeLE ℝ 1) :
    let p := A.restartedArnoldiPoly 2 v₀
    let H := A.restartedArnoldiResidualSq 2 v₀
    let r := p (k + 1) * p k - Polynomial.C (H k)
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (p k * f) r = 0 := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hlt : f ∈ Polynomial.degreeLT ℝ 2 := mem_degreeLE_one_iff.mp hf
  have hpf_C : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k * f)
      (Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)) = 0 := by
    rw [show Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k) =
          A.restartedArnoldiResidualSq 2 v₀ k • (1 : ℝ[X]) from by
          rw [Algebra.smul_def, mul_one]; rfl,
      krylovPolyInner_smul_right, hAh.krylovPolyInner_mul_one, restartedArnoldiPoly_def,
      A.arnoldiPoly_orthog_degreeLT 2 _ hlt, mul_zero]
  have hpf_q : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k * f)
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k) = 0 := by
    by_cases hHk0 : A.restartedArnoldiResidualSq 2 v₀ k = 0
    · have hsq := A.restartedArnoldiResidualSq_eq_krylovPolyInner 2 v₀ k
      rw [krylovPolyInner_self_real] at hsq
      have hae0 : aeval A.toEuclideanLin (A.restartedArnoldiPoly 2 v₀ k)
          (A.restartedArnoldiSeq 2 v₀ k) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq.symm.trans hHk0))
      rw [krylovPolyInner_def, ← aeval_mul_apply, hae0, map_zero, inner_zero_left]
    · have hshift := krylovPolyInner_restartedArnoldiSeq_succ A 2 v₀ k f
        (A.restartedArnoldiPoly 2 v₀ (k + 1))
      have horth : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ (k + 1)) f
          (A.restartedArnoldiPoly 2 v₀ (k + 1)) = 0 := by
        rw [hAh.krylovPolyInner_symm, restartedArnoldiPoly_def]
        exact A.arnoldiPoly_orthog_degreeLT 2 _ hlt
      rw [horth, eq_comm, div_eq_zero_iff] at hshift
      rw [mul_comm (A.restartedArnoldiPoly 2 v₀ (k + 1))]
      exact hshift.resolve_right hHk0
  dsimp only
  rw [sub_eq_add_neg, krylovPolyInner_add_right, krylovPolyInner_neg_right, hpf_q, hpf_C,
    neg_zero, add_zero]

/-- Factor-difference identity `\eqref{eq:factor-difference}`:
$\langle p_{k+2} - p_k, f \rangle_{k+2} = -\langle p_k f, r_k^2 \rangle_k / (H_k H_{k+1})$
for every $f \in \mathbb{R}[X]_{\le 1}$. -/
theorem krylovPolyInner_polyDiff_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) {f : ℝ[X]} (hf : f ∈ Polynomial.degreeLE ℝ 1) :
    let v := A.restartedArnoldiSeq 2 v₀
    let p := A.restartedArnoldiPoly 2 v₀
    let H := A.restartedArnoldiResidualSq 2 v₀
    let r := p (k + 1) * p k - Polynomial.C (H k)
    A.krylovPolyInner (v (k + 2)) (p (k + 2) - p k) f =
      -A.krylovPolyInner (v k) (p k * f) (r ^ 2) / (H k * H (k + 1)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hlt : f ∈ Polynomial.degreeLT ℝ 2 := mem_degreeLE_one_iff.mp hf
  have hp2_orth : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ (k + 2))
      (A.restartedArnoldiPoly 2 v₀ (k + 2)) f = 0 := by
    rw [restartedArnoldiPoly_def]; exact A.arnoldiPoly_orthog_degreeLT 2 _ hlt
  have hdiff : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ (k + 2))
      (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) f =
      -A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ (k + 2))
        (A.restartedArnoldiPoly 2 v₀ k) f := by
    rw [sub_eq_add_neg, krylovPolyInner_add_left, krylovPolyInner_neg_left, hp2_orth, zero_add]
  have hshift := krylovPolyInner_restartedArnoldiSeq_add_two A 2 v₀ k
    (A.restartedArnoldiPoly 2 v₀ k) f
  let q := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
  let r := q - Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)
  have htransfer : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (q * A.restartedArnoldiPoly 2 v₀ k) (q * f) =
      A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
        (A.restartedArnoldiPoly 2 v₀ k * f) (q ^ 2) := by
    rw [mul_comm q, hAh.krylovPolyInner_mul_left,
      show q * (q * f) = f * q ^ 2 by ring, hAh.krylovPolyInner_mul_right]
  have hq_sq : q ^ 2 = r ^ 2 + (2 * A.restartedArnoldiResidualSq 2 v₀ k) • r +
      (A.restartedArnoldiResidualSq 2 v₀ k ^ 2) • (1 : ℝ[X]) := by
    have hC1 : Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k) =
        A.restartedArnoldiResidualSq 2 v₀ k • (1 : ℝ[X]) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [show q = r + Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k) by simp [r], hC1,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_pow, map_ofNat, mul_one]; ring
  have hpf_1 : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k * f) 1 = 0 := by
    rw [hAh.krylovPolyInner_mul_one, restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 _ hlt
  have hnum : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k * f) (q ^ 2) =
      A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
        (A.restartedArnoldiPoly 2 v₀ k * f) (r ^ 2) := by
    rw [hq_sq, krylovPolyInner_add_right, krylovPolyInner_add_right, krylovPolyInner_smul_right,
      krylovPolyInner_smul_right, krylovPolyInner_mul_residualPoly_eq_zero hA v₀ k hf, hpf_1,
      mul_zero, mul_zero, add_zero, add_zero]
  dsimp only; rw [hdiff, hshift, htransfer, hnum, neg_div]

end DifferenceEquations

/-! ### 5. Lemma 2.1, polynomial limits, and cluster-point identities -/

section PolynomialLimits
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma restartedArnoldiPoly_mem_degreeLE_two (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) : A.restartedArnoldiPoly 2 v₀ k ∈ Polynomial.degreeLE ℝ 2 := by
  rw [restartedArnoldiPoly_def, Polynomial.mem_degreeLE,
    Polynomial.degree_eq_natDegree (A.arnoldiPoly_monic 2 _).ne_zero, A.arnoldiPoly_natDegree]
  rfl

private lemma restartedArnoldiPoly_mem_degreeLE_three (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) : A.restartedArnoldiPoly 2 v₀ k ∈ Polynomial.degreeLE ℝ 3 :=
  Polynomial.degreeLE_mono (by norm_num) (restartedArnoldiPoly_mem_degreeLE_two A v₀ k)

private lemma polyNorm3_mul_le_of_degreeLE_two_one {f g : ℝ[X]}
    (hf : f ∈ Polynomial.degreeLE ℝ 2) (hg : g ∈ Polynomial.degreeLE ℝ 1) :
    polyNorm3 (f * g) ≤ 2 * polyNorm3 f * polyNorm3 g := by
  have hf3 : f.coeff 3 = 0 := coeff_eq_zero_of_degreeLE (n := 2) (by simpa using hf) (by omega)
  have hg2 : g.coeff 2 = 0 := coeff_eq_zero_of_degreeLE (n := 1) (by simpa using hg) (by omega)
  have hg3 : g.coeff 3 = 0 := coeff_eq_zero_of_degreeLE (n := 1) (by simpa using hg) (by omega)
  have hsq : polyNorm3 (f * g) ^ 2 ≤ (2 * polyNorm3 f * polyNorm3 g) ^ 2 := by
    rw [mul_pow, mul_pow, polyNorm3_sq, polyNorm3_sq, polyNorm3_sq]
    simp_rw [Fin.sum_univ_four]
    change ((f * g).coeff 0 ^ 2 + (f * g).coeff 1 ^ 2 + (f * g).coeff 2 ^ 2 +
        (f * g).coeff 3 ^ 2) ≤
      2 ^ 2 * (f.coeff 0 ^ 2 + f.coeff 1 ^ 2 + f.coeff 2 ^ 2 + f.coeff 3 ^ 2) *
        (g.coeff 0 ^ 2 + g.coeff 1 ^ 2 + g.coeff 2 ^ 2 + g.coeff 3 ^ 2)
    simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
      hf3, hg2, hg3, mul_zero, zero_mul, add_zero]
    set a₀ := f.coeff 0; set a₁ := f.coeff 1; set a₂ := f.coeff 2
    set b₀ := g.coeff 0; set b₁ := g.coeff 1
    nlinarith [sq_nonneg (a₀ * b₁ - a₁ * b₀), sq_nonneg (a₁ * b₁ - a₂ * b₀),
      sq_nonneg (a₀ * b₀), sq_nonneg (a₂ * b₁)]
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (mul_nonneg (by norm_num) (polyNorm3_nonneg f)) (polyNorm3_nonneg g))).2

private lemma exists_uniform_bound_polyNorm3_restartedArnoldiPoly {A : Matrix I I ℝ}
    (hA : A.IsSymm) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    ∃ C > 0, ∀ k : ℕ, polyNorm3 (A.restartedArnoldiPoly 2 v₀ k) ≤ C := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨c_low, hc_low_pos, hlow⟩ :=
    exists_lower_bound_krylovPolyInner_degreeLE_one hA hv₀_norm hv₀_grade
  obtain ⟨C_up, _, hup⟩ := exists_krylovPolyInner_self_le_polyNorm3_sq hA
  refine ⟨1 + Real.sqrt (C_up / c_low), by positivity, fun k ↦ ?_⟩
  let f : ℝ[X] := A.restartedArnoldiPoly 2 v₀ k - Polynomial.X ^ 2
  have hf_mem : f ∈ Polynomial.degreeLE ℝ 1 := by
    dsimp only [f]; rw [mem_degreeLE_one_iff, restartedArnoldiPoly_def]
    exact monic_sub_mem_degreeLT (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _)
      (Polynomial.monic_X_pow 2) (Polynomial.natDegree_X_pow 2)
  have hX2_mem : (Polynomial.X ^ 2 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3 :=
    Polynomial.mem_degreeLE.mpr (by rw [Polynomial.degree_X_pow]; norm_num)
  have hX2_norm : polyNorm3 (Polynomial.X ^ 2) = 1 := by
    rw [← Real.sqrt_sq (polyNorm3_nonneg _), polyNorm3_sq, Fin.sum_univ_four]; simp
  have horth : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k) f = 0 := by
    rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 _ (mem_degreeLE_one_iff.mp hf_mem)
  let u := aeval A.toEuclideanLin (Polynomial.X ^ 2 : ℝ[X]) (A.restartedArnoldiSeq 2 v₀ k)
  let w := aeval A.toEuclideanLin f (A.restartedArnoldiSeq 2 v₀ k)
  have hcs : ‖w‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
    rw [← krylovPolyInner_self_real]
    nth_rw 1 [show f = A.restartedArnoldiPoly 2 v₀ k - Polynomial.X ^ 2 from rfl]
    rw [sub_eq_add_neg, krylovPolyInner_add_left, krylovPolyInner_neg_left, horth, zero_add,
      krylovPolyInner_def]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm u w)
  have hle_norm : ‖w‖ ≤ ‖u‖ := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact norm_nonneg u
    · exact le_of_mul_le_mul_right (by nlinarith : ‖w‖ * ‖w‖ ≤ ‖u‖ * ‖w‖)
        (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
  have hinner_le_X2 : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) f f ≤
      A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 2) (Polynomial.X ^ 2) := by
    rw [krylovPolyInner_self_real, krylovPolyInner_self_real]
    exact sq_le_sq.mpr (by simpa [u, w, abs_of_nonneg (norm_nonneg _)] using hle_norm)
  have hX2_le : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (Polynomial.X ^ 2) (Polynomial.X ^ 2) ≤ C_up := by
    have hvk := (hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k).le
    simpa [hX2_norm] using hup _ hvk (Polynomial.X ^ 2) hX2_mem
  have hf_le : polyNorm3 f ≤ Real.sqrt (C_up / c_low) := by
    rw [← Real.sqrt_sq (polyNorm3_nonneg f)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hc_low_pos).mpr
      ((hlow k f hf_mem).trans (hinner_le_X2.trans hX2_le)))
  rw [show A.restartedArnoldiPoly 2 v₀ k = Polynomial.X ^ 2 + f from by simp [f]]
  linarith [polyNorm3_add_le (Polynomial.X ^ 2) f, hX2_norm, hf_le]

private lemma exists_variation_bound_restartedArnoldiPoly {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    ∃ C > 0, ∀ k : ℕ,
      polyNorm3 (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) ≤
        C * (A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
          A.restartedArnoldiResidualSq 2 v₀ k) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hI : Nonempty I := by
    by_contra hnot; have : IsEmpty I := not_nonempty_iff.mp hnot
    rw [Subsingleton.elim v₀ 0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  obtain ⟨c_low, hc_low_pos, hlow⟩ :=
    exists_lower_bound_krylovPolyInner_degreeLE_one hA hv₀_norm hv₀_grade
  obtain ⟨C_p, hC_p_pos, hC_p⟩ :=
    exists_uniform_bound_polyNorm3_restartedArnoldiPoly hA hv₀_norm hv₀_grade
  let w : ℝ → ℝ := fun μ ↦ ∑ j : Fin 4, |μ| ^ (j : ℕ)
  let R_spec : ℝ := hAh.spectrumFinset.sup' hAh.spectrumFinset_nonempty w
  have hR_ge_one : 1 ≤ R_spec := by
    obtain ⟨μ₀, hμ₀⟩ := hAh.spectrumFinset_nonempty
    have h0 : (1 : ℝ) ≤ w μ₀ := by
      simpa [w] using Finset.single_le_sum (f := fun j : Fin 4 ↦ |μ₀| ^ (j : ℕ))
        (fun j _ ↦ pow_nonneg (abs_nonneg μ₀) _) (Finset.mem_univ (0 : Fin 4))
    exact h0.trans (Finset.le_sup' w hμ₀)
  let H := A.restartedArnoldiResidualSq 2 v₀
  let v := A.restartedArnoldiSeq 2 v₀
  let p := A.restartedArnoldiPoly 2 v₀
  have hH0_pos : 0 < H 0 := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade 0
  let C : ℝ := R_spec ^ 2 * C_p / (c_low * H 0)
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  let D := p (k + 2) - p k
  let r := p (k + 1) * p k - Polynomial.C (H k)
  have hD_mem : D ∈ Polynomial.degreeLE ℝ 1 := by
    rw [mem_degreeLE_one_iff]; simp only [D, p, restartedArnoldiPoly_def]
    exact monic_sub_mem_degreeLT (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _)
      (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _)
  have hH_le_succ : H k ≤ H (k + 1) :=
    hAh.restartedArnoldiResidualSq_le_succ (by omega) hv₀_norm hv₀_grade k
  by_cases hD0 : polyNorm3 D = 0
  · change polyNorm3 D ≤ C * (H (k + 1) - H k)
    rw [hD0]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hH_le_succ)
  · have hD_pos : 0 < polyNorm3 D := lt_of_le_of_ne (polyNorm3_nonneg D) (Ne.symm hD0)
    have heval_bound : ∀ g ∈ Polynomial.degreeLE ℝ 3, ∀ μ ∈ hAh.spectrumFinset,
        |g.eval μ| ≤ R_spec * polyNorm3 g := fun g hg μ hμ ↦ by
      rw [eval_eq_sum_fin_four hg]
      calc
        |∑ j : Fin 4, g.coeff (j : ℕ) * μ ^ (j : ℕ)|
            ≤ ∑ j : Fin 4, |g.coeff (j : ℕ)| * |μ| ^ (j : ℕ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow])
        _ ≤ ∑ j : Fin 4, polyNorm3 g * |μ| ^ (j : ℕ) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_coeff_le_polyNorm3 j.isLt) (pow_nonneg (abs_nonneg _) _)
        _ ≤ R_spec * polyNorm3 g := by
          rw [← Finset.mul_sum, mul_comm]
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' w hμ) (polyNorm3_nonneg g)
    have hD3 : D ∈ Polynomial.degreeLE ℝ 3 := Polynomial.degreeLE_mono (by norm_num) hD_mem
    have hsum_r : ∑ μ ∈ hAh.spectrumFinset, r.eval μ ^ 2 * ‖hAh.eigenProjection μ (v k)‖ ^ 2 =
        H k * (H (k + 1) - H k) := by
      rw [← hAh.norm_sq_aeval_toEuclideanLin_eq_sum r (v k), ← krylovPolyInner_self_real]
      exact krylovPolyInner_residualPoly_self_eq hA hv₀_norm hv₀_grade k
    have hnum_bound : |A.krylovPolyInner (v k) (p k * D) (r ^ 2)| ≤
        R_spec ^ 2 * C_p * polyNorm3 D * (H k * (H (k + 1) - H k)) := by
      rw [krylovPolyInner_def, hAh.inner_aeval_toEuclideanLin_eq_sum]
      calc
        |∑ μ ∈ hAh.spectrumFinset, (p k * D).eval μ * (r ^ 2).eval μ *
            ‖hAh.eigenProjection μ (v k)‖ ^ 2|
            ≤ ∑ μ ∈ hAh.spectrumFinset, |(p k).eval μ| * |D.eval μ| *
                (r.eval μ ^ 2 * ‖hAh.eigenProjection μ (v k)‖ ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun μ _ ↦ ?_)
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, abs_mul,
            abs_of_nonneg (sq_nonneg (r.eval μ)),
            abs_of_nonneg (sq_nonneg ‖hAh.eigenProjection μ (v k)‖)]; ring
        _ ≤ ∑ μ ∈ hAh.spectrumFinset, (R_spec ^ 2 * C_p * polyNorm3 D) *
            (r.eval μ ^ 2 * ‖hAh.eigenProjection μ (v k)‖ ^ 2) := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          have hp_eval := (heval_bound (p k) (restartedArnoldiPoly_mem_degreeLE_three A v₀ k)
            μ hμ).trans (mul_le_mul_of_nonneg_left (hC_p k) (by positivity))
          rw [show R_spec ^ 2 * C_p * polyNorm3 D = (R_spec * C_p) * (R_spec * polyNorm3 D)
            by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hp_eval (heval_bound D hD3 μ hμ) (abs_nonneg _) (by positivity))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = R_spec ^ 2 * C_p * polyNorm3 D * (H k * (H (k + 1) - H k)) := by
          rw [← Finset.mul_sum, hsum_r]
    have hHk_pos : 0 < H k := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
    have hHk1_pos : 0 < H (k + 1) :=
      hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade (k + 1)
    have hH0_le : H 0 ≤ H (k + 1) :=
      hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade (Nat.zero_le (k + 1))
    have hdiv_le : A.krylovPolyInner (v (k + 2)) D D ≤
        R_spec ^ 2 * C_p * polyNorm3 D * (H (k + 1) - H k) / H 0 := by
      calc
        A.krylovPolyInner (v (k + 2)) D D
            = -A.krylovPolyInner (v k) (p k * D) (r ^ 2) / (H k * H (k + 1)) :=
          krylovPolyInner_polyDiff_eq hA v₀ k hD_mem
        _ ≤ |A.krylovPolyInner (v k) (p k * D) (r ^ 2)| / (H k * H (k + 1)) :=
          div_le_div_of_nonneg_right (neg_le_abs _) (mul_pos hHk_pos hHk1_pos).le
        _ ≤ (R_spec ^ 2 * C_p * polyNorm3 D * (H k * (H (k + 1) - H k))) / (H k * H (k + 1)) :=
          div_le_div_of_nonneg_right hnum_bound (mul_pos hHk_pos hHk1_pos).le
        _ = R_spec ^ 2 * C_p * polyNorm3 D * (H (k + 1) - H k) / H (k + 1) := by
          field_simp [hHk_pos.ne', hHk1_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (by positivity) hD_pos.le) (sub_nonneg.mpr hH_le_succ))
          hH0_pos hH0_le
    have hmul : c_low * polyNorm3 D ≤ R_spec ^ 2 * C_p * (H (k + 1) - H k) / H 0 := by
      refine le_of_mul_le_mul_right ?_ hD_pos
      calc
        c_low * polyNorm3 D * polyNorm3 D = c_low * polyNorm3 D ^ 2 := by ring
        _ ≤ R_spec ^ 2 * C_p * polyNorm3 D * (H (k + 1) - H k) / H 0 :=
          (hlow (k + 2) D hD_mem).trans hdiv_le
        _ = R_spec ^ 2 * C_p * (H (k + 1) - H k) / H 0 * polyNorm3 D := by ring
    change polyNorm3 D ≤ C * (H (k + 1) - H k)
    rw [show C * (H (k + 1) - H k) =
      (R_spec ^ 2 * C_p * (H (k + 1) - H k) / H 0) / c_low by dsimp only [C]; ring]
    exact (le_div_iff₀' hc_low_pos).mpr hmul

private lemma exists_parity_poly_limit {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {C_var : ℝ} (hC_var_pos : 0 < C_var)
    (hC_var : ∀ k : ℕ,
      polyNorm3 (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) ≤
        C_var * (A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
          A.restartedArnoldiResidualSq 2 v₀ k))
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H)) (r : ℕ) :
    ∃ pStar : ℝ[X], pStar.Monic ∧ pStar.natDegree = 2 ∧
      Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + r) - pStar)) atTop
        (𝓝 0) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let H_seq := A.restartedArnoldiResidualSq 2 v₀
  have hH_mono := hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade
  have hH_le : ∀ k : ℕ, H_seq k ≤ H := fun k ↦
    ge_of_tendsto hH (eventually_atTop.mpr ⟨k, fun m hm ↦ hH_mono hm⟩)
  let f : ℕ → ℝ[X] := fun k ↦ A.restartedArnoldiPoly 2 v₀ (2 * k + r)
  have hsumm : Summable (fun k ↦ polyNorm3 (f (k + 1) - f k)) := by
    refine summable_of_sum_range_le (fun _ ↦ polyNorm3_nonneg _)
      (c := C_var * (H - H_seq r)) fun N ↦ ?_
    calc
      ∑ k ∈ Finset.range N, polyNorm3 (f (k + 1) - f k)
          ≤ ∑ k ∈ Finset.range N, C_var * (H_seq (2 * (k + 1) + r) - H_seq (2 * k + r)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show f (k + 1) - f k = A.restartedArnoldiPoly 2 v₀ ((2 * k + r) + 2) -
          A.restartedArnoldiPoly 2 v₀ (2 * k + r) by simp [f, show 2 * (k + 1) + r =
            (2 * k + r) + 2 by ring]]
        exact (hC_var (2 * k + r)).trans (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (hH_mono (by omega)) _) hC_var_pos.le)
      _ = C_var * (H_seq (2 * N + r) - H_seq r) := by
        rw [← Finset.mul_sum]; congr 1
        simpa only [Nat.mul_zero, Nat.zero_add] using
          Finset.sum_range_sub (fun k ↦ H_seq (2 * k + r)) N
      _ ≤ C_var * (H - H_seq r) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hH_le _) _) hC_var_pos.le
  obtain ⟨pStar, hpStar_mem, hpStar_lim⟩ := exists_limit_of_summable_polyNorm3_sub hsumm
  have hcoeff_lim : ∀ j : ℕ, j < 4 →
      Tendsto (fun k ↦ (f k).coeff j) atTop (𝓝 (pStar.coeff j)) := fun j hj ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpStar_lim)
    rw [Real.norm_eq_abs, ← Polynomial.coeff_sub]; exact abs_coeff_le_polyNorm3 hj
  have hpStar_c2 : pStar.coeff 2 = 1 := by
    have hconst : (fun k ↦ (f k).coeff 2) = fun _ ↦ (1 : ℝ) := by
      ext k
      have hm := (A.arnoldiPoly_monic 2 (A.restartedArnoldiSeq 2 v₀ (2 * k + r))).leadingCoeff
      rw [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree] at hm
      simpa [f, restartedArnoldiPoly_def] using hm
    have hlim := hcoeff_lim 2 (by omega); rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hpStar_c3 : pStar.coeff 3 = 0 := by
    have hconst : (fun k ↦ (f k).coeff 3) = fun _ ↦ (0 : ℝ) := by
      ext k; exact coeff_eq_zero_of_degreeLE (n := 2)
        (by simpa using restartedArnoldiPoly_mem_degreeLE_two A v₀ (2 * k + r)) (by omega)
    have hlim := hcoeff_lim 3 (by omega); rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hpStar_deg : pStar.natDegree = 2 := by
    refine le_antisymm (Polynomial.natDegree_le_of_degree_le ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hpStar_c2]; exact one_ne_zero))
    rw [Polynomial.degree_le_iff_coeff_zero]; intro m hm
    have h2m : 2 < m := by exact_mod_cast hm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2m) with hm3 | hm3
    · rw [← hm3, hpStar_c3]
    · exact coeff_eq_zero_of_degreeLE (n := 3) (by simpa using hpStar_mem) hm3
  exact ⟨pStar, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hpStar_deg, hpStar_c2],
    hpStar_deg, hpStar_lim⟩

private lemma tendsto_polyNorm3_mul_sub {f g : ℕ → ℝ[X]} {fStar gStar : ℝ[X]} {C_p : ℝ}
    (hf_mem : ∀ k : ℕ, f k ∈ Polynomial.degreeLE ℝ 2) (hf_bound : ∀ k : ℕ, polyNorm3 (f k) ≤ C_p)
    (hgStar_monic : gStar.Monic) (hgStar_deg : gStar.natDegree = 2)
    (hf_sub : ∀ k : ℕ, f k - fStar ∈ Polynomial.degreeLE ℝ 1)
    (hg_sub : ∀ k : ℕ, g k - gStar ∈ Polynomial.degreeLE ℝ 1)
    (hf_lim : Tendsto (fun k ↦ polyNorm3 (f k - fStar)) atTop (𝓝 0))
    (hg_lim : Tendsto (fun k ↦ polyNorm3 (g k - gStar)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ polyNorm3 (f k * g k - fStar * gStar)) atTop (𝓝 0) := by
  have hgStar_mem2 : gStar ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_eq_natDegree hgStar_monic.ne_zero, hgStar_deg]
    rfl
  have hsum_lim : Tendsto (fun k ↦ 2 * C_p * polyNorm3 (g k - gStar) +
      2 * polyNorm3 gStar * polyNorm3 (f k - fStar)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2 * C_p)).mul hg_lim).add
      ((tendsto_const_nhds (x := 2 * polyNorm3 gStar)).mul hf_lim)
  refine squeeze_zero (fun _ ↦ polyNorm3_nonneg _) (fun k ↦ ?_) hsum_lim
  rw [show f k * g k - fStar * gStar = f k * (g k - gStar) + (f k - fStar) * gStar by ring]
  refine (polyNorm3_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (polyNorm3_mul_le_of_degreeLE_two_one (hf_mem k) (hg_sub k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf_bound k) (by norm_num))
        (polyNorm3_nonneg _))
  · rw [mul_comm _ gStar]
    exact polyNorm3_mul_le_of_degreeLE_two_one hgStar_mem2 (hf_sub k)

private lemma polyNorm3_q_tail_bound {q : ℕ → ℝ[X]} {H_seq : ℕ → ℝ} {C_q H : ℝ} {QStar : ℝ[X]}
    (hq_step : ∀ k : ℕ, polyNorm3 (q (k + 1) - q k) ≤ C_q * (H_seq (k + 1) - H_seq k))
    (hH_lim : Tendsto H_seq atTop (𝓝 H))
    (hq_lim : Tendsto (fun k ↦ polyNorm3 (q k - QStar)) atTop (𝓝 0)) (k : ℕ) :
    polyNorm3 (q k - QStar) ≤ C_q * (H - H_seq k) := by
  have hdiff_le : ∀ N : ℕ, k ≤ N → polyNorm3 (q k - q N) ≤ C_q * (H_seq N - H_seq k) := by
    intro N hkN
    induction N, hkN using Nat.le_induction with
    | base => simp
    | succ N _ ih =>
      rw [show q k - q (N + 1) = (q k - q N) + -(q (N + 1) - q N) by ring]
      refine (polyNorm3_add_le _ _).trans ?_; rw [polyNorm3_neg]; linarith [ih, hq_step N]
  have hN_bound : ∀ N : ℕ, k ≤ N →
      polyNorm3 (q k - QStar) ≤ C_q * (H_seq N - H_seq k) + polyNorm3 (q N - QStar) := fun N hkN ↦
    by rw [show q k - QStar = (q k - q N) + (q N - QStar) by ring]
       exact (polyNorm3_add_le _ _).trans (add_le_add (hdiff_le N hkN) le_rfl)
  have hlim : Tendsto (fun N ↦ C_q * (H_seq N - H_seq k) + polyNorm3 (q N - QStar))
      atTop (𝓝 (C_q * (H - H_seq k) + 0)) :=
    ((tendsto_const_nhds (x := C_q)).mul (hH_lim.sub (tendsto_const_nhds (x := H_seq k)))).add
      hq_lim
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨k, hN_bound⟩)

/-- Lemma 2.1 (`\label{lem:polys}`) and equations `\eqref{eq:variation}`,
`\eqref{eq:polynomial-limits}`, `\eqref{eq:product-limit}`, and `\eqref{eq:tail}`:
the restarted Arnoldi polynomials $p_k$ are uniformly bounded in coefficient norm, satisfy
$\|p_{k+2} - p_k\| \le C (H_{k+1} - H_k)$, converge along even and odd indices to monic quadratic
polynomials $p_*$ and $q_*$, and the double-step product $q_k = p_{k+1} p_k$ converges to
$Q_* = p_* q_*$ with tail bound $\|q_k - Q_*\| \le C (H - H_k)$. -/
theorem restartedArnoldi_two_poly_bounds_and_limits {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H)) :
    let p := A.restartedArnoldiPoly 2 v₀
    let H_seq := A.restartedArnoldiResidualSq 2 v₀
    let q := fun k ↦ p (k + 1) * p k
    ∃ C > 0, ∃ pStar qStar : ℝ[X],
      (∀ k : ℕ, polyNorm3 (p k) ≤ C) ∧
      (∀ k : ℕ, polyNorm3 (p (k + 2) - p k) ≤ C * (H_seq (k + 1) - H_seq k)) ∧
      pStar.Monic ∧ pStar.natDegree = 2 ∧ qStar.Monic ∧ qStar.natDegree = 2 ∧
      Tendsto (fun k ↦ polyNorm3 (p (2 * k) - pStar)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ polyNorm3 (p (2 * k + 1) - qStar)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ polyNorm3 (q k - pStar * qStar)) atTop (𝓝 0) ∧
      (∀ k : ℕ, polyNorm3 (q k - pStar * qStar) ≤ C * (H - H_seq k)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨C_p, hC_p_pos, hC_p⟩ :=
    exists_uniform_bound_polyNorm3_restartedArnoldiPoly hA hv₀_norm hv₀_grade
  obtain ⟨C_var, hC_var_pos, hC_var⟩ :=
    exists_variation_bound_restartedArnoldiPoly hA hv₀_norm hv₀_grade
  obtain ⟨pStar, hpStar_monic, hpStar_deg, hpStar_lim⟩ :=
    exists_parity_poly_limit hA hv₀_norm hv₀_grade hC_var_pos hC_var hH 0
  obtain ⟨qStar, hqStar_monic, hqStar_deg, hqStar_lim⟩ :=
    exists_parity_poly_limit hA hv₀_norm hv₀_grade hC_var_pos hC_var hH 1
  have hp_sub_mem1 : ∀ (k : ℕ) {r : ℝ[X]}, r.Monic → r.natDegree = 2 →
      A.restartedArnoldiPoly 2 v₀ k - r ∈ Polynomial.degreeLE ℝ 1 := fun k r hr_m hr_d ↦ by
    rw [mem_degreeLE_one_iff, restartedArnoldiPoly_def]
    exact monic_sub_mem_degreeLT (A.arnoldiPoly_monic 2 _) (A.arnoldiPoly_natDegree 2 _) hr_m hr_d
  have hpStar_lim0 : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0) := by simpa using hpStar_lim
  let q : ℕ → ℝ[X] := fun k ↦ A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
  have hq_even_lim : Tendsto (fun k ↦ polyNorm3 (q (2 * k) - pStar * qStar)) atTop (𝓝 0) := by
    rw [mul_comm pStar qStar]
    exact tendsto_polyNorm3_mul_sub (fun k ↦ restartedArnoldiPoly_mem_degreeLE_two A v₀ _)
      (fun k ↦ hC_p _) hpStar_monic hpStar_deg
      (fun k ↦ hp_sub_mem1 _ hqStar_monic hqStar_deg)
      (fun k ↦ hp_sub_mem1 _ hpStar_monic hpStar_deg) hqStar_lim hpStar_lim0
  have hq_odd_lim : Tendsto (fun k ↦ polyNorm3 (q (2 * k + 1) - pStar * qStar)) atTop (𝓝 0) := by
    simpa [q, show ∀ k, 2 * (k + 1) = 2 * k + 2 by intro k; ring] using
      tendsto_polyNorm3_mul_sub (fun k ↦ restartedArnoldiPoly_mem_degreeLE_two A v₀ _)
        (fun k ↦ hC_p _) hqStar_monic hqStar_deg
        (fun k ↦ hp_sub_mem1 _ hpStar_monic hpStar_deg)
        (fun k ↦ hp_sub_mem1 _ hqStar_monic hqStar_deg)
        (hpStar_lim0.comp (tendsto_add_atTop_nat 1)) hqStar_lim
  have hq_lim : Tendsto (fun k ↦ polyNorm3 (q k - pStar * qStar)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hq_even_lim hq_odd_lim ⊢; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hq_even_lim ε hε; obtain ⟨N₁, hN₁⟩ := hq_odd_lim ε hε
    refine ⟨2 * max N₀ N₁, fun k hk ↦ ?_⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]; exact hN₀ m (by omega)
    · exact hN₁ m (by omega)
  let C_q := 2 * C_p * C_var
  have hq_step : ∀ k : ℕ, polyNorm3 (q (k + 1) - q k) ≤
      C_q * (A.restartedArnoldiResidualSq 2 v₀ (k + 1) - A.restartedArnoldiResidualSq 2 v₀ k) :=
    fun k ↦ by
      rw [show q (k + 1) - q k = A.restartedArnoldiPoly 2 v₀ (k + 1) *
        (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) by
        dsimp only [q]; ring]
      have hdiff_mem1 := hp_sub_mem1 (k + 2)
        (A.arnoldiPoly_monic 2 (A.restartedArnoldiSeq 2 v₀ k))
        (A.arnoldiPoly_natDegree 2 (A.restartedArnoldiSeq 2 v₀ k))
      rw [← restartedArnoldiPoly_def] at hdiff_mem1
      have hmul := polyNorm3_mul_le_of_degreeLE_two_one
        (restartedArnoldiPoly_mem_degreeLE_two A v₀ (k + 1)) hdiff_mem1
      rw [show C_q = 2 * C_p * C_var from rfl, mul_assoc (2 * C_p)]
      exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hC_p (k + 1)) (by norm_num))
        (hC_var k) (polyNorm3_nonneg _) (by positivity))
  have hH_mono := hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade
  have hH_le : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ k ≤ H := fun k ↦
    ge_of_tendsto hH (eventually_atTop.mpr ⟨k, fun m hm ↦ hH_mono hm⟩)
  have hq_tail := polyNorm3_q_tail_bound hq_step hH hq_lim
  let C : ℝ := max C_p (max C_var C_q)
  refine ⟨C, lt_of_lt_of_le hC_p_pos (le_max_left _ _), pStar, qStar,
    fun k ↦ (hC_p k).trans (le_max_left _ _),
    fun k ↦ (hC_var k).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sub_nonneg.mpr (hH_mono (by omega)))),
    hpStar_monic, hpStar_deg, hqStar_monic, hqStar_deg, hpStar_lim0, hqStar_lim, hq_lim,
    fun k ↦ (hq_tail k).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sub_nonneg.mpr (hH_le k)))⟩

private lemma tendsto_restartedArnoldiPoly_parity_coeff (A : Matrix I I ℝ)
    (v₀ : EuclideanSpace ℝ I) (r : ℕ) {pLimit : ℝ[X]}
    (hpL_deg : pLimit ∈ Polynomial.degreeLE ℝ 3)
    (hpL : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + r) - pLimit))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + r)).coeff j) atTop
      (𝓝 (pLimit.coeff j)) := by
  by_cases hj : j < 4
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpL)
    rw [Real.norm_eq_abs, ← Polynomial.coeff_sub]; exact abs_coeff_le_polyNorm3 hj
  · have hconst : (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + r)).coeff j) =
        fun _ ↦ pLimit.coeff j := by
      ext k; rw [coeff_eq_zero_of_degreeLE (n := 2)
          (by simpa using restartedArnoldiPoly_mem_degreeLE_two A v₀ (2 * k + r)) (by omega),
        coeff_eq_zero_of_degreeLE (n := 3) (by simpa using hpL_deg) (by omega)]
    rw [hconst]; exact tendsto_const_nhds

private lemma tendsto_restartedArnoldiPoly_parity_eval (A : Matrix I I ℝ)
    (v₀ : EuclideanSpace ℝ I) (r : ℕ) {pLimit : ℝ[X]}
    (hpL_deg : pLimit ∈ Polynomial.degreeLE ℝ 3)
    (hpL : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + r) - pLimit))
      atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + r)).eval z) atTop
      (𝓝 (pLimit.eval z)) := by
  have heq : (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + r)).eval z) =
      fun k ↦ ∑ j : Fin 4,
        (A.restartedArnoldiPoly 2 v₀ (2 * k + r)).coeff (j : ℕ) * z ^ (j : ℕ) := by
    ext k; exact eval_eq_sum_fin_four (restartedArnoldiPoly_mem_degreeLE_three A v₀ _) z
  rw [heq, eval_eq_sum_fin_four hpL_deg z]
  exact tendsto_finsetSum _ fun j _ ↦
    (tendsto_restartedArnoldiPoly_parity_coeff A v₀ r hpL_deg hpL (j : ℕ)).mul tendsto_const_nhds

/-- Coefficient convergence of the even-index Arnoldi polynomials $p_{2k} \to p_*$. -/
theorem tendsto_restartedArnoldiPoly_even_coeff (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {pStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k)).coeff j) atTop
      (𝓝 (pStar.coeff j)) := by
  simpa using tendsto_restartedArnoldiPoly_parity_coeff A v₀ 0 hpStar_deg (by simpa using hpStar) j

/-- Pointwise evaluation convergence of the even-index Arnoldi polynomials
$p_{2k}(z) \to p_*(z)$. -/
theorem tendsto_restartedArnoldiPoly_even_eval (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {pStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k)).eval z) atTop (𝓝 (pStar.eval z)) := by
  simpa using tendsto_restartedArnoldiPoly_parity_eval A v₀ 0 hpStar_deg (by simpa using hpStar) z

/-- Coefficient convergence of the odd-index Arnoldi polynomials $p_{2k+1} \to q_*$. -/
theorem tendsto_restartedArnoldiPoly_odd_coeff (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {qStar : ℝ[X]} (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + 1)).coeff j) atTop
      (𝓝 (qStar.coeff j)) :=
  tendsto_restartedArnoldiPoly_parity_coeff A v₀ 1 hqStar_deg hqStar j

/-- Pointwise evaluation convergence of the odd-index Arnoldi polynomials
$p_{2k+1}(z) \to q_*(z)$. -/
theorem tendsto_restartedArnoldiPoly_odd_eval (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {qStar : ℝ[X]} (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + 1)).eval z) atTop (𝓝 (qStar.eval z)) :=
  tendsto_restartedArnoldiPoly_parity_eval A v₀ 1 hqStar_deg hqStar z

private lemma doublePoly_sub_mem_degreeLE_three (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) {QStar : ℝ[X]} (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4) :
    A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar ∈
      Polynomial.degreeLE ℝ 3 := by
  rw [mem_degreeLE_three_iff]; simp only [restartedArnoldiPoly_def]
  have hqk_deg : (A.arnoldiPoly 2 (A.restartedArnoldiSeq 2 v₀ (k + 1)) *
      A.arnoldiPoly 2 (A.restartedArnoldiSeq 2 v₀ k)).natDegree = 4 := by
    rw [(A.arnoldiPoly_monic 2 _).natDegree_mul' (A.arnoldiPoly_monic 2 _).ne_zero,
      A.arnoldiPoly_natDegree, A.arnoldiPoly_natDegree]
  exact monic_sub_mem_degreeLT ((A.arnoldiPoly_monic 2 _).mul (A.arnoldiPoly_monic 2 _))
    hqk_deg hQ_monic hQ_deg

/-- Coefficient convergence of the double-step product polynomials $q_k = p_{k+1} p_k \to Q_*$. -/
theorem tendsto_q_coeff (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) {QStar : ℝ[X]}
    (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4)
    (hQ : Tendsto (fun k ↦ polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k ↦
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).coeff j)
      atTop (𝓝 (QStar.coeff j)) := by
  by_cases hj : j < 4
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hQ)
    rw [Real.norm_eq_abs, ← Polynomial.coeff_sub]; exact abs_coeff_le_polyNorm3 hj
  · have hconst : (fun k ↦
        (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).coeff j) =
        fun _ ↦ QStar.coeff j := by
      ext k
      have h0 := coeff_eq_zero_of_degreeLE
        (doublePoly_sub_mem_degreeLE_three A v₀ k hQ_monic hQ_deg) (by omega : 3 < j)
      rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
    rw [hconst]; exact tendsto_const_nhds

/-- Pointwise evaluation convergence of the double-step product polynomials
$q_k(z) = (p_{k+1} p_k)(z) \to Q_*(z)$. -/
theorem tendsto_q_eval (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) {QStar : ℝ[X]}
    (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4)
    (hQ : Tendsto (fun k ↦ polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar))
      atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun k ↦
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).eval z)
      atTop (𝓝 (QStar.eval z)) := by
  have hdiff_zero : Tendsto (fun k ↦
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).eval z)
      atTop (𝓝 0) := by
    have heq : (fun k ↦
        (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).eval z) =
        fun k ↦ ∑ j : Fin 4,
          (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).coeff
            (j : ℕ) * z ^ (j : ℕ) := by
      ext k; exact eval_eq_sum_fin_four (doublePoly_sub_mem_degreeLE_three A v₀ k hQ_monic hQ_deg) z
    rw [heq]
    have hterm : ∀ j : Fin 4, Tendsto (fun k ↦
        (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).coeff
          (j : ℕ) * z ^ (j : ℕ)) atTop (𝓝 (0 * z ^ (j : ℕ))) := fun j ↦ by
      refine Tendsto.mul (tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hQ)) tendsto_const_nhds
      rw [sub_zero, Real.norm_eq_abs]; exact abs_coeff_le_polyNorm3 j.isLt
    simpa using tendsto_finsetSum _ fun j _ ↦ hterm j
  simpa [Polynomial.eval_sub] using hdiff_zero.add (tendsto_const_nhds (x := QStar.eval z))

private lemma restartedArnoldi_two_clusterPt_poly_eq_parity {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    (r : ℕ) {pLimit pNext : ℝ[X]}
    (hpL_deg : pLimit ∈ Polynomial.degreeLE ℝ 3) (hpN_deg : pNext ∈ Polynomial.degreeLE ℝ 3)
    (hpL : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + r) - pLimit))
      atTop (𝓝 0))
    (hpN : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + (r + 1)) - pNext))
      atTop (𝓝 0))
    {uStar : EuclideanSpace ℝ I}
    (huStar : MapClusterPt uStar atTop (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + r))) :
    A.arnoldiPoly 2 uStar = pLimit ∧ A.arnoldiPoly 2 (A.arnoldiMap 2 uStar) = pNext ∧
      A.arnoldiDoublePoly 2 uStar = pLimit * pNext ∧
      aeval A.toEuclideanLin (pLimit * pNext - Polynomial.C H) uStar = 0 := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨-, hu_grade, -, hu_Q, -⟩ :=
    hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade r huStar hH
  have hw_grade := hAh.succ_le_krylovBreakdownIdx_arnoldiMap (by omega) hu_grade
  have hw_clust : MapClusterPt (A.arnoldiMap 2 uStar) atTop
      (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + (r + 1))) := by
    simpa [← restartedArnoldiSeq_succ, Nat.add_assoc] using
      Filter.mapClusterPt_comp_of_continuousAt huStar (A.continuousAt_arnoldiMap hu_grade)
  have hident : ∀ {u : EuclideanSpace ℝ I} {s : ℕ} {qL : ℝ[X]},
      3 ≤ A.krylovBreakdownIdx u → qL ∈ Polynomial.degreeLE ℝ 3 →
      MapClusterPt u atTop (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + s)) →
      Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + s) - qL)) atTop (𝓝 0) →
      A.arnoldiPoly 2 u = qL := fun {u s qL} hu_g hqL_d hu_c hqL_t ↦ by
    ext j
    have hclust_c : MapClusterPt ((A.arnoldiPoly 2 u).coeff j) atTop
        (fun k ↦ (A.restartedArnoldiPoly 2 v₀ (2 * k + s)).coeff j) := by
      simpa only [restartedArnoldiPoly_def] using Filter.mapClusterPt_comp_of_continuousAt hu_c
        (A.continuousAt_arnoldiPoly_coeff (by omega) j)
    exact eq_of_tendsto_of_mapClusterPt
      (tendsto_restartedArnoldiPoly_parity_coeff A v₀ s hqL_d hqL_t j) hclust_c
  have hp_eq := hident hu_grade hpL_deg huStar hpL
  have hq_eq := hident hw_grade hpN_deg hw_clust hpN
  have hdouble : A.arnoldiDoublePoly 2 uStar = pLimit * pNext := by
    rw [arnoldiDoublePoly_def, hp_eq, hq_eq, mul_comm]
  exact ⟨hp_eq, hq_eq, hdouble, by rwa [← hdouble]⟩

/-- Cluster-point polynomial identification and limit equation `\eqref{eq:limit-equation}`:
at any even cluster point `vStar`, `A.arnoldiPoly 2 vStar = pStar`,
`A.arnoldiPoly 2 (A.arnoldiMap 2 vStar) = qStar`, `A.arnoldiDoublePoly 2 vStar = pStar * qStar`,
and `(pStar * qStar - C H)(A) vStar = 0`; at any odd cluster point `wStar`, the two quadratic
factors are interchanged and `(pStar * qStar - C H)(A) wStar = 0`. -/
theorem restartedArnoldi_two_clusterPt_poly_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) :
    (∀ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k)) →
      A.arnoldiPoly 2 vStar = pStar ∧
      A.arnoldiPoly 2 (A.arnoldiMap 2 vStar) = qStar ∧
      A.arnoldiDoublePoly 2 vStar = pStar * qStar ∧
      aeval A.toEuclideanLin (pStar * qStar - Polynomial.C H) vStar = 0) ∧
    (∀ wStar : EuclideanSpace ℝ I,
      MapClusterPt wStar atTop (fun k ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + 1)) →
      A.arnoldiPoly 2 wStar = qStar ∧
      A.arnoldiPoly 2 (A.arnoldiMap 2 wStar) = pStar ∧
      A.arnoldiDoublePoly 2 wStar = pStar * qStar ∧
      aeval A.toEuclideanLin (pStar * qStar - Polynomial.C H) wStar = 0) := by
  refine ⟨fun vStar hvStar ↦ ?_, fun wStar hwStar ↦ ?_⟩
  · exact restartedArnoldi_two_clusterPt_poly_eq_parity hA hv₀_norm hv₀_grade hH 0
      hpStar_deg hqStar_deg (by simpa using hpStar) hqStar (by simpa using hvStar)
  · have hpStar_shift : Tendsto
        (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + (1 + 1)) - pStar))
        atTop (𝓝 0) :=
      (hpStar.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [show 2 * (k + 1) = 2 * k + (1 + 1) by ring]
    simpa [mul_comm qStar pStar] using restartedArnoldi_two_clusterPt_poly_eq_parity
      hA hv₀_norm hv₀_grade hH 1 hqStar_deg hpStar_deg hqStar hpStar_shift hwStar

end PolynomialLimits

end Papers.arxiv_2610_16492
