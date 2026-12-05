module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Micu, Cornel Pintea, George C.
   Țurcaș, "High-level convexity for products of squared Euclidean distance functions",
   arXiv:2606.00316, https://arxiv.org/abs/2606.00316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00316.Defs
public import Papers.arxiv_2606_00316.HighLevelCriterion
public import TauCeti.Geometry.Manifold.RegularValue.Level

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Powerset
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Finite Products of Squared Euclidean Distances

This module formalizes Section 3 of `arXiv:2606.00316` for nonempty finite products
`F_P(x) = ∏_{p ∈ P} ‖x - p‖²`:

* `Papers.arxiv_2606_00316.isNormCoercive_finiteProd`: norm-coercivity of `F_P` for `P ≠ []`.
* `Papers.arxiv_2606_00316.isBounded_hessPosCompl_finiteProd`: boundedness of the
  Hessian-positive complement `ℝⁿ \ Hess⁺(F_P)` for every nonempty finite configuration `P`.
* `Papers.arxiv_2606_00316.secondMomentMatrix`,
  `Papers.arxiv_2606_00316.finiteProd_centroid_expansion`, and
  `Papers.arxiv_2606_00316.finiteProd_centroid_moment_expansion`: centroid-recentered polynomial
  expansions removing the degree `2m - 1` term and expressing the degree `2m - 2` correction via
  the second-moment matrix `M_P = ∑ uᵢ uᵢᵀ` and its trace `σ_P`.
* `Papers.arxiv_2606_00316.finiteProd_high_level_consequences`,
  `Papers.arxiv_2606_00316.isManifold_regularLevel_finiteProd`, and
  `Papers.arxiv_2606_00316.isSmoothEmbedding_regularLevel_finiteProd`: high-level compactness,
  convexity, regularity, and connectedness consequences for `F_P`.

## Source correspondence

* Section 3, Theorem:
  `isBounded_hessPosCompl_finiteProd`.
* Section 3, Proposition:
  `secondMomentMatrix`, `trace_secondMomentMatrix`, `dotProduct_secondMomentMatrix_mulVec`,
  `finiteProd_centroid_expansion`, `finiteProd_centroid_moment_expansion`.
* Section 3, Corollary:
  `isNormCoercive_finiteProd`, `finiteProd_high_level_consequences`,
  `isManifold_regularLevel_finiteProd`, `isSmoothEmbedding_regularLevel_finiteProd`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped ContDiff EuclideanSpace Gradient InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2606_00316

section FiniteProducts

variable {n : ℕ}

/-- Every nonempty finite product `finiteProd P` of squared Euclidean distances is norm-coercive. -/
theorem isNormCoercive_finiteProd {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    isNormCoercive (finiteProd P) := by
  intro M
  let S : ℝ := ∑ i : Fin P.length, ‖P[i]‖
  let R₀ : ℝ := max (2 * S + 1) (2 * max M 1)
  refine ⟨R₀, fun x hx ↦ ?_⟩
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hx_ge1 : 2 * S + 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx_ge2 : 2 * max M 1 ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hfactor : ∀ i : Fin P.length, (‖x‖ / 2) ^ 2 ≤ ‖x - P[i]‖ ^ 2 := fun i ↦ by
    have hpi : ‖P[i]‖ ≤ S :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg P[j]) (Finset.mem_univ i)
    have htri : ‖x‖ - ‖P[i]‖ ≤ ‖x - P[i]‖ := by
      have hsub := norm_add_le (x - P[i]) P[i]
      rw [sub_add_cancel] at hsub
      linarith
    have hhalf : ‖x‖ / 2 ≤ ‖x - P[i]‖ := by linarith
    have hhalf_nn : 0 ≤ ‖x‖ / 2 := by positivity
    nlinarith
  have hpow_ge : (‖x‖ / 2) ^ (2 * P.length) ≤ finiteProd P x := by
    rw [finiteProd_eq_fin_prod]
    calc (‖x‖ / 2) ^ (2 * P.length)
        = ∏ _i : Fin P.length, (‖x‖ / 2) ^ 2 := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
      _ ≤ ∏ i : Fin P.length, ‖x - P[i]‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg (‖x‖ / 2)) fun i _ ↦ hfactor i
  have hm_pos : 1 ≤ P.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hP)
  have hhalf_ge1 : 1 ≤ ‖x‖ / 2 := by linarith [le_max_right M 1]
  have hpow_mono : (‖x‖ / 2) ^ 2 ≤ (‖x‖ / 2) ^ (2 * P.length) :=
    pow_le_pow_right₀ hhalf_ge1 (by omega)
  have hsq_ge : max M 1 ≤ (‖x‖ / 2) ^ 2 := by
    have h1 : max M 1 ≤ ‖x‖ / 2 := by linarith
    have h2 : 1 ≤ ‖x‖ / 2 := hhalf_ge1
    nlinarith
  exact le_trans (le_max_left M 1) (hsq_ge.trans (hpow_mono.trans hpow_ge))

/-! ### Private `MvPolynomial` calculus and asymptotic degree helpers -/

private lemma contDiff_eval_euclidean (q : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑x) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin n) ↦ a))
  | add p q hp hq =>
    simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hproj

private lemma fderiv_two_eval_euclidean_apply (q : MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) q)) x v v =
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)) * v j * v i := by
  have hq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) q) :=
    (contDiff_eval_euclidean q).of_le (by simp)
  have hdiff_fd : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) q)) x :=
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have happly : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑z) q) y v)
      (ContinuousLinearMap.apply ℝ ℝ v |>.comp
        (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.eval (⇑z) q)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  have h1 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval (⇑y) q)) x v v =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑z) q) y v) x v := by
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) happly.fderiv
    simpa using heq.symm
  rw [h1]
  have hsum_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑z) q) y v) =
      fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q) * v i := by
    funext y
    exact MvPolynomial.fderiv_eval_euclidean_apply q y v
  rw [hsum_fn]
  have hterm : ∀ i : Fin n, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q) * v i)
      (v i • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q)) x) x := fun i ↦ by
    have hdiff_i : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q)) x :=
      ((contDiff_eval_euclidean (MvPolynomial.pderiv i q)).differentiable
        (by simp)).differentiableAt
    simpa [smul_eq_mul, mul_comm] using hdiff_i.hasFDerivAt.mul_const (v i)
  have hsum_deriv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q) * v i)
      (∑ i : Fin n, v i • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (⇑y) (MvPolynomial.pderiv i q)) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hsum_deriv.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    MvPolynomial.fderiv_eval_euclidean_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma totalDegree_pderiv_le (i : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.pderiv i q).totalDegree ≤ q.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hcoeff : q.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hmem : m + Finsupp.single i 1 ∈ q.support := MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = (m.sum fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

private lemma abs_eval_euclidean_le (q : MvPolynomial (Fin n) ℝ) {d : ℕ}
    (hdeg : q.totalDegree ≤ d) (x : EuclideanSpace ℝ (Fin n)) :
    |MvPolynomial.eval (⇑x) q| ≤ (∑ s ∈ q.support, |q.coeff s|) * (1 + ‖x‖) ^ d := by
  rw [MvPolynomial.eval_eq']
  calc |∑ s ∈ q.support, q.coeff s * ∏ i : Fin n, x i ^ s i|
      ≤ ∑ s ∈ q.support, |q.coeff s * ∏ i : Fin n, x i ^ s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ q.support, |q.coeff s| * (1 + ‖x‖) ^ d := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
        calc ∏ i : Fin n, |x i ^ s i|
            = ∏ i : Fin n, |x i| ^ s i := by
              refine Finset.prod_congr rfl fun i _ ↦ abs_pow (x i) (s i)
          _ ≤ ∏ i : Fin n, (1 + ‖x‖) ^ s i := by
              refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ (s i)
              exact (PiLp.norm_apply_le x i).trans (by linarith)
          _ = (1 + ‖x‖) ^ (∑ i : Fin n, s i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ (1 + ‖x‖) ^ d := by
              refine pow_le_pow_right₀ h1x ?_
              have hsum_eq : ∑ i : Fin n, s i = s.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
              rw [hsum_eq]
              exact (MvPolynomial.le_totalDegree hs).trans hdeg
    _ = (∑ s ∈ q.support, |q.coeff s|) * (1 + ‖x‖) ^ d := (Finset.sum_mul _ _ _).symm

private lemma exists_bound_fderiv_two_eval (q : MvPolynomial (Fin n) ℝ) {d : ℕ}
    (hdeg : q.totalDegree ≤ d + 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) q)) x v v| ≤
        C * (1 + ‖x‖) ^ d * ‖v‖ ^ 2 := by
  let Cij : Fin n → Fin n → ℝ := fun i j ↦
    ∑ s ∈ (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)).support,
      |(MvPolynomial.pderiv j (MvPolynomial.pderiv i q)).coeff s|
  refine ⟨∑ i : Fin n, ∑ j : Fin n, Cij i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x v ↦ ?_⟩
  rw [fderiv_two_eval_euclidean_apply]
  calc |∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)) * v j * v i|
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          |MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)) * v j * v i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (Cij i j * (1 + ‖x‖) ^ d) * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hdeg_ij : (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)).totalDegree ≤ d := by
          have h1 := totalDegree_pderiv_le i q
          have h2 := totalDegree_pderiv_le j (MvPolynomial.pderiv i q)
          omega
        have hev :=
          abs_eval_euclidean_le (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)) hdeg_ij x
        have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        rw [abs_mul, abs_mul]
        calc |MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j (MvPolynomial.pderiv i q))| *
                |v j| * |v i|
            ≤ (Cij i j * (1 + ‖x‖) ^ d) * ‖v‖ * ‖v‖ := by
              refine mul_le_mul (mul_le_mul hev hvj (abs_nonneg _)
                (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                  (pow_nonneg (by linarith [norm_nonneg x]) _)))
                hvi (abs_nonneg _)
                (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                  (pow_nonneg (by linarith [norm_nonneg x]) _)) (norm_nonneg v))
          _ = (Cij i j * (1 + ‖x‖) ^ d) * ‖v‖ ^ 2 := by ring
    _ = (∑ i : Fin n, ∑ j : Fin n, Cij i j) * (1 + ‖x‖) ^ d * ‖v‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

private noncomputable def normSqPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i ^ 2

private lemma eval_normSqPoly (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (⇑x) (normSqPoly n) = ‖x‖ ^ 2 := by
  simp only [normSqPoly, map_sum, map_pow, MvPolynomial.eval_X]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma totalDegree_normSqPoly_le : (normSqPoly n).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  calc (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ 2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree :=
        MvPolynomial.totalDegree_pow _ 2
    _ = 2 := by simp

private noncomputable def offsetPoly (p : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (-2 : ℝ) * (∑ i : Fin n, MvPolynomial.C (p i) * MvPolynomial.X i) +
    MvPolynomial.C (‖p‖ ^ 2)

private lemma eval_normSqPoly_add_offsetPoly (p x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (⇑x) (normSqPoly n + offsetPoly p) = ‖x - p‖ ^ 2 := by
  rw [map_add, eval_normSqPoly, offsetPoly, map_add, map_mul, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_C]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [norm_sub_sq_real, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hcomm : ∑ i : Fin n, p i * x i = ∑ i : Fin n, x i * p i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (p i) (x i)
  rw [hcomm]
  ring

private lemma totalDegree_offsetPoly_le (p : EuclideanSpace ℝ (Fin n)) :
    (offsetPoly p).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    calc (MvPolynomial.C (p i) * MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ (MvPolynomial.C (p i) : MvPolynomial (Fin n) ℝ).totalDegree +
            (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = 1 := by simp
  · exact (MvPolynomial.totalDegree_C _).le.trans (by omega)

private lemma prod_add_poly_decomp {ι : Type*} (s : Finset ι)
    (A : MvPolynomial (Fin n) ℝ) (hA : A.totalDegree ≤ 2)
    (B : ι → MvPolynomial (Fin n) ℝ) (hB : ∀ i, (B i).totalDegree ≤ 1) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Q.totalDegree ≤ 2 * s.card - 1 ∧
      (∏ i ∈ s, (A + B i)) = A ^ s.card + Q := by
  classical
  rw [Finset.prod_add (fun _ ↦ A) B s]
  let term : Finset ι → MvPolynomial (Fin n) ℝ :=
    fun t ↦ (∏ _i ∈ t, A) * ∏ i ∈ s \ t, B i
  have hs_eq : ∑ t ∈ s.powerset, term t = term s + ∑ t ∈ s.powerset.erase s, term t :=
    (Finset.add_sum_erase s.powerset term (Finset.mem_powerset.mpr Subset.rfl)).symm
  refine ⟨∑ t ∈ s.powerset.erase s, term t, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_
    obtain ⟨hts_ne, hts⟩ := Finset.mem_erase.mp ht
    have ht_sub : t ⊆ s := Finset.mem_powerset.mp hts
    have ht_ssub : t ⊂ s := ssubset_iff_subset_ne.mpr ⟨ht_sub, hts_ne⟩
    have ht_lt : t.card < s.card := Finset.card_lt_card ht_ssub
    calc (term t).totalDegree
        ≤ (∏ _i ∈ t, A).totalDegree + (∏ i ∈ s \ t, B i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (A ^ t.card).totalDegree + ∑ i ∈ s \ t, (B i).totalDegree := by
          rw [Finset.prod_const]
          exact add_le_add le_rfl (MvPolynomial.totalDegree_finsetProd _ _)
      _ ≤ t.card * A.totalDegree + ∑ _i ∈ s \ t, 1 :=
          add_le_add (MvPolynomial.totalDegree_pow _ _)
            (Finset.sum_le_sum fun i _ ↦ hB i)
      _ ≤ t.card * 2 + (s \ t).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact add_le_add (Nat.mul_le_mul_left _ hA) le_rfl
      _ = t.card * 2 + (s.card - t.card) := by rw [Finset.card_sdiff_of_subset ht_sub]
      _ ≤ 2 * s.card - 1 := by omega
  · rw [hs_eq]
    congr 1
    simp [term]

private lemma fderiv_two_norm_pow_two_mul (m : ℕ) (hm : 2 ≤ m)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m))) x v v =
      (2 * m : ℝ) * ‖x‖ ^ (2 * m - 2) * ‖v‖ ^ 2 +
        (4 * m * (m - 1) : ℝ) * ‖x‖ ^ (2 * m - 4) * ⟪x, v⟫_ℝ ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) =
      fun y ↦ (‖y‖ ^ 2) ^ m := by
    funext y
    rw [← pow_mul, mul_comm 2 m]
  have hgrad_step : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2) ^ m)
        (((2 * m : ℝ) * ‖y‖ ^ (2 * m - 2)) • innerSL ℝ y) y := fun y ↦ by
    have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ y) y := by
      refine (hasFDerivAt_id y).norm_sq.congr_fderiv ?_
      ext w
      simp [innerSL_apply_apply]
    have hpow := (hasDerivAt_pow m (‖y‖ ^ 2)).comp_hasFDerivAt y hnsq
    refine hpow.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hexp : (‖y‖ ^ 2) ^ (m - 1) = ‖y‖ ^ (2 * m - 2) := by
      rw [← pow_mul, show 2 * (m - 1) = 2 * m - 2 by omega]
    rw [hexp]
    ring
  have hf_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m)) y v =
        (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2) * ⟪y, v⟫_ℝ := fun y ↦ by
    rw [hfn]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (hgrad_step y).fderiv
    simpa [innerSL_apply_apply] using this
  have h2m : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) := by
    rw [hfn]
    have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ from
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
      exact contDiff_id.inner ℝ contDiff_id
    exact hsq.pow m
  have hdiff_fd : DifferentiableAt ℝ
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m))) x :=
    ((h2m.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have happly : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m)) y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m))) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  have hderiv_v : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m))) x v v =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2) * ⟪y, v⟫_ℝ)
        x v := by
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) happly.fderiv
    have h2 : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m)) y v) =
        fun y ↦ (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2) * ⟪y, v⟫_ℝ := funext hf_eq
    rw [h2] at h1
    simpa using h1.symm
  rw [hderiv_v]
  have hnsq_x : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasFDerivAt_id x).norm_sq.congr_fderiv ?_
    ext w
    simp [innerSL_apply_apply]
  have hpow2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ (m - 1))
      (((2 * (m - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * m - 4)) • innerSL ℝ x) x := by
    have hp := (hasDerivAt_pow (m - 1) (‖x‖ ^ 2)).comp_hasFDerivAt x hnsq_x
    refine hp.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hexp : (‖x‖ ^ 2) ^ (m - 1 - 1) = ‖x‖ ^ (2 * m - 4) := by
      rw [← pow_mul, show 2 * (m - 1 - 1) = 2 * m - 4 by omega]
    rw [hexp]
    ring
  have hpow2' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2))
      (((2 * m : ℝ) * (2 * ((m : ℝ) - 1) * ‖x‖ ^ (2 * m - 4))) • innerSL ℝ x) x := by
    have heq_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2)) =
        fun y ↦ (2 * m : ℝ) * (‖y‖ ^ 2) ^ (m - 1) := by
      funext y
      rw [← pow_mul, show 2 * (m - 1) = 2 * m - 2 by omega]
    rw [heq_fn]
    refine (hpow2.const_mul (2 * m : ℝ)).congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hin_v : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, v⟫_ℝ) = fun y ↦ innerSL ℝ v y := by
      funext y
      simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).hasFDerivAt
  have hprod := hpow2'.mul hin_v
  have hprod_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2) * ⟪y, v⟫_ℝ) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * m : ℝ) * ‖y‖ ^ (2 * m - 2)) *
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, v⟫_ℝ) := rfl
  rw [hprod_eq, hprod.fderiv]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq, real_inner_comm v x]
  ring

/-- **Bounded Hessian-positive complement for finite products**
(`thm:finite-products-bounded-complement`): for every nonempty finite list `P` in `ℝⁿ`,
`ℝⁿ \ Hess⁺(F_P)` is bounded. -/
theorem isBounded_hessPosCompl_finiteProd {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    Bornology.IsBounded (hessPosCompl (finiteProd P)) := by
  by_cases hn : n = 0
  · subst hn
    have hcomp : hessPosCompl (finiteProd P) = ∅ := by
      rw [hessPosCompl_def, hessPosSet_eq_univ_of_zero, Set.compl_univ]
    rw [hcomp]
    exact Bornology.isBounded_empty
  rcases Nat.lt_or_ge P.length 2 with hm1 | hm2
  · have hlen1 : P.length = 1 := by
      have hpos := List.length_pos_of_ne_nil hP
      omega
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen1
    subst hp
    have hhess : hessPosSet (finiteProd [p]) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, mem_hessPosSet_iff]
      refine ⟨(contDiff_finiteProd [p]).contDiffAt.isSelfAdjoint_hessianOperator, fun v hv ↦ ?_⟩
      have hfn : finiteProd [p] = fun y ↦ ‖y - p‖ ^ 2 := by
        funext y
        simp
      have hgrad : ∇ (finiteProd [p]) = fun y ↦ (2 : ℝ) • (y - p) := by
        funext y
        rw [hfn]
        exact TauCeti.gradient_norm_sq_sub p y
      have hhop : TauCeti.hessianOperator (finiteProd [p]) x =
          (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [← TauCeti.fderiv_gradient, hgrad]
        have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - p)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
          (hasFDerivAt_id x).sub_const p
        exact (hsub.const_smul (2 : ℝ)).fderiv
      rw [hhop, smul_apply, ContinuousLinearMap.coe_id', id_eq,
        inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hcomp : hessPosCompl (finiteProd [p]) = ∅ := by
      rw [hessPosCompl_def, hhess, Set.compl_univ]
    rw [hcomp]
    exact Bornology.isBounded_empty
  · have hprod_poly : ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ 2 * P.length - 1 ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          finiteProd P x = ‖x‖ ^ (2 * P.length) + MvPolynomial.eval (⇑x) Q := by
      have hs : ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ 2 * P.length - 1 ∧
          (∏ i : Fin P.length, (normSqPoly n + offsetPoly P[i])) =
            normSqPoly n ^ P.length + Q := by
        simpa using prod_add_poly_decomp Finset.univ (normSqPoly n) totalDegree_normSqPoly_le
          (fun i : Fin P.length ↦ offsetPoly P[i]) (fun i ↦ totalDegree_offsetPoly_le P[i])
      obtain ⟨Q, hQ_deg, hQ_eq⟩ := hs
      refine ⟨Q, hQ_deg, fun x ↦ ?_⟩
      rw [finiteProd_eq_fin_prod]
      have heval : MvPolynomial.eval (⇑x)
          (∏ i : Fin P.length, (normSqPoly n + offsetPoly P[i])) =
          ∏ i : Fin P.length, ‖x - P[i]‖ ^ 2 := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ eval_normSqPoly_add_offsetPoly P[i] x
      rw [← heval, hQ_eq, map_add, map_pow, eval_normSqPoly, ← pow_mul, mul_comm 2 P.length]
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := hprod_poly
    have hdeg_le : Q.totalDegree ≤ (2 * P.length - 3) + 2 := by omega
    obtain ⟨C, hC_nn, hC⟩ := exists_bound_fderiv_two_eval Q hdeg_le
    let m := P.length
    have h2m_cont : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) = fun y ↦ (‖y‖ ^ 2) ^ m := by
        funext y
        rw [← pow_mul, mul_comm 2 m]
      rw [hfn]
      have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
        rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ from
          funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
        exact contDiff_id.inner ℝ contDiff_id
      exact hsq.pow m
    have hQ_cont : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q) :=
      (contDiff_eval_euclidean Q).of_le (by simp)
    have hf_fun : finiteProd P =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) +
          (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q) :=
      funext hQ_eq
    have hfd2_add : ∀ x v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fderiv ℝ (finiteProd P)) x v v =
          fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m))) x v v +
            fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q)) x
              v v := fun x v ↦ by
      rw [hf_fun]
      have hdiff1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) x :=
        (h2m_cont.differentiable (by norm_num)).differentiableAt
      have hdiff2 : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q) x :=
        (hQ_cont.differentiable (by norm_num)).differentiableAt
      have hev1 : ∀ᶠ y in 𝓝 x,
          DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * m)) y :=
        Filter.Eventually.of_forall fun y ↦
          (h2m_cont.differentiable (by norm_num)).differentiableAt
      have hev2 : ∀ᶠ y in 𝓝 x,
          DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑z) Q) y :=
        Filter.Eventually.of_forall fun y ↦
          (hQ_cont.differentiable (by norm_num)).differentiableAt
      have hfd_sum : fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) +
            (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q)) =ᶠ[𝓝 x]
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m)) +
            fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q) :=
        (hev1.and hev2).mono fun y ⟨hy1, hy2⟩ ↦ fderiv_add hy1 hy2
      have hd1 : DifferentiableAt ℝ
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m))) x :=
        ((h2m_cont.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
      have hd2 : DifferentiableAt ℝ
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q)) x :=
        ((hQ_cont.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
      rw [hfd_sum.fderiv_eq, fderiv_add hd1 hd2]
      simp
    let R : ℝ := max 1 (C * (2 : ℝ) ^ (2 * m - 3) / (2 * (m : ℝ)) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hx_gt_1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx_gt_1
    have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hQ_bound : ∀ v : EuclideanSpace ℝ (Fin n),
        |fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q)) x v v| ≤
          C * (2 : ℝ) ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3) * ‖v‖ ^ 2 := fun v ↦ by
      have hpow : (1 + ‖x‖) ^ (2 * m - 3) ≤ (2 * ‖x‖) ^ (2 * m - 3) :=
        pow_le_pow_left₀ (by positivity) h1x_le _
      have h1 : C * (1 + ‖x‖) ^ (2 * m - 3) * ‖v‖ ^ 2 ≤
          C * (2 * ‖x‖) ^ (2 * m - 3) * ‖v‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC_nn) (sq_nonneg _)
      rw [mul_pow] at h1
      calc |fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
              MvPolynomial.eval (⇑y) Q)) x v v|
          ≤ C * (1 + ‖x‖) ^ (2 * m - 3) * ‖v‖ ^ 2 := hC x v
        _ ≤ C * (2 ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3)) * ‖v‖ ^ 2 := h1
        _ = C * 2 ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3) * ‖v‖ ^ 2 := by ring
    have hx_mem : x ∈ hessPosSet (finiteProd P) := by
      rw [mem_hessPosSet_iff_fderiv (contDiff_finiteProd P).contDiffAt]
      intro v hv
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have hlead : (2 * m : ℝ) * ‖x‖ ^ (2 * m - 2) * ‖v‖ ^ 2 ≤
          fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * m))) x v v := by
        rw [fderiv_two_norm_pow_two_mul m hm2 x v]
        have hm_ge2 : (0 : ℝ) ≤ (4 * m * (m - 1) : ℝ) := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith
        have hextra : 0 ≤ (4 * m * (m - 1) : ℝ) * ‖x‖ ^ (2 * m - 4) * ⟪x, v⟫_ℝ ^ 2 :=
          mul_nonneg (mul_nonneg hm_ge2 (pow_nonneg (norm_nonneg x) _)) (sq_nonneg _)
        linarith
      have hQ_lower : -(C * (2 : ℝ) ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3) * ‖v‖ ^ 2) ≤
          fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (⇑y) Q)) x v v :=
        (abs_le.mp (hQ_bound v)).1
      have hcoeff_pos : C * (2 : ℝ) ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3) <
          (2 * m : ℝ) * ‖x‖ ^ (2 * m - 2) := by
        have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
        have hR2 : C * (2 : ℝ) ^ (2 * m - 3) / (2 * (m : ℝ)) + 1 ≤ R := le_max_right _ _
        have hx_div : C * (2 : ℝ) ^ (2 * m - 3) / (2 * (m : ℝ)) < ‖x‖ := by linarith
        have hmul : C * (2 : ℝ) ^ (2 * m - 3) < (2 * (m : ℝ)) * ‖x‖ :=
          (div_lt_iff₀' h2m_pos).mp hx_div
        have hx_pow_pos : 0 < ‖x‖ ^ (2 * m - 3) := pow_pos hx_pos _
        have hexp : ‖x‖ * ‖x‖ ^ (2 * m - 3) = ‖x‖ ^ (2 * m - 2) := by
          rw [← pow_succ', show (2 * m - 3) + 1 = 2 * m - 2 by omega]
        calc C * (2 : ℝ) ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3)
            < ((2 * (m : ℝ)) * ‖x‖) * ‖x‖ ^ (2 * m - 3) :=
              mul_lt_mul_of_pos_right hmul hx_pow_pos
          _ = (2 * m : ℝ) * (‖x‖ * ‖x‖ ^ (2 * m - 3)) := by ring
          _ = (2 * m : ℝ) * ‖x‖ ^ (2 * m - 2) := by rw [hexp]
      rw [hfd2_add x v]
      have hcomb : (2 * m : ℝ) * ‖x‖ ^ (2 * m - 2) * ‖v‖ ^ 2 -
          C * (2 : ℝ) ^ (2 * m - 3) * ‖x‖ ^ (2 * m - 3) * ‖v‖ ^ 2 > 0 := by
        nlinarith
      linarith
    exact hx hx_mem

/-- The second-moment matrix `M_P = ∑_{i=1}^m uᵢ uᵢᵀ` of the centered offsets `uᵢ = pᵢ - p̄`
(`prop:centroid-expansion`). -/
noncomputable def secondMomentMatrix (P : List (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ ∑ i : Fin P.length, centeredOffsets P i r * centeredOffsets P i s

/-- Definitional unfolding of `secondMomentMatrix`. -/
theorem secondMomentMatrix_def (P : List (EuclideanSpace ℝ (Fin n))) :
    secondMomentMatrix P =
      Matrix.of fun r s ↦ ∑ i : Fin P.length, centeredOffsets P i r * centeredOffsets P i s := by
  rw [secondMomentMatrix]

/-- Trace formula `σ_P = tr(M_P) = ∑_{i=1}^m ‖uᵢ‖²` (`prop:centroid-expansion`). -/
theorem trace_secondMomentMatrix (P : List (EuclideanSpace ℝ (Fin n))) :
    Matrix.trace (secondMomentMatrix P) = ∑ i : Fin P.length, ‖centeredOffsets P i‖ ^ 2 := by
  rw [Matrix.trace, secondMomentMatrix_def]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Quadratic form identity `yᵀ M_P y = ∑_{i=1}^m ⟪y, uᵢ⟫²` (`prop:centroid-expansion`). -/
theorem dotProduct_secondMomentMatrix_mulVec (P : List (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp y ⬝ᵥ (secondMomentMatrix P *ᵥ WithLp.ofLp y) =
      ∑ i : Fin P.length, ⟪y, centeredOffsets P i⟫_ℝ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, secondMomentMatrix_def, Matrix.of_apply]
  have h1 : ∀ i : Fin P.length,
      (∑ r : Fin n, ∑ s : Fin n,
        y r * (centeredOffsets P i r * centeredOffsets P i s * y s)) =
      ⟪y, centeredOffsets P i⟫_ℝ ^ 2 := fun i ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  calc ∑ r : Fin n, y.ofLp r * ∑ s : Fin n,
          (∑ i : Fin P.length, centeredOffsets P i r * centeredOffsets P i s) * y.ofLp s
      = ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin P.length,
          y r * (centeredOffsets P i r * centeredOffsets P i s * y s) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin P.length, ∑ r : Fin n, ∑ s : Fin n,
          y r * (centeredOffsets P i r * centeredOffsets P i s * y s) := by
        calc ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin P.length,
                y r * (centeredOffsets P i r * centeredOffsets P i s * y s)
            = ∑ r : Fin n, ∑ i : Fin P.length, ∑ s : Fin n,
                y r * (centeredOffsets P i r * centeredOffsets P i s * y s) :=
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          _ = ∑ i : Fin P.length, ∑ r : Fin n, ∑ s : Fin n,
                y r * (centeredOffsets P i r * centeredOffsets P i s * y s) :=
              Finset.sum_comm
    _ = ∑ i : Fin P.length, ⟪y, centeredOffsets P i⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ h1 i

private noncomputable def linearOffsetPoly (u : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (-2 : ℝ) * (∑ r : Fin n, MvPolynomial.C (u r) * MvPolynomial.X r)

private lemma eval_linearOffsetPoly (u y : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (⇑y) (linearOffsetPoly u) = -2 * ⟪y, u⟫_ℝ := by
  rw [linearOffsetPoly, map_mul, map_sum, MvPolynomial.eval_C, PiLp.inner_apply]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]

private lemma totalDegree_linearOffsetPoly_le (u : EuclideanSpace ℝ (Fin n)) :
    (linearOffsetPoly u).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  calc (MvPolynomial.C (u r) * MvPolynomial.X r : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ (MvPolynomial.C (u r) : MvPolynomial (Fin n) ℝ).totalDegree +
          (MvPolynomial.X r : MvPolynomial (Fin n) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 1 := by simp

private lemma sum_linearOffsetPoly_eq_zero {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    ∑ i : Fin P.length, linearOffsetPoly (centeredOffsets P i) = 0 := by
  simp_rw [linearOffsetPoly, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : (∑ r : Fin n, ∑ i : Fin P.length,
      MvPolynomial.C (centeredOffsets P i r) * MvPolynomial.X r) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum]
    have hcoord : ∑ i : Fin P.length, centeredOffsets P i r = 0 := by
      have h := congrFun (congrArg WithLp.ofLp (sum_centeredOffsets_eq_zero hP)) r
      simpa using h
    rw [hcoord, map_zero, zero_mul]
  rw [hzero, mul_zero]

private lemma totalDegree_prod_linear_add_const_le {m : ℕ}
    (L : Fin m → MvPolynomial (Fin n) ℝ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (c : Fin m → ℝ) (t : Finset (Fin m)) :
    (∏ i ∈ t, (L i + MvPolynomial.C (c i))).totalDegree ≤ t.card := by
  calc (∏ i ∈ t, (L i + MvPolynomial.C (c i))).totalDegree
      ≤ ∑ i ∈ t, (L i + MvPolynomial.C (c i)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i ∈ t, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hL i) (by simp))
    _ = t.card := by simp

private lemma sum_powersetCard_two_eq {α R : Type*} [CommRing R]
    (s : Finset α) (f : α → R) :
    2 * (∑ u ∈ s.powersetCard 2, ∏ i ∈ u, f i) + ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (∅ : Finset α).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    rw [h0]
    simp
  | @insert a s has ih =>
    rw [Finset.powersetCard_succ_insert has 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_image] at hu2
      obtain ⟨v, _, rfl⟩ := hu2
      exact has ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self a v))
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset α)) := by
      intro u hu v hv huv
      have hau : a ∉ u := fun h ↦ has ((Finset.mem_powersetCard.mp hu).1 h)
      have hav : a ∉ v := fun h ↦ has ((Finset.mem_powersetCard.mp hv).1 h)
      have := congrArg (fun t ↦ t.erase a) huv
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this
    have hcard1 : ∑ u ∈ s.powersetCard 1, ∏ i ∈ insert a u, f i = f a * ∑ i ∈ s, f i := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ has (h ▸ hi)
      rw [Finset.prod_insert (by simp [hai]), Finset.prod_singleton]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, hcard1, Finset.sum_insert has,
      Finset.sum_insert has]
    linear_combination ih

private lemma finiteProd_centroid_eq_eval (P : List (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    finiteProd P (centroidVec P + y) =
      MvPolynomial.eval (⇑y)
        (∏ i : Fin P.length,
          (normSqPoly n + (linearOffsetPoly (centeredOffsets P i) +
            MvPolynomial.C (‖centeredOffsets P i‖ ^ 2)))) := by
  rw [finiteProd_eq_fin_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : centroidVec P + y - P[i] = y - centeredOffsets P i := by
    rw [centeredOffsets_def]
    abel
  rw [hsub, map_add, map_add, eval_normSqPoly, eval_linearOffsetPoly, MvPolynomial.eval_C,
    norm_sub_sq_real]
  ring

private lemma prod_centered_decomp {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    let m := P.length
    let A : MvPolynomial (Fin n) ℝ := normSqPoly n
    let L : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ linearOffsetPoly (centeredOffsets P i)
    let C : Fin m → ℝ := fun i ↦ ‖centeredOffsets P i‖ ^ 2
    let B : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ L i + MvPolynomial.C (C i)
    (∏ i : Fin m, (A + B i)) =
      A ^ m + MvPolynomial.C (∑ i : Fin m, C i) * A ^ (m - 1) +
        ∑ k ∈ Finset.Ico 2 (m + 1),
          (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) *
            A ^ (m - k) := by
  classical
  intro m A L C B
  have hm_pos : 1 ≤ m := List.length_pos_of_ne_nil hP
  have hprod : (∏ i : Fin m, (A + B i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ i ∈ t, B i) * A ^ (m - t.card) := by
    simp_rw [add_comm A (B _)]
    rw [Finset.prod_add B (fun _ ↦ A) Finset.univ]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht),
      Finset.card_univ, Fintype.card_fin]
  have hpart : ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
      (∏ i ∈ t, B i) * A ^ (m - t.card) =
      ∑ k ∈ Finset.Ico 0 (m + 1),
        ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          (∏ i ∈ t, B i) * A ^ (m - t.card) := by
    rw [Nat.Ico_zero_eq_range]
    have hfw := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m)).powerset)
      (t := Finset.range (m + 1))
      (g := Finset.card)
      (fun t _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ t).trans_eq (Fintype.card_fin m))))
      (fun t ↦ (∏ i ∈ t, B i) * A ^ (m - t.card))
    rw [← hfw]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.powersetCard_eq_filter]
  rw [hprod, hpart]
  let g : ℕ → MvPolynomial (Fin n) ℝ := fun k ↦
    ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (∏ i ∈ t, B i) * A ^ (m - k)
  have hsum_eq : (∑ k ∈ Finset.Ico 0 (m + 1),
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (∏ i ∈ t, B i) * A ^ (m - t.card)) =
      ∑ k ∈ Finset.Ico 0 (m + 1), g k := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.mp ht).2]
  rw [hsum_eq, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m) g,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1) g]
  have hg0 : g 0 = A ^ m := by
    simp [g]
  have hg1 : g 1 = MvPolynomial.C (∑ i : Fin m, C i) * A ^ (m - 1) := by
    simp only [g, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
      Finset.prod_singleton, ← Finset.sum_mul]
    have hsumB : ∑ i : Fin m, B i = MvPolynomial.C (∑ i : Fin m, C i) := by
      simp only [B, Finset.sum_add_distrib, ← map_sum]
      rw [sum_linearOffsetPoly_eq_zero hP, zero_add]
    rw [hsumB]
  have hg_rest : ∑ k ∈ Finset.Ico 2 (m + 1), g k =
      ∑ k ∈ Finset.Ico 2 (m + 1),
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) * A ^ (m - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, Finset.sum_mul]
  rw [hg0, hg1, hg_rest, add_assoc]

private lemma totalDegree_Ico_term_le {m k : ℕ}
    (B : Fin m → MvPolynomial (Fin n) ℝ) (hB : ∀ i, (B i).totalDegree ≤ 1)
    (A : MvPolynomial (Fin n) ℝ) (hA : A.totalDegree ≤ 2)
    (hk_le : k ≤ m) :
    ((∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) *
      A ^ (m - k)).totalDegree ≤ 2 * m - k := by
  calc ((∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) *
        A ^ (m - k)).totalDegree
      ≤ (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i).totalDegree +
          (A ^ (m - k)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ k + (m - k) * 2 := by
        refine add_le_add (MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_) ?_
        · calc (∏ i ∈ t, B i).totalDegree
              ≤ ∑ i ∈ t, (B i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
            _ ≤ ∑ _i ∈ t, 1 := Finset.sum_le_sum fun i _ ↦ hB i
            _ = k := by simp [(Finset.mem_powersetCard.mp ht).2]
        · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hA)
    _ = 2 * m - k := by omega

/-- **Centroid expansion (first part)** (`prop:centroid-expansion`): recentering `F_P` at the
centroid `p̄` eliminates the degree `2m - 1` term, leaving `F_P(p̄ + y) = ‖y‖^(2m) + Q̃(y)` with
`deg Q̃ ≤ 2m - 2`. -/
theorem finiteProd_centroid_expansion {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ 2 * P.length - 2 ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        finiteProd P (centroidVec P + y) = ‖y‖ ^ (2 * P.length) + MvPolynomial.eval (⇑y) Q := by
  classical
  let m := P.length
  have hm_pos : 1 ≤ m := List.length_pos_of_ne_nil hP
  let A : MvPolynomial (Fin n) ℝ := normSqPoly n
  let L : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ linearOffsetPoly (centeredOffsets P i)
  let C : Fin m → ℝ := fun i ↦ ‖centeredOffsets P i‖ ^ 2
  let B : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ L i + MvPolynomial.C (C i)
  have hB : ∀ i, (B i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_linearOffsetPoly_le _) (by simp))
  let Q : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (∑ i : Fin m, C i) * A ^ (m - 1) +
      ∑ k ∈ Finset.Ico 2 (m + 1),
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) * A ^ (m - k)
  refine ⟨Q, ?_, fun y ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (MvPolynomial.C (∑ i : Fin m, C i) * A ^ (m - 1)).totalDegree
          ≤ (MvPolynomial.C (∑ i : Fin m, C i) : MvPolynomial (Fin n) ℝ).totalDegree +
              (A ^ (m - 1)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + (m - 1) * A.totalDegree :=
            add_le_add (le_of_eq (MvPolynomial.totalDegree_C _)) (MvPolynomial.totalDegree_pow _ _)
        _ ≤ (m - 1) * 2 := by
            rw [zero_add]
            exact Nat.mul_le_mul_left _ totalDegree_normSqPoly_le
        _ = 2 * m - 2 := by omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      exact (totalDegree_Ico_term_le B hB A totalDegree_normSqPoly_le (by omega)).trans
        (by omega)
  · rw [finiteProd_centroid_eq_eval, prod_centered_decomp hP, map_add, map_add, map_pow,
      eval_normSqPoly, ← pow_mul, mul_comm 2 m, add_assoc]
    congr 1
    exact (map_add (MvPolynomial.eval (⇑y)) _ _).symm

/-- **Centroid expansion (second part)** (`prop:centroid-expansion`): when `m ≥ 2`, the
degree `2m - 2` term of `F_P(p̄ + y)` is `‖y‖^(2m - 4) (σ_P ‖y‖² - 2 yᵀ M_P y)`. -/
theorem finiteProd_centroid_moment_expansion {P : List (EuclideanSpace ℝ (Fin n))}
    (hm : 2 ≤ P.length) :
    ∃ R : MvPolynomial (Fin n) ℝ, R.totalDegree ≤ 2 * P.length - 3 ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        finiteProd P (centroidVec P + y) =
          ‖y‖ ^ (2 * P.length) +
            ‖y‖ ^ (2 * P.length - 4) *
              (Matrix.trace (secondMomentMatrix P) * ‖y‖ ^ 2 -
                2 * (WithLp.ofLp y ⬝ᵥ (secondMomentMatrix P *ᵥ WithLp.ofLp y))) +
            MvPolynomial.eval (⇑y) R := by
  classical
  let m := P.length
  have hP : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  let A : MvPolynomial (Fin n) ℝ := normSqPoly n
  let L : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ linearOffsetPoly (centeredOffsets P i)
  let C : Fin m → ℝ := fun i ↦ ‖centeredOffsets P i‖ ^ 2
  let B : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ L i + MvPolynomial.C (C i)
  have hB : ∀ i, (B i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_linearOffsetPoly_le _) (by simp))
  have hdecomp := prod_centered_decomp hP
  let g : ℕ → MvPolynomial (Fin n) ℝ := fun k ↦
    (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ t, B i) * A ^ (m - k)
  have hsplit : ∑ k ∈ Finset.Ico 2 (m + 1), g k =
      g 2 + ∑ k ∈ Finset.Ico 3 (m + 1), g k :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < m + 1) g
  let corr2 : MvPolynomial (Fin n) ℝ :=
    ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
      ((∏ i ∈ t, B i) - ∏ i ∈ t, L i)
  have hB2_eq : ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, B i =
      (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, L i) + corr2 := by
    dsimp [corr2]
    rw [Finset.sum_sub_distrib, add_sub_cancel]
  have hL2_eq : ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, L i =
      MvPolynomial.C (-1 / 2 : ℝ) * ∑ i : Fin m, L i ^ 2 := by
    have hid := sum_powersetCard_two_eq (Finset.univ : Finset (Fin m)) L
    rw [sum_linearOffsetPoly_eq_zero hP, zero_pow two_ne_zero] at hid
    have hid' : (2 : MvPolynomial (Fin n) ℝ) *
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, L i) =
        -(∑ i : Fin m, L i ^ 2) := eq_neg_of_add_eq_zero_left hid
    calc ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, L i
        = MvPolynomial.C (1 / 2 : ℝ) * ((2 : MvPolynomial (Fin n) ℝ) *
            (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ i ∈ t, L i)) := by
            rw [← mul_assoc, ← map_ofNat MvPolynomial.C 2, ← map_mul]
            norm_num
      _ = MvPolynomial.C (1 / 2 : ℝ) * (-(∑ i : Fin m, L i ^ 2)) := by rw [hid']
      _ = MvPolynomial.C (-1 / 2 : ℝ) * ∑ i : Fin m, L i ^ 2 := by
            rw [mul_neg, ← neg_mul, ← map_neg]
            norm_num
  have hcorr2_deg : corr2.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_
    have ht_card : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
    have hprod_t : ∏ i ∈ t, B i = (∏ i ∈ t, L i) +
        ∑ u ∈ t.powerset.erase t, (∏ i ∈ u, L i) * ∏ i ∈ t \ u, MvPolynomial.C (C i) := by
      have h1 := Finset.prod_add L (fun i ↦ MvPolynomial.C (C i)) t
      have h2 := (Finset.add_sum_erase t.powerset
        (fun u ↦ (∏ i ∈ u, L i) * ∏ i ∈ t \ u, MvPolynomial.C (C i))
        (Finset.mem_powerset.mpr Subset.rfl)).symm
      rw [h1, h2]
      simp
    rw [hprod_t, add_sub_cancel_left]
    refine MvPolynomial.totalDegree_finsetSum_le fun u hu ↦ ?_
    obtain ⟨hut_ne, hut⟩ := Finset.mem_erase.mp hu
    have hu_ssub : u ⊂ t := ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hut, hut_ne⟩
    have hu_lt : u.card < 2 := ht_card ▸ Finset.card_lt_card hu_ssub
    calc ((∏ i ∈ u, L i) * ∏ i ∈ t \ u, MvPolynomial.C (C i)).totalDegree
        ≤ (∏ i ∈ u, L i).totalDegree + (∏ i ∈ t \ u, MvPolynomial.C (C i)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (∑ i ∈ u, (L i).totalDegree) + ∑ i ∈ t \ u, (MvPolynomial.C (C i)).totalDegree :=
          add_le_add (MvPolynomial.totalDegree_finsetProd _ _)
            (MvPolynomial.totalDegree_finsetProd _ _)
      _ ≤ u.card + 0 := by
          refine add_le_add ?_ (Nat.le_of_eq (Finset.sum_eq_zero fun i _ ↦ by simp))
          calc ∑ i ∈ u, (L i).totalDegree
              ≤ ∑ _i ∈ u, 1 := Finset.sum_le_sum fun i _ ↦ totalDegree_linearOffsetPoly_le _
            _ = u.card := by simp
      _ ≤ 1 := by omega
  let main2 : MvPolynomial (Fin n) ℝ :=
    (MvPolynomial.C (∑ i : Fin m, C i) * A + MvPolynomial.C (-1 / 2 : ℝ) * ∑ i : Fin m, L i ^ 2) *
      A ^ (m - 2)
  let R : MvPolynomial (Fin n) ℝ :=
    corr2 * A ^ (m - 2) + ∑ k ∈ Finset.Ico 3 (m + 1), g k
  have hpoly_eq : (∏ i : Fin m, (A + B i)) = A ^ m + main2 + R := by
    have hA_pow : A ^ (m - 1) = A * A ^ (m - 2) := by
      rw [← pow_succ', show (m - 2) + 1 = m - 1 by omega]
    change (∏ i : Fin m, (A + B i)) = A ^ m + main2 + R
    rw [hdecomp]
    change A ^ m + MvPolynomial.C (∑ i : Fin m, C i) * A ^ (m - 1) +
        ∑ k ∈ Finset.Ico 2 (m + 1), g k = A ^ m + main2 + R
    rw [hsplit]
    have hg2 : g 2 = (MvPolynomial.C (-1 / 2 : ℝ) * ∑ i : Fin m, L i ^ 2) * A ^ (m - 2) +
        corr2 * A ^ (m - 2) := by
      dsimp [g]
      rw [hB2_eq, hL2_eq, add_mul]
    rw [hg2, hA_pow]
    dsimp [main2, R]
    ring
  refine ⟨R, ?_, fun y ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (corr2 * A ^ (m - 2)).totalDegree
          ≤ corr2.totalDegree + (A ^ (m - 2)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + (m - 2) * A.totalDegree :=
            add_le_add hcorr2_deg (MvPolynomial.totalDegree_pow _ _)
        _ ≤ 1 + (m - 2) * 2 :=
            add_le_add le_rfl (Nat.mul_le_mul_left _ totalDegree_normSqPoly_le)
        _ = 2 * m - 3 := by omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      exact (totalDegree_Ico_term_le B hB A totalDegree_normSqPoly_le (by omega)).trans
        (by omega)
  · rw [finiteProd_centroid_eq_eval, hpoly_eq, map_add, map_add, map_pow, eval_normSqPoly,
      ← pow_mul, mul_comm 2 m]
    congr 1
    congr 1
    dsimp [main2]
    rw [map_mul, map_add, map_mul, MvPolynomial.eval_C, eval_normSqPoly, map_mul,
      MvPolynomial.eval_C, map_sum, map_pow, eval_normSqPoly, ← pow_mul,
      show 2 * (m - 2) = m * 2 - 4 by omega, mul_comm (‖y‖ ^ (m * 2 - 4))]
    congr 1
    rw [trace_secondMomentMatrix, dotProduct_secondMomentMatrix_mulVec]
    have hL_sum : ∑ i : Fin m, MvPolynomial.eval (⇑y) (L i ^ 2) =
        4 * ∑ i : Fin m, ⟪y, centeredOffsets P i⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, eval_linearOffsetPoly]
      ring
    rw [hL_sum]
    ring

/-- **High-level consequences for finite products** (`cor:finite-products-high-levels`): for every
nonempty finite list `P` in `ℝⁿ`, `C(F_P)` is nonempty and compact (hence bounded), `K_{F_P}` is
compact, `γ(F_P)` is finite and attained, `h_max(F_P)` is finite and attained whenever `K_{F_P}` is
nonempty, and for every `c > max(h_max(F_P), γ(F_P))` the sublevel `{F_P ≤ c}` is compact and
convex with nonempty interior and `F_P⁻¹(c)` is a compact regular `C²` hypersurface equal to
`∂{F_P ≤ c}` (nonempty for `n ≥ 1`, connected for `n ≥ 2`). -/
theorem finiteProd_high_level_consequences {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    (criticalSet (finiteProd P)).Nonempty ∧
      IsCompact (criticalSet (finiteProd P)) ∧
      IsCompact (hessPosCompl (finiteProd P)) ∧
      ((hessPosCompl (finiteProd P)).Nonempty →
        ∃ h : ℝ, ∃ x ∈ hessPosCompl (finiteProd P), finiteProd P x = h ∧
          hMax (finiteProd P) = (h : EReal) ∧
          ∀ y ∈ hessPosCompl (finiteProd P), finiteProd P y ≤ h) ∧
      (∃ γ : ℝ, criticalSup (finiteProd P) = (γ : EReal) ∧
        ∀ y ∈ criticalSet (finiteProd P), finiteProd P y ≤ γ) ∧
      ∀ {c : ℝ}, max (hMax (finiteProd P)) (criticalSup (finiteProd P)) < (c : EReal) →
        IsCompact {x | finiteProd P x ≤ c} ∧
        Convex ℝ {x | finiteProd P x ≤ c} ∧
        (interior {x | finiteProd P x ≤ c}).Nonempty ∧
        IsCompact (finiteProd P ⁻¹' {c}) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (finiteProd P) c ∧
        finiteProd P ⁻¹' {c} = frontier {x | finiteProd P x ≤ c} ∧
        (1 ≤ n → (finiteProd P ⁻¹' {c}).Nonempty) ∧
        (2 ≤ n → IsConnected (finiteProd P ⁻¹' {c})) := by
  obtain ⟨hc_ne, hc_cpt, hK_cpt, hγ, hlevels⟩ :=
    highLevelConsequences (contDiff_finiteProd P) (isNormCoercive_finiteProd hP)
      (isBounded_hessPosCompl_finiteProd hP)
  refine ⟨hc_ne, hc_cpt, hK_cpt, ?_, hγ, hlevels⟩
  intro hKne
  exact exists_mem_hessPosCompl_eq_hMax (contDiff_finiteProd (m := 2) P).continuous hKne hK_cpt

/-- Every level `F_P⁻¹(c)` above `criticalSup (finiteProd P)` is an `(n - 1)`-dimensional `C²`
manifold with respect to `TauCeti.regularLevelChartedSpace`. -/
theorem isManifold_regularLevel_finiteProd (P : List (EuclideanSpace ℝ (Fin n))) {c : ℝ}
    (hc : criticalSup (finiteProd P) < (c : EReal)) :
    let hreg := isRegularValue_of_criticalSup_lt hc
    let hfm : ∀ x, finiteProd P x = c →
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 (finiteProd P) x :=
      fun _ _ ↦ (contDiff_finiteProd P).contDiffAt.contMDiffAt
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]
    let _ := TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le (by norm_num)) hreg hn
    IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) 2
      {x : EuclideanSpace ℝ (Fin n) // finiteProd P x = c} :=
  isManifold_regularLevel_of_highLevel (contDiff_finiteProd P) hc

/-- The inclusion `{x : ℝⁿ // F_P(x) = c} → ℝⁿ` for `c > criticalSup (finiteProd P)` is a `C²`
smooth embedding with respect to `TauCeti.regularLevelChartedSpace`. -/
theorem isSmoothEmbedding_regularLevel_finiteProd (P : List (EuclideanSpace ℝ (Fin n))) {c : ℝ}
    (hc : criticalSup (finiteProd P) < (c : EReal)) :
    let hreg := isRegularValue_of_criticalSup_lt hc
    let hfm : ∀ x, finiteProd P x = c →
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 (finiteProd P) x :=
      fun _ _ ↦ (contDiff_finiteProd P).contDiffAt.contMDiffAt
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]
    let _ := TauCeti.regularLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le (by norm_num)) hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
      (Subtype.val :
        {x : EuclideanSpace ℝ (Fin n) // finiteProd P x = c} → EuclideanSpace ℝ (Fin n)) :=
  isSmoothEmbedding_regularLevel_of_highLevel (contDiff_finiteProd P) hc

end FiniteProducts

end Papers.arxiv_2606_00316

end
