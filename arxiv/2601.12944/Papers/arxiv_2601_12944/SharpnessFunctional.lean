module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.SharpnessTest1D

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sharpness of the Functional Constants $C_u = 3$ and $9$

Proves that the constants $C_u = 3$ in Proposition 3 (`\eqref{eq:A-upper-three-D}`) and $9$ in
Lemma 5 (`\eqref{eq:grad-four-upper-nine-D}`) are sharp
in every positive dimension `0 < finrank ℝ E`, together with the one-step endpoint corollary
showing that `D + δ * A < 0` can occur for every `δ < -(1 / 3 : ℝ)` (`arXiv:2601.12944v3`).

## Main declarations

- `exists_sharpness_upper_bound_three`: sharpness of $C_u = 3$ in every positive dimension.
- `exists_sharpness_grad_four_nine`: sharpness of $9$ in every positive dimension.
- `sharpness_functional_endpoint_three`: endpoint violation `D + δ * A < 0` for `δ < -(1 / 3 : ℝ)`.

## Source correspondence

- `mm.tex`, Section 4:
  - Proposition 3 (`mm.tex:913, 985-1287`): `exists_sharpness_upper_bound_three`.
  - Lemma 5 (`mm.tex:1299, 1346-1379`): `exists_sharpness_grad_four_nine`.
  - Remark (`mm.tex:1407-1425`): `sharpness_functional_endpoint_three`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section MultiDimLifting

private lemma sq_deriv_div_eq_four_sq_deriv_sqrt {u : ℝ → ℝ} {x : ℝ}
    (hu_diff : DifferentiableAt ℝ u x) (hu_pos : 0 < u x) :
    (deriv u x) ^ 2 / u x = 4 * (deriv (fun y : ℝ ↦ √(u y)) x) ^ 2 := by
  have hd : HasDerivAt (fun y : ℝ ↦ √(u y)) (deriv u x / (2 * √(u x))) x := by
    simpa [div_eq_mul_inv, mul_comm] using hu_diff.hasDerivAt.sqrt hu_pos.ne'
  rw [hd.deriv, div_pow, mul_pow, Real.sq_sqrt hu_pos.le]; field_simp [hu_pos.ne']; ring

private def coord0CLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 1))).comp
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap

private def tailProjCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun j : Fin m ↦ ContinuousLinearMap.proj (R := ℝ) j.succ).comp
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap)

private lemma coord0CLM_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coord0CLM m x = x.ofLp 0 := rfl
private lemma tailProjCLM_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    (tailProjCLM m x).ofLp j = x.ofLp j.succ := rfl

private lemma norm_sq_eq_coord0_add_tailProj (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = (coord0CLM m x) ^ 2 + ‖tailProjCLM m x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, coord0CLM_apply, tailProjCLM_apply]

private lemma abs_coord0CLM_le (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |coord0CLM m x| ≤ ‖x‖ := le_of_sq_le_sq
  (by rw [sq_abs, norm_sq_eq_coord0_add_tailProj]; linarith [sq_nonneg ‖tailProjCLM m x‖])
  (norm_nonneg x)

private lemma norm_tailProjCLM_le (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖tailProjCLM m x‖ ≤ ‖x‖ := le_of_sq_le_sq
  (by rw [norm_sq_eq_coord0_add_tailProj]; linarith [sq_nonneg (coord0CLM m x)]) (norm_nonneg x)

private lemma coord0CLM_basisFun_zero (m : ℕ) :
    coord0CLM m (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) = 1 := by
  simp [coord0CLM_apply, EuclideanSpace.basisFun_apply]

private lemma coord0CLM_basisFun_succ (m : ℕ) (j : Fin m) :
    coord0CLM m (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) = 0 := by
  rw [coord0CLM_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)]

private lemma tailProjCLM_basisFun_zero (m : ℕ) :
    tailProjCLM m (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) = 0 := by
  refine PiLp.ext fun k ↦ ?_
  rw [tailProjCLM_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k)]; rfl

private lemma tailProjCLM_basisFun_succ (m : ℕ) (j : Fin m) :
    tailProjCLM m (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) =
      EuclideanSpace.basisFun (Fin m) ℝ j := by
  refine PiLp.ext fun k ↦ ?_
  rw [tailProjCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  simp only [PiLp.single_apply, Fin.succ_inj]

private def prodGauss (m : ℕ) (L : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-(1 / (2 * L ^ 2)) * ‖y‖ ^ 2)
private def prodTest (u : ℝ → ℝ) (m : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  u (coord0CLM m x) * prodGauss m L (tailProjCLM m x)
private lemma prodGauss_pos (m : ℕ) (L : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    0 < prodGauss m L y := Real.exp_pos _
private lemma prodTest_pos {u : ℝ → ℝ} (hu : ∀ t, 0 < u t) (m : ℕ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : 0 < prodTest u m L x :=
  mul_pos (hu _) (prodGauss_pos m L _)
private lemma contDiff_prodGauss (m : ℕ) (L : ℝ) : ContDiff ℝ ⊤ (prodGauss m L) :=
  ((contDiff_norm_sq ℝ).const_smul (-(1 / (2 * L ^ 2)))).exp
private lemma contDiff_prodTest {u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) (m : ℕ) (L : ℝ) :
    ContDiff ℝ ⊤ (prodTest u m L) :=
  (hu.comp (coord0CLM m).contDiff).mul ((contDiff_prodGauss m L).comp (tailProjCLM m).contDiff)

private lemma lineDeriv_eq_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) {φ : ℝ → ℝ} {ψ : ℝ}
    (hφ : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (φ s) s) (hψ : HasDerivAt φ ψ 0) :
    fderiv ℝ f x v = φ 0 ∧ iteratedFDeriv ℝ 2 f x ![v, v] = ψ := by
  have hf1 := hf.differentiable (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ x + t • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hfd : ∀ s : ℝ, fderiv ℝ f (x + s • v) v = φ s := fun s ↦
    ((hf1 (x + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)).unique (hφ s)
  have hf' := ((hf.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  have hd_fd : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    (by simpa using hf'.hasFDerivAt : HasFDerivAt _ _ (x + (0 : ℝ) • v)).comp_hasDerivAt 0
      (hline 0)
  have hd_ev : HasDerivAt φ (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      hd_fd).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hfd s).symm)
  exact ⟨by simpa using hfd 0, by rw [iteratedFDeriv_two_apply]; exact hd_ev.unique hψ⟩

private lemma prodTest_derivs_zero {u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) (m : ℕ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0
    fderiv ℝ (prodTest u m L) x b0 = deriv u (coord0CLM m x) * prodGauss m L (tailProjCLM m x) ∧
    iteratedFDeriv ℝ 2 (prodTest u m L) x ![b0, b0] =
      deriv (deriv u) (coord0CLM m x) * prodGauss m L (tailProjCLM m x) := by
  intro b0; set x₀ := coord0CLM m x; set h := prodGauss m L (tailProjCLM m x)
  have hline : ∀ t : ℝ, prodTest u m L (x + t • b0) = u (x₀ + t) * h := fun t ↦ by
    dsimp only [b0]; simp only [prodTest, map_add, map_smul, coord0CLM_basisFun_zero,
      tailProjCLM_basisFun_zero, smul_eq_mul, mul_one, smul_zero, add_zero, x₀, h]
  have hu1 := hu.differentiable (by simp)
  have hu2 := ((hu.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).differentiable (by simp)
  have hφ : ∀ s : ℝ, HasDerivAt (fun t ↦ prodTest u m L (x + t • b0)) (deriv u (x₀ + s) * h) s :=
    fun s ↦ by
      simp_rw [hline]
      exact (((hu1 (x₀ + s)).hasDerivAt.comp_of_eq s ((hasDerivAt_id s).const_add x₀) rfl).mul_const
        h).congr_deriv (by simp)
  have hψ : HasDerivAt (fun s ↦ deriv u (x₀ + s) * h) (deriv (deriv u) x₀ * h) 0 :=
    (((hu2 x₀).hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add x₀) (by simp)).mul_const
      h).congr_deriv (by simp)
  simpa using lineDeriv_eq_iteratedFDeriv_two
    ((contDiff_prodTest hu m L).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)) x b0 hφ hψ

private lemma prodTest_derivs_succ {u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) (m : ℕ) {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    let bj := EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ
    let y := tailProjCLM m x
    fderiv ℝ (prodTest u m L) x bj =
      -(u (coord0CLM m x) * (y.ofLp j / L ^ 2) * prodGauss m L y) ∧
    iteratedFDeriv ℝ 2 (prodTest u m L) x ![bj, bj] =
      u (coord0CLM m x) * ((y.ofLp j) ^ 2 / L ^ 4 - 1 / L ^ 2) * prodGauss m L y := by
  intro bj y; set x₀ := coord0CLM m x; set c := -(1 / (2 * L ^ 2))
  have hnorm_sq : ∀ t : ℝ,
      ‖tailProjCLM m (x + t • bj)‖ ^ 2 = ‖y‖ ^ 2 + 2 * y.ofLp j * t + t ^ 2 := fun t ↦ by
    dsimp only [bj]
    rw [map_add, map_smul, tailProjCLM_basisFun_succ, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 j, one_pow, mul_one,
      real_inner_smul_right, EuclideanSpace.inner_basisFun_real]
    change ‖y‖ ^ 2 + 2 * (t * y.ofLp j) + t ^ 2 = _; ring
  have hline : ∀ t : ℝ, prodTest u m L (x + t • bj) =
      u x₀ * Real.exp (c * (‖y‖ ^ 2 + 2 * y.ofLp j * t + t ^ 2)) := fun t ↦ by
    have ht := hnorm_sq t; dsimp only [bj] at ht ⊢
    rw [prodTest, prodGauss, map_add (coord0CLM m), map_smul (coord0CLM m),
      coord0CLM_basisFun_succ, smul_eq_mul, mul_zero, add_zero, ht]
  have hpoly : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ c * (‖y‖ ^ 2 + 2 * y.ofLp j * t + t ^ 2))
      (c * (2 * y.ofLp j + 2 * s)) s := fun s ↦
    ((((hasDerivAt_id s).const_mul (2 * y.ofLp j)).const_add (‖y‖ ^ 2)).add
      (hasDerivAt_pow 2 s)).const_mul c |>.congr_deriv (by simp)
  set φ : ℝ → ℝ := fun s ↦
    u x₀ * (c * (2 * y.ofLp j + 2 * s)) * Real.exp (c * (‖y‖ ^ 2 + 2 * y.ofLp j * s + s ^ 2))
  have hφ : ∀ s : ℝ, HasDerivAt (fun t ↦ prodTest u m L (x + t • bj)) (φ s) s := fun s ↦ by
    simp_rw [hline]; exact (((hpoly s).exp).const_mul (u x₀)).congr_deriv (by dsimp only [φ]; ring)
  have hψ : HasDerivAt φ
      (u x₀ * ((y.ofLp j) ^ 2 / L ^ 4 - 1 / L ^ 2) * prodGauss m L y) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * y.ofLp j)
    have ha : HasDerivAt (fun s : ℝ ↦ u x₀ * (c * (2 * y.ofLp j + 2 * s))) (u x₀ * (2 * c)) 0 := by
      simpa only [mul_assoc] using (show HasDerivAt (fun s ↦ (u x₀ * c) * (2 * y.ofLp j + 2 * s))
        (u x₀ * (2 * c)) 0 from ((h0.const_mul (u x₀ * c)).congr_deriv (by simp; ring)))
    refine (ha.mul (hpoly 0).exp).congr_deriv ?_
    simp only [prodGauss, c]; rw [show -(1 / (2 * L ^ 2)) * (‖y‖ ^ 2 + 2 * y.ofLp j * 0 + 0 ^ 2) =
      -(1 / (2 * L ^ 2)) * ‖y‖ ^ 2 by ring]; field_simp [hL]; ring
  have hres := lineDeriv_eq_iteratedFDeriv_two
    ((contDiff_prodTest hu m L).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)) x bj hφ hψ
  refine ⟨hres.1.trans ?_, hres.2⟩
  simp only [φ, prodGauss, c]
  rw [show -(1 / (2 * L ^ 2)) * (‖y‖ ^ 2 + 2 * y.ofLp j * 0 + 0 ^ 2) =
    -(1 / (2 * L ^ 2)) * ‖y‖ ^ 2 by ring]; field_simp [hL]; ring

private lemma laplacian_prodTest {u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) (m : ℕ) {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (prodTest u m L) x = deriv (deriv u) (coord0CLM m x) * prodGauss m L (tailProjCLM m x) +
      u (coord0CLM m x) * prodGauss m L (tailProjCLM m x) *
        (‖tailProjCLM m x‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (prodTest u m L) b]
  dsimp only; rw [Fin.sum_univ_succ, (prodTest_derivs_zero hu m L x).2]
  have hterm : ∀ j : Fin m, iteratedFDeriv ℝ 2 (prodTest u m L) x ![b j.succ, b j.succ] =
      u (coord0CLM m x) * prodGauss m L (tailProjCLM m x) *
        ((tailProjCLM m x).ofLp j ^ 2 / L ^ 4 - 1 / L ^ 2) := fun j ↦ by
    rw [(prodTest_derivs_succ hu m hL x j).2]; ring
  have hnorm : ∑ j : Fin m, (tailProjCLM m x).ofLp j ^ 2 = ‖tailProjCLM m x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_div, hnorm, mul_one_div]

private lemma norm_grad_sq_div_prodTest {u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u)
    (hu_pos : ∀ t, 0 < u t) (m : ℕ) {L : ℝ} (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖∇ (prodTest u m L) x‖ ^ 2 / prodTest u m L x =
      ((deriv u (coord0CLM m x)) ^ 2 / u (coord0CLM m x)) * prodGauss m L (tailProjCLM m x) +
        u (coord0CLM m x) * prodGauss m L (tailProjCLM m x) * (‖tailProjCLM m x‖ ^ 2 / L ^ 4) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hnorm_grad : ‖∇ (prodTest u m L) x‖ ^ 2 =
      ((deriv u (coord0CLM m x)) ^ 2 + (u (coord0CLM m x)) ^ 2 * (‖tailProjCLM m x‖ ^ 2 / L ^ 4)) *
        (prodGauss m L (tailProjCLM m x)) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (∇ (prodTest u m L) x)]
    simp_rw [inner_gradient_right, starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ, (prodTest_derivs_zero hu m L x).1]
    have hterm : ∀ j : Fin m, (fderiv ℝ (prodTest u m L) x (b j.succ)) ^ 2 =
        (u (coord0CLM m x)) ^ 2 * (prodGauss m L (tailProjCLM m x)) ^ 2 / L ^ 4 *
          (tailProjCLM m x).ofLp j ^ 2 := fun j ↦ by
      rw [(prodTest_derivs_succ hu m hL x j).1]; ring
    have hnorm : ∑ j : Fin m, (tailProjCLM m x).ofLp j ^ 2 = ‖tailProjCLM m x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum, hnorm]; ring
  rw [hnorm_grad, prodTest]
  field_simp [(hu_pos (coord0CLM m x)).ne', (prodGauss_pos m L (tailProjCLM m x)).ne']

private lemma prodTest_sqrt_hessian_exp_bound {ε : ℝ} (hε : 0 < ε) (m : ℕ) {L : ℝ} (hL : 0 < L) :
    let U := prodTest (uEps ε) m L
    ∃ C a : ℝ, 0 < a ∧ ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      U x * ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) x‖ ^ 2 ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
  intro U; obtain ⟨⟨M, hM, hMu⟩, ⟨Mv, _, hMsqrt⟩⟩ := uEps_and_sqrt_decay_bounds hε
  set v : ℝ → ℝ := fun t ↦ √(uEps ε t)
  have hv_cd : ContDiff ℝ ⊤ v := (contDiff_uEps hε).sqrt fun t ↦ (uEps_pos hε t).ne'
  have hv1 := hv_cd.differentiable (by simp)
  have hv2 := ((hv_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).differentiable (by simp)
  set T0 := coord0CLM m; set T := tailProjCLM m
  set a_fn : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ v (T0 x)
  set c' : ℝ := 1 / (4 * L ^ 2); have hc' : 0 < c' := by positivity
  set b_fn : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ Real.exp (-c' * ‖T x‖ ^ 2)
  have hsqrt_eq : (fun w ↦ √(U w)) = fun w ↦ a_fn w * b_fn w := by
    ext w; have hsq : b_fn w ^ 2 = prodGauss m L (T w) := by
      dsimp only [b_fn, prodGauss, c']; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [show U w = (v (T0 w) * b_fn w) ^ 2 by
      dsimp only [U, prodTest, v]; rw [mul_pow, Real.sq_sqrt (uEps_pos hε _).le, hsq],
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  have ha_cd : ContDiff ℝ 2 a_fn := (hv_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).comp T0.contDiff
  have hb_cd : ContDiff ℝ 2 b_fn :=
    (((contDiff_norm_sq ℝ).comp T.contDiff).const_smul (-c')).exp.of_le le_top
  have hDa_fd : ∀ x, HasFDerivAt a_fn (deriv v (T0 x) • T0) x := fun x ↦
    (hv1 (T0 x)).hasDerivAt.comp_hasFDerivAt x T0.hasFDerivAt
  have hDa_norm : ∀ x, ‖fderiv ℝ a_fn x‖ ≤ Mv * Real.exp (-(T0 x) ^ 2 / 4) := fun x ↦ by
    rw [(hDa_fd x).fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMsqrt (T0 x)).2.1 (abs_coord0CLM_le m w) (abs_nonneg _) (by positivity)
  have hD2a_norm : ∀ x, ‖iteratedFDeriv ℝ 2 a_fn x‖ ≤ Mv * Real.exp (-(T0 x) ^ 2 / 4) := fun x ↦ by
    have h_inner := (hv2 (T0 x)).hasDerivAt.comp_hasFDerivAt x T0.hasFDerivAt
    have h_d2 : HasFDerivAt (fderiv ℝ a_fn) ((deriv (deriv v) (T0 x) • T0).smulRight T0) x := by
      rw [show fderiv ℝ a_fn = fun y ↦ deriv v (T0 y) • T0 from funext fun y ↦ (hDa_fd y).fderiv]
      exact (h_inner.smul (hasFDerivAt_const T0 x)).congr_fderiv (by ext w z; simp)
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m2 ↦ ?_
    simp only [iteratedFDeriv_two_apply, h_d2.fderiv, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Fin.prod_univ_two, abs_mul]
    exact (mul_le_mul (mul_le_mul (hMsqrt (T0 x)).2.2 (abs_coord0CLM_le m (m2 0))
      (abs_nonneg _) (by positivity)) (abs_coord0CLM_le m (m2 1)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  let L_T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ (innerSL ℝ (T y)).comp T
        map_add' := fun _ _ ↦ by ext w; simp
        map_smul' := fun _ _ ↦ by ext w; simp [RingHom.id_apply] } 1 fun y ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun w ↦ ?_
      simpa [Real.norm_eq_abs] using (abs_real_inner_le_norm (T y) (T w)).trans
        (mul_le_mul (norm_tailProjCLM_le m y) (norm_tailProjCLM_le m w) (norm_nonneg _)
          (norm_nonneg _))
  have hL_T_apply : ∀ y w, L_T y w = ⟪T y, T w⟫_ℝ := fun y w ↦ by
    simp [L_T, LinearMap.mkContinuous_apply, innerSL_apply_apply]
  have hDb_fd : ∀ x, HasFDerivAt b_fn ((-2 * c' * b_fn x) • L_T x) x := fun x ↦ by
    have hnsq := (T.hasFDerivAt (x := x)).norm_sq.const_smul (-c')
    rw [show (-c') • (2 • ((innerSL ℝ (T x)).comp T)) = (-2 * c') • L_T x by
      ext w; simp [hL_T_apply, innerSL_apply_apply]; ring] at hnsq
    simpa [b_fn, smul_smul, mul_comm, mul_assoc] using hnsq.exp
  set Mb : ℝ := max 1 (max (2 * c' + 4) (10 * c'))
  have hb_exp_le : ∀ x, b_fn x ≤ Real.exp (-(c' / 2) * ‖T x‖ ^ 2) := fun x ↦
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖T x‖])
  have h1Tx : ∀ x, ‖T x‖ ^ 2 * b_fn x ≤ (2 / c') * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) := fun x ↦ by
    have h1 := norm_pow_even_mul_exp_neg_le (E := EuclideanSpace ℝ (Fin m)) 1 hc' (T x)
    simp only [Nat.factorial_one, pow_one] at h1; simpa [b_fn] using h1
  have hTb_le : ∀ x, ‖T x‖ * b_fn x ≤ (1 + 2 / c') * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) := fun x ↦ by
    have hle : ‖T x‖ * b_fn x ≤ b_fn x + ‖T x‖ ^ 2 * b_fn x := by
      have : ‖T x‖ ≤ 1 + ‖T x‖ ^ 2 := by nlinarith [sq_nonneg (‖T x‖ - 1)]
      nlinarith [Real.exp_pos (-c' * ‖T x‖ ^ 2)]
    linarith [hb_exp_le x, h1Tx x]
  have hDb_norm : ∀ x, ‖fderiv ℝ b_fn x‖ ≤ Mb * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) := fun x ↦ by
    rw [(hDb_fd x).fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hL_T_apply, Real.norm_eq_abs, abs_mul,
      abs_mul, show |-2 * c'| = 2 * c' by rw [abs_of_nonpos (by linarith)]; ring,
      abs_of_pos (Real.exp_pos _)]
    have hin : |⟪T x, T w⟫_ℝ| ≤ ‖T x‖ * ‖w‖ := (abs_real_inner_le_norm (T x) (T w)).trans
      (mul_le_mul_of_nonneg_left (norm_tailProjCLM_le m w) (norm_nonneg _))
    have hMb1 : 2 * c' * (1 + 2 / c') ≤ Mb := by
      rw [show 2 * c' * (1 + 2 / c') = 2 * c' + 4 by field_simp [hc'.ne']; ring]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h1 := (mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * c' * b_fn x)).trans_eq
      (by ring : _ = 2 * c' * (‖T x‖ * b_fn x) * ‖w‖)
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hTb_le x)
      (by positivity)) (norm_nonneg _))).trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMb1 (Real.exp_pos _).le)
        (norm_nonneg _)))
  have hD2b_norm : ∀ x, ‖iteratedFDeriv ℝ 2 b_fn x‖ ≤ Mb * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) :=
    fun x ↦ by
      have hc_fd : HasFDerivAt (fun y ↦ -2 * c' * b_fn y) ((4 * c' ^ 2 * b_fn x) • L_T x) x :=
        ((hDb_fd x).const_smul (-2 * c')).congr_fderiv (by ext w; simp; ring)
      have h_d2 : HasFDerivAt (fderiv ℝ b_fn)
          ((-2 * c' * b_fn x) • L_T + ((4 * c' ^ 2 * b_fn x) • L_T x).smulRight (L_T x)) x := by
        rw [show fderiv ℝ b_fn = fun y ↦ (-2 * c' * b_fn y) • L_T y from
          funext fun y ↦ (hDb_fd y).fderiv]; exact hc_fd.smul L_T.hasFDerivAt
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m2 ↦ ?_
      simp only [iteratedFDeriv_two_apply, h_d2.fderiv, add_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hL_T_apply,
        Real.norm_eq_abs, Fin.prod_univ_two]
      have hn0 := norm_tailProjCLM_le m (m2 0); have hn1 := norm_tailProjCLM_le m (m2 1)
      have t1 : |-2 * c' * b_fn x * ⟪T (m2 0), T (m2 1)⟫_ℝ| ≤
          2 * c' * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) * (‖m2 0‖ * ‖m2 1‖) := by
        rw [abs_mul, abs_mul, show |-2 * c'| = 2 * c' by rw [abs_of_nonpos (by linarith)]; ring,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb_exp_le x) (by positivity))
          ((abs_real_inner_le_norm (T (m2 0)) (T (m2 1))).trans
            (mul_le_mul hn0 hn1 (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _) (by positivity)
      have t2 : |4 * c' ^ 2 * b_fn x * ⟪T x, T (m2 0)⟫_ℝ * ⟪T x, T (m2 1)⟫_ℝ| ≤
          8 * c' * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) * (‖m2 0‖ * ‖m2 1‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * c' ^ 2),
          abs_of_pos (Real.exp_pos _)]
        have hi0 := (abs_real_inner_le_norm (T x) (T (m2 0))).trans
          (mul_le_mul_of_nonneg_left hn0 (norm_nonneg _))
        have hi1 := (abs_real_inner_le_norm (T x) (T (m2 1))).trans
          (mul_le_mul_of_nonneg_left hn1 (norm_nonneg _))
        have h1 : 4 * c' ^ 2 * b_fn x * |⟪T x, T (m2 0)⟫_ℝ| * |⟪T x, T (m2 1)⟫_ℝ| ≤
            4 * c' ^ 2 * (‖T x‖ ^ 2 * b_fn x) * (‖m2 0‖ * ‖m2 1‖) :=
          (by gcongr : _ ≤ 4 * c' ^ 2 * b_fn x * (‖T x‖ * ‖m2 0‖) * (‖T x‖ * ‖m2 1‖)).trans_eq
            (by ring)
        exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1Tx x)
          (by positivity)) (by positivity)).trans_eq (by field_simp [hc'.ne']; ring))
      have hMb2 : 10 * c' ≤ Mb := (le_max_right _ _).trans (le_max_right _ _)
      calc |-2 * c' * b_fn x * ⟪T (m2 0), T (m2 1)⟫_ℝ +
              4 * c' ^ 2 * b_fn x * ⟪T x, T (m2 0)⟫_ℝ * ⟪T x, T (m2 1)⟫_ℝ|
          ≤ |-2 * c' * b_fn x * ⟪T (m2 0), T (m2 1)⟫_ℝ| +
              |4 * c' ^ 2 * b_fn x * ⟪T x, T (m2 0)⟫_ℝ * ⟪T x, T (m2 1)⟫_ℝ| := abs_add_le _ _
        _ ≤ (10 * c') * (Real.exp (-(c' / 2) * ‖T x‖ ^ 2) * (‖m2 0‖ * ‖m2 1‖)) := by
              linarith [t1, t2]
        _ ≤ Mb * (Real.exp (-(c' / 2) * ‖T x‖ ^ 2) * (‖m2 0‖ * ‖m2 1‖)) :=
              mul_le_mul_of_nonneg_right hMb2 (by positivity)
        _ = Mb * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) * (‖m2 0‖ * ‖m2 1‖) := by ring
  set d := min (1 / 2 : ℝ) c'; refine ⟨M * (4 * Mv * Mb) ^ 2, d, lt_min (by norm_num) hc',
    fun x ↦ ?_⟩
  have hprod := norm_iteratedFDeriv_two_mul_le ha_cd hb_cd x; rw [← hsqrt_eq] at hprod
  have hb_abs : |b_fn x| ≤ Mb * Real.exp (-(c' / 2) * ‖T x‖ ^ 2) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (hb_exp_le x).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  have hd2_le : ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) x‖ ≤
      4 * Mv * Mb * (Real.exp (-(T0 x) ^ 2 / 4) * Real.exp (-(c' / 2) * ‖T x‖ ^ 2)) := by
    have h1' := mul_le_mul (hMsqrt (T0 x)).1 (hD2b_norm x) (norm_nonneg _) (by positivity)
    have h2' := mul_le_mul (hDa_norm x) (hDb_norm x) (norm_nonneg _) (by positivity)
    have h3' := mul_le_mul (hD2a_norm x) hb_abs (abs_nonneg _) (by positivity)
    linarith
  have hd2_sq : ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) x‖ ^ 2 ≤
      (4 * Mv * Mb) ^ 2 * Real.exp (-d * ‖x‖ ^ 2) := by
    have hexp_d : (Real.exp (-(T0 x) ^ 2 / 4) * Real.exp (-(c' / 2) * ‖T x‖ ^ 2)) ^ 2 ≤
        Real.exp (-d * ‖x‖ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; rw [norm_sq_eq_coord0_add_tailProj]
      have hd1 : d ≤ 1 / 2 := min_le_left _ _; have hd2 : d ≤ c' := min_le_right _ _
      nlinarith [sq_nonneg (T0 x), sq_nonneg ‖T x‖]
    exact (pow_le_pow_left₀ (norm_nonneg _) hd2_le 2).trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hexp_d (by positivity)))
  have hU_le : U x ≤ M := by
    have hux := (le_abs_self _).trans ((hMu (T0 x)).1.trans (mul_le_of_le_one_right hM.le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (T0 x)]))))
    have hgx : prodGauss m L (T x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    exact (mul_le_mul hux hgx (prodGauss_pos m L _).le hM.le).trans_eq (mul_one M)
  exact (mul_le_mul hU_le hd2_sq (sq_nonneg _) hM.le).trans_eq (by ring)

private lemma prodTest_integrable {ε : ℝ} (hε : 0 < ε) (m : ℕ) {L : ℝ} (hL : 0 < L) :
    let U := prodTest (uEps ε) m L
    (∀ p : ℝ, 0 < p → Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (U x) ^ p) volume) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (Δ U x) ^ 2) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ Δ U x * (‖∇ U x‖ ^ 2 / U x)) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖∇ U x‖ ^ 4 / (U x) ^ 2) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      U x * ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) x‖ ^ 2) volume := by
  intro U; have hu := contDiff_uEps hε; have hU_cd : ContDiff ℝ ⊤ U := contDiff_prodTest hu m L
  have hU_pos : ∀ x, 0 < U x := prodTest_pos (uEps_pos hε) m L
  obtain ⟨⟨M, hM, hMu⟩, ⟨Mv, _, hMsqrt⟩⟩ := uEps_and_sqrt_decay_bounds hε
  set cL := 1 / (2 * L ^ 2); have hcL : 0 < cL := by positivity
  have hc1 := hu.continuous_deriv (by simp)
  have hc2 := ((hu.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).continuous_deriv (by simp)
  have hcT0 : Continuous (coord0CLM m) := (coord0CLM m).continuous
  have hcT : Continuous (tailProjCLM m) := (tailProjCLM m).continuous
  have hc_h : Continuous (fun x ↦ prodGauss m L (tailProjCLM m x)) :=
    (contDiff_prodGauss m L).continuous.comp hcT
  have hc_lap : Continuous (Δ U) := by
    rw [show Δ U = fun x ↦
        deriv (deriv (uEps ε)) (coord0CLM m x) * prodGauss m L (tailProjCLM m x) +
          uEps ε (coord0CLM m x) * prodGauss m L (tailProjCLM m x) *
            (‖tailProjCLM m x‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) from
      funext (laplacian_prodTest hu m hL.ne')]
    have hc_tail : Continuous (fun x ↦ ‖tailProjCLM m x‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) :=
      ((hcT.norm.pow 2).div_const (L ^ 4)).sub continuous_const
    exact ((hc2.comp hcT0).mul hc_h).add (((hu.continuous.comp hcT0).mul hc_h).mul hc_tail)
  have hc_q : Continuous (fun x ↦ ‖∇ U x‖ ^ 2 / U x) := by
    rw [show (fun x ↦ ‖∇ U x‖ ^ 2 / U x) = fun x ↦
        ((deriv (uEps ε) (coord0CLM m x)) ^ 2 / uEps ε (coord0CLM m x)) *
          prodGauss m L (tailProjCLM m x) +
        uEps ε (coord0CLM m x) * prodGauss m L (tailProjCLM m x) * (‖tailProjCLM m x‖ ^ 2 / L ^ 4)
      from funext (norm_grad_sq_div_prodTest hu (uEps_pos hε) m hL.ne')]
    have hc_r := ((hc1.pow 2).div hu.continuous fun t ↦ (uEps_pos hε t).ne').comp hcT0
    exact (hc_r.mul hc_h).add
      (((hu.continuous.comp hcT0).mul hc_h).mul ((hcT.norm.pow 2).div_const _))
  set Cy : ℝ := 2 / cL
  have hy_bd : ∀ y, ‖y‖ ^ 2 * prodGauss m L y ≤ Cy * Real.exp (-(cL / 2) * ‖y‖ ^ 2) := fun y ↦ by
    have := norm_pow_even_mul_exp_neg_le (E := EuclideanSpace ℝ (Fin m)) 1 hcL y
    simp only [Nat.factorial_one, pow_one] at this; simpa [prodGauss, cL, Cy] using this
  have hg_le : ∀ y, prodGauss m L y ≤ Real.exp (-(cL / 2) * ‖y‖ ^ 2) := fun y ↦
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
  set a0 := min (1 / 2 : ℝ) (cL / 2); have _ha0 : 0 < a0 := lt_min (by norm_num) (by positivity)
  have hexp_comb : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      Real.exp (-(coord0CLM m x) ^ 2 / 2) * Real.exp (-(cL / 2) * ‖tailProjCLM m x‖ ^ 2) ≤
        Real.exp (-a0 * ‖x‖ ^ 2) := fun x ↦ by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [norm_sq_eq_coord0_add_tailProj]
    have ha1 : a0 ≤ 1 / 2 := min_le_left _ _; have ha2 : a0 ≤ cL / 2 := min_le_right _ _
    nlinarith [sq_nonneg (coord0CLM m x), sq_nonneg ‖tailProjCLM m x‖]
  set C_lap : ℝ := M * (1 + (m : ℝ) / L ^ 2 + Cy / L ^ 4)
  have hlap_bd : ∀ x, |Δ U x| ≤ C_lap * Real.exp (-a0 * ‖x‖ ^ 2) := fun x ↦ by
    rw [laplacian_prodTest hu m hL.ne' x]; set t := coord0CLM m x; set y := tailProjCLM m x
    have ht1 : |deriv (deriv (uEps ε)) t * prodGauss m L y| ≤
        M * (Real.exp (-t ^ 2 / 2) * Real.exp (-(cL / 2) * ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_pos (prodGauss_pos m L y)]
      exact (mul_le_mul (hMu t).2.2 (hg_le y) (prodGauss_pos m L y).le (by positivity)).trans_eq
        (by ring)
    have hsub : |‖y‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2| ≤ ‖y‖ ^ 2 / L ^ 4 + (m : ℝ) / L ^ 2 :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have hy_term : prodGauss m L y * (‖y‖ ^ 2 / L ^ 4 + (m : ℝ) / L ^ 2) ≤
        ((m : ℝ) / L ^ 2 + Cy / L ^ 4) * Real.exp (-(cL / 2) * ‖y‖ ^ 2) := by
      rw [show prodGauss m L y * (‖y‖ ^ 2 / L ^ 4 + (m : ℝ) / L ^ 2) =
        (‖y‖ ^ 2 * prodGauss m L y) / L ^ 4 + ((m : ℝ) / L ^ 2) * prodGauss m L y by ring]
      exact (add_le_add (div_le_div_of_nonneg_right (hy_bd y) (by positivity))
        (mul_le_mul_of_nonneg_left (hg_le y) (by positivity))).trans_eq (by ring)
    have ht2 : |uEps ε t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2)| ≤
        M * ((m : ℝ) / L ^ 2 + Cy / L ^ 4) *
          (Real.exp (-t ^ 2 / 2) * Real.exp (-(cL / 2) * ‖y‖ ^ 2)) := by
      have hut := (uEps_pos hε t).le; have hgy := (prodGauss_pos m L y).le
      rw [abs_mul, abs_mul, abs_of_nonneg hut, abs_of_nonneg hgy, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hgy) hut).trans
        ((mul_le_mul ((le_abs_self _).trans (hMu t).1) hy_term (mul_nonneg hgy (by positivity))
          (by positivity)).trans_eq (by ring))
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
      ((le_of_eq (by dsimp only [C_lap]; ring)).trans
        (mul_le_mul_of_nonneg_left (hexp_comb x) (by dsimp only [C_lap]; positivity)))
  set C_q : ℝ := 4 * Mv ^ 2 + M * (Cy / L ^ 4)
  have hq_bd : ∀ x, |‖∇ U x‖ ^ 2 / U x| ≤ C_q * Real.exp (-a0 * ‖x‖ ^ 2) := fun x ↦ by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hU_pos x).le),
      norm_grad_sq_div_prodTest hu (uEps_pos hε) m hL.ne' x]
    set t := coord0CLM m x; set y := tailProjCLM m x
    have hq_t : (deriv (uEps ε) t) ^ 2 / uEps ε t ≤ 4 * Mv ^ 2 * Real.exp (-t ^ 2 / 2) := by
      rw [sq_deriv_div_eq_four_sq_deriv_sqrt ((hu.differentiable (by simp)) t) (uEps_pos hε t),
        ← sq_abs]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMsqrt t).2.1 2)
        (by norm_num)).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-t ^ 2 / 4) = -t ^ 2 / 2 by norm_num; ring]; ring)
    have ht1 := (mul_le_mul hq_t (hg_le y) (prodGauss_pos m L y).le (by positivity)).trans_eq
      (show _ = 4 * Mv ^ 2 * (Real.exp (-t ^ 2 / 2) * Real.exp (-(cL / 2) * ‖y‖ ^ 2)) by ring)
    have ht2 : uEps ε t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4) ≤
        M * (Cy / L ^ 4) * (Real.exp (-t ^ 2 / 2) * Real.exp (-(cL / 2) * ‖y‖ ^ 2)) := by
      rw [show uEps ε t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4) =
        uEps ε t * ((‖y‖ ^ 2 * prodGauss m L y) / L ^ 4) by ring]
      exact (mul_le_mul ((le_abs_self _).trans (hMu t).1)
        (div_le_div_of_nonneg_right (hy_bd y) (by positivity))
        (div_nonneg (mul_nonneg (sq_nonneg _) (prodGauss_pos m L y).le) (by positivity))
        (by positivity)).trans_eq (by ring)
    exact (add_le_add ht1 ht2).trans ((le_of_eq (by dsimp only [C_q]; ring)).trans
      (mul_le_mul_of_nonneg_left (hexp_comb x) (by dsimp only [C_q]; positivity)))
  have hsq_int : ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {K : ℝ}, Continuous f → 0 ≤ K →
      (∀ x, |f x| ≤ K * Real.exp (-a0 * ‖x‖ ^ 2)) → Integrable (fun x ↦ f x ^ 2) volume :=
    fun {f} {K} hf _ hbd ↦ integrable_of_abs_le_mul_exp (hf.pow 2) (C := K ^ 2) (a := 2 * a0)
      (by positivity) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
  refine ⟨?_, hsq_int hc_lap (by dsimp only [C_lap]; positivity) hlap_bd, ?_, ?_, ?_⟩
  · intro p hp
    refine integrable_of_abs_le_mul_exp (hU_cd.continuous.rpow_const fun x ↦ Or.inl (hU_pos x).ne')
      (C := M ^ p) (a := p * a0) (by positivity) fun x ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hU_pos x).le _)]
    have hU_le : U x ≤ M * Real.exp (-a0 * ‖x‖ ^ 2) :=
      (mul_le_mul ((le_abs_self _).trans (hMu _).1) (hg_le _) (prodGauss_pos m L _).le
        (by positivity)).trans ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hexp_comb x) hM.le))
    exact (Real.rpow_le_rpow (hU_pos x).le hU_le hp.le).trans_eq
      (by rw [Real.mul_rpow hM.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring)
  · refine integrable_of_abs_le_mul_exp (hc_lap.mul hc_q) (C := C_lap * C_q) (a := 2 * a0)
      (by positivity) fun x ↦ ?_
    rw [abs_mul]; exact (mul_le_mul (hlap_bd x) (hq_bd x) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring)
  · rw [show (fun x ↦ ‖∇ U x‖ ^ 4 / (U x) ^ 2) = fun x ↦ (‖∇ U x‖ ^ 2 / U x) ^ 2 by ext x; ring]
    exact hsq_int hc_q (by dsimp only [C_q]; positivity) hq_bd
  · obtain ⟨C_H, a_H, ha_H, hH_bd⟩ := prodTest_sqrt_hessian_exp_bound hε m hL
    have hc_H : Continuous (fun x ↦ U x * ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) x‖ ^ 2) :=
      hU_cd.continuous.mul
        ((((hU_cd.sqrt fun w ↦ (hU_pos w).ne').continuous_iteratedFDeriv (by simp)).norm).pow 2)
    refine integrable_of_abs_le_mul_exp hc_H (C := C_H) (a := a_H) ha_H fun x ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hU_pos x).le (sq_nonneg _))]; exact hH_bd x

private def splitCoord0MeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

private lemma integral_prod_coord0_tailProj (m : ℕ) {g : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Integrable
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ g (coord0CLM m x) (tailProjCLM m x)) volume) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)), g (coord0CLM m x) (tailProjCLM m x) =
      ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), g t y := by
  have hΨ : MeasurePreserving (splitCoord0MeasEquiv m) volume volume :=
    ((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm).comp
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))))
  have hsym : ∀ t y, (splitCoord0MeasEquiv m).symm (t, y) = WithLp.toLp 2 (Fin.cons t y.ofLp) :=
    fun t y ↦ by
      dsimp [splitCoord0MeasEquiv]
      change (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
        ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (t, y.ofLp)) = _
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl
  have hcoord : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      coord0CLM m ((splitCoord0MeasEquiv m).symm p) = p.1 ∧
      tailProjCLM m ((splitCoord0MeasEquiv m).symm p) = p.2 := fun p ↦ by
    rw [← Prod.eta p, hsym]
    exact ⟨by simp [coord0CLM_apply], PiLp.ext fun j ↦ by simp [tailProjCLM_apply]⟩
  have hg_comp : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2)
      (volume.prod volume) := by
    have h1 := (hΨ.symm.integrable_comp_emb
      (splitCoord0MeasEquiv m).symm.measurableEmbedding).mpr hg
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin m))] at h1
    convert h1 using 1; ext p; dsimp only [Function.comp_def]; rw [(hcoord p).1, (hcoord p).2]
  calc ∫ x : EuclideanSpace ℝ (Fin (m + 1)), g (coord0CLM m x) (tailProjCLM m x)
      = ∫ p : ℝ × EuclideanSpace ℝ (Fin m), g (coord0CLM m ((splitCoord0MeasEquiv m).symm p))
          (tailProjCLM m ((splitCoord0MeasEquiv m).symm p)) := (hΨ.symm.integral_comp' _).symm
    _ = ∫ p : ℝ × EuclideanSpace ℝ (Fin m), g p.1 p.2 :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp; rw [(hcoord p).1, (hcoord p).2])
    _ = ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), g t y := by
        rw [MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin m))]
        exact MeasureTheory.integral_prod _ hg_comp

private lemma add3_integral_eq {α : Type} [MeasurableSpace α] {μ : Measure α}
    {g f₁ f₂ f₃ : α → ℝ} (h_eq : ∀ z, g z = f₁ z + f₂ z + f₃ z)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ z, g z ∂μ = (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) + (∫ z, f₃ z ∂μ) := by
  rw [integral_congr_ae (Eventually.of_forall h_eq),
    integral_add (f := fun z ↦ f₁ z + f₂ z) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

private lemma gauss_moment_integrable (m : ℕ) :
    let g0 : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
    Integrable g0 volume ∧ Integrable (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * g0 z) volume ∧
    Integrable (fun z ↦ ‖z‖ ^ 2 * g0 z) volume ∧
    Integrable (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) ^ 2 * g0 z) volume ∧
    Integrable (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * ‖z‖ ^ 2 * g0 z) volume := by
  intro g0
  have h0 : Integrable g0 volume := by
    simpa [g0] using integrable_exp_neg_mul_norm_sq (E := EuclideanSpace ℝ (Fin m)) one_pos
  have h2 : Integrable (fun z ↦ ‖z‖ ^ 2 * g0 z) volume := integrable_of_abs_le_mul_exp
    ((continuous_norm.pow 2).mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg))
    (C := (1 : ℕ).factorial / ((1 : ℝ) / 2) ^ 1) (a := 1 / 2) (by norm_num) fun z ↦ by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      simpa [g0] using norm_pow_even_mul_exp_neg_le (E := EuclideanSpace ℝ (Fin m)) 1 one_pos z
  have h4 : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 4 * g0 z) volume :=
    integrable_of_abs_le_mul_exp
      ((continuous_norm.pow 4).mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg))
      (C := (2 : ℕ).factorial / ((1 : ℝ) / 2) ^ 2) (a := 1 / 2) (by norm_num) fun z ↦ by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) 4) (Real.exp_pos _).le)]
        simpa [g0] using norm_pow_even_mul_exp_neg_le (E := EuclideanSpace ℝ (Fin m)) 2 one_pos z
  refine ⟨h0, ?_, h2, ?_, ?_⟩
  · rw [show (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * g0 z) = fun z ↦ ‖z‖ ^ 2 * g0 z - (m : ℝ) * g0 z by
      ext z; ring]; exact h2.sub (h0.const_mul _)
  · rw [show (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) ^ 2 * g0 z) =
      fun z ↦ ‖z‖ ^ 4 * g0 z - 2 * (m : ℝ) * (‖z‖ ^ 2 * g0 z) + (m : ℝ) ^ 2 * g0 z by
      ext z; ring]; exact (h4.sub (h2.const_mul _)).add (h0.const_mul _)
  · rw [show (fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * ‖z‖ ^ 2 * g0 z) =
      fun z ↦ ‖z‖ ^ 4 * g0 z - (m : ℝ) * (‖z‖ ^ 2 * g0 z) by ext z; ring]
    exact h4.sub (h2.const_mul _)

private lemma integral_gauss_scale (m : ℕ) {L : ℝ} (hL : 0 < L)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin m), φ y = L ^ m * ∫ z : EuclideanSpace ℝ (Fin m), φ (L • z) := by
  have hs :=
    MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure _) φ L (hR := hL.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
  have hLm : L ^ m ≠ 0 := (pow_pos hL m).ne'
  calc ∫ y, φ y = L ^ m * ((L ^ m)⁻¹ * ∫ y, φ y) := by field_simp [hLm]
    _ = L ^ m * ∫ z, φ (L • z) := by rw [← hs]

private lemma gauss_scale_identities (m : ℕ) {L : ℝ} (hL : 0 < L) (z : EuclideanSpace ℝ (Fin m)) :
    (prodGauss m L (L • z)) ^ 2 = Real.exp (-‖z‖ ^ 2) ∧
    ‖L • z‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2 = (1 / L ^ 2) * (‖z‖ ^ 2 - (m : ℝ)) ∧
    ‖L • z‖ ^ 2 / L ^ 4 = (1 / L ^ 2) * ‖z‖ ^ 2 := by
  have hzn : ‖L • z‖ ^ 2 = L ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_pow]
  refine ⟨?_, by rw [hzn]; field_simp [hL.ne'], by rw [hzn]; field_simp [hL.ne']⟩
  simp only [prodGauss, hzn, ← Real.exp_nat_mul]; congr 1; field_simp [hL.ne']; ring

private lemma prodTest_D_integral_eq {ε : ℝ} (hε : 0 < ε) (m : ℕ) {L : ℝ} (hL : 0 < L)
    (hD_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (Δ (prodTest (uEps ε) m L) x) ^ 2) volume)
    (hd2_int : Integrable (fun t : ℝ ↦ deriv (deriv (uEps ε)) t ^ 2) volume)
    (hu_sq_int : Integrable (fun t : ℝ ↦ uEps ε t ^ 2) volume)
    (hu''u_int : Integrable (fun t : ℝ ↦ deriv (deriv (uEps ε)) t * uEps ε t) volume) :
    let u := uEps ε; let u'' := deriv (deriv u)
    let g0 : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
    let g2A : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * g0 z
    let g4A : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) ^ 2 * g0 z
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (Δ (prodTest u m L) x) ^ 2 =
      L ^ m * ((∫ t : ℝ, u'' t ^ 2) * (∫ z, g0 z) +
        (1 / L ^ 2) * (2 * (∫ t : ℝ, u'' t * u t) * (∫ z, g2A z)) +
        (1 / L ^ 4) * ((∫ t : ℝ, u t ^ 2) * (∫ z, g4A z))) := by
  intro u u'' g0 g2A g4A
  have hu := contDiff_uEps hε; obtain ⟨h0z, h2Az, _, h4Az, _⟩ := gauss_moment_integrable m
  let F_D : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun t y ↦
    (u'' t * prodGauss m L y + u t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2)) ^ 2
  have hF_eq : (fun x ↦ (Δ (prodTest u m L) x) ^ 2) =
      fun x ↦ F_D (coord0CLM m x) (tailProjCLM m x) := by
    ext x; dsimp only [F_D]; rw [laplacian_prodTest hu m hL.ne' x]
  rw [hF_eq, integral_prod_coord0_tailProj m (hF_eq ▸ hD_int)]
  have h_inner : ∀ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), F_D t y =
      L ^ m * (u'' t ^ 2 * (∫ z, g0 z) + (1 / L ^ 2) * (2 * (u'' t * u t) * (∫ z, g2A z)) +
        (1 / L ^ 4) * (u t ^ 2 * (∫ z, g4A z))) := fun t ↦ by
    rw [integral_gauss_scale m hL]; congr 1
    have hpt : ∀ z : EuclideanSpace ℝ (Fin m), F_D t (L • z) =
        u'' t ^ 2 * g0 z + (1 / L ^ 2 * (2 * (u'' t * u t))) * g2A z +
          (1 / L ^ 4 * u t ^ 2) * g4A z := fun z ↦ by
      dsimp only [F_D, g0, g2A, g4A]; obtain ⟨h1, h2, _⟩ := gauss_scale_identities m hL z
      calc _ = (u'' t ^ 2 + 2 * (u'' t * u t) * (‖L • z‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) +
          u t ^ 2 * (‖L • z‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) ^ 2) *
          (prodGauss m L (L • z)) ^ 2 := by ring
        _ = _ := by rw [h1, h2]; ring
    rw [add3_integral_eq hpt (h0z.const_mul _) (h2Az.const_mul _) (h4Az.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have h_outer : ∀ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), F_D t y =
      L ^ m * (u'' t ^ 2 * (∫ z, g0 z)) +
        L ^ m * (1 / L ^ 2 * (2 * (u'' t * u t) * (∫ z, g2A z))) +
        L ^ m * (1 / L ^ 4 * (u t ^ 2 * (∫ z, g4A z))) := fun t ↦ by rw [h_inner t]; ring
  rw [add3_integral_eq h_outer ((hd2_int.mul_const _).const_mul _)
      ((((hu''u_int.const_mul 2).mul_const _).const_mul _).const_mul _)
      (((hu_sq_int.mul_const _).const_mul _).const_mul _),
    integral_const_mul, integral_mul_const, integral_const_mul, integral_const_mul,
    integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_const]; ring

private lemma prodTest_A_integral_eq {ε : ℝ} (hε : 0 < ε) (m : ℕ) {L : ℝ} (hL : 0 < L)
    (hA_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Δ (prodTest (uEps ε) m L) x * (‖∇ (prodTest (uEps ε) m L) x‖ ^ 2 / prodTest (uEps ε) m L x))
      volume)
    (hprod_int : Integrable (fun t : ℝ ↦
      deriv (deriv (uEps ε)) t * (deriv (uEps ε) t ^ 2 / uEps ε t)) volume)
    (hu_sq_int : Integrable (fun t : ℝ ↦ uEps ε t ^ 2) volume)
    (hu'_sq_int : Integrable (fun t : ℝ ↦ deriv (uEps ε) t ^ 2) volume)
    (hu''u_int : Integrable (fun t : ℝ ↦ deriv (deriv (uEps ε)) t * uEps ε t) volume) :
    let u := uEps ε; let u' := deriv u; let u'' := deriv u'
    let g0 : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
    let g2A : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * g0 z
    let g2B : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ ‖z‖ ^ 2 * g0 z
    let g4B : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * ‖z‖ ^ 2 * g0 z
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        Δ (prodTest u m L) x * (‖∇ (prodTest u m L) x‖ ^ 2 / prodTest u m L x) =
      L ^ m * ((∫ t : ℝ, u'' t * (u' t ^ 2 / u t)) * (∫ z, g0 z) +
        (1 / L ^ 2) * ((∫ t : ℝ, u'' t * u t) * (∫ z, g2B z) +
          (∫ t : ℝ, u' t ^ 2) * (∫ z, g2A z)) +
        (1 / L ^ 4) * ((∫ t : ℝ, u t ^ 2) * (∫ z, g4B z))) := by
  intro u u' u'' g0 g2A g2B g4B
  have hu := contDiff_uEps hε; obtain ⟨h0z, h2Az, h2Bz, _, h4Bz⟩ := gauss_moment_integrable m
  let F_A : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun t y ↦
    (u'' t * prodGauss m L y + u t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2)) *
      ((u' t ^ 2 / u t) * prodGauss m L y + u t * prodGauss m L y * (‖y‖ ^ 2 / L ^ 4))
  have hF_eq : (fun x ↦ Δ (prodTest u m L) x *
      (‖∇ (prodTest u m L) x‖ ^ 2 / prodTest u m L x)) =
      fun x ↦ F_A (coord0CLM m x) (tailProjCLM m x) := by
    ext x; dsimp only [F_A]
    rw [laplacian_prodTest hu m hL.ne' x, norm_grad_sq_div_prodTest hu (uEps_pos hε) m hL.ne' x]
  rw [hF_eq, integral_prod_coord0_tailProj m (hF_eq ▸ hA_int)]
  have h_inner : ∀ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), F_A t y =
      L ^ m * ((u'' t * (u' t ^ 2 / u t)) * (∫ z, g0 z) +
        (1 / L ^ 2) * (u'' t * u t * (∫ z, g2B z) + u' t ^ 2 * (∫ z, g2A z)) +
        (1 / L ^ 4) * (u t ^ 2 * (∫ z, g4B z))) := fun t ↦ by
    rw [integral_gauss_scale m hL]; congr 1
    have hut : u t ≠ 0 := (uEps_pos hε t).ne'
    have hpt : ∀ z : EuclideanSpace ℝ (Fin m), F_A t (L • z) =
        (u'' t * (u' t ^ 2 / u t)) * g0 z +
          ((1 / L ^ 2 * (u'' t * u t)) * g2B z + (1 / L ^ 2 * u' t ^ 2) * g2A z) +
          (1 / L ^ 4 * u t ^ 2) * g4B z := fun z ↦ by
      dsimp only [F_A, g0, g2A, g2B, g4B]; obtain ⟨h1, h2, h3⟩ := gauss_scale_identities m hL z
      calc _ = (u'' t * (u' t ^ 2 / u t) + u'' t * u t * (‖L • z‖ ^ 2 / L ^ 4) +
          (u' t ^ 2 / u t) * u t * (‖L • z‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) +
          u t ^ 2 * (‖L • z‖ ^ 2 / L ^ 4 - (m : ℝ) / L ^ 2) * (‖L • z‖ ^ 2 / L ^ 4)) *
          (prodGauss m L (L • z)) ^ 2 := by ring
        _ = _ := by rw [h1, h2, h3]; field_simp [hut]; ring
    rw [add3_integral_eq hpt (h0z.const_mul _)
        ((h2Bz.const_mul _).add (h2Az.const_mul _)) (h4Bz.const_mul _),
      integral_add (h2Bz.const_mul _) (h2Az.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have h_outer : ∀ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin m), F_A t y =
      L ^ m * (u'' t * (u' t ^ 2 / u t) * (∫ z, g0 z)) +
        L ^ m * (1 / L ^ 2 * (u'' t * u t * (∫ z, g2B z) + u' t ^ 2 * (∫ z, g2A z))) +
        L ^ m * (1 / L ^ 4 * (u t ^ 2 * (∫ z, g4B z))) := fun t ↦ by rw [h_inner t]; ring
  rw [add3_integral_eq h_outer ((hprod_int.mul_const _).const_mul _)
      ((((hu''u_int.mul_const _).add (hu'_sq_int.mul_const _)).const_mul _).const_mul _)
      (((hu_sq_int.mul_const _).const_mul _).const_mul _),
    integral_const_mul, integral_mul_const, integral_const_mul, integral_const_mul,
    integral_add (hu''u_int.mul_const _) (hu'_sq_int.mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
    integral_mul_const]; ring

private lemma prodTest_exists_large_L (m : ℕ) {C : ℝ} (hC : C < 3) :
    ∃ ε > 0, ∃ L : ℝ, 0 < L ∧
      let U := prodTest (uEps ε) m L
      0 < ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (Δ U x) ^ 2 ∧
      C * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (Δ U x) ^ 2 <
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)), Δ U x * (‖∇ U x‖ ^ 2 / U x) := by
  obtain ⟨ε, hε, hD1, hA1⟩ := oneDim_sharpness hC
  let u := uEps ε; let u' := deriv u; let u'' := deriv u'
  have hu := contDiff_uEps hε; have hc1 : Continuous u' := hu.continuous_deriv (by simp)
  have hc2 : Continuous u'' :=
    ((hu.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).continuous_deriv (by simp)
  obtain ⟨⟨M, hM, hMu⟩, _⟩ := uEps_and_sqrt_decay_bounds hε
  obtain ⟨hd2_int, _, hprod_int⟩ := uEps_oneDim_integrable hε
  have h_sq_bd : ∀ f : ℝ → ℝ, Continuous f → (∀ t, |f t| ≤ M * Real.exp (-t ^ 2 / 2)) →
      Integrable (fun t : ℝ ↦ f t ^ 2) volume := fun f hf hbd ↦
    integrable_of_abs_le_mul_exp (hf.pow 2) (C := M ^ 2) one_pos fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t) 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring)
  have hu_sq_int := h_sq_bd u hu.continuous fun t ↦ (hMu t).1
  have hu'_sq_int := h_sq_bd u' hc1 fun t ↦ (hMu t).2.1
  have hu''u_int : Integrable (fun t : ℝ ↦ u'' t * u t) volume :=
    integrable_of_abs_le_mul_exp (hc2.mul hu.continuous) (C := M ^ 2) one_pos fun t ↦ by
      rw [abs_mul]
      calc |u'' t| * |u t| ≤ (M * Real.exp (-t ^ 2 / 2)) * (M * Real.exp (-t ^ 2 / 2)) :=
            mul_le_mul (hMu t).2.2 (hMu t).1 (abs_nonneg _) (by positivity)
        _ = M ^ 2 * (Real.exp (-t ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) := by ring
        _ = M ^ 2 * Real.exp (-1 * ‖t‖ ^ 2) := by
            rw [← Real.exp_add]; simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring
  let g0 : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
  let g2A : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * g0 z
  let g2B : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ ‖z‖ ^ 2 * g0 z
  let g4A : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) ^ 2 * g0 z
  let g4B : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (‖z‖ ^ 2 - (m : ℝ)) * ‖z‖ ^ 2 * g0 z
  let I0 := ∫ z : EuclideanSpace ℝ (Fin m), g0 z
  have hI0_pos : 0 < I0 := by
    have hgi : I0 = (π / 1) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) / 2) := by
      simpa [I0, g0] using
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin m)) one_pos
    rw [hgi]; positivity
  let d1 := 2 * (∫ t : ℝ, u'' t * u t) * (∫ z, g2A z); let d2 := (∫ t : ℝ, u t ^ 2) * (∫ z, g4A z)
  let a1 := (∫ t : ℝ, u'' t * u t) * (∫ z, g2B z) + (∫ t : ℝ, u' t ^ 2) * (∫ z, g2A z)
  let a2 := (∫ t : ℝ, u t ^ 2) * (∫ z, g4B z)
  let B := |d1| + |d2| + |a1 - C * d1| + |a2 - C * d2| + 1; have hB : 0 < B := by positivity
  let L := 1 + 2 * B / I0
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ 2 * B / I0 by positivity]
  have hL0 : 0 < L := by linarith
  refine ⟨ε, hε, L, hL0, ?_⟩
  obtain ⟨_, hD_int, hA_int, _, _⟩ := prodTest_integrable hε m hL0
  have hD_eq := prodTest_D_integral_eq hε m hL0 hD_int hd2_int hu_sq_int hu''u_int
  have hA_eq := prodTest_A_integral_eq hε m hL0 hA_int hprod_int hu_sq_int hu'_sq_int hu''u_int
  have hL2_inv : 1 / L ^ 2 ≤ I0 / (2 * B) := by
    have hL_le : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    have hI0_le : 2 * B ≤ L * I0 := (div_le_iff₀ hI0_pos).mp (by dsimp only [L]; linarith)
    rw [div_le_div_iff₀ (sq_pos_of_pos hL0) (by positivity)]; nlinarith [hL_le]
  have hL4_inv : 1 / L ^ 4 ≤ I0 / (2 * B) :=
    (one_div_le_one_div_of_le (sq_pos_of_pos hL0)
      (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 4))).trans hL2_inv
  have herr_abs : ∀ c₁ c₂ : ℝ, |c₁| + |c₂| ≤ B → -(I0 / 2) ≤ (1 / L ^ 2) * c₁ + (1 / L ^ 4) * c₂ :=
    fun c₁ c₂ hc ↦ (abs_le.mp (by
      have htri := (abs_add_le (1 / L ^ 2 * c₁) (1 / L ^ 4 * c₂)).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / L ^ 2),
          abs_of_pos (by positivity : 0 < 1 / L ^ 4)])
      have hmul := add_le_add (mul_le_mul_of_nonneg_right hL2_inv (abs_nonneg c₁))
        (mul_le_mul_of_nonneg_right hL4_inv (abs_nonneg c₂))
      have hB' : (I0 / (2 * B)) * (|c₁| + |c₂|) ≤ I0 / 2 :=
        (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by field_simp [hB.ne'])
      linarith)).1
  have hD_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (Δ (prodTest u m L) x) ^ 2 := by
    rw [hD_eq]; refine mul_pos (pow_pos hL0 m) ?_
    have herr := herr_abs d1 d2
      (by dsimp only [B]; linarith [abs_nonneg (a1 - C * d1), abs_nonneg (a2 - C * d2)])
    nlinarith [hD1, hI0_pos, herr]
  have hDiff_pos : 0 < (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        Δ (prodTest u m L) x * (‖∇ (prodTest u m L) x‖ ^ 2 / prodTest u m L x)) -
      C * ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (Δ (prodTest u m L) x) ^ 2 := by
    rw [hA_eq, hD_eq]
    have hA1' : 1 ≤ (∫ t : ℝ, u'' t * (u' t ^ 2 / u t)) - C * ∫ t : ℝ, u'' t ^ 2 := by
      have hsub : ∫ t : ℝ, u'' t * (u' t ^ 2 / u t) - C * u'' t ^ 2 =
          (∫ t : ℝ, u'' t * (u' t ^ 2 / u t)) - C * ∫ t : ℝ, u'' t ^ 2 := by
        rw [integral_sub hprod_int (hd2_int.const_mul C), integral_const_mul]
      linarith [hA1, hsub]
    rw [show L ^ m * ((∫ t, u'' t * (u' t ^ 2 / u t)) * I0 + (1 / L ^ 2) * a1 + (1 / L ^ 4) * a2) -
        C * (L ^ m * ((∫ t, u'' t ^ 2) * I0 + (1 / L ^ 2) * d1 + (1 / L ^ 4) * d2)) =
        L ^ m * (((∫ t, u'' t * (u' t ^ 2 / u t)) - C * ∫ t, u'' t ^ 2) * I0 +
          (1 / L ^ 2) * (a1 - C * d1) + (1 / L ^ 4) * (a2 - C * d2)) by ring]
    refine mul_pos (pow_pos hL0 m) ?_
    have herr := herr_abs (a1 - C * d1) (a2 - C * d2)
      (by dsimp only [B]; linarith [abs_nonneg d1, abs_nonneg d2])
    nlinarith [hA1', hI0_pos, herr]
  exact ⟨hD_pos, by linarith⟩

end MultiDimLifting

section MainSharpnessTheorems

/-- In every positive dimension `0 < finrank ℝ E`, the constant `C_u = 3` in the quadratic
Laplacian upper bound is sharp: for every `C < 3`, there exists a strictly positive smooth test
function `u : E → ℝ` satisfying all required integrability hypotheses with `0 < ∫ (Δ u)^2` and
`C * ∫ (Δ u)^2 < ∫ Δ u * (‖∇ u‖^2 / u)`. -/
theorem exists_sharpness_upper_bound_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hd : 0 < finrank ℝ E) {C : ℝ} (hC : C < 3) :
    ∃ u : E → ℝ, ContDiff ℝ ⊤ u ∧ (∀ x : E, 0 < u x) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun x : E ↦ (u x) ^ p) volume) ∧
      Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
      Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume ∧
      0 < ∫ x : E, (Δ u x) ^ 2 ∧
      C * ∫ x : E, (Δ u x) ^ 2 < ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) := by
  set m := finrank ℝ E - 1; have hdim : finrank ℝ E = m + 1 := by omega
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  obtain ⟨ε, hε, L, hL, hD_pos, hA_lt⟩ := prodTest_exists_large_L m hC
  let U := prodTest (uEps ε) m L
  have hU_cd : ContDiff ℝ ⊤ U := contDiff_prodTest (contDiff_uEps hε) m L
  have hU_pos : ∀ y, 0 < U y := prodTest_pos (uEps_pos hε) m L
  obtain ⟨hU_p, hU_D, hU_A, hU_B, hU_H⟩ := prodTest_integrable hε m hL
  have he_int : ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      Integrable f volume → Integrable (f ∘ e) volume := fun hf ↦
    (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hf
  have he_mp : MeasurePreserving ⇑e.toHomeomorph.toMeasurableEquiv volume volume :=
    e.measurePreserving
  have hD_fn : (fun x : E ↦ (Δ (U ∘ e) x) ^ 2) = (fun y ↦ (Δ U y) ^ 2) ∘ e := funext fun x ↦ by
    simp [TauCeti.laplacian_comp_linearIsometryEquiv_right e U]
  have hA_fn : (fun x : E ↦ Δ (U ∘ e) x * (‖∇ (U ∘ e) x‖ ^ 2 / (U ∘ e) x)) =
      (fun y ↦ Δ U y * (‖∇ U y‖ ^ 2 / U y)) ∘ e := funext fun x ↦ by
    simp [TauCeti.laplacian_comp_linearIsometryEquiv_right e U,
      norm_gradient_comp_linearIsometryEquiv e (hU_cd.differentiable (by simp)) x]
  have hD_eq : ∫ x : E, (Δ (U ∘ e) x) ^ 2 = ∫ y, (Δ U y) ^ 2 := by
    rw [hD_fn]; exact he_mp.integral_comp' (fun y ↦ (Δ U y) ^ 2)
  have hA_eq : ∫ x : E, Δ (U ∘ e) x * (‖∇ (U ∘ e) x‖ ^ 2 / (U ∘ e) x) =
      ∫ y, Δ U y * (‖∇ U y‖ ^ 2 / U y) := by
    rw [hA_fn]; exact he_mp.integral_comp' (fun y ↦ Δ U y * (‖∇ U y‖ ^ 2 / U y))
  refine ⟨U ∘ e, hU_cd.comp e.contDiff, fun x ↦ hU_pos (e x), fun p hp ↦ he_int (hU_p p hp),
    hD_fn ▸ he_int hU_D, hA_fn ▸ he_int hU_A, ?_, ?_, by rwa [hD_eq], by rwa [hD_eq, hA_eq]⟩
  · rw [show (fun x : E ↦ ‖∇ (U ∘ e) x‖ ^ 4 / ((U ∘ e) x) ^ 2) =
        (fun y ↦ ‖∇ U y‖ ^ 4 / (U y) ^ 2) ∘ e from funext fun x ↦ by
      simp [norm_gradient_comp_linearIsometryEquiv e (hU_cd.differentiable (by simp)) x]]
    exact he_int hU_B
  · have hsqrt_cd : ContDiff ℝ ⊤ (fun y : E ↦ √((U ∘ e) y)) :=
      (hU_cd.comp e.contDiff).sqrt fun x ↦ (hU_pos (e x)).ne'
    have hc_hess : Continuous (fun x : E ↦ (U ∘ e) x *
        hessianFrobNormSq (fun y : E ↦ √((U ∘ e) y)) x) := by
      refine (hU_cd.comp e.contDiff).continuous.mul ?_
      rw [show (hessianFrobNormSq fun y : E ↦ √((U ∘ e) y)) = fun x ↦
          ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            (iteratedFDeriv ℝ 2 (fun y : E ↦ √((U ∘ e) y)) x)
              ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) j] ^ 2 from
        funext fun x ↦ hessianFrobNormSq_def _ x]
      have hf2 := hsqrt_cd.continuous_iteratedFDeriv (by simp : (2 : ℕ∞ω) ≤ ⊤)
      have _hterm : ∀ i j : Fin (finrank ℝ E), Continuous (fun x : E ↦
          (iteratedFDeriv ℝ 2 (fun y : E ↦ √((U ∘ e) y)) x)
            ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) j] ^ 2) :=
        fun i j ↦ (Continuous.eval hf2 continuous_const).pow 2
      fun_prop
    refine (he_int (hU_H.const_mul ((finrank ℝ E : ℝ) ^ 2))).mono' hc_hess.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hU_pos (e x)).le (hessianFrobNormSq_nonneg _ _))]
    have h1 := hessianFrobNormSq_le_sq_finrank_mul_norm_sq (fun y : E ↦ √((U ∘ e) y)) x
    have h2 : ‖iteratedFDeriv ℝ 2 (fun y : E ↦ √((U ∘ e) y)) x‖ ^ 2 ≤
        ‖iteratedFDeriv ℝ 2 (fun w ↦ √(U w)) (e x)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_iteratedFDeriv_two_comp_linearIsometryEquiv_le e (fun w ↦ √(U w)) x) 2
    exact (mul_le_mul_of_nonneg_left h1 (hU_pos (e x)).le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
        (hU_pos (e x)).le).trans_eq (by ring))

/-- In every positive dimension `0 < finrank ℝ E`, the constant `9` in the fourth-power gradient
upper bound is sharp: for every `C < 9`, there exists a strictly positive smooth test function
`u : E → ℝ` satisfying all required integrability hypotheses with `0 < ∫ (Δ u)^2` and
`C * ∫ (Δ u)^2 < ∫ ‖∇ u‖^4 / u^2`. -/
theorem exists_sharpness_grad_four_nine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hd : 0 < finrank ℝ E) {C : ℝ} (hC : C < 9) :
    ∃ u : E → ℝ, ContDiff ℝ ⊤ u ∧ (∀ x : E, 0 < u x) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun x : E ↦ (u x) ^ p) volume) ∧
      Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
      Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume ∧
      0 < ∫ x : E, (Δ u x) ^ 2 ∧
      C * ∫ x : E, (Δ u x) ^ 2 < ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
  set C₀ := max C 0; have hC0_nn : 0 ≤ C₀ := le_max_right _ _; set C' := √C₀
  have hC' : C' < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact max_lt hC (by norm_num))
  obtain ⟨u, hu_cd, hu_pos, hu_p, hD_int, hA_int, hB_int, hH_int, hD_pos, hA_gt⟩ :=
    exists_sharpness_upper_bound_three hd hC'
  refine ⟨u, hu_cd, hu_pos, hu_p, hD_int, hA_int, hB_int, hH_int, hD_pos, ?_⟩
  set D := ∫ x : E, (Δ u x) ^ 2; set A := ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)
  set B := ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2; set t := A / D
  have h_nn : 0 ≤ t ^ 2 * D - 2 * t * A + B := by
    have h1 := integral_add (μ := volume)
      (f := fun x : E ↦ t ^ 2 * (Δ u x) ^ 2 - 2 * t * (Δ u x * (‖∇ u x‖ ^ 2 / u x)))
      (g := fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2)
      ((hD_int.const_mul _).sub (hA_int.const_mul _)) hB_int
    have h2 := integral_sub (μ := volume)
      (f := fun x : E ↦ t ^ 2 * (Δ u x) ^ 2)
      (g := fun x : E ↦ 2 * t * (Δ u x * (‖∇ u x‖ ^ 2 / u x)))
      (hD_int.const_mul _) (hA_int.const_mul _)
    simp only [integral_const_mul] at h1 h2
    have h_eq : (fun x : E ↦ (t * Δ u x - ‖∇ u x‖ ^ 2 / u x) ^ 2) = fun x ↦
        t ^ 2 * (Δ u x) ^ 2 - 2 * t * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) + ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      ext x; ring
    rw [← h2, ← h1, ← h_eq]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hCS : A ^ 2 ≤ D * B := by
    rw [show t ^ 2 * D - 2 * t * A + B = B - A ^ 2 / D by
      dsimp only [t]; field_simp [hD_pos.ne']; ring] at h_nn
    exact ((div_le_iff₀ hD_pos).mp (by linarith)).trans_eq (mul_comm B D)
  have hsq_lt : C₀ * D ^ 2 < A ^ 2 :=
    (show C₀ * D ^ 2 = (C' * D) ^ 2 by rw [mul_pow, Real.sq_sqrt hC0_nn]).trans_lt
      (pow_lt_pow_left₀ hA_gt (mul_nonneg (Real.sqrt_nonneg _) hD_pos.le) (by norm_num))
  have hC0D_lt : C₀ * D < B := by have : C₀ * D ^ 2 < D * B := hsq_lt.trans_le hCS; nlinarith
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) hD_pos.le).trans_lt hC0D_lt

/-- For every positive dimension `0 < finrank ℝ E` and every `δ < -(1 / 3 : ℝ)`, there exists a
strictly positive smooth test function `u : E → ℝ` satisfying all required integrability
hypotheses with `0 < ∫ (Δ u)^2` and `∫ (Δ u)^2 + δ * ∫ Δ u * (‖∇ u‖^2 / u) < 0`. -/
theorem sharpness_functional_endpoint_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hd : 0 < finrank ℝ E) {δ : ℝ} (hδ : δ < -(1 / 3 : ℝ)) :
    ∃ u : E → ℝ, ContDiff ℝ ⊤ u ∧ (∀ x : E, 0 < u x) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun x : E ↦ (u x) ^ p) volume) ∧
      Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
      Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume ∧
      Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume ∧
      0 < ∫ x : E, (Δ u x) ^ 2 ∧
      (∫ x : E, (Δ u x) ^ 2) + δ * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) < 0 := by
  have hδ_neg : δ < 0 := by linarith
  have hC : -(1 / δ) < 3 := by
    rw [← div_neg, div_lt_iff₀ (by linarith : 0 < -δ)]
    linarith
  obtain ⟨u, hu_cd, hu_pos, hu_p, hD_int, hA_int, hB_int, hH_int, hD_pos, hA_gt⟩ :=
    exists_sharpness_upper_bound_three hd hC
  refine ⟨u, hu_cd, hu_pos, hu_p, hD_int, hA_int, hB_int, hH_int, hD_pos, ?_⟩
  have hmul := mul_lt_mul_of_neg_left hA_gt hδ_neg
  have hid : δ * (-(1 / δ) * ∫ x : E, (Δ u x) ^ 2) = -(∫ x : E, (Δ u x) ^ 2) := by
    rw [← mul_assoc, mul_neg, mul_one_div_cancel hδ_neg.ne, neg_one_mul]
  linarith

end MainSharpnessTheorems

end Papers.arxiv_2601_12944
