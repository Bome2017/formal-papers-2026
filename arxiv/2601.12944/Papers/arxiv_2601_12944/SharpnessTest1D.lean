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

public import Papers.arxiv_2601_12944.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Sharpness Profile and Gaussian Decay Helpers

Gaussian moment/isometry estimates and the 1D regularized extremal family
$u_\varepsilon(x) = (x^2 + \varepsilon^2)^{3/4} e^{-x^2}$ establishing sharpness of the
constant $C_u = 3$ in `arXiv:2601.12944v3`.

## Main declarations

- Gaussian decay and isometry helpers: `norm_pow_even_mul_exp_neg_le`,
  `integrable_exp_neg_mul_norm_sq`, `integrable_of_abs_le_mul_exp`,
  `norm_gradient_comp_linearIsometryEquiv`,
  `norm_iteratedFDeriv_two_comp_linearIsometryEquiv_le`,
  `hessianFrobNormSq_le_sq_finrank_mul_norm_sq`, `norm_iteratedFDeriv_two_mul_le`.
- One-dimensional regularized profile and sharpness: `rEps`, `uEps`, `rEps_pos`, `uEps_pos`,
  `contDiff_uEps`, `deriv_uEps`, `deriv_deriv_uEps`, `uEps_and_sqrt_decay_bounds`,
  `uEps_oneDim_integrable`, `oneDim_sharpness`.

## Source correspondence

- `mm.tex`, Section 4 (`mm.tex:985-1287`):
  - One-dimensional extremizing test family $u_\varepsilon$ (`rEps`, `uEps`) and 1D sharpness
    (`oneDim_sharpness`).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section GaussianDecayAndIsometry

/-- Polynomial-Gaussian bound:
$\|x\|^{2k} e^{-a\|x\|^2} \le \frac{k!}{(a/2)^k} e^{-(a/2)\|x\|^2}$ for $a > 0$. -/
theorem norm_pow_even_mul_exp_neg_le {E : Type*} [NormedAddCommGroup E] (k : ℕ)
    {a : ℝ} (ha : 0 < a) (x : E) :
    ‖x‖ ^ (2 * k) * Real.exp (-a * ‖x‖ ^ 2) ≤
      (k.factorial : ℝ) / (a / 2) ^ k * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (a / 2) ^ k * ‖x‖ ^ (2 * k) / (k.factorial : ℝ) ≤ Real.exp ((a / 2) * ‖x‖ ^ 2) := by
    have h := Real.pow_div_factorial_le_exp ((a / 2) * ‖x‖ ^ 2) (by positivity) k
    rwa [mul_pow, ← pow_mul] at h
  have h2 : ‖x‖ ^ (2 * k) ≤ (k.factorial : ℝ) / (a / 2) ^ k * Real.exp ((a / 2) * ‖x‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (half_pos ha) k), mul_comm (k.factorial : ℝ)]
    exact (div_le_iff₀ hk).mp h1
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- The isotropic Gaussian $x \mapsto e^{-b\|x\|^2}$ is Lebesgue integrable for $b > 0$. -/
theorem integrable_exp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) : Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]; positivity

/-- A continuous function dominated by $C e^{-a\|x\|^2}$ ($a > 0$) is Lebesgue integrable. -/
theorem integrable_of_abs_le_mul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) {C a : ℝ} (ha : 0 < a)
    (hbd : ∀ x : E, |f x| ≤ C * Real.exp (-a * ‖x‖ ^ 2)) : Integrable f volume :=
  ((integrable_exp_neg_mul_norm_sq ha).const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

/-- Gradient norm is invariant under precomposition by a linear isometry equivalence. -/
theorem norm_gradient_comp_linearIsometryEquiv {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {f : E' → ℝ} (hf : Differentiable ℝ f) (x : E) :
    ‖∇ (f ∘ e) x‖ = ‖∇ f (e x)‖ := by
  have hcomp : fderiv ℝ (f ∘ e) x = (fderiv ℝ f (e x)).comp (e : E →L[ℝ] E') :=
    ((hf (e x)).hasFDerivAt.comp_continuousLinearMap (e : E →L[ℝ] E') x).fderiv
  rw [gradient, gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map _,
    (InnerProductSpace.toDual ℝ E').symm.norm_map _, hcomp]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

/-- Second Fréchet derivative operator norm is non-increasing under linear isometry equivalence
precomposition. -/
theorem norm_iteratedFDeriv_two_comp_linearIsometryEquiv_le {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E') (f : E' → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 (f ∘ e) x‖ ≤ ‖iteratedFDeriv ℝ 2 f (e x)‖ := by
  have hcomp := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := x) (Set.mem_univ (e x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  rw [show f ∘ ⇑e = f ∘ ⇑e.toContinuousLinearEquiv from rfl, hcomp]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ((iteratedFDeriv ℝ 2 f (e x)).le_opNorm _).trans_eq
    (by congr 1; exact Finset.prod_congr rfl fun i _ ↦ e.norm_map (m i))

/-- Squared Hessian Frobenius norm is bounded by `(finrank ℝ E) ^ 2` times the squared operator norm
of `iteratedFDeriv ℝ 2 g x`. -/
theorem hessianFrobNormSq_le_sq_finrank_mul_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (g : E → ℝ) (x : E) :
    hessianFrobNormSq g x ≤ (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 2 g x‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E; rw [hessianFrobNormSq_def]
  calc ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), (iteratedFDeriv ℝ 2 g x ![b i, b j]) ^ 2
      ≤ ∑ _i : Fin (finrank ℝ E), ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 g x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hn : |iteratedFDeriv ℝ 2 g x ![b i, b j]| ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
            simpa [Real.norm_eq_abs, Fin.prod_univ_two, b.norm_eq_one] using
              (iteratedFDeriv ℝ 2 g x).le_opNorm ![b i, b j]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Product bound for the second Fréchet derivative operator norm of `a * b`. -/
theorem norm_iteratedFDeriv_two_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ a y * b y) x‖ ≤
      |a x| * ‖iteratedFDeriv ℝ 2 b x‖ + 2 * ‖fderiv ℝ a x‖ * ‖fderiv ℝ b x‖ +
        ‖iteratedFDeriv ℝ 2 a x‖ * |b x| := by
  have ha1 := ha.differentiable (by norm_num); have hb1 := hb.differentiable (by norm_num)
  have ha' := ((ha.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  have hb' := ((hb.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have hprod : (fderiv ℝ fun y : E ↦ a y * b y) =
      fun y : E ↦ a y • fderiv ℝ b y + b y • fderiv ℝ a y :=
    funext fun y ↦ fderiv_fun_mul (ha1 y) (hb1 y)
  have hsum : fderiv ℝ (fun y : E ↦ a y • fderiv ℝ b y + b y • fderiv ℝ a y) x =
      fderiv ℝ (fun y ↦ a y • fderiv ℝ b y) x + fderiv ℝ (fun y ↦ b y • fderiv ℝ a y) x :=
    (((ha1 x).fun_smul hb').hasFDerivAt.add ((hb1 x).fun_smul ha').hasFDerivAt).fderiv
  have hd_ab : iteratedFDeriv ℝ 2 (fun y ↦ a y * b y) x m =
      (fderiv ℝ a x (m 0) * fderiv ℝ b x (m 1) + a x * iteratedFDeriv ℝ 2 b x ![m 0, m 1]) +
        (fderiv ℝ b x (m 0) * fderiv ℝ a x (m 1) + b x * iteratedFDeriv ℝ 2 a x ![m 0, m 1]) := by
    rw [iteratedFDeriv_two_apply, hprod, hsum, fderiv_fun_smul (ha1 x) hb',
      fderiv_fun_smul (hb1 x) ha']
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hd_ab, Real.norm_eq_abs, Fin.prod_univ_two]
  have hfg : ∀ (F G : E →L[ℝ] ℝ) (u v : E), |F u| * |G v| ≤ ‖F‖ * ‖u‖ * (‖G‖ * ‖v‖) :=
    fun F G u v ↦ by
      simpa only [Real.norm_eq_abs] using
        mul_le_mul (F.le_opNorm u) (G.le_opNorm v) (norm_nonneg _) (by positivity)
  have hdi : ∀ (f : E → ℝ), |iteratedFDeriv ℝ 2 f x ![m 0, m 1]| ≤
      ‖iteratedFDeriv ℝ 2 f x‖ * (‖m 0‖ * ‖m 1‖) := fun f ↦ by
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 f x).le_opNorm ![m 0, m 1]
  have t1 := abs_add_le
    (fderiv ℝ a x (m 0) * fderiv ℝ b x (m 1) + a x * iteratedFDeriv ℝ 2 b x ![m 0, m 1])
    (fderiv ℝ b x (m 0) * fderiv ℝ a x (m 1) + b x * iteratedFDeriv ℝ 2 a x ![m 0, m 1])
  have t2 := abs_add_le (fderiv ℝ a x (m 0) * fderiv ℝ b x (m 1))
    (a x * iteratedFDeriv ℝ 2 b x ![m 0, m 1])
  have t3 := abs_add_le (fderiv ℝ b x (m 0) * fderiv ℝ a x (m 1))
    (b x * iteratedFDeriv ℝ 2 a x ![m 0, m 1])
  simp only [abs_mul] at t1 t2 t3
  nlinarith [hfg (fderiv ℝ a x) (fderiv ℝ b x) (m 0) (m 1),
    hfg (fderiv ℝ b x) (fderiv ℝ a x) (m 0) (m 1),
    mul_le_mul_of_nonneg_left (hdi b) (abs_nonneg (a x)),
    mul_le_mul_of_nonneg_left (hdi a) (abs_nonneg (b x))]

end GaussianDecayAndIsometry

section OneDimSharpness

/-- Regularized radial factor $r_\varepsilon(x) = (x^2 + \varepsilon^2)^{3/4}$. -/
@[expose] def rEps (ε x : ℝ) : ℝ := (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)

/-- One-dimensional sharpness profile
$u_\varepsilon(x) = (x^2 + \varepsilon^2)^{3/4} e^{-x^2}$. -/
@[expose] def uEps (ε x : ℝ) : ℝ := rEps ε x * Real.exp (-x ^ 2)

/-- Strict positivity of `rEps ε x` for `0 < ε`. -/
theorem rEps_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < rEps ε x :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Strict positivity of `uEps ε x` for `0 < ε`. -/
theorem uEps_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < uEps ε x :=
  mul_pos (rEps_pos hε x) (Real.exp_pos _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `uEps ε` for `0 < ε`. -/
theorem contDiff_uEps {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (uEps ε) :=
  (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun _ ↦ by positivity).mul
    (contDiff_id.pow 2).neg.exp

private lemma hasDerivAt_rpow_quad {ε : ℝ} (hε : 0 < ε) (p x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε ^ 2) ^ p) (2 * p * x * (x ^ 2 + ε ^ 2) ^ (p - 1)) x :=
  (((hasDerivAt_pow 2 x).add_const (ε ^ 2)).rpow_const (p := p)
    (Or.inl (by positivity : x ^ 2 + ε ^ 2 ≠ 0))).congr_deriv (by ring)

private lemma hasDerivAt_rEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (rEps ε) ((3 / 2 : ℝ) * x * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) x :=
  (hasDerivAt_rpow_quad hε ((3 : ℝ) / 4) x).congr_deriv
    (by rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num]; ring)

private lemma hasDerivAt_deriv_rEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (deriv (rEps ε))
      ((3 / 4 : ℝ) * (x ^ 2 + 2 * ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)) x := by
  rw [show deriv (rEps ε) = fun y : ℝ ↦ (3 / 2 : ℝ) * y * (y ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) from
    funext fun y ↦ (hasDerivAt_rEps hε y).deriv]
  have h1 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y) (3 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
  have h2 := (hasDerivAt_rpow_quad hε (-(1 : ℝ) / 4) x).congr_deriv
    (by rw [show -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 by norm_num])
  refine (h1.mul h2).congr_deriv ?_
  have hs : (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) =
      (x ^ 2 + ε ^ 2) ^ (1 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_add (by positivity : 0 < x ^ 2 + ε ^ 2)]; congr 1; norm_num
  rw [hs, Real.rpow_one]; ring

private lemma hasDerivAt_neg_sq_exp (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) ((-2 * c * x) * Real.exp (-c * x ^ 2)) x :=
  (((hasDerivAt_pow 2 x).const_mul (-c)).exp).congr_deriv (by simp; ring)

/-- Explicit formula for the first derivative `deriv (uEps ε) x` for `0 < ε`. -/
theorem deriv_uEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (uEps ε) x = ((3 / 2 : ℝ) * x * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) -
      2 * x * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)) * Real.exp (-x ^ 2) := by
  have hg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
    simpa using hasDerivAt_neg_sq_exp 1 x
  rw [show uEps ε = rEps ε * fun y : ℝ ↦ Real.exp (-y ^ 2) from rfl,
    ((hasDerivAt_rEps hε x).mul hg).deriv]; simp only [rEps]; ring

/-- Explicit formula for the second derivative `deriv (deriv (uEps ε)) x` for `0 < ε`. -/
theorem deriv_deriv_uEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (uEps ε)) x = ((3 / 4 : ℝ) * (x ^ 2 + 2 * ε ^ 2) *
      (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) - 6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) +
      (4 * x ^ 2 - 2) * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)) * Real.exp (-x ^ 2) := by
  rw [show deriv (uEps ε) = fun y : ℝ ↦ ((3 / 2 : ℝ) * y * (y ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) -
      2 * y * (y ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)) * Real.exp (-y ^ 2) from funext (deriv_uEps hε)]
  have hf1 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y * (y ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4))
      ((3 / 4 : ℝ) * (x ^ 2 + 2 * ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)) x := by
    rw [show (fun y : ℝ ↦ (3 / 2 : ℝ) * y * (y ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) = deriv (rEps ε) from
      funext fun y ↦ (hasDerivAt_rEps hε y).deriv.symm]; exact hasDerivAt_deriv_rEps hε x
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h2 := (hasDerivAt_rpow_quad hε ((3 : ℝ) / 4) x).congr_deriv
    (by rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num])
  have hf2 : HasDerivAt (fun y : ℝ ↦ 2 * y * (y ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4))
      (2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) + 3 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) x :=
    (h1.mul h2).congr_deriv (by ring)
  have hg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
    simpa using hasDerivAt_neg_sq_exp 1 x
  refine ((hf1.sub hf2).mul hg).deriv.trans ?_; simp only [Pi.sub_apply]; ring

private lemma deriv_uEps_sq_div {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (deriv (uEps ε) x) ^ 2 / uEps ε x = ((9 / 4 : ℝ) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) -
      6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) +
      4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)) * Real.exp (-x ^ 2) := by
  have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hsne : (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hr_pow : ((x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) ^ 2 =
      (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast ((x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_add hpos]; congr 1; norm_num
  rw [deriv_uEps hε, uEps, rEps]
  have hdiv : ((3 / 2 : ℝ) * x * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) -
        2 * x * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)) ^ 2 / (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) =
      (9 / 4 : ℝ) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) -
        6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) +
        4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) := by
    rw [sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, hr_pow]; field_simp [hsne]; ring
  rw [mul_pow, div_mul_eq_div_mul_one_div, ← hdiv, sq (Real.exp (-x ^ 2)), mul_div_assoc]
  have he := (Real.exp_pos (-x ^ 2)).ne'; field_simp [he]

private lemma one_add_pow_four_mul_exp_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (1 + x ^ 4) * Real.exp (-a * x ^ 2) ≤
      (1 + 2 / (a / 2) ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
  have hx4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have h4' : x ^ 4 * Real.exp (-a * x ^ 2) ≤ 2 / (a / 2) ^ 2 * Real.exp (-(a / 2) * x ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs, hx4, Nat.factorial] using norm_pow_even_mul_exp_neg_le 2 ha x
  have h1 : Real.exp (-a * x ^ 2) ≤ Real.exp (-(a / 2) * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  linarith

private lemma poly_rpow_quad_le {ε : ℝ} (hε : 0 < ε) (q : ℝ) (hq : q ≤ 1) :
    ∃ C > 0, ∀ k ≤ 2, ∀ x : ℝ, |x| ^ k * (x ^ 2 + ε ^ 2) ^ q ≤ C * (1 + x ^ 4) := by
  refine ⟨max (1 + ε ^ 2) ((ε ^ 2) ^ q) * 2, by positivity, fun k hk x ↦ ?_⟩
  have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hpow : ∀ j ≤ 4, |x| ^ j ≤ 1 + x ^ 4 := fun j hj ↦ by
    rcases le_total |x| 1 with hx1 | hx1
    · exact (pow_le_one₀ (abs_nonneg x) hx1).trans (le_add_of_nonneg_right (by positivity))
    · have hx4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      exact (pow_le_pow_right₀ hx1 hj).trans (by linarith)
  have hq_bd : (x ^ 2 + ε ^ 2) ^ q ≤ max (1 + ε ^ 2) ((ε ^ 2) ^ q) * (1 + x ^ 2) := by
    rcases le_total q 0 with hq0 | hq0
    · exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by linarith [sq_nonneg x]) hq0).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
          (by linarith [sq_nonneg x])))
    · have h1 : (x ^ 2 + ε ^ 2) ^ q ≤ (1 + ε ^ 2) * (1 + x ^ 2) := by
        rcases le_total (x ^ 2 + ε ^ 2) 1 with hs1 | hs1
        · exact (Real.rpow_le_one hpos.le hs1 hq0).trans (by nlinarith [sq_nonneg ε, sq_nonneg x])
        · exact (Real.rpow_le_rpow_of_exponent_le hs1 hq).trans
            (by rw [Real.rpow_one]; nlinarith [sq_nonneg ε, sq_nonneg x])
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hprod : |x| ^ k * (1 + x ^ 2) ≤ 2 * (1 + x ^ 4) := by
    rw [mul_add, mul_one, ← sq_abs x, ← pow_add]
    linarith [hpow k (by omega), hpow (k + 2) (by omega)]
  calc |x| ^ k * (x ^ 2 + ε ^ 2) ^ q
      ≤ |x| ^ k * (max (1 + ε ^ 2) ((ε ^ 2) ^ q) * (1 + x ^ 2)) := by gcongr
    _ = max (1 + ε ^ 2) ((ε ^ 2) ^ q) * (|x| ^ k * (1 + x ^ 2)) := by ring
    _ ≤ max (1 + ε ^ 2) ((ε ^ 2) ^ q) * (2 * (1 + x ^ 4)) := by gcongr
    _ = _ := by ring

private lemma rpow_quad_mul_exp_decay_bounds {ε c p : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ M > 0, ∀ x : ℝ,
      |(fun y ↦ (y ^ 2 + ε ^ 2) ^ p * Real.exp (-c * y ^ 2)) x| ≤ M * Real.exp (-(c / 2) * x ^ 2) ∧
      |deriv (fun y ↦ (y ^ 2 + ε ^ 2) ^ p * Real.exp (-c * y ^ 2)) x| ≤
        M * Real.exp (-(c / 2) * x ^ 2) ∧
      |deriv (deriv (fun y ↦ (y ^ 2 + ε ^ 2) ^ p * Real.exp (-c * y ^ 2))) x| ≤
        M * Real.exp (-(c / 2) * x ^ 2) := by
  let f : ℝ → ℝ := fun y ↦ (y ^ 2 + ε ^ 2) ^ p * Real.exp (-c * y ^ 2)
  have hf1 : ∀ x : ℝ, HasDerivAt f
      ((2 * p * x * (x ^ 2 + ε ^ 2) ^ (p - 1) - 2 * c * x * (x ^ 2 + ε ^ 2) ^ p) *
        Real.exp (-c * x ^ 2)) x := fun x ↦
    ((hasDerivAt_rpow_quad hε p x).mul (hasDerivAt_neg_sq_exp c x)).congr_deriv (by ring)
  have hf2 : ∀ x : ℝ, HasDerivAt (deriv f)
      ((2 * p * (x ^ 2 + ε ^ 2) ^ (p - 1) + 4 * p * (p - 1) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 2) -
        8 * p * c * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 1) +
        (4 * c ^ 2 * x ^ 2 - 2 * c) * (x ^ 2 + ε ^ 2) ^ p) * Real.exp (-c * x ^ 2)) x := fun x ↦ by
    rw [show deriv f = fun y : ℝ ↦ (2 * p * y * (y ^ 2 + ε ^ 2) ^ (p - 1) -
        2 * c * y * (y ^ 2 + ε ^ 2) ^ p) * Real.exp (-c * y ^ 2) from funext fun y ↦ (hf1 y).deriv]
    have ha1 := (by simpa using (hasDerivAt_id x).const_mul (2 * p) :
      HasDerivAt (fun y : ℝ ↦ 2 * p * y) (2 * p) x).mul (hasDerivAt_rpow_quad hε (p - 1) x)
    have ha2 := (by simpa using (hasDerivAt_id x).const_mul (2 * c) :
      HasDerivAt (fun y : ℝ ↦ 2 * c * y) (2 * c) x).mul (hasDerivAt_rpow_quad hε p x)
    refine ((ha1.sub ha2).mul (hasDerivAt_neg_sq_exp c x)).congr_deriv ?_
    have hp12 : p - 1 - 1 = p - 2 := by ring
    simp only [Pi.mul_apply, Pi.sub_apply, hp12]; ring
  obtain ⟨B₀, hB₀, h0⟩ := poly_rpow_quad_le hε p hp1
  obtain ⟨B₁, _, h1⟩ := poly_rpow_quad_le hε (p - 1) (by linarith)
  obtain ⟨B₂, _, h2⟩ := poly_rpow_quad_le hε (p - 2) (by linarith)
  set B := max B₀ (max B₁ B₂); have _hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  set K₀ := B * (1 + 4 * p + 4 * c + |4 * p * (p - 1)| + 8 * p * c + 4 * c ^ 2)
  refine ⟨K₀ * (1 + 2 / (c / 2) ^ 2), by positivity, fun x ↦ ?_⟩
  have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hfin : ∀ y : ℝ, |y| ≤ K₀ * (1 + x ^ 4) * Real.exp (-c * x ^ 2) →
      |y| ≤ K₀ * (1 + 2 / (c / 2) ^ 2) * Real.exp (-(c / 2) * x ^ 2) := fun y hy ↦ by
    calc |y| ≤ K₀ * ((1 + x ^ 4) * Real.exp (-c * x ^ 2)) := hy.trans_eq (by ring)
      _ ≤ K₀ * ((1 + 2 / (c / 2) ^ 2) * Real.exp (-(c / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_four_mul_exp_le hc x) (by positivity)
      _ = _ := by ring
  have hterm : ∀ (a q : ℝ) (k : ℕ), q ∈ ({p, p - 1, p - 2} : Set ℝ) → k ≤ 2 →
      |a * x ^ k * (x ^ 2 + ε ^ 2) ^ q| ≤ |a| * (B * (1 + x ^ 4)) := fun a q k hq hk ↦ by
    have hbd : |x| ^ k * (x ^ 2 + ε ^ 2) ^ q ≤ B * (1 + x ^ 4) := by
      rcases hq with rfl | rfl | rfl
      · exact (h0 k hk x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (h1 k hk x).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · exact (h2 k hk x).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hpos.le _), mul_assoc |a|]
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have ha0 : 0 ≤ 8 * p * c := by positivity
  have _ha1 : 0 ≤ 4 * c ^ 2 := by positivity
  have ha2 : 0 ≤ |4 * p * (p - 1)| := abs_nonneg _; have hB1 : 0 ≤ B * (1 + x ^ 4) := by positivity
  refine ⟨hfin _ ?_, hfin _ ?_, hfin _ ?_⟩
  · dsimp only [f]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := hterm 1 p 0 (by simp) (by omega)
    simp only [pow_zero, mul_one, one_mul, abs_one] at hb
    exact mul_le_mul_of_nonneg_right (hb.trans (by nlinarith)) (Real.exp_pos _).le
  · rw [(hf1 x).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have t1 := hterm (2 * p) (p - 1) 1 (by simp) (by omega)
    have t2 := hterm (2 * c) p 1 (by simp) (by omega)
    simp only [pow_one, abs_of_pos (by positivity : 0 < 2 * p),
      abs_of_pos (by positivity : 0 < 2 * c)] at t1 t2
    have htri := abs_sub (2 * p * x * (x ^ 2 + ε ^ 2) ^ (p - 1)) (2 * c * x * (x ^ 2 + ε ^ 2) ^ p)
    nlinarith
  · rw [(hf2 x).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have t1 := hterm (2 * p) (p - 1) 0 (by simp) (by omega)
    have t2 := hterm (4 * p * (p - 1)) (p - 2) 2 (by simp) (by omega)
    have t3 := hterm (8 * p * c) (p - 1) 2 (by simp) (by omega)
    have t4 := hterm (4 * c ^ 2) p 2 (by simp) (by omega)
    have t5 := hterm (2 * c) p 0 (by simp) (by omega)
    simp only [pow_zero, mul_one, abs_of_pos (by positivity : 0 < 2 * p),
      abs_of_pos (by positivity : 0 < 8 * p * c), abs_of_pos (by positivity : 0 < 4 * c ^ 2),
      abs_of_pos (by positivity : 0 < 2 * c)] at t1 t2 t3 t4 t5
    set z1 := 2 * p * (x ^ 2 + ε ^ 2) ^ (p - 1) +
      4 * p * (p - 1) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 2)
    set z2 := 8 * p * c * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 1)
    set z3 := 4 * c ^ 2 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ p - 2 * c * (x ^ 2 + ε ^ 2) ^ p
    have heq : 2 * p * (x ^ 2 + ε ^ 2) ^ (p - 1) +
        4 * p * (p - 1) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 2) -
        8 * p * c * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 1) +
        (4 * c ^ 2 * x ^ 2 - 2 * c) * (x ^ 2 + ε ^ 2) ^ p = (z1 - z2) + z3 := by
      dsimp only [z1, z2, z3]; ring
    rw [heq]; have htri := abs_add_le (z1 - z2) z3; have h12 := abs_sub z1 z2
    have h1a := abs_add_le (2 * p * (x ^ 2 + ε ^ 2) ^ (p - 1))
      (4 * p * (p - 1) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (p - 2))
    have h3a := abs_sub (4 * c ^ 2 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ p) (2 * c * (x ^ 2 + ε ^ 2) ^ p)
    nlinarith

/-- Gaussian decay bounds on `uEps ε`, `√(uEps ε)`, and their first two derivatives for `0 < ε`. -/
theorem uEps_and_sqrt_decay_bounds {ε : ℝ} (hε : 0 < ε) :
    (∃ M > 0, ∀ x : ℝ, |uEps ε x| ≤ M * Real.exp (-x ^ 2 / 2) ∧
      |deriv (uEps ε) x| ≤ M * Real.exp (-x ^ 2 / 2) ∧
      |deriv (deriv (uEps ε)) x| ≤ M * Real.exp (-x ^ 2 / 2)) ∧
    (∃ Mv > 0, ∀ x : ℝ, |√(uEps ε x)| ≤ Mv * Real.exp (-x ^ 2 / 4) ∧
      |deriv (fun y ↦ √(uEps ε y)) x| ≤ Mv * Real.exp (-x ^ 2 / 4) ∧
      |deriv (deriv (fun y ↦ √(uEps ε y))) x| ≤ Mv * Real.exp (-x ^ 2 / 4)) := by
  have hu_eq : (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-(1 : ℝ) * x ^ 2)) =
      uEps ε := by ext x; simp [uEps, rEps]
  have hv_eq : (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 8) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun x : ℝ ↦ √(uEps ε x) := by
    ext x; rw [← Real.sqrt_sq (by positivity : 0 ≤ (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 8) *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2))]
    congr 1; rw [mul_pow, ← Real.rpow_natCast ((x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 8)) 2,
      ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
    simp only [uEps, rEps, Nat.cast_ofNat]; congr 2 <;> ring
  obtain ⟨M, hM, h1⟩ := rpow_quad_mul_exp_decay_bounds hε (c := 1) (p := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mv, hMv, h2⟩ := rpow_quad_mul_exp_decay_bounds hε (c := 1 / 2) (p := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hu_eq] at h1; rw [hv_eq] at h2
  exact ⟨⟨M, hM, fun x ↦ by
      simpa only [show -((1 : ℝ) / 2) * x ^ 2 = -x ^ 2 / 2 by ring] using h1 x⟩,
    ⟨Mv, hMv, fun x ↦ by
      simpa only [show -((1 / 2 : ℝ) / 2) * x ^ 2 = -x ^ 2 / 4 by ring] using h2 x⟩⟩

private def oneDimR2 (ε x : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (x ^ 2 + 2 * ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)

private def oneDimE2 (ε x : ℝ) : ℝ :=
  -6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + (4 * x ^ 2 - 2) * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)

private def oneDimQ1 (ε x : ℝ) : ℝ := (9 / 4 : ℝ) * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)

private def oneDimE1 (ε x : ℝ) : ℝ :=
  -6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + 4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)

private def oneDimL (C₀ ε x : ℝ) : ℝ := oneDimR2 ε x * oneDimQ1 ε x - C₀ * (oneDimR2 ε x) ^ 2

private def oneDimErr (C₀ ε x : ℝ) : ℝ :=
  oneDimR2 ε x * oneDimE1 ε x + oneDimE2 ε x * oneDimQ1 ε x + oneDimE2 ε x * oneDimE1 ε x -
    C₀ * (2 * oneDimR2 ε x * oneDimE2 ε x + (oneDimE2 ε x) ^ 2)

private lemma continuous_rpow_quad {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    Continuous (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ p) :=
  ((continuous_pow 2).add continuous_const).rpow_const fun y ↦
    Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_pos hε)).ne'

private lemma continuous_oneDimL {C₀ ε : ℝ} (hε0 : 0 < ε) : Continuous (oneDimL C₀ ε) := by
  unfold oneDimL oneDimR2 oneDimQ1; fun_prop (disch := intro x; positivity)

private lemma continuous_oneDimErr {C₀ ε : ℝ} (hε0 : 0 < ε) : Continuous (oneDimErr C₀ ε) := by
  unfold oneDimErr oneDimR2 oneDimE2 oneDimQ1 oneDimE1; fun_prop (disch := intro x; positivity)

private lemma exp_neg_sq_mul_self (x : ℝ) :
    Real.exp (-x ^ 2) * Real.exp (-x ^ 2) = Real.exp (-2 * x ^ 2) := by rw [← Real.exp_add]; ring_nf

private lemma uEps_deriv2_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (uEps ε)) x = (oneDimR2 ε x + oneDimE2 ε x) * Real.exp (-x ^ 2) := by
  rw [deriv_deriv_uEps hε]; dsimp only [oneDimR2, oneDimE2]; ring

private lemma uEps_q_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (deriv (uEps ε) x) ^ 2 / uEps ε x = (oneDimQ1 ε x + oneDimE1 ε x) * Real.exp (-x ^ 2) := by
  rw [deriv_uEps_sq_div hε]; dsimp only [oneDimQ1, oneDimE1]; ring

private lemma intervalIntegral_split_symm {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    ∫ x in (-1 : ℝ)..1, g x =
      (∫ x in (-1 : ℝ)..(-a), g x) + (∫ x in (-a)..a, g x) + (∫ x in a..1, g x) := by
  have h1 := hg.intervalIntegrable (μ := volume) (-1) (-a)
  have h2 := hg.intervalIntegrable (μ := volume) (-a) a
  have h3 := hg.intervalIntegrable (μ := volume) a 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma rpow_one_add {s q : ℝ} (hs : 0 < s) : s * s ^ q = s ^ (1 + q) := by
  conv_lhs =>
    congr
    rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs]

private lemma rpow_sq_two {x q : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ q = x ^ (2 * q) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; simp

private lemma oneDim_tail_bound {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ M_tail ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, 1 ≤ |x| →
      |deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
        C * (deriv (deriv (uEps ε)) x) ^ 2| ≤
        M_tail * (1 + x ^ 2) ^ 4 * Real.exp (-2 * x ^ 2) := by
  refine ⟨14 * 13 + C * 14 ^ 2, by positivity, fun ε hε x hx ↦ ?_⟩
  have hε0 := hε.1; have hε1 := hε.2; have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hs1 : 1 ≤ x ^ 2 + ε ^ 2 := by
    have : 1 ≤ x ^ 2 := by simpa [sq_abs] using one_le_pow₀ (n := 2) hx
    linarith [sq_nonneg ε]
  have hs_le : x ^ 2 + ε ^ 2 ≤ 1 + x ^ 2 := by nlinarith
  have hm14 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num : -(1 : ℝ) / 4 ≤ 0)
  have hm54 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num : -(5 : ℝ) / 4 ≤ 0)
  have hp34 : (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) ≤ 1 + x ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans
      (by simpa using hs_le)
  have h1sq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  have hx_le : x ^ 2 ≤ 1 + x ^ 2 := by linarith
  have hR2 : |oneDimR2 ε x| ≤ 2 * (1 + x ^ 2) ^ 2 := by
    rw [abs_of_nonneg (by dsimp only [oneDimR2]; positivity)]
    have : oneDimR2 ε x ≤ (3 / 4 : ℝ) * (2 * (1 + x ^ 2)) * 1 := by
      dsimp only [oneDimR2]; gcongr; nlinarith
    nlinarith
  have hQ1 : |oneDimQ1 ε x| ≤ 3 * (1 + x ^ 2) ^ 2 := by
    rw [abs_of_nonneg (by dsimp only [oneDimQ1]; positivity)]
    have : oneDimQ1 ε x ≤ (9 / 4 : ℝ) * (1 + x ^ 2) * 1 := by dsimp only [oneDimQ1]; gcongr
    nlinarith
  have ha_neg : |-6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)| ≤ 6 * (1 + x ^ 2) ^ 2 := by
    rw [abs_mul, abs_mul, show |(-6 : ℝ)| = 6 by norm_num, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have : 6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 6 * (1 + x ^ 2) * 1 := by gcongr
    nlinarith
  have hE1 : |oneDimE1 ε x| ≤ 10 * (1 + x ^ 2) ^ 2 := by
    have hb : |4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)| ≤ 4 * (1 + x ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have : 4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) ≤ 4 * (1 + x ^ 2) * (1 + x ^ 2) := by
        gcongr
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hE2 : |oneDimE2 ε x| ≤ 12 * (1 + x ^ 2) ^ 2 := by
    have hb : |(4 * x ^ 2 - 2) * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)| ≤ 6 * (1 + x ^ 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hc : |4 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) := by rw [abs_le]; constructor <;> nlinarith
      exact (mul_le_mul hc hp34 (Real.rpow_nonneg hpos.le _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  rw [show deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
      C * (deriv (deriv (uEps ε)) x) ^ 2 = ((oneDimR2 ε x + oneDimE2 ε x) *
      (oneDimQ1 ε x + oneDimE1 ε x) - C * (oneDimR2 ε x + oneDimE2 ε x) ^ 2) *
      Real.exp (-2 * x ^ 2) from by
        rw [uEps_deriv2_eq hε0, uEps_q_eq hε0, ← exp_neg_sq_mul_self]; ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsum1 : |oneDimR2 ε x + oneDimE2 ε x| ≤ 14 * (1 + x ^ 2) ^ 2 :=
    (abs_add_le _ _).trans (by linarith)
  have hsum2 : |oneDimQ1 ε x + oneDimE1 ε x| ≤ 13 * (1 + x ^ 2) ^ 2 :=
    (abs_add_le _ _).trans (by linarith)
  have htri : |(oneDimR2 ε x + oneDimE2 ε x) * (oneDimQ1 ε x + oneDimE1 ε x) -
      C * (oneDimR2 ε x + oneDimE2 ε x) ^ 2| ≤ |oneDimR2 ε x + oneDimE2 ε x| *
      |oneDimQ1 ε x + oneDimE1 ε x| + C * |oneDimR2 ε x + oneDimE2 ε x| ^ 2 := by
    refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hC0]
  have hbd := (add_le_add (mul_le_mul hsum1 hsum2 (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsum1 2) hC0)).trans_eq
    (by ring : _ = (14 * 13 + C * 14 ^ 2) * (1 + x ^ 2) ^ 4)
  exact mul_le_mul_of_nonneg_right (htri.trans hbd) (Real.exp_pos _).le

private lemma oneDim_inv_sqrt_interval_bound {ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK : 0 < K) (hKe : K * ε ≤ 1) :
    ∫ x in (-1 : ℝ)..1, (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 4 + 2 * K := by
  set a := K * ε; have ha : 0 < a := by positivity
  have hcont := continuous_rpow_quad hε (-(1 : ℝ) / 4)
  have hsplit := intervalIntegral_split_symm hcont a
  have h3 : ∫ x in a..1, (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 2 := by
    have hd : ∀ x ∈ Set.uIcc a 1,
        HasDerivAt (fun y : ℝ ↦ 2 * y ^ ((1 : ℝ) / 2)) (x ^ (-(1 : ℝ) / 2)) x := fun x hx ↦ by
      rw [Set.uIcc_of_le hKe] at hx
      refine (((hasDerivAt_id x).rpow_const (p := (1 : ℝ) / 2)
        (Or.inl (lt_of_lt_of_le ha hx.1).ne')).const_mul 2).congr_deriv ?_
      dsimp only [id_eq]; rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]; ring
    have hic : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2)) volume a 1 :=
      ContinuousOn.intervalIntegrable fun x hx ↦ by
        rw [Set.uIcc_of_le hKe] at hx
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
    have h_pos : ∫ x in a..1, x ^ (-(1 : ℝ) / 2) ≤ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hic]
      have h2a : 0 ≤ 2 * a ^ ((1 : ℝ) / 2) := by positivity
      norm_num; linarith
    refine (intervalIntegral.integral_mono_on hKe (hcont.intervalIntegrable (μ := volume) a 1)
      hic fun x hx ↦ ?_).trans h_pos
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) (by linarith [sq_nonneg ε])
      (by norm_num)).trans_eq (by rw [rpow_sq_two hx0.le]; congr 1; norm_num)
  have h1 : ∫ x in (-1 : ℝ)..(-a), (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 2 := by
    have hev := intervalIntegral.integral_comp_neg (a := a) (b := 1)
      (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4))
    rw [show (fun x : ℝ ↦ ((-x) ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) =
      fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) from funext fun x ↦ by ring_nf] at hev
    rwa [← hev]
  have h2 : ∫ x in (-a)..a, (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 2 * K := by
    have hpt : ∀ x ∈ Set.Icc (-a) a,
        (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ ε ^ (-(1 : ℝ) / 2) := fun x _ ↦
      (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by linarith [sq_nonneg x])
        (by norm_num)).trans_eq (by rw [rpow_sq_two hε.le]; congr 1; norm_num)
    have hmono := intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
      (hcont.intervalIntegrable (μ := volume) (-a) a) (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hε_half : ε * ε ^ (-(1 : ℝ) / 2) = ε ^ ((1 : ℝ) / 2) := by
      rw [rpow_one_add hε]; congr 1; norm_num
    have hε_le1 := Real.rpow_le_one hε.le hε1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc ∫ x in (-a)..a, (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ (a - -a) * ε ^ (-(1 : ℝ) / 2) := hmono
      _ = 2 * K * ε ^ ((1 : ℝ) / 2) := by dsimp only [a]; rw [← hε_half]; ring
      _ ≤ 2 * K := by nlinarith
  linarith

private lemma oneDim_integral_split {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = (∫ x in Iic (-1 : ℝ), f x) + (∫ x in (-1 : ℝ)..1, f x) +
      (∫ x in Ioi (1 : ℝ), f x) := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (1 : ℝ)) hf.integrableOn hf.integrableOn
  have h2 := intervalIntegral.integral_Iic_sub_Iic (a := (-1 : ℝ)) (b := (1 : ℝ))
    hf.integrableOn hf.integrableOn
  linarith

private lemma sq_deriv_div_eq_four_sq_deriv_sqrt {u : ℝ → ℝ} {x : ℝ}
    (hu_diff : DifferentiableAt ℝ u x) (hu_pos : 0 < u x) :
    (deriv u x) ^ 2 / u x = 4 * (deriv (fun y : ℝ ↦ √(u y)) x) ^ 2 := by
  have hd : HasDerivAt (fun y : ℝ ↦ √(u y)) (deriv u x / (2 * √(u x))) x := by
    simpa [div_eq_mul_inv, mul_comm] using hu_diff.hasDerivAt.sqrt hu_pos.ne'
  rw [hd.deriv, div_pow, mul_pow, Real.sq_sqrt hu_pos.le]; field_simp [hu_pos.ne']; ring

/-- Global integrability of `(uEps ε)''^2`, `(uEps ε)'^2 / uEps ε`, and their product for
`0 < ε`. -/
theorem uEps_oneDim_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ (deriv (deriv (uEps ε)) x) ^ 2) volume ∧
    Integrable (fun x : ℝ ↦ (deriv (uEps ε) x) ^ 2 / uEps ε x) volume ∧
    Integrable (fun x : ℝ ↦
      deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x)) volume := by
  obtain ⟨⟨M, _, hM⟩, ⟨Mv, _, hMv⟩⟩ := uEps_and_sqrt_decay_bounds hε
  have hcu := contDiff_uEps hε; have hc1 := hcu.continuous_deriv (by simp)
  have hc2 := ((hcu.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv' (n := 1)).continuous_deriv (by simp)
  have hcq : Continuous (fun x : ℝ ↦ (deriv (uEps ε) x) ^ 2 / uEps ε x) :=
    (hc1.pow 2).div hcu.continuous fun x ↦ (uEps_pos hε x).ne'
  have hq_bd : ∀ x : ℝ, (deriv (uEps ε) x) ^ 2 / uEps ε x ≤ 4 * Mv ^ 2 * Real.exp (-x ^ 2 / 2) :=
    fun x ↦ by
      rw [sq_deriv_div_eq_four_sq_deriv_sqrt ((hcu.differentiable (by simp)) x) (uEps_pos hε x),
        ← sq_abs]
      calc 4 * |deriv (fun y : ℝ ↦ √(uEps ε y)) x| ^ 2
          ≤ 4 * (Mv * Real.exp (-x ^ 2 / 4)) ^ 2 := by gcongr; exact (hMv x).2.1
        _ = 4 * Mv ^ 2 * Real.exp (-x ^ 2 / 2) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show ((2 : ℕ) : ℝ) * (-x ^ 2 / 4) = -x ^ 2 / 2 by norm_num; ring]; ring
  refine ⟨integrable_of_abs_le_mul_exp (hc2.pow 2) (C := M ^ 2) one_pos fun x ↦ ?_,
    integrable_of_abs_le_mul_exp hcq (C := 4 * Mv ^ 2) (by norm_num : (0 : ℝ) < 1 / 2) fun x ↦ ?_,
    integrable_of_abs_le_mul_exp (hc2.mul hcq) (C := 4 * M * Mv ^ 2) one_pos fun x ↦ ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (deriv (deriv (uEps ε)) x)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hM x).2.2 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring)
  · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (uEps_pos hε x).le)]
    exact (hq_bd x).trans_eq (by simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring)
  · rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (uEps_pos hε x).le)]
    exact ((mul_le_mul (hM x).2.2 (hq_bd x) (div_nonneg (sq_nonneg _) (uEps_pos hε x).le)
      (by positivity)).trans_eq (by ring : _ = 4 * M * Mv ^ 2 * (Real.exp (-x ^ 2 / 2) *
        Real.exp (-x ^ 2 / 2)))).trans_eq
      (by rw [← Real.exp_add]; simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring)

private lemma oneDim_tail_integral_bound {C₀ : ℝ} (hC0 : 0 ≤ C₀) :
    ∃ T ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      let F : ℝ → ℝ := fun x ↦ deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
        C₀ * (deriv (deriv (uEps ε)) x) ^ 2;
      -T ≤ ∫ x in Iic (-1 : ℝ), F x ∧ -T ≤ ∫ x in Ioi (1 : ℝ), F x := by
  obtain ⟨M_tail, _, htail⟩ := oneDim_tail_bound hC0
  set g_tail : ℝ → ℝ := fun x ↦ M_tail * (1 + x ^ 2) ^ 4 * Real.exp (-2 * x ^ 2)
  have hg_tail_int : Integrable g_tail volume := by
    refine integrable_of_abs_le_mul_exp (by unfold g_tail; fun_prop)
      (C := 16 * M_tail * (1 + ((4 : ℕ).factorial : ℝ))) one_pos fun x ↦ ?_
    rw [abs_of_nonneg (by dsimp only [g_tail]; positivity)]
    have hpow : (1 + x ^ 2) ^ 4 ≤ 16 * (1 + x ^ 8) := by
      rcases le_total |x| 1 with hx1 | hx1
      · have hxsq : x ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_one₀ (abs_nonneg x) hx1 (n := 2)
        have h16 : (1 + x ^ 2) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        nlinarith [pow_nonneg (sq_nonneg x) 4]
      · have hxsq : 1 ≤ x ^ 2 := by simpa [sq_abs] using one_le_pow₀ (n := 2) hx1
        have h2x : (1 + x ^ 2) ^ 4 ≤ (2 * x ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        nlinarith [show (2 * x ^ 2) ^ 4 = 16 * x ^ 8 by ring]
    have hx8 : |x| ^ (2 * 4) = x ^ 8 := by rw [pow_mul, sq_abs]; ring
    have h8 := norm_pow_even_mul_exp_neg_le 4 (by norm_num : (0 : ℝ) < 2) x
    simp only [Real.norm_eq_abs, sq_abs, hx8] at h8
    have hexp1 : Real.exp (-2 * x ^ 2) ≤ Real.exp (-x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    calc M_tail * (1 + x ^ 2) ^ 4 * Real.exp (-2 * x ^ 2)
        ≤ M_tail * (16 * (1 + x ^ 8)) * Real.exp (-2 * x ^ 2) := by gcongr
      _ = 16 * M_tail * (Real.exp (-2 * x ^ 2) + x ^ 8 * Real.exp (-2 * x ^ 2)) := by ring
      _ ≤ 16 * M_tail * (Real.exp (-x ^ 2) + ((4 : ℕ).factorial : ℝ) * Real.exp (-x ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp1 (by simpa using h8)) (by positivity)
      _ = 16 * M_tail * (1 + ((4 : ℕ).factorial : ℝ)) * Real.exp (-1 * ‖x‖ ^ 2) := by
          simp only [Real.norm_eq_abs, sq_abs]; ring
  set T := ∫ x : ℝ, g_tail x
  refine ⟨T, integral_nonneg fun x ↦ by dsimp only [g_tail]; positivity, fun ε hε ↦ ?_⟩
  obtain ⟨hd2_int, _, hprod_int⟩ := uEps_oneDim_integrable hε.1
  set F : ℝ → ℝ := fun x ↦ deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
    C₀ * (deriv (deriv (uEps ε)) x) ^ 2
  have hF_int : Integrable F volume := hprod_int.sub (hd2_int.const_mul C₀)
  have hset : ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, 1 ≤ |x|) → -T ≤ ∫ x in S, F x :=
    fun S hSm hS ↦ by
      have hmono : ∫ x in S, |F x| ≤ T :=
        (setIntegral_mono_on hF_int.abs.integrableOn hg_tail_int.integrableOn hSm
          fun x hx ↦ htail ε hε x (hS x hx)).trans (setIntegral_le_integral hg_tail_int
            (Eventually.of_forall fun x ↦ by dsimp only [g_tail]; positivity))
      have habs := (neg_le_abs (∫ x in S, F x)).trans
        (abs_integral_le_integral_abs (μ := volume.restrict S) (f := F)); linarith
  exact ⟨hset (Iic (-1)) measurableSet_Iic fun x hx ↦ by
      have := Set.mem_Iic.mp hx; rw [abs_of_nonpos (by linarith)]; linarith,
    hset (Ioi 1) measurableSet_Ioi fun x hx ↦ by
      have := Set.mem_Ioi.mp hx; rw [abs_of_pos (by linarith)]; linarith⟩

private lemma oneDim_box_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ oneDimR2 ε x ∧ oneDimR2 ε x ≤ (3 / 2 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ∧
    0 ≤ oneDimQ1 ε x ∧ oneDimQ1 ε x ≤ (9 / 4 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ∧
    |oneDimE1 ε x| ≤ 20 ∧ |oneDimE2 ε x| ≤ 20 := by
  have hs_pos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hxsq : x ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (n := 2)
  have hs2 : x ^ 2 + ε ^ 2 ≤ 2 := by nlinarith [sq_nonneg ε]
  have hs_split : (x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) =
      (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) := by rw [rpow_one_add hs_pos]; congr 1; norm_num
  have hs34 : (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) ≤ 2 :=
    (Real.rpow_le_rpow hs_pos.le hs2 (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq
        (Real.rpow_one 2))
  have ha_bd : |-6 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)| ≤ 12 := by
    have h2 : (x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) =
        (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4) := by rw [rpow_one_add hs_pos]; congr 1; norm_num
    have hxm14 : x ^ 2 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε])
        (Real.rpow_nonneg hs_pos.le _)).trans (h2.symm ▸ hs34)
    rw [abs_mul, abs_mul, show |(-6 : ℝ)| = 6 by norm_num, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]; linarith
  refine ⟨by dsimp only [oneDimR2]; positivity, ?_, by dsimp only [oneDimQ1]; positivity, ?_, ?_,
    ?_⟩
  · exact ((show oneDimR2 ε x ≤ (3 / 4 : ℝ) * (2 * (x ^ 2 + ε ^ 2)) *
      (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) by dsimp only [oneDimR2]; gcongr; nlinarith)).trans_eq
      (by rw [show (3 / 4 : ℝ) * (2 * (x ^ 2 + ε ^ 2)) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) =
        3 / 2 * ((x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)) by ring, hs_split])
  · exact ((show oneDimQ1 ε x ≤ (9 / 4 : ℝ) * (x ^ 2 + ε ^ 2) *
      (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) by
        dsimp only [oneDimQ1]; gcongr; linarith [sq_nonneg ε])).trans_eq (by rw [mul_assoc,
          hs_split])
  · have hb : |4 * x ^ 2 * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)| ≤ 8 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg x), abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hxsq (by norm_num)) hs34
        (Real.rpow_nonneg hs_pos.le _) (by norm_num)).trans_eq (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  · have hb : |(4 * x ^ 2 - 2) * (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 4)| ≤ 8 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      have hc : |4 * x ^ 2 - 2| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
      exact (mul_le_mul hc hs34 (Real.rpow_nonneg hs_pos.le _) (by norm_num)).trans_eq (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)

private lemma oneDim_main_outside {C₀ K ε x : ℝ} (hC0_nn : 0 ≤ C₀) (hC0_lt : C₀ < 3)
    (hK0 : 0 < K) (hK_sq : 12 / K ^ 2 ≤ (3 - C₀) / 2) (hε0 : 0 < ε) (hx : K * ε ≤ |x|) :
    (9 / 32 : ℝ) * (3 - C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) ≤ oneDimL C₀ ε x := by
  have hs : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hr : (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) =
      (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 2) := by rw [← Real.rpow_add hs]; congr 1; norm_num
  have hpoly : oneDimL C₀ ε x = (9 / 16 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 2) *
      ((3 - C₀) * (x ^ 2 + ε ^ 2) ^ 2 - 2 * C₀ * (x ^ 2 + ε ^ 2) * ε ^ 2 - (3 + C₀) * ε ^ 4) := by
    dsimp only [oneDimL, oneDimR2, oneDimQ1]
    calc _ = (9 / 16 : ℝ) * ((x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) *
          (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4)) *
          (3 * (x ^ 2 + 2 * ε ^ 2) * x ^ 2 - C₀ * (x ^ 2 + 2 * ε ^ 2) ^ 2) := by ring
      _ = _ := by rw [hr]; ring
  have ha_sq : K ^ 2 * ε ^ 2 ≤ x ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ K * ε) hx 2
  have hε_s : ε ^ 2 * K ^ 2 ≤ x ^ 2 + ε ^ 2 := by nlinarith
  have hKsq_pos : 0 < K ^ 2 := sq_pos_of_pos hK0
  have hs_ε2 : (x ^ 2 + ε ^ 2) * ε ^ 2 ≤ (x ^ 2 + ε ^ 2) ^ 2 / K ^ 2 := (le_div_iff₀ hKsq_pos).mpr
    ((mul_le_mul_of_nonneg_left hε_s hs.le).trans_eq' (by ring) |>.trans_eq (by ring))
  have h4_ε2 : ε ^ 4 ≤ (x ^ 2 + ε ^ 2) ^ 2 / K ^ 2 := (le_div_iff₀ hKsq_pos).mpr
    (by calc ε ^ 4 * K ^ 2 = ε ^ 2 * (ε ^ 2 * K ^ 2) := by ring
      _ ≤ (x ^ 2 + ε ^ 2) ^ 2 := (mul_le_mul (by linarith [sq_nonneg x]) hε_s (by positivity)
          hs.le).trans_eq (by ring))
  have herr_s2 : 2 * C₀ * (x ^ 2 + ε ^ 2) * ε ^ 2 + (3 + C₀) * ε ^ 4 ≤
      ((3 - C₀) / 2) * (x ^ 2 + ε ^ 2) ^ 2 := by
    calc 2 * C₀ * (x ^ 2 + ε ^ 2) * ε ^ 2 + (3 + C₀) * ε ^ 4
        = (2 * C₀) * ((x ^ 2 + ε ^ 2) * ε ^ 2) + (3 + C₀) * ε ^ 4 := by ring
      _ ≤ (2 * C₀) * ((x ^ 2 + ε ^ 2) ^ 2 / K ^ 2) + (3 + C₀) * ((x ^ 2 + ε ^ 2) ^ 2 / K ^ 2) := by
          gcongr
      _ = (3 * C₀ + 3) / K ^ 2 * (x ^ 2 + ε ^ 2) ^ 2 := by ring
      _ ≤ 12 / K ^ 2 * (x ^ 2 + ε ^ 2) ^ 2 := by gcongr; linarith
      _ ≤ ((3 - C₀) / 2) * (x ^ 2 + ε ^ 2) ^ 2 := by gcongr
  have hpow_comb : (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 2) * (x ^ 2 + ε ^ 2) ^ 2 =
      (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (x ^ 2 + ε ^ 2) 2, ← Real.rpow_add hs]; congr 1; norm_num
  rw [hpoly]
  exact ((show (9 / 16 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 2) * (((3 - C₀) / 2) *
      (x ^ 2 + ε ^ 2) ^ 2) ≤ _ by gcongr; linarith)).trans_eq' (by rw [← hpow_comb]; ring)

private lemma oneDim_err_interval_bound {C₀ ε : ℝ} (hC0_nn : 0 ≤ C₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    -(6 * (75 + 60 * C₀) + 2 * (400 + 400 * C₀)) ≤
      ∫ x in (-1 : ℝ)..1, oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2) := by
  have hc_err : Continuous (fun x : ℝ ↦ oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2)) :=
    (continuous_oneDimErr (C₀ := C₀) hε0).mul (by fun_prop)
  have hmaj : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      -((75 + 60 * C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + (400 + 400 * C₀)) ≤
        oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2) := fun x hx ↦ by
    obtain ⟨hR0, hR, hQ0, hQ, hE1, hE2⟩ := oneDim_box_bounds hε0 hε1 hx
    have he1 : Real.exp (-2 * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have a1 := abs_sub (oneDimR2 ε x * oneDimE1 ε x + oneDimE2 ε x * oneDimQ1 ε x +
      oneDimE2 ε x * oneDimE1 ε x) (C₀ * (2 * oneDimR2 ε x * oneDimE2 ε x + (oneDimE2 ε x) ^ 2))
    have a2 := abs_add_le (oneDimR2 ε x * oneDimE1 ε x + oneDimE2 ε x * oneDimQ1 ε x)
      (oneDimE2 ε x * oneDimE1 ε x)
    have a3 := abs_add_le (oneDimR2 ε x * oneDimE1 ε x) (oneDimE2 ε x * oneDimQ1 ε x)
    have a4 := abs_add_le (2 * oneDimR2 ε x * oneDimE2 ε x) ((oneDimE2 ε x) ^ 2)
    simp only [abs_mul, abs_pow, abs_of_nonneg hC0_nn, abs_of_nonneg hR0, abs_of_nonneg hQ0,
      abs_of_pos (two_pos : (0 : ℝ) < 2)] at a1 a2 a3 a4
    have t1 : oneDimR2 ε x * |oneDimE1 ε x| ≤ 30 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) := by nlinarith
    have t2 : |oneDimE2 ε x| * oneDimQ1 ε x ≤ 45 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) := by nlinarith
    have t3 : |oneDimE2 ε x| * |oneDimE1 ε x| ≤ 400 :=
      (mul_le_mul hE2 hE1 (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
    have t4 : 2 * oneDimR2 ε x * |oneDimE2 ε x| ≤ 60 * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) := by
      nlinarith
    have t5 : |oneDimE2 ε x| ^ 2 ≤ 400 :=
      (pow_le_pow_left₀ (abs_nonneg _) hE2 2).trans_eq (by norm_num)
    have hE_abs : |oneDimErr C₀ ε x| ≤
        (75 + 60 * C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + (400 + 400 * C₀) := by
      change |oneDimR2 ε x * oneDimE1 ε x + oneDimE2 ε x * oneDimQ1 ε x +
        oneDimE2 ε x * oneDimE1 ε x -
        C₀ * (2 * oneDimR2 ε x * oneDimE2 ε x + (oneDimE2 ε x) ^ 2)| ≤ _; nlinarith
    have hprod : |oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2)| ≤
        (75 + 60 * C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + (400 + 400 * C₀) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)).trans ((mul_one _).le.trans hE_abs)
    exact (abs_le.mp hprod).1
  have hc_inv : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) volume (-1) 1 :=
    (continuous_rpow_quad hε0 _).intervalIntegrable _ _
  have hcont_m : Continuous (fun x : ℝ ↦
      -((75 + 60 * C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) + (400 + 400 * C₀))) :=
    ((continuous_const.mul (continuous_rpow_quad hε0 _)).add continuous_const).neg
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (hcont_m.intervalIntegrable (-1) 1) (hc_err.intervalIntegrable (-1) 1) hmaj
  have hint_inv : ∫ x in (-1 : ℝ)..1, (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ 6 :=
    (oneDim_inv_sqrt_interval_bound hε0 hε1 one_pos (by simpa using hε1)).trans (by norm_num)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hc_inv.const_mul _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  nlinarith

private lemma oneDim_L_and_G_interval_bounds {C₀ K ε c_low B_all : ℝ}
    (hC0_nn : 0 ≤ C₀) (hC0_lt : C₀ < 3) (hK1 : 1 ≤ K)
    (hK_sq : 12 / K ^ 2 ≤ (3 - C₀) / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hKe : K * ε ≤ 1) (hc1 : c_low ≤ (9 / 64 : ℝ) * (3 - C₀) * Real.exp (-2))
    (hc2 : c_low ≤ (9 / 64 : ℝ) * Real.exp (-2))
    (hlog : B_all + 1 ≤ c_low * Real.log (1 / (K * ε))) :
    -(9 / 2 * C₀ * K) + (B_all + 1) ≤
      ∫ x in (-1 : ℝ)..1, oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) ∧
    B_all + 1 - 800 ≤ ∫ x in (-1 : ℝ)..1, (deriv (deriv (uEps ε)) x) ^ 2 := by
  have hK0 : 0 < K := by linarith
  set a := K * ε; have ha0 : 0 < a := by positivity
  have hcL : Continuous (fun x : ℝ ↦ oneDimL C₀ ε x * Real.exp (-2 * x ^ 2)) :=
    (continuous_oneDimL (C₀ := C₀) hε0).mul (by fun_prop)
  have hic_inv : IntervalIntegrable (fun x : ℝ ↦ c_low * x⁻¹) volume a 1 :=
    (ContinuousOn.intervalIntegrable fun x hx ↦ by
      rw [Set.uIcc_of_le hKe] at hx
      exact (continuousAt_inv₀ (lt_of_lt_of_le ha0 hx.1).ne').continuousWithinAt).const_mul _
  have hlog_int : B_all + 1 ≤ ∫ x in a..1, c_low * x⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 one_pos]; exact hlog
  have hL_low_x : ∀ x ∈ Set.Icc a 1,
      c_low * x⁻¹ ≤ (9 / 32 : ℝ) * (3 - C₀) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-2 * x ^ 2) ∧
      c_low * x⁻¹ ≤ (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1; have hs_pos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have hεx : ε ≤ x := (le_mul_of_one_le_left hε0.le hK1).trans hx.1
    have hs_inv : (1 / 2 : ℝ) * x⁻¹ ≤ (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
      have hp : ((2 * x) ^ 2) ^ (-(1 : ℝ) / 2) = (2 * x) ^ (-(1 : ℝ)) := by
        rw [rpow_sq_two (by positivity)]; congr 1; norm_num
      calc (1 / 2 : ℝ) * x⁻¹ = (2 * x) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; field_simp
        _ = ((2 * x) ^ 2) ^ (-(1 : ℝ) / 2) := hp.symm
        _ ≤ (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos hs_pos (by nlinarith) (by norm_num)
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, ha0.le])
    have hs1 : (x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) =
        (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) := by rw [rpow_one_add hs_pos]; congr 1; norm_num
    have hR_ge : (3 / 4 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ oneDimR2 ε x :=
      ((show (3 / 4 : ℝ) * (x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ (-(5 : ℝ) / 4) ≤ oneDimR2 ε x by
        dsimp only [oneDimR2]; gcongr; nlinarith)).trans_eq' (by rw [mul_assoc, hs1])
    have hR_sq : (9 / 16 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) ≤ (oneDimR2 ε x) ^ 2 := by
      have hsq : ((x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) ^ 2 = (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hs_pos.le]
        congr 1; norm_num
      exact (pow_le_pow_left₀ (by positivity) hR_ge 2).trans_eq' (by rw [mul_pow, hsq]; ring)
    refine ⟨?_, ?_⟩
    · calc c_low * x⁻¹ ≤ ((9 / 64 : ℝ) * (3 - C₀) * Real.exp (-2)) * x⁻¹ := by gcongr
        _ = (9 / 32 : ℝ) * (3 - C₀) * ((1 / 2 : ℝ) * x⁻¹) * Real.exp (-2) := by ring
        _ ≤ _ := by gcongr
    · calc c_low * x⁻¹ ≤ ((9 / 64 : ℝ) * Real.exp (-2)) * x⁻¹ := by gcongr
        _ = (1 / 2 : ℝ) * ((9 / 16 : ℝ) * ((1 / 2 : ℝ) * x⁻¹)) * Real.exp (-2) := by ring
        _ ≤ (1 / 2 : ℝ) * ((9 / 16 : ℝ) * (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)) *
              Real.exp (-2 * x ^ 2) := by gcongr
        _ ≤ _ := by gcongr
  have hL : -(9 / 2 * C₀ * K) + (B_all + 1) ≤
      ∫ x in (-1 : ℝ)..1, oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) := by
    have hsplit := intervalIntegral_split_symm hcL a
    have hleft : 0 ≤ ∫ x in (-1 : ℝ)..(-a), oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith : -1 ≤ -a) fun x hx ↦ by
        have hx_le : x ≤ -a := (Set.mem_Icc.mp hx).2
        have hlow := oneDim_main_outside hC0_nn hC0_lt hK0 hK_sq hε0
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        exact mul_nonneg (le_trans (by positivity) hlow) (Real.exp_pos _).le
    have hmid : -(9 / 2 * C₀ * K) ≤ ∫ x in (-a)..a, oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) := by
      have hpt : ∀ x ∈ Set.Icc (-a) a,
          -((9 / 4 : ℝ) * C₀ * ε⁻¹) ≤ oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) := fun x hx_mid ↦ by
        have hxm := Set.mem_Icc.mp hx_mid
        have hbox := oneDim_box_bounds hε0 hε1 ⟨by linarith [hxm.1, hKe], by linarith [hxm.2, hKe]⟩
        have hs_le : (x ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 4) ≤ ε ^ (-(1 : ℝ) / 2) :=
          (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε0) (by linarith [sq_nonneg x])
            (by norm_num)).trans_eq (by rw [rpow_sq_two hε0.le]; congr 1; norm_num)
        have hR_le : oneDimR2 ε x ≤ (3 / 2 : ℝ) * ε ^ (-(1 : ℝ) / 2) := hbox.2.1.trans (by gcongr)
        have hR_sq : (oneDimR2 ε x) ^ 2 ≤ (9 / 4 : ℝ) * ε⁻¹ := by
          have hsq : (ε ^ (-(1 : ℝ) / 2)) ^ 2 = ε⁻¹ := by
            rw [← Real.rpow_natCast (ε ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul hε0.le,
              show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
          exact (pow_le_pow_left₀ hbox.1 hR_le 2).trans_eq (by rw [mul_pow, hsq]; ring)
        have hL_ge : -((9 / 4 : ℝ) * C₀ * ε⁻¹) ≤ oneDimL C₀ ε x := by
          have hRQ : 0 ≤ oneDimR2 ε x * oneDimQ1 ε x := mul_nonneg hbox.1 hbox.2.2.1
          dsimp only [oneDimL]; nlinarith
        have he1 : Real.exp (-2 * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        nlinarith [Real.exp_pos (-2 * x ^ 2), show (0 : ℝ) ≤ (9 / 4 : ℝ) * C₀ * ε⁻¹ by positivity]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ a)
        (continuous_const.intervalIntegrable (-a) a) (hcL.intervalIntegrable (μ := volume) (-a) a)
        hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (a - -a) * -((9 / 4 : ℝ) * C₀ * ε⁻¹) = -(9 / 2 * C₀ * K) := by
        have hε_ne : ε ≠ 0 := hε0.ne'; dsimp only [a]; field_simp [hε_ne]; ring
      linarith
    have hright : B_all + 1 ≤ ∫ x in a..1, oneDimL C₀ ε x * Real.exp (-2 * x ^ 2) :=
      hlog_int.trans (intervalIntegral.integral_mono_on (μ := volume) hKe hic_inv
        (hcL.intervalIntegrable (μ := volume) a 1) fun x hx ↦
          (hL_low_x x hx).1.trans (mul_le_mul_of_nonneg_right
            (oneDim_main_outside hC0_nn hC0_lt hK0 hK_sq hε0
              (by rw [abs_of_pos (lt_of_lt_of_le ha0 hx.1)]; exact hx.1))
            (Real.exp_pos _).le))
    linarith
  have hG : B_all + 1 - 800 ≤ ∫ x in (-1 : ℝ)..1, (deriv (deriv (uEps ε)) x) ^ 2 := by
    have hcG : Continuous (fun x : ℝ ↦ (deriv (deriv (uEps ε)) x) ^ 2) :=
      ((((contDiff_uEps hε0).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv'
        (n := 1)).continuous_deriv (by simp)).pow 2
    have hcR2_sq : Continuous
        (fun x : ℝ ↦ (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2)) := by
      unfold oneDimR2; fun_prop (disch := intro y; positivity)
    have hG_box : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) - 400 ≤
          (deriv (deriv (uEps ε)) x) ^ 2 := fun x hx ↦ by
      have hsq : (oneDimR2 ε x) ^ 2 / 2 - (oneDimE2 ε x) ^ 2 ≤
          (oneDimR2 ε x + oneDimE2 ε x) ^ 2 := by
        linarith [sq_nonneg (oneDimR2 ε x + 2 * oneDimE2 ε x)]
      have hE : (oneDimE2 ε x) ^ 2 ≤ 400 :=
        ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
          (oneDim_box_bounds hε0 hε1 hx).2.2.2.2.2 2)).trans_eq (by norm_num)
      have he1 : Real.exp (-2 * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      rw [uEps_deriv2_eq hε0, mul_pow, show (Real.exp (-x ^ 2)) ^ 2 = Real.exp (-2 * x ^ 2) by
        rw [sq, exp_neg_sq_mul_self]]; nlinarith [Real.exp_pos (-2 * x ^ 2)]
    have hR2_int : B_all + 1 ≤
        ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) := by
      have hsplitR := intervalIntegral_split_symm hcR2_sq a
      have h1 : 0 ≤ ∫ x in (-1 : ℝ)..(-a),
          (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      have h2 : 0 ≤ ∫ x in (-a)..a,
          (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      have h3 : B_all + 1 ≤ ∫ x in a..1,
          (1 / 2 : ℝ) * (oneDimR2 ε x) ^ 2 * Real.exp (-2 * x ^ 2) :=
        hlog_int.trans (intervalIntegral.integral_mono_on (μ := volume) hKe hic_inv
          (hcR2_sq.intervalIntegrable (μ := volume) a 1) fun x hx ↦ (hL_low_x x hx).2)
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      ((hcR2_sq.sub continuous_const).intervalIntegrable (μ := volume) (-1) 1)
      (hcG.intervalIntegrable (μ := volume) (-1) 1) hG_box
    simp only [Pi.sub_apply] at hmono
    rw [intervalIntegral.integral_sub (hcR2_sq.intervalIntegrable (μ := volume) (-1) 1)
      (continuous_const.intervalIntegrable (μ := volume) (-1) 1),
      intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  exact ⟨hL, hG⟩

/-- One-dimensional sharpness: for every `C < 3`, there exists `ε > 0` such that
`1 ≤ ∫ (uEps ε)''^2` and `1 ≤ ∫ ((uEps ε)'' * (uEps ε)'^2 / uEps ε - C * (uEps ε)''^2)`. -/
theorem oneDim_sharpness {C : ℝ} (hC : C < 3) :
    ∃ ε : ℝ, 0 < ε ∧ 1 ≤ ∫ x : ℝ, (deriv (deriv (uEps ε)) x) ^ 2 ∧
      1 ≤ ∫ x : ℝ, deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
        C * (deriv (deriv (uEps ε)) x) ^ 2 := by
  let C₀ := max C 0; have hC0_nn : 0 ≤ C₀ := le_max_right _ _; have hCC0 : C ≤ C₀ := le_max_left _ _
  have hC0_lt : C₀ < 3 := max_lt hC (by norm_num)
  obtain ⟨T, _, htail⟩ := oneDim_tail_integral_bound hC0_nn
  let K := 2 + 24 / (3 - C₀); have h3 : 0 < 3 - C₀ := by linarith
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [show 0 ≤ 24 / (3 - C₀) by positivity]
  have hK_sq : 12 / K ^ 2 ≤ (3 - C₀) / 2 := by
    have hKK := (show 24 / (3 - C₀) ≤ K by dsimp only [K]; linarith).trans
      (le_self_pow₀ hK1 (n := 2) (by decide))
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < K))]; rw [div_le_iff₀ h3] at hKK; linarith
  let B_err := 6 * (75 + 60 * C₀) + 2 * (400 + 400 * C₀)
  let B_main := (9 / 2 : ℝ) * C₀ * K; let B_all := max (2 * T + B_err + B_main) 800
  let c_low := min ((9 / 64 : ℝ) * (3 - C₀) * Real.exp (-2)) ((9 / 64 : ℝ) * Real.exp (-2))
  have hc_low : 0 < c_low := lt_min (by positivity) (by positivity)
  let ε := min (1 / (2 * K)) (1 / (K * Real.exp ((B_all + 1) / c_low)))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hKe_half : K * ε ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * K)) (1 / (K * Real.exp ((B_all + 1) / c_low)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hKe : K * ε ≤ 1 := by linarith
  have hlog : B_all + 1 ≤ c_low * Real.log (1 / (K * ε)) := by
    have hle := min_le_right (1 / (2 * K)) (1 / (K * Real.exp ((B_all + 1) / c_low)))
    rw [le_div_iff₀ (by positivity)] at hle
    exact (div_le_iff₀' hc_low).mp ((Real.le_log_iff_exp_le
      (one_div_pos.mpr (by positivity : 0 < K * ε))).mpr
      ((le_div_iff₀' (by positivity : 0 < K * ε)).mpr (by linarith)))
  obtain ⟨hd2_int, _, hprod_int⟩ := uEps_oneDim_integrable hε0
  let F : ℝ → ℝ := fun x ↦ deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
    C₀ * (deriv (deriv (uEps ε)) x) ^ 2
  have hF_int : Integrable F volume := hprod_int.sub (hd2_int.const_mul C₀)
  have hErr := oneDim_err_interval_bound hC0_nn hε0 hε1
  obtain ⟨hL, hG⟩ := oneDim_L_and_G_interval_bounds hC0_nn hC0_lt hK1 hK_sq hε0 hε1 hKe
    (min_le_left _ _) (min_le_right _ _) hlog
  have hF_box : -B_err + (-B_main + (B_all + 1)) ≤ ∫ x in (-1 : ℝ)..1, F x := by
    have hc_exp : Continuous (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) := by fun_prop
    have hcL : Continuous (fun x : ℝ ↦ oneDimL C₀ ε x * Real.exp (-2 * x ^ 2)) :=
      (continuous_oneDimL hε0).mul hc_exp
    have hcE : Continuous (fun x : ℝ ↦ oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2)) :=
      (continuous_oneDimErr hε0).mul hc_exp
    have hadd : ∫ x in (-1 : ℝ)..1, F x =
        (∫ x in (-1 : ℝ)..1, oneDimL C₀ ε x * Real.exp (-2 * x ^ 2)) +
        (∫ x in (-1 : ℝ)..1, oneDimErr C₀ ε x * Real.exp (-2 * x ^ 2)) := by
      rw [← intervalIntegral.integral_add (hcL.intervalIntegrable (-1) 1)
        (hcE.intervalIntegrable (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [F, oneDimL, oneDimErr]; rw [uEps_deriv2_eq hε0, uEps_q_eq hε0]
      calc ((oneDimR2 ε x + oneDimE2 ε x) * Real.exp (-x ^ 2)) *
              ((oneDimQ1 ε x + oneDimE1 ε x) * Real.exp (-x ^ 2)) -
            C₀ * ((oneDimR2 ε x + oneDimE2 ε x) * Real.exp (-x ^ 2)) ^ 2
          = ((oneDimR2 ε x + oneDimE2 ε x) * (oneDimQ1 ε x + oneDimE1 ε x) -
              C₀ * (oneDimR2 ε x + oneDimE2 ε x) ^ 2) *
              (Real.exp (-x ^ 2) * Real.exp (-x ^ 2)) := by ring
        _ = _ := by rw [exp_neg_sq_mul_self]; ring
    dsimp only [B_err, B_main] at *; linarith
  have hsplitF := oneDim_integral_split hF_int; have htail_bd := htail ε ⟨hε0, hε1⟩
  have hB1 : 2 * T + B_err + B_main ≤ B_all := le_max_left _ _
  have hF_full : 1 ≤ ∫ x : ℝ, F x := by dsimp only [F] at *; linarith [htail_bd.1, htail_bd.2]
  have hsplitG := oneDim_integral_split hd2_int
  have hnn1 : 0 ≤ ∫ x in Iic (-1 : ℝ), (deriv (deriv (uEps ε)) x) ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ x in Ioi (1 : ℝ), (deriv (deriv (uEps ε)) x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hB2 : 800 ≤ B_all := le_max_right _ _
  have hG_full : 1 ≤ ∫ x : ℝ, (deriv (deriv (uEps ε)) x) ^ 2 := by linarith
  have hF_le : ∫ x : ℝ, F x ≤
      ∫ x : ℝ, deriv (deriv (uEps ε)) x * ((deriv (uEps ε) x) ^ 2 / uEps ε x) -
        C * (deriv (deriv (uEps ε)) x) ^ 2 :=
    integral_mono hF_int (hprod_int.sub (hd2_int.const_mul C)) fun x ↦ by
      dsimp only [F]
      linarith [mul_le_mul_of_nonneg_right hCC0 (sq_nonneg (deriv (deriv (uEps ε)) x))]
  exact ⟨ε, hε0, hG_full, hF_full.trans hF_le⟩

end OneDimSharpness

end Papers.arxiv_2601_12944
