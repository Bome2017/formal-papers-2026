module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.GaussianFreeFields
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Real Hartley Gaussian Free Fields and Asymmetric Polar Fields

Formalizes the real Hartley-basis Gaussian free field (`Proposition \ref{complextoreal:00}`),
orthogonal Hartley transform matrix, asymmetric
Hermitian polar fields (`Proposition \ref{complextoreal:01}`), grouped count-space standard
Gaussian modes (`Remark \ref{gQ:00}`), and the real de Finetti count field from Robert Griffiths
and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `hartleyEntry`, `hartleyTransformMatrix`, `hartleyTransformMatrix_isSymm`,
  `hartleyTransformMatrix_transpose_mul_self`, `hartleyTransformMatrix_mul_transpose`,
  `abs_det_hartleyTransformMatrix`: real Hartley entries and symmetric orthogonal matrix.
- `cov_re_spectralGaussianField`, `cov_im_spectralGaussianField`,
  `cov_re_im_spectralGaussianField_eq_zero`, `indepFun_re_im_spectralGaussianField`,
  `realHartleyGaussianField`, `realHartleyGaussianField_eq_re_add_im`,
  `cov_realHartleyGaussianField`, `killedGreenSpectral_re_hartley_eigenvector`,
  `killedGreenSpectral_re_eq_hartley`: Proposition `complextoreal:00` (`copy:00`, `Greenreal:00`).
- `polarRadius`, `polarPhase`, `one_add_resolvent_polar_eq`, `complexFieldPlus`,
  `complexFieldMinus`, `realFieldPlus`, `realFieldMinus`, `cov_realFieldMinus_realFieldPlus`,
  `cov_realFieldPlus_realFieldMinus`, `realFieldPlus_eq_realHartley`,
  `realFieldMinus_eq_realHartley`: Proposition `complextoreal:01` and repaired cross-covariance.
- `groupedStdGaussian`, `groupedStdGaussian_iIndepFun`, `groupedStdGaussian_hasLaw`,
  `spectralGaussianField_eq_groupedCountField`, `deFinettiRealCountField`,
  `cov_deFinettiRealCountField`: Remark `gQ:00`, `gprime:00`, and real count field `spectral:002`.

## Source correspondence

- `GaussianCircle21SPARevision.tex`:
  - `Proposition \ref{complextoreal:00}`: L1004–1105.
  - `Proposition \ref{complextoreal:01}`: L1107–1180.
  - `Remark \ref{gQ:00}`: L1183–1200.
  - Real de Finetti field `h^\circ_x` and `\label{spectral:002}`: L1300–1308.
  - Hartley matrix orthogonality: L1719–1727.

## Formalization notes

- Line 1175 (`Proposition \ref{complextoreal:01}`) writes
  $\mathrm{Cov}(h^+_x, h^-_y) = (1 - \alpha) G(x, y; \alpha)$; with $1 + \frac{\alpha}{1-\alpha}
  (1 - \rho_r) = R_r \theta_1^{\varphi_r}$ and $g_x^\pm$ having phase $\pm \varphi_r / 2$, the
  exact cross-covariances are $\mathrm{Cov}(h^-_x, h^+_y) = \Re((1 - \alpha) G(x, y; \alpha))$
  and $\mathrm{Cov}(h^+_x, h^-_y) = \Re((1 - \alpha) G(y, x; \alpha))$.
- Lines 1185–1191 equate $g_x$ directly to the grouped count-space field;
  `spectralGaussianField_eq_groupedCountField` proves the exact fiber-averaged identity over
  $\{x \in \mathbb{Z}_q^d \mid \mathrm{counts}(x) = m\}$.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix ProbabilityTheory
open MeasureTheory Convexity

public section

/-! ### Shared Private Helpers -/

private lemma rootOfUnityPow_re (q : ℕ) (a : ZMod q) :
    (rootOfUnityPow q a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / q) := by
  rw [rootOfUnityPow_def, rootOfUnity_def, ← Complex.exp_nat_mul]
  have hexp : (a.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma rootOfUnityPow_im (q : ℕ) (a : ZMod q) :
    (rootOfUnityPow q a).im = Real.sin (2 * Real.pi * (a.val : ℝ) / q) := by
  rw [rootOfUnityPow_def, rootOfUnity_def, ← Complex.exp_nat_mul]
  have hexp : (a.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]

private lemma sum_eq_zero_of_neg_eq {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (hf : ∀ r, f (-r) = -f r) : ∑ r : G, f r = 0 := by
  have h := Equiv.sum_comp (Equiv.neg G) f
  simp only [Equiv.neg_apply, hf, Finset.sum_neg_distrib] at h
  linarith

private lemma re_ofReal_inv_mul_sum {ι : Type*} (S : Finset ι) (a : ℝ) (b : ι → ℝ)
    (z : ι → ℂ) (g : ι → ℝ) :
    ((a : ℂ)⁻¹ * ∑ i ∈ S, (b i : ℂ) * z i * (g i : ℂ)).re =
      ∑ i ∈ S, (a⁻¹ * b i * (z i).re) * g i := by
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.re_ofReal_mul, mul_comm (z i), Complex.re_ofReal_mul]; ring

private lemma im_ofReal_inv_mul_sum {ι : Type*} (S : Finset ι) (a : ℝ) (b : ι → ℝ)
    (z : ι → ℂ) (g : ι → ℝ) :
    ((a : ℂ)⁻¹ * ∑ i ∈ S, (b i : ℂ) * z i * (g i : ℂ)).im =
      ∑ i ∈ S, (a⁻¹ * b i * (z i).im) * g i := by
  rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.im_ofReal_mul, mul_comm (z i), Complex.im_ofReal_mul]; ring

private lemma re_add_im_ofReal_inv_mul_sum {ι : Type*} (S : Finset ι) (a : ℝ) (b : ι → ℝ)
    (z : ι → ℂ) (g : ι → ℝ) :
    ((a : ℂ)⁻¹ * ∑ i ∈ S, (b i : ℂ) * z i * (g i : ℂ)).re +
        ((a : ℂ)⁻¹ * ∑ i ∈ S, (b i : ℂ) * z i * (g i : ℂ)).im =
      ∑ i ∈ S, (a⁻¹ * b i * ((z i).re + (z i).im)) * g i := by
  rw [re_ofReal_inv_mul_sum, im_ofReal_inv_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integral_finsetSum_mul_stdGaussian_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (a b : ι → ℝ) :
    ∫ ω, (∑ r ∈ S, a r * g r ω) * (∑ s ∈ S, b s * g s ω) ∂P = ∑ r ∈ S, a r * b r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hC : (fun ω ↦ (((∑ r ∈ S, a r * g r ω) * (∑ s ∈ S, b s * g s ω) : ℝ) : ℂ)) =
      fun ω ↦ (∑ r ∈ S, (a r : ℂ) * (g r ω : ℂ)) *
        star (∑ s ∈ S, (b s : ℂ) * (g s ω : ℂ)) := by
    ext ω; simp
  rw [hC, integral_finsetSum_mul_star_stdGaussian_self hg_ind hg_law S
    (fun r ↦ (a r : ℂ)) (fun s ↦ (b s : ℂ))]
  simp

private lemma isGaussianProcess_real_finsetSum_stdGaussian {Ω ι T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : T → Finset ι) (c : T → ι → ℝ) :
    ProbabilityTheory.IsGaussianProcess (fun t ω ↦ ∑ r ∈ S t, c t r * g r ω) P := by
  refine (iIndepFun_stdGaussian_isGaussianProcess hg_ind hg_law).of_isGaussianProcess fun t ↦ ?_
  refine ⟨S t,
    { toFun := fun x ↦ ∑ r : S t, c t r.1 * x r
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring },
    fun ω ↦ by
      simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_coe_sort (S t)]; rfl⟩

private lemma integral_real_finsetSum_stdGaussian_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (c : ι → ℝ) :
    ∫ ω, (∑ r ∈ S, c r * g r ω) ∂P = 0 := by
  have hC := integral_finsetSum_stdGaussian_eq_zero hg_law S (fun r ↦ (c r : ℂ))
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal, Complex.ofReal_zero]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hC

private lemma indepFun_real_finsetSum_of_cov_eq_zero {Ω ι S T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (A : S → Finset ι) (B : T → Finset ι) (a : S → ι → ℝ) (b : T → ι → ℝ)
    (hcov : ∀ s t, ∫ ω, (∑ r ∈ A s, a s r * g r ω) * (∑ r ∈ B t, b t r * g r ω) ∂P = 0) :
    ProbabilityTheory.IndepFun (fun ω s ↦ ∑ r ∈ A s, a s r * g r ω)
      (fun ω t ↦ ∑ r ∈ B t, b t r * g r ω) P := by
  let X : S → Ω → ℝ := fun s ω ↦ ∑ r ∈ A s, a s r * g r ω
  let Y : T → Ω → ℝ := fun t ω ↦ ∑ r ∈ B t, b t r * g r ω
  have hXY : ProbabilityTheory.IsGaussianProcess (Sum.elim X Y) P :=
    (isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law (Sum.elim A B)
      (Sum.elim a b)).congr fun u ↦ Filter.Eventually.of_forall fun _ ↦ by cases u <;> rfl
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  refine hXY.indepFun_of_covariance_eq_zero
    (fun s ↦ (hXY.hasGaussianLaw_eval (.inl s)).aemeasurable)
    (fun t ↦ (hXY.hasGaussianLaw_eval (.inr t)).aemeasurable) fun s t ↦ ?_
  have hcov_st : ∫ ω, (X s * Y t) ω ∂P = 0 := hcov s t
  have hmX : ∫ ω, X s ω ∂P = 0 := integral_real_finsetSum_stdGaussian_eq_zero hg_law (A s) (a s)
  have hmY : ∫ ω, Y t ω ∂P = 0 := integral_real_finsetSum_stdGaussian_eq_zero hg_law (B t) (b t)
  have h1 : MemLp (X s) 2 P := (hXY.hasGaussianLaw_eval (.inl s)).memLp_two
  have h2 : MemLp (Y t) 2 P := (hXY.hasGaussianLaw_eval (.inr t)).memLp_two
  change cov[X s, Y t; P] = 0
  rw [ProbabilityTheory.covariance_eq_sub h1 h2, hcov_st, hmX, hmY, zero_mul, sub_zero]

private lemma iIndepFun_real_finsetSum_of_cov_eq_zero {Ω ι T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (c : T → ι → ℝ)
    (hcov : ∀ t₁ t₂, t₁ ≠ t₂ →
      ∫ ω, (∑ r ∈ S, c t₁ r * g r ω) * (∑ r ∈ S, c t₂ r * g r ω) ∂P = 0) :
    ProbabilityTheory.iIndepFun (fun t ω ↦ ∑ r ∈ S, c t r * g r ω) P := by
  let X : T → PUnit → Ω → ℝ := fun t _ ω ↦ ∑ r ∈ S, c t r * g r ω
  have hX : ProbabilityTheory.IsGaussianProcess (fun (p : (t : T) × PUnit) ω ↦ X p.1 p.2 ω) P :=
    isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law
      (fun _ : (t : T) × PUnit ↦ S) (fun p : (t : T) × PUnit ↦ c p.1)
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hi := hX.iIndepFun_of_covariance_eq_zero
    (fun t _ ↦ (hX.hasGaussianLaw_eval ⟨t, ()⟩).aemeasurable) fun t₁ t₂ ht _ _ ↦ by
      have hc0 : ∫ ω, (X t₁ () * X t₂ ()) ω ∂P = 0 := hcov t₁ t₂ ht
      have hm1 : ∫ ω, X t₁ () ω ∂P = 0 :=
        integral_real_finsetSum_stdGaussian_eq_zero hg_law S (c t₁)
      have hm2 : ∫ ω, X t₂ () ω ∂P = 0 :=
        integral_real_finsetSum_stdGaussian_eq_zero hg_law S (c t₂)
      change cov[X t₁ (), X t₂ (); P] = 0
      rw [ProbabilityTheory.covariance_eq_sub
        ((hX.hasGaussianLaw_eval ⟨t₁, ()⟩).memLp_two : MemLp (X t₁ ()) 2 P)
        ((hX.hasGaussianLaw_eval ⟨t₂, ()⟩).memLp_two : MemLp (X t₂ ()) 2 P),
        hc0, hm1, hm2, zero_mul, sub_zero]
  exact hi.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())

private lemma cos_innerZMod_neg {q d : ℕ} [NeZero q] (x r : Fin d → ZMod q) :
    Real.cos (2 * Real.pi * ((innerZMod x (-r)).val : ℝ) / q) =
      Real.cos (2 * Real.pi * ((innerZMod x r).val : ℝ) / q) := by
  rw [← rootOfUnityPow_re, ← rootOfUnityPow_re, innerZMod_neg_right, rootOfUnityPow_neg,
    Complex.star_def, Complex.conj_re]

private lemma sin_innerZMod_neg {q d : ℕ} [NeZero q] (x r : Fin d → ZMod q) :
    Real.sin (2 * Real.pi * ((innerZMod x (-r)).val : ℝ) / q) =
      -Real.sin (2 * Real.pi * ((innerZMod x r).val : ℝ) / q) := by
  rw [← rootOfUnityPow_im, ← rootOfUnityPow_im, innerZMod_neg_right, rootOfUnityPow_neg,
    Complex.star_def, Complex.conj_im]

private lemma inv_sqrt_mul_inv_sqrt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹) * ((Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹) = a⁻¹ * b⁻¹ := by
  calc _ = ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) * ((Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹) := by ring
    _ = a⁻¹ * b⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ha, ← mul_inv, Real.mul_self_sqrt hb]

private lemma resolvent_nonneg {α r_val : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hr : |r_val| ≤ 1) :
    0 ≤ 1 + (α / (1 - α)) * (1 - r_val) :=
  add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr (abs_le.mp hr).2))

/-! ### 1. Real Hartley Entry and Symmetric Orthogonal Matrix -/

/-- Real Hartley character entry $h^\circ_a = \cos(2\pi a / q) + \sin(2\pi a / q)$
(`GaussianCircle21SPARevision.tex:1020-1023`). -/
noncomputable def hartleyEntry (q : ℕ) (a : ZMod q) : ℝ :=
  Real.cos (2 * Real.pi * (a.val : ℝ) / q) + Real.sin (2 * Real.pi * (a.val : ℝ) / q)

theorem hartleyEntry_def (q : ℕ) (a : ZMod q) : hartleyEntry q a =
    Real.cos (2 * Real.pi * (a.val : ℝ) / q) + Real.sin (2 * Real.pi * (a.val : ℝ) / q) := (rfl)

/-- Expresses `hartleyEntry q a` as $\Re \theta_1^a + \Im \theta_1^a$
(`GaussianCircle21SPARevision.tex:1020`). -/
theorem hartleyEntry_eq_re_add_im (q : ℕ) (a : ZMod q) :
    hartleyEntry q a = (rootOfUnityPow q a).re + (rootOfUnityPow q a).im := by
  rw [hartleyEntry_def, rootOfUnityPow_re, rootOfUnityPow_im]

private lemma hartleyEntry_complex_eq {q : ℕ} [NeZero q] (a : ZMod q) :
    (hartleyEntry q a : ℂ) = ((1 - Complex.I) / 2) * rootOfUnityPow q a +
      ((1 + Complex.I) / 2) * rootOfUnityPow q (-a) := by
  rw [hartleyEntry_eq_re_add_im, rootOfUnityPow_neg, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

private lemma hartleyEntry_inner_mul {q d : ℕ} [NeZero q] (x y r : Fin d → ZMod q) :
    hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r) =
      Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / q) +
        Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q) := by
  have hre : (rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r))).re =
      Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / q) := by
    rw [← rootOfUnityPow_sub, innerZMod_sub_left, rootOfUnityPow_re]
  have him : (rootOfUnityPow q (innerZMod x r) * rootOfUnityPow q (innerZMod y r)).im =
      Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q) := by
    rw [← rootOfUnityPow_add, ← innerZMod_add_left, rootOfUnityPow_im]
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    rootOfUnityPow_re, rootOfUnityPow_re, rootOfUnityPow_im, rootOfUnityPow_im] at hre
  rw [Complex.mul_im, rootOfUnityPow_re, rootOfUnityPow_re, rootOfUnityPow_im,
    rootOfUnityPow_im] at him
  rw [← hre, ← him, hartleyEntry_def, hartleyEntry_def]; ring

/-- Real orthogonal Hartley transform matrix $H_{xr} = q^{-d/2} h^\circ_{x \cdot r}$ on
$\mathbb{Z}_q^d$ (`GaussianCircle21SPARevision.tex:1719-1727`). -/
noncomputable def hartleyTransformMatrix (q d : ℕ) : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ :=
  Matrix.of fun x r ↦ (Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x r)

@[simp]
theorem hartleyTransformMatrix_apply (q d : ℕ) (x r : Fin d → ZMod q) :
    hartleyTransformMatrix q d x r = (Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x r) :=
  (rfl)

/-- Symmetry $H^\top = H$ of `hartleyTransformMatrix`. -/
theorem hartleyTransformMatrix_isSymm (q d : ℕ) : (hartleyTransformMatrix q d).IsSymm := by
  ext x r; simp only [Matrix.transpose_apply, hartleyTransformMatrix_apply, innerZMod_comm]

private lemma rootOfUnityPow_inner_mul {q d : ℕ} [NeZero q] (x a b : Fin d → ZMod q) :
    rootOfUnityPow q (innerZMod x a) * rootOfUnityPow q (innerZMod x b) =
      rootOfUnityPow q (innerZMod (a + b) x) := by
  rw [← rootOfUnityPow_add, ← innerZMod_add_right, innerZMod_comm x (a + b)]

/-- Left orthogonality $H^\top H = I$ of `hartleyTransformMatrix`
(`GaussianCircle21SPARevision.tex:1719`). -/
theorem hartleyTransformMatrix_transpose_mul_self (q d : ℕ) [NeZero q] :
    (hartleyTransformMatrix q d)ᵀ * hartleyTransformMatrix q d = 1 := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hsq : (Real.sqrt ((q : ℝ) ^ d) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ) = (q : ℂ) ^ d := by
    exact_mod_cast Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d)
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hartleyTransformMatrix_apply,
    Matrix.one_apply]
  apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
  have hterm (x : Fin d → ZMod q) :
      (((Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x r) *
          ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x s)) : ℝ) : ℂ) =
        ((q : ℂ) ^ d)⁻¹ *
          ((-(Complex.I / 2)) * rootOfUnityPow q (innerZMod (r + s) x) +
            (Complex.I / 2) * rootOfUnityPow q (innerZMod (-(r + s)) x) +
            (1 / 2 : ℂ) * rootOfUnityPow q (innerZMod (r - s) x) +
            (1 / 2 : ℂ) * rootOfUnityPow q (innerZMod (s - r) x)) := by
    push_cast
    rw [hartleyEntry_complex_eq, hartleyEntry_complex_eq]
    simp_rw [← innerZMod_neg_right x r, ← innerZMod_neg_right x s]
    have hqinv : (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ =
        ((q : ℂ) ^ d)⁻¹ := by rw [← mul_inv, hsq]
    have hi2 : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -(Complex.I / 2) := by
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    have hi3 : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    have hi4 : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by
      linear_combination -(1 / 4 : ℂ) * Complex.I_sq
    have hsplit : (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (((1 - Complex.I) / 2) *
          rootOfUnityPow q (innerZMod x r) + ((1 + Complex.I) / 2) *
          rootOfUnityPow q (innerZMod x (-r))) * ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
          (((1 - Complex.I) / 2) * rootOfUnityPow q (innerZMod x s) +
          ((1 + Complex.I) / 2) * rootOfUnityPow q (innerZMod x (-s)))) =
        ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
          (((1 - Complex.I) / 2 * ((1 - Complex.I) / 2)) *
              (rootOfUnityPow q (innerZMod x r) * rootOfUnityPow q (innerZMod x s)) +
            ((1 + Complex.I) / 2 * ((1 + Complex.I) / 2)) *
              (rootOfUnityPow q (innerZMod x (-r)) * rootOfUnityPow q (innerZMod x (-s))) +
            ((1 - Complex.I) / 2 * ((1 + Complex.I) / 2)) *
              (rootOfUnityPow q (innerZMod x r) * rootOfUnityPow q (innerZMod x (-s))) +
            ((1 - Complex.I) / 2 * ((1 + Complex.I) / 2)) *
              (rootOfUnityPow q (innerZMod x (-r)) * rootOfUnityPow q (innerZMod x s))) := by ring
    rw [hsplit, hqinv, hi2, hi3, hi4, rootOfUnityPow_inner_mul, rootOfUnityPow_inner_mul,
      rootOfUnityPow_inner_mul, rootOfUnityPow_inner_mul, ← neg_add, ← sub_eq_add_neg,
      add_comm (-r), ← sub_eq_add_neg]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_rootOfUnity_inner_eq_ite]
  have hsub : (s - r = 0) ↔ (r = s) := sub_eq_zero.trans eq_comm
  have hsub' : (r - s = 0) ↔ (r = s) := sub_eq_zero
  simp only [neg_eq_zero, hsub, hsub']
  calc ((q : ℂ) ^ d)⁻¹ * _ = ((q : ℂ) ^ d)⁻¹ * (if r = s then (q : ℂ) ^ d else 0) := by ring
    _ = ((if r = s then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        by_cases hrs : r = s <;> [simp [hrs, hq]; simp [hrs]]

/-- Right orthogonality $H H^\top = I$ of `hartleyTransformMatrix`. -/
theorem hartleyTransformMatrix_mul_transpose (q d : ℕ) [NeZero q] :
    hartleyTransformMatrix q d * (hartleyTransformMatrix q d)ᵀ = 1 :=
  mul_eq_one_comm.mp (hartleyTransformMatrix_transpose_mul_self q d)

/-- Absolute determinant $|\det H| = 1$ of `hartleyTransformMatrix`
(`GaussianCircle21SPARevision.tex:1719, 1727`). -/
theorem abs_det_hartleyTransformMatrix (q d : ℕ) [NeZero q] :
    |(hartleyTransformMatrix q d).det| = 1 := by
  have hmul : (hartleyTransformMatrix q d).det ^ 2 = 1 := by
    calc (hartleyTransformMatrix q d).det ^ 2
        = (hartleyTransformMatrix q d)ᵀ.det * (hartleyTransformMatrix q d).det := by
          rw [Matrix.det_transpose, sq]
      _ = ((hartleyTransformMatrix q d)ᵀ * hartleyTransformMatrix q d).det := by
          rw [← Matrix.det_mul]
      _ = 1 := by rw [hartleyTransformMatrix_transpose_mul_self, Matrix.det_one]
  exact (sq_eq_one_iff.mp (by rw [sq_abs, hmul])).resolve_right
    (by linarith [abs_nonneg (hartleyTransformMatrix q d).det])

/-! ### 2. Proposition `complextoreal:00` (`copy:00`, `Greenreal:00`) -/

private lemma inv_sqrt_ofReal_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) (z : ι → ℂ)
    (g : ι → ℝ) :
    ∑ i ∈ S, (Real.sqrt (f i) : ℂ)⁻¹ * z i * (g i : ℂ) =
      ∑ i ∈ S, (((Real.sqrt (f i))⁻¹ : ℝ) : ℂ) * z i * (g i : ℂ) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_inv]

private lemma spectralGaussianField_re_eq {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    (spectralGaussianField α ρ g x ω).re = ∑ r : Fin d → ZMod q,
      ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
        Real.cos (2 * Real.pi * ((innerZMod x r).val : ℝ) / q)) * g r ω := by
  rw [spectralGaussianField_apply, inv_sqrt_ofReal_sum, re_ofReal_inv_mul_sum]
  simp_rw [rootOfUnityPow_re]

private lemma spectralGaussianField_im_eq {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    (spectralGaussianField α ρ g x ω).im = ∑ r : Fin d → ZMod q,
      ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
        Real.sin (2 * Real.pi * ((innerZMod x r).val : ℝ) / q)) * g r ω := by
  rw [spectralGaussianField_apply, inv_sqrt_ofReal_sum, im_ofReal_inv_mul_sum]
  simp_rw [rootOfUnityPow_im]

/-- Cosine covariance $\mathrm{Cov}(\Re g_x, \Re g_y)$ of `spectralGaussianField`. -/
theorem cov_re_spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (x y : Fin d → ZMod q) :
    ∫ ω, (spectralGaussianField α ρ g x ω).re * (spectralGaussianField α ρ g y ω).re ∂P =
      ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
        Real.cos (2 * Real.pi * ((innerZMod x r).val : ℝ) / q) *
        Real.cos (2 * Real.pi * ((innerZMod y r).val : ℝ) / q) := by
  simp_rw [spectralGaussianField_re_eq]
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq := inv_sqrt_mul_inv_sqrt_sq (pow_nonneg (Nat.cast_nonneg q) d)
    (resolvent_nonneg hα0 hα1 (hρ r))
  rw [mul_mul_mul_comm, hsq]; ring

/-- Sine covariance $\mathrm{Cov}(\Im g_x, \Im g_y)$ of `spectralGaussianField`. -/
theorem cov_im_spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (x y : Fin d → ZMod q) :
    ∫ ω, (spectralGaussianField α ρ g x ω).im * (spectralGaussianField α ρ g y ω).im ∂P =
      ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
        Real.sin (2 * Real.pi * ((innerZMod x r).val : ℝ) / q) *
        Real.sin (2 * Real.pi * ((innerZMod y r).val : ℝ) / q) := by
  simp_rw [spectralGaussianField_im_eq]
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq := inv_sqrt_mul_inv_sqrt_sq (pow_nonneg (Nat.cast_nonneg q) d)
    (resolvent_nonneg hα0 hα1 (hρ r))
  rw [mul_mul_mul_comm, hsq]; ring

/-- **Proposition `complextoreal:00` (vanishing cross-covariance,
`GaussianCircle21SPARevision.tex:1036-1062`)**: when $\rho_{-r} = \rho_r$,
$\mathrm{Cov}(\Re g_x, \Im g_y) = 0$. -/
theorem cov_re_im_spectralGaussianField_eq_zero {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (_hρ : ∀ r, |ρ r| ≤ 1)
    (hρ_even : ∀ r, ρ (-r) = ρ r) (x y : Fin d → ZMod q) :
    ∫ ω, (spectralGaussianField α ρ g x ω).re * (spectralGaussianField α ρ g y ω).im ∂P = 0 := by
  simp_rw [spectralGaussianField_re_eq, spectralGaussianField_im_eq]
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law]
  refine sum_eq_zero_of_neg_eq _ fun r ↦ ?_
  simp only [hρ_even r, cos_innerZMod_neg, sin_innerZMod_neg]; ring

/-- **Proposition `complextoreal:00` (independence of real and imaginary fields,
`GaussianCircle21SPARevision.tex:1001-1002, 1036`)**: when $\rho_{-r} = \rho_r$, $(\Re g_x)$ and
$(\Im g_y)$ are mutually independent Gaussian processes. -/
theorem indepFun_re_im_spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (hρ_even : ∀ r, ρ (-r) = ρ r) :
    ProbabilityTheory.IndepFun
      (fun ω x ↦ (spectralGaussianField α ρ g x ω).re)
      (fun ω y ↦ (spectralGaussianField α ρ g y ω).im) P := by
  simp_rw [spectralGaussianField_re_eq, spectralGaussianField_im_eq]
  refine indepFun_real_finsetSum_of_cov_eq_zero hg_ind hg_law _ _ _ _ fun x y ↦ ?_
  simpa only [← spectralGaussianField_re_eq, ← spectralGaussianField_im_eq] using
    cov_re_im_spectralGaussianField_eq_zero hg_ind hg_law hα0 hα1 hρ hρ_even x y

/-- Real Hartley Gaussian free field $h^\circ_x = q^{-d/2} \sum_{r \in \mathbb{Z}_q^d}
\big(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big)^{-1/2} h^\circ_{x \cdot r} \mathfrak{g}_r$
from **Proposition `complextoreal:00`** (`GaussianCircle21SPARevision.tex:1014-1018`). -/
noncomputable def realHartleyGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) : ℝ :=
  (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod q,
    (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ * hartleyEntry q (innerZMod x r) * g r ω

@[simp]
theorem realHartleyGaussianField_apply {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realHartleyGaussianField α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod q,
      (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ * hartleyEntry q (innerZMod x r) * g r ω :=
  (rfl)

private lemma realHartleyGaussianField_eq_finsetSum {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realHartleyGaussianField α ρ g x ω = ∑ r : Fin d → ZMod q,
      ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
        hartleyEntry q (innerZMod x r)) * g r ω := by
  rw [realHartleyGaussianField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Equation `copy:00` (`GaussianCircle21SPARevision.tex:1014`)**:
$h^\circ_x = \Re g_x + \Im g_x$. -/
theorem realHartleyGaussianField_eq_re_add_im {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    realHartleyGaussianField α ρ g x ω =
      (spectralGaussianField α ρ g x ω).re + (spectralGaussianField α ρ g x ω).im := by
  rw [realHartleyGaussianField_eq_finsetSum, spectralGaussianField_re_eq,
    spectralGaussianField_im_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hartleyEntry_def]; ring

/-- `realHartleyGaussianField` is a real Gaussian process (`IsGaussianProcess`). -/
theorem realHartleyGaussianField_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) :
    ProbabilityTheory.IsGaussianProcess (realHartleyGaussianField α ρ g) P :=
  (isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ Finset.univ) _).congr
    fun x ↦ Filter.Eventually.of_forall fun ω ↦
      (realHartleyGaussianField_eq_finsetSum α ρ g x ω).symm

/-- `realHartleyGaussianField` has mean zero. -/
theorem integral_realHartleyGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (x : Fin d → ZMod q) :
    ∫ ω, realHartleyGaussianField α ρ g x ω ∂P = 0 := by
  simp_rw [realHartleyGaussianField_eq_finsetSum]
  exact integral_real_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

private lemma killedGreenSpectral_re_of_real_cos {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (x y : Fin d → ZMod q) :
    (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).re =
      ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q,
        (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
          Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / q) := by
  rw [killedGreenSpectral_re_of_real α _ (fun _ ↦ rfl), one_div]
  refine congrArg (((q : ℝ) ^ d)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  have hc : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ r : ℂ))) =
      ((1 + (α / (1 - α)) * (1 - ρ r) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma sum_inv_resolvent_sin_eq_zero {q d : ℕ} [NeZero q] (α : ℝ)
    {ρ : (Fin d → ZMod q) → ℝ} (hρ_even : ∀ r, ρ (-r) = ρ r) (z : Fin d → ZMod q) :
    ∑ r : Fin d → ZMod q, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
      Real.sin (2 * Real.pi * ((innerZMod z r).val : ℝ) / q) = 0 := by
  refine sum_eq_zero_of_neg_eq _ fun r ↦ ?_
  rw [hρ_even r, sin_innerZMod_neg]; ring

/-- **Proposition `complextoreal:00` (covariance)**:
(`GaussianCircle21SPARevision.tex:1011, 1064-1080`)
$\mathrm{Cov}(h^\circ_x, h^\circ_y) = (1 - \alpha) G(x, y; \alpha)$. -/
theorem cov_realHartleyGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (hρ_even : ∀ r, ρ (-r) = ρ r) (x y : Fin d → ZMod q) :
    ∫ ω, realHartleyGaussianField α ρ g x ω * realHartleyGaussianField α ρ g y ω ∂P =
      (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).re := by
  simp_rw [realHartleyGaussianField_eq_finsetSum]
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law, killedGreenSpectral_re_of_real_cos]
  calc ∑ r : Fin d → ZMod q, _
      = ∑ r : Fin d → ZMod q,
          (((q : ℝ) ^ d)⁻¹ * ((1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
              Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / q)) +
            ((q : ℝ) ^ d)⁻¹ * ((1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
              Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q))) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsq := inv_sqrt_mul_inv_sqrt_sq (pow_nonneg (Nat.cast_nonneg q) d)
          (resolvent_nonneg hα0 hα1 (hρ r))
        rw [mul_mul_mul_comm, hsq, hartleyEntry_inner_mul]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_inv_resolvent_sin_eq_zero α hρ_even, mul_zero, add_zero]

private lemma killedGreenSpectral_im_eq_zero {q d : ℕ} [NeZero q] (α : ℝ)
    {ρ : (Fin d → ZMod q) → ℝ} (hρ_even : ∀ r, ρ (-r) = ρ r) (x y : Fin d → ZMod q) :
    (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).im = 0 := by
  rw [killedGreenSpectral_def]
  have hpre : (1 / (q : ℂ) ^ d) = ((1 / (q : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [hpre, Complex.im_ofReal_mul, Complex.im_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero_of_neg_eq _ fun r ↦ ?_)
  have hc (s : Fin d → ZMod q) : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ s : ℂ)))⁻¹ =
      (((1 + (α / (1 - α)) * (1 - ρ s))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc r, hc (-r), hρ_even r, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    rootOfUnityPow_im, sin_innerZMod_neg, ← rootOfUnityPow_im]; ring

/-- **Proposition `complextoreal:00` (Hartley eigenvectors)**:
(`GaussianCircle21SPARevision.tex:1024`) when $\rho_{-r} = \rho_r$, $y \mapsto h^\circ_{y \cdot r}$
is an eigenvector of $\Re((1-\alpha) G(x, y; \alpha))$ with eigenvalue
$(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r))^{-1}$. -/
theorem killedGreenSpectral_re_hartley_eigenvector {q d : ℕ} [NeZero q] (α : ℝ)
    {ρ : (Fin d → ZMod q) → ℝ} (hρ_even : ∀ r, ρ (-r) = ρ r) (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q,
        (killedGreenSpectral α (fun s ↦ (ρ s : ℂ)) x y).re * hartleyEntry q (innerZMod y r) =
      (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ * hartleyEntry q (innerZMod x r) := by
  apply Complex.ofReal_injective; rw [Complex.ofReal_sum]
  have hreal_lhs (y : Fin d → ZMod q) :
      ((killedGreenSpectral α (fun s ↦ (ρ s : ℂ)) x y).re : ℂ) =
        killedGreenSpectral α (fun s ↦ (ρ s : ℂ)) x y :=
    Complex.ext rfl (killedGreenSpectral_im_eq_zero α hρ_even x y).symm
  simp_rw [Complex.ofReal_mul, hreal_lhs, hartleyEntry_complex_eq, mul_add,
    mul_left_comm (killedGreenSpectral _ _ _ _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have heig (s : Fin d → ZMod q) :
      ∑ y : Fin d → ZMod q,
          killedGreenSpectral α (fun t ↦ (ρ t : ℂ)) x y * rootOfUnityPow q (innerZMod y s) =
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ s : ℂ)))⁻¹ *
          rootOfUnityPow q (innerZMod x s) := by
    simp_rw [killedGreenSpectral_def, ← circulantKernel_def]
    exact circulantKernel_eigenvector
      (fun t ↦ (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ t : ℂ)))⁻¹) s x
  have hneg (z : Fin d → ZMod q) : -innerZMod z r = innerZMod z (-r) :=
    (innerZMod_neg_right z r).symm
  simp_rw [hneg, heig, hρ_even r]
  have hneg_x : innerZMod x (-r) = -innerZMod x r := innerZMod_neg_right x r
  rw [hneg_x]; push_cast; ring

/-- **Equation `Greenreal:00` (`GaussianCircle21SPARevision.tex:1025-1030, 1082-1104`)**:
when $\rho_{-r} = \rho_r$, $(1-\alpha) G(x, y; \alpha)$ expands in the real Hartley basis. -/
theorem killedGreenSpectral_re_eq_hartley {q d : ℕ} [NeZero q] (α : ℝ)
    {ρ : (Fin d → ZMod q) → ℝ} (hρ_even : ∀ r, ρ (-r) = ρ r) (x y : Fin d → ZMod q) :
    (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).re =
      ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q,
        (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
          hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r) := by
  rw [killedGreenSpectral_re_of_real_cos]
  calc ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q, _
      = ((q : ℝ) ^ d)⁻¹ * (∑ r : Fin d → ZMod q, ((1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
          hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r)) -
          ∑ r : Fin d → ZMod q, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
            Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q)) := by
        congr 1; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_assoc _ (hartleyEntry q _), hartleyEntry_inner_mul]; ring
    _ = _ := by rw [sum_inv_resolvent_sin_eq_zero α hρ_even, sub_zero]

/-! ### 3. Proposition `complextoreal:01` (Asymmetric Hermitian Polar Fields) -/

/-- Polar modulus $R_r = \big\|1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big\|$
(`GaussianCircle21SPARevision.tex:1110`). -/
noncomputable def polarRadius {q d : ℕ} (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ)
    (r : Fin d → ZMod q) : ℝ :=
  ‖1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)‖

@[simp]
theorem polarRadius_apply {q d : ℕ} (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (r : Fin d → ZMod q) :
    polarRadius α ρ r = ‖1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)‖ := (rfl)

/-- Polar phase $\varphi_r = \frac{q}{2\pi} \arg\big(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big)$
matching $R_r \theta_1^{\varphi_r}$ (`GaussianCircle21SPARevision.tex:1110`). -/
noncomputable def polarPhase (q : ℕ) {d : ℕ} (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ)
    (r : Fin d → ZMod q) : ℝ :=
  (q : ℝ) / (2 * Real.pi) * (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).arg

@[simp]
theorem polarPhase_apply (q : ℕ) {d : ℕ} (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (r : Fin d → ZMod q) :
    polarPhase q α ρ r =
      (q : ℝ) / (2 * Real.pi) * (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).arg := (rfl)

private lemma one_le_re_one_add_resolvent {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 ≤ (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z)).re := by
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re]
  linarith [mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr hre)]

/-- Lower bound $1 \le R_r$ on the polar modulus for $0 \le \alpha < 1$ and $\|\rho_r\| \le 1$. -/
theorem one_le_polarRadius {q d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1) (r : Fin d → ZMod q) :
    1 ≤ polarRadius α ρ r :=
  (one_le_re_one_add_resolvent hα0 hα1 (hρ r)).trans (Complex.re_le_norm _)

private lemma resolvent_neg_eq_star {q d : ℕ} (α : ℝ) {ρ : (Fin d → ZMod q) → ℂ}
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) (r : Fin d → ZMod q) :
    1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ (-r)) =
      star (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)) := by
  have hr : ρ (-r) = star (ρ r) := by rw [← hρ_herm r, star_star]
  simp only [hr, star_add, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, star_sub]
  ring

/-- Evenness $R_{-r} = R_r$ under Hermitian symmetry $\overline{\rho_{-r}} = \rho_r$
(`GaussianCircle21SPARevision.tex:1114`). -/
theorem polarRadius_neg {q d : ℕ} (α : ℝ) {ρ : (Fin d → ZMod q) → ℂ}
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) (r : Fin d → ZMod q) :
    polarRadius α ρ (-r) = polarRadius α ρ r := by
  rw [polarRadius_apply, polarRadius_apply, resolvent_neg_eq_star α hρ_herm r, norm_star]

/-- Oddness $\varphi_{-r} = -\varphi_r$ under Hermitian symmetry $\overline{\rho_{-r}} = \rho_r$
(`GaussianCircle21SPARevision.tex:1114`). -/
theorem polarPhase_neg (q : ℕ) {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) (r : Fin d → ZMod q) :
    polarPhase q α ρ (-r) = -polarPhase q α ρ r := by
  have hne_pi : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).arg ≠ Real.pi := fun hpi ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp hpi).1, one_le_re_one_add_resolvent hα0 hα1 (hρ r)]
  rw [polarPhase_apply, polarPhase_apply, resolvent_neg_eq_star α hρ_herm r]
  change (q : ℝ) / (2 * Real.pi) * (starRingEnd ℂ _).arg = _
  rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]; ring

/-- Polar factorization $1 + \frac{\alpha}{1-\alpha}(1 - \rho_r) = R_r e^{2\pi i \varphi_r / q}$
(`GaussianCircle21SPARevision.tex:1110`). -/
theorem one_add_resolvent_polar_eq (q : ℕ) [NeZero q] {d : ℕ} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (r : Fin d → ZMod q) :
    1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r) =
      (polarRadius α ρ r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (polarPhase q α ρ r : ℂ) / (q : ℂ)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  set θ := (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).arg
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (polarPhase q α ρ r : ℂ) / (q : ℂ) =
      (θ : ℂ) * Complex.I := by
    simp only [polarPhase_apply]; change 2 * (Real.pi : ℂ) * Complex.I *
      (((q : ℝ) / (2 * Real.pi) * θ : ℝ) : ℂ) / (q : ℂ) = _; push_cast
    calc _ = ((q : ℂ) / (q : ℂ)) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
          ((θ : ℂ) * Complex.I) := by ring
      _ = _ := by rw [div_self hq, div_self hpi, one_mul, one_mul]
  rw [polarRadius_apply, hexp, Complex.norm_mul_exp_arg_mul_I]

/-- When $\rho_r$ is real ($\Im \rho_r = 0$) and $0 \le \alpha < 1$, $\|\rho_r\| \le 1$, the polar
phase vanishes: $\varphi_r = 0$ (`GaussianCircle21SPARevision.tex:1136`). -/
theorem polarPhase_eq_zero_of_im_eq_zero (q : ℕ) {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    {r : Fin d → ZMod q} (him : (ρ r).im = 0) :
    polarPhase q α ρ r = 0 := by
  have hre : 0 ≤ (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).re :=
    le_trans zero_le_one (one_le_re_one_add_resolvent hα0 hα1 (hρ r))
  have him_z : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).im = 0 := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im, Complex.sub_im,
      him, sub_self, mul_zero, zero_mul, add_zero]
  rw [polarPhase_apply, Complex.arg_eq_zero_iff.mpr ⟨hre, him_z⟩, mul_zero]

/-- Asymmetric complex field $g_x^+ = q^{-d/2} \sum_r \sqrt{R_r^{-1}}
e^{i \frac{2\pi}{q}(x \cdot r + \varphi_r / 2)} \mathfrak{g}_r$
(`GaussianCircle21SPARevision.tex:1126-1127`). -/
noncomputable def complexFieldPlus {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q, (Real.sqrt (polarRadius α ρ r)⁻¹ : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((innerZMod x r).val : ℂ) + (polarPhase q α ρ r : ℂ) / 2) / (q : ℂ)) * (g r ω : ℂ)

@[simp]
theorem complexFieldPlus_apply {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    complexFieldPlus α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
      (Real.sqrt (polarRadius α ρ r)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((innerZMod x r).val : ℂ) + (polarPhase q α ρ r : ℂ) / 2) / (q : ℂ)) * (g r ω : ℂ) :=
  (rfl)

/-- Asymmetric complex field $g_x^- = q^{-d/2} \sum_r \sqrt{R_r^{-1}}
e^{i \frac{2\pi}{q}(x \cdot r - \varphi_r / 2)} \mathfrak{g}_r$
(`GaussianCircle21SPARevision.tex:1128-1129`). -/
noncomputable def complexFieldMinus {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q, (Real.sqrt (polarRadius α ρ r)⁻¹ : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((innerZMod x r).val : ℂ) - (polarPhase q α ρ r : ℂ) / 2) / (q : ℂ)) * (g r ω : ℂ)

@[simp]
theorem complexFieldMinus_apply {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    complexFieldMinus α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
      (Real.sqrt (polarRadius α ρ r)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((innerZMod x r).val : ℂ) - (polarPhase q α ρ r : ℂ) / 2) / (q : ℂ)) * (g r ω : ℂ) :=
  (rfl)

/-- Real field $h_x^+ = \Re g_x^+ + \Im g_x^+$ (`GaussianCircle21SPARevision.tex:1131`). -/
noncomputable def realFieldPlus {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) : ℝ :=
  (complexFieldPlus α ρ g x ω).re + (complexFieldPlus α ρ g x ω).im

@[simp]
theorem realFieldPlus_apply {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realFieldPlus α ρ g x ω =
      (complexFieldPlus α ρ g x ω).re + (complexFieldPlus α ρ g x ω).im := (rfl)

/-- Real field $h_x^- = \Re g_x^- + \Im g_x^-$ (`GaussianCircle21SPARevision.tex:1132`). -/
noncomputable def realFieldMinus {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) : ℝ :=
  (complexFieldMinus α ρ g x ω).re + (complexFieldMinus α ρ g x ω).im

@[simp]
theorem realFieldMinus_apply {q d : ℕ} [NeZero q] {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realFieldMinus α ρ g x ω =
      (complexFieldMinus α ρ g x ω).re + (complexFieldMinus α ρ g x ω).im := (rfl)

private noncomputable def polarAngleExp (q : ℕ) (a : ZMod q) (ψ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) + (ψ : ℂ)) / (q : ℂ))

private lemma polarAngleExp_eq (q : ℕ) (a : ZMod q) (ψ : ℝ) :
    polarAngleExp q a ψ =
      rootOfUnityPow q a * Complex.exp ((2 * Real.pi * ψ / q : ℝ) * Complex.I) := by
  rw [polarAngleExp, rootOfUnityPow_def, rootOfUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma polarAngleExp_neg {q : ℕ} [NeZero q] (a : ZMod q) (ψ : ℝ) :
    polarAngleExp q (-a) (-ψ) = star (polarAngleExp q a ψ) := by
  rw [polarAngleExp_eq, polarAngleExp_eq, rootOfUnityPow_neg, star_mul, mul_comm (star _),
    Complex.star_def, ← Complex.exp_conj]
  congr 2; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private noncomputable def polarComplexField (s : ℝ) {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
    (Real.sqrt (polarRadius α ρ r)⁻¹ : ℂ) *
      polarAngleExp q (innerZMod x r) (s * polarPhase q α ρ r) * (g r ω : ℂ)

private lemma complexFieldPlus_eq_polar {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    complexFieldPlus α ρ g x ω = polarComplexField (1 / 2) α ρ g x ω := by
  rw [complexFieldPlus_apply, polarComplexField]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
    congr 2; rw [polarAngleExp]; congr 2; push_cast; ring)

private lemma complexFieldMinus_eq_polar {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    complexFieldMinus α ρ g x ω = polarComplexField (-(1 / 2)) α ρ g x ω := by
  rw [complexFieldMinus_apply, polarComplexField]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
    congr 2; rw [polarAngleExp]; congr 2; push_cast; ring)

private lemma polarComplexField_re_add_im_eq {q d : ℕ} [NeZero q] {Ω : Type*}
    (s α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    (polarComplexField s α ρ g x ω).re + (polarComplexField s α ρ g x ω).im =
      ∑ r : Fin d → ZMod q,
        ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * Real.sqrt (polarRadius α ρ r)⁻¹ *
          ((polarAngleExp q (innerZMod x r) (s * polarPhase q α ρ r)).re +
            (polarAngleExp q (innerZMod x r) (s * polarPhase q α ρ r)).im)) * g r ω :=
  re_add_im_ofReal_inv_mul_sum Finset.univ _ _ _ _

private lemma indepFun_re_im_polarComplexField {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (s : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) :
    ProbabilityTheory.IndepFun
      (fun ω x ↦ (polarComplexField s α ρ g x ω).re)
      (fun ω y ↦ (polarComplexField s α ρ g y ω).im) P := by
  simp_rw [polarComplexField, re_ofReal_inv_mul_sum, im_ofReal_inv_mul_sum]
  refine indepFun_real_finsetSum_of_cov_eq_zero hg_ind hg_law _ _ _ _ fun x y ↦ ?_
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law]
  refine sum_eq_zero_of_neg_eq _ fun r ↦ ?_
  rw [polarRadius_neg α hρ_herm r, polarPhase_neg q hα0 hα1 hρ hρ_herm r, innerZMod_neg_right,
    innerZMod_neg_right, mul_neg, polarAngleExp_neg, polarAngleExp_neg,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- **Proposition `complextoreal:01` (`GaussianCircle21SPARevision.tex:1134, 1139-1158`)**:
$(\Re g_x^+)$ and $(\Im g_y^+)$ are independent Gaussian processes. -/
theorem indepFun_re_im_complexFieldPlus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) :
    ProbabilityTheory.IndepFun
      (fun ω x ↦ (complexFieldPlus α ρ g x ω).re)
      (fun ω y ↦ (complexFieldPlus α ρ g y ω).im) P := by
  simpa only [complexFieldPlus_eq_polar] using
    indepFun_re_im_polarComplexField hg_ind hg_law (1 / 2) hα0 hα1 hρ hρ_herm

/-- **Proposition `complextoreal:01` (`GaussianCircle21SPARevision.tex:1134, 1139-1158`)**:
$(\Re g_x^-)$ and $(\Im g_y^-)$ are independent Gaussian processes. -/
theorem indepFun_re_im_complexFieldMinus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) :
    ProbabilityTheory.IndepFun
      (fun ω x ↦ (complexFieldMinus α ρ g x ω).re)
      (fun ω y ↦ (complexFieldMinus α ρ g y ω).im) P := by
  simpa only [complexFieldMinus_eq_polar] using
    indepFun_re_im_polarComplexField hg_ind hg_law (-(1 / 2)) hα0 hα1 hρ hρ_herm

/-- `realFieldPlus` is a real Gaussian process (`IsGaussianProcess`). -/
theorem realFieldPlus_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) :
    ProbabilityTheory.IsGaussianProcess (realFieldPlus α ρ g) P :=
  (isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ Finset.univ) _).congr
    fun x ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [realFieldPlus_apply, complexFieldPlus_eq_polar, polarComplexField_re_add_im_eq]

/-- `realFieldMinus` is a real Gaussian process (`IsGaussianProcess`). -/
theorem realFieldMinus_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) :
    ProbabilityTheory.IsGaussianProcess (realFieldMinus α ρ g) P :=
  (isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ Finset.univ) _).congr
    fun x ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [realFieldMinus_apply, complexFieldMinus_eq_polar, polarComplexField_re_add_im_eq]

/-- `realFieldPlus` has mean zero. -/
theorem integral_realFieldPlus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) :
    ∫ ω, realFieldPlus α ρ g x ω ∂P = 0 := by
  simp_rw [realFieldPlus_apply, complexFieldPlus_eq_polar, polarComplexField_re_add_im_eq]
  exact integral_real_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

/-- `realFieldMinus` has mean zero. -/
theorem integral_realFieldMinus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) :
    ∫ ω, realFieldMinus α ρ g x ω ∂P = 0 := by
  simp_rw [realFieldMinus_apply, complexFieldMinus_eq_polar, polarComplexField_re_add_im_eq]
  exact integral_real_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

private lemma polarAngleExp_mul_star {q : ℕ} [NeZero q] (a b : ZMod q) (ψ : ℝ) :
    polarAngleExp q a (-ψ) * star (polarAngleExp q b ψ) =
      rootOfUnityPow q (a - b) *
        Complex.exp (-(2 * Real.pi * Complex.I * (2 * ψ : ℂ) / (q : ℂ))) := by
  rw [polarAngleExp_eq, polarAngleExp_eq, star_mul, Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (((2 * Real.pi * ψ / q : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * ψ / q) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hconj, ← Complex.star_def]
  calc _ = (rootOfUnityPow q a * star (rootOfUnityPow q b)) *
        (Complex.exp (((2 * Real.pi * -ψ / q : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * Real.pi * ψ / q) : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [← rootOfUnityPow_sub, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma polarAngleExp_mul {q : ℕ} [NeZero q] (a b : ZMod q) (ψ : ℝ) :
    polarAngleExp q a (-ψ) * polarAngleExp q b ψ = rootOfUnityPow q (a + b) := by
  rw [polarAngleExp_eq, polarAngleExp_eq]
  calc _ = (rootOfUnityPow q a * rootOfUnityPow q b) *
        (Complex.exp (((2 * Real.pi * -ψ / q : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * ψ / q : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by
      rw [← rootOfUnityPow_add, ← Complex.exp_add]
      have h0 : ((2 * Real.pi * -ψ / q : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * ψ / q : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]

/-- **Repaired Proposition `complextoreal:01` (cross-covariance,
`GaussianCircle21SPARevision.tex:1135, 1160-1180`)**:
$\mathrm{Cov}(h^-_x, h^+_y) = \Re((1 - \alpha) G(x, y; \alpha))$. -/
theorem cov_realFieldMinus_realFieldPlus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) (x y : Fin d → ZMod q) :
    ∫ ω, realFieldMinus α ρ g x ω * realFieldPlus α ρ g y ω ∂P =
      (killedGreenSpectral α ρ x y).re := by
  simp_rw [realFieldMinus_apply, realFieldPlus_apply, complexFieldMinus_eq_polar,
    complexFieldPlus_eq_polar, polarComplexField_re_add_im_eq]
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law, killedGreenSpectral_def]
  have hpre : (1 / (q : ℂ) ^ d) = ((((q : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [hpre, Complex.re_ofReal_mul, Complex.re_sum]
  have hsin_zero : ∑ r : Fin d → ZMod q, (polarRadius α ρ r)⁻¹ *
      Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q) = 0 := by
    refine sum_eq_zero_of_neg_eq _ fun r ↦ ?_
    rw [polarRadius_neg α hρ_herm r, sin_innerZMod_neg]; ring
  have hprod_id (E1 E2 : ℂ) :
      (E1.re + E1.im) * (E2.re + E2.im) = (E1 * star E2).re + (E1 * E2).im := by
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im]; ring
  calc ∑ r : Fin d → ZMod q, _
      = ∑ r : Fin d → ZMod q,
          (((q : ℝ) ^ d)⁻¹ * ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹ *
              rootOfUnityPow q (innerZMod (x - y) r)).re +
            ((q : ℝ) ^ d)⁻¹ * ((polarRadius α ρ r)⁻¹ *
              Real.sin (2 * Real.pi * ((innerZMod (x + y) r).val : ℝ) / q))) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hq_sq : (Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt ((q : ℝ) ^ d))⁻¹ =
            ((q : ℝ) ^ d)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d)]
        have hR_sq : Real.sqrt (polarRadius α ρ r)⁻¹ * Real.sqrt (polarRadius α ρ r)⁻¹ =
            (polarRadius α ρ r)⁻¹ :=
          Real.mul_self_sqrt
            (inv_nonneg.mpr (le_trans zero_le_one (one_le_polarRadius hα0 hα1 hρ r)))
        have hinv_eq : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹ =
            (((polarRadius α ρ r)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (polarPhase q α ρ r : ℂ) / (q : ℂ))) := by
          rw [one_add_resolvent_polar_eq q α ρ r, mul_inv, Complex.exp_neg, Complex.ofReal_inv]
        have h2 : (2 : ℂ) * ((1 / 2 * polarPhase q α ρ r : ℝ) : ℂ) =
            (polarPhase q α ρ r : ℂ) := by
          push_cast; ring
        have hneg : -(1 / 2 : ℝ) * polarPhase q α ρ r = -((1 / 2 : ℝ) * polarPhase q α ρ r) := by
          ring
        rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt ((q : ℝ) ^ d))⁻¹, hq_sq, hR_sq,
          hprod_id, hneg, polarAngleExp_mul_star, polarAngleExp_mul, innerZMod_sub_left,
          innerZMod_add_left, rootOfUnityPow_im, h2, hinv_eq,
          mul_assoc (((polarRadius α ρ r)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
          mul_comm (Complex.exp _)]
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsin_zero, mul_zero,
          add_zero]

/-- **Repaired Proposition `complextoreal:01` (swapped cross-covariance,
`GaussianCircle21SPARevision.tex:1135, 1160-1180`)**:
$\mathrm{Cov}(h^+_x, h^-_y) = \Re((1 - \alpha) G(y, x; \alpha))$. -/
theorem cov_realFieldPlus_realFieldMinus {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (hρ_herm : ∀ r, star (ρ (-r)) = ρ r) (x y : Fin d → ZMod q) :
    ∫ ω, realFieldPlus α ρ g x ω * realFieldMinus α ρ g y ω ∂P =
      (killedGreenSpectral α ρ y x).re := by
  simp_rw [mul_comm (realFieldPlus α ρ g x _)]
  exact cov_realFieldMinus_realFieldPlus hg_ind hg_law hα0 hα1 hρ hρ_herm y x

private lemma polarComplexField_of_real {q d : ℕ} [NeZero q] {Ω : Type*} (s : ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    polarComplexField s α (fun r ↦ (ρ r : ℂ)) g x ω = spectralGaussianField α ρ g x ω := by
  rw [polarComplexField, spectralGaussianField_apply]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  have hph : polarPhase q α (fun r ↦ (ρ r : ℂ)) r = 0 :=
    polarPhase_eq_zero_of_im_eq_zero q hα0 hα1 (fun s ↦ by simpa using hρ s) rfl
  have hfac_nn := resolvent_nonneg hα0 hα1 (hρ r)
  have hrad : polarRadius α (fun r ↦ (ρ r : ℂ)) r = 1 + (α / (1 - α)) * (1 - ρ r) := by
    rw [polarRadius_apply, show 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ r : ℂ)) =
        ((1 + (α / (1 - α)) * (1 - ρ r) : ℝ) : ℂ) from by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hfac_nn]
  have hexp : polarAngleExp q (innerZMod x r) 0 = rootOfUnityPow q (innerZMod x r) := by
    simpa using polarAngleExp_eq q (innerZMod x r) 0
  rw [hph, mul_zero, hexp, hrad, Real.sqrt_inv, Complex.ofReal_inv]

/-- **Proposition `complextoreal:01` (reduction for real $\rho_r$,
`GaussianCircle21SPARevision.tex:1136`)**: $h^+_x = h^\circ_x$ when $\rho$ is real. -/
theorem realFieldPlus_eq_realHartley {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realFieldPlus α (fun r ↦ (ρ r : ℂ)) g x ω = realHartleyGaussianField α ρ g x ω := by
  rw [realFieldPlus_apply, realHartleyGaussianField_eq_re_add_im,
    complexFieldPlus_eq_polar, polarComplexField_of_real (1 / 2) hα0 hα1 hρ]

/-- **Proposition `complextoreal:01` (reduction for real $\rho_r$,
`GaussianCircle21SPARevision.tex:1136`)**: $h^-_x = h^\circ_x$ when $\rho$ is real. -/
theorem realFieldMinus_eq_realHartley {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    realFieldMinus α (fun r ↦ (ρ r : ℂ)) g x ω = realHartleyGaussianField α ρ g x ω := by
  rw [realFieldMinus_apply, realHartleyGaussianField_eq_re_add_im,
    complexFieldMinus_eq_polar, polarComplexField_of_real (-(1 / 2)) hα0 hα1 hρ]

/-! ### 4. Remark `gQ:00`, `gprime:00`, and Real de Finetti Count Field -/

/-- Grouped count-space standard Gaussian variable
$\mathfrak{g}'_l = \sqrt{h_l} \sum_{r : \mathrm{nonzeroCounts}(r) = l} \mathfrak{g}_r$
from **Remark `gQ:00`** (`\label{gprime:00}`, `GaussianCircle21SPARevision.tex:1194-1197`). -/
noncomputable def groupedStdGaussian (q d : ℕ) [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (mvKrawtchoukScale q d l) *
    ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l), g r ω

@[simp]
theorem groupedStdGaussian_apply (q d : ℕ) [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) (ω : Ω) :
    groupedStdGaussian q d g l ω = Real.sqrt (mvKrawtchoukScale q d l) *
      ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l), g r ω := (rfl)

private lemma groupedStdGaussian_eq_finsetSum (q d : ℕ) [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) (ω : Ω) :
    groupedStdGaussian q d g l ω =
      ∑ r : Fin d → ZMod q,
        (if nonzeroCounts r = l then Real.sqrt (mvKrawtchoukScale q d l) else 0) * g r ω := by
  rw [groupedStdGaussian_apply, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

/-- **Equation `gprime:00` (`GaussianCircle21SPARevision.tex:1195-1199`)**: the grouped modes
$(\mathfrak{g}'_l)$ are mutually independent. -/
theorem groupedStdGaussian_iIndepFun {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P) :
    ProbabilityTheory.iIndepFun (groupedStdGaussian q d g) P := by
  have heq : groupedStdGaussian q d g = fun l ω ↦ ∑ r : Fin d → ZMod q,
      (if nonzeroCounts r = l then Real.sqrt (mvKrawtchoukScale q d l) else 0) * g r ω := by
    ext l ω; exact groupedStdGaussian_eq_finsetSum q d g l ω
  rw [heq]
  refine iIndepFun_real_finsetSum_of_cov_eq_zero hg_ind hg_law Finset.univ _ fun l₁ l₂ hl ↦ ?_
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : nonzeroCounts r = l₁
  · subst hr; simp [hl]
  · simp [hr]

/-- **Equation `gprime:00` (`GaussianCircle21SPARevision.tex:1195-1199`)**: for every
$l \in \mathrm{nonzeroCountSet}(q, d)$, $\mathfrak{g}'_l \sim \mathcal{N}(0, 1)$. -/
theorem groupedStdGaussian_hasLaw {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : l ∈ nonzeroCountSet q d) :
    ProbabilityTheory.HasLaw (groupedStdGaussian q d g l)
      (ProbabilityTheory.gaussianReal 0 1) P := by
  have hgp := isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law
    (fun _ : PUnit ↦ Finset.univ)
    (fun _ r ↦ if nonzeroCounts r = l then Real.sqrt (mvKrawtchoukScale q d l) else 0)
  have hlaw : ProbabilityTheory.HasGaussianLaw (groupedStdGaussian q d g l) P :=
    (hgp.hasGaussianLaw_eval ()).congr
      (Filter.Eventually.of_forall fun ω ↦ (groupedStdGaussian_eq_finsetSum q d g l ω).symm)
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmean : ∫ ω, groupedStdGaussian q d g l ω ∂P = 0 := by
    simp_rw [groupedStdGaussian_eq_finsetSum]
    exact integral_real_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _
  have hvar : Var[groupedStdGaussian q d g l; P] = 1 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero hlaw.aemeasurable hmean]
    simp_rw [sq, groupedStdGaussian_eq_finsetSum]
    rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law]
    have hcard : ((Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l).card : ℝ) =
        (mvKrawtchoukScale q d l)⁻¹ := by
      rw [card_fiber_nonzeroCounts ((mem_nonzeroCountSet_iff l).mp hl)]
      exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial ((mem_nonzeroCountSet_iff l).mp hl)).symm
    calc ∑ r : Fin d → ZMod q, _
        = ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
            mvKrawtchoukScale q d l := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : nonzeroCounts r = l
          · simp [hr, Real.mul_self_sqrt (mvKrawtchoukScale_pos q d l).le]
          · simp [hr]
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard,
            inv_mul_cancel₀ (mvKrawtchoukScale_ne_zero q d l)]
  exact ⟨hlaw.aemeasurable, by rw [hlaw.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]⟩

/-- **Repaired Remark `gQ:00` (`GaussianCircle21SPARevision.tex:1183-1200`)**: for exchangeable
eigenvalues $\rho_r = \rho_l(\mathrm{nonzeroCounts}(r))$, the fiber average of
`spectralGaussianField` over $\{x : \mathrm{counts}(x) = m\}$ equals the count-space Krawtchouk
expansion in `groupedStdGaussian`. -/
theorem spectralGaussianField_eq_groupedCountField {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α < 1)
    (ρ : (Fin d → ZMod q) → ℝ) (ρl : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ)
    (hρ : ∀ r : Fin d → ZMod q, ρ r = ρl (nonzeroCounts r))
    (_hρl : ∀ l ∈ nonzeroCountSet q d, ρl l ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d)
    (ω : Ω) :
    (Nat.multinomial Finset.univ m : ℂ)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
          spectralGaussianField α ρ g x ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (Real.sqrt (mvKrawtchoukScale q d l / (1 + (α / (1 - α)) * (1 - ρl l))) : ℂ) *
          mvKrawtchouk q l m * (groupedStdGaussian q d g l ω : ℂ) := by
  have hm_ne : (Nat.multinomial Finset.univ m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  simp_rw [spectralGaussianField_eq_sum_nonzeroCounts α ρ ρl hρ g _ ω, ← Finset.mul_sum,
    mul_left_comm _ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹]
  rw [Finset.sum_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfib : ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
      ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
        rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) =
      ((Nat.multinomial Finset.univ m : ℂ) * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m) * ∑ r ∈ Finset.univ.filter
          (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l), (g r ω : ℂ) := by
    rw [Finset.sum_comm]
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ)
        = ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
            ((Nat.multinomial Finset.univ m : ℂ) * (mvKrawtchoukScale q d l : ℂ) *
              mvKrawtchouk q l m) * (g r ω : ℂ) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [← Finset.sum_mul, sum_fiber_counts_rootOfUnityPow r hm, (Finset.mem_filter.mp hr).2]
      _ = _ := by rw [← Finset.mul_sum]
  have hsqrt_div : (Real.sqrt (mvKrawtchoukScale q d l /
        (1 + (α / (1 - α)) * (1 - ρl l))) : ℂ) =
      (Real.sqrt (1 + (α / (1 - α)) * (1 - ρl l)) : ℂ)⁻¹ *
        (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) := by
    rw [Real.sqrt_div (mvKrawtchoukScale_pos q d l).le, Complex.ofReal_div, div_eq_mul_inv,
      mul_comm]
  have hsq : (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) *
      (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) = (mvKrawtchoukScale q d l : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mvKrawtchoukScale_pos q d l).le
  rw [Finset.mul_sum]; simp_rw [← Finset.mul_sum]
  rw [hfib, hsqrt_div, groupedStdGaussian_apply, Complex.ofReal_mul, Complex.ofReal_sum]
  calc (Nat.multinomial Finset.univ m : ℂ)⁻¹ *
        ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρl l)) : ℂ)⁻¹ *
          (((Nat.multinomial Finset.univ m : ℂ) * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m) * ∑ r ∈ Finset.univ.filter
              (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l), (g r ω : ℂ)))
      = ((Nat.multinomial Finset.univ m : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ)) *
          ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρl l)) : ℂ)⁻¹ *
            (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) * mvKrawtchouk q l m *
            ((Real.sqrt (mvKrawtchoukScale q d l) : ℂ) * ∑ r ∈ Finset.univ.filter
              (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l), (g r ω : ℂ))) := by
        rw [← hsq]; ring
    _ = _ := by rw [inv_mul_cancel₀ hm_ne, one_mul]

section deFinettiReal

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-- Real de Finetti count-space Gaussian field $h^\circ_x = \Re g_x + \Im g_x$ for
`deFinettiCountField` (`GaussianCircle21SPARevision.tex:1300-1308`). -/
noncomputable def deFinettiRealCountField (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) : ℝ :=
  (deFinettiCountField q d α μ g m ω).re + (deFinettiCountField q d α μ g m ω).im

@[simp]
theorem deFinettiRealCountField_apply (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    deFinettiRealCountField q d α μ g m ω =
      (deFinettiCountField q d α μ g m ω).re + (deFinettiCountField q d α μ g m ω).im := (rfl)

private def nonzeroNegEquiv (q : ℕ) : {k : ZMod q // k ≠ 0} ≃ {k : ZMod q // k ≠ 0} where
  toFun k := ⟨-k.1, neg_ne_zero.mpr k.2⟩
  invFun k := ⟨-k.1, neg_ne_zero.mpr k.2⟩
  left_inv k := Subtype.ext (neg_neg k.1)
  right_inv k := Subtype.ext (neg_neg k.1)

private lemma mvKrawtchoukScale_comp_neg (q d : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    mvKrawtchoukScale q d (l ∘ nonzeroNegEquiv q) = mvKrawtchoukScale q d l := by
  simp only [mvKrawtchoukScale_def, Function.comp_apply]
  rw [(nonzeroNegEquiv q).sum_comp l, (nonzeroNegEquiv q).prod_comp (fun k ↦ ((l k).factorial : ℝ))]

private lemma mem_nonzeroCountSet_comp_neg {q d : ℕ} [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (l ∘ nonzeroNegEquiv q) ∈ nonzeroCountSet q d ↔ l ∈ nonzeroCountSet q d := by
  simp only [mem_nonzeroCountSet_iff, Function.comp_apply]
  rw [(nonzeroNegEquiv q).sum_comp l]

private lemma deFinettiKappa_comp_neg (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    deFinettiKappa q μ (l ∘ nonzeroNegEquiv q) = star (deFinettiKappa q μ l) := by
  rw [deFinettiKappa_def, deFinettiKappa_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply]
  rw [← (nonzeroNegEquiv q).prod_comp
    (fun k ↦ (simplexCharFun q p.weights k.1) ^ (l (nonzeroNegEquiv q k)))]
  change (∏ k, (simplexCharFun q p.weights (-k.1)) ^
      (l (nonzeroNegEquiv q (nonzeroNegEquiv q k)))) =
    star (∏ k, (simplexCharFun q p.weights k.1) ^ (l k))
  rw [star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnn : nonzeroNegEquiv q (nonzeroNegEquiv q k) = k := Subtype.ext (neg_neg k.1)
  rw [hnn, star_pow, ← simplexCharFun_neg]

private lemma mvKrawtchouk_comp_neg (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℕ) :
    mvKrawtchouk q (l ∘ nonzeroNegEquiv q) m = star (mvKrawtchouk q l m) := by
  have hren : MvPolynomial.rename (nonzeroNegEquiv q) (krawtchoukGenFun q m) =
      MvPolynomial.map (starRingEnd ℂ) (krawtchoukGenFun q m) := by
    rw [krawtchoukGenFun_def, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [map_pow, map_add, map_one, map_sum, map_mul, MvPolynomial.rename_X,
      MvPolynomial.rename_C, MvPolynomial.map_X, MvPolynomial.map_C]
    rw [← (nonzeroNegEquiv q).sum_comp (fun k ↦ MvPolynomial.X (nonzeroNegEquiv q k) *
      MvPolynomial.C (rootOfUnityPow q (k.1 * j)))]
    refine congrArg (· ^ m j) (congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
    have hnn : nonzeroNegEquiv q (nonzeroNegEquiv q k) = k := Subtype.ext (neg_neg k.1)
    rw [hnn, nonzeroNegEquiv, Equiv.coe_fn_mk, neg_mul, rootOfUnityPow_neg, Complex.star_def]
  have hdom : Finsupp.mapDomain (nonzeroNegEquiv q)
        (Finsupp.equivFunOnFinite.symm (l ∘ nonzeroNegEquiv q)) =
      Finsupp.equivFunOnFinite.symm l := by
    ext k; rw [Finsupp.mapDomain_equiv_apply]
    change l (nonzeroNegEquiv q ((nonzeroNegEquiv q).symm k)) = l k
    rw [Equiv.apply_symm_apply]
  rw [mvKrawtchouk_def, mvKrawtchouk_def,
    ← MvPolynomial.coeff_rename_mapDomain _ (nonzeroNegEquiv q).injective, hdom, hren,
    MvPolynomial.coeff_map, Complex.star_def]

private lemma deFinettiRealCountField_eq_finsetSum {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    deFinettiRealCountField q d α μ g m ω = ∑ l ∈ nonzeroCountSet q d,
      ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) *
        ((mvKrawtchouk q l m).re + (mvKrawtchouk q l m).im)) * g l ω := by
  rw [deFinettiRealCountField_apply, deFinettiCountField_apply]
  exact re_add_im_ofReal_inv_mul_sum _ _ _ _ _

private lemma sum_nonzeroCountSet_eq_zero_of_neg {q d : ℕ} [NeZero q]
    (f : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ)
    (hf : ∀ l ∈ nonzeroCountSet q d, f (l ∘ nonzeroNegEquiv q) = -f l) :
    ∑ l ∈ nonzeroCountSet q d, f l = 0 := by
  have hbij : ∑ l ∈ nonzeroCountSet q d, f (l ∘ nonzeroNegEquiv q) =
      ∑ l ∈ nonzeroCountSet q d, f l :=
    Finset.sum_bij (fun l _ ↦ l ∘ nonzeroNegEquiv q)
      (fun l hl ↦ (mem_nonzeroCountSet_comp_neg l).mpr hl)
      (fun _ _ _ _ h ↦ funext fun k ↦ by
        simpa [Function.comp_apply, nonzeroNegEquiv] using congrFun h (nonzeroNegEquiv q k))
      (fun l hl ↦ ⟨l ∘ nonzeroNegEquiv q, (mem_nonzeroCountSet_comp_neg l).mpr hl, by
        ext k; simp [nonzeroNegEquiv]⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hf, Finset.sum_neg_distrib] at hbij; linarith

/-- **Proposition `deFinetti:gaussian` (independence of real and imaginary count fields,
`GaussianCircle21SPARevision.tex:1300`)**: $(\Re g_m)$ and $(\Im g_n)$ are independent Gaussian
processes. -/
theorem indepFun_re_im_deFinettiCountField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) :
    ProbabilityTheory.IndepFun (fun ω m ↦ (deFinettiCountField q d α μ g m ω).re)
      (fun ω n ↦ (deFinettiCountField q d α μ g n ω).im) P := by
  simp_rw [deFinettiCountField_apply, re_ofReal_inv_mul_sum, im_ofReal_inv_mul_sum]
  refine indepFun_real_finsetSum_of_cov_eq_zero hg_ind hg_law _ _ _ _ fun m n ↦ ?_
  rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law]
  refine sum_nonzeroCountSet_eq_zero_of_neg _ fun l _ ↦ ?_
  have hκ : (deFinettiKappa q μ (l ∘ nonzeroNegEquiv q)).re = (deFinettiKappa q μ l).re := by
    rw [deFinettiKappa_comp_neg, Complex.star_def, Complex.conj_re]
  rw [mvKrawtchoukScale_comp_neg, hκ, mvKrawtchouk_comp_neg, mvKrawtchouk_comp_neg,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- `deFinettiRealCountField` is a real Gaussian process (`IsGaussianProcess`). -/
theorem deFinettiRealCountField_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) :
    ProbabilityTheory.IsGaussianProcess (deFinettiRealCountField q d α μ g) P :=
  (isGaussianProcess_real_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ nonzeroCountSet q d)
    _).congr fun m ↦ Filter.Eventually.of_forall fun ω ↦
      (deFinettiRealCountField_eq_finsetSum α μ g m ω).symm

/-- `deFinettiRealCountField` has mean zero. -/
theorem integral_deFinettiRealCountField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) (m : ZMod q → ℕ) :
    ∫ ω, deFinettiRealCountField q d α μ g m ω ∂P = 0 := by
  simp_rw [deFinettiRealCountField_eq_finsetSum]
  exact integral_real_finsetSum_stdGaussian_eq_zero hg_law _ _

/-- **Equation `spectral:002` (`GaussianCircle21SPARevision.tex:1302-1308`)**: covariance of
`deFinettiRealCountField` equals the multivariate Krawtchouk spectral expansion of
$(1 - \alpha) \widetilde{G}(m, n; \alpha)$. -/
theorem cov_deFinettiRealCountField (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0) (m n : ZMod q → ℕ) :
    ((∫ ω, deFinettiRealCountField q d α μ g m ω *
        deFinettiRealCountField q d α μ g n ω ∂P : ℝ) : ℂ) =
      ((q : ℂ) ^ d)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  let w : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ := fun l ↦
    mvKrawtchoukScale q d l / (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))
  have hw_neg (l : {k : ZMod q // k ≠ 0} → ℕ) : w (l ∘ nonzeroNegEquiv q) = w l := by
    simp only [w, mvKrawtchoukScale_comp_neg, deFinettiKappa_comp_neg, Complex.star_def,
      Complex.conj_re]
  have hc (l : {k : ZMod q // k ≠ 0} → ℕ) (hl : l ∈ nonzeroCountSet q d) :
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
        (mvKrawtchoukScale q d l : ℂ) = (w l : ℂ) := by
    have hκC : deFinettiKappa q μ l = ((deFinettiKappa q μ l).re : ℂ) :=
      Complex.ext rfl (hreal l hl)
    dsimp only [w]; (conv_lhs => rw [hκC]); push_cast; ring
  have hcov_re : ∫ ω, deFinettiRealCountField q d α μ g m ω *
      deFinettiRealCountField q d α μ g n ω ∂P =
      (∫ ω, deFinettiCountField q d α μ g m ω *
        star (deFinettiCountField q d α μ g n ω) ∂P).re := by
    simp_rw [deFinettiRealCountField_eq_finsetSum]
    rw [integral_finsetSum_mul_stdGaussian_real hg_ind hg_law,
      cov_deFinettiCountField q d hg_ind hg_law hα0 hα1 μ hreal m n]
    have him_zero : ∑ l ∈ nonzeroCountSet q d, w l *
        ((mvKrawtchouk q l m).re * (mvKrawtchouk q l n).im +
          (mvKrawtchouk q l m).im * (mvKrawtchouk q l n).re) = 0 := by
      refine sum_nonzeroCountSet_eq_zero_of_neg _ fun l _ ↦ ?_
      rw [hw_neg, mvKrawtchouk_comp_neg, mvKrawtchouk_comp_neg]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hpre : ((q : ℂ) ^ d)⁻¹ = ((((q : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hpre, Complex.re_ofReal_mul, Complex.re_sum]
    calc ∑ l ∈ nonzeroCountSet q d, _
        = ∑ l ∈ nonzeroCountSet q d,
            (((q : ℝ) ^ d)⁻¹ * ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
                (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m *
              star (mvKrawtchouk q l n)).re +
              ((q : ℝ) ^ d)⁻¹ * (w l * ((mvKrawtchouk q l m).re * (mvKrawtchouk q l n).im +
                (mvKrawtchouk q l m).im * (mvKrawtchouk q l n).re))) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hκ_pos : 0 < 1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re) := by
            have hre := (Complex.re_le_norm _).trans (norm_deFinettiKappa_le_one q μ l)
            linarith [mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr hre)]
          have hw_nn : 0 ≤ w l := div_nonneg (mvKrawtchoukScale_pos q d l).le hκ_pos.le
          have hsq' : (Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt ((q : ℝ) ^ d))⁻¹ *
              (Real.sqrt (w l) * Real.sqrt (w l)) = ((q : ℝ) ^ d)⁻¹ * w l := by
            rw [← mul_inv, Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d),
              Real.mul_self_sqrt hw_nn]
          rw [mul_assoc _ (mvKrawtchouk q l m), hc l hl, mul_assoc, Complex.re_ofReal_mul,
            Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
          trans ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt ((q : ℝ) ^ d))⁻¹ *
              (Real.sqrt (w l) * Real.sqrt (w l))) *
              (((mvKrawtchouk q l m).re + (mvKrawtchouk q l m).im) *
                ((mvKrawtchouk q l n).re + (mvKrawtchouk q l n).im))
          · dsimp only [w]; ring
          · dsimp only [w] at hsq' ⊢; rw [hsq']; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          him_zero, mul_zero, add_zero]
  have hcov_im : (∫ ω, deFinettiCountField q d α μ g m ω *
      star (deFinettiCountField q d α μ g n ω) ∂P).im = 0 := by
    rw [cov_deFinettiCountField q d hg_ind hg_law hα0 hα1 μ hreal m n]
    have hpre : ((q : ℂ) ^ d)⁻¹ = ((((q : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hpre, Complex.im_ofReal_mul, Complex.im_sum]
    refine mul_eq_zero_of_right _ (sum_nonzeroCountSet_eq_zero_of_neg _ fun l hl ↦ ?_)
    have hc' := (hc _ ((mem_nonzeroCountSet_comp_neg l).mpr hl)).trans
      (congrArg Complex.ofReal (hw_neg l))
    rw [mul_assoc _ (mvKrawtchouk q (l ∘ nonzeroNegEquiv q) m), mul_assoc _ (mvKrawtchouk q l m),
      hc l hl, hc', Complex.im_ofReal_mul, Complex.im_ofReal_mul, mvKrawtchouk_comp_neg,
      mvKrawtchouk_comp_neg, star_star, Complex.mul_im, Complex.mul_im]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hcov_re, ← cov_deFinettiCountField q d hg_ind hg_law hα0 hα1 μ hreal m n]
  exact Complex.ext rfl hcov_im.symm

end deFinettiReal

/-! ### 5. Unconditional Non-Vacuity Witnesses on `Measure.pi` -/

/-- Unconditional non-vacuous witness for **Proposition `complextoreal:00`** on
$q = 3, d = 2, \alpha = 1/2$ with canonical i.i.d. $\mathcal{N}(0, 1)$ coordinates on
`Measure.pi`. -/
theorem complextoreal_real_witness :
    let q : ℕ := 3; let d : ℕ := 2; let α : ℝ := 1 / 2
    let ρ : (Fin d → ZMod q) → ℝ := fun r ↦ if r = 0 then 1 else 0
    let Ω := (Fin d → ZMod q) → ℝ
    let P : Measure Ω := Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    let g : (Fin d → ZMod q) → Ω → ℝ := fun r ω ↦ ω r
    ProbabilityTheory.IndepFun (fun ω x ↦ (spectralGaussianField α ρ g x ω).re)
        (fun ω y ↦ (spectralGaussianField α ρ g y ω).im) P ∧
      ProbabilityTheory.IsGaussianProcess (realHartleyGaussianField α ρ g) P ∧
      (∀ x y, ∫ ω, realHartleyGaussianField α ρ g x ω * realHartleyGaussianField α ρ g y ω ∂P =
        (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).re) ∧
      (∀ x y, (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y).re =
        ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ *
          hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r)) := by
  intro q d α ρ Ω P g
  have hρ : ∀ r, |ρ r| ≤ 1 := fun r ↦ by dsimp only [ρ]; split_ifs <;> norm_num
  have hρ_even : ∀ r, ρ (-r) = ρ r := fun r ↦ by dsimp only [ρ]; simp
  exact ⟨indepFun_re_im_spectralGaussianField gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_even,
    realHartleyGaussianField_isGaussianProcess gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw α ρ,
    fun x y ↦ cov_realHartleyGaussianField gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_even x y,
    fun x y ↦ killedGreenSpectral_re_eq_hartley α hρ_even x y⟩

/-- Unconditional non-vacuous asymmetric witness for **Proposition `complextoreal:01`** on
$q = 3, d = 2, \alpha = 1/2$ with non-real Hermitian eigenvalues $\rho_r = \theta_1^{r_0 + r_1}$ on
`Measure.pi`. -/
theorem complextoreal_asymmetric_witness :
    let q : ℕ := 3; let d : ℕ := 2; let α : ℝ := 1 / 2
    let ρ : (Fin d → ZMod q) → ℂ := fun r ↦ rootOfUnityPow q (r 0 + r 1)
    let Ω := (Fin d → ZMod q) → ℝ
    let P : Measure Ω := Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    let g : (Fin d → ZMod q) → Ω → ℝ := fun r ω ↦ ω r
    (ρ ![1, 0]).im ≠ 0 ∧
      ProbabilityTheory.IndepFun (fun ω x ↦ (complexFieldPlus α ρ g x ω).re)
        (fun ω y ↦ (complexFieldPlus α ρ g y ω).im) P ∧
      ProbabilityTheory.IndepFun (fun ω x ↦ (complexFieldMinus α ρ g x ω).re)
        (fun ω y ↦ (complexFieldMinus α ρ g y ω).im) P ∧
      ProbabilityTheory.IsGaussianProcess (realFieldPlus α ρ g) P ∧
      ProbabilityTheory.IsGaussianProcess (realFieldMinus α ρ g) P ∧
      (∀ x y, ∫ ω, realFieldMinus α ρ g x ω * realFieldPlus α ρ g y ω ∂P =
        (killedGreenSpectral α ρ x y).re) ∧
      (∀ x y, ∫ ω, realFieldPlus α ρ g x ω * realFieldMinus α ρ g y ω ∂P =
        (killedGreenSpectral α ρ y x).re) := by
  intro q d α ρ Ω P g
  have hρ : ∀ r, ‖ρ r‖ ≤ 1 := fun r ↦ by rw [norm_rootOfUnityPow]
  have hρ_herm : ∀ r, star (ρ (-r)) = ρ r := fun r ↦ by
    dsimp only [ρ]; rw [Pi.neg_apply, Pi.neg_apply, ← neg_add, rootOfUnityPow_neg, star_star]
  have him : (ρ ![1, 0]).im ≠ 0 := by
    dsimp only [ρ]
    rw [show (![1, 0] : Fin 2 → ZMod 3) 0 + (![1, 0] : Fin 2 → ZMod 3) 1 = (1 : ZMod 3) by decide,
      rootOfUnityPow_im, show (1 : ZMod 3).val = 1 by decide, Nat.cast_one]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  exact ⟨him,
    indepFun_re_im_complexFieldPlus gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_herm,
    indepFun_re_im_complexFieldMinus gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_herm,
    realFieldPlus_isGaussianProcess gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw α ρ,
    realFieldMinus_isGaussianProcess gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw α ρ,
    fun x y ↦ cov_realFieldMinus_realFieldPlus gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_herm x y,
    fun x y ↦ cov_realFieldPlus_realFieldMinus gaussianReal_pi_iIndepFun gaussianReal_pi_hasLaw
      (by norm_num) (by norm_num) hρ hρ_herm x y⟩

end

end Papers.arxiv_2602_19469
