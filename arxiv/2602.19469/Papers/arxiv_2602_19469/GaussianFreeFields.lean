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

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
public import Papers.arxiv_2602_19469.TorusAndContinuousWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Gaussian Free Fields on $\mathbb{Z}_q^d$, Count Space, and the Torus $\mathbb{T}^d$

Formalizes discrete Gaussian free fields from Section 4 (`GFFSection`, lines 930–1361:
`fielddef:00`, `spectral:05`, `deFinetti:gaussian`, `strong:a00`, `strong:0000`, `spectral:002`,
`evlemma:01`, `GN:00`, `sg:00`, plus the simple mixing Example at lines 1269–1279 and orbit
grouping at lines 1341–1350, alongside Fourier-inversion and Hamming-shell helper results) of
Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `gaussianReal_pi_iIndepFun`, `gaussianReal_pi_hasLaw`, `gaussianReal_infinitePi_iIndepFun`,
  `gaussianReal_infinitePi_hasLaw`: canonical non-vacuity realizations of i.i.d. $\mathcal{N}(0,1)$
  families on `Measure.pi` and `Measure.infinitePi`.
- `simpleGaussianField`, `cov_simpleGaussianField`,
  `cov_simpleGaussianField_eq_killedGreenSpectral`: simple mixing Example (lines 1269–1279).
- `spectralGaussianField`, `cov_spectralGaussianField`, `whiteFourierField`,
  `spectralGaussianField_fourier_inversion`, `spectralGaussianField_equivalence`: Proposition
  `fielddef:00` (`spectral:05`) and Fourier inversion correspondence.
- `hammingShellField`, `cov_hammingShellField`, `sum_hammingNorm_rootOfUnityPow_two`: Hamming
  shell orthogonality and $q = 2$ multivariate Krawtchouk shell identity.
- `deFinettiCountField`, `evlemma_half_pgfl`, `deFinettiCountField_eq_negBinom`,
  `cov_deFinettiCountField`, `cov_deFinettiCountField_eq_fiber_avg_killedGreenSpectral`:
  Proposition `deFinetti:gaussian` (`strong:a00`, `strong:0000`, `evlemma:01`, `spectral:002`).
- `killedGreenSpectral_eq_expectation_prod`, `hammingShellField_two_eq_powersetCard`: repaired
  Remark `GN:00` (lines 1329–1339), orbit grouping (`spectral:05aA`, lines 1341–1351), and
  $q = 2$ spin-glass sum `sg:00`.

## Source correspondence

- `GaussianCircle21SPARevision.tex` Section 4 lines 930–1361 (`\label{GFFSection}`,
  `\label{GN:00}` at lines 1329–1339).

## Formalization notes

- Lines 1331–1337 (`GaussianCircle21SPARevision.tex`) omit $q^{-d}$, index
  $r[k]$ instead of $l_r[k]$, and replace $\prod_i \sum_k Y_k \theta_1^{(x_i - y_i)k}$ with
  $(\sum_k Y_k \theta_1^{x_k - y_k})^d$; formalized with the exact product and $q^{-d}$
  normalization.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ProbabilityTheory ENNReal
open MeasureTheory Convexity

public section

/-! ### 1. Canonical Gaussian Realizations and Finite-Sum Helpers -/

/-- Canonical realization of finitely many i.i.d. standard real Gaussian variables on
`Measure.pi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)`: coordinate projections are
mutually independent. -/
theorem gaussianReal_pi_iIndepFun {ι : Type*} [Fintype ι] :
    ProbabilityTheory.iIndepFun (fun (r : ι) (ω : ι → ℝ) ↦ ω r)
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Canonical realization of finitely many i.i.d. standard real Gaussian variables on
`Measure.pi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)`: each coordinate has law
`gaussianReal 0 1`. -/
theorem gaussianReal_pi_hasLaw {ι : Type*} [Fintype ι] (r : ι) :
    ProbabilityTheory.HasLaw (fun ω : ι → ℝ ↦ ω r)
      (ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
  (MeasureTheory.measurePreserving_eval
    (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) r).hasLaw

/-- Canonical realization of an arbitrary-index family of i.i.d. standard real Gaussian variables on
`Measure.infinitePi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)`: coordinate projections are
mutually independent. -/
theorem gaussianReal_infinitePi_iIndepFun {ι : Type*} :
    ProbabilityTheory.iIndepFun (fun (r : ι) (ω : ι → ℝ) ↦ ω r)
      (Measure.infinitePi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

/-- Canonical realization of an arbitrary-index family of i.i.d. standard real Gaussian variables on
`Measure.infinitePi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)`: each coordinate has law
`gaussianReal 0 1`. -/
theorem gaussianReal_infinitePi_hasLaw {ι : Type*} (r : ι) :
    ProbabilityTheory.HasLaw (fun ω : ι → ℝ ↦ ω r)
      (ProbabilityTheory.gaussianReal 0 1)
      (Measure.infinitePi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) :=
  ⟨(measurable_pi_apply r).aemeasurable, Measure.infinitePi_map_eval _ r⟩

private lemma prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))).trans
        ((one_mul _).trans_le (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))))

private lemma ofReal_sqrt_mul_star {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a : ℂ) * star (Real.sqrt a : ℂ) = (a : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

private lemma ofReal_inv_sqrt_mul_star {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a : ℂ)⁻¹ * star ((Real.sqrt a : ℂ)⁻¹) = (a : ℂ)⁻¹ := by
  rw [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

private lemma integral_eq_zero_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P) :
    ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq, ProbabilityTheory.integral_id_gaussianReal]

private lemma integral_complex_eq_zero_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P) :
    ∫ ω, (X ω : ℂ) ∂P = 0 := by
  rw [integral_complex_ofReal, integral_eq_zero_of_hasLaw_stdGaussian hX, Complex.ofReal_zero]

lemma integral_sq_eq_one_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hvar : ProbabilityTheory.variance X P = 1 := by
    rw [hX.variance_eq, ProbabilityTheory.variance_id_gaussianReal]; norm_num
  rw [← ProbabilityTheory.variance_of_integral_eq_zero hX.aemeasurable
    (integral_eq_zero_of_hasLaw_stdGaussian hX), hvar]

lemma integral_mul_eq_zero_of_indep_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [hXY.integral_fun_mul_eq_mul_integral hX.aemeasurable.aestronglyMeasurable
      hY.aemeasurable.aestronglyMeasurable,
    integral_eq_zero_of_hasLaw_stdGaussian hX, zero_mul]

/-- An independent family of real $\mathcal{N}(0, 1)$ variables forms a Gaussian process. -/
theorem iIndepFun_stdGaussian_isGaussianProcess {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P) :
    ProbabilityTheory.IsGaussianProcess g P where
  hasGaussianLaw I :=
    ProbabilityTheory.iIndepFun.hasGaussianLaw (fun r : I ↦ (hg_law r.1).hasGaussianLaw)
      (hg_ind.precomp Subtype.val_injective)

/-- Any field defined as a finite complex-linear combination of independent real $\mathcal{N}(0, 1)$
variables is a complex-valued Gaussian process (`IsGaussianProcess` over `ℝ`). -/
theorem isGaussianProcess_finsetSum_stdGaussian {Ω ι T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : T → Finset ι) (c : T → ι → ℂ) :
    ProbabilityTheory.IsGaussianProcess (fun t ω ↦ ∑ r ∈ S t, c t r * (g r ω : ℂ)) P := by
  refine (iIndepFun_stdGaussian_isGaussianProcess hg_ind hg_law).of_isGaussianProcess fun t ↦ ?_
  refine ⟨S t,
    { toFun := fun x ↦ ∑ r : S t, c t r.1 * (x r : ℂ)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring },
    fun ω ↦ by
      simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_coe_sort (S t)]; rfl⟩

/-- Any finite complex-linear combination of centered real $\mathcal{N}(0, 1)$ variables has
mean zero. -/
theorem integral_finsetSum_stdGaussian_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (c : ι → ℂ) :
    ∫ ω, (∑ r ∈ S, c r * (g r ω : ℂ)) ∂P = 0 := by
  have hint : ∀ r ∈ S, Integrable (fun ω ↦ c r * (g r ω : ℂ)) P :=
    fun r _ ↦ (hg_law r).hasGaussianLaw.integrable.ofReal.const_mul (c r)
  rw [integral_finsetSum S hint]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [integral_const_mul, integral_complex_eq_zero_of_hasLaw_stdGaussian (hg_law r), mul_zero]

/-- General complex covariance formula for finite linear combinations of independent real
$\mathcal{N}(0, 1)$ variables across arbitrary index sets `S, T : Finset ι`. -/
theorem integral_finsetSum_mul_star_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S T : Finset ι) (c c' : ι → ℂ) :
    ∫ ω, (∑ r ∈ S, c r * (g r ω : ℂ)) * star (∑ s ∈ T, c' s * (g s ω : ℂ)) ∂P =
      ∑ r ∈ S ∩ T, c r * star (c' r) := by
  have hint (r s : ι) :
      Integrable (fun ω ↦ (c r * star (c' s)) * ((g r ω * g s ω : ℝ) : ℂ)) P :=
    ((hg_law r).hasGaussianLaw.memLp_two.integrable_mul
      (hg_law s).hasGaussianLaw.memLp_two).ofReal.const_mul _
  have hrew (ω : Ω) : (∑ r ∈ S, c r * (g r ω : ℂ)) * star (∑ s ∈ T, c' s * (g s ω : ℂ)) =
      ∑ r ∈ S, ∑ s ∈ T, (c r * star (c' s)) * ((g r ω * g s ω : ℝ) : ℂ) := by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  simp_rw [hrew]
  rw [integral_finsetSum S fun r _ ↦ integrable_finsetSum T fun s _ ↦ hint r s]
  have hrow (r : ι) :
      (∫ ω, (∑ s ∈ T, (c r * star (c' s)) * ((g r ω * g s ω : ℝ) : ℂ)) ∂P) =
        if r ∈ T then c r * star (c' r) else 0 := by
    rw [integral_finsetSum T fun s _ ↦ hint r s]
    have hdiag (s : ι) :
        (∫ ω, (c r * star (c' s)) * ((g r ω * g s ω : ℝ) : ℂ) ∂P) =
          if s = r then c r * star (c' r) else 0 := by
      rw [integral_const_mul, integral_complex_ofReal]
      by_cases hsr : s = r
      · subst hsr; simp [← sq, integral_sq_eq_one_of_hasLaw_stdGaussian (hg_law s)]
      · rw [integral_mul_eq_zero_of_indep_stdGaussian (hg_ind.indepFun (Ne.symm hsr))
            (hg_law r) (hg_law s), Complex.ofReal_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
    rw [Finset.sum_congr rfl fun s _ ↦ hdiag s, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl fun r _ ↦ hrow r, Finset.sum_ite_mem, Finset.inter_comm]

/-- Specialization of `integral_finsetSum_mul_star_stdGaussian` to a common index set `S`. -/
theorem integral_finsetSum_mul_star_stdGaussian_self {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (c c' : ι → ℂ) :
    ∫ ω, (∑ r ∈ S, c r * (g r ω : ℂ)) * star (∑ s ∈ S, c' s * (g s ω : ℂ)) ∂P =
      ∑ r ∈ S, c r * star (c' r) := by
  classical
  simpa using integral_finsetSum_mul_star_stdGaussian hg_ind hg_law S S c c'

/-! ### 2. Simple mixing Example (`GaussianCircle21SPARevision.tex:1269-1279`) -/

/-- Simple Gaussian free field from the uniform mixing Example
(`GaussianCircle21SPARevision.tex:1276`):
$g_x = \sqrt{1 - \alpha}\,g^*_x + \sqrt{\alpha / q^d}\,g^*_\emptyset$. -/
noncomputable def simpleGaussianField {q d : ℕ} {Ω : Type*}
    (gStar : (Fin d → ZMod q) → Ω → ℝ) (gEmpty : Ω → ℝ) (α : ℝ)
    (x : Fin d → ZMod q) (ω : Ω) : ℝ :=
  Real.sqrt (1 - α) * gStar x ω + Real.sqrt (α / (q : ℝ) ^ d) * gEmpty ω

theorem simpleGaussianField_def {q d : ℕ} {Ω : Type*}
    (gStar : (Fin d → ZMod q) → Ω → ℝ) (gEmpty : Ω → ℝ) (α : ℝ) :
    simpleGaussianField gStar gEmpty α = fun x ω ↦
      Real.sqrt (1 - α) * gStar x ω + Real.sqrt (α / (q : ℝ) ^ d) * gEmpty ω := (rfl)

@[simp]
theorem simpleGaussianField_apply {q d : ℕ} {Ω : Type*}
    (gStar : (Fin d → ZMod q) → Ω → ℝ) (gEmpty : Ω → ℝ) (α : ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    simpleGaussianField gStar gEmpty α x ω =
      Real.sqrt (1 - α) * gStar x ω + Real.sqrt (α / (q : ℝ) ^ d) * gEmpty ω := (rfl)

/-- `simpleGaussianField` is a real Gaussian process (`IsGaussianProcess`). -/
theorem simpleGaussianField_isGaussianProcess {q d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gStar : (Fin d → ZMod q) → Ω → ℝ} {gEmpty : Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun (fun o ↦ Option.elim o gEmpty gStar) P)
    (hgStar_law : ∀ x, ProbabilityTheory.HasLaw (gStar x) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgEmpty_law : ProbabilityTheory.HasLaw gEmpty (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) :
    ProbabilityTheory.IsGaussianProcess (simpleGaussianField gStar gEmpty α) P := by
  have hlaw : ∀ o : Option (Fin d → ZMod q),
      ProbabilityTheory.HasLaw (Option.elim o gEmpty gStar) (ProbabilityTheory.gaussianReal 0 1) P
    | none => hgEmpty_law
    | some x => hgStar_law x
  refine (iIndepFun_stdGaussian_isGaussianProcess hg_ind hlaw).of_isGaussianProcess fun x ↦ ?_
  classical
  refine ⟨{some x, none},
    { toFun := fun v ↦ Real.sqrt (1 - α) * v ⟨some x, by simp⟩ +
        Real.sqrt (α / (q : ℝ) ^ d) * v ⟨none, by simp⟩
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
    fun ω ↦ by simp [simpleGaussianField_apply]⟩

/-- Each marginal `simpleGaussianField gStar gEmpty α x` has a Gaussian law. -/
theorem simpleGaussianField_hasGaussianLaw {q d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gStar : (Fin d → ZMod q) → Ω → ℝ} {gEmpty : Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun (fun o ↦ Option.elim o gEmpty gStar) P)
    (hgStar_law : ∀ x, ProbabilityTheory.HasLaw (gStar x) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgEmpty_law : ProbabilityTheory.HasLaw gEmpty (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (x : Fin d → ZMod q) :
    ProbabilityTheory.HasGaussianLaw (simpleGaussianField gStar gEmpty α x) P :=
  (simpleGaussianField_isGaussianProcess hg_ind hgStar_law hgEmpty_law α).hasGaussianLaw_eval x

/-- `simpleGaussianField` has mean zero. -/
theorem integral_simpleGaussianField {q d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gStar : (Fin d → ZMod q) → Ω → ℝ} {gEmpty : Ω → ℝ}
    (hgStar_law : ∀ x, ProbabilityTheory.HasLaw (gStar x) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgEmpty_law : ProbabilityTheory.HasLaw gEmpty (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (x : Fin d → ZMod q) :
    ∫ ω, simpleGaussianField gStar gEmpty α x ω ∂P = 0 := by
  simp_rw [simpleGaussianField_apply]
  rw [integral_add ((hgStar_law x).hasGaussianLaw.integrable.const_mul _)
      (hgEmpty_law.hasGaussianLaw.integrable.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_eq_zero_of_hasLaw_stdGaussian (hgStar_law x),
    integral_eq_zero_of_hasLaw_stdGaussian hgEmpty_law, mul_zero, mul_zero, add_zero]

/-- **Simple mixing Example (`GaussianCircle21SPARevision.tex:1269-1279`)**: covariance of
`simpleGaussianField` equals $(1 - \alpha)\delta_{xy} + \alpha q^{-d}$. -/
theorem cov_simpleGaussianField {q d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gStar : (Fin d → ZMod q) → Ω → ℝ} {gEmpty : Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun (fun o ↦ Option.elim o gEmpty gStar) P)
    (hgStar_law : ∀ x, ProbabilityTheory.HasLaw (gStar x) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgEmpty_law : ProbabilityTheory.HasLaw gEmpty (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Fin d → ZMod q) :
    ∫ ω, simpleGaussianField gStar gEmpty α x ω *
        simpleGaussianField gStar gEmpty α y ω ∂P =
      (if x = y then 1 - α else 0) + α / (q : ℝ) ^ d := by
  let a : ℝ := Real.sqrt (1 - α); let b : ℝ := Real.sqrt (α / (q : ℝ) ^ d)
  have hint (f₁ f₂ : Ω → ℝ) (h₁ : ProbabilityTheory.HasGaussianLaw f₁ P)
      (h₂ : ProbabilityTheory.HasGaussianLaw f₂ P) (c : ℝ) :
      Integrable (fun ω ↦ c * (f₁ ω * f₂ ω)) P :=
    (h₁.memLp_two.integrable_mul h₂.memLp_two).const_mul c
  have h1 := hint (gStar x) (gStar y)
    (hgStar_law x).hasGaussianLaw (hgStar_law y).hasGaussianLaw (a ^ 2)
  have h2 := hint (gStar x) gEmpty
    (hgStar_law x).hasGaussianLaw hgEmpty_law.hasGaussianLaw (a * b)
  have h3 := hint gEmpty (gStar y)
    hgEmpty_law.hasGaussianLaw (hgStar_law y).hasGaussianLaw (a * b)
  have h4 := hint gEmpty gEmpty hgEmpty_law.hasGaussianLaw hgEmpty_law.hasGaussianLaw (b ^ 2)
  have h12 : Integrable (fun ω ↦
      a ^ 2 * (gStar x ω * gStar y ω) + a * b * (gStar x ω * gEmpty ω)) P := h1.add h2
  have h34 : Integrable (fun ω ↦
      a * b * (gEmpty ω * gStar y ω) + b ^ 2 * (gEmpty ω * gEmpty ω)) P := h3.add h4
  have hexp (ω : Ω) : simpleGaussianField gStar gEmpty α x ω *
        simpleGaussianField gStar gEmpty α y ω =
      ((a ^ 2 * (gStar x ω * gStar y ω) + a * b * (gStar x ω * gEmpty ω)) +
        (a * b * (gEmpty ω * gStar y ω) + b ^ 2 * (gEmpty ω * gEmpty ω))) := by
    simp only [simpleGaussianField_apply, a, b]; ring
  simp_rw [hexp]; rw [integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
  have hxE : ProbabilityTheory.IndepFun (gStar x) gEmpty P :=
    hg_ind.indepFun (by simp : (some x : Option (Fin d → ZMod q)) ≠ none)
  have hEy : ProbabilityTheory.IndepFun gEmpty (gStar y) P :=
    hg_ind.indepFun (by simp : (none : Option (Fin d → ZMod q)) ≠ some y)
  have hi2 : ∫ ω, a * b * (gStar x ω * gEmpty ω) ∂P = 0 := by
    rw [integral_const_mul,
      integral_mul_eq_zero_of_indep_stdGaussian hxE (hgStar_law x) hgEmpty_law, mul_zero]
  have hi3 : ∫ ω, a * b * (gEmpty ω * gStar y ω) ∂P = 0 := by
    rw [integral_const_mul,
      integral_mul_eq_zero_of_indep_stdGaussian hEy hgEmpty_law (hgStar_law y), mul_zero]
  have hi4 : ∫ ω, b ^ 2 * (gEmpty ω * gEmpty ω) ∂P = α / (q : ℝ) ^ d := by
    rw [integral_const_mul]; simp_rw [← sq, integral_sq_eq_one_of_hasLaw_stdGaussian hgEmpty_law]
    rw [mul_one]; exact Real.sq_sqrt (div_nonneg hα0 (pow_nonneg (Nat.cast_nonneg q) d))
  have hi1 : ∫ ω, a ^ 2 * (gStar x ω * gStar y ω) ∂P = if x = y then 1 - α else 0 := by
    rw [integral_const_mul]
    by_cases hxy : x = y
    · subst hxy; simp [a, ← sq, integral_sq_eq_one_of_hasLaw_stdGaussian (hgStar_law x),
        Real.sq_sqrt (sub_nonneg.mpr hα1)]
    · have hxy_ind : ProbabilityTheory.IndepFun (gStar x) (gStar y) P :=
        hg_ind.indepFun (by simpa using hxy : (some x : Option (Fin d → ZMod q)) ≠ some y)
      rw [integral_mul_eq_zero_of_indep_stdGaussian hxy_ind (hgStar_law x) (hgStar_law y), mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  rw [hi1, hi2, hi3, hi4]; ring

/-- Connection between `simpleGaussianField` covariance and `killedGreenSpectral` for the
uniform walk $\rho_r = \delta_{r, 0}$ (`Ex:1`,
`GaussianCircle21SPARevision.tex:555-560, 1272`). -/
theorem cov_simpleGaussianField_eq_killedGreenSpectral {q d : ℕ} [NeZero q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gStar : (Fin d → ZMod q) → Ω → ℝ} {gEmpty : Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun (fun o ↦ Option.elim o gEmpty gStar) P)
    (hgStar_law : ∀ x, ProbabilityTheory.HasLaw (gStar x) (ProbabilityTheory.gaussianReal 0 1) P)
    (hgEmpty_law : ProbabilityTheory.HasLaw gEmpty (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x y : Fin d → ZMod q) :
    ((∫ ω, simpleGaussianField gStar gEmpty α x ω *
        simpleGaussianField gStar gEmpty α y ω ∂P : ℝ) : ℂ) =
      killedGreenSpectral α (fun r : Fin d → ZMod q ↦ if r = 0 then (1 : ℂ) else 0) x y := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1αC : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (ne_of_gt hα1)
  rw [cov_simpleGaussianField hg_ind hgStar_law hgEmpty_law hα0 hα1.le x y, killedGreenSpectral_def]
  have hterm (r : Fin d → ZMod q) :
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - if r = 0 then (1 : ℂ) else 0))⁻¹ *
          rootOfUnityPow q (innerZMod (x - y) r) =
        ((1 - α : ℝ) : ℂ) * rootOfUnityPow q (innerZMod (x - y) r) +
          if r = 0 then (α : ℂ) else 0 := by
    by_cases hr : r = 0
    · subst hr; simp [Complex.ofReal_sub]
    · simp only [hr, reduceIte, sub_zero, mul_one, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_one]
      have hsum : 1 + (α : ℂ) / (1 - (α : ℂ)) = (1 - (α : ℂ))⁻¹ := by field_simp [h1αC]; ring
      rw [hsum, inv_inv]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte,
    ← Finset.mul_sum, sum_rootOfUnity_inner_eq_ite]
  by_cases hxy : x = y
  · subst hxy; simp [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]; field_simp [hq]
  · simp [hxy, sub_ne_zero.mpr hxy, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring


/-! ### 3. General Spectral Field (`spectral:05`) and Fourier Correspondence -/

/-- Spectral Gaussian free field on $\mathbb{Z}_q^d$ from **Proposition `fielddef:00`**
(`spectral:05`, `GaussianCircle21SPARevision.tex:971-977`):
$g_x = q^{-d/2} \sum_{r \in \mathbb{Z}_q^d}
\big(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big)^{-1/2} \theta_1^{x \cdot r} \mathfrak{g}_r$. -/
noncomputable def spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
    (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
      rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ)

theorem spectralGaussianField_def {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) :
    spectralGaussianField α ρ g = fun x ω ↦ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := (rfl)

@[simp]
theorem spectralGaussianField_apply {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    spectralGaussianField α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := (rfl)

/-- White-noise Fourier field $g^*_y = \sum_{r \in \mathbb{Z}_q^d} \theta_1^{y \cdot r}
\mathfrak{g}_r$ (cf. `GaussianCircle21SPARevision.tex:971-977, 1932`). -/
noncomputable def whiteFourierField {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (y : Fin d → ZMod q) (ω : Ω) : ℂ :=
  ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod y r) * (g r ω : ℂ)

theorem whiteFourierField_def {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) :
    whiteFourierField g = fun y ω ↦
      ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod y r) * (g r ω : ℂ) := (rfl)

@[simp]
theorem whiteFourierField_apply {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (y : Fin d → ZMod q) (ω : Ω) :
    whiteFourierField g y ω =
      ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod y r) * (g r ω : ℂ) := (rfl)

private lemma spectralGaussianField_eq_finsetSum {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    spectralGaussianField α ρ g x ω = ∑ r : Fin d → ZMod q,
      ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r)) * (g r ω : ℂ) := by
  rw [spectralGaussianField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- `spectralGaussianField` is a complex-valued Gaussian process (`IsGaussianProcess`). -/
theorem spectralGaussianField_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) :
    ProbabilityTheory.IsGaussianProcess (spectralGaussianField α ρ g) P :=
  (isGaussianProcess_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ Finset.univ) _).congr
    fun x ↦ Filter.Eventually.of_forall fun ω ↦ (spectralGaussianField_eq_finsetSum α ρ g x ω).symm

/-- Each marginal `spectralGaussianField α ρ g x` has a Gaussian law. -/
theorem spectralGaussianField_hasGaussianLaw {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (x : Fin d → ZMod q) :
    ProbabilityTheory.HasGaussianLaw (spectralGaussianField α ρ g x) P :=
  (spectralGaussianField_isGaussianProcess hg_ind hg_law α ρ).hasGaussianLaw_eval x

/-- `whiteFourierField` is a complex-valued Gaussian process. -/
theorem whiteFourierField_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P) :
    ProbabilityTheory.IsGaussianProcess (whiteFourierField g) P :=
  (isGaussianProcess_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ Finset.univ)
    (fun y r ↦ rootOfUnityPow q (innerZMod y r))).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

/-- `spectralGaussianField` has mean zero. -/
theorem integral_spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (x : Fin d → ZMod q) :
    ∫ ω, spectralGaussianField α ρ g x ω ∂P = 0 := by
  simp_rw [spectralGaussianField_eq_finsetSum]
  exact integral_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

/-- `whiteFourierField` has mean zero. -/
theorem integral_whiteFourierField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (y : Fin d → ZMod q) : ∫ ω, whiteFourierField g y ω ∂P = 0 := by
  simp_rw [whiteFourierField_apply]
  exact integral_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

/-- **Proposition `fielddef:00` (`spectral:05`, `GaussianCircle21SPARevision.tex:968-985`)**: for
real eigenvalues `ρ` with `∀ r, |ρ r| ≤ 1` and `0 ≤ α < 1`, the covariance
$\mathbb{E}[g_x \overline{g_y}]$ of `spectralGaussianField` equals
$(1 - \alpha) G(x, y; \alpha) =$ `killedGreenSpectral`. -/
theorem cov_spectralGaussianField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (x y : Fin d → ZMod q) :
    ∫ ω, spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g y ω) ∂P =
      killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y := by
  simp_rw [spectralGaussianField_eq_finsetSum]
  rw [integral_finsetSum_mul_star_stdGaussian_self hg_ind hg_law Finset.univ,
    killedGreenSpectral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac_nn : 0 ≤ 1 + (α / (1 - α)) * (1 - ρ r) := add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr (abs_le.mp (hρ r)).2))
  have hq_sq := ofReal_inv_sqrt_mul_star (pow_nonneg (Nat.cast_nonneg q) d)
  have hlam_sq := ofReal_inv_sqrt_mul_star hfac_nn
  simp only [star_mul]
  calc _ = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * star ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹)) *
        (((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
          star ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹)) *
          (rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r)))) := by ring
    _ = _ := by
        rw [hq_sq, hlam_sq, ← rootOfUnityPow_sub, innerZMod_sub_left]; push_cast; rw [one_div]

private lemma sum_rootOfUnity_neg_inner_mul_sum {q d : ℕ} [NeZero q]
    (c : (Fin d → ZMod q) → ℂ) (r : Fin d → ZMod q) :
    ∑ x : Fin d → ZMod q, rootOfUnityPow q (-innerZMod x r) *
        ∑ s : Fin d → ZMod q, c s * rootOfUnityPow q (innerZMod x s) = (q : ℂ) ^ d * c r := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (s : Fin d → ZMod q) :
      ∑ x : Fin d → ZMod q,
        rootOfUnityPow q (-innerZMod x r) * (c s * rootOfUnityPow q (innerZMod x s)) =
        c s * ∑ x : Fin d → ZMod q, rootOfUnityPow q (innerZMod (s - r) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpow : rootOfUnityPow q (-innerZMod x r) * rootOfUnityPow q (innerZMod x s) =
        rootOfUnityPow q (innerZMod (s - r) x) := by
      rw [← rootOfUnityPow_add, innerZMod_comm x s, innerZMod_comm x r,
        ← innerZMod_neg_left, ← innerZMod_add_left]
      congr 2; abel
    rw [← hpow]; ring
  simp_rw [hterm, sum_rootOfUnity_inner_eq_ite]
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [sub_ne_zero.mpr hsr])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [sub_self, reduceIte]; ring

/-- Fourier inversion recovers the scaled white-noise variable from `spectralGaussianField`
(companion identity to `spectral:05`, `GaussianCircle21SPARevision.tex:971-977`). -/
theorem spectralGaussianField_fourier_inversion {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (r : Fin d → ZMod q) (ω : Ω) :
    (Real.sqrt ((q : ℝ) ^ d) : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ * (g r ω : ℂ) =
      ∑ x : Fin d → ZMod q,
        rootOfUnityPow q (-innerZMod x r) * spectralGaussianField α ρ g x ω := by
  have hq_pos : 0 < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d
  have hsqrt_ne : (Real.sqrt ((q : ℝ) ^ d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq_pos)
  have hrew (x : Fin d → ZMod q) : spectralGaussianField α ρ g x ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ s : Fin d → ZMod q,
        ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ s)) : ℂ)⁻¹ * (g s ω : ℂ)) *
          rootOfUnityPow q (innerZMod x s) := by
    rw [spectralGaussianField_apply]; exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by ring)
  simp_rw [hrew, mul_left_comm _ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹, ← Finset.mul_sum,
    sum_rootOfUnity_neg_inner_mul_sum]
  have hsq : ((q : ℂ) ^ d) = (Real.sqrt ((q : ℝ) ^ d) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hq_pos.le).symm
  rw [hsq]; field_simp [hsqrt_ne]

/-- Fourier inversion of `whiteFourierField` recovers `(g r ω : ℂ)`. -/
theorem whiteFourierField_fourier_inversion {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (r : Fin d → ZMod q) (ω : Ω) :
    (g r ω : ℂ) = ((q : ℂ) ^ d)⁻¹ *
      ∑ y : Fin d → ZMod q, rootOfUnityPow q (-innerZMod y r) * whiteFourierField g y ω := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hrew (y : Fin d → ZMod q) : whiteFourierField g y ω =
      ∑ s : Fin d → ZMod q, (g s ω : ℂ) * rootOfUnityPow q (innerZMod y s) := by
    rw [whiteFourierField_apply]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  simp_rw [hrew, sum_rootOfUnity_neg_inner_mul_sum, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- Expresses any linear combination of `whiteFourierField g y ω` directly in terms of
`spectralGaussianField α ρ g x ω` (companion Fourier correspondence for `spectral:05`,
`GaussianCircle21SPARevision.tex:971-977`, with $\theta_1^{y \cdot r}$ inside $\sum_r$). -/
theorem spectralGaussianField_equivalence {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (b : (Fin d → ZMod q) → ℂ) (ω : Ω) :
    ∑ y : Fin d → ZMod q, b y * whiteFourierField g y ω =
      ∑ y : Fin d → ZMod q, b y * ∑ r : Fin d → ZMod q,
        rootOfUnityPow q (innerZMod y r) *
          ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) / Real.sqrt ((q : ℝ) ^ d) : ℝ) : ℂ) *
          ∑ x : Fin d → ZMod q,
            rootOfUnityPow q (-innerZMod x r) * spectralGaussianField α ρ g x ω := by
  have hq_pos : 0 < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d
  have hsqrt_q : (Real.sqrt ((q : ℝ) ^ d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq_pos)
  refine Finset.sum_congr rfl fun y _ ↦ congrArg (b y * ·) ?_
  rw [whiteFourierField_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac_pos : 0 < 1 + (α / (1 - α)) * (1 - ρ r) := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le)
      (sub_nonneg.mpr (abs_le.mp (hρ r)).2)))
  have hsqrt_f : (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hfac_pos)
  rw [← spectralGaussianField_fourier_inversion α ρ g r ω, Complex.ofReal_div, div_eq_mul_inv]
  have hcancel :
      ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
        ((Real.sqrt ((q : ℝ) ^ d) : ℂ) *
          (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ * (g r ω : ℂ)) = (g r ω : ℂ) := by
    calc _ = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)) *
          ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
            (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹) * (g r ω : ℂ) := by ring
      _ = (g r ω : ℂ) := by rw [inv_mul_cancel₀ hsqrt_q, mul_inv_cancel₀ hsqrt_f, one_mul, one_mul]
  rw [mul_assoc (rootOfUnityPow q (innerZMod y r)), hcancel]

/-- Converse direction of the Fourier correspondence for `spectral:05`
(`GaussianCircle21SPARevision.tex:971-977`): `spectralGaussianField` expressed linearly in terms
of `whiteFourierField`. -/
theorem spectralGaussianField_eq_of_whiteFourierField {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    spectralGaussianField α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * (((q : ℂ) ^ d)⁻¹ * ∑ y : Fin d → ZMod q,
          rootOfUnityPow q (-innerZMod y r) * whiteFourierField g y ω) := by
  rw [spectralGaussianField_apply]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
    rw [← whiteFourierField_fourier_inversion g r ω])

/-! ### 4. Hamming-Weight Shells and Krawtchouk Orthogonal Identities -/

/-- Hamming-weight shell field
$S_m(x) = \sum_{r : |r| = m} \theta_1^{x \cdot r} \mathfrak{g}_r$
(cf. `sg:00` for $q = 2$ at `GaussianCircle21SPARevision.tex:1351-1357`). -/
noncomputable def hammingShellField {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (m : ℕ) (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ hammingNorm r = m),
    rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ)

theorem hammingShellField_def {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (m : ℕ) :
    hammingShellField g m = fun x ω ↦ ∑ r ∈ Finset.univ.filter
      (fun r : Fin d → ZMod q ↦ hammingNorm r = m),
      rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := (rfl)

@[simp]
theorem hammingShellField_apply {q d : ℕ} [NeZero q] {Ω : Type*}
    (g : (Fin d → ZMod q) → Ω → ℝ) (m : ℕ) (x : Fin d → ZMod q) (ω : Ω) :
    hammingShellField g m x ω = ∑ r ∈ Finset.univ.filter
      (fun r : Fin d → ZMod q ↦ hammingNorm r = m),
      rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := (rfl)

/-- Each Hamming-weight shell field `hammingShellField g m` is a complex-valued Gaussian
process (`IsGaussianProcess`). -/
theorem hammingShellField_isGaussianProcess {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (m : ℕ) : ProbabilityTheory.IsGaussianProcess (hammingShellField g m) P :=
  (isGaussianProcess_finsetSum_stdGaussian hg_ind hg_law
    (fun _ ↦ Finset.univ.filter (fun r : Fin d → ZMod q ↦ hammingNorm r = m)) _).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

/-- `hammingShellField g m` has mean zero. -/
theorem integral_hammingShellField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (m : ℕ) (x : Fin d → ZMod q) : ∫ ω, hammingShellField g m x ω ∂P = 0 := by
  simp_rw [hammingShellField_apply]; exact integral_finsetSum_stdGaussian_eq_zero hg_law _ _

/-- When $\rho_r = \rho_{|r|}$ depends only on Hamming weight, `spectralGaussianField`
(`spectral:05`, `GaussianCircle21SPARevision.tex:971-977`) decomposes across Hamming shells
$0 \le m \le d$. -/
theorem spectralGaussianField_eq_sum_hammingShellField {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (ρWt : ℕ → ℝ)
    (hρ : ∀ r : Fin d → ZMod q, ρ r = ρWt (hammingNorm r))
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    spectralGaussianField α ρ g x ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ m ∈ Finset.range (d + 1),
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρWt m)) : ℂ)⁻¹ * hammingShellField g m x ω := by
  rw [spectralGaussianField_apply]; refine congrArg _ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := Finset.range (d + 1))
    (fun r _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := r)))))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hammingShellField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [hρ r, (Finset.mem_filter.mp hr).2, mul_assoc]

/-- Distinct Hamming shells `hammingShellField` are orthogonal and within shell $m$ have
covariance $\sum_{|r|=m} \theta_1^{(x-y)\cdot r}$. -/
theorem cov_hammingShellField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (m m' : ℕ) (x y : Fin d → ZMod q) :
    ∫ ω, hammingShellField g m x ω * star (hammingShellField g m' y ω) ∂P =
      if m = m' then ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ hammingNorm r = m),
        rootOfUnityPow q (innerZMod (x - y) r) else 0 := by
  simp_rw [hammingShellField_apply]; rw [integral_finsetSum_mul_star_stdGaussian hg_ind hg_law]
  by_cases hmm : m = m'
  · subst hmm; rw [Finset.inter_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [innerZMod_sub_left, rootOfUnityPow_sub]
  · have hinter : (Finset.univ.filter (fun r : Fin d → ZMod q ↦ hammingNorm r = m)) ∩
        (Finset.univ.filter (fun r : Fin d → ZMod q ↦ hammingNorm r = m')) = ∅ := by
      ext r; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hm hm'; exact hmm (hm.symm.trans hm')
    rw [hinter, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hmm]

/-- Character sum over a `nonzeroCounts` fiber equals the multivariate Krawtchouk polynomial
$Q_l(\mathrm{counts}(z); (\theta_k))$
(`GaussianCircle21SPARevision.tex:305-316, 345, 1749-1750`). -/
lemma sum_filter_nonzeroCounts_rootOfUnityPow {q d : ℕ} [NeZero q]
    (z : Fin d → ZMod q) {l : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
      rootOfUnityPow q (innerZMod z r) = mvKrawtchouk q l (counts z) := by
  have hfilt : (Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l) =
      Finset.univ.filter fun r : Fin d → ZMod q ↦ counts r = extendZero d l := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, extendZero_nonzeroCounts],
      fun h ↦ by rw [nonzeroCounts_eq_restrictNonzero, h, restrictNonzero_extendZero]⟩
  have hmult : (Nat.multinomial Finset.univ (extendZero d l) : ℂ) =
      (mvKrawtchoukScale q d l : ℂ)⁻¹ := by
    exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial hl).symm
  have hdual := mvKrawtchouk_duality (sum_counts z) hl
  rw [← nonzeroCounts_eq_restrictNonzero] at hdual
  rw [hfilt, Finset.sum_congr rfl fun r _ ↦ by rw [innerZMod_comm],
    sum_fiber_counts_rootOfUnityPow z (sum_extendZero hl), hmult, mul_assoc,
    mul_left_comm (mvKrawtchoukScale q d l : ℂ)⁻¹, ← hdual, ← mul_assoc, scale_mul_inv_self,
    one_mul]

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide

private lemma sum_hammingNorm_two_eq_powersetCard {d : ℕ} (m : ℕ) (f : (Fin d → ZMod 2) → ℂ) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod 2 ↦ hammingNorm r = m), f r =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        f (fun i ↦ if i ∈ A then 1 else 0) := by
  refine Finset.sum_bij (fun r _ ↦ Finset.univ.filter fun i : Fin d ↦ r i ≠ 0)
    (fun r hr ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun r₁ _ r₂ _ heq ↦ by
      ext i
      have hi : (r₁ i ≠ 0) ↔ (r₂ i ≠ 0) := by simpa [Finset.ext_iff] using congrArg (i ∈ ·) heq
      rcases zmod2_eq_zero_or_one (r₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (r₂ i) with h2 | h2 <;> simp_all)
    (fun A hA ↦ ⟨fun i ↦ if i ∈ A then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hf : (Finset.univ.filter fun i : Fin d ↦ (if i ∈ A then (1 : ZMod 2) else 0) ≠ 0) =
            A := by ext i; simp
        rw [hammingNorm, hf, (Finset.mem_powersetCard.mp hA).2]⟩, by ext i; simp⟩)
    (fun r _ ↦ congrArg f (by ext i; rcases zmod2_eq_zero_or_one (r i) with h | h <;> simp [h]))

/-- **$q = 2$ Hamming shell Krawtchouk identity**: for binary vectors
$x, y \in \mathbb{Z}_2^d$, the shell sum $\sum_{|r|=m} (-1)^{(x-y)\cdot r}$ equals the
$m$-subset alternating sum and the binary Krawtchouk polynomial $Q_m(\mathrm{counts}(x - y))$
(cf. `sg:00` at `GaussianCircle21SPARevision.tex:1351-1357`). -/
theorem sum_hammingNorm_rootOfUnityPow_two (d m : ℕ) (x y : Fin d → ZMod 2) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod 2 ↦ hammingNorm r = m),
        rootOfUnityPow 2 (innerZMod (x - y) r) =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        ∏ j ∈ A, (-1 : ℂ) ^ (x j - y j).val) ∧
    (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        ∏ j ∈ A, (-1 : ℂ) ^ (x j - y j).val =
      mvKrawtchouk 2 (fun _ ↦ m) (counts (x - y))) := by
  have hsupp_bij :
      ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod 2 ↦ hammingNorm r = m),
        rootOfUnityPow 2 (innerZMod (x - y) r) =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        ∏ j ∈ A, (-1 : ℂ) ^ (x j - y j).val := by
    rw [sum_hammingNorm_two_eq_powersetCard]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [rootOfUnityPow_innerZMod_eq_prod]
    have hterm (j : Fin d) : rootOfUnityPow 2 ((x - y) j * if j ∈ A then (1 : ZMod 2) else 0) =
        if j ∈ A then (-1 : ℂ) ^ (x j - y j).val else 1 := by
      split_ifs <;> simp [rootOfUnityPow_def, rootOfUnity_two]
    simp_rw [hterm]; rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine ⟨hsupp_bij, ?_⟩; rw [← hsupp_bij]
  let l : {k : ZMod 2 // k ≠ 0} → ℕ := fun _ ↦ m
  have huniv_nz : (Finset.univ : Finset {k : ZMod 2 // k ≠ 0}) = {⟨1, by decide⟩} := by decide
  by_cases hmd : m ≤ d
  · have hfilt : (Finset.univ.filter fun r : Fin d → ZMod 2 ↦ hammingNorm r = m) =
        Finset.univ.filter fun r : Fin d → ZMod 2 ↦ nonzeroCounts r = l := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm]
      have hr : (fun i : Fin d ↦ r i ≠ 0) = (fun i : Fin d ↦ r i = 1) := by
        ext i; rcases zmod2_eq_zero_or_one (r i) with h | h <;> simp [h]
      constructor
      · intro h; ext ⟨k, hk⟩
        obtain rfl : k = 1 := by rcases zmod2_eq_zero_or_one k with rfl | rfl <;> tauto
        simpa [nonzeroCounts_apply, l, hr] using h
      · intro h; simpa [nonzeroCounts_apply, l, hr] using congrFun h ⟨1, by decide⟩
    rw [hfilt]
    exact sum_filter_nonzeroCounts_rootOfUnityPow (x - y) (by simpa [l, huniv_nz] using hmd)
  · have hempty : (Finset.univ.filter fun r : Fin d → ZMod 2 ↦ hammingNorm r = m) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h
      have hle : hammingNorm r ≤ d := by
        simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := r))
      omega
    rw [hempty, Finset.sum_empty, mvKrawtchouk_def]; symm
    refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
    let σ := {k : ZMod 2 // k ≠ 0}
    have hdeg_gen : (krawtchoukGenFun 2 (counts (x - y))).totalDegree ≤ d := by
      rw [krawtchoukGenFun_def]
      have hlin (j : ZMod 2) : (1 + ∑ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) *
            MvPolynomial.C (rootOfUnityPow 2 (k.1 * j))).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [huniv_nz, Finset.sum_singleton]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have hpow (j : ZMod 2) : ((1 + ∑ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) *
            MvPolynomial.C (rootOfUnityPow 2 (k.1 * j))) ^ counts (x - y) j).totalDegree ≤
          counts (x - y) j :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (hlin j))
      exact (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hpow j).trans_eq (by simpa using sum_counts (x - y)))
    have hdeg_s : ∑ i ∈ (Finsupp.equivFunOnFinite.symm (fun _ ↦ m : σ → ℕ)).support,
        (Finsupp.equivFunOnFinite.symm (fun _ ↦ m : σ → ℕ)) i = m := by
      rw [Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), huniv_nz, Finset.sum_singleton]; rfl
    change (krawtchoukGenFun 2 (counts (x - y))).totalDegree < _; rw [hdeg_s]; omega

/-! ### 5. de Finetti Gaussian Field (`deFinetti:gaussian`), Repaired `GN:00`, `spectral:05aA`,
`sg:00` (`GaussianCircle21SPARevision.tex:1281-1361`) -/

section deFinettiGFF

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

private lemma continuous_simplexCharFun_weights_local (q : ℕ) [NeZero q] (k : ZMod q) :
    Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights k) := by
  simp only [simplexCharFun_def]
  have hsum : ∀ s : Finset (ZMod q), Continuous (fun p : StdSimplex ℝ (ZMod q) ↦
      ∑ j ∈ s, (p.weights j : ℂ) * rootOfUnityPow q (k * j)) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((Complex.continuous_ofReal.comp ((continuous_apply j).comp
          (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ZMod q)).continuous)).mul
          continuous_const).add ih
  exact hsum Finset.univ

/-- Count-space de Finetti Gaussian free field from **Proposition `deFinetti:gaussian`**
(`strong:a00`, `GaussianCircle21SPARevision.tex:1285-1291`). -/
noncomputable def deFinettiCountField (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
    (Real.sqrt (mvKrawtchoukScale q d l /
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
      mvKrawtchouk q l m * (g l ω : ℂ)

theorem deFinettiCountField_def (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) :
    deFinettiCountField q d α μ g = fun m ω ↦ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ l ∈ nonzeroCountSet q d, (Real.sqrt (mvKrawtchoukScale q d l /
        (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

@[simp]
theorem deFinettiCountField_apply (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    deFinettiCountField q d α μ g m ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ l ∈ nonzeroCountSet q d, (Real.sqrt (mvKrawtchoukScale q d l /
        (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

private lemma deFinettiCountField_eq_finsetSum (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    deFinettiCountField q d α μ g m ω = ∑ l ∈ nonzeroCountSet q d,
      ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt (mvKrawtchoukScale q d l /
        (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l m) * (g l ω : ℂ) := by
  rw [deFinettiCountField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `deFinettiCountField` is a complex-valued Gaussian process (`IsGaussianProcess`). -/
theorem deFinettiCountField_isGaussianProcess (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) :
    ProbabilityTheory.IsGaussianProcess (deFinettiCountField q d α μ g) P :=
  (isGaussianProcess_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ nonzeroCountSet q d) _).congr
    fun m ↦ Filter.Eventually.of_forall fun ω ↦
      (deFinettiCountField_eq_finsetSum q d α μ g m ω).symm

/-- `deFinettiCountField` has mean zero. -/
theorem integral_deFinettiCountField (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) (m : ZMod q → ℕ) :
    ∫ ω, deFinettiCountField q d α μ g m ω ∂P = 0 := by
  simp_rw [deFinettiCountField_eq_finsetSum]
  exact integral_finsetSum_stdGaussian_eq_zero hg_law _ _

/-- **Equation `evlemma:01` (`GaussianCircle21SPARevision.tex:1313-1319`)**: half-index
($\phi = 1/2$) multitype negative-binomial p.g.fl. $G_{1/2}[f_1, \dots, f_{q-1}]$. -/
theorem evlemma_half_pgfl (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (f : {k : ZMod q // k ≠ 0} → ℂ → ℂ)
    (hf_meas : ∀ k : {k : ZMod q // k ≠ 0}, Measurable (f k))
    (hf_bound : ∀ (k : {k : ZMod q // k ≠ 0}) (z : ℂ), ‖z‖ ≤ 1 → ‖f k z‖ ≤ 1) :
    ∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        (∫ p : StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ) ^ t =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ ξ : ZMod q → ℂ, (1 - ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1))
          ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights))) ^
        (-((1 / 2 : ℝ) : ℂ)) := by
  have hcont : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights) :=
    continuous_pi fun k ↦ continuous_simplexCharFun_weights_local q k
  have hmeas : Measurable (fun ξ : ZMod q → ℂ ↦ ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k.1)
  have hbound (p : StdSimplex ℝ (ZMod q)) :
      ‖∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)‖ ≤ 1 :=
    (norm_prod _ _).le.trans (prod_le_one_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _)
      fun k _ ↦ hf_bound k _ (norm_simplexCharFun_le_one p k.1))
  have hint : Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)) μ :=
    Integrable.of_bound (hmeas.comp hcont.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have hnorm_I : ‖∫ p : StdSimplex ℝ (ZMod q),
      ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hint.norm (integrable_const 1) hbound).trans (by simp))
  rw [integral_map hcont.aemeasurable (hmeas.const_sub (1 : ℂ)).aestronglyMeasurable,
    integral_sub (integrable_const (1 : ℂ)) hint, integral_const, probReal_univ, one_smul]
  exact tsum_negativeBinomialWeight_mul_pow (by norm_num : (0 : ℝ) < 1 / 2) hα0 hα1 hnorm_I

private lemma deFinetti_denom_pos (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    0 < 1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re) := by
  have hre : (deFinettiKappa q μ l).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_deFinettiKappa_le_one q μ l)
  linarith [mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr hre)]

/-- Negative-binomial ($\phi = 1/2$) point-process moment representation of the inverse square
root factor $(1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l))^{-1/2}$. -/
theorem inv_sqrt_one_add_deFinettiKappa_eq_tsum (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hreal : (deFinettiKappa q μ l).im = 0) :
    (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ =
      ∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
          ∂(Measure.pi fun _ : Fin t ↦ μ) := by
  set w : ℝ := 1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)
  have hw_pos : 0 < w := deFinetti_denom_pos q μ hα0 hα1 l
  have hκ : ((deFinettiKappa q μ l).re : ℂ) = deFinettiKappa q μ l :=
    Complex.ext (by simp) (by simp [hreal])
  have hwC : (w : ℂ) = 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l) := by
    simp only [w, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_sub, hκ]
  calc (Real.sqrt w : ℂ)⁻¹
      = ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [Real.rpow_neg hw_pos.le, Real.sqrt_eq_rpow, Complex.ofReal_inv]
    _ = (w : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) := by
        simpa using Complex.ofReal_cpow hw_pos.le (-(1 / 2 : ℝ))
    _ = ∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
          (deFinettiKappa q μ l) ^ t := by
        rw [hwC]; exact (tsum_negativeBinomialWeight_deFinettiKappa q μ
          (by norm_num : (0 : ℝ) < 1 / 2) hα0 hα1 l).symm
    _ = _ := by simp_rw [integral_pi_prod_meanPointProd]

/-- **Equation `strong:0000` (`GaussianCircle21SPARevision.tex:1292-1298`)**: expresses
`deFinettiCountField` using half-index ($\phi = 1/2$) negative-binomial point-process moments. -/
theorem deFinettiCountField_eq_negBinom (q d : ℕ) [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0)
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    deFinettiCountField q d α μ g m ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
          ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
            ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
            ∂(Measure.pi fun _ : Fin t ↦ μ)) *
          (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) * mvKrawtchouk q l m * (g l ω : ℂ) := by
  rw [deFinettiCountField_apply]; refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
  rw [Real.sqrt_div (mvKrawtchoukScale_pos q d l).le, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_inv, inv_sqrt_one_add_deFinettiKappa_eq_tsum q μ hα0 hα1 (hreal l hl)]; ring

/-- **Equation `spectral:002` (`GaussianCircle21SPARevision.tex:1302-1309`)**: covariance of
`deFinettiCountField` in the multivariate Krawtchouk basis. -/
theorem cov_deFinettiCountField (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0) (m n : ZMod q → ℕ) :
    ∫ ω, deFinettiCountField q d α μ g m ω * star (deFinettiCountField q d α μ g n ω) ∂P =
      ((q : ℂ) ^ d)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  simp_rw [deFinettiCountField_eq_finsetSum]
  rw [integral_finsetSum_mul_star_stdGaussian_self hg_ind hg_law (nonzeroCountSet q d),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hw_pos := deFinetti_denom_pos q μ hα0 hα1 l
  have hq_sq := ofReal_inv_sqrt_mul_star (pow_nonneg (Nat.cast_nonneg q) d)
  have hfac_sq := ofReal_sqrt_mul_star (div_nonneg (mvKrawtchoukScale_pos q d l).le hw_pos.le)
  have hκ : ((deFinettiKappa q μ l).re : ℂ) = deFinettiKappa q μ l :=
    Complex.ext (by simp) (by simp [hreal l hl])
  have hq_r : (((q : ℝ) ^ d : ℝ) : ℂ)⁻¹ = ((q : ℂ) ^ d)⁻¹ := by push_cast; rfl
  simp only [star_mul]
  calc _ = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * star ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹)) *
        ((Real.sqrt (mvKrawtchoukScale q d l /
            (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          star (Real.sqrt (mvKrawtchoukScale q d l /
            (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ)) *
        (mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by ring
    _ = ((q : ℂ) ^ d)⁻¹ * (((mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℝ) : ℂ)) *
          (mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by rw [hq_sq, hfac_sq, hq_r]
    _ = _ := by
        rw [Complex.ofReal_div]
        simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
          hκ, div_eq_mul_inv]; ring

/-- **Proposition `deFinetti:gaussian` (fiber-average link)**: `cov_deFinettiCountField` equals
the uniform fiber-average of `killedGreenSpectral`. -/
theorem cov_deFinettiCountField_eq_fiber_avg_killedGreenSpectral (q d : ℕ) [NeZero q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0)
    {m n : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d) (hn : ∑ j : ZMod q, n j = d) :
    ∫ ω, deFinettiCountField q d α μ g m ω * star (deFinettiCountField q d α μ g n ω) ∂P =
      ((Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ))⁻¹ *
        ∑ x' ∈ Finset.univ.filter (fun x' : Fin d → ZMod q ↦ counts x' = m),
          ∑ y' ∈ Finset.univ.filter (fun y' : Fin d → ZMod q ↦ counts y' = n),
            killedGreenSpectral α (fun r ↦ deFinettiKappa q μ (nonzeroCounts r)) x' y' := by
  rw [cov_deFinettiCountField q d hg_ind hg_law hα0 hα1 μ hreal m n]
  let M : ℂ := Nat.multinomial Finset.univ m; let N : ℂ := Nat.multinomial Finset.univ n
  have hm_ne : M ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  have hn_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  let lam : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l ↦
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹
  have hkg (x' y' : Fin d → ZMod q) :
      killedGreenSpectral α (fun r ↦ deFinettiKappa q μ (nonzeroCounts r)) x' y' =
        ((q : ℂ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q, lam (nonzeroCounts r) *
          rootOfUnityPow q (innerZMod x' r) * star (rootOfUnityPow q (innerZMod y' r)) := by
    rw [killedGreenSpectral_def, one_div]; exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
      rw [innerZMod_sub_left, rootOfUnityPow_sub, mul_assoc])
  simp_rw [hkg, ← Finset.mul_sum]
  have hfib (r : Fin d → ZMod q) :
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin d → ZMod q ↦ counts x' = m),
        ∑ y' ∈ Finset.univ.filter (fun y' : Fin d → ZMod q ↦ counts y' = n),
          lam (nonzeroCounts r) * rootOfUnityPow q (innerZMod x' r) *
            star (rootOfUnityPow q (innerZMod y' r))) =
      lam (nonzeroCounts r) * (M * (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
          mvKrawtchouk q (nonzeroCounts r) m) *
        star (N * (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
          mvKrawtchouk q (nonzeroCounts r) n) := by
    have hpull (x' : Fin d → ZMod q) :
        (∑ y' ∈ Finset.univ.filter (fun y' : Fin d → ZMod q ↦ counts y' = n),
          lam (nonzeroCounts r) * rootOfUnityPow q (innerZMod x' r) *
            star (rootOfUnityPow q (innerZMod y' r))) =
        lam (nonzeroCounts r) * rootOfUnityPow q (innerZMod x' r) *
          star (∑ y' ∈ Finset.univ.filter (fun y' : Fin d → ZMod q ↦ counts y' = n),
            rootOfUnityPow q (innerZMod y' r)) := by rw [star_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x' _ ↦ hpull x', ← Finset.sum_mul, ← Finset.mul_sum,
      sum_fiber_counts_rootOfUnityPow r hm, sum_fiber_counts_rootOfUnityPow r hn]
  have hgroup (l : {k : ZMod q // k ≠ 0} → ℕ) (hl : l ∈ nonzeroCountSet q d) :
      (∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
        lam (nonzeroCounts r) * (M * (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
            mvKrawtchouk q (nonzeroCounts r) m) *
          star (N * (mvKrawtchoukScale q d (nonzeroCounts r) : ℂ) *
            mvKrawtchouk q (nonzeroCounts r) n)) =
      M * N * (lam l * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
    have hl_le := (mem_nonzeroCountSet_iff l).mp hl
    have hmult : (Nat.multinomial Finset.univ (extendZero d l) : ℂ) =
        (mvKrawtchoukScale q d l : ℂ)⁻¹ := by
      exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial hl_le).symm
    have hS : star (mvKrawtchoukScale q d l : ℂ) = (mvKrawtchoukScale q d l : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hN : star N = N := star_natCast _
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2], Finset.sum_const,
      card_fiber_nonzeroCounts hl_le, nsmul_eq_mul, hmult, star_mul, star_mul, hN, hS]
    calc _ = ((mvKrawtchoukScale q d l : ℂ)⁻¹ * (mvKrawtchoukScale q d l : ℂ)) *
          (M * N * (lam l * (mvKrawtchoukScale q d l : ℂ) *
            mvKrawtchouk q l m * star (mvKrawtchouk q l n))) := by ring
      _ = _ := by rw [scale_inv_mul_self, one_mul]
  have hdouble :
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin d → ZMod q ↦ counts x' = m),
        ∑ y' ∈ Finset.univ.filter (fun y' : Fin d → ZMod q ↦ counts y' = n),
          ∑ r : Fin d → ZMod q, lam (nonzeroCounts r) * rootOfUnityPow q (innerZMod x' r) *
            star (rootOfUnityPow q (innerZMod y' r))) =
      M * N * ∑ l ∈ nonzeroCountSet q d, lam l * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun y' _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_congr rfl fun r _ ↦ hfib r,
      ← Finset.sum_fiberwise_of_maps_to (g := nonzeroCounts) (t := nonzeroCountSet q d)
        (fun r _ ↦ (mem_nonzeroCountSet_iff (nonzeroCounts r)).mpr (sum_nonzeroCounts_le r)),
      Finset.sum_congr rfl hgroup, ← Finset.mul_sum]
  rw [hdouble, mul_left_comm (M * N)⁻¹ ((q : ℂ) ^ d)⁻¹, ← mul_assoc _ (M * N) _,
    inv_mul_cancel₀ (mul_ne_zero hm_ne hn_ne), one_mul]

/-- **Remark `GN:00` (repaired, `GaussianCircle21SPARevision.tex:1329-1339`)**: expresses
`killedGreenSpectral` as $q^{-d}$ times the expectation of the coordinatewise product
$\prod_{i=1}^d \sum_{k \in \mathbb{Z}_q} Y_k \theta_1^{(x_i - y_i)k}$. -/
theorem killedGreenSpectral_eq_expectation_prod {q d : ℕ} [NeZero q]
    {ΩY : Type*} [MeasurableSpace ΩY] {PY : Measure ΩY} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (κ : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (hκ : ∀ l, ‖κ l‖ ≤ 1)
    (Y : ΩY → ZMod q → ℂ) (hY0 : ∀ ω, Y ω 0 = 1)
    (hY_mom : ∀ r : Fin d → ZMod q,
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - κ (nonzeroCounts r)))⁻¹ =
        ∫ ω, ∏ k : {k : ZMod q // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k) ∂PY)
    (x y : Fin d → ZMod q) :
    killedGreenSpectral α (fun r ↦ κ (nonzeroCounts r)) x y =
      (1 / (q : ℂ) ^ d) * ∫ ω, ∏ i : Fin d, ∑ k : ZMod q,
        Y ω k * rootOfUnityPow q ((x i - y i) * k) ∂PY := by
  have hprod_eq (ω : ΩY) (r : Fin d → ZMod q) :
      ∏ i : Fin d, Y ω (r i) = ∏ k : {k : ZMod q // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib (z : ZMod q) : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ r i = z), Y ω (r i) =
        (Y ω z) ^ (Finset.univ.filter fun i : Fin d ↦ r i = z).card := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    simp_rw [hfib, nonzeroCounts_def]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (ZMod q)) (· = 0),
      Finset.prod_eq_one (fun z hz ↦ by
        obtain rfl : z = 0 := (Finset.mem_filter.mp hz).2; rw [hY0 ω, one_pow]), one_mul]
    exact (Finset.prod_bij (fun (k : {k : ZMod q // k ≠ 0}) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hint_r (r : Fin d → ZMod q) : Integrable (fun ω ↦
      (∏ i : Fin d, Y ω (r i)) * rootOfUnityPow q (innerZMod (x - y) r)) PY := by
    have hden_ne : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - κ (nonzeroCounts r)))⁻¹ ≠ 0 := by
      refine inv_ne_zero fun h0 ↦ ?_
      have hre : 1 ≤ (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - κ (nonzeroCounts r))).re := by
        have hre_k : (κ (nonzeroCounts r)).re ≤ 1 := (Complex.re_le_norm _).trans (hκ _)
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        nlinarith [div_nonneg hα0 (sub_pos.mpr hα1).le]
      rw [h0, Complex.zero_re] at hre; linarith
    have hint_prod : Integrable (fun ω ↦ ∏ i : Fin d, Y ω (r i)) PY := by
      by_contra hnot
      have hnot' : ¬ Integrable
          (fun ω ↦ ∏ k : {k : ZMod q // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k)) PY := by
        convert hnot using 2; ext ω; exact (hprod_eq ω r).symm
      exact hden_ne ((hY_mom r).trans (integral_undef hnot'))
    exact hint_prod.mul_const _
  have hexp (ω : ΩY) : (∏ i : Fin d, ∑ k : ZMod q, Y ω k * rootOfUnityPow q ((x i - y i) * k)) =
      ∑ r : Fin d → ZMod q, (∏ i : Fin d, Y ω (r i)) * rootOfUnityPow q (innerZMod (x - y) r) := by
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_mul_distrib, rootOfUnityPow_innerZMod_eq_prod]; rfl
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r, killedGreenSpectral_def]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_); rw [integral_mul_const, hY_mom r]
  exact congrArg (· * _)
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hprod_eq ω r).symm))

/-- Canonical non-vacuous probability realization of `Y` and `PY` for `deFinettiKappa q μ` on
$\bigsqcup_{t=0}^\infty \Delta_q^t$ satisfying all hypotheses of
`killedGreenSpectral_eq_expectation_prod`. -/
theorem killedGreenSpectral_deFinetti_realization (q d : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let ΩY := Σ t : ℕ, (Fin t → StdSimplex ℝ (ZMod q))
    let PY : Measure ΩY := Measure.sum fun t : ℕ ↦
      (ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
        (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)
    let Y : ΩY → ZMod q → ℂ := fun ω k ↦ meanPointProd q ω.1 ω.2 k
    IsProbabilityMeasure PY ∧ (∀ ω, Y ω 0 = 1) ∧
      ∀ r : Fin d → ZMod q,
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ (nonzeroCounts r)))⁻¹ =
          ∫ ω, ∏ k : {k : ZMod q // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k) ∂PY := by
  intro ΩY PY Y
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hgeom : ∑' t : ℕ, (1 - α) * α ^ t = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1, mul_inv_cancel₀ (sub_ne_zero.mpr hα1.ne')]
  have hsum_nn : ∑' t : ℕ, ENNReal.ofReal ((1 - α) * α ^ t) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg h1α (pow_nonneg hα0 t))
      ((summable_geometric_of_lt_one hα0 hα1).mul_left _), hgeom, ENNReal.ofReal_one]
  have hmk (t : ℕ) : Measurable (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t) :=
    Measurable.of_le_map (iInf_le _ t)
  have hprob : IsProbabilityMeasure PY := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (t : ℕ) : ((ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
        (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)) Set.univ =
        ENNReal.ofReal ((1 - α) * α ^ t) := by
      rw [Measure.map_apply (hmk t) MeasurableSet.univ, Set.preimage_univ,
        smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [hterm, hsum_nn]⟩
  refine ⟨hprob, fun ⟨t, pSeq⟩ ↦ meanPointProd_zero pSeq, fun r ↦ ?_⟩
  let F : ΩY → ℂ := fun ω ↦ ∏ k : {k : ZMod q // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k)
  have hF_meas : Measurable F := by
    intro s hs; rw [MeasurableSpace.measurableSet_iInf]; intro t
    change MeasurableSet ((fun pSeq : Fin t → StdSimplex ℝ (ZMod q) ↦ F ⟨t, pSeq⟩) ⁻¹' s)
    simp only [F, Y, meanPointProd_def]
    exact (Finset.measurable_prod Finset.univ fun (k : {k : ZMod q // k ≠ 0}) _ ↦
      (Finset.measurable_prod Finset.univ fun a _ ↦
        (continuous_simplexCharFun_weights_local q k.1).measurable.comp
          (measurable_pi_apply a)).pow_const _) hs
  have hF_bound : ∀ ω : ΩY, ‖F ω‖ ≤ 1 := by
    rintro ⟨t, pSeq⟩; rw [norm_prod]
    refine prod_le_one_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
    dsimp only [Y]; rw [meanPointProd_def, norm_prod]
    exact prod_le_one_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _) fun a _ ↦
      norm_simplexCharFun_le_one (pSeq a) k.1
  rw [integral_sum_measure (Integrable.of_bound hF_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hF_bound))]
  have hterm_int (t : ℕ) :
      ∫ ω, F ω ∂((ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
          (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)) =
        ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (deFinettiKappa q μ (nonzeroCounts r)) ^ t := by
    rw [integral_map (hmk t).aemeasurable hF_meas.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal (mul_nonneg h1α (pow_nonneg hα0 t)), Complex.real_smul]
    change (((1 - α) * α ^ t : ℝ) : ℂ) * (∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
      ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (nonzeroCounts r k)
      ∂(Measure.pi fun _ : Fin t ↦ μ)) = _
    rw [integral_pi_prod_meanPointProd]; push_cast; ring
  rw [tsum_congr hterm_int]; exact deFinettiKappa_resolvent_eq_tsum q μ hα0 hα1 (nonzeroCounts r)

/-- **Equation `spectral:05aA` (`GaussianCircle21SPARevision.tex:1345-1351`)**: when $\rho_r$
depends on $r$ only through `nonzeroCounts r`, `spectralGaussianField` groups across
`nonzeroCountSet q d`. -/
theorem spectralGaussianField_eq_sum_nonzeroCounts {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (ρl : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ)
    (hρ : ∀ r : Fin d → ZMod q, ρ r = ρl (nonzeroCounts r))
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    spectralGaussianField α ρ g x ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρl l)) : ℂ)⁻¹ *
          ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
            rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := by
  rw [spectralGaussianField_apply]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := nonzeroCounts) (t := nonzeroCountSet q d)
    (fun r _ ↦ (mem_nonzeroCountSet_iff (nonzeroCounts r)).mpr (sum_nonzeroCounts_le r))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [hρ r, (Finset.mem_filter.mp hr).2, mul_assoc]

/-- **Equation `sg:00` (`GaussianCircle21SPARevision.tex:1351-1361`)**: for $q = 2$, the Hamming
shell field $S_j(x)$ of weight $j$ equals the $j$-subset spin-glass sum
$\sum_{|A|=j} (-1)^{\sum_{i \in A} x_i} g_{r(A)}$. -/
theorem hammingShellField_two_eq_powersetCard (d j : ℕ) {Ω : Type*}
    (g : (Fin d → ZMod 2) → Ω → ℝ) (x : Fin d → ZMod 2) (ω : Ω) :
    hammingShellField g j x ω =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        (-1 : ℂ) ^ (∑ i ∈ A, (x i).val) * (g (fun i ↦ if i ∈ A then 1 else 0) ω : ℂ) := by
  rw [hammingShellField_apply, sum_hammingNorm_two_eq_powersetCard]
  refine Finset.sum_congr rfl fun A _ ↦ congrArg (· * _) ?_
  rw [rootOfUnityPow_innerZMod_eq_prod]
  have hterm (i : Fin d) : rootOfUnityPow 2 (x i * if i ∈ A then (1 : ZMod 2) else 0) =
      if i ∈ A then (-1 : ℂ) ^ (x i).val else 1 := by
    split_ifs <;> simp [rootOfUnityPow_def, rootOfUnity_two]
  simp_rw [hterm]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_pow_eq_pow_sum]

end deFinettiGFF

end

end Papers.arxiv_2602_19469
