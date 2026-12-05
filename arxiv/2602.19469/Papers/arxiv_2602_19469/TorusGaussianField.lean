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
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_19469.GaussianFreeFields
public import Papers.arxiv_2602_19469.KilledGreenFunction
public import Papers.arxiv_2602_19469.TorusAndContinuousWalk
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Fourier.Monomial

/-!
# Distributional Gaussian Free Fields on the Torus $\mathbb{T}^d$

Formalizes Subsection 4.3 (`\label{GFTorus}`, lines 1362–1401) of Robert Griffiths and Shuhei
Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean
axioms.

Because the killed Green measure `torusKilledGreenMeasure μ α a` on $\mathbb{T}^d$ ($d \ge 1$)
carries a Dirac atom $(1 - \alpha)\delta_a$ at step $t = 0$, its eigenvalues
$w_r^{-1} = (1 + \frac{\alpha}{1-\alpha}(1 - \rho_r))^{-1} \ge \frac{1-\alpha}{1+\alpha} > 0$
are neither in $\ell^1(\mathbb{Z}^d)$ nor in $\ell^2(\mathbb{Z}^d)$, so the torus field cannot be
realized as a pointwise $L^2(\mathbb{T}^d \times \Omega)$ function and instead exists
unconditionally as a generalized/distributional centered Gaussian field $g(\varphi)$ indexed by
$L^2(\mathbb{T}^d)$ test functions $\varphi$.

## Main declarations

- `torusSpectralWeight`: spectral weight $1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)$ over
  $r \in \mathbb{Z}^d$ (repaired from $\mathbb{N}^d$ in `GFTorus` to $\mathbb{Z}^d$).
- `torusTestFieldLp`, `hasSum_torusTestFieldLp`, `continuous_torusTestFieldLp`,
  `norm_sq_torusTestFieldLp`, `inner_torusTestFieldLp`, `inner_torusTestFieldLp_of_even`,
  `inner_torusTestFieldLp_eq_killedGreen`: unconditional $L^2(P)$-convergent generalized torus
  Gaussian field tested against `φ : Lp ℂ 2 volume`, bounded linear covariance operator, and
  double-integral identification with `torusKilledGreenMeasure`.
- `torusTestFieldLp_mode`, `torusTestFieldLp_re_iIndepFun`,
  `torusTestFieldLp_infinitePi_realization`: exact mode recovery from Fourier test characters
  `mFourierLp 2 (-r)`, mutual independence & standard normal law, and canonical non-vacuous
  realization on `Measure.infinitePi`.
- `isGaussianProcess_stdGaussian_of_orthonormal_cov`, `hasLaw_pi_stdGaussian_of_isGaussianProcess`,
  `torusTestMode_re_iIndepFun_of_isGaussianProcess`: abstract centered Hermitian test-function
  Gaussian process formulation (`GFTorus`, lines 1362–1401) without impossible
  `L²(𝕋^d × Ω)` assumptions.

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 1362–1401 (Subsection `\label{GFTorus}`).
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ProbabilityTheory ENNReal ComplexConjugate Topology InnerProductSpace
open MeasureTheory

public section

/-! ### 1. Spectral Weight and Orthonormal Gaussian Helpers -/

/-- Spectral weight $1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)$ on frequency $r \in \mathbb{Z}^d$
(`GaussianCircle21SPARevision.tex:1371`). -/
noncomputable def torusSpectralWeight {d : ℕ} (α : ℝ) (ρ : (Fin d → ℤ) → ℝ)
    (r : Fin d → ℤ) : ℝ :=
  1 + (α / (1 - α)) * (1 - ρ r)

theorem torusSpectralWeight_def {d : ℕ} (α : ℝ) (ρ : (Fin d → ℤ) → ℝ) (r : Fin d → ℤ) :
    torusSpectralWeight α ρ r = 1 + (α / (1 - α)) * (1 - ρ r) := (rfl)

@[simp]
theorem torusSpectralWeight_apply {d : ℕ} (α : ℝ) (ρ : (Fin d → ℤ) → ℝ) (r : Fin d → ℤ) :
    torusSpectralWeight α ρ r = 1 + (α / (1 - α)) * (1 - ρ r) := (rfl)

lemma one_le_torusSpectralWeight {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (r : Fin d → ℤ) :
    1 ≤ torusSpectralWeight α ρ r := by
  rw [torusSpectralWeight_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hρr : ρ r ≤ 1 := (abs_le.mp (hρ r)).2
  linarith [mul_nonneg (div_nonneg hα0 h1α.le) (sub_nonneg.mpr hρr)]

lemma pos_torusSpectralWeight {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (r : Fin d → ℤ) :
    0 < torusSpectralWeight α ρ r :=
  lt_of_lt_of_le zero_lt_one (one_le_torusSpectralWeight hα0 hα1 hρ r)

lemma inv_torusSpectralWeight_le_one {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (r : Fin d → ℤ) :
    (torusSpectralWeight α ρ r)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_torusSpectralWeight hα0 hα1 hρ r)

lemma memLp_ofReal_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P) :
    MemLp (fun ω ↦ (X ω : ℂ)) 2 P :=
  hX.hasGaussianLaw.memLp_two.ofReal

private lemma orthonormal_stdGaussian_Lp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P) :
    Orthonormal ℂ (fun r ↦ (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ))) := by
  classical
  rw [orthonormal_iff_ite]
  intro r s
  rw [L2.inner_def]
  have hcongr : (∫ ω, ⟪(hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) ω,
        (hg_mem s).toLp (fun ω ↦ (gMode s ω : ℂ)) ω⟫_ℂ ∂P) =
      ∫ ω, ((gMode r ω * gMode s ω : ℝ) : ℂ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(hg_mem r).coeFn_toLp, (hg_mem s).coeFn_toLp] with ω hr hs
    rw [hr, hs, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [hcongr, integral_complex_ofReal]
  split_ifs with hrs
  · subst hrs; simp_rw [← sq]
    rw [integral_sq_eq_one_of_hasLaw_stdGaussian (hg_law r), Complex.ofReal_one]
  · rw [integral_mul_eq_zero_of_indep_stdGaussian (hg_ind.indepFun hrs) (hg_law r) (hg_law s),
      Complex.ofReal_zero]

private lemma mFourierCoeff_mFourier_vol {d : ℕ} (r s : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier r : UnitAddTorus (Fin d) → ℂ) s =
      if r = s then 1 else 0 := by
  have h1 : UnitAddTorus.mFourierCoeff
      (UnitAddTorus.mFourier r : UnitAddTorus (Fin d) → ℂ) s =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp (d := Fin d) 2 r :
        UnitAddTorus (Fin d) → ℂ) s := (UnitAddTorus.mFourierCoeff_toLp _ s).symm
  have h2 : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp (d := Fin d) 2 r :
        UnitAddTorus (Fin d) → ℂ) s =
      ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 s,
        UnitAddTorus.mFourierLp (d := Fin d) 2 r⟫_ℂ := by
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply,
      UnitAddTorus.coe_mFourierBasis]
  have h3 := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) s r
  rw [h1, h2, h3]
  simp only [eq_comm]

private lemma mFourierCoeff_toLp_vol {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ))
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        ((ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f :
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) n =
      UnitAddTorus.mFourierCoeff f n := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [smul_eq_mul]
  exact integral_congr_ae (ae_eq_rfl.mul
    (ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus (Fin d))) f))

private lemma mFourierCoeff_sq_summable_vol {d : ℕ}
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Summable fun r : Fin d → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2 := by
  have hgen : ∀ {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))}
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h : μ₁ = μ₂)
      (ψ : Lp ℂ 2 μ₁),
      (∀ ψ' : Lp ℂ 2 μ₂,
        Summable fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (ψ' : _ → ℂ) r‖ ^ 2) →
      Summable fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (ψ : _ → ℂ) (-r)‖ ^ 2 := by
    intro μ₁ μ₂ _ _ h ψ H; subst h
    exact (Equiv.neg (Fin d → ℤ)).summable_iff.mpr (H ψ)
  exact hgen (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) φ
    (fun ψ ↦ (UnitAddTorus.hasSum_sq_mFourierCoeff ψ).summable)

private lemma mFourierCoeff_sq_hasSum_vol {d : ℕ}
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) r‖ ^ 2)
      (∫ b : UnitAddTorus (Fin d), ‖φ b‖ ^ 2 ∂volume) := by
  have hgen : ∀ {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))}
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h : μ₁ = μ₂)
      (ψ : Lp ℂ 2 μ₁),
      (∀ ψ' : Lp ℂ 2 μ₂,
        HasSum (fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (ψ' : _ → ℂ) r‖ ^ 2)
          (∫ t : UnitAddTorus (Fin d), ‖ψ' t‖ ^ 2 ∂μ₂)) →
      HasSum (fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (ψ : _ → ℂ) r‖ ^ 2)
        (∫ b : UnitAddTorus (Fin d), ‖ψ b‖ ^ 2 ∂μ₁) := fun h ψ H ↦ by
    subst h; exact H ψ
  exact hgen (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) φ
    UnitAddTorus.hasSum_sq_mFourierCoeff

private lemma mFourierCoeff_sub {d : ℕ}
    (φ ψ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (r : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff ((φ - ψ : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) r =
      UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) r -
        UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) r := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hm : AEStronglyMeasurable (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-r) b)
      volume := (UnitAddTorus.mFourier (-r)).continuous.aestronglyMeasurable
  have hint_φ : Integrable (fun b : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-r) b • (φ b : ℂ)) volume :=
    (((Lp.memLp φ).integrable one_le_two).bdd_mul hm
      (Filter.Eventually.of_forall fun b ↦ by rw [UnitAddTorus.norm_mFourier_apply])).congr
        (Filter.Eventually.of_forall fun b ↦ by simp [smul_eq_mul])
  have hint_ψ : Integrable (fun b : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-r) b • (ψ b : ℂ)) volume :=
    (((Lp.memLp ψ).integrable one_le_two).bdd_mul hm
      (Filter.Eventually.of_forall fun b ↦ by rw [UnitAddTorus.norm_mFourier_apply])).congr
        (Filter.Eventually.of_forall fun b ↦ by simp [smul_eq_mul])
  have hcongr : (fun b : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-r) b • ((φ - ψ : Lp ℂ 2 volume) b : ℂ)) =ᵐ[volume]
      fun b ↦ UnitAddTorus.mFourier (-r) b • (φ b : ℂ) -
        UnitAddTorus.mFourier (-r) b • (ψ b : ℂ) := by
    filter_upwards [Lp.coeFn_sub φ ψ] with b hb
    rw [hb, Pi.sub_apply, smul_sub]
  exact (integral_congr_ae hcongr).trans (integral_sub hint_φ hint_ψ)

/-! ### 2. Unconditional Distributional Torus Field on $L^2(\mathbb{T}^d)$ (`GFTorus`) -/

/-- Distributional ($L^2(\mathbb{T}^d)$-indexed) torus Gaussian field (`GFTorus`,
`GaussianCircle21SPARevision.tex:1377-1381`) defined unconditionally for all $d \ge 0$ and
$\alpha \in [0, 1)$ via `mFourierCoeff φ (-r)`. -/
noncomputable def torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℝ) (ρ : (Fin d → ℤ) → ℝ) (gMode : (Fin d → ℤ) → Ω → ℝ)
    (hg_mem : ∀ r : Fin d → ℤ, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : Lp ℂ 2 P :=
  ∑' r : Fin d → ℤ,
    ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
      UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
      (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ))

theorem torusTestFieldLp_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℝ) (ρ : (Fin d → ℤ) → ℝ) (gMode : (Fin d → ℤ) → Ω → ℝ)
    (hg_mem : ∀ r : Fin d → ℤ, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P) :
    torusTestFieldLp α ρ gMode hg_mem = fun (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) ↦
      ∑' r : Fin d → ℤ,
        ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
          (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) := (rfl)

@[simp]
theorem torusTestFieldLp_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℝ) (ρ : (Fin d → ℤ) → ℝ) (gMode : (Fin d → ℤ) → Ω → ℝ)
    (hg_mem : ∀ r : Fin d → ℤ, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusTestFieldLp α ρ gMode hg_mem φ = ∑' r : Fin d → ℤ,
      ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
        UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
        (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) := (rfl)

private lemma summable_torusTestFieldLp_terms {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gMode : (Fin d → ℤ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Summable fun r : Fin d → ℤ ↦
      ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
        UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
        (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) := by
  have hfam := (orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem).orthogonalFamily
  have hsq_φ := mFourierCoeff_sq_summable_vol φ
  have hsq : Summable fun r : Fin d → ℤ ↦
      ‖(Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
        UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) hsq_φ
    have hw_nn : 0 ≤ torusSpectralWeight α ρ r := (pos_torusSpectralWeight hα0 hα1 hρ r).le
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hw_nn]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_torusSpectralWeight_le_one hα0 hα1 hρ r)
  exact (hfam.summable_iff_norm_sq_summable _).mpr hsq

/-- Unconditional $L^2(P)$ `HasSum` convergence of `torusTestFieldLp` for every
`φ ∈ L²(𝕋^d)`, with **zero** extra summability hypothesis on $w_r^{-1}$. -/
theorem hasSum_torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦
        ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
          (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)))
      (torusTestFieldLp α ρ gMode hg_mem φ) :=
  (summable_torusTestFieldLp_terms hg_ind hg_law hg_mem hα0 hα1 hρ φ).hasSum

/-- $L^2(P)$ norm-squared bound `‖torusTestFieldLp α ρ gMode hg_mem φ‖ ^ 2 ≤ ‖φ‖ ^ 2` and
exact $1$-Lipschitz continuity of `torusTestFieldLp : Lp ℂ 2 volume → Lp ℂ 2 P`. -/
theorem norm_sq_torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦
        (torusSpectralWeight α ρ r)⁻¹ *
          ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2)
      (‖torusTestFieldLp α ρ gMode hg_mem φ‖ ^ 2) ∧
      ‖torusTestFieldLp α ρ gMode hg_mem φ‖ ≤ ‖φ‖ := by
  have hfam := (orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem).orthogonalFamily
  have hsum := hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ φ
  have hnorm_sum : HasSum (fun r : Fin d → ℤ ↦
        (torusSpectralWeight α ρ r)⁻¹ *
          ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2)
      (‖torusTestFieldLp α ρ gMode hg_mem φ‖ ^ 2) := by
    have hnorm2 := (continuous_norm.pow 2).continuousAt.tendsto.comp hsum
    have hsq_eq : ∀ S : Finset (Fin d → ℤ),
        ‖∑ r ∈ S, ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
            UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) •
          (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ))‖ ^ 2 =
        ∑ r ∈ S, (torusSpectralWeight α ρ r)⁻¹ *
          ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2 := fun S ↦ by
      have horth := OrthogonalFamily.norm_sq_sdiff_sum hfam
        (fun r ↦ (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) S ∅
      simp only [LinearIsometry.toSpanSingleton_apply, Finset.sdiff_empty, Finset.empty_sdiff,
        Finset.sum_empty, sub_zero, add_zero] at horth
      rw [horth]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hw_nn : 0 ≤ torusSpectralWeight α ρ r := (pos_torusSpectralWeight hα0 hα1 hρ r).le
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hw_nn]
    refine hnorm2.congr' (Filter.Eventually.of_forall fun S ↦ ?_)
    dsimp only [Function.comp_apply, Pi.pow_apply]
    exact hsq_eq S
  have hparseval := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr (mFourierCoeff_sq_hasSum_vol φ)
  have hφ_int : ∫ b : UnitAddTorus (Fin d), ‖φ b‖ ^ 2 ∂volume = ‖φ‖ ^ 2 := by
    have h : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.ofReal_pow]
    rw [L2.inner_def] at h
    have hre := congrArg RCLike.re h
    rw [← integral_re (L2.integrable_inner φ φ), RCLike.re_to_complex, Complex.ofReal_re] at hre
    refine (integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)).symm.trans hre
    rw [RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re]
    simp only [Complex.conj_re, Complex.conj_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hle_sq : ‖torusTestFieldLp α ρ gMode hg_mem φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have htsum_le := Summable.tsum_le_tsum (fun r ↦
        mul_le_of_le_one_left (sq_nonneg _) (inv_torusSpectralWeight_le_one hα0 hα1 hρ r))
      hnorm_sum.summable hparseval.summable
    have hpars_eq : (∑' r : Fin d → ℤ,
        ‖UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)‖ ^ 2) = ‖φ‖ ^ 2 :=
      hparseval.tsum_eq.trans hφ_int
    exact hnorm_sum.tsum_eq.symm.trans_le (htsum_le.trans_eq hpars_eq)
  exact ⟨hnorm_sum, (abs_le_of_sq_le_sq' hle_sq (norm_nonneg _)).2⟩

/-- `torusTestFieldLp` is unconditionally continuous (in fact $1$-Lipschitz linear) from
`Lp ℂ 2 volume` to `Lp ℂ 2 P`. -/
theorem continuous_torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    Continuous (torusTestFieldLp α ρ gMode hg_mem) := by
  rw [Metric.continuous_iff]
  intro φ ε hε
  refine ⟨ε, hε, fun {ψ} hψ ↦ ?_⟩
  have hsub : torusTestFieldLp α ρ gMode hg_mem ψ -
      torusTestFieldLp α ρ gMode hg_mem φ =
      torusTestFieldLp α ρ gMode hg_mem (ψ - φ) := by
    have h1 := hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ ψ
    have h2 := hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ φ
    have hdiff : HasSum (fun r : Fin d → ℤ ↦
        ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff ((ψ - φ : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) (-r)) •
          (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)))
        (torusTestFieldLp α ρ gMode hg_mem ψ - torusTestFieldLp α ρ gMode hg_mem φ) := by
      refine (h1.sub h2).congr_fun fun r ↦ ?_
      rw [mFourierCoeff_sub, mul_sub, sub_smul]
    exact hdiff.unique (hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ (ψ - φ))
  rw [dist_eq_norm, hsub]
  exact (norm_sq_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ (ψ - φ)).2.trans_lt
    (by simpa [dist_eq_norm] using hψ)

private lemma inner_gModeLp_torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gMode : (Fin d → ℤ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (r : Fin d → ℤ) (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ⟪(hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)), torusTestFieldLp α ρ gMode hg_mem φ⟫_ℂ =
      (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
        UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r) := by
  have horth := orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem
  have hs := (innerSL ℂ ((hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)))).hasSum
    (hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ φ)
  have hterm : ∀ s : Fin d → ℤ,
      innerSL ℂ ((hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)))
        (((Real.sqrt (torusSpectralWeight α ρ s) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-s)) •
          (hg_mem s).toLp (fun ω ↦ (gMode s ω : ℂ))) =
        if s = r then
          (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
            UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)
        else 0 := fun s ↦ by
    simp only [innerSL_apply_apply, inner_smul_right]
    by_cases hsr : s = r
    · subst hsr; simp [horth.1 s]
    · rw [horth.2 (Ne.symm hsr), mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
  rw [← innerSL_apply_apply ℂ]
  exact (hs.congr_fun fun s ↦ (hterm s).symm).unique (hasSum_ite_eq r _)

/-- Unconditional spectral covariance of `torusTestFieldLp` against test functions
`φ, ψ : Lp ℂ 2 volume`. -/
theorem inner_torusTestFieldLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (φ ψ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦
        (torusSpectralWeight α ρ r : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r) *
          star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-r)))
      (∫ ω, torusTestFieldLp α ρ gMode hg_mem φ ω *
        star (torusTestFieldLp α ρ gMode hg_mem ψ ω) ∂P) := by
  have hint_eq : (∫ ω, torusTestFieldLp α ρ gMode hg_mem φ ω *
        star (torusTestFieldLp α ρ gMode hg_mem ψ ω) ∂P) =
      ⟪torusTestFieldLp α ρ gMode hg_mem ψ, torusTestFieldLp α ρ gMode hg_mem φ⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [hint_eq]
  have hs := (innerSL ℂ (torusTestFieldLp α ρ gMode hg_mem ψ)).hasSum
    (hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ φ)
  refine hs.congr_fun fun r ↦ ?_
  have hw_nn : 0 ≤ torusSpectralWeight α ρ r := (pos_torusSpectralWeight hα0 hα1 hρ r).le
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm,
    inner_gModeLp_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ r ψ,
    starRingEnd_apply, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
      (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ = (torusSpectralWeight α ρ r : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hw_nn]
  calc (torusSpectralWeight α ρ r : ℂ)⁻¹ *
        UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r) *
        star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-r))
      = ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹) *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r) *
          star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-r)) := by rw [hsq]
    _ = ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r)) *
          (star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-r)) *
            (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)⁻¹) := by ring

/-- When $\rho_{-r} = \rho_r$, the covariance of `torusTestFieldLp` against test functions
`φ, ψ` takes the direct `mFourierCoeff · r` form. -/
theorem inner_torusTestFieldLp_of_even {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (hρ_even : ∀ r, ρ (-r) = ρ r)
    (φ ψ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦
        (torusSpectralWeight α ρ r : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) r *
          star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) r))
      (∫ ω, torusTestFieldLp α ρ gMode hg_mem φ ω *
        star (torusTestFieldLp α ρ gMode hg_mem ψ ω) ∂P) := by
  have hinner := inner_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ φ ψ
  have hneg := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hinner
  refine hneg.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, torusSpectralWeight_def, hρ_even r]

private lemma mFourierCoeff_star_eq_star_neg {d : ℕ}
    (ψ : C(UnitAddTorus (Fin d), ℂ)) (r : Fin d → ℤ) :
    star (UnitAddTorus.mFourierCoeff ψ r) =
      UnitAddTorus.mFourierCoeff (fun b : UnitAddTorus (Fin d) ↦ star (ψ b)) (-r) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, neg_neg, ← Complex.star_def]
  congr 1
  simpa [Complex.star_def] using (UnitAddTorus.mFourier_neg (n := -r) (x := b)).symm.trans
    (by rw [neg_neg])

/-- **Covariance identification with `torusKilledGreenMeasure` (`PropB` + `GFTorus`)**:
for smooth/Wiener-algebra test functions $\varphi, \psi \in C(\mathbb{T}^d, \mathbb{C})$
with $\sum_r |\widehat{\varphi}(r)| < \infty$ and $\sum_r |\widehat{\psi}(r)| < \infty$,
the $L^2(P)$ inner product of `torusTestFieldLp` equals the bilinear Green integral
$$\int_{\mathbb{T}^d} \overline{\psi(a)}
\left(\int_{\mathbb{T}^d} \varphi(b)\,G_\alpha(a, db)\right) da.$$ -/
theorem inner_torusTestFieldLp_eq_killedGreen {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gMode : (Fin d → ℤ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ_char : ∀ r, torusCharFun μ r = (ρ r : ℂ))
    (φ ψ : C(UnitAddTorus (Fin d), ℂ))
    (hφ_sum : Summable (UnitAddTorus.mFourierCoeff φ))
    (_hψ_sum : Summable (UnitAddTorus.mFourierCoeff ψ)) :
    ∫ ω, torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ φ) ω *
        star (torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ψ) ω) ∂P =
      ∫ a : UnitAddTorus (Fin d), star (ψ a) *
        (∫ b : UnitAddTorus (Fin d), φ b ∂(torusKilledGreenMeasure μ α a)) ∂volume := by
  have hρ_bd : ∀ r, |ρ r| ≤ 1 := fun r ↦ by
    have hnorm := norm_torusCharFun_le_one μ r
    rwa [hρ_char r, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hρ_even : ∀ r, ρ (-r) = ρ r := fun r ↦ by
    have h1 : torusCharFun μ (-r) = star (torusCharFun μ r) := by
      rw [torusCharFun_def, torusCharFun_def]
      change _ = starRingEnd ℂ _
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [UnitAddTorus.mFourier_neg]
    rw [hρ_char (-r), hρ_char r, Complex.star_def, Complex.conj_ofReal] at h1
    exact Complex.ofReal_injective h1
  have hcov := inner_torusTestFieldLp_of_even hg_ind hg_law hg_mem hα0 hα1 hρ_bd hρ_even
    (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ φ)
    (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ψ)
  simp_rw [mFourierCoeff_toLp_vol] at hcov
  have hG_series : ∀ a : UnitAddTorus (Fin d),
      star (ψ a) * (∫ b : UnitAddTorus (Fin d), φ b ∂(torusKilledGreenMeasure μ α a)) =
        ∑' r : Fin d → ℤ,
          (torusSpectralWeight α ρ r : ℂ)⁻¹ *
            UnitAddTorus.mFourierCoeff φ r *
            (star (ψ a) * UnitAddTorus.mFourier r a) := fun a ↦ by
    have hs := (integral_torusKilledGreenMeasure_hasSum μ hα0 hα1 a φ hφ_sum).mul_left (star (ψ a))
    rw [← hs.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    have hw : 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r) =
        (torusSpectralWeight α ρ r : ℂ) := by
      rw [hρ_char r, torusSpectralWeight_def]; push_cast; rfl
    rw [hw]; ring
  have htsum_eq :
      (∫ a : UnitAddTorus (Fin d),
        star (ψ a) * (∫ b : UnitAddTorus (Fin d), φ b ∂(torusKilledGreenMeasure μ α a)) ∂volume) =
      ∑' r : Fin d → ℤ,
        ∫ a : UnitAddTorus (Fin d),
          (torusSpectralWeight α ρ r : ℂ)⁻¹ *
            UnitAddTorus.mFourierCoeff φ r *
            (star (ψ a) * UnitAddTorus.mFourier r a) ∂volume := by
    simp_rw [hG_series]
    have hbd_sum : ∑' r : Fin d → ℤ, ∫⁻ a : UnitAddTorus (Fin d),
        ‖(torusSpectralWeight α ρ r : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff φ r *
          (star (ψ a) * UnitAddTorus.mFourier r a)‖ₑ ∂volume ≠ ∞ := by
      have hle_r (r : Fin d → ℤ) : ∫⁻ a : UnitAddTorus (Fin d),
          ‖(torusSpectralWeight α ρ r : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff φ r *
            (star (ψ a) * UnitAddTorus.mFourier r a)‖ₑ ∂volume ≤
          ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖) := by
        calc ∫⁻ a : UnitAddTorus (Fin d),
              ‖(torusSpectralWeight α ρ r : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff φ r *
                (star (ψ a) * UnitAddTorus.mFourier r a)‖ₑ ∂volume
            ≤ ∫⁻ _a : UnitAddTorus (Fin d),
                ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖) ∂volume := by
              refine lintegral_mono fun a ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (pos_torusSpectralWeight hα0 hα1 hρ_bd r).le,
                norm_star, UnitAddTorus.norm_mFourier_apply, mul_one]
              calc (torusSpectralWeight α ρ r)⁻¹ * ‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ a‖
                  ≤ 1 * ‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖ := by
                    gcongr
                    · exact inv_torusSpectralWeight_le_one hα0 hα1 hρ_bd r
                    · exact ψ.norm_coe_le_norm a
                _ = ‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖ := by rw [one_mul]
          _ = ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖) := by simp
      refine ne_of_lt ((tsum_le_tsum hle_r).trans_lt ?_)
      have hsum_norm : Summable fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff φ r‖ * ‖ψ‖ :=
        hφ_sum.norm.mul_right ‖ψ‖
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_norm]
      exact ENNReal.ofReal_lt_top
    exact integral_tsum (fun r ↦ ((continuous_const.mul
      ((continuous_star.comp ψ.continuous).mul
        (UnitAddTorus.mFourier r).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable) hbd_sum
  rw [htsum_eq]
  have hterm_int : ∀ r : Fin d → ℤ,
      ∫ a : UnitAddTorus (Fin d),
        (torusSpectralWeight α ρ r : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff φ r *
          (star (ψ a) * UnitAddTorus.mFourier r a) ∂volume =
      (torusSpectralWeight α ρ r : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff φ r *
        star (UnitAddTorus.mFourierCoeff ψ r) := fun r ↦ by
    rw [integral_const_mul]
    congr 1
    have hst := mFourierCoeff_star_eq_star_neg ψ r
    rw [hst, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only; rw [smul_eq_mul, neg_neg, mul_comm]
  simp_rw [hterm_int]
  exact hcov.tsum_eq.symm

/-- **Mode recovery from `torusTestFieldLp` (`GFTorus`,
`GaussianCircle21SPARevision.tex:1371-1375`)**:
evaluating `torusTestFieldLp` on the test character `mFourierLp 2 (-r)` (representing
$\int_{\mathbb{T}^d} e^{2\pi i r \cdot b} g_b\,db$) and scaling by $\sqrt{w_r}$ recovers
`(hg_mem r).toLp gMode r` unconditionally for every $r \in \mathbb{Z}^d$. -/
theorem torusTestFieldLp_mode {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (r : Fin d → ℤ) :
    (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) •
        torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (UnitAddTorus.mFourier (-r))) =
      (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) := by
  have hw_pos : 0 < torusSpectralWeight α ρ r := pos_torusSpectralWeight hα0 hα1 hρ r
  have hw_ne : (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hw_pos)
  have hsum := ((continuous_const_smul (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) :
      Continuous fun x : Lp ℂ 2 P ↦
        (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) • x).continuousAt.tendsto.comp
    (hasSum_torusTestFieldLp hg_ind hg_law hg_mem hα0 hα1 hρ
      (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier (-r)))))
  have hterm : ∀ s : Fin d → ℤ,
      (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) •
        (((Real.sqrt (torusSpectralWeight α ρ s) : ℂ)⁻¹ *
          UnitAddTorus.mFourierCoeff
            ((ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (UnitAddTorus.mFourier (-r)) : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) (-s)) •
          (hg_mem s).toLp (fun ω ↦ (gMode s ω : ℂ))) =
        if s = r then (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) else 0 := fun s ↦ by
    rw [mFourierCoeff_toLp_vol, mFourierCoeff_mFourier_vol (-r) (-s)]
    by_cases hsr : s = r
    · subst hsr
      simp only [↓reduceIte, mul_one, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
    · have hne : -r ≠ -s := fun h ↦ hsr (neg_inj.mp h).symm
      simp [hne, hsr]
  have hres : HasSum (fun s : Fin d → ℤ ↦
      if s = r then (hg_mem r).toLp (fun ω ↦ (gMode r ω : ℂ)) else (0 : Lp ℂ 2 P))
      ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ) •
        torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (UnitAddTorus.mFourier (-r)))) := by
    refine hsum.congr' (Filter.Eventually.of_forall fun S ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ hterm s
  exact hres.unique (hasSum_ite_eq r _)

/-- Exact $L^2(P)$-a.e. recovery of the independent standard normal modes `(gMode r)` from
testing `torusTestFieldLp` against `mFourier (-r)`. -/
theorem torusTestFieldLp_re_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gMode : (Fin d → ℤ) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun gMode P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (gMode r) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ r, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    (∀ r : Fin d → ℤ,
      (fun ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
          (torusTestFieldLp α ρ gMode hg_mem
            (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (UnitAddTorus.mFourier (-r))) ω).re) =ᵐ[P] gMode r) ∧
      ProbabilityTheory.iIndepFun
        (fun r ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
          (torusTestFieldLp α ρ gMode hg_mem
            (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (UnitAddTorus.mFourier (-r))) ω).re) P ∧
      ∀ r : Fin d → ℤ, ProbabilityTheory.HasLaw
        (fun ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
          (torusTestFieldLp α ρ gMode hg_mem
            (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (UnitAddTorus.mFourier (-r))) ω).re)
        (ProbabilityTheory.gaussianReal 0 1) P := by
  have hae : ∀ r : Fin d → ℤ,
      (fun ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
        (torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (UnitAddTorus.mFourier (-r))) ω).re) =ᵐ[P] gMode r := fun r ↦ by
    have heq := torusTestFieldLp_mode hg_ind hg_law hg_mem hα0 hα1 hρ r
    have hcoe := Lp.coeFn_smul (Real.sqrt (torusSpectralWeight α ρ r) : ℂ)
      (torusTestFieldLp α ρ gMode hg_mem
        (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (UnitAddTorus.mFourier (-r))))
    filter_upwards [hcoe, (hg_mem r).coeFn_toLp] with ω h1 h2
    have hpt : (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) *
        (torusTestFieldLp α ρ gMode hg_mem
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (UnitAddTorus.mFourier (-r))) ω) = (gMode r ω : ℂ) := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← h1, heq, h2]
    have hre := congrArg Complex.re hpt
    simpa [Complex.mul_re] using hre
  exact ⟨hae, hg_ind.congr (fun r ↦ (hae r).symm), fun r ↦ (hg_law r).congr (hae r)⟩

/-- Canonical unconditional non-vacuous joint-hypothesis probability realization of
`torusTestFieldLp` on `Measure.infinitePi (fun _ : Fin d → ℤ ↦ gaussianReal 0 1)` for every
`d : ℕ`, `α ∈ [0, 1)`, and `ρ` with `|ρ r| ≤ 1` (`PropB`, `GFTorus`, lines 1362–1401). -/
theorem torusTestFieldLp_infinitePi_realization {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    let Ω := (Fin d → ℤ) → ℝ
    let P : Measure Ω := Measure.infinitePi fun _ : Fin d → ℤ ↦ ProbabilityTheory.gaussianReal 0 1
    let gMode : (Fin d → ℤ) → Ω → ℝ := fun r ω ↦ ω r
    ∃ hg_mem : ∀ r : Fin d → ℤ, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P,
      IsProbabilityMeasure P ∧
        (∀ φ ψ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))),
          HasSum (fun r : Fin d → ℤ ↦
              (torusSpectralWeight α ρ r : ℂ)⁻¹ *
                UnitAddTorus.mFourierCoeff (φ : UnitAddTorus (Fin d) → ℂ) (-r) *
                star (UnitAddTorus.mFourierCoeff (ψ : UnitAddTorus (Fin d) → ℂ) (-r)))
            (∫ ω, torusTestFieldLp α ρ gMode hg_mem φ ω *
              star (torusTestFieldLp α ρ gMode hg_mem ψ ω) ∂P)) ∧
        ProbabilityTheory.iIndepFun
          (fun r ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
            (torusTestFieldLp α ρ gMode hg_mem
              (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
                (UnitAddTorus.mFourier (-r))) ω).re) P ∧
        (∀ r : Fin d → ℤ, ProbabilityTheory.HasLaw
          (fun ω ↦ Real.sqrt (torusSpectralWeight α ρ r) *
            (torusTestFieldLp α ρ gMode hg_mem
              (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
                (UnitAddTorus.mFourier (-r))) ω).re)
          (ProbabilityTheory.gaussianReal 0 1) P) := by
  intro Ω P gMode
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind := gaussianReal_infinitePi_iIndepFun (ι := Fin d → ℤ)
  have hlaw := gaussianReal_infinitePi_hasLaw (ι := Fin d → ℤ)
  have hmem : ∀ r : Fin d → ℤ, MemLp (fun ω ↦ (gMode r ω : ℂ)) 2 P :=
    fun r ↦ memLp_ofReal_stdGaussian (hlaw r)
  have hrec := torusTestFieldLp_re_iIndepFun hind hlaw hmem hα0 hα1 hρ
  exact ⟨hmem, hprob, fun φ ψ ↦ inner_torusTestFieldLp hind hlaw hmem hα0 hα1 hρ φ ψ,
    hrec.2.1, hrec.2.2⟩

/-! ### 3. Abstract Centered Gaussian Process on Torus Test Functions (`GFTorus`) -/

/-- **General finite-marginal independence theorem**: any real centered `IsGaussianProcess`
$(X_r)_{r \in \iota}$ with orthonormal covariance $\mathbb{E}[X_r^2] = 1$ and
$\mathbb{E}[X_r X_s] = 0$ ($r \neq s$) is mutually independent (`iIndepFun`) with
$X_r \sim \mathcal{N}(0, 1)$. -/
theorem isGaussianProcess_stdGaussian_of_orthonormal_cov {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gp : ProbabilityTheory.IsGaussianProcess X P)
    (hX_mean : ∀ r : ι, ∫ ω, X r ω ∂P = 0)
    (hX_var : ∀ r : ι, ∫ ω, X r ω ^ 2 ∂P = 1)
    (hX_cov : ∀ r s : ι, r ≠ s → ∫ ω, X r ω * X s ω ∂P = 0) :
    ProbabilityTheory.iIndepFun X P ∧
      ∀ r : ι, ProbabilityTheory.HasLaw (X r) (ProbabilityTheory.gaussianReal 0 1) P := by
  have hind : ProbabilityTheory.iIndepFun X P := by
    rw [ProbabilityTheory.iIndepFun_iff_finset]
    intro I
    refine (hX_gp.hasGaussianLaw I).iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
    have hi_mem : MemLp (X i.1) 2 P := (hX_gp.hasGaussianLaw_eval i.1).memLp_two
    have hj_mem : MemLp (X j.1) 2 P := (hX_gp.hasGaussianLaw_eval j.1).memLp_two
    change cov[X i.1, X j.1; P] = 0
    rw [ProbabilityTheory.covariance_eq_sub hi_mem hj_mem, hX_mean i.1, hX_mean j.1, mul_zero,
      sub_zero]
    exact hX_cov i.1 j.1 fun h ↦ hij (Subtype.ext h)
  refine ⟨hind, fun r ↦ ?_⟩
  have hgauss := hX_gp.hasGaussianLaw_eval r
  have hmem : MemLp (X r) 2 P := hgauss.memLp_two
  have hvar : ProbabilityTheory.variance (X r) P = 1 := by
    rw [← ProbabilityTheory.covariance_self hmem.aemeasurable,
      ProbabilityTheory.covariance_eq_sub hmem hmem, hX_mean r, mul_zero, sub_zero]
    simp_rw [Pi.mul_apply, ← sq]
    exact hX_var r
  have hmap : P.map (X r) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [hgauss.map_eq_gaussianReal, hX_mean r, hvar, Real.toNNReal_one]
  exact ⟨hgauss.aemeasurable, hmap⟩

/-- Every finite marginal $I \subset \iota$ of an orthonormal centered Gaussian process has the
exact product law $\mathcal{N}(0, 1)^{\otimes I}$. -/
theorem hasLaw_pi_stdGaussian_of_isGaussianProcess {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gp : ProbabilityTheory.IsGaussianProcess X P)
    (hX_mean : ∀ r : ι, ∫ ω, X r ω ∂P = 0)
    (hX_var : ∀ r : ι, ∫ ω, X r ω ^ 2 ∂P = 1)
    (hX_cov : ∀ r s : ι, r ≠ s → ∫ ω, X r ω * X s ω ∂P = 0)
    (I : Finset ι) :
    ProbabilityTheory.HasLaw (fun ω ↦ I.restrict (X · ω))
      (Measure.pi fun _ : I ↦ ProbabilityTheory.gaussianReal 0 1) P := by
  obtain ⟨hind, hlaw⟩ :=
    isGaussianProcess_stdGaussian_of_orthonormal_cov hX_gp hX_mean hX_var hX_cov
  have hindI := (ProbabilityTheory.iIndepFun_iff_finset.mp hind) I
  have hmap := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun r : I ↦ (hlaw r.1).aemeasurable)).mp hindI
  refine ⟨aemeasurable_pi_iff.mpr fun r ↦ (hlaw r.1).aemeasurable, ?_⟩
  rw [show (fun ω ↦ I.restrict (X · ω)) = fun ω (r : I) ↦ X r.1 ω from rfl, hmap]
  congr 1; funext r; exact (hlaw r.1).map_eq

/-- **Generalized torus Gaussian field independence (`GFTorus`,
`GaussianCircle21SPARevision.tex:1368-1401`)**: if $X$ is a centered conjugate-symmetric
(`X (conj φ) = star (X φ)`) generalized field indexed by continuous test functions
`C(UnitAddTorus (Fin d), ℂ)` with `torusKilledGreenMeasure μ α` covariance
$$\mathbb{E}[X(\varphi) \overline{X(\psi)}] = \int_{\mathbb{T}^d} \overline{\psi(a)}
\left(\int_{\mathbb{T}^d} \varphi(b)\,G_\alpha(a, db)\right) da$$
and jointly Gaussian evaluated modes `r ↦ (√w_r * X (mFourier (-r)) ·).re`, then the normalized
Fourier modes are mutually independent $\mathcal{N}(0, 1)$ random variables! (Non-vacuously
satisfied by `torusTestFieldLp`!) -/
theorem torusTestMode_re_iIndepFun_of_isGaussianProcess {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ_char : ∀ r, torusCharFun μ r = (ρ r : ℂ))
    (X : C(UnitAddTorus (Fin d), ℂ) → Ω → ℂ)
    (hX_mem : ∀ φ, MemLp (X φ) 2 P)
    (hX_real : ∀ r : Fin d → ℤ, ∀ ω : Ω, (X (UnitAddTorus.mFourier (-r)) ω).im = 0)
    (hX_mean : ∀ r : Fin d → ℤ, ∫ ω, X (UnitAddTorus.mFourier (-r)) ω ∂P = 0)
    (hX_cov : ∀ r s : Fin d → ℤ,
      ∫ ω, X (UnitAddTorus.mFourier (-r)) ω *
          star (X (UnitAddTorus.mFourier (-s)) ω) ∂P =
        ∫ a : UnitAddTorus (Fin d), star (UnitAddTorus.mFourier (-s) a) *
          (∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b
            ∂(torusKilledGreenMeasure μ α a)) ∂volume)
    (hmode_gp : ProbabilityTheory.IsGaussianProcess
      (fun (r : Fin d → ℤ) ω ↦
        Real.sqrt (torusSpectralWeight α ρ r) * (X (UnitAddTorus.mFourier (-r)) ω).re) P) :
    ProbabilityTheory.iIndepFun
      (fun (r : Fin d → ℤ) ω ↦
        Real.sqrt (torusSpectralWeight α ρ r) * (X (UnitAddTorus.mFourier (-r)) ω).re) P ∧
      ∀ r : Fin d → ℤ, ProbabilityTheory.HasLaw
        (fun ω ↦
          Real.sqrt (torusSpectralWeight α ρ r) * (X (UnitAddTorus.mFourier (-r)) ω).re)
        (ProbabilityTheory.gaussianReal 0 1) P := by
  have hρ_bd : ∀ r, |ρ r| ≤ 1 := fun r ↦ by
    have hnorm := norm_torusCharFun_le_one μ r
    rwa [hρ_char r, Complex.norm_real, Real.norm_eq_abs] at hnorm
  let M : (Fin d → ℤ) → Ω → ℝ := fun r ω ↦
    Real.sqrt (torusSpectralWeight α ρ r) * (X (UnitAddTorus.mFourier (-r)) ω).re
  have hM_mean : ∀ r : Fin d → ℤ, ∫ ω, M r ω ∂P = 0 := fun r ↦ by
    dsimp only [M]
    rw [integral_const_mul]
    have hint_re : ∫ ω, (X (UnitAddTorus.mFourier (-r)) ω).re ∂P = 0 := by
      have hre := integral_re ((hX_mem (UnitAddTorus.mFourier (-r))).integrable one_le_two)
      change ∫ ω, RCLike.re (X (UnitAddTorus.mFourier (-r)) ω) ∂P = _ at hre
      rw [hX_mean r, RCLike.re_to_complex, Complex.zero_re] at hre
      exact hre
    rw [hint_re, mul_zero]
  have hM_cov : ∀ r s : Fin d → ℤ, ∫ ω, M r ω * M s ω ∂P = if r = s then 1 else 0 := fun r s ↦ by
    have hmul_eq : ∀ ω : Ω, (M r ω * M s ω : ℝ) =
        RCLike.re ((Real.sqrt (torusSpectralWeight α ρ r) : ℂ) *
          (Real.sqrt (torusSpectralWeight α ρ s) : ℂ) *
          (X (UnitAddTorus.mFourier (-r)) ω * star (X (UnitAddTorus.mFourier (-s)) ω))) :=
      fun ω ↦ by
        dsimp only [M]
        rw [RCLike.re_to_complex, ← Complex.ofReal_mul]
        have hre : (X (UnitAddTorus.mFourier (-r)) ω *
            star (X (UnitAddTorus.mFourier (-s)) ω)).re =
            (X (UnitAddTorus.mFourier (-r)) ω).re *
              (X (UnitAddTorus.mFourier (-s)) ω).re := by
          simp [Complex.mul_re, hX_real r ω, hX_real s ω]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
        ring
    have hint_prod : Integrable (fun ω ↦
        (Real.sqrt (torusSpectralWeight α ρ r) : ℂ) *
          (Real.sqrt (torusSpectralWeight α ρ s) : ℂ) *
          (X (UnitAddTorus.mFourier (-r)) ω * star (X (UnitAddTorus.mFourier (-s)) ω))) P := by
      have hstar : MemLp (fun ω ↦ star (X (UnitAddTorus.mFourier (-s)) ω)) 2 P :=
        (hX_mem (UnitAddTorus.mFourier (-s))).mono
          (continuous_star.comp_aestronglyMeasurable
            (hX_mem (UnitAddTorus.mFourier (-s))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by simp)
      exact ((hX_mem (UnitAddTorus.mFourier (-r))).integrable_mul hstar).const_mul _
    simp_rw [hmul_eq, integral_re hint_prod, integral_const_mul, hX_cov r s]
    have hG_int : (∫ a : UnitAddTorus (Fin d), star (UnitAddTorus.mFourier (-s) a) *
        (∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b
          ∂(torusKilledGreenMeasure μ α a)) ∂volume) =
        if r = s then (torusSpectralWeight α ρ (-r) : ℂ)⁻¹ else 0 := by
      have hev : ∀ a : UnitAddTorus (Fin d),
          star (UnitAddTorus.mFourier (-s) a) *
            (∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b
              ∂(torusKilledGreenMeasure μ α a)) =
          (torusSpectralWeight α ρ (-r) : ℂ)⁻¹ *
            (UnitAddTorus.mFourier s a * UnitAddTorus.mFourier (-r) a) := fun a ↦ by
        rw [integral_mFourier_torusKilledGreenMeasure μ hα0 hα1 (-r) a]
        have hw : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (-r))) =
            (torusSpectralWeight α ρ (-r) : ℂ) := by
          rw [hρ_char (-r), torusSpectralWeight_def]; push_cast; rfl
        have hst : star (UnitAddTorus.mFourier (-s) a) = UnitAddTorus.mFourier s a := by
          rw [Complex.star_def, ← UnitAddTorus.mFourier_neg, neg_neg]
        rw [hw, hst]; ring
      simp_rw [hev, integral_const_mul]
      have hfour : (∫ a : UnitAddTorus (Fin d),
          UnitAddTorus.mFourier s a * UnitAddTorus.mFourier (-r) a ∂volume) =
          if r = s then 1 else 0 := by
        have h := mFourierCoeff_mFourier_vol (-r) (-s)
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at h
        have heq : (∫ a : UnitAddTorus (Fin d),
            UnitAddTorus.mFourier s a * UnitAddTorus.mFourier (-r) a ∂volume) =
            ∫ a : UnitAddTorus (Fin d),
              UnitAddTorus.mFourier (-(-s)) a • UnitAddTorus.mFourier (-r) a := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
          dsimp only; rw [neg_neg, smul_eq_mul]
        rw [heq, h]
        split_ifs with h1 h2 <;> simp_all [neg_inj]
      rw [hfour]; split_ifs <;> simp
    have hρ_even : ρ (-r) = ρ r := by
      have h1 : torusCharFun μ (-r) = star (torusCharFun μ r) := by
        rw [torusCharFun_def, torusCharFun_def]
        change _ = starRingEnd ℂ _
        rw [← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        rw [UnitAddTorus.mFourier_neg]
      rw [hρ_char (-r), hρ_char r, Complex.star_def, Complex.conj_ofReal] at h1
      exact Complex.ofReal_injective h1
    rw [hG_int]
    split_ifs with hrs
    · subst hrs
      have hw_pos : 0 < torusSpectralWeight α ρ r := pos_torusSpectralWeight hα0 hα1 hρ_bd r
      have hw_even : torusSpectralWeight α ρ (-r) = torusSpectralWeight α ρ r := by
        simp [hρ_even]
      rw [hw_even, ← Complex.ofReal_mul, Real.mul_self_sqrt hw_pos.le,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne',
        RCLike.re_to_complex, Complex.ofReal_re]
    · simp
  exact isGaussianProcess_stdGaussian_of_orthonormal_cov hmode_gp hM_mean
    (fun r ↦ by simpa [M, sq] using hM_cov r r)
    (fun r s hrs ↦ by simpa [M, hrs] using hM_cov r s)

end

end Papers.arxiv_2602_19469
