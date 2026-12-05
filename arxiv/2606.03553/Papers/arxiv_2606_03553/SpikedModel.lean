module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Papers.arxiv_2606_03553.EstimationError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generative Spiked Covariance Models and Folded-Normal Concentration (`arXiv:2606.03553v1`)

This module formalizes the generative rank-$1$ and full spectral spiked covariance data models and
the folded-normal moment and sub-Gaussian concentration bounds for linear projections of spiked
samples from Vävinggren, Bach, Teixeira, Zachariah, and Ribeiro (`arXiv:2606.03553v1`).

## Main declarations

* `spikedSampleVec`, `spikedDataMatrix`, `IsSpikedGaussianDraw`, `IsSpikedGaussianMatrixDraw`,
  `spikedCanonicalMeasure`, `isSpikedGaussianMatrixDraw_canonical`: rank-$1$ generative spiked
  model and inhabited $n$-sample product Gaussian probability space.
* `integral_spikedDataMatrix_eq_zero`, `cov_spikedDataMatrix_eq_spikedCovMatrix`,
  `hasLaw_dotProduct_spikedDataMatrix_row`: zero mean, population covariance recovery, and exact
  Gaussian projection law $u^\top x_i \sim \mathcal{N}(0, u^\top \Sigma_* u)$.
* `spectralDataMatrix`, `spectralDataMatrix_row`, `integral_spectralDataMatrix_eq_zero`,
  `cov_spectralDataMatrix_eq_spectralCovMatrix`, `kSpikedSpectrum`,
  `spectralCovMatrix_eq_multiSpikedCovMatrix`: full spectral generative model and $k$-spiked bridge.
* `hasLaw_abs_foldedNormal_of_gaussian`, `integral_abs_of_hasLaw_gaussian`,
  `variance_abs_of_hasLaw_gaussian`, `two_mul_cdf_gaussianReal_le_exp`,
  `hasSubgaussianMGF_abs_sub_mean_of_gaussian`: folded-normal moments and sub-Gaussian MGF.
* `measureReal_sum_abs_sub_mean_ge_le`, `measureReal_spiked_l1VecNorm_le`: Hoeffding upper-tail and
  high-probability $(1 - 2\gamma)$ bound on $\frac{1}{n} \|X(\alpha - \beta_*)\|_1$.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Appendix A.2 (lines 688--705) and Appendix B.6 (lines 1310--1350):
* Appendix A.2 (lines 691--704): `spikedSampleVec`, `spikedDataMatrix`, `IsSpikedGaussianDraw`,
  `IsSpikedGaussianMatrixDraw`, `isSpikedGaussianMatrixDraw_canonical`,
  `integral_spikedDataMatrix_eq_zero`, `cov_spikedDataMatrix_eq_spikedCovMatrix`,
  `spectralDataMatrix`, `spectralDataMatrix_row`, `integral_spectralDataMatrix_eq_zero`,
  `cov_spectralDataMatrix_eq_spectralCovMatrix`, `kSpikedSpectrum`,
  `spectralCovMatrix_eq_multiSpikedCovMatrix`, `spectralCovMatrix_eq_multiSpikedCovMatrix_of_spec`.
* Appendix B.6 Remark proof (lines 1311--1350): `hasLaw_dotProduct_spikedDataMatrix_row`,
  `hasLaw_abs_foldedNormal_of_gaussian`, `integral_abs_of_hasLaw_gaussian`,
  `variance_abs_of_hasLaw_gaussian`, `two_mul_cdf_gaussianReal_le_exp`,
  `hasSubgaussianMGF_abs_sub_mean_of_gaussian`, `measureReal_sum_abs_sub_mean_ge_le`,
  `measureReal_mean_abs_ge_le`, `measureReal_spiked_l1VecNorm_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2606_03553

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Gaussian moment and linear-combination helpers -/

private lemma isProbabilityMeasure_of_hasLaw {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : HasLaw X μ P) : IsProbabilityMeasure P := ⟨by
  rw [show (Set.univ : Set Ω) = X ⁻¹' Set.univ from rfl,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, hX.map_eq]
  exact measure_univ⟩

private lemma integral_eq_zero_of_hasLaw_stdGaussian {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : ∫ ω, X ω ∂P = 0 := by
  have hid := integral_map hX.aemeasurable (aestronglyMeasurable_id (μ := P.map X))
  simpa [hX.map_eq, integral_id_gaussianReal] using hid.symm

private lemma integral_sq_eq_one_of_hasLaw_stdGaussian {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hsq := integral_map hX.aemeasurable ((continuous_pow 2).aestronglyMeasurable (μ := P.map X))
  rw [hX.map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hsq; simpa using hsq.symm

private lemma memLp_two_of_hasLaw_stdGaussian {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : MemLp X 2 P := by
  have hm : MemLp id (2 : ℝ≥0) (P.map X) := by rw [hX.map_eq]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff hm.aestronglyMeasurable hX.aemeasurable).mp hm

private lemma integrable_of_hasLaw_stdGaussian {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : Integrable X P := by
  have hm : MemLp id (1 : ℝ≥0) (P.map X) := by rw [hX.map_eq]; exact memLp_id_gaussianReal 1
  simpa [memLp_one_iff_integrable] using
    (memLp_map_measure_iff hm.aestronglyMeasurable hX.aemeasurable).mp hm

private lemma integrable_mul_of_hasLaw_stdGaussian {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  (memLp_two_of_hasLaw_stdGaussian hX).integrable_mul (memLp_two_of_hasLaw_stdGaussian hY)

private lemma integral_mul_eq_zero_of_indep_stdGaussian {X Y : Ω → ℝ} (hind : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind hX.aemeasurable.aestronglyMeasurable
    hY.aemeasurable.aestronglyMeasurable, integral_eq_zero_of_hasLaw_stdGaussian hX, zero_mul]

private lemma hasLaw_finset_sum_mul_stdGaussian {ι : Type*} [IsProbabilityMeasure P]
    {g : ι → Ω → ℝ} (c : ι → ℝ) (hindep : iIndepFun g P)
    (hlaw : ∀ a : ι, HasLaw (g a) (gaussianReal 0 1) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ a ∈ s, c a * g a ω) (gaussianReal 0 (∑ a ∈ s, (c a ^ 2).toNNReal)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by rw [Measure.map_const]; simp⟩
  | @insert a s ha ih =>
    have hpair := hindep.indepFun_finset₀ ({a} : Finset ι) s
      (Finset.disjoint_singleton_left.mpr ha) fun b ↦ (hlaw b).aemeasurable
    let a₀ : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    have hφL : Measurable fun f : ({a} : Finset ι) → ℝ ↦ c a * f a₀ :=
      measurable_const.mul (measurable_pi_apply a₀)
    have hφR : Measurable fun f : s → ℝ ↦ ∑ b : s, c b * f b :=
      Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.mul (measurable_pi_apply b)
    have hind_sum : (fun ω ↦ c a * g a ω) ⟂ᵢ[P] (fun ω ↦ ∑ b ∈ s, c b * g b ω) :=
      (hpair.comp hφL hφR).congr (ae_of_all _ fun _ ↦ rfl)
        (ae_of_all _ fun ω ↦ Finset.sum_attach s (fun b ↦ c b * g b ω))
    have hv : NNReal.mk (c a ^ 2) (sq_nonneg _) * 1 = (c a ^ 2).toNNReal := by
      apply NNReal.eq; simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have hlaw_head : HasLaw (fun ω ↦ c a * g a ω) (gaussianReal 0 (c a ^ 2).toNNReal) P := by
      rw [← hv]; simpa using gaussianReal_const_mul (hlaw a) (c a)
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_sum hlaw_head ih
    refine ⟨(hlaw_head.aemeasurable.add ih.aemeasurable).congr
      (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert ha]), ?_⟩
    rw [show (fun ω ↦ ∑ b ∈ insert a s, c b * g b ω) =
      (fun ω ↦ c a * g a ω) + (fun ω ↦ ∑ b ∈ s, c b * g b ω) by ext ω; simp [Finset.sum_insert ha],
      hmap, zero_add, Finset.sum_insert ha]

private lemma one_sub_measureReal_ge_le_measureReal_le [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS : AEMeasurable S P) (b : ℝ) : 1 - P.real {ω | b ≤ S ω} ≤ P.real {ω | S ω ≤ b} := by
  have hcompl : {ω | S ω ≤ b} = (S ⁻¹' Set.Ioi b)ᶜ := by ext ω; simp
  have hmono : P.real (S ⁻¹' Set.Ioi b) ≤ P.real {ω | b ≤ S ω} :=
    measureReal_mono fun _ hω ↦ le_of_lt hω
  rw [hcompl, probReal_compl_eq_one_sub₀ (hS.nullMeasurable measurableSet_Ioi)]; linarith

/-! ### 2. Rank-1 generative spiked covariance model -/

/-- Single-sample rank-$1$ spiked observation $x = \sqrt{\tau} z \beta_* + w \in \mathbb{R}^d$. -/
def spikedSampleVec {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (z : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  √τ • (z • βStar) + w

/-- Definitional equality for `spikedSampleVec`. -/
lemma spikedSampleVec_def {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (z : ℝ) (w : Fin d → ℝ) :
    spikedSampleVec τ βStar z w = √τ • (z • βStar) + w := by rfl

/-- Coordinate evaluation of `spikedSampleVec`. -/
@[simp] lemma spikedSampleVec_apply {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (z : ℝ) (w : Fin d → ℝ)
    (j : Fin d) : spikedSampleVec τ βStar z w j = √τ * (z * βStar j) + w j := by
  rw [spikedSampleVec_def]; simp

/-- Generative $n \times d$ spiked data matrix with rows
$x_i(\omega) = \sqrt{\tau} z_i(\omega) \beta_* + w_i(\omega)$. -/
def spikedDataMatrix {Ω' : Type*} {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (z : Fin n → Ω' → ℝ)
    (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ spikedSampleVec τ βStar (z i ω) (fun k ↦ w i k ω) j

/-- Definitional equality for `spikedDataMatrix`. -/
lemma spikedDataMatrix_def {Ω' : Type*} {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ)
    (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    spikedDataMatrix τ βStar z w ω =
      Matrix.of fun i j ↦ spikedSampleVec τ βStar (z i ω) (fun k ↦ w i k ω) j := by rfl

/-- Entrywise evaluation of `spikedDataMatrix`. -/
@[simp] lemma spikedDataMatrix_apply {Ω' : Type*} {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ)
    (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') (i : Fin n) (j : Fin d) :
    spikedDataMatrix τ βStar z w ω i j = √τ * (z i ω * βStar j) + w i j ω := by
  rw [spikedDataMatrix_def]; simp

/-- Row evaluation of `spikedDataMatrix` in terms of `spikedSampleVec`. -/
@[simp] lemma spikedDataMatrix_row {Ω' : Type*} {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ)
    (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') (i : Fin n) :
    spikedDataMatrix τ βStar z w ω i = spikedSampleVec τ βStar (z i ω) (fun k ↦ w i k ω) := by
  ext j; simp

/-- Single-sample standard Gaussian spiked noise draw on `Unit ⊕ Fin d`. -/
structure IsSpikedGaussianDraw (P : Measure Ω) {d : ℕ} (z : Ω → ℝ) (w : Fin d → Ω → ℝ) : Prop where
  indep : iIndepFun (Sum.elim (fun _ : Unit ↦ z) w) P
  hasLaw_z : HasLaw z (gaussianReal 0 1) P
  hasLaw_w : ∀ j : Fin d, HasLaw (w j) (gaussianReal 0 1) P

/-- Multi-sample standard Gaussian spiked noise draw across `Fin n × (Unit ⊕ Fin d)`. -/
structure IsSpikedGaussianMatrixDraw (P : Measure Ω) {n d : ℕ}
    (z : Fin n → Ω → ℝ) (w : Fin n → Fin d → Ω → ℝ) : Prop where
  indep : iIndepFun
    (fun p : Fin n × (Unit ⊕ Fin d) ↦ Sum.elim (fun _ : Unit ↦ z p.1) (w p.1) p.2) P
  hasLaw_z : ∀ i : Fin n, HasLaw (z i) (gaussianReal 0 1) P
  hasLaw_w : ∀ (i : Fin n) (j : Fin d), HasLaw (w i j) (gaussianReal 0 1) P

/-- Extracting row `i` from `IsSpikedGaussianMatrixDraw` yields `IsSpikedGaussianDraw`. -/
theorem IsSpikedGaussianMatrixDraw.row {n d : ℕ} {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (h : IsSpikedGaussianMatrixDraw P z w) (i : Fin n) : IsSpikedGaussianDraw P (z i) (w i) where
  indep := by
    have hinj : Function.Injective (fun q : Unit ⊕ Fin d ↦ (i, q)) :=
      fun _ _ heq ↦ (Prod.mk.inj heq).2
    simpa using h.indep.precomp hinj
  hasLaw_z := h.hasLaw_z i
  hasLaw_w := h.hasLaw_w i

/-- Mutual independence of the latent signal coordinates `z i` across samples `i : Fin n`. -/
theorem IsSpikedGaussianMatrixDraw.indep_z {n d : ℕ} {z : Fin n → Ω → ℝ}
    {w : Fin n → Fin d → Ω → ℝ} (h : IsSpikedGaussianMatrixDraw P z w) : iIndepFun z P := by
  simpa using h.indep.precomp (fun _ _ heq ↦ congrArg Prod.fst heq :
    Function.Injective fun i : Fin n ↦ (i, (Sum.inl () : Unit ⊕ Fin d)))

/-- Mutual independence of the full per-sample latent vectors `(z i, w i)` across `i : Fin n`. -/
theorem IsSpikedGaussianMatrixDraw.indep_rows [IsProbabilityMeasure P] {n d : ℕ}
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ} (h : IsSpikedGaussianMatrixDraw P z w) :
    iIndepFun (fun (i : Fin n) (ω : Ω) (q : Unit ⊕ Fin d) ↦
      Sum.elim (fun _ : Unit ↦ z i ω) (fun j ↦ w i j ω) q) P := by
  let μ0 : Measure ℝ := gaussianReal 0 1
  let F : Fin n × (Unit ⊕ Fin d) → Ω → ℝ := fun p ↦ Sum.elim (fun _ : Unit ↦ z p.1) (w p.1) p.2
  have hF_law : ∀ p, HasLaw (F p) μ0 P := fun
    | ⟨i, .inl ()⟩ => h.hasLaw_z i
    | ⟨i, .inr j⟩ => h.hasLaw_w i j
  let e := Equiv.sigmaEquivProd (Fin n) (Unit ⊕ Fin d)
  have hsigma := (measurePreserving_piCongrLeft (fun _ : Fin n × (Unit ⊕ Fin d) ↦ μ0) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n × (Unit ⊕ Fin d) ↦ ℝ) e)
  have hcurry := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Unit ⊕ Fin d) ↦ μ0)
  have hcurried_law : HasLaw (fun ω (i : Fin n) (q : Unit ⊕ Fin d) ↦ F (i, q) ω)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Unit ⊕ Fin d ↦ μ0) P :=
    ((hcurry.comp hsigma).hasLaw.comp (h.indep.hasLaw_pi hF_law)).congr (ae_of_all _ fun ω ↦ by
      ext i q; exact Equiv.piCongrLeft_symm_apply _ e (fun p ↦ F p ω) ⟨i, q⟩)
  exact ((iIndepFun_iff_hasLaw_pi_pi fun i ↦ (h.row i).indep.hasLaw_pi fun q ↦ hF_law (i, q)).mpr
    hcurried_law).congr fun i ↦ ae_of_all _ fun ω ↦ by ext (⟨⟩ | j) <;> rfl

/-- Canonical sample space $\mathbb{R}^{n \times (1 + d)}$ for $n$ i.i.d. spiked Gaussian draws. -/
abbrev SpikedCanonicalSpace (n d : ℕ) : Type := Fin n × (Unit ⊕ Fin d) → ℝ

/-- Canonical product standard Gaussian probability measure on `SpikedCanonicalSpace n d`. -/
def spikedCanonicalMeasure (n d : ℕ) : Measure (SpikedCanonicalSpace n d) :=
  Measure.pi fun _ : Fin n × (Unit ⊕ Fin d) ↦ gaussianReal 0 1

/-- Definitional equality for `spikedCanonicalMeasure`. -/
lemma spikedCanonicalMeasure_def (n d : ℕ) :
    spikedCanonicalMeasure n d = Measure.pi fun _ ↦ gaussianReal 0 1 := by rfl

/-- `spikedCanonicalMeasure n d` is a probability measure for all `n, d`. -/
instance isProbabilityMeasure_spikedCanonicalMeasure (n d : ℕ) :
    IsProbabilityMeasure (spikedCanonicalMeasure n d) := by
  rw [spikedCanonicalMeasure_def]; infer_instance

/-- Canonical latent scalar coordinate $z_i(\omega) = \omega(i, \mathrm{inl}())$. -/
def spikedCanonicalZ (n d : ℕ) (i : Fin n) (ω : SpikedCanonicalSpace n d) : ℝ := ω (i, Sum.inl ())

/-- Canonical isotropic noise coordinate $w_{ij}(\omega) = \omega(i, \mathrm{inr}(j))$. -/
def spikedCanonicalW (n d : ℕ) (i : Fin n) (j : Fin d) (ω : SpikedCanonicalSpace n d) : ℝ :=
  ω (i, Sum.inr j)

/-- **Inhabitation of `IsSpikedGaussianMatrixDraw` for all $n, d$.** -/
theorem isSpikedGaussianMatrixDraw_canonical (n d : ℕ) :
    IsSpikedGaussianMatrixDraw (spikedCanonicalMeasure n d)
      (spikedCanonicalZ n d) (spikedCanonicalW n d) where
  indep := by
    rw [spikedCanonicalMeasure_def, show (fun p : Fin n × (Unit ⊕ Fin d) ↦
        Sum.elim (fun _ : Unit ↦ spikedCanonicalZ n d p.1) (spikedCanonicalW n d p.1) p.2) =
        fun p (ω : SpikedCanonicalSpace n d) ↦ ω p by ext ⟨i, ⟨⟩ | j⟩ ω <;> rfl]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  hasLaw_z i := by
    rw [spikedCanonicalMeasure_def]
    exact (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) (i, Sum.inl ())).hasLaw
  hasLaw_w i j := by
    rw [spikedCanonicalMeasure_def]
    exact (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) (i, Sum.inr j)).hasLaw

/-- **Zero mean of every entry of `spikedDataMatrix`.** Under `IsSpikedGaussianMatrixDraw`,
$\mathbb{E}[X_{ij}] = 0$. -/
theorem integral_spikedDataMatrix_eq_zero {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ} (hdraw : IsSpikedGaussianMatrixDraw P z w)
    (i : Fin n) (j : Fin d) : ∫ ω, spikedDataMatrix τ βStar z w ω i j ∂P = 0 := by
  have hlin : (fun ω ↦ spikedDataMatrix τ βStar z w ω i j) =
      fun ω ↦ (√τ * βStar j) * z i ω + w i j ω := by ext ω; rw [spikedDataMatrix_apply]; ring
  rw [hlin, integral_add ((integrable_of_hasLaw_stdGaussian (hdraw.hasLaw_z i)).const_mul _)
    (integrable_of_hasLaw_stdGaussian (hdraw.hasLaw_w i j)), integral_const_mul,
    integral_eq_zero_of_hasLaw_stdGaussian (hdraw.hasLaw_z i),
    integral_eq_zero_of_hasLaw_stdGaussian (hdraw.hasLaw_w i j)]; ring

/-- **Exact population covariance recovery for `spikedDataMatrix`.** For $\tau \ge 0$ and any
sample index $i$, $\mathbb{E}[x_i x_i^\top] = \tau \beta_* \beta_*^\top + I_d$. -/
theorem cov_spikedDataMatrix_eq_spikedCovMatrix {n d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) (i : Fin n) :
    Matrix.of (fun j k ↦
      ∫ ω, spikedDataMatrix τ βStar z w ω i j * spikedDataMatrix τ βStar z w ω i k ∂P) =
        spikedCovMatrix τ βStar := by
  have hrow := hdraw.row i; ext j k; simp only [Matrix.of_apply, spikedCovMatrix_apply]
  let f : Fin 4 → Ω → ℝ := ![fun ω ↦ (√τ ^ 2 * (βStar j * βStar k)) * z i ω ^ 2,
    fun ω ↦ (√τ * βStar j) * (z i ω * w i k ω), fun ω ↦ (√τ * βStar k) * (z i ω * w i j ω),
    fun ω ↦ w i j ω * w i k ω]
  have hexp : (fun ω ↦ spikedDataMatrix τ βStar z w ω i j * spikedDataMatrix τ βStar z w ω i k) =
      fun ω ↦ ∑ r : Fin 4, f r ω := by
    ext ω; simp only [spikedDataMatrix_apply, Fin.sum_univ_four, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hz2_int : Integrable (fun ω ↦ z i ω ^ 2) P := by
    simpa [sq] using integrable_mul_of_hasLaw_stdGaussian hrow.hasLaw_z hrow.hasLaw_z
  have hf_int : ∀ r ∈ (Finset.univ : Finset (Fin 4)), Integrable (f r) P := fun r _ ↦ by
    fin_cases r
    · exact hz2_int.const_mul _
    · exact (integrable_mul_of_hasLaw_stdGaussian hrow.hasLaw_z (hrow.hasLaw_w k)).const_mul _
    · exact (integrable_mul_of_hasLaw_stdGaussian hrow.hasLaw_z (hrow.hasLaw_w j)).const_mul _
    · exact integrable_mul_of_hasLaw_stdGaussian (hrow.hasLaw_w j) (hrow.hasLaw_w k)
  have hind_zw : ∀ m : Fin d, z i ⟂ᵢ[P] w i m := fun m ↦ by
    simpa using hrow.indep.indepFun (show (Sum.inl () : Unit ⊕ Fin d) ≠ Sum.inr m by simp)
  have h_int_ww : ∫ ω, w i j ω * w i k ω ∂P = if j = k then 1 else 0 := by
    split_ifs with hjk
    · subst hjk; simpa [sq] using integral_sq_eq_one_of_hasLaw_stdGaussian (hrow.hasLaw_w j)
    · exact integral_mul_eq_zero_of_indep_stdGaussian
        (by simpa using hrow.indep.indepFun (show (Sum.inr j : Unit ⊕ Fin d) ≠ Sum.inr k by
          simp [hjk])) (hrow.hasLaw_w j) (hrow.hasLaw_w k)
  rw [hexp, integral_finsetSum Finset.univ hf_int, Fin.sum_univ_four]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, integral_const_mul,
    integral_sq_eq_one_of_hasLaw_stdGaussian hrow.hasLaw_z,
    integral_mul_eq_zero_of_indep_stdGaussian (hind_zw k) hrow.hasLaw_z (hrow.hasLaw_w k),
    integral_mul_eq_zero_of_indep_stdGaussian (hind_zw j) hrow.hasLaw_z (hrow.hasLaw_w j),
    h_int_ww, Real.sq_sqrt hτ]; ring

/-- **Exact Gaussian law of linear projections of spiked rows.** For $\tau \ge 0$, any fixed
direction $u \in \mathbb{R}^d$, and sample index $i$,
$u^\top x_i \sim \mathcal{N}(0, u^\top \Sigma_* u)$. -/
theorem hasLaw_dotProduct_spikedDataMatrix_row [IsProbabilityMeasure P] {n d : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (βStar u : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) (i : Fin n) :
    HasLaw (fun ω ↦ u ⬝ᵥ spikedDataMatrix τ βStar z w ω i)
      (gaussianReal 0 (quadForm (spikedCovMatrix τ βStar) u).toNNReal) P := by
  have hrow := hdraw.row i
  let g : Unit ⊕ Fin d → Ω → ℝ := Sum.elim (fun _ : Unit ↦ z i) (w i)
  let c : Unit ⊕ Fin d → ℝ := Sum.elim (fun _ : Unit ↦ √τ * (βStar ⬝ᵥ u)) u
  have hlaw_g : ∀ a : Unit ⊕ Fin d, HasLaw (g a) (gaussianReal 0 1) P := fun
    | .inl () => hrow.hasLaw_z
    | .inr j => hrow.hasLaw_w j
  have hcomb := hasLaw_finset_sum_mul_stdGaussian c hrow.indep hlaw_g Finset.univ
  have hfun : (fun ω ↦ ∑ a : Unit ⊕ Fin d, c a * g a ω) =
      fun ω ↦ u ⬝ᵥ spikedDataMatrix τ βStar z w ω i := by
    ext ω; rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    simp only [c, g, Sum.elim_inl, Sum.elim_inr, dotProduct, spikedDataMatrix_apply]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvar : (∑ a : Unit ⊕ Fin d, (c a ^ 2).toNNReal) =
      (quadForm (spikedCovMatrix τ βStar) u).toNNReal := by
    apply NNReal.eq
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, NNReal.coe_add,
      NNReal.coe_sum, Real.coe_toNNReal _
        (quadForm_nonneg_of_posSemidef (spikedCovMatrix_posSemidef hτ βStar) u),
      quadForm_spikedCovMatrix]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [mul_pow, Real.sq_sqrt hτ, l2VecNormSq_def]
  rwa [hfun, hvar] at hcomb

/-- Mutual independence of `u ⬝ᵥ spikedDataMatrix τ βStar z w ω i` across `i : Fin n`. -/
theorem indep_dotProduct_spikedDataMatrix_rows [IsProbabilityMeasure P] {n d : ℕ} (τ : ℝ)
    (βStar u : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    iIndepFun (fun (i : Fin n) (ω : Ω) ↦ u ⬝ᵥ spikedDataMatrix τ βStar z w ω i) P := by
  let φ : (Unit ⊕ Fin d → ℝ) → ℝ :=
    fun r ↦ ∑ j : Fin d, u j * (√τ * (r (Sum.inl ()) * βStar j) + r (Sum.inr j))
  have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul
    ((measurable_const.mul ((measurable_pi_apply _).mul measurable_const)).add
      (measurable_pi_apply _))
  refine (hdraw.indep_rows.comp (fun _ : Fin n ↦ φ) (fun _ ↦ hφ)).congr
    fun i ↦ ae_of_all _ fun ω ↦ by simp [φ, dotProduct]

/-! ### 3. Full spectral generative data matrix and `k`-spiked spectrum bridge -/

/-- Full spectral generative data matrix $X(\omega) = Z(\omega) D^{1/2} V^\top$. -/
def spectralDataMatrix {Ω' : Type*} {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (Z : Fin n → Fin d → Ω' → ℝ) (ω : Ω') : Matrix (Fin n) (Fin d) ℝ :=
  (Matrix.of fun i j ↦ Z i j ω) * Matrix.diagonal (fun ℓ ↦ √(lam ℓ)) * Vᵀ

/-- Definitional equality for `spectralDataMatrix`. -/
lemma spectralDataMatrix_def {Ω' : Type*} {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (Z : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    spectralDataMatrix V lam Z ω =
      (Matrix.of fun i j ↦ Z i j ω) * Matrix.diagonal (fun ℓ ↦ √(lam ℓ)) * Vᵀ := by rfl

/-- Entrywise expansion of `spectralDataMatrix`. -/
@[simp] lemma spectralDataMatrix_apply {Ω' : Type*} {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (Z : Fin n → Fin d → Ω' → ℝ) (ω : Ω') (i : Fin n) (j : Fin d) :
    spectralDataMatrix V lam Z ω i j = ∑ ℓ : Fin d, Z i ℓ ω * √(lam ℓ) * V j ℓ := by
  rw [spectralDataMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mul_diagonal]

/-- **Row identity for `spectralDataMatrix`.** The $i$-th row of $X = Z D^{1/2} V^\top$ equals
$V D^{1/2} z_i$. -/
theorem spectralDataMatrix_row {Ω' : Type*} {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (Z : Fin n → Fin d → Ω' → ℝ) (ω : Ω') (i : Fin n) :
    spectralDataMatrix V lam Z ω i =
      V *ᵥ (Matrix.diagonal (fun ℓ ↦ √(lam ℓ)) *ᵥ fun ℓ ↦ Z i ℓ ω) := by
  ext j; rw [spectralDataMatrix_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mulVec_diagonal, mul_comm]

/-- **Zero mean of `spectralDataMatrix`.** Under standard Gaussian entries
$Z_{i\ell} \sim \mathcal{N}(0, 1)$, every entry of $X = Z D^{1/2} V^\top$ has zero expectation. -/
theorem integral_spectralDataMatrix_eq_zero {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) {Z : Fin n → Fin d → Ω → ℝ}
    (hlaw : ∀ (i : Fin n) (ℓ : Fin d), HasLaw (Z i ℓ) (gaussianReal 0 1) P)
    (i : Fin n) (j : Fin d) : ∫ ω, spectralDataMatrix V lam Z ω i j ∂P = 0 := by
  have hfun : (fun ω ↦ spectralDataMatrix V lam Z ω i j) =
      fun ω ↦ ∑ ℓ : Fin d, (√(lam ℓ) * V j ℓ) * Z i ℓ ω := by
    ext ω; rw [spectralDataMatrix_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, integral_finsetSum Finset.univ
    fun ℓ _ ↦ (integrable_of_hasLaw_stdGaussian (hlaw i ℓ)).const_mul _]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [integral_const_mul, integral_eq_zero_of_hasLaw_stdGaussian (hlaw i ℓ), mul_zero]

/-- **Exact population covariance recovery for `spectralDataMatrix`.** Under i.i.d. standard
Gaussian entries $Z_{i\ell} \sim \mathcal{N}(0, 1)$ and nonnegative eigenvalues
$\lambda_\ell \ge 0$, $\mathbb{E}[x_i x_i^\top] = V \mathrm{diag}(\lambda) V^\top$. -/
theorem cov_spectralDataMatrix_eq_spectralCovMatrix {n d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ ℓ : Fin d, 0 ≤ lam ℓ) {Z : Fin n → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin n × Fin d ↦ Z p.1 p.2) P)
    (hlaw : ∀ (i : Fin n) (ℓ : Fin d), HasLaw (Z i ℓ) (gaussianReal 0 1) P) (i : Fin n) :
    Matrix.of (fun j k ↦
      ∫ ω, spectralDataMatrix V lam Z ω i j * spectralDataMatrix V lam Z ω i k ∂P) =
        spectralCovMatrix V lam := by
  ext j k; simp only [Matrix.of_apply, spectralCovMatrix_def]
  have hprod : (fun ω ↦ spectralDataMatrix V lam Z ω i j * spectralDataMatrix V lam Z ω i k) =
      fun ω ↦ ∑ ℓ₁ : Fin d, ∑ ℓ₂ : Fin d,
        (V j ℓ₁ * √(lam ℓ₁) * V k ℓ₂ * √(lam ℓ₂)) * (Z i ℓ₁ ω * Z i ℓ₂ ω) := by
    ext ω; rw [spectralDataMatrix_apply, spectralDataMatrix_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, integral_finsetSum Finset.univ fun ℓ₁ _ ↦ integrable_finsetSum Finset.univ fun ℓ₂ _ ↦
    (integrable_mul_of_hasLaw_stdGaussian (hlaw i ℓ₁) (hlaw i ℓ₂)).const_mul _]
  have hinner : ∀ ℓ₁ : Fin d,
      (∫ ω, ∑ ℓ₂ : Fin d,
        (V j ℓ₁ * √(lam ℓ₁) * V k ℓ₂ * √(lam ℓ₂)) * (Z i ℓ₁ ω * Z i ℓ₂ ω) ∂P) =
      V j ℓ₁ * lam ℓ₁ * V k ℓ₁ := fun ℓ₁ ↦ by
    rw [integral_finsetSum Finset.univ fun ℓ₂ _ ↦
      (integrable_mul_of_hasLaw_stdGaussian (hlaw i ℓ₁) (hlaw i ℓ₂)).const_mul _,
      Finset.sum_eq_single ℓ₁]
    · rw [integral_const_mul]
      have hsq : ∫ ω, Z i ℓ₁ ω * Z i ℓ₁ ω ∂P = 1 := by
        simpa [sq] using integral_sq_eq_one_of_hasLaw_stdGaussian (hlaw i ℓ₁)
      rw [hsq, mul_one]; linear_combination (V j ℓ₁ * V k ℓ₁) * Real.mul_self_sqrt (hlam ℓ₁)
    · intro ℓ₂ _ hne; rw [integral_const_mul]
      have hp_ne : ((i, ℓ₁) : Fin n × Fin d) ≠ (i, ℓ₂) := fun heq ↦ hne (Prod.mk.inj heq).2.symm
      rw [integral_mul_eq_zero_of_indep_stdGaussian (hindep.indepFun hp_ne)
        (hlaw i ℓ₁) (hlaw i ℓ₂), mul_zero]
    · intro habs; exact absurd (Finset.mem_univ ℓ₁) habs
  simp_rw [hinner]; rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mul_diagonal]

/-- Generalized $k$-spiked eigenvalue spectrum on `Fin d` setting $\lambda_j = 1 + \tau_j$ on the
top $k$ indices and $\lambda_\ell = 1$ on the remaining ambient indices. -/
def kSpikedSpectrum {d k : ℕ} (τ : Fin k → ℝ) : Fin d → ℝ :=
  fun (ℓ : Fin d) ↦ if h : (ℓ : ℕ) < k then 1 + τ ⟨(ℓ : ℕ), h⟩ else 1

/-- Definitional equality for `kSpikedSpectrum`. -/
lemma kSpikedSpectrum_def {d k : ℕ} (τ : Fin k → ℝ) :
    kSpikedSpectrum (d := d) τ =
      fun (ℓ : Fin d) ↦ if h : (ℓ : ℕ) < k then 1 + τ ⟨(ℓ : ℕ), h⟩ else 1 := by rfl

/-- Evaluation of `kSpikedSpectrum` on a spiked index `j.castLE hkd`. -/
@[simp] lemma kSpikedSpectrum_castLE {d k : ℕ} (hkd : k ≤ d) (τ : Fin k → ℝ) (j : Fin k) :
    kSpikedSpectrum τ (j.castLE hkd) = 1 + τ j := by rw [kSpikedSpectrum_def]; simp [j.isLt]

/-- Evaluation of `kSpikedSpectrum` on an ambient index with $k \le \ell$. -/
lemma kSpikedSpectrum_of_le {d k : ℕ} (τ : Fin k → ℝ) {ℓ : Fin d}
    (hℓ : k ≤ (ℓ : ℕ)) : kSpikedSpectrum τ ℓ = 1 := by
  rw [kSpikedSpectrum_def]; simp [not_lt.mpr hℓ]

/-- **Bridge between full spectral and $k$-spiked population covariance matrices.** When
$V \in O(d)$ is orthogonal and $\lambda$ takes values $1 + \tau_j$ on the first $k$ indices
(`hkd : k ≤ d`) and $1$ on the remaining $d - k$ indices,
$V \mathrm{diag}(\lambda) V^\top = I_d + \sum_{j=1}^k \tau_j v_j v_j^\top$. -/
theorem spectralCovMatrix_eq_multiSpikedCovMatrix_of_spec {d k : ℕ} (hkd : k ≤ d)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (τ : Fin k → ℝ) {lam : Fin d → ℝ} (hspike : ∀ j : Fin k, lam (j.castLE hkd) = 1 + τ j)
    (hamb : ∀ ℓ : Fin d, k ≤ (ℓ : ℕ) → lam ℓ = 1) :
    spectralCovMatrix V lam = multiSpikedCovMatrix τ (fun j i ↦ V i (j.castLE hkd)) := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  ext r s; rw [spectralCovMatrix_def, multiSpikedCovMatrix_def, Matrix.add_apply, Matrix.sum_apply]
  have hsplit : (V * Matrix.diagonal lam * Vᵀ) r s =
      (V * Vᵀ) r s + ∑ ℓ : Fin d, (lam ℓ - 1) * (V r ℓ * V s ℓ) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mul_diagonal]; ring
  rw [hsplit, hVVt]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkd))),
    Finset.sum_image fun _ _ _ _ heq ↦ Fin.castLE_injective hkd heq]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hspike j]; simp [Matrix.vecMulVec_apply]
  · intro ℓ _ hnot
    have hkℓ : k ≤ (ℓ : ℕ) := not_lt.mp fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨ℓ.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hamb ℓ hkℓ, sub_self, zero_mul]

/-- Specialization of `spectralCovMatrix_eq_multiSpikedCovMatrix_of_spec` to `kSpikedSpectrum`. -/
theorem spectralCovMatrix_eq_multiSpikedCovMatrix {d k : ℕ} (hkd : k ≤ d)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (τ : Fin k → ℝ) :
    spectralCovMatrix V (kSpikedSpectrum τ) =
      multiSpikedCovMatrix τ (fun j i ↦ V i (j.castLE hkd)) :=
  spectralCovMatrix_eq_multiSpikedCovMatrix_of_spec hkd hV τ
    (kSpikedSpectrum_castLE hkd τ) (fun _ hℓ ↦ kSpikedSpectrum_of_le τ hℓ)

/-! ### 4. Folded-normal moments and exact sub-Gaussian MGF -/

/-- **Folded-normal law of $|y|$.** For $y \sim \mathcal{N}(0, \sigma_y^2)$ with $\sigma_y > 0$,
$|y|$ has law `foldedNormalMeasure 0 σ_y`. -/
theorem hasLaw_abs_foldedNormal_of_gaussian {y : Ω → ℝ} {σ_y : ℝ} (hσ : 0 < σ_y)
    (hy : HasLaw y (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    HasLaw (fun ω ↦ |y ω|) (TauCeti.Probability.foldedNormalMeasure 0 σ_y) P := by
  have hv : (σ_y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hlaw := hy.abs_gaussianReal_foldedNormalMeasure hv
  rwa [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hσ.le] at hlaw

/-- **Folded-normal mean identity.** For $y \sim \mathcal{N}(0, \sigma_y^2)$ with $\sigma_y > 0$,
$\mathbb{E}[|y|] = \sigma_y \sqrt{2 / \pi}$. -/
theorem integral_abs_of_hasLaw_gaussian {y : Ω → ℝ} {σ_y : ℝ} (hσ : 0 < σ_y)
    (hy : HasLaw y (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    ∫ ω, |y ω| ∂P = σ_y * √(2 / Real.pi) := by
  rw [(hasLaw_abs_foldedNormal_of_gaussian hσ hy).integral_foldedNormalMeasure hσ]; simp

/-- **Folded-normal variance identity.** For $y \sim \mathcal{N}(0, \sigma_y^2)$ with
$\sigma_y > 0$, $\mathbb{V}[|y|] = \frac{\pi - 2}{\pi} \sigma_y^2$. -/
theorem variance_abs_of_hasLaw_gaussian {y : Ω → ℝ} {σ_y : ℝ} (hσ : 0 < σ_y)
    (hy : HasLaw y (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    variance (fun ω ↦ |y ω|) P = ((Real.pi - 2) / Real.pi) * σ_y ^ 2 := by
  rw [(hasLaw_abs_foldedNormal_of_gaussian hσ hy).variance_foldedNormalMeasure hσ]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, neg_zero, zero_div, Real.exp_zero, mul_one,
    zero_mul, add_zero, mul_pow, Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

private lemma mul_cdf_add_pdf_stdGaussian_nonneg (u : ℝ) :
    0 ≤ u * cdf (gaussianReal 0 1) u + gaussianPDFReal 0 1 u := by
  rcases le_or_gt 0 u with hu | hu
  · exact add_nonneg (mul_nonneg hu (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u).le)
      (gaussianPDFReal_nonneg 0 1 u)
  · set v : ℝ := -u; have hv : 0 < v := neg_pos.mpr hu
    have hderiv : ∀ t ∈ Set.Ici v,
        HasDerivAt (fun x ↦ -gaussianPDFReal 0 1 x) (t * gaussianPDFReal 0 1 t) t := fun t _ ↦ by
      convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).neg using 1; simp
    have hpos : ∀ t ∈ Set.Ioi v, 0 ≤ t * gaussianPDFReal 0 1 t :=
      fun t ht ↦ mul_nonneg (hv.trans ht).le (gaussianPDFReal_nonneg 0 1 t)
    have hdom : Filter.Tendsto (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul _
    have htend : Filter.Tendsto (fun x ↦ -gaussianPDFReal 0 1 x) Filter.atTop (nhds 0) := by
      simpa using (squeeze_zero'
        (Filter.eventually_atTop.mpr ⟨2, fun x _ ↦ gaussianPDFReal_nonneg 0 1 x⟩)
        (Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)⟩)
        hdom).neg
    have hval_tφ : (∫ t in Set.Ioi v, t * gaussianPDFReal 0 1 t) = gaussianPDFReal 0 1 v := by
      simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
    have hcdf_eq : cdf (gaussianReal 0 1) (-v) = ∫ t in Set.Ioi v, gaussianPDFReal 0 1 t := by
      simpa using (TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero v).symm
    have hle : v * cdf (gaussianReal 0 1) (-v) ≤ gaussianPDFReal 0 1 v := by
      rw [hcdf_eq, ← integral_const_mul, ← hval_tφ]
      exact setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul v)
        (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend) measurableSet_Ioi fun t ht ↦
          mul_le_mul_of_nonneg_right (le_of_lt ht) (gaussianPDFReal_nonneg 0 1 t)
    have heven : gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 v := by
      simpa [v] using (TauCeti.Probability.gaussianPDFReal_zero_neg 1 u).symm
    rw [heven, show u = -v by simp [v]]; linarith

/-- **Exact global upper bound on the standard Gaussian CDF.** For every $u \in \mathbb{R}$,
$2 \Phi(u) \le \exp(\sqrt{2 / \pi}\, u)$, with equality at $u = 0$. -/
theorem two_mul_cdf_gaussianReal_le_exp (u : ℝ) :
    2 * cdf (gaussianReal 0 1) u ≤ Real.exp (√(2 / Real.pi) * u) := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1); let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let c : ℝ := √(2 / Real.pi); let g : ℝ → ℝ := fun x ↦ φ x / Φ x - c
  let h : ℝ → ℝ := fun x ↦ Real.log (2 * Φ x) - c * x
  have hΦ_pos : ∀ x, 0 < Φ x := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
  have hΦ0 : Φ 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hg0 : g 0 = 0 := by
    dsimp only [g, c]
    rw [show φ 0 = (√(2 * Real.pi))⁻¹ by simp [φ],
      hΦ0, Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hpi, h2]; linarith [Real.mul_self_sqrt zero_le_two]
  have hg_deriv : ∀ x, HasDerivAt g (-(φ x * (x * Φ x + φ x)) / Φ x ^ 2) x := fun x ↦ by
    have hdΦ : HasDerivAt Φ (φ x) x :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    have hdφ : HasDerivAt φ (-x * φ x) x := by
      simpa [φ] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    exact ((hdφ.fun_div hdΦ (hΦ_pos x).ne').sub_const c).congr_deriv (by ring)
  have hg_anti : Antitone g :=
    antitone_of_deriv_nonpos (fun x ↦ (hg_deriv x).differentiableAt) fun x ↦ by
      rw [(hg_deriv x).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
        (gaussianPDFReal_nonneg 0 1 x) (mul_cdf_add_pdf_stdGaussian_nonneg x))) (sq_nonneg _)
  have hh_deriv : ∀ x, HasDerivAt h (g x) x := fun x ↦
    (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_mul 2).log
      (mul_pos zero_lt_two (hΦ_pos x)).ne' |>.fun_sub ((hasDerivAt_id' x).const_mul c)).congr_deriv
      (by dsimp only [g, φ, Φ]; have hΦne : Φ x ≠ 0 := (hΦ_pos x).ne'; field_simp [hΦne])
  have hh0 : h 0 = 0 := by simp [h, hΦ0]
  have hh_le : h u ≤ 0 := by
    rcases le_or_gt 0 u with hu | hu
    · exact (antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hh_deriv x).deriv, ← hg0]; exact hg_anti hx.le)
        (Set.mem_Ici.mpr le_rfl) hu hu).trans_eq hh0
    · exact (monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by rw [interior_Iic] at hx; rw [(hh_deriv x).deriv, ← hg0]; exact hg_anti hx.le)
        hu.le (Set.mem_Iic.mpr le_rfl) hu.le).trans_eq hh0
  exact (Real.log_le_iff_le_exp (mul_pos zero_lt_two (hΦ_pos u))).mp (sub_nonpos.mp hh_le)

/-- **Exact sub-Gaussian MGF of a centered folded normal variable.** For any $\sigma_y \ge 0$ and
$y \sim \mathcal{N}(0, \sigma_y^2)$, $|y| - \sigma_y \sqrt{2 / \pi}$ is sub-Gaussian with variance
proxy $\sigma_y^2$. -/
theorem hasSubgaussianMGF_abs_sub_mean_of_gaussian {y : Ω → ℝ} {σ_y : ℝ} (hσ : 0 ≤ σ_y)
    (hy : HasLaw y (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    HasSubgaussianMGF (fun ω ↦ |y ω| - σ_y * √(2 / Real.pi)) (σ_y ^ 2).toNNReal P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hy
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), Real.toNNReal_zero, zero_mul, sub_zero,
      gaussianReal_zero_var] at hy ⊢
    exact HasSubgaussianMGF.fun_zero.congr
      (((hasLaw_dirac_iff (x := (0 : ℝ))).mp hy).mono fun _ hω ↦ by simp [hω])
  · have habs := hasLaw_abs_foldedNormal_of_gaussian hσ_pos hy
    set μ_y : ℝ := σ_y * √(2 / Real.pi)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [show (fun ω ↦ Real.exp (t * (|y ω| - μ_y))) =
          fun ω ↦ Real.exp (-t * μ_y) * Real.exp (t * |y ω|) by ext; rw [← Real.exp_add]; ring_nf]
      exact (habs.integrable_exp_mul_foldedNormalMeasure t).const_mul _
    · rw [show (fun ω ↦ |y ω| - μ_y) = fun ω ↦ |y ω| + (-μ_y) by ext; ring,
        mgf_add_const, habs.mgf_foldedNormalMeasure hσ_pos t, Real.coe_toNNReal _ (sq_nonneg _)]
      simp only [zero_mul, zero_add, neg_zero, zero_div]
      have hexp_mul : Real.exp (σ_y ^ 2 * t ^ 2 / 2) * Real.exp (t * -μ_y) =
          Real.exp (σ_y ^ 2 * t ^ 2 / 2 - √(2 / Real.pi) * (σ_y * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [μ_y]; ring
      calc (Real.exp (σ_y ^ 2 * t ^ 2 / 2) * cdf (gaussianReal 0 1) (σ_y * t) +
              Real.exp (σ_y ^ 2 * t ^ 2 / 2) * cdf (gaussianReal 0 1) (σ_y * t)) *
              Real.exp (t * -μ_y)
          = Real.exp (σ_y ^ 2 * t ^ 2 / 2 - √(2 / Real.pi) * (σ_y * t)) *
              (2 * cdf (gaussianReal 0 1) (σ_y * t)) := by
            linear_combination 2 * cdf (gaussianReal 0 1) (σ_y * t) * hexp_mul
        _ ≤ Real.exp (σ_y ^ 2 * t ^ 2 / 2 - √(2 / Real.pi) * (σ_y * t)) *
              Real.exp (√(2 / Real.pi) * (σ_y * t)) :=
            mul_le_mul_of_nonneg_left (two_mul_cdf_gaussianReal_le_exp (σ_y * t))
              (Real.exp_pos _).le
        _ = Real.exp (σ_y ^ 2 * t ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf

/-! ### 5. Hoeffding upper-tail and high-probability `l1VecNorm` concentration -/

/-- **Hoeffding upper-tail bound for sums of independent folded-normal variables.** For independent
$y_i \sim \mathcal{N}(0, \sigma_y^2)$ ($i \in \mathrm{Fin}\, n$) with $n > 0$, $\sigma_y > 0$, and
$t \ge 0$, $\mathbb{P}(\sum_{i=1}^n (|y_i| - \sigma_y \sqrt{2 / \pi}) \ge t) \le
\exp(-t^2 / (2 n \sigma_y^2))$. -/
theorem measureReal_sum_abs_sub_mean_ge_le {n : ℕ} (hn : 0 < n) {y : Fin n → Ω → ℝ}
    {σ_y t : ℝ} (hσ : 0 < σ_y) (ht : 0 ≤ t) (hindep : iIndepFun y P)
    (hlaw : ∀ i : Fin n, HasLaw (y i) (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    P.real {ω | t ≤ ∑ i : Fin n, (|y i ω| - σ_y * √(2 / Real.pi))} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * σ_y ^ 2)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (hlaw ⟨0, hn⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun _ x ↦ |x| - σ_y * √(2 / Real.pi))
      fun _ ↦ continuous_abs.measurable.sub measurable_const) (s := Finset.univ)
    fun i _ ↦ hasSubgaussianMGF_abs_sub_mean_of_gaussian hσ.le (hlaw i)
  have hparam : (↑(∑ _i ∈ (Finset.univ : Finset (Fin n)), (σ_y ^ 2).toNNReal) : ℝ) =
      (n : ℝ) * σ_y ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, Real.coe_toNNReal _ (sq_nonneg _)]
  let lam : ℝ := t / ((n : ℝ) * σ_y ^ 2)
  have hmgf_le : mgf (fun ω ↦ ∑ i ∈ Finset.univ, (|y i ω| - σ_y * √(2 / Real.pi))) P lam ≤
      Real.exp (((n : ℝ) * σ_y ^ 2) * lam ^ 2 / 2) := by
    have hm := hsum.mgf_le lam; rwa [hparam] at hm
  calc P.real {ω | t ≤ ∑ i : Fin n, (|y i ω| - σ_y * √(2 / Real.pi))}
      ≤ Real.exp (-lam * t) *
          mgf (fun ω ↦ ∑ i : Fin n, (|y i ω| - σ_y * √(2 / Real.pi))) P lam :=
        measure_ge_le_exp_mul_mgf t (by positivity : 0 ≤ lam) (hsum.integrable_exp_mul lam)
    _ ≤ Real.exp (-lam * t) * Real.exp (((n : ℝ) * σ_y ^ 2) * lam ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / (2 * (n : ℝ) * σ_y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [lam]; field_simp [hn_pos.ne', hσ.ne']; ring

/-- Rescaled sample-average Hoeffding tail bound for $\frac{1}{n} \sum_{i=1}^n |y_i|$. -/
theorem measureReal_mean_abs_ge_le {n : ℕ} (hn : 0 < n) {y : Fin n → Ω → ℝ}
    {σ_y t : ℝ} (hσ : 0 < σ_y) (ht : 0 ≤ t) (hindep : iIndepFun y P)
    (hlaw : ∀ i : Fin n, HasLaw (y i) (gaussianReal 0 (σ_y ^ 2).toNNReal) P) :
    P.real {ω | (t + (n : ℝ) * (σ_y * √(2 / Real.pi))) / (n : ℝ) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, |y i ω|} ≤
      Real.exp (-t ^ 2 / (2 * (n : ℝ) * σ_y ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show {ω | (t + (n : ℝ) * (σ_y * √(2 / Real.pi))) / (n : ℝ) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, |y i ω|} =
        {ω | t ≤ ∑ i : Fin n, (|y i ω| - σ_y * √(2 / Real.pi))} by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_div_mul_eq_div, div_le_div_iff_of_pos_right hn_pos]
    constructor <;> intro h <;> linarith]
  exact measureReal_sum_abs_sub_mean_ge_le hn hσ ht hindep hlaw

/-- **High-probability upper bound on $\frac{1}{n} \|X(\alpha - \beta_*)\|_1$ under the spiked
covariance model.** For $n > 0$, $\tau \ge 0$, $\gamma \in (0, 1/2)$, and
$\sigma_y = \sqrt{(\alpha - \beta_*)^\top \Sigma_* (\alpha - \beta_*)}$,
$\frac{1}{n} \|X(\alpha - \beta_*)\|_1 \le \frac{\sqrt{2}\sigma_y}{\sqrt{\pi}} +
\frac{\sqrt{2}\sigma_y}{\sqrt{n}} \sqrt{\ln(\gamma^{-1} / 2)}$ holds with probability at least
$1 - 2\gamma$. -/
theorem measureReal_spiked_l1VecNorm_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (α βStar : Fin d → ℝ)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ} (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    let σ_y := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
    1 - 2 * γ ≤ P.real {ω |
      (1 / (n : ℝ)) * l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) ≤
        √2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))} := by
  dsimp only; set σ_y : ℝ := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
  by_cases hdiff : α - βStar = 0
  · rw [show {ω : Ω | (1 / (n : ℝ)) * l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) ≤
      √2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))} = Set.univ by
        ext; simp [σ_y, hdiff], probReal_univ]; linarith [hγ.1]
  · have hq_pos : 0 < quadForm (spikedCovMatrix τ βStar) (α - βStar) :=
      quadForm_pos_of_posDef (spikedCovMatrix_posDef hτ βStar) hdiff
    have hσ_pos : 0 < σ_y := Real.sqrt_pos.mpr hq_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1_lt : 1 < γ⁻¹ / 2 := by
      rw [lt_div_iff₀ zero_lt_two, one_mul, lt_inv_comm₀ zero_lt_two hγ.1]; linarith [hγ.2]
    have hlog_pos : 0 < Real.log (γ⁻¹ / 2) := Real.log_pos h1_lt
    let y : Fin n → Ω → ℝ := fun i ω ↦ (α - βStar) ⬝ᵥ spikedDataMatrix τ βStar z w ω i
    have hlaw_y : ∀ i : Fin n, HasLaw (y i) (gaussianReal 0 (σ_y ^ 2).toNNReal) P := fun i ↦ by
      rw [Real.sq_sqrt hq_pos.le]; exact hasLaw_dotProduct_spikedDataMatrix_row hτ βStar _ hdraw i
    set L : ℝ := √(Real.log (γ⁻¹ / 2)); let t : ℝ := √(2 * (n : ℝ)) * σ_y * L
    have htail := measureReal_mean_abs_ge_le hn hσ_pos (by positivity : 0 ≤ t)
      (indep_dotProduct_spikedDataMatrix_rows τ βStar (α - βStar) hdraw) hlaw_y
    have hexp_eq : Real.exp (-t ^ 2 / (2 * (n : ℝ) * σ_y ^ 2)) = 2 * γ := by
      rw [show -t ^ 2 / (2 * (n : ℝ) * σ_y ^ 2) = -Real.log (γ⁻¹ / 2) by
        dsimp only [t, L]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_pos.le]
        have hden : 2 * (n : ℝ) * σ_y ^ 2 ≠ 0 := by positivity
        field_simp [hden], Real.exp_neg, Real.exp_log (zero_lt_one.trans h1_lt)]
      field_simp [hγ.1.ne']
    rw [hexp_eq] at htail
    let S : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, |y i ω|
    have hS_meas : AEMeasurable S P := aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hlaw_y i).aemeasurable.norm)
    have hS_eq : ∀ ω, S ω =
        (1 / (n : ℝ)) * l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) := fun ω ↦ by
      dsimp only [S, y]; rw [l1VecNorm_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec, dotProduct_comm]
    have hB_eq : (t + (n : ℝ) * (σ_y * √(2 / Real.pi))) / (n : ℝ) =
        √2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * L := by
      dsimp only [t]; rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hn_ne, hsqn_ne, hpi_ne]
      linear_combination (L * √Real.pi) * Real.mul_self_sqrt hn_pos.le
    have hcompl := one_sub_measureReal_ge_le_measureReal_le hS_meas
      ((t + (n : ℝ) * (σ_y * √(2 / Real.pi))) / (n : ℝ))
    rw [show {ω | S ω ≤ (t + (n : ℝ) * (σ_y * √(2 / Real.pi))) / (n : ℝ)} =
        {ω | (1 / (n : ℝ)) * l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) ≤
          √2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * L} by
      ext ω; simp only [Set.mem_ofPred_eq, hS_eq ω, hB_eq]] at hcompl; linarith

end Papers.arxiv_2606_03553

end
