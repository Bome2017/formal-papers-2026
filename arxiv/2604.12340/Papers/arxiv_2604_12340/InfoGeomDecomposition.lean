module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilhan Kim, "Information-Geometric
   Decomposition of Generalization Error in Unsupervised Learning", arXiv:2604.12340 (v1),
   https://arxiv.org/abs/2604.12340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Information-Geometric Three-Component Decomposition of Generalization Error

This module formalizes the information-geometric framework of Sections 2, 3, and 5.1 of
Gilhan Kim, *Information-Geometric Decomposition of Generalization Error in Unsupervised Learning*
(`arXiv:2604.12340v1`):

1. **Ensemble e-mixture and dual variance identity**: for a family of exponentially tilted models
   $Q^m = \mu.\mathrm{tilted}(g_m)$ averaged over dataset randomness $m \sim \rho$, the e-mixture
   $\bar{Q}$ satisfies the exact variance identity
   $\mathbb{E}_m[D_{\mathrm{KL}}(P \Vert Q^m)] = D_{\mathrm{KL}}(P \Vert \bar{Q}) +
   \mathbb{E}_m[D_{\mathrm{KL}}(\bar{Q} \Vert Q^m)]$ without requiring e-flatness.
2. **Exponential families, e-flat submanifolds, and Generalized Pythagorean Theorem**: for an
   e-flat submanifold parameterized by an affine subspace $A$ of natural parameters, the
   m-projection $Q^0$ of $P$ onto $\mathcal{M}$ is characterized by moment matching along
   $A.\mathrm{direction}$ and satisfies
   $D_{\mathrm{KL}}(P \Vert R) = D_{\mathrm{KL}}(P \Vert Q^0) + D_{\mathrm{KL}}(Q^0 \Vert R)$
   for all $R \in \mathcal{M}$.
3. **Three-component generalization-error decomposition**: whenever $\{Q^m\} \subseteq \mathcal{M}$
   with $\mathcal{M}$ e-flat, $\bar{Q} \in \mathcal{M}$ and
   $\mathrm{GE} = \mathrm{ME} + \mathrm{Data\ bias} + \mathrm{Variance}$ with each term
   non-negative; without e-flatness, the algebraic data bias
   $D_{\mathrm{KL}}(P \Vert \bar{Q}) - D_{\mathrm{KL}}(P \Vert Q^0)$ still satisfies the additive
   identity but can become strictly negative.
4. **Hidden-variable marginal obstruction**: an explicit two-visible-unit binary Boltzmann
   machine whose visible-marginal family is not e-flat and exhibits strictly negative algebraic
   data bias.
5. **Cross-entropy decomposition**: the Gibbs identity and three-component decomposition of
   expected cross-entropy.

## Main declarations

* `Papers.arxiv_2604_12340.eMixture`, `Papers.arxiv_2604_12340.eMixtureLogNorm`,
  `Papers.arxiv_2604_12340.eMixture_variance_identity`: e-mixture and dual variance identity.
* `Papers.arxiv_2604_12340.expFamilyMeasure`, `Papers.arxiv_2604_12340.IsEFlatExpFamily`,
  `Papers.arxiv_2604_12340.IsMProjection`,
  `Papers.arxiv_2604_12340.isMProjection_iff_moment_eq`,
  `Papers.arxiv_2604_12340.generalized_pythagorean_theorem`: Generalized Pythagorean Theorem.
* `Papers.arxiv_2604_12340.three_component_decomposition`,
  `Papers.arxiv_2604_12340.unconditional_algebraic_decomposition`,
  `Papers.arxiv_2604_12340.dataBiasAlg_eq_dataBiasGPT_of_isEFlat`: three-component decomposition
  and equivalence of algebraic and KL data bias under e-flatness.
* `Papers.arxiv_2604_12340.rbmVisibleMarginals_not_isEFlat`,
  `Papers.arxiv_2604_12340.exists_neg_dataBiasAlg_rbmVisible`: non-e-flatness and negative
  algebraic data bias of visible marginals.
* `Papers.arxiv_2604_12340.toReal_klDiv_eq_crossEntropy_sub_entropy`,
  `Papers.arxiv_2604_12340.crossEntropy_three_component_decomposition`: cross-entropy
  decomposition.

## Source correspondence

* `\label{eq:GEdef}`, `\label{eq:expfam}`, `\label{eq:emixture}` in
  `main_arxiv.tex`.
* `\label{thm:GPT}` (`\label{eq:GPT}`): `generalized_pythagorean_theorem`,
  `toReal_generalized_pythagorean_theorem`.
* `\label{thm:3decomp}` (`\label{eq:3decomp-thm}`): `three_component_decomposition`.
* `\label{eq:emixture-var}`: `eMixture_variance_identity`.
* `\label{rem:two-forms}` (`\label{eq:databias-alg}`, `\label{eq:databias-gpt}`):
  `unconditional_algebraic_decomposition`, `dataBiasAlg_eq_dataBiasGPT_of_isEFlat`.
* `\label{prop:negative}`: `rbmVisibleMarginals_not_isEFlat`,
  `exists_neg_dataBiasAlg_rbmVisible`.
* `\label{eq:gibbs}`, `\label{eq:cross-entropy-decomp}`:
  `toReal_klDiv_eq_crossEntropy_sub_entropy`, `crossEntropy_three_component_decomposition`.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_12340

/-! ### 1. Ensemble e-mixture and dual variance identity -/

section EMixture

variable {V Ω : Type*} [MeasurableSpace V]

/-- Normalized log-density $\log q_m(v) = g_m(v) - \log \int \exp(g_m)\,d\mu$ of the
exponentially tilted model $\mu.\mathrm{tilted}(g_m)$ relative to base measure $\mu$. -/
noncomputable def normalizedLogDensity (μ : Measure V) (g : Ω → V → ℝ) (m : Ω) (v : V) : ℝ :=
  g m v - Real.log (∫ x, Real.exp (g m x) ∂μ)

/-- Definitional unfolding of `normalizedLogDensity`. -/
lemma normalizedLogDensity_def (μ : Measure V) (g : Ω → V → ℝ) (m : Ω) (v : V) :
    normalizedLogDensity μ g m v = g m v - Real.log (∫ x, Real.exp (g m x) ∂μ) :=
  rfl

variable [MeasurableSpace Ω]

/-- Ensemble-averaged log-density $\langle \log q_m(v) \rangle_m$ with respect to dataset
distribution $\rho$. -/
noncomputable def avgLogDensity (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) (v : V) : ℝ :=
  ∫ m, normalizedLogDensity μ g m v ∂ρ

/-- Definitional unfolding of `avgLogDensity`. -/
lemma avgLogDensity_def (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) (v : V) :
    avgLogDensity μ ρ g v = ∫ m, normalizedLogDensity μ g m v ∂ρ :=
  rfl

/-- Log-normalization constant $\bar{F} = -\log \int \exp\langle \log q_m(v) \rangle_m\,d\mu(v)$
of the ensemble e-mixture. -/
noncomputable def eMixtureLogNorm (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) : ℝ :=
  -Real.log (∫ v, Real.exp (avgLogDensity μ ρ g v) ∂μ)

/-- Definitional unfolding of `eMixtureLogNorm`. -/
lemma eMixtureLogNorm_def (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) :
    eMixtureLogNorm μ ρ g = -Real.log (∫ v, Real.exp (avgLogDensity μ ρ g v) ∂μ) :=
  rfl

/-- Ensemble e-mixture $\bar{Q} = \mu.\mathrm{tilted}(\langle \log q_m \rangle_m)$ of the tilted
models $\{ \mu.\mathrm{tilted}(g_m) \}_{m \sim \rho}$. -/
noncomputable def eMixture (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) : Measure V :=
  μ.tilted (avgLogDensity μ ρ g)

/-- Definitional unfolding of `eMixture`. -/
lemma eMixture_def (μ : Measure V) (ρ : Measure Ω) (g : Ω → V → ℝ) :
    eMixture μ ρ g = μ.tilted (avgLogDensity μ ρ g) :=
  rfl

/-- Regularity hypotheses ensuring finite KL divergences and Fubini exchange for an ensemble of
exponentially tilted models $Q^m = \mu.\mathrm{tilted}(g_m)$ relative to $P$. -/
structure EMixtureRegularity (μ : Measure V) (ρ : Measure Ω) (P : Measure V)
    (g : Ω → V → ℝ) : Prop where
  ac_base : P ≪ μ
  integrable_llr_base : Integrable (llr P μ) P
  integrable_exp_member : ∀ m, Integrable (fun v ↦ Real.exp (g m v)) μ
  integrable_member_target : ∀ m, Integrable (g m) P
  integrable_exp_avg : Integrable (fun v ↦ Real.exp (avgLogDensity μ ρ g v)) μ
  integrable_avg_target : Integrable (avgLogDensity μ ρ g) P
  integrable_prod_target :
    Integrable (Function.uncurry fun m v ↦ normalizedLogDensity μ g m v) (ρ.prod P)

/-- Expected KL divergence from $P$ to the ensemble $\{Q^m\}_{m \sim \rho}$ decomposes into the KL
divergence to the e-mixture $\bar{Q}$ plus the e-mixture log-normalization $\bar{F}$. -/
theorem toReal_klDiv_eMixture_add_logNorm {μ P : Measure V} {ρ : Measure Ω}
    [SigmaFinite μ] [NeZero μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    {g : Ω → V → ℝ} (hreg : EMixtureRegularity μ ρ P g) :
    ∫ m, (klDiv P (μ.tilted (g m))).toReal ∂ρ =
      (klDiv P (eMixture μ ρ g)).toReal + eMixtureLogNorm μ ρ g := by
  have hbar_prob : IsProbabilityMeasure (eMixture μ ρ g) :=
    isProbabilityMeasure_tilted hreg.integrable_exp_avg
  have hbar_ac : P ≪ eMixture μ ρ g :=
    hreg.ac_base.trans (absolutelyContinuous_tilted hreg.integrable_exp_avg)
  have hbar_llr : Integrable (llr P (eMixture μ ρ g)) P :=
    integrable_llr_tilted_right hreg.ac_base hreg.integrable_avg_target
      hreg.integrable_llr_base hreg.integrable_exp_avg
  have hbar_kl : (klDiv P (eMixture μ ρ g)).toReal =
      ∫ v, llr P μ v ∂P - ∫ v, avgLogDensity μ ρ g v ∂P - eMixtureLogNorm μ ρ g := by
    rw [toReal_klDiv hbar_ac hbar_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
      eMixture_def,
      integral_llr_tilted_right hreg.ac_base hreg.integrable_avg_target
        hreg.integrable_exp_avg hreg.integrable_llr_base, eMixtureLogNorm_def]
    ring
  have hmem_kl : ∀ m, (klDiv P (μ.tilted (g m))).toReal =
      ∫ v, llr P μ v ∂P - ∫ v, normalizedLogDensity μ g m v ∂P := fun m ↦ by
    have hm_prob : IsProbabilityMeasure (μ.tilted (g m)) :=
      isProbabilityMeasure_tilted (hreg.integrable_exp_member m)
    have hm_ac : P ≪ μ.tilted (g m) :=
      hreg.ac_base.trans (absolutelyContinuous_tilted (hreg.integrable_exp_member m))
    have hm_llr : Integrable (llr P (μ.tilted (g m))) P :=
      integrable_llr_tilted_right hreg.ac_base (hreg.integrable_member_target m)
        hreg.integrable_llr_base (hreg.integrable_exp_member m)
    rw [toReal_klDiv hm_ac hm_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
      integral_llr_tilted_right hreg.ac_base (hreg.integrable_member_target m)
        (hreg.integrable_exp_member m) hreg.integrable_llr_base]
    simp only [normalizedLogDensity_def,
      integral_sub (hreg.integrable_member_target m) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hfubini : ∫ m, (∫ v, normalizedLogDensity μ g m v ∂P) ∂ρ =
      ∫ v, avgLogDensity μ ρ g v ∂P := by
    simpa only [avgLogDensity_def] using integral_integral_swap hreg.integrable_prod_target
  have hint_mem : Integrable (fun m ↦ ∫ v, normalizedLogDensity μ g m v ∂P) ρ :=
    hreg.integrable_prod_target.integral_prod_left
  simp_rw [hmem_kl]
  rw [integral_sub (integrable_const _) hint_mem, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hfubini, hbar_kl]
  ring

/-- Expected KL divergence from the e-mixture $\bar{Q}$ to the ensemble members $Q^m$ equals the
e-mixture log-normalization $\bar{F}$, which is consequently non-negative. -/
theorem toReal_klDiv_eMixture_self_eq_logNorm {μ : Measure V} {ρ : Measure Ω}
    [SigmaFinite μ] [NeZero μ] [IsProbabilityMeasure ρ] {g : Ω → V → ℝ}
    (hreg_bar : EMixtureRegularity μ ρ (eMixture μ ρ g) g) :
    ∫ m, (klDiv (eMixture μ ρ g) (μ.tilted (g m))).toReal ∂ρ = eMixtureLogNorm μ ρ g := by
  have hbar_prob : IsProbabilityMeasure (eMixture μ ρ g) :=
    isProbabilityMeasure_tilted hreg_bar.integrable_exp_avg
  have h := toReal_klDiv_eMixture_add_logNorm hreg_bar
  rw [klDiv_self, ENNReal.toReal_zero, zero_add] at h
  exact h

/-- Non-negativity of the e-mixture log-normalization $\bar{F} \ge 0$. -/
theorem eMixtureLogNorm_nonneg {μ : Measure V} {ρ : Measure Ω}
    [SigmaFinite μ] [NeZero μ] [IsProbabilityMeasure ρ]
    {g : Ω → V → ℝ} (hreg_bar : EMixtureRegularity μ ρ (eMixture μ ρ g) g) :
    0 ≤ eMixtureLogNorm μ ρ g := by
  rw [← toReal_klDiv_eMixture_self_eq_logNorm hreg_bar]
  exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- **E-mixture variance identity** (`\label{eq:emixture-var}`): for any reference distribution
$P$ and ensemble $\{Q^m\}_{m \sim \rho}$ (with no e-flatness hypothesis),
$\mathbb{E}_m[D_{\mathrm{KL}}(P \Vert Q^m)] = D_{\mathrm{KL}}(P \Vert \bar{Q}) +
\mathbb{E}_m[D_{\mathrm{KL}}(\bar{Q} \Vert Q^m)]$. -/
theorem eMixture_variance_identity {μ P : Measure V} {ρ : Measure Ω}
    [SigmaFinite μ] [NeZero μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    {g : Ω → V → ℝ} (hreg_P : EMixtureRegularity μ ρ P g)
    (hreg_bar : EMixtureRegularity μ ρ (eMixture μ ρ g) g) :
    ∫ m, (klDiv P (μ.tilted (g m))).toReal ∂ρ =
      (klDiv P (eMixture μ ρ g)).toReal +
        ∫ m, (klDiv (eMixture μ ρ g) (μ.tilted (g m))).toReal ∂ρ := by
  rw [toReal_klDiv_eMixture_add_logNorm hreg_P, toReal_klDiv_eMixture_self_eq_logNorm hreg_bar]

end EMixture

/-! ### 2. Exponential families, e-flat submanifolds, and Generalized Pythagorean Theorem -/

section ExponentialFamilyGPT

variable {V ι : Type*} [Fintype ι]

/-- Natural exponential family potential $\theta \cdot F(v) = \langle \theta, F(v) \rangle$. -/
noncomputable def expFamilyPotential (F : V → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (v : V) : ℝ :=
  ⟪θ, F v⟫

/-- Definitional unfolding of `expFamilyPotential`. -/
lemma expFamilyPotential_def (F : V → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (v : V) :
    expFamilyPotential F θ v = ⟪θ, F v⟫ :=
  rfl

variable [MeasurableSpace V]

/-- Natural exponential family measure $Q_\theta = \mu.\mathrm{tilted}(\langle \theta, F(\cdot)
\rangle)$. -/
noncomputable def expFamilyMeasure (μ : Measure V) (F : V → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : Measure V :=
  μ.tilted (expFamilyPotential F θ)

/-- Definitional unfolding of `expFamilyMeasure`. -/
lemma expFamilyMeasure_def (μ : Measure V) (F : V → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamilyMeasure μ F θ = μ.tilted (expFamilyPotential F θ) :=
  rfl

/-- An affine subspace $A$ of natural parameters defines an **e-flat submanifold** of the
exponential family generated by $(\mu, F)$ when $A$ is nonempty and every $\theta \in A$ lies in
the interior of the exponential-integrability domain along every tangent direction
$\delta \in A.\mathrm{direction}$. -/
def IsEFlatExpFamily (μ : Measure V) (F : V → EuclideanSpace ℝ ι)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ ι)) : Prop :=
  (A : Set (EuclideanSpace ℝ ι)).Nonempty ∧
    ∀ θ ∈ A, Integrable (fun v ↦ Real.exp ⟪θ, F v⟫) μ ∧
      ∀ δ ∈ A.direction,
        0 ∈ interior (ProbabilityTheory.integrableExpSet (fun v ↦ ⟪δ, F v⟫)
          (expFamilyMeasure μ F θ))

/-- $Q_{\theta^*}$ ($\theta^* \in A$) is the **m-projection** of $P$ onto the submanifold
parameterized by $A$ if it minimizes $D_{\mathrm{KL}}(P \Vert Q_\theta)$ over $\theta \in A$. -/
def IsMProjection (μ : Measure V) (F : V → EuclideanSpace ℝ ι)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (P : Measure V)
    (θ_star : EuclideanSpace ℝ ι) : Prop :=
  θ_star ∈ A ∧
    ∀ θ ∈ A, klDiv P (expFamilyMeasure μ F θ_star) ≤ klDiv P (expFamilyMeasure μ F θ)

private lemma expFamilyMeasure_add_smul {μ : Measure V} {F : V → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} (hθ : Integrable (fun v ↦ Real.exp ⟪θ, F v⟫) μ)
    (δ : EuclideanSpace ℝ ι) (t : ℝ) :
    expFamilyMeasure μ F (θ + t • δ) =
      (expFamilyMeasure μ F θ).tilted (fun v ↦ t * ⟪δ, F v⟫) := by
  have hθ' : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ v)) μ := hθ
  rw [expFamilyMeasure_def, expFamilyMeasure_def, tilted_tilted hθ']
  congr 1
  ext v
  simp only [expFamilyPotential_def, Pi.add_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]

private lemma integrable_inner_of_mem_direction {μ : Measure V} [NeZero μ]
    {F : V → EuclideanSpace ℝ ι} {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    (hA : IsEFlatExpFamily μ F A) {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ A)
    {δ : EuclideanSpace ℝ ι} (hδ : δ ∈ A.direction) :
    Integrable (fun v ↦ ⟪δ, F v⟫) (expFamilyMeasure μ F θ) := by
  have hθ_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ v)) μ := (hA.2 θ hθ).1
  have hQ_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ) :=
    isProbabilityMeasure_tilted hθ_int
  have hmem := (ProbabilityTheory.memLp_tilted_mul ((hA.2 θ hθ).2 δ hδ) 1).integrable le_rfl
  have hzero : (fun x ↦ (0 : ℝ) * ⟪δ, F x⟫) = 0 := by ext; simp
  rwa [hzero, tilted_zero] at hmem

private lemma integrable_inner_of_integrable_norm {P : Measure V}
    {F : V → EuclideanSpace ℝ ι} (hFP : Integrable F P) (δ : EuclideanSpace ℝ ι) :
    Integrable (fun v ↦ ⟪δ, F v⟫) P :=
  hFP.inner_const δ |>.congr (.of_forall fun _ ↦ real_inner_comm _ _)

/-- **Moment-matching characterization of m-projection**: for an e-flat exponential family
parameterized by an affine subspace $A$ and a reference distribution $P$ with finite KL to $\mu$
and integrable sufficient statistic $F$, $Q_{\theta^*}$ ($\theta^* \in A$) is the m-projection of
$P$ onto $A$ if and only if $\mathbb{E}_P[\langle \delta, F \rangle] =
\mathbb{E}_{Q_{\theta^*}}[\langle \delta, F \rangle]$ for all tangent directions
$\delta \in A.\mathrm{direction}$. -/
theorem isMProjection_iff_moment_eq {μ P : Measure V} [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure P] {F : V → EuclideanSpace ℝ ι}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)}
    (hA : IsEFlatExpFamily μ F A) (hPμ : P ≪ μ) (hllr : Integrable (llr P μ) P)
    (hFP : Integrable F P) {θ_star : EuclideanSpace ℝ ι} (hθ_star : θ_star ∈ A) :
    IsMProjection μ F A P θ_star ↔
      ∀ δ ∈ A.direction,
        ∫ v, ⟪δ, F v⟫ ∂P = ∫ v, ⟪δ, F v⟫ ∂(expFamilyMeasure μ F θ_star) := by
  have hQ_star_int : Integrable (fun v ↦ Real.exp ⟪θ_star, F v⟫) μ := (hA.2 θ_star hθ_star).1
  have hQ_star_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ_star) :=
    isProbabilityMeasure_tilted hQ_star_int
  have hPQ_star_ac : P ≪ expFamilyMeasure μ F θ_star :=
    hPμ.trans (absolutelyContinuous_tilted hQ_star_int)
  refine ⟨fun hproj δ hδ ↦ ?_, fun hmom ↦ ⟨hθ_star, fun θ hθ ↦ ?_⟩⟩
  · have hδ_int_Q : Integrable (fun v ↦ ⟪δ, F v⟫) (expFamilyMeasure μ F θ_star) :=
      integrable_inner_of_mem_direction hA hθ_star hδ
    have hδ_int_P : Integrable (fun v ↦ ⟪δ, F v⟫) P :=
      integrable_inner_of_integrable_norm hFP δ
    have h0_in := (hA.2 θ_star hθ_star).2 δ hδ
    let X : V → ℝ := fun v ↦ ⟪δ, F v⟫
    let Q₀ := expFamilyMeasure μ F θ_star
    let φ : ℝ → ℝ := fun t ↦ (klDiv P (Q₀.tilted (t * X ·))).toReal
    have hφ_min : IsLocalMin φ 0 := by
      filter_upwards [isOpen_interior.mem_nhds h0_in] with t ht
      have ht_mem : θ_star + t • δ ∈ A := by
        have hv := AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem t hδ) hθ_star
        rwa [vadd_eq_add, add_comm] at hv
      have hle := hproj.2 (θ_star + t • δ) ht_mem
      rw [expFamilyMeasure_add_smul hQ_star_int δ t] at hle
      have hne_top : klDiv P (Q₀.tilted (t * X ·)) ≠ ∞ := by
        have ht_prob : IsProbabilityMeasure (Q₀.tilted (t * X ·)) :=
          isProbabilityMeasure_tilted_mul ht
        exact klDiv_ne_top (hPQ_star_ac.trans (absolutelyContinuous_tilted (interior_subset ht)))
          (integrable_llr_tilted_right hPQ_star_ac (hδ_int_P.const_mul t)
            (integrable_llr_tilted_right hPμ
              (show Integrable (expFamilyPotential F θ_star) P from
                integrable_inner_of_integrable_norm hFP θ_star)
              hllr hQ_star_int) (interior_subset ht))
      dsimp only [φ]
      have hzero_tilt : Q₀.tilted (fun x ↦ (0 : ℝ) * X x) = Q₀ := by
        have hz : (fun x ↦ (0 : ℝ) * X x) = 0 := by ext; simp
        rw [hz, tilted_zero]
      rw [hzero_tilt]
      exact ENNReal.toReal_mono hne_top hle
    have hφ_deriv : HasDerivAt φ
        (∫ v, X v ∂Q₀ - ∫ v, X v ∂P) 0 := by
      have hpsi_d : HasDerivAt (ProbabilityTheory.cgf X Q₀)
          (∫ v, X v ∂Q₀) 0 := by
        have hd := (ProbabilityTheory.analyticAt_cgf h0_in).differentiableAt.hasDerivAt
        have hderiv_cgf : deriv (ProbabilityTheory.cgf X Q₀) 0 = ∫ v, X v ∂Q₀ := by
          rw [← ProbabilityTheory.integral_tilted_mul_self h0_in]
          have hz : (fun x ↦ (0 : ℝ) * X x) = 0 := by ext; simp
          rw [hz, tilted_zero]
        rwa [hderiv_cgf] at hd
      have hcgf_0 : ProbabilityTheory.cgf X Q₀ 0 = 0 := by simp [ProbabilityTheory.cgf]
      have hlin_d : HasDerivAt (fun t : ℝ ↦
          (klDiv P Q₀).toReal - t * ∫ v, X v ∂P + ProbabilityTheory.cgf X Q₀ t)
          (∫ v, X v ∂Q₀ - ∫ v, X v ∂P) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (klDiv P Q₀).toReal - t * ∫ v, X v ∂P)
            (0 - 1 * ∫ v, X v ∂P) 0 :=
          (hasDerivAt_const 0 _).sub ((hasDerivAt_id 0).mul_const _)
        convert h1.add hpsi_d using 1
        ring
      refine hlin_d.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds h0_in] with t ht
      have ht_prob : IsProbabilityMeasure (Q₀.tilted (t * X ·)) :=
        isProbabilityMeasure_tilted_mul ht
      have ht_ac : P ≪ Q₀.tilted (t * X ·) :=
        hPQ_star_ac.trans (absolutelyContinuous_tilted (interior_subset ht))
      have hP_llr_Q₀ : Integrable (llr P Q₀) P :=
        integrable_llr_tilted_right hPμ
          (show Integrable (expFamilyPotential F θ_star) P from
            integrable_inner_of_integrable_norm hFP θ_star)
          hllr hQ_star_int
      have ht_llr : Integrable (llr P (Q₀.tilted (t * X ·))) P :=
        integrable_llr_tilted_right hPQ_star_ac (hδ_int_P.const_mul t)
          hP_llr_Q₀ (interior_subset ht)
      dsimp only [φ]
      rw [toReal_klDiv ht_ac ht_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
        integral_llr_tilted_right hPQ_star_ac (hδ_int_P.const_mul t)
          (interior_subset ht) hP_llr_Q₀,
        toReal_klDiv hPQ_star_ac hP_llr_Q₀, probReal_univ, probReal_univ, add_sub_cancel_right,
        integral_const_mul, ProbabilityTheory.cgf, ProbabilityTheory.mgf]
    have hderiv_zero : ∫ v, X v ∂Q₀ - ∫ v, X v ∂P = 0 :=
      hφ_min.hasDerivAt_eq_zero hφ_deriv
    linarith
  · set δ : EuclideanSpace ℝ ι := θ -ᵥ θ_star
    have hδ : δ ∈ A.direction := AffineSubspace.vsub_mem_direction hθ hθ_star
    have hθ_eq : θ = θ_star + (1 : ℝ) • δ := by
      simp [δ, vsub_eq_sub]
    have hQ_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ v)) μ := (hA.2 θ hθ).1
    have hQ_star_int' : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ_star v)) μ :=
      (hA.2 θ_star hθ_star).1
    have hQ_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ) :=
      isProbabilityMeasure_tilted hQ_int
    have hQ_star_Q_ac : expFamilyMeasure μ F θ_star ≪ expFamilyMeasure μ F θ :=
      (tilted_absolutelyContinuous μ _).trans (absolutelyContinuous_tilted hQ_int)
    have hδ_int_Q : Integrable (fun v ↦ ⟪δ, F v⟫) (expFamilyMeasure μ F θ_star) :=
      integrable_inner_of_mem_direction hA hθ_star hδ
    have hδ_int_P : Integrable (fun v ↦ ⟪δ, F v⟫) P :=
      integrable_inner_of_integrable_norm hFP δ
    have hexp_δ : Integrable (fun v ↦ Real.exp ((1 : ℝ) * ⟪δ, F v⟫))
        (expFamilyMeasure μ F θ_star) := by
      rw [expFamilyMeasure_def, integrable_tilted_iff hQ_star_int']
      refine hQ_int.congr (.of_forall fun v ↦ ?_)
      simp only [smul_eq_mul, ← Real.exp_add, expFamilyPotential_def, one_mul, δ, vsub_eq_sub,
        inner_sub_left]
      ring_nf
    have hQ_eq : expFamilyMeasure μ F θ =
        (expFamilyMeasure μ F θ_star).tilted (fun v ↦ (1 : ℝ) * ⟪δ, F v⟫) := by
      rw [hθ_eq]
      exact expFamilyMeasure_add_smul hQ_star_int δ 1
    have hllr_QQ : Integrable (llr (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ))
        (expFamilyMeasure μ F θ_star) := by
      rw [hQ_eq]
      exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl
        (hδ_int_Q.const_mul 1)
        ((integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)) hexp_δ
    have hllr_PQ : Integrable (llr (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ)) P := by
      rw [hQ_eq]
      refine (integrable_congr
        (hPQ_star_ac.ae_eq (llr_tilted_right Measure.AbsolutelyContinuous.rfl hexp_δ))).mpr ?_
      refine Integrable.add ((hδ_int_P.const_mul 1).neg.add (integrable_const _)) ?_
      exact (integrable_congr (hPQ_star_ac.ae_eq (llr_self _))).mpr (integrable_zero _ _ _)
    have hpyth : klDiv P (expFamilyMeasure μ F θ) =
        klDiv P (expFamilyMeasure μ F θ_star) +
          klDiv (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ) := by
      refine TauCeti.klDiv_eq_klDiv_add_klDiv hPQ_star_ac hQ_star_Q_ac hllr_PQ hllr_QQ ?_
      rw [hQ_eq,
        integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl (hδ_int_Q.const_mul 1) hexp_δ
          ((integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)),
        integral_congr_ae (llr_self _),
        integral_congr_ae
          (hPQ_star_ac.ae_eq (llr_tilted_right Measure.AbsolutelyContinuous.rfl hexp_δ))]
      have hterm1 : Integrable (fun a ↦ -(1 * ⟪δ, F a⟫) +
          Real.log (∫ z, Real.exp (1 * ⟪δ, F z⟫) ∂expFamilyMeasure μ F θ_star)) P :=
        (hδ_int_P.const_mul 1).neg.add (integrable_const _)
      have hterm2 : Integrable (llr (expFamilyMeasure μ F θ_star)
          (expFamilyMeasure μ F θ_star)) P :=
        (integrable_congr (hPQ_star_ac.ae_eq (llr_self _))).mpr (integrable_zero _ _ _)
      have hterm0 : Integrable (fun a ↦ -((1 : ℝ) * ⟪δ, F a⟫)) P :=
        (hδ_int_P.const_mul 1).neg
      rw [integral_add hterm1 hterm2,
        integral_congr_ae (hPQ_star_ac.ae_eq (llr_self _)),
        integral_add hterm0 (integrable_const _),
        integral_neg, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_const_mul, hmom δ hδ]
      simp only [Pi.zero_apply, integral_zero]
      ring
    rw [hpyth]
    exact self_le_add_right _ _

/-- **Generalized Pythagorean Theorem** (`\label{thm:GPT}`, `ℝ≥0∞` form): for an e-flat
submanifold $A$ and the m-projection $Q_{\theta^*}$ of $P$ onto $A$, every $Q_\theta$
($\theta \in A$) satisfies
$D_{\mathrm{KL}}(P \Vert Q_\theta) = D_{\mathrm{KL}}(P \Vert Q_{\theta^*}) +
D_{\mathrm{KL}}(Q_{\theta^*} \Vert Q_\theta)$. -/
theorem generalized_pythagorean_theorem {μ P : Measure V} [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure P] {F : V → EuclideanSpace ℝ ι}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hA : IsEFlatExpFamily μ F A)
    (hPμ : P ≪ μ) (hllr : Integrable (llr P μ) P) (hFP : Integrable F P)
    {θ_star θ : EuclideanSpace ℝ ι} (hproj : IsMProjection μ F A P θ_star) (hθ : θ ∈ A) :
    klDiv P (expFamilyMeasure μ F θ) =
      klDiv P (expFamilyMeasure μ F θ_star) +
        klDiv (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ) := by
  have hmom := (isMProjection_iff_moment_eq hA hPμ hllr hFP hproj.1).mp hproj
  set δ : EuclideanSpace ℝ ι := θ -ᵥ θ_star
  have hδ : δ ∈ A.direction := AffineSubspace.vsub_mem_direction hθ hproj.1
  have hθ_eq : θ = θ_star + (1 : ℝ) • δ := by simp [δ, vsub_eq_sub]
  have hQ_star_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ_star v)) μ :=
    (hA.2 θ_star hproj.1).1
  have hQ_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ v)) μ := (hA.2 θ hθ).1
  have hQ_star_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ_star) :=
    isProbabilityMeasure_tilted hQ_star_int
  have hQ_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ) :=
    isProbabilityMeasure_tilted hQ_int
  have hPQ_star_ac : P ≪ expFamilyMeasure μ F θ_star :=
    hPμ.trans (absolutelyContinuous_tilted hQ_star_int)
  have hQ_star_Q_ac : expFamilyMeasure μ F θ_star ≪ expFamilyMeasure μ F θ :=
    (tilted_absolutelyContinuous μ _).trans (absolutelyContinuous_tilted hQ_int)
  have hδ_int_Q : Integrable (fun v ↦ ⟪δ, F v⟫) (expFamilyMeasure μ F θ_star) :=
    integrable_inner_of_mem_direction hA hproj.1 hδ
  have hδ_int_P : Integrable (fun v ↦ ⟪δ, F v⟫) P :=
    integrable_inner_of_integrable_norm hFP δ
  have hexp_δ : Integrable (fun v ↦ Real.exp ((1 : ℝ) * ⟪δ, F v⟫))
      (expFamilyMeasure μ F θ_star) := by
    rw [expFamilyMeasure_def, integrable_tilted_iff hQ_star_int]
    refine hQ_int.congr (.of_forall fun v ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, expFamilyPotential_def, one_mul, δ, vsub_eq_sub,
      inner_sub_left]
    ring_nf
  have hQ_eq : expFamilyMeasure μ F θ =
      (expFamilyMeasure μ F θ_star).tilted (fun v ↦ (1 : ℝ) * ⟪δ, F v⟫) := by
    rw [hθ_eq]
    exact expFamilyMeasure_add_smul (by simpa only [expFamilyPotential_def] using hQ_star_int) δ 1
  have hllr_QQ : Integrable (llr (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ))
      (expFamilyMeasure μ F θ_star) := by
    rw [hQ_eq]
    exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl
      (hδ_int_Q.const_mul 1)
      ((integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)) hexp_δ
  have hllr_PQ : Integrable (llr (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ)) P := by
    rw [hQ_eq]
    refine (integrable_congr
      (hPQ_star_ac.ae_eq (llr_tilted_right Measure.AbsolutelyContinuous.rfl hexp_δ))).mpr ?_
    refine Integrable.add ((hδ_int_P.const_mul 1).neg.add (integrable_const _)) ?_
    exact (integrable_congr (hPQ_star_ac.ae_eq (llr_self _))).mpr (integrable_zero _ _ _)
  refine TauCeti.klDiv_eq_klDiv_add_klDiv hPQ_star_ac hQ_star_Q_ac hllr_PQ hllr_QQ ?_
  rw [hQ_eq,
    integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl (hδ_int_Q.const_mul 1) hexp_δ
      ((integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)),
    integral_congr_ae (llr_self _),
    integral_congr_ae
      (hPQ_star_ac.ae_eq (llr_tilted_right Measure.AbsolutelyContinuous.rfl hexp_δ))]
  have hterm1 : Integrable (fun a ↦ -(1 * ⟪δ, F a⟫) +
      Real.log (∫ z, Real.exp (1 * ⟪δ, F z⟫) ∂expFamilyMeasure μ F θ_star)) P :=
    (hδ_int_P.const_mul 1).neg.add (integrable_const _)
  have hterm2 : Integrable (llr (expFamilyMeasure μ F θ_star)
      (expFamilyMeasure μ F θ_star)) P :=
    (integrable_congr (hPQ_star_ac.ae_eq (llr_self _))).mpr (integrable_zero _ _ _)
  have hterm0 : Integrable (fun a ↦ -((1 : ℝ) * ⟪δ, F a⟫)) P :=
    (hδ_int_P.const_mul 1).neg
  rw [integral_add hterm1 hterm2,
    integral_congr_ae (hPQ_star_ac.ae_eq (llr_self _)),
    integral_add hterm0 (integrable_const _),
    integral_neg, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, hmom δ hδ]
  simp only [Pi.zero_apply, integral_zero]
  ring

/-- **Generalized Pythagorean Theorem** (`\label{thm:GPT}`, real-valued form). -/
theorem toReal_generalized_pythagorean_theorem {μ P : Measure V} [SigmaFinite μ]
    [NeZero μ] [IsProbabilityMeasure P] {F : V → EuclideanSpace ℝ ι}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hA : IsEFlatExpFamily μ F A)
    (hPμ : P ≪ μ) (hllr : Integrable (llr P μ) P) (hFP : Integrable F P)
    {θ_star θ : EuclideanSpace ℝ ι} (hproj : IsMProjection μ F A P θ_star) (hθ : θ ∈ A) :
    (klDiv P (expFamilyMeasure μ F θ)).toReal =
      (klDiv P (expFamilyMeasure μ F θ_star)).toReal +
        (klDiv (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ)).toReal := by
  have hQ_star_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ_star v)) μ :=
    (hA.2 θ_star hproj.1).1
  have hQ_int : Integrable (fun v ↦ Real.exp (expFamilyPotential F θ v)) μ := (hA.2 θ hθ).1
  have hQ_star_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ_star) :=
    isProbabilityMeasure_tilted hQ_star_int
  have hQ_prob : IsProbabilityMeasure (expFamilyMeasure μ F θ) :=
    isProbabilityMeasure_tilted hQ_int
  have hne1 : klDiv P (expFamilyMeasure μ F θ_star) ≠ ∞ :=
    klDiv_ne_top (hPμ.trans (absolutelyContinuous_tilted hQ_star_int))
      (integrable_llr_tilted_right hPμ
        (show Integrable (expFamilyPotential F θ_star) P from
          integrable_inner_of_integrable_norm hFP θ_star)
        hllr hQ_star_int)
  have hne2 : klDiv (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ) ≠ ∞ := by
    set δ : EuclideanSpace ℝ ι := θ -ᵥ θ_star
    have hδ : δ ∈ A.direction := AffineSubspace.vsub_mem_direction hθ hproj.1
    have hθ_eq : θ = θ_star + (1 : ℝ) • δ := by simp [δ, vsub_eq_sub]
    have hδ_int_Q : Integrable (fun v ↦ ⟪δ, F v⟫) (expFamilyMeasure μ F θ_star) :=
      integrable_inner_of_mem_direction hA hproj.1 hδ
    have hexp_δ : Integrable (fun v ↦ Real.exp ((1 : ℝ) * ⟪δ, F v⟫))
        (expFamilyMeasure μ F θ_star) := by
      rw [expFamilyMeasure_def, integrable_tilted_iff hQ_star_int]
      refine hQ_int.congr (.of_forall fun v ↦ ?_)
      simp only [smul_eq_mul, ← Real.exp_add, expFamilyPotential_def, one_mul, δ, vsub_eq_sub,
        inner_sub_left]
      ring_nf
    rw [hθ_eq]
    exact klDiv_ne_top
      (by rw [expFamilyMeasure_add_smul
            (by simpa only [expFamilyPotential_def] using hQ_star_int) δ 1]
          exact absolutelyContinuous_tilted hexp_δ)
      (by rw [expFamilyMeasure_add_smul
            (by simpa only [expFamilyPotential_def] using hQ_star_int) δ 1]
          exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl (hδ_int_Q.const_mul 1)
            ((integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)) hexp_δ)
  rw [generalized_pythagorean_theorem hA hPμ hllr hFP hproj hθ,
    ENNReal.toReal_add hne1 hne2]

end ExponentialFamilyGPT

/-! ### 3. Three-component decomposition and two forms of data bias -/

section ThreeComponentDecomposition

variable {V : Type*} [MeasurableSpace V]

/-- **Algebraic data bias** (`\label{eq:databias-alg}`):
$\mathrm{Data\ bias}_{\mathrm{alg}} := D_{\mathrm{KL}}(P \Vert \bar{Q}) -
D_{\mathrm{KL}}(P \Vert Q^0)$. -/
noncomputable def dataBiasAlg (P Q_zero Q_bar : Measure V) : ℝ :=
  (klDiv P Q_bar).toReal - (klDiv P Q_zero).toReal

/-- Definitional unfolding of `dataBiasAlg`. -/
lemma dataBiasAlg_def (P Q_zero Q_bar : Measure V) :
    dataBiasAlg P Q_zero Q_bar = (klDiv P Q_bar).toReal - (klDiv P Q_zero).toReal :=
  rfl

/-- **GPT data bias** (`\label{eq:databias-gpt}`):
$\mathrm{Data\ bias}_{\mathrm{GPT}} := D_{\mathrm{KL}}(Q^0 \Vert \bar{Q})$. -/
noncomputable def dataBiasGPT (Q_zero Q_bar : Measure V) : ℝ :=
  (klDiv Q_zero Q_bar).toReal

/-- Definitional unfolding of `dataBiasGPT`. -/
lemma dataBiasGPT_def (Q_zero Q_bar : Measure V) :
    dataBiasGPT Q_zero Q_bar = (klDiv Q_zero Q_bar).toReal :=
  rfl

/-- **Unconditional algebraic three-component decomposition** (`\label{rem:two-forms}`):
for any reference $P$, any candidate $Q^0$, and any ensemble $\{Q^m\}_{m \sim \rho}$ with
e-mixture $\bar{Q}$,
$\mathrm{GE} = \mathrm{ME} + \mathrm{Data\ bias}_{\mathrm{alg}} + \mathrm{Variance}$,
without requiring e-flatness. -/
theorem unconditional_algebraic_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {μ P : Measure V} {ρ : Measure Ω} [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] {g : Ω → V → ℝ}
    (Q_zero : Measure V) (hreg_P : EMixtureRegularity μ ρ P g)
    (hreg_bar : EMixtureRegularity μ ρ (eMixture μ ρ g) g) :
    ∫ m, (klDiv P (μ.tilted (g m))).toReal ∂ρ =
      (klDiv P Q_zero).toReal + dataBiasAlg P Q_zero (eMixture μ ρ g) +
        ∫ m, (klDiv (eMixture μ ρ g) (μ.tilted (g m))).toReal ∂ρ := by
  rw [eMixture_variance_identity hreg_P hreg_bar, dataBiasAlg_def]
  ring

/-- **E-mixture closure in natural parameters**: for a family of natural parameters
$m \mapsto \theta(m)$ with $\theta \in L^1(\rho)$ and log-partition $\psi(\theta(m)) \in L^1(\rho)$,
the e-mixture of $m \mapsto Q_{\theta(m)}$ equals $Q_{\bar{\theta}}$ with
$\bar{\theta} = \int \theta(m)\,d\rho(m)$. -/
theorem eMixture_expFamily_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure V} {ρ : Measure Ω}
    {F : V → EuclideanSpace ℝ ι} {θ_ens : Ω → EuclideanSpace ℝ ι}
    (hint_θ : Integrable θ_ens ρ)
    (hint_ψ : Integrable (fun m ↦ Real.log (∫ v, Real.exp ⟪θ_ens m, F v⟫ ∂μ)) ρ) :
    eMixture μ ρ (fun m ↦ expFamilyPotential F (θ_ens m)) =
      expFamilyMeasure μ F (∫ m, θ_ens m ∂ρ) := by
  rw [eMixture_def, expFamilyMeasure_def]
  have havg : avgLogDensity μ ρ (fun m ↦ expFamilyPotential F (θ_ens m)) =
      fun v ↦ expFamilyPotential F (∫ m, θ_ens m ∂ρ) v -
        ∫ m, Real.log (∫ x, Real.exp ⟪θ_ens m, F x⟫ ∂μ) ∂ρ := by
    ext v
    rw [avgLogDensity_def]
    have hinner : Integrable (fun m ↦ ⟪θ_ens m, F v⟫) ρ :=
      hint_θ.inner_const (F v)
    simp only [normalizedLogDensity_def, expFamilyPotential_def]
    rw [integral_sub hinner hint_ψ]
    congr 1
    rw [integral_congr_ae (.of_forall fun m ↦ real_inner_comm (F v) (θ_ens m)),
      integral_inner hint_θ (F v), real_inner_comm]
  rw [havg]
  have hshift : μ.tilted (fun v ↦ expFamilyPotential F (∫ m, θ_ens m ∂ρ) v -
      ∫ m, Real.log (∫ x, Real.exp ⟪θ_ens m, F x⟫ ∂μ) ∂ρ) =
      expFamilyMeasure μ F (∫ m, θ_ens m ∂ρ) := by
    ext s hs
    rw [tilted_apply' _ _ hs, expFamilyMeasure_def, tilted_apply' _ _ hs]
    congr with v
    set c := ∫ m, Real.log (∫ x, Real.exp ⟪θ_ens m, F x⟫ ∂μ) ∂ρ
    simp_rw [Real.exp_sub]
    rw [integral_div, div_div_div_cancel_right₀ (Real.exp_pos c).ne']
  exact hshift

/-- **Equivalence of algebraic and GPT data bias under e-flatness** (`\label{rem:two-forms}`):
when $A$ is e-flat, $Q_{\theta^*}$ is the m-projection of $P$ onto $A$, and $\bar{\theta} \in A$,
$\mathrm{Data\ bias}_{\mathrm{alg}} = \mathrm{Data\ bias}_{\mathrm{GPT}} \ge 0$. -/
theorem dataBiasAlg_eq_dataBiasGPT_of_isEFlat {ι : Type*} [Fintype ι] {μ P : Measure V}
    [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure P] {F : V → EuclideanSpace ℝ ι}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hA : IsEFlatExpFamily μ F A)
    (hPμ : P ≪ μ) (hllr : Integrable (llr P μ) P) (hFP : Integrable F P)
    {θ_star θ_bar : EuclideanSpace ℝ ι} (hproj : IsMProjection μ F A P θ_star)
    (hθ_bar : θ_bar ∈ A) :
    dataBiasAlg P (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ_bar) =
      dataBiasGPT (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ_bar) ∧
    0 ≤ dataBiasGPT (expFamilyMeasure μ F θ_star) (expFamilyMeasure μ F θ_bar) := by
  rw [dataBiasAlg_def, dataBiasGPT_def,
    toReal_generalized_pythagorean_theorem hA hPμ hllr hFP hproj hθ_bar]
  exact ⟨by ring, ENNReal.toReal_nonneg⟩

/-- **Three-component decomposition of generalization error** (`\label{thm:3decomp}`):
if $\{Q_{\theta(m)}\}_{m \sim \rho}$ lies in an e-flat submanifold $A$ with e-mixture parameter
$\bar{\theta} = \int \theta(m)\,d\rho(m) \in A$, and $Q^0 = Q_{\theta^*}$ is the m-projection
of $P$ onto $A$, then
$\mathbb{E}_m[D_{\mathrm{KL}}(P \Vert Q^m)] = D_{\mathrm{KL}}(P \Vert Q^0) +
D_{\mathrm{KL}}(Q^0 \Vert \bar{Q}) + \mathbb{E}_m[D_{\mathrm{KL}}(\bar{Q} \Vert Q^m)]$,
with all three components non-negative. -/
theorem three_component_decomposition {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ P : Measure V} {ρ : Measure Ω} [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] {F : V → EuclideanSpace ℝ ι}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ ι)} (hA : IsEFlatExpFamily μ F A)
    (hPμ : P ≪ μ) (hllr : Integrable (llr P μ) P) (hFP : Integrable F P)
    {θ_star : EuclideanSpace ℝ ι} (hproj : IsMProjection μ F A P θ_star)
    {θ_ens : Ω → EuclideanSpace ℝ ι} (hθ_bar : (∫ m, θ_ens m ∂ρ) ∈ A)
    (hint_θ : Integrable θ_ens ρ)
    (hint_ψ : Integrable (fun m ↦ Real.log (∫ v, Real.exp ⟪θ_ens m, F v⟫ ∂μ)) ρ)
    (hreg_P : EMixtureRegularity μ ρ P (fun m ↦ expFamilyPotential F (θ_ens m)))
    (hreg_bar : EMixtureRegularity μ ρ
      (eMixture μ ρ (fun m ↦ expFamilyPotential F (θ_ens m)))
      (fun m ↦ expFamilyPotential F (θ_ens m))) :
    let Q_zero := expFamilyMeasure μ F θ_star
    let Q_bar := expFamilyMeasure μ F (∫ m, θ_ens m ∂ρ)
    ∫ m, (klDiv P (expFamilyMeasure μ F (θ_ens m))).toReal ∂ρ =
      (klDiv P Q_zero).toReal + (klDiv Q_zero Q_bar).toReal +
        ∫ m, (klDiv Q_bar (expFamilyMeasure μ F (θ_ens m))).toReal ∂ρ ∧
    0 ≤ (klDiv P Q_zero).toReal ∧
    0 ≤ (klDiv Q_zero Q_bar).toReal ∧
    0 ≤ ∫ m, (klDiv Q_bar (expFamilyMeasure μ F (θ_ens m))).toReal ∂ρ := by
  dsimp only
  have hQ_bar_eq : eMixture μ ρ (fun m ↦ expFamilyPotential F (θ_ens m)) =
      expFamilyMeasure μ F (∫ m, θ_ens m ∂ρ) :=
    eMixture_expFamily_eq hint_θ hint_ψ
  have huncond := unconditional_algebraic_decomposition (expFamilyMeasure μ F θ_star)
    hreg_P hreg_bar
  have hbias := dataBiasAlg_eq_dataBiasGPT_of_isEFlat hA hPμ hllr hFP hproj hθ_bar
  rw [hQ_bar_eq] at huncond
  refine ⟨?_, ENNReal.toReal_nonneg, hbias.2, integral_nonneg fun _ ↦ ENNReal.toReal_nonneg⟩
  simp only [expFamilyMeasure_def] at huncond hbias ⊢
  rw [huncond, hbias.1, dataBiasGPT_def]

end ThreeComponentDecomposition

/-! ### 4. Failure of e-flatness and negative data bias for visible marginals -/

section VisibleMarginalObstruction

/-- Unnormalized visible-marginal weight of a two-visible-unit, one-hidden-unit binary
restricted Boltzmann machine with opposite couplings $(w, -w)$ on $(v_1, v_2) \in
\mathrm{Bool} \times \mathrm{Bool}$. -/
noncomputable def rbmVisibleWeight (w : ℝ) (v : Bool × Bool) : ℝ :=
  1 + Real.exp ((if v.1 then w else 0) + (if v.2 then -w else 0))

/-- Positivity of `rbmVisibleWeight`. -/
lemma rbmVisibleWeight_pos (w : ℝ) (v : Bool × Bool) : 0 < rbmVisibleWeight w v := by
  unfold rbmVisibleWeight
  positivity

/-- Partition function $Z(w) = \sum_{v \in \mathrm{Bool}^2} \mathrm{rbmVisibleWeight}(w, v)$ of the
two-visible-unit binary RBM. -/
noncomputable def rbmPartition (w : ℝ) : ℝ :=
  ∑ v : Bool × Bool, rbmVisibleWeight w v

/-- Positivity of `rbmPartition`. -/
lemma rbmPartition_pos (w : ℝ) : 0 < rbmPartition w :=
  Finset.sum_pos (fun v _ ↦ rbmVisibleWeight_pos w v) Finset.univ_nonempty

/-- Visible-marginal probability distribution $Q_V(v; w)$ on $\mathrm{Bool} \times \mathrm{Bool}$
obtained by marginalizing out the hidden binary unit. -/
noncomputable def rbmVisibleMeasure (w : ℝ) : Measure (Bool × Bool) :=
  Measure.count.withDensity fun v ↦ ENNReal.ofReal (rbmVisibleWeight w v / rbmPartition w)

/-- Every visible-marginal distribution `rbmVisibleMeasure w` is a probability measure. -/
instance instIsProbabilityMeasureRbmVisibleMeasure (w : ℝ) :
    IsProbabilityMeasure (rbmVisibleMeasure w) where
  measure_univ := by
    rw [rbmVisibleMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_count, tsum_fintype]
    have hpos : ∀ v : Bool × Bool, 0 ≤ rbmVisibleWeight w v / rbmPartition w := fun v ↦
      div_nonneg (rbmVisibleWeight_pos w v).le (rbmPartition_pos w).le
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hpos v, ← Finset.sum_div, ← rbmPartition,
      div_self (rbmPartition_pos w).ne', ENNReal.ofReal_one]

/-- Equal-weight e-mixture $\bar{Q}$ of the two RBM visible marginals at $w = 2$ and $w = -2$. -/
noncomputable def rbmCounterexampleEMixture : Measure (Bool × Bool) :=
  eMixture Measure.count ((2⁻¹ : ℝ≥0) • (Measure.count : Measure Bool))
    (fun b : Bool ↦ fun v ↦ Real.log (rbmVisibleWeight (if b then 2 else -2) v /
      rbmPartition (if b then 2 else -2)))

private lemma rbmVisibleWeight_eval (w : ℝ) :
    rbmVisibleWeight w (false, false) = 2 ∧
    rbmVisibleWeight w (true, false) = 1 + Real.exp w ∧
    rbmVisibleWeight w (false, true) = 1 + Real.exp (-w) ∧
    rbmVisibleWeight w (true, true) = 2 := by
  simp [rbmVisibleWeight]
  norm_num

private lemma rbmVisibleWeight_prod_two_neg_two (v : Bool × Bool) :
    rbmVisibleWeight 2 v * rbmVisibleWeight (-2) v =
      (match v with
       | (false, false) => 2
       | (true, false) => Real.exp 1 + Real.exp (-1)
       | (false, true) => Real.exp 1 + Real.exp (-1)
       | (true, true) => 2) ^ 2 := by
  have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3' : (Real.exp 1 * Real.exp (-1)) ^ 2 = 1 := by rw [h3, one_pow]
  rcases v with ⟨_ | _, _ | _⟩
  · dsimp only [rbmVisibleWeight]
    norm_num
  · dsimp only [rbmVisibleWeight]
    norm_num
    rw [h1, h2]
    linear_combination h3' - 2 * h3
  · dsimp only [rbmVisibleWeight]
    norm_num
    rw [h1, h2]
    linear_combination h3' - 2 * h3
  · dsimp only [rbmVisibleWeight]
    norm_num

private lemma rbmCounterexampleEMixture_apply_singleton (v : Bool × Bool) :
    rbmCounterexampleEMixture {v} =
      ENNReal.ofReal ((match v with
        | (false, false) => 2
        | (true, false) => Real.exp 1 + Real.exp (-1)
        | (false, true) => Real.exp 1 + Real.exp (-1)
        | (true, true) => 2) / (4 + 2 * (Real.exp 1 + Real.exp (-1)))) := by
  let ρ : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.count
  let g : Bool → Bool × Bool → ℝ := fun b v ↦
    Real.log (rbmVisibleWeight (if b then 2 else -2) v / rbmPartition (if b then 2 else -2))
  have hnorm : ∀ b : Bool, ∫ x, Real.exp (g b x) ∂Measure.count = 1 := fun b ↦ by
    rw [integral_count]
    have hpos : ∀ x : Bool × Bool, 0 < rbmVisibleWeight (if b then 2 else -2) x /
        rbmPartition (if b then 2 else -2) := fun x ↦
      div_pos (rbmVisibleWeight_pos _ x) (rbmPartition_pos _)
    simp_rw [g, Real.exp_log (hpos _), ← Finset.sum_div]
    exact div_self (rbmPartition_pos _).ne'
  have havg : ∀ x : Bool × Bool, avgLogDensity Measure.count ρ g x =
      Real.log ((match x with
        | (false, false) => 2
        | (true, false) => Real.exp 1 + Real.exp (-1)
        | (false, true) => Real.exp 1 + Real.exp (-1)
        | (true, true) => 2) / Real.sqrt (rbmPartition 2 * rbmPartition (-2))) := fun x ↦ by
    rw [avgLogDensity_def]
    simp only [ρ, integral_smul_nnreal_measure, integral_count, normalizedLogDensity_def, hnorm,
      Real.log_one, sub_zero, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, g]
    have hsmul : ∀ y : ℝ, (2⁻¹ : ℝ≥0) • y = 2⁻¹ * y := fun _ ↦ rfl
    rw [hsmul]
    have hp1 : 0 < rbmVisibleWeight 2 x / rbmPartition 2 :=
      div_pos (rbmVisibleWeight_pos 2 x) (rbmPartition_pos 2)
    have hp2 : 0 < rbmVisibleWeight (-2) x / rbmPartition (-2) :=
      div_pos (rbmVisibleWeight_pos (-2) x) (rbmPartition_pos (-2))
    rw [← Real.log_mul hp1.ne' hp2.ne', div_mul_div_comm,
      rbmVisibleWeight_prod_two_neg_two x,
      Real.log_div (sq_pos_of_pos (by rcases x with ⟨_ | _, _ | _⟩ <;> positivity)).ne'
        (mul_pos (rbmPartition_pos 2) (rbmPartition_pos (-2))).ne',
      Real.log_pow, Nat.cast_ofNat,
      Real.log_div (by rcases x with ⟨_ | _, _ | _⟩ <;> positivity)
        (Real.sqrt_pos.mpr (mul_pos (rbmPartition_pos 2) (rbmPartition_pos (-2)))).ne',
      Real.log_sqrt (mul_pos (rbmPartition_pos 2) (rbmPartition_pos (-2))).le]
    ring
  rw [rbmCounterexampleEMixture, eMixture_def, tilted_apply' _ _ (MeasurableSet.singleton v),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    integral_count]
  have hexp_avg : ∀ x : Bool × Bool, Real.exp (avgLogDensity Measure.count ρ g x) =
      (match x with
        | (false, false) => 2
        | (true, false) => Real.exp 1 + Real.exp (-1)
        | (false, true) => Real.exp 1 + Real.exp (-1)
        | (true, true) => 2) / Real.sqrt (rbmPartition 2 * rbmPartition (-2)) := fun x ↦ by
    rw [havg x, Real.exp_log (div_pos (by rcases x with ⟨_ | _, _ | _⟩ <;> positivity)
      (Real.sqrt_pos.mpr (mul_pos (rbmPartition_pos 2) (rbmPartition_pos (-2)))))]
  rw [hexp_avg v, Finset.sum_congr rfl fun x _ ↦ hexp_avg x, ← Finset.sum_div]
  have hsum4 : (∑ x : Bool × Bool, (match x with
      | (false, false) => (2 : ℝ)
      | (true, false) => Real.exp 1 + Real.exp (-1)
      | (false, true) => Real.exp 1 + Real.exp (-1)
      | (true, true) => 2)) = 4 + 2 * (Real.exp 1 + Real.exp (-1)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  rw [hsum4, div_div_div_cancel_right₀
    (Real.sqrt_pos.mpr (mul_pos (rbmPartition_pos 2) (rbmPartition_pos (-2)))).ne']

/-- **Failure of e-flatness for visible marginals** (`\label{prop:negative}(a)`): the e-mixture
`rbmCounterexampleEMixture` of the two RBM visible marginals at $w = 2$ and $w = -2$ does not
belong to the visible-marginal family $\{ \mathrm{rbmVisibleMeasure}(w) : w \in \mathbb{R} \}$. -/
theorem rbmVisibleMarginals_not_isEFlat :
    ∀ w : ℝ, rbmCounterexampleEMixture ≠ rbmVisibleMeasure w := by
  intro w hw
  have h10 : rbmCounterexampleEMixture {(true, false)} = rbmVisibleMeasure w {(true, false)} := by
    rw [hw]
  have h01 : rbmCounterexampleEMixture {(false, true)} = rbmVisibleMeasure w {(false, true)} := by
    rw [hw]
  have h00 : rbmCounterexampleEMixture {(false, false)} = rbmVisibleMeasure w {(false, false)} := by
    rw [hw]
  have hmeas_eq : rbmVisibleMeasure w {(true, false)} = rbmVisibleMeasure w {(false, true)} := by
    rw [← h10, ← h01, rbmCounterexampleEMixture_apply_singleton,
      rbmCounterexampleEMixture_apply_singleton]
  have hval : ∀ x : Bool × Bool, rbmVisibleMeasure w {x} =
      ENNReal.ofReal (rbmVisibleWeight w x / rbmPartition w) := fun x ↦ by
    rw [rbmVisibleMeasure, withDensity_apply _ (MeasurableSet.singleton x),
      Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]
  rw [hval, hval, ENNReal.ofReal_eq_ofReal_iff
    (div_nonneg (rbmVisibleWeight_pos w _).le (rbmPartition_pos w).le)
    (div_nonneg (rbmVisibleWeight_pos w _).le (rbmPartition_pos w).le)] at hmeas_eq
  have hw_symm : rbmVisibleWeight w (true, false) = rbmVisibleWeight w (false, true) :=
    (div_left_inj₀ (rbmPartition_pos w).ne').mp hmeas_eq
  rcases rbmVisibleWeight_eval w with ⟨h00_w, h10_w, h01_w, _⟩
  rw [h10_w, h01_w, add_right_inj, Real.exp_eq_exp] at hw_symm
  have hw0 : w = 0 := by linarith
  subst hw0
  rw [rbmCounterexampleEMixture_apply_singleton, hval,
    ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (div_nonneg (rbmVisibleWeight_pos 0 _).le (rbmPartition_pos 0).le)] at h00 h10
  have h00_eq_10 : rbmVisibleWeight 0 (false, false) = rbmVisibleWeight 0 (true, false) := by
    simp [rbmVisibleWeight]
  have hbar_00_eq_10 :
      (2 : ℝ) / (4 + 2 * (Real.exp 1 + Real.exp (-1))) =
        (Real.exp 1 + Real.exp (-1)) / (4 + 2 * (Real.exp 1 + Real.exp (-1))) := by
    rw [h00, h10, h00_eq_10]
  have hdenom_pos : 0 < 4 + 2 * (Real.exp 1 + Real.exp (-1)) := by positivity
  have h2_eq : (2 : ℝ) = Real.exp 1 + Real.exp (-1) :=
    (div_left_inj₀ hdenom_pos.ne').mp hbar_00_eq_10
  have hexp_sq : (Real.exp 1 - 1) ^ 2 = 0 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp 1 - 1) ^ 2
        = Real.exp 1 * (Real.exp 1 + Real.exp (-1) - 2) - (Real.exp 1 * Real.exp (-1) - 1) := by
            ring
      _ = Real.exp 1 * (2 - 2) - (1 - 1) := by rw [← h2_eq, hprod]
      _ = 0 := by ring
  have hexp1 : Real.exp 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hexp_sq)
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- **Negative algebraic data bias under non-e-flatness** (`\label{prop:negative}(b)`): taking the
target distribution $P$ to be the non-realizable e-mixture `rbmCounterexampleEMixture`, the
algebraic data bias $\mathrm{Data\ bias}_{\mathrm{alg}} = D_{\mathrm{KL}}(P \Vert \bar{Q}) -
D_{\mathrm{KL}}(P \Vert Q^0)$ is strictly negative for every candidate $Q^0 =
\mathrm{rbmVisibleMeasure}(w)$ in the visible-marginal family. -/
theorem exists_neg_dataBiasAlg_rbmVisible :
    ∃ (P : Measure (Bool × Bool)), IsProbabilityMeasure P ∧
      ∀ w : ℝ, dataBiasAlg P (rbmVisibleMeasure w) rbmCounterexampleEMixture < 0 := by
  have hbar_prob : IsProbabilityMeasure rbmCounterexampleEMixture := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set (Bool × Bool)) =
        {(false, false)} ∪ ({(true, false)} ∪ ({(false, true)} ∪ {(true, true)})) := by
      ext ⟨_ | _, _ | _⟩ <;> simp
    rw [huniv, measure_union (by simp) (by measurability),
      measure_union (by simp) (by measurability),
      measure_union (by simp) (by measurability),
      rbmCounterexampleEMixture_apply_singleton, rbmCounterexampleEMixture_apply_singleton,
      rbmCounterexampleEMixture_apply_singleton, rbmCounterexampleEMixture_apply_singleton]
    have hpos : 0 < 4 + 2 * (Real.exp 1 + Real.exp (-1)) := by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : 2 / (4 + 2 * (Real.exp 1 + Real.exp (-1))) +
        ((Real.exp 1 + Real.exp (-1)) / (4 + 2 * (Real.exp 1 + Real.exp (-1))) +
        ((Real.exp 1 + Real.exp (-1)) / (4 + 2 * (Real.exp 1 + Real.exp (-1))) +
        2 / (4 + 2 * (Real.exp 1 + Real.exp (-1))))) = 1 := by
      field_simp [hpos.ne']
      ring
    rw [hsum, ENNReal.ofReal_one]
  refine ⟨rbmCounterexampleEMixture, hbar_prob, fun w ↦ ?_⟩
  rw [dataBiasAlg_def, klDiv_self, ENNReal.toReal_zero, zero_sub, neg_lt_zero]
  have hne_zero : klDiv rbmCounterexampleEMixture (rbmVisibleMeasure w) ≠ 0 := by
    rw [ne_eq, klDiv_eq_zero_iff]
    exact rbmVisibleMarginals_not_isEFlat w
  have hne_top : klDiv rbmCounterexampleEMixture (rbmVisibleMeasure w) ≠ ∞ := by
    have hac : rbmCounterexampleEMixture ≪ rbmVisibleMeasure w := by
      intro s hs
      have hs_empty : s = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hle : rbmVisibleMeasure w {x} ≤ rbmVisibleMeasure w s :=
          measure_mono (Set.singleton_subset_iff.mpr hx)
        rw [hs, nonpos_iff_eq_zero, rbmVisibleMeasure,
          withDensity_apply _ (MeasurableSet.singleton x),
          Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
          ENNReal.ofReal_eq_zero] at hle
        exact not_le_of_gt (div_pos (rbmVisibleWeight_pos w x) (rbmPartition_pos w)) hle
      simp [hs_empty]
    exact klDiv_ne_top hac (Integrable.of_finite)
  exact ENNReal.toReal_pos hne_zero hne_top

end VisibleMarginalObstruction

/-! ### 5. Cross-entropy decomposition -/

section CrossEntropyDecomposition

variable {V : Type*} [MeasurableSpace V]

/-- Differential or discrete entropy $H(P) = -\int \log(dP/d\mu)\,dP$ relative to reference
measure $\mu$. -/
noncomputable def shannonDiffEntropy (μ P : Measure V) : ℝ :=
  -∫ v, Real.log ((P.rnDeriv μ v).toReal) ∂P

/-- Cross-entropy $H(P; Q) = -\int \log(dQ/d\mu)\,dP$ of $Q$ relative to $P$ with respect to
reference measure $\mu$. -/
noncomputable def crossEntropy (μ P Q : Measure V) : ℝ :=
  -∫ v, Real.log ((Q.rnDeriv μ v).toReal) ∂P

/-- **Gibbs cross-entropy identity** (`\label{eq:gibbs}`):
$D_{\mathrm{KL}}(P \Vert Q) = H(P; Q) - H(P)$. -/
theorem toReal_klDiv_eq_crossEntropy_sub_entropy {μ P Q : Measure V} [SigmaFinite μ]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) (hPQ : P ≪ Q)
    (hint_P : Integrable (fun v ↦ Real.log ((P.rnDeriv μ v).toReal)) P)
    (hint_Q : Integrable (fun v ↦ Real.log ((Q.rnDeriv μ v).toReal)) P) :
    (klDiv P Q).toReal = crossEntropy μ P Q - shannonDiffEntropy μ P := by
  have hllr_ae : llr P Q =ᵐ[P]
      fun v ↦ Real.log ((P.rnDeriv μ v).toReal) - Real.log ((Q.rnDeriv μ v).toReal) := by
    have hmul := hPμ.ae_le (Measure.rnDeriv_mul_rnDeriv (μ := P) (ν := Q) (κ := μ) hPQ)
    filter_upwards [hmul, Measure.rnDeriv_pos hPQ, Measure.rnDeriv_pos hPμ,
      hPμ.ae_le (Measure.rnDeriv_lt_top P μ),
      hPQ.ae_le (hQμ.ae_le (Measure.rnDeriv_lt_top Q μ))] with v hv hPQ_pos hP_pos hP_top hQ_top
    have hP_ne : (P.rnDeriv μ v).toReal ≠ 0 :=
      (ENNReal.toReal_pos hP_pos.ne' hP_top.ne).ne'
    have hQ_ne : (Q.rnDeriv μ v).toReal ≠ 0 :=
      (ENNReal.toReal_pos (fun h0 ↦ by
        rw [Pi.mul_apply, h0, mul_zero] at hv
        exact hP_pos.ne hv) hQ_top.ne).ne'
    have hPQ_ne : (P.rnDeriv Q v).toReal ≠ 0 :=
      (ENNReal.toReal_pos hPQ_pos.ne' (by
        intro htop
        have : P.rnDeriv μ v = ∞ := by
          rw [← hv, Pi.mul_apply, htop, ENNReal.top_mul (by
            intro hQ0
            rw [Pi.mul_apply, hQ0, mul_zero] at hv
            exact hP_pos.ne hv)]
        exact hP_top.ne this)).ne'
    rw [llr_def, ← hv, Pi.mul_apply, ENNReal.toReal_mul, Real.log_mul hPQ_ne hQ_ne]
    ring
  have hint_llr : Integrable (llr P Q) P :=
    (integrable_congr hllr_ae).mpr (hint_P.sub hint_Q)
  rw [toReal_klDiv hPQ hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_ae, integral_sub hint_P hint_Q, crossEntropy, shannonDiffEntropy]
  ring

/-- **Cross-entropy three-component decomposition** (`\label{eq:cross-entropy-decomp}`):
$\langle H(P; Q^m) \rangle_m = H(P; Q^0) + \mathrm{Data\ bias}_{\mathrm{alg}} +
\mathrm{Variance}$. -/
theorem crossEntropy_three_component_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {μ P Q_zero : Measure V} {ρ : Measure Ω}
    [SigmaFinite μ] [NeZero μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q_zero]
    {g : Ω → V → ℝ} (hreg_P : EMixtureRegularity μ ρ P g)
    (hreg_bar : EMixtureRegularity μ ρ (eMixture μ ρ g) g)
    (hPμ : P ≪ μ) (hQ₀μ : Q_zero ≪ μ) (hPQ₀ : P ≪ Q_zero)
    (hint_P : Integrable (fun v ↦ Real.log ((P.rnDeriv μ v).toReal)) P)
    (hint_Q₀ : Integrable (fun v ↦ Real.log ((Q_zero.rnDeriv μ v).toReal)) P)
    (hint_Qm : ∀ m, Integrable (fun v ↦ Real.log (((μ.tilted (g m)).rnDeriv μ v).toReal)) P) :
    ∫ m, crossEntropy μ P (μ.tilted (g m)) ∂ρ =
      crossEntropy μ P Q_zero + dataBiasAlg P Q_zero (eMixture μ ρ g) +
        ∫ m, (klDiv (eMixture μ ρ g) (μ.tilted (g m))).toReal ∂ρ := by
  have hmem : ∀ m, (klDiv P (μ.tilted (g m))).toReal =
      crossEntropy μ P (μ.tilted (g m)) - shannonDiffEntropy μ P := fun m ↦ by
    have hm_prob : IsProbabilityMeasure (μ.tilted (g m)) :=
      isProbabilityMeasure_tilted (hreg_P.integrable_exp_member m)
    exact toReal_klDiv_eq_crossEntropy_sub_entropy hPμ (tilted_absolutelyContinuous μ _)
      (hPμ.trans (absolutelyContinuous_tilted (hreg_P.integrable_exp_member m)))
      hint_P (hint_Qm m)
  have h0 := toReal_klDiv_eq_crossEntropy_sub_entropy hPμ hQ₀μ hPQ₀ hint_P hint_Q₀
  have hdecomp := unconditional_algebraic_decomposition Q_zero hreg_P hreg_bar
  have hint_ce : Integrable (fun m ↦ crossEntropy μ P (μ.tilted (g m))) ρ := by
    have hint_kl : Integrable (fun m ↦ (klDiv P (μ.tilted (g m))).toReal) ρ := by
      have hkl_eq : (fun m ↦ (klDiv P (μ.tilted (g m))).toReal) =
          fun m ↦ ∫ v, llr P μ v ∂P - ∫ v, normalizedLogDensity μ g m v ∂P := by
        ext m
        have hm_prob : IsProbabilityMeasure (μ.tilted (g m)) :=
          isProbabilityMeasure_tilted (hreg_P.integrable_exp_member m)
        have hm_ac : P ≪ μ.tilted (g m) :=
          hPμ.trans (absolutelyContinuous_tilted (hreg_P.integrable_exp_member m))
        have hm_llr : Integrable (llr P (μ.tilted (g m))) P :=
          integrable_llr_tilted_right hPμ (hreg_P.integrable_member_target m)
            hreg_P.integrable_llr_base (hreg_P.integrable_exp_member m)
        rw [toReal_klDiv hm_ac hm_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
          integral_llr_tilted_right hPμ (hreg_P.integrable_member_target m)
            (hreg_P.integrable_exp_member m) hreg_P.integrable_llr_base]
        simp only [normalizedLogDensity_def,
          integral_sub (hreg_P.integrable_member_target m) (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      rw [hkl_eq]
      exact (integrable_const _).sub hreg_P.integrable_prod_target.integral_prod_left
    have heq : (fun m ↦ crossEntropy μ P (μ.tilted (g m))) =
        fun m ↦ (klDiv P (μ.tilted (g m))).toReal + shannonDiffEntropy μ P := by
      ext m
      rw [hmem m]
      ring
    rw [heq]
    exact hint_kl.add (integrable_const _)
  simp_rw [hmem] at hdecomp
  rw [integral_sub hint_ce (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, h0] at hdecomp
  linarith

end CrossEntropyDecomposition

end Papers.arxiv_2604_12340
