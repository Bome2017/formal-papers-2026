module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2601_21931.Defs

import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multiinformation, Gaussian Relative Entropy, and Basic Properties of $m^{\mathrm{HR}}$

This module formalizes Section 3.1 and the opening of Section 3.2 of
Devriendt, Echave-Sustaeta Rodríguez, and Röttger, *Extremal conditional independence for
Hüsler–Reiss distributions via modular functions* (`arXiv:2601.21931v1`):

1. **Relative entropy density formula (Definition 2)**:
   connects canonical `InformationTheory.klDiv` on measures with probability densities $p, q$ to
   the integral $\int p(x)\log(p(x)/q(x))\,dx$ (`klDiv_withDensity_eq_integral_log_ratio`,
   `klDiv_eq_integral_density_log_ratio`).
2. **Multiinformation and conditional independence (Definition 3 & Theorem 3.1)**:
   defines `marginalMeasure`, `prodMarginalMeasure`, `multiinformation`, and
   `multiinformationReal`, establishes the disjoint-union decomposition
   $m_P(U \cup V) = m_P(U) + m_P(V) + I(X_U; X_V)$ and the exact identity
   $m_P(ABC) + m_P(C) = m_P(AC) + m_P(BC) + I(X_A; X_B \mid X_C)$, and deduces supermodularity
   and the modularity characterization of conditional independence and marginal independence.
3. **Gaussian multiinformation and Fischer's inequality (Example 2)**:
   proves $m_P(I) = -\frac{1}{2}\log\det(R_{I,I})$ for a nondegenerate multivariate Gaussian with
   correlation matrix $R$, derives the Gaussian conditional independence modularity criterion, and
   proves Fischer's determinant inequality with exact equality characterization for positive
   definite matrices (`posDef_det_submatrix_le_mul`, `posDef_det_submatrix_eq_mul_iff`,
   `gaussian_logDet_supermodular`).
4. **The Hüsler–Reiss set function $m^{\mathrm{HR}}$ (Definition 4, Proposition 3.2,
   Remark 3.3, Lemma 3.4(i))**:
   defines `mHR` via the signed Cayley–Menger determinant, proves
   $m^{\mathrm{HR}}(I) = -\frac{1}{2}\log(-\det \mathrm{CM}(\Gamma_{I,I})) =
   -\frac{1}{2}\log\det \Sigma^{(k)}$, verifies Proposition 3.2(i)–(iii)
   ($m^{\mathrm{HR}}(\{i\}) = 0$, $m^{\mathrm{HR}}(\{i,j\}) = -\frac{1}{2}\log \Gamma_{ij}$,
   $m^{\mathrm{HR}}(I) - m^{\mathrm{HR}}(I \setminus \{i\}) = \frac{1}{2}\log \Theta(I)_{ii}$),
   and establishes Remark 3.3 ($\Gamma_{ij} = \exp(-2 m^{\mathrm{HR}}(\{i,j\}))$ and injectivity
   of $\Gamma \mapsto m^{\mathrm{HR}}$).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_21931

/-! ### 1. Relative entropy density integral formula (Definition 2) -/

/-- **Definition 2 (Relative entropy with densities, `arxiv_v1.tex:316-321`)**: for probability
measures $P = p\,\mu$ and $Q = q\,\mu$ with $P \ll Q$ on a $\sigma$-finite measure space
$(\alpha, \mu)$, the canonical relative entropy `InformationTheory.klDiv P Q` has real value
$\int_\alpha p(x) \log(p(x)/q(x))\,d\mu(x)$. -/
theorem klDiv_withDensity_eq_integral_log_ratio {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p x))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (q x))]
    (hac : μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) ≪
      μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) :
    (InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal =
      ∫ x, p x * Real.log (p x / q x) ∂μ := by
  set P : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  set Q : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hQ_zero : Q {x | q x ≤ 0} = 0 := by
    rw [withDensity_apply _ (measurableSet_le hq_meas measurable_const)]
    refine (setLIntegral_eq_zero_iff (measurableSet_le hq_meas measurable_const)
      hq_meas.ennreal_ofReal).mpr ?_
    filter_upwards with x hx
    exact ENNReal.ofReal_of_nonpos hx
  have hP_q_pos : ∀ᵐ x ∂P, 0 < q x := by
    have hP_zero : P {x | q x ≤ 0} = 0 := hac hQ_zero
    rw [ae_iff]
    convert hP_zero using 2
    ext x
    simp [not_lt]
  have hp_zero_of_q_le : ∀ᵐ x ∂μ, q x ≤ 0 → p x = 0 := by
    have hP_zero : P {x | q x ≤ 0} = 0 := hac hQ_zero
    rw [withDensity_apply _ (measurableSet_le hq_meas measurable_const)] at hP_zero
    have h0 := (setLIntegral_eq_zero_iff (measurableSet_le hq_meas measurable_const)
      hp_meas.ennreal_ofReal).mp hP_zero
    filter_upwards [h0, hp_nn] with x hx hpx hqx
    have hof : ENNReal.ofReal (p x) = 0 := hx hqx
    have hle : p x ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
    linarith
  have hP_eq : P = Q.withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
    have hdiv_meas : Measurable fun x ↦ ENNReal.ofReal (p x / q x) :=
      (hp_meas.div hq_meas).ennreal_ofReal
    change μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)).withDensity
        (fun x ↦ ENNReal.ofReal (p x / q x))
    rw [← MeasureTheory.withDensity_mul μ hq_meas.ennreal_ofReal hdiv_meas]
    refine withDensity_congr_ae ?_
    filter_upwards [hp_nn, hq_nn, hp_zero_of_q_le] with x hpx hqx hzero
    simp only [Pi.mul_apply]
    by_cases hq0 : q x = 0
    · have hp0 : p x = 0 := hzero hq0.le
      simp [hp0, hq0]
    · have hqpos : 0 < q x := lt_of_le_of_ne hqx (Ne.symm hq0)
      rw [← ENNReal.ofReal_mul hqx, mul_div_cancel₀ _ hqpos.ne']
  have hrn_Q : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (p x / q x) := by
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity Q (hp_meas.div hq_meas).ennreal_ofReal
  have hrn_P : P.rnDeriv Q =ᵐ[P] fun x ↦ ENNReal.ofReal (p x / q x) :=
    hac.ae_le hrn_Q
  have hp_nn_P : ∀ᵐ x ∂P, 0 ≤ p x :=
    (withDensity_absolutelyContinuous μ _).ae_le hp_nn
  have hllr : MeasureTheory.llr P Q =ᵐ[P] fun x ↦ Real.log (p x / q x) := by
    filter_upwards [hrn_P, hp_nn_P, hP_q_pos] with x hrx hpx hqx
    simp only [MeasureTheory.llr, hrx]
    rw [ENNReal.toReal_ofReal (div_nonneg hpx hqx.le)]
  have hmass : P Set.univ = Q Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac hmass, integral_congr_ae hllr]
  change ∫ x, Real.log (p x / q x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp_nn] with x hpx
  simp [ENNReal.toReal_ofReal hpx]

/-- Specialization of `klDiv_withDensity_eq_integral_log_ratio` to Lebesgue measure `volume` on
`ι → ℝ` (`arxiv_v1.tex:319`). -/
theorem klDiv_eq_integral_density_log_ratio {ι : Type*} [Fintype ι] {p q : (ι → ℝ) → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), 0 ≤ p x)
    (hq_nn : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), 0 ≤ q x)
    [IsProbabilityMeasure ((volume : Measure (ι → ℝ)).withDensity fun x ↦ ENNReal.ofReal (p x))]
    [IsProbabilityMeasure ((volume : Measure (ι → ℝ)).withDensity fun x ↦ ENNReal.ofReal (q x))]
    (hac : (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)) ≪
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (q x))) :
    (InformationTheory.klDiv
        ((volume : Measure (ι → ℝ)).withDensity fun x ↦ ENNReal.ofReal (p x))
        ((volume : Measure (ι → ℝ)).withDensity fun x ↦ ENNReal.ofReal (q x))).toReal =
      ∫ x, p x * Real.log (p x / q x) :=
  klDiv_withDensity_eq_integral_log_ratio hp_meas hq_meas hp_nn hq_nn hac

/-! ### 2. Multiinformation and Theorem 3.1 (Studený Corollary 2.2) -/

/-- Measurability of the coordinate restriction $x \mapsto x_I$. -/
theorem measurable_coordProj {ι : Type*} (I : Finset ι) :
    Measurable fun (x : ι → ℝ) (i : I) ↦ x i.1 :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- The $I$-marginal distribution $P_I$ of a measure $P$ on $\mathbb{R}^\iota$
(`arxiv_v1.tex:322`). -/
def marginalMeasure {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) : Measure (I → ℝ) :=
  P.map (fun x (i : I) ↦ x i.1)

theorem marginalMeasure_def {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    marginalMeasure P I = P.map (fun x (i : I) ↦ x i.1) := by rfl

instance instIsProbabilityMeasureMarginalMeasure {ι : Type*} (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (I : Finset ι) :
    IsProbabilityMeasure (marginalMeasure P I) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_coordProj I).aemeasurable).mpr inferInstance

/-- The product of one-dimensional marginals $\prod_{i \in I} P_i$ (`arxiv_v1.tex:327`). -/
def prodMarginalMeasure {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) : Measure (I → ℝ) :=
  Measure.pi (fun i : I ↦ P.map (fun x ↦ x i.1))

theorem prodMarginalMeasure_def {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    prodMarginalMeasure P I = Measure.pi (fun i : I ↦ P.map (fun x ↦ x i.1)) := by rfl

instance instIsProbabilityMeasureProdMarginalMeasure {ι : Type*} (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (I : Finset ι) :
    IsProbabilityMeasure (prodMarginalMeasure P I) := by
  have : ∀ i : I, IsProbabilityMeasure (P.map fun x : ι → ℝ ↦ x i.1) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  rw [prodMarginalMeasure_def]
  infer_instance

/-- **Definition 3 (Multiinformation, `arxiv_v1.tex:324-329`)**:
the extended-nonnegative multiinformation $m_P(I) := H(P_I \mid \prod_{i \in I} P_i)$. -/
def multiinformation {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) : ℝ≥0∞ :=
  InformationTheory.klDiv (marginalMeasure P I) (prodMarginalMeasure P I)

theorem multiinformation_def {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    multiinformation P I =
      InformationTheory.klDiv (marginalMeasure P I) (prodMarginalMeasure P I) := by rfl

/-- Real-valued multiinformation $m_P(I) \in \mathbb{R}_{\ge 0}$. -/
def multiinformationReal {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) : ℝ :=
  (multiinformation P I).toReal

theorem multiinformationReal_def {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    multiinformationReal P I = (multiinformation P I).toReal := by rfl

theorem multiinformationReal_nonneg {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    0 ≤ multiinformationReal P I :=
  ENNReal.toReal_nonneg

/-- `multiinformation P I` agrees with the canonical `InformationTheory.multiInfo` of the
$I$-marginal law `marginalMeasure P I`. -/
theorem multiinformation_eq_multiInfo {ι : Type*} (P : Measure (ι → ℝ)) (I : Finset ι) :
    multiinformation P I = InformationTheory.multiInfo (marginalMeasure P I) := by
  rw [multiinformation_def, InformationTheory.multiInfo_def, prodMarginalMeasure_def]
  congr 1
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [marginalMeasure_def, Measure.map_map (measurable_pi_apply i) (measurable_coordProj I)]
  rfl

@[simp]
theorem multiinformation_empty {ι : Type*} (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    multiinformation P ∅ = 0 := by
  rw [multiinformation_def]
  have hEq : marginalMeasure P ∅ = prodMarginalMeasure P ∅ := by
    have h1 : ∀ s : Set ((∅ : Finset ι) → ℝ), s = ∅ ∨ s = Set.univ := by
      intro s
      by_cases hne : s.Nonempty
      · right
        ext f
        obtain ⟨g, hg⟩ := hne
        have hfg : f = g := Subsingleton.elim f g
        simp [hfg, hg]
      · left; exact Set.not_nonempty_iff_eq_empty.mp hne
    ext s _
    rcases h1 s with rfl | rfl <;> simp
  rw [hEq, InformationTheory.klDiv_self]

@[simp]
theorem multiinformationReal_empty {ι : Type*} (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    multiinformationReal P ∅ = 0 := by
  rw [multiinformationReal_def, multiinformation_empty, ENNReal.toReal_zero]

@[simp]
theorem multiinformation_singleton {ι : Type*} (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (i : ι) :
    multiinformation P {i} = 0 := by
  rw [multiinformation_def]
  let e : (({i} : Finset ι) → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : ({i} : Finset ι) ↦ ℝ)
  have h1 : (marginalMeasure P {i}).map e = P.map (fun x ↦ x i) := by
    rw [marginalMeasure_def, Measure.map_map e.measurable (measurable_coordProj {i})]
    rfl
  have h2 : (prodMarginalMeasure P {i}).map e = P.map (fun x ↦ x i) := by
    have : ∀ j : ({i} : Finset ι), IsProbabilityMeasure (P.map fun x : ι → ℝ ↦ x j.1) :=
      fun j ↦ (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply j.1).aemeasurable).mpr inferInstance
    have hmp := MeasureTheory.measurePreserving_piUnique
      (fun j : ({i} : Finset ι) ↦ P.map fun x : ι → ℝ ↦ x j.1)
    exact hmp.map_eq
  have hEq : marginalMeasure P {i} = prodMarginalMeasure P {i} := by
    rw [← e.map_symm_map (μ := marginalMeasure P {i}),
      ← e.map_symm_map (μ := prodMarginalMeasure P {i}), h1, h2]
  rw [hEq, InformationTheory.klDiv_self]

@[simp]
theorem multiinformationReal_singleton {ι : Type*} (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (i : ι) :
    multiinformationReal P {i} = 0 := by
  rw [multiinformationReal_def, multiinformation_singleton, ENNReal.toReal_zero]

private lemma klDiv_map_measurableEquiv_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfoRV_comp_equiv_right {Ω α β β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (e : β ≃ᵐ β') :
    InformationTheory.mutualInfoRV X (e ∘ Y) P = InformationTheory.mutualInfoRV X Y P := by
  let eProd : α × β ≃ᵐ α × β' := (MeasurableEquiv.refl α).prodCongr e
  have hjoint : P.map (fun ω ↦ (X ω, (e ∘ Y) ω)) = (P.map fun ω ↦ (X ω, Y ω)).map eProd := by
    rw [Measure.map_map eProd.measurable (hX.prodMk hY)]
    rfl
  have hprod : ((P.map fun ω ↦ (X ω, (e ∘ Y) ω)).fst).prod
        ((P.map fun ω ↦ (X ω, (e ∘ Y) ω)).snd) =
      (((P.map fun ω ↦ (X ω, Y ω)).fst).prod ((P.map fun ω ↦ (X ω, Y ω)).snd)).map eProd := by
    rw [Measure.fst_map_prodMk hX (e.measurable.comp hY),
      Measure.snd_map_prodMk hX (e.measurable.comp hY),
      Measure.fst_map_prodMk hX hY, Measure.snd_map_prodMk hX hY,
      ← Measure.map_map e.measurable hY]
    have hmap := Measure.map_prod_map (P.map X) (P.map Y)
      (f := id) (g := e) measurable_id e.measurable
    have he : (⇑eProd : α × β → α × β') = Prod.map id e := by ext ⟨a, b⟩ <;> rfl
    rw [Measure.map_id] at hmap
    rw [he]
    exact hmap
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
  rw [hprod, hjoint]
  exact klDiv_map_measurableEquiv_eq _ _ eProd

/-- Measurable equivalence splitting coordinates on a disjoint union `U ∪ V` into pairs of
coordinates on `U` and `V`. -/
private def piUnionEquivProd {ι : Type*} [DecidableEq ι] {U V : Finset ι} (hUV : Disjoint U V) :
    (↥(U ∪ V) → ℝ) ≃ᵐ ((U → ℝ) × (V → ℝ)) :=
  (MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ ℝ) hUV).symm

/-- **Disjoint-union decomposition of multiinformation**: for any probability measure $P$ on
$\mathbb{R}^\iota$ and disjoint finite subsets $U, V \subseteq \iota$,
$$m_P(U \cup V) = m_P(U) + m_P(V) + I(X_U; X_V).$$ -/
theorem multiinformation_union_eq_add_mutualInfoRV {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {U V : Finset ι} (hUV : Disjoint U V) :
    multiinformation P (U ∪ V) =
      multiinformation P U + multiinformation P V +
        InformationTheory.mutualInfoRV (fun x (u : U) ↦ x u.1) (fun x (v : V) ↦ x v.1) P := by
  let e := piUnionEquivProd hUV
  have h1 : (marginalMeasure P (U ∪ V)).map e =
      P.map (fun x ↦ (fun u : U ↦ x u.1, fun v : V ↦ x v.1)) := by
    rw [marginalMeasure_def, Measure.map_map e.measurable (measurable_coordProj (U ∪ V))]
    rfl
  have h2 : (prodMarginalMeasure P (U ∪ V)).map e =
      (prodMarginalMeasure P U).prod (prodMarginalMeasure P V) := by
    have : ∀ i : ι, IsProbabilityMeasure (P.map fun x : ι → ℝ ↦ x i) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have hmp := MeasureTheory.measurePreserving_piFinsetUnion hUV
      (fun i : ι ↦ P.map fun x : ι → ℝ ↦ x i)
    exact (hmp.symm (MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ ℝ) hUV)).map_eq
  rw [multiinformation_def, ← klDiv_map_measurableEquiv_eq _ _ e, h1, h2]
  have hρ := InformationTheory.klDiv_prod_eq_mutualInfo_add
    (P.map fun x ↦ (fun u : U ↦ x u.1, fun v : V ↦ x v.1))
    (prodMarginalMeasure P U) (prodMarginalMeasure P V)
  rw [hρ, Measure.fst_map_prodMk (measurable_coordProj U) (measurable_coordProj V),
    Measure.snd_map_prodMk (measurable_coordProj U) (measurable_coordProj V)]
  rw [← InformationTheory.mutualInfoRV_def, ← marginalMeasure_def, ← marginalMeasure_def,
    ← multiinformation_def, ← multiinformation_def]
  abel

/-- Multiinformation is monotone with respect to subset inclusion: $I \subseteq J \implies
m_P(I) \le m_P(J)$. -/
theorem multiinformation_mono {ι : Type*} (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {I J : Finset ι} (hIJ : I ⊆ J) :
    multiinformation P I ≤ multiinformation P J := by
  classical
  have hunion : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset hIJ
  have hdisj : Disjoint I (J \ I) := Finset.disjoint_sdiff
  rw [← hunion, multiinformation_union_eq_add_mutualInfoRV P hdisj, add_assoc]
  exact le_self_add

theorem multiinformation_ne_top_of_subset {ι : Type*} (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {I J : Finset ι} (hIJ : I ⊆ J)
    (hfin : multiinformation P J ≠ ∞) :
    multiinformation P I ≠ ∞ :=
  ne_top_of_le_ne_top hfin (multiinformation_mono P hIJ)

/-- **Exact conditional mutual information identity for multiinformation**: for any probability
measure $P$ on $\mathbb{R}^\iota$ and pairwise disjoint finite subsets $A, B, C \subseteq \iota$,
$$m_P(A \cup B \cup C) + m_P(C) = m_P(A \cup C) + m_P(B \cup C) + I(X_A; X_B \mid X_C).$$ -/
theorem multiinformation_union_add_eq_add_condMutualInfoRV {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    multiinformation P (A ∪ B ∪ C) + multiinformation P C =
      multiinformation P (A ∪ C) + multiinformation P (B ∪ C) +
        InformationTheory.condMutualInfoRV
          (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P := by
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have h1 := multiinformation_union_eq_add_mutualInfoRV P hA_BC
  rw [← Finset.union_assoc] at h1
  have h2 := multiinformation_union_eq_add_mutualInfoRV P hAC
  let eCB : (↥(B ∪ C) → ℝ) ≃ᵐ ((C → ℝ) × (B → ℝ)) :=
    (piUnionEquivProd hBC).trans MeasurableEquiv.prodComm
  have hcomp : eCB ∘ (fun (x : ι → ℝ) (i : ↥(B ∪ C)) ↦ x i.1) =
      fun x ↦ (fun c : C ↦ x c.1, fun b : B ↦ x b.1) := by
    ext x <;> rfl
  have hI : InformationTheory.mutualInfoRV (fun x (a : A) ↦ x a.1)
        (fun x (i : ↥(B ∪ C)) ↦ x i.1) P =
      InformationTheory.mutualInfoRV (fun x (a : A) ↦ x a.1) (fun x (c : C) ↦ x c.1) P +
        InformationTheory.condMutualInfoRV
          (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P := by
    rw [← mutualInfoRV_comp_equiv_right (measurable_coordProj A) (measurable_coordProj (B ∪ C)) eCB,
      hcomp]
    exact InformationTheory.mutualInfoRV_prod_right_eq_add_condMutualInfoRV
      (measurable_coordProj A).aemeasurable (measurable_coordProj B).aemeasurable
      (measurable_coordProj C).aemeasurable
  rw [h1, hI, h2]
  abel

/-- **Theorem 3.1 (Supermodularity of multiinformation in $\mathbb{R}_{\ge 0}^\infty$,
`arxiv_v1.tex:332-336`)**: for pairwise disjoint $A, B, C$,
$m_P(A \cup C) + m_P(B \cup C) \le m_P(A \cup B \cup C) + m_P(C)$. -/
theorem multiinformation_supermodular {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    multiinformation P (A ∪ C) + multiinformation P (B ∪ C) ≤
      multiinformation P (A ∪ B ∪ C) + multiinformation P C := by
  rw [multiinformation_union_add_eq_add_condMutualInfoRV P hAB hAC hBC]
  exact le_self_add

/-- Exact real-valued supermodularity gap: when $m_P(A \cup B \cup C) < \infty$,
$m_P(ABC) + m_P(C) - m_P(AC) - m_P(BC) = I(X_A; X_B \mid X_C)$. -/
theorem multiinformationReal_supermodularity_gap {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hfin : multiinformation P (A ∪ B ∪ C) ≠ ∞) :
    multiinformationReal P (A ∪ B ∪ C) + multiinformationReal P C -
        multiinformationReal P (A ∪ C) - multiinformationReal P (B ∪ C) =
      (InformationTheory.condMutualInfoRV
        (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P).toReal := by
  have hC : multiinformation P C ≠ ∞ :=
    multiinformation_ne_top_of_subset P (Finset.subset_union_right) hfin
  have hAC_sub : A ∪ C ⊆ A ∪ B ∪ C :=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hBC_sub : B ∪ C ⊆ A ∪ B ∪ C :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hAC_fin : multiinformation P (A ∪ C) ≠ ∞ :=
    multiinformation_ne_top_of_subset P hAC_sub hfin
  have hBC_fin : multiinformation P (B ∪ C) ≠ ∞ :=
    multiinformation_ne_top_of_subset P hBC_sub hfin
  have hid := multiinformation_union_add_eq_add_condMutualInfoRV P hAB hAC hBC
  have hsum_fin : multiinformation P (A ∪ B ∪ C) + multiinformation P C ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin, hC⟩
  have hcmi_fin : InformationTheory.condMutualInfoRV
      (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hid
    exact hsum_fin hid
  have hreal := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_add hfin hC,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hAC_fin, hBC_fin⟩) hcmi_fin,
    ENNReal.toReal_add hAC_fin hBC_fin] at hreal
  simp only [multiinformationReal_def]
  linarith

/-- **Theorem 3.1 (Supermodularity in $\mathbb{R}$,
`arxiv_v1.tex:332-336`)**: for a probability measure $P$ with finite multiinformation on
$A \cup B \cup C$, $m_P(AC) + m_P(BC) \le m_P(ABC) + m_P(C)$. -/
theorem multiinformationReal_supermodular {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hfin : multiinformation P (A ∪ B ∪ C) ≠ ∞) :
    multiinformationReal P (A ∪ C) + multiinformationReal P (B ∪ C) ≤
      multiinformationReal P (A ∪ B ∪ C) + multiinformationReal P C := by
  have hgap := multiinformationReal_supermodularity_gap P hAB hAC hBC hfin
  have hnn : 0 ≤ (InformationTheory.condMutualInfoRV
      (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- **Theorem 3.1 (Modularity characterization of conditional independence,
`arxiv_v1.tex:332-340`)**:
for a probability measure $P$ on $\mathbb{R}^\iota$ (with countable $\iota$) having finite
multiinformation on $A \cup B \cup C$,
$$m_P(ABC) + m_P(C) - m_P(AC) - m_P(BC) = 0 \iff X_A \perp\!\!\!\perp X_B \mid X_C.$$ -/
theorem multiinformationReal_modular_iff_condIndepFun {ι : Type*} [Countable ι] [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hfin : multiinformation P (A ∪ B ∪ C) ≠ ∞) :
    multiinformationReal P (A ∪ B ∪ C) + multiinformationReal P C -
        multiinformationReal P (A ∪ C) - multiinformationReal P (B ∪ C) = 0 ↔
      (fun x (a : A) ↦ x a.1) ⟂ᵢ[(fun x (c : C) ↦ x c.1), measurable_coordProj C; P]
        (fun x (b : B) ↦ x b.1) := by
  have hC : multiinformation P C ≠ ∞ :=
    multiinformation_ne_top_of_subset P Finset.subset_union_right hfin
  have hid := multiinformation_union_add_eq_add_condMutualInfoRV P hAB hAC hBC
  have hcmi_fin : InformationTheory.condMutualInfoRV
      (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) (fun x (c : C) ↦ x c.1) P ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hid
    exact ENNReal.add_ne_top.mpr ⟨hfin, hC⟩ hid
  rw [multiinformationReal_supermodularity_gap P hAB hAC hBC hfin,
    ENNReal.toReal_eq_zero_iff, or_iff_left hcmi_fin]
  exact InformationTheory.condMutualInfoRV_eq_zero_iff_condIndepFun
    (measurable_coordProj A) (measurable_coordProj B) (measurable_coordProj C)

/-- **Marginal independence specialization of Theorem 3.1 (`arxiv_v1.tex:342-345`)**:
taking $C = \emptyset$, for disjoint finite subsets $A, B \subseteq \iota$ with finite
multiinformation on $A \cup B$,
$$m_P(AB) - m_P(A) - m_P(B) = 0 \iff X_A \perp\!\!\!\perp X_B.$$ -/
theorem multiinformationReal_additive_iff_indepFun {ι : Type*} [DecidableEq ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {A B : Finset ι}
    (hAB : Disjoint A B) (hfin : multiinformation P (A ∪ B) ≠ ∞) :
    multiinformationReal P (A ∪ B) - multiinformationReal P A - multiinformationReal P B = 0 ↔
      IndepFun (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) P := by
  have hA : multiinformation P A ≠ ∞ :=
    multiinformation_ne_top_of_subset P Finset.subset_union_left hfin
  have hB : multiinformation P B ≠ ∞ :=
    multiinformation_ne_top_of_subset P Finset.subset_union_right hfin
  have hid := multiinformation_union_eq_add_mutualInfoRV P hAB
  have hmi_fin : InformationTheory.mutualInfoRV
      (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) P ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hid
    exact hfin hid
  have hreal := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) hmi_fin,
    ENNReal.toReal_add hA hB] at hreal
  have hgap : multiinformationReal P (A ∪ B) - multiinformationReal P A -
      multiinformationReal P B =
      (InformationTheory.mutualInfoRV
        (fun x (a : A) ↦ x a.1) (fun x (b : B) ↦ x b.1) P).toReal := by
    simp only [multiinformationReal_def]
    linarith
  rw [hgap, ENNReal.toReal_eq_zero_iff, or_iff_left hmi_fin]
  exact InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
    (measurable_coordProj A).aemeasurable (measurable_coordProj B).aemeasurable

/-! ### 3. Example 2: Gaussian multiinformation and Fischer's inequality -/

private def toLpMeasurableEquiv (α : Type*) :
    (α → ℝ) ≃ᵐ EuclideanSpace ℝ α :=
  ⟨(WithLp.equiv 2 (α → ℝ)).symm, WithLp.measurable_toLp 2 (α → ℝ),
    WithLp.measurable_ofLp 2 (α → ℝ)⟩

private lemma map_eval_multivariateGaussian_eq_gaussianReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (i : ι) :
    (multivariateGaussian m R).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      gaussianReal (m i) 1 := by
  have h := TauCeti.Probability.map_inner_multivariateGaussian m
    (EuclideanSpace.single i (1 : ℝ)) hR.posSemidef
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) x) =
      fun x ↦ x i := by
    ext x
    simp [EuclideanSpace.inner_single_left]
  have hm : inner ℝ (EuclideanSpace.single i (1 : ℝ)) m = m i := by
    simp [EuclideanSpace.inner_single_left]
  have hv : inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (R.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))) = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hdiag i]
  rw [hfun, hm, hv] at h
  simpa using h

/-- For a nondegenerate multivariate Gaussian measure with correlation matrix $R$, the
multiinformation of every coordinate subset $I$ equals the relative entropy between the
$I$-marginal Gaussian and the isotropic Gaussian with the same mean. -/
theorem multiinformation_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (I : Finset ι) :
    multiinformation ((multivariateGaussian m R).map WithLp.ofLp) I =
      InformationTheory.klDiv
        (multivariateGaussian (WithLp.toLp 2 fun i : I ↦ m i.1)
          (R.submatrix (Subtype.val : I → ι) Subtype.val))
        (multivariateGaussian (WithLp.toLp 2 fun i : I ↦ m i.1) (1 : Matrix I I ℝ)) := by
  set P : Measure (ι → ℝ) := (multivariateGaussian m R).map WithLp.ofLp
  have hmeas_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    WithLp.measurable_ofLp 2 (ι → ℝ)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hmeas_ofLp.aemeasurable).mpr inferInstance
  let eI : (I → ℝ) ≃ᵐ EuclideanSpace ℝ I := toLpMeasurableEquiv I
  have h1 : (marginalMeasure P I).map eI =
      multivariateGaussian (WithLp.toLp 2 fun i : I ↦ m i.1)
        (R.submatrix (Subtype.val : I → ι) Subtype.val) := by
    rw [marginalMeasure_def, Measure.map_map eI.measurable (measurable_coordProj I),
      Measure.map_map (eI.measurable.comp (measurable_coordProj I)) hmeas_ofLp]
    exact TauCeti.Probability.map_comp_multivariateGaussian m hR.posSemidef Subtype.val
  have h1d : ∀ i : I, P.map (fun x ↦ x i.1) = gaussianReal (m i.1) 1 := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i.1) hmeas_ofLp]
    exact map_eval_multivariateGaussian_eq_gaussianReal m hR hdiag i.1
  have h2 : (prodMarginalMeasure P I).map eI =
      multivariateGaussian (WithLp.toLp 2 fun i : I ↦ m i.1) (1 : Matrix I I ℝ) := by
    rw [prodMarginalMeasure_def]
    simp_rw [h1d]
    exact (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (WithLp.toLp 2 fun i : I ↦ m i.1)).symm
  rw [multiinformation_def, ← klDiv_map_measurableEquiv_eq _ _ eI, h1, h2]

theorem multiinformation_multivariateGaussian_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (I : Finset ι) :
    multiinformation ((multivariateGaussian m R).map WithLp.ofLp) I ≠ ∞ := by
  rw [multiinformation_multivariateGaussian m hR hdiag I]
  exact InformationTheory.klDiv_multivariateGaussian_ne_top
    (hR.submatrix Subtype.val_injective) Matrix.PosDef.one

/-- **Example 2 (Gaussian multiinformation formula,
`arxiv_v1.tex:347-352`)**: for a $d$-variate Gaussian vector $\mathbf{X} \sim \mathcal{N}(m, R)$
with positive definite correlation matrix $R$,
$$m_P(I) = -\frac{1}{2}\log\det(R_{I,I}) \quad \text{for every } I \subseteq [d].$$ -/
theorem multiinformationReal_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (I : Finset ι) :
    multiinformationReal ((multivariateGaussian m R).map WithLp.ofLp) I =
      -(1 / 2 : ℝ) * Real.log (R.submatrix (Subtype.val : I → ι) Subtype.val).det := by
  rw [multiinformationReal_def, multiinformation_multivariateGaussian m hR hdiag I,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean _
      (hR.submatrix Subtype.val_injective) Matrix.PosDef.one]
  have htr : ((1 : Matrix I I ℝ)⁻¹ * R.submatrix (Subtype.val : I → ι) Subtype.val).trace =
      (Fintype.card I : ℝ) := by
    rw [inv_one, one_mul, Matrix.trace]
    simp [Matrix.diag_apply, hdiag]
  rw [Matrix.det_one, one_div, Real.log_inv, htr]
  ring

/-- **Example 2 (Gaussian conditional independence via log-determinant modularity,
`arxiv_v1.tex:353-355`)**: for a nondegenerate Gaussian vector with correlation matrix $R$ and
pairwise disjoint subsets $A, B, C$,
$$-\frac{1}{2}\log\det(R_{ABC,ABC}) - \frac{1}{2}\log\det(R_{C,C}) +
  \frac{1}{2}\log\det(R_{AC,AC}) + \frac{1}{2}\log\det(R_{BC,BC}) = 0
  \iff \mathbf{X}_A \perp\!\!\!\perp \mathbf{X}_B \mid \mathbf{X}_C.$$ -/
theorem gaussian_logDet_modular_iff_condIndepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    {A B C : Finset ι} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    -(1 / 2 : ℝ) * Real.log (R.submatrix (Subtype.val : ↥(A ∪ B ∪ C) → ι) Subtype.val).det -
        (1 / 2 : ℝ) * Real.log (R.submatrix (Subtype.val : C → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (R.submatrix (Subtype.val : ↥(A ∪ C) → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (R.submatrix (Subtype.val : ↥(B ∪ C) → ι) Subtype.val).det = 0 ↔
      (fun x (a : A) ↦ x a.1) ⟂ᵢ[(fun x (c : C) ↦ x c.1), measurable_coordProj C;
          (multivariateGaussian m R).map WithLp.ofLp]
        (fun x (b : B) ↦ x b.1) := by
  set P : Measure (ι → ℝ) := (multivariateGaussian m R).map WithLp.ofLp
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_ofLp 2 (ι → ℝ)).aemeasurable).mpr inferInstance
  have hmod := multiinformationReal_modular_iff_condIndepFun P hAB hAC hBC
    (multiinformation_multivariateGaussian_ne_top m hR hdiag (A ∪ B ∪ C))
  rw [multiinformationReal_multivariateGaussian m hR hdiag (A ∪ B ∪ C),
    multiinformationReal_multivariateGaussian m hR hdiag C,
    multiinformationReal_multivariateGaussian m hR hdiag (A ∪ C),
    multiinformationReal_multivariateGaussian m hR hdiag (B ∪ C)] at hmod
  convert hmod using 1
  ring_nf

/-- The correlation matrix associated to a positive definite covariance matrix $S$, obtained
by diagonal congruence $D S D$ with $D_{ii} = S_{ii}^{-1/2}$. -/
def corrMatrixOfPosDef {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹) * S *
    Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹)

theorem corrMatrixOfPosDef_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    corrMatrixOfPosDef S =
      Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹) * S *
        Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹) := by rfl

@[simp]
theorem corrMatrixOfPosDef_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) :
    corrMatrixOfPosDef S i j =
      (Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹ := by
  rw [corrMatrixOfPosDef_def]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem posDef_diag_pos {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < S i i := by
  classical
  have h := hS.2 (x := Finsupp.single i (1 : ℝ)) (by simp)
  simpa [Finsupp.sum_single_index] using h

theorem corrMatrixOfPosDef_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    corrMatrixOfPosDef S i i = 1 := by
  have hpos : 0 < S i i := posDef_diag_pos hS i
  have hsq : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [corrMatrixOfPosDef_apply]
  field_simp [hsq]
  exact (Real.sq_sqrt hpos.le).symm

theorem posDef_corrMatrixOfPosDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (corrMatrixOfPosDef S).PosDef := by
  rw [corrMatrixOfPosDef_def]
  have hd : ∀ i : ι, (Real.sqrt (S i i))⁻¹ ≠ 0 := fun i ↦
    inv_ne_zero (Real.sqrt_pos.mpr (posDef_diag_pos hS i)).ne'
  exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff hd).mpr hS

/-- Log-determinant scaling between a positive definite covariance matrix $S$ and its
standardized correlation matrix $R = D S D$:
$\log\det(R) = \log\det(S) - \sum_i \log(S_{ii})$. -/
theorem log_det_corrMatrixOfPosDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Real.log (corrMatrixOfPosDef S).det =
      Real.log S.det - ∑ i : ι, Real.log (S i i) := by
  rw [corrMatrixOfPosDef_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hsq : (∏ i : ι, (Real.sqrt (S i i))⁻¹) * (∏ i : ι, (Real.sqrt (S i i))⁻¹) =
      (∏ i : ι, S i i)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv, Real.mul_self_sqrt (posDef_diag_pos hS i).le]
  have hdet : (∏ i : ι, (Real.sqrt (S i i))⁻¹) * S.det * (∏ i : ι, (Real.sqrt (S i i))⁻¹) =
      S.det / ∏ i : ι, S i i := by
    calc
      (∏ i : ι, (Real.sqrt (S i i))⁻¹) * S.det * (∏ i : ι, (Real.sqrt (S i i))⁻¹)
          = S.det * ((∏ i : ι, (Real.sqrt (S i i))⁻¹) * (∏ i : ι, (Real.sqrt (S i i))⁻¹)) := by
            ring
      _ = S.det * (∏ i : ι, S i i)⁻¹ := by rw [hsq]
      _ = S.det / ∏ i : ι, S i i := by rw [div_eq_mul_inv]
  have hprodS_ne : (∏ i : ι, S i i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (posDef_diag_pos hS i).ne'
  rw [hdet, Real.log_div hS.det_pos.ne' hprodS_ne,
    Real.log_prod fun i _ ↦ (posDef_diag_pos hS i).ne']

/-- Helper: KL divergence between a partitioned positive definite Gaussian and its block-diagonal
decoupling equals $\frac{1}{2}\log(\det S_A \det S_B / \det S_{A\cup B})$. -/
private lemma toReal_klDiv_block_decoupling {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A B : Finset ι} (hAB : Disjoint A B) :
    let e : A ⊕ B ≃ ↥(A ∪ B) := Equiv.Finset.union A B hAB
    let S₁ : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
      S.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)
    let S₂ : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
      Matrix.fromBlocks (S.submatrix (Subtype.val : A → ι) Subtype.val) 0 0
        (S.submatrix (Subtype.val : B → ι) Subtype.val)
    S₁.PosDef ∧ S₂.PosDef ∧
      (InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal =
        2⁻¹ * Real.log
          (((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
              (S.submatrix (Subtype.val : B → ι) Subtype.val).det) /
            (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det) := by
  intro e S₁ S₂
  have hS₁ : S₁.PosDef := hS.submatrix (Subtype.val_injective.comp e.injective)
  have hA : (S.submatrix (Subtype.val : A → ι) Subtype.val).PosDef :=
    hS.submatrix Subtype.val_injective
  have hB : (S.submatrix (Subtype.val : B → ι) Subtype.val).PosDef :=
    hS.submatrix Subtype.val_injective
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hS₂ : S₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext (a | b) (a' | b') <;> simp [S₂, Matrix.transpose_apply, hS_symm.apply]
    · have hquad : star x ⬝ᵥ (S₂ *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ ((S.submatrix (Subtype.val : A → ι) Subtype.val) *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ
            ((S.submatrix (Subtype.val : B → ι) Subtype.val) *ᵥ (x ∘ Sum.inr)) := by
        simp [S₂, dotProduct, mulVec, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
      rw [hquad]
      by_cases hx1 : x ∘ Sum.inl = 0
      · have hx2 : x ∘ Sum.inr ≠ 0 := by
          intro h2
          apply hx
          ext (a | b)
          · exact congrFun hx1 a
          · exact congrFun h2 b
        have hpos2 := hB.dotProduct_mulVec_pos hx2
        rw [hx1]
        simpa using hpos2
      · have hpos1 := hA.dotProduct_mulVec_pos hx1
        have hnn2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ
            ((S.submatrix (Subtype.val : B → ι) Subtype.val) *ᵥ (x ∘ Sum.inr)) := by
          by_cases hx2 : x ∘ Sum.inr = 0
          · rw [hx2]; simp
          · exact (hB.dotProduct_mulVec_pos hx2).le
        linarith
  refine ⟨hS₁, hS₂, ?_⟩
  have hAinv : (S.submatrix (Subtype.val : A → ι) Subtype.val)⁻¹ *
      (S.submatrix (Subtype.val : A → ι) Subtype.val) = (1 : Matrix A A ℝ) :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hBinv : (S.submatrix (Subtype.val : B → ι) Subtype.val)⁻¹ *
      (S.submatrix (Subtype.val : B → ι) Subtype.val) = (1 : Matrix B B ℝ) :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hS₂_inv : S₂⁻¹ =
      Matrix.fromBlocks (S.submatrix (Subtype.val : A → ι) Subtype.val)⁻¹ 0 0
        (S.submatrix (Subtype.val : B → ι) Subtype.val)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp [hAinv, hBinv, Matrix.fromBlocks_one]
  have hS₁_blocks :
      S₁.toBlocks₁₁ = S.submatrix (Subtype.val : A → ι) Subtype.val ∧
      S₁.toBlocks₂₂ = S.submatrix (Subtype.val : B → ι) Subtype.val := by
    constructor
    · ext i j; simp [S₁, e, Matrix.toBlocks₁₁]
    · ext i j; simp [S₁, e, Matrix.toBlocks₂₂]
  have htr : (S₂⁻¹ * S₁).trace = (Fintype.card (A ⊕ B) : ℝ) := by
    have hS₁_eq : S₁ = Matrix.fromBlocks S₁.toBlocks₁₁ S₁.toBlocks₁₂ S₁.toBlocks₂₁ S₁.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks S₁).symm
    rw [hS₂_inv, hS₁_eq, Matrix.fromBlocks_multiply, hS₁_blocks.1, hS₁_blocks.2, hAinv, hBinv]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fintype.card_sum]
  have hdet₁ : S₁.det = (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det := by
    have hsub : S₁ = (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).submatrix e e := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet₂ : S₂.det =
      (S.submatrix (Subtype.val : A → ι) Subtype.val).det *
        (S.submatrix (Subtype.val : B → ι) Subtype.val).det := by
    rw [Matrix.det_fromBlocks_zero₁₂]
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂, htr, hdet₁, hdet₂]
  ring

private lemma posDef_finset_submatrix_det_pos {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (I : Finset ι) :
    0 < (S.submatrix (Subtype.val : I → ι) Subtype.val).det :=
  (hS.submatrix Subtype.val_injective).det_pos

/-- **Fischer's inequality** for principal submatrices of a positive definite matrix: for disjoint
$A, B \subseteq \iota$,
$$\det(S_{A \cup B, A \cup B}) \le \det(S_{A,A}) \det(S_{B,B}).$$ -/
theorem posDef_det_submatrix_le_mul {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A B : Finset ι} (hAB : Disjoint A B) :
    (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det ≤
      (S.submatrix (Subtype.val : A → ι) Subtype.val).det *
        (S.submatrix (Subtype.val : B → ι) Subtype.val).det := by
  have ⟨_, _, hkl⟩ := toReal_klDiv_block_decoupling hS hAB
  have hnn : 0 ≤ 2⁻¹ * Real.log
      (((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
          (S.submatrix (Subtype.val : B → ι) Subtype.val).det) /
        (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det) := by
    rw [← hkl]
    exact ENNReal.toReal_nonneg
  have hlog_nn : 0 ≤ Real.log
      (((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
          (S.submatrix (Subtype.val : B → ι) Subtype.val).det) /
        (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det) := by linarith
  have hAB_pos := posDef_finset_submatrix_det_pos hS (A ∪ B)
  have hA_pos := posDef_finset_submatrix_det_pos hS A
  have hB_pos := posDef_finset_submatrix_det_pos hS B
  have hdiv_ge : 1 ≤ ((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
      (S.submatrix (Subtype.val : B → ι) Subtype.val).det) /
      (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det :=
    (Real.log_nonneg_iff (div_pos (mul_pos hA_pos hB_pos) hAB_pos)).mp hlog_nn
  exact (one_le_div hAB_pos).mp hdiv_ge

/-- **Equality characterization in Fischer's inequality**: for a positive definite matrix $S$
and disjoint $A, B \subseteq \iota$,
$$\det(S_{A \cup B, A \cup B}) = \det(S_{A,A}) \det(S_{B,B})
  \iff \forall a \in A, \forall b \in B,\; S_{ab} = 0.$$ -/
theorem posDef_det_submatrix_eq_mul_iff {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A B : Finset ι} (hAB : Disjoint A B) :
    (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det =
        (S.submatrix (Subtype.val : A → ι) Subtype.val).det *
          (S.submatrix (Subtype.val : B → ι) Subtype.val).det ↔
      ∀ a ∈ A, ∀ b ∈ B, S a b = 0 := by
  let e : A ⊕ B ≃ ↥(A ∪ B) := Equiv.Finset.union A B hAB
  let S₁ : Matrix (A ⊕ B) (A ⊕ B) ℝ := S.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)
  let S₂ : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
    Matrix.fromBlocks (S.submatrix (Subtype.val : A → ι) Subtype.val) 0 0
      (S.submatrix (Subtype.val : B → ι) Subtype.val)
  have ⟨hS₁, hS₂, hkl⟩ := toReal_klDiv_block_decoupling hS hAB
  have hAB_pos := posDef_finset_submatrix_det_pos hS (A ∪ B)
  have hA_pos := posDef_finset_submatrix_det_pos hS A
  have hB_pos := posDef_finset_submatrix_det_pos hS B
  have hkl_zero :
      (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det =
        (S.submatrix (Subtype.val : A → ι) Subtype.val).det *
          (S.submatrix (Subtype.val : B → ι) Subtype.val).det ↔
      InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) = 0 := by
    have hne :
        InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ≠ ∞ :=
      InformationTheory.klDiv_multivariateGaussian_ne_top hS₁ hS₂
    have htoReal :
        InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) = 0 ↔
          (InformationTheory.klDiv (multivariateGaussian 0 S₁)
            (multivariateGaussian 0 S₂)).toReal = 0 := by
      rw [ENNReal.toReal_eq_zero_iff, or_iff_left hne]
    rw [htoReal, hkl, mul_eq_zero, iff_false_intro (by norm_num : (2⁻¹ : ℝ) ≠ 0), false_or,
      Real.log_eq_zero]
    have hdiv_pos : 0 < ((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
        (S.submatrix (Subtype.val : B → ι) Subtype.val).det) /
        (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det :=
      div_pos (mul_pos hA_pos hB_pos) hAB_pos
    constructor
    · intro heq
      right; left
      rw [← heq, div_self hAB_pos.ne']
    · rintro (h0 | h1 | hm1)
      · exact absurd h0 hdiv_pos.ne'
      · exact ((div_eq_one_iff_eq hAB_pos.ne').mp h1).symm
      · linarith
  rw [hkl_zero, InformationTheory.klDiv_eq_zero_iff]
  have hgauss_eq : multivariateGaussian 0 S₁ = multivariateGaussian 0 S₂ ↔ S₁ = S₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hc := congrArg TauCeti.covMatrix h
    rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef] at hc
  rw [hgauss_eq]
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  constructor
  · intro hEq a ha b hb
    have hab := congrFun (congrFun hEq (Sum.inl ⟨a, ha⟩)) (Sum.inr ⟨b, hb⟩)
    simpa [S₁, S₂, e] using hab
  · intro hzero
    ext (a | b) (a' | b')
    · simp [S₁, S₂, e]
    · simp [S₁, S₂, e, hzero a.1 a.2 b'.1 b'.2]
    · have hsym : S b.1 a'.1 = S a'.1 b.1 := hS_symm.apply a'.1 b.1
      simp [S₁, S₂, e, hsym, hzero a'.1 a'.2 b.1 b.2]
    · simp [S₁, S₂, e]

/-- Log-determinant supermodularity for disjoint principal submatrices of a positive definite
matrix:
$-\frac{1}{2}\log\det(S_{A \cup B, A \cup B}) + \frac{1}{2}\log\det(S_{A,A}) +
  \frac{1}{2}\log\det(S_{B,B}) \ge 0$. -/
theorem gaussian_logDet_supermodular {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A B : Finset ι} (hAB : Disjoint A B) :
    -(1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : A → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : B → ι) Subtype.val).det ≥ 0 := by
  have hAB_pos := posDef_finset_submatrix_det_pos hS (A ∪ B)
  have hA_pos := posDef_finset_submatrix_det_pos hS A
  have hB_pos := posDef_finset_submatrix_det_pos hS B
  have hle := posDef_det_submatrix_le_mul hS hAB
  have hlog : Real.log (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det ≤
      Real.log (S.submatrix (Subtype.val : A → ι) Subtype.val).det +
        Real.log (S.submatrix (Subtype.val : B → ι) Subtype.val).det := by
    rw [← Real.log_mul hA_pos.ne' hB_pos.ne']
    exact Real.log_le_log hAB_pos hle
  linarith

/-- Equality characterization in `gaussian_logDet_supermodular`: the log-determinant gap vanishes
if and only if the cross-block $S_{A,B}$ is identically zero. -/
theorem gaussian_logDet_supermodular_eq_zero_iff {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A B : Finset ι} (hAB : Disjoint A B) :
    -(1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : A → ι) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : B → ι) Subtype.val).det = 0 ↔
      ∀ a ∈ A, ∀ b ∈ B, S a b = 0 := by
  have hAB_pos := posDef_finset_submatrix_det_pos hS (A ∪ B)
  have hA_pos := posDef_finset_submatrix_det_pos hS A
  have hB_pos := posDef_finset_submatrix_det_pos hS B
  rw [← posDef_det_submatrix_eq_mul_iff hS hAB]
  constructor
  · intro heq
    have hlog : Real.log (S.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val).det =
        Real.log ((S.submatrix (Subtype.val : A → ι) Subtype.val).det *
          (S.submatrix (Subtype.val : B → ι) Subtype.val).det) := by
      rw [Real.log_mul hA_pos.ne' hB_pos.ne']
      linarith
    exact (Real.log_injOn_pos hAB_pos (mul_pos hA_pos hB_pos) hlog)
  · intro heq
    rw [heq, Real.log_mul hA_pos.ne' hB_pos.ne']
    ring

/-! ### 4. Definition 4 ($m^{\mathrm{HR}}$), Proposition 3.2, Remark 3.3, and Lemma 3.4(i) -/

/-- **Definition 4 (`arxiv_v1.tex:359-368`)**: the Hüsler–Reiss set function $m^{\mathrm{HR}}$
associated to a variogram matrix $\Gamma$, given for nonempty $I \subseteq \iota$ by
$$m^{\mathrm{HR}}(I) := -\frac{1}{2}\log\det
  \begin{pmatrix} -\Gamma_{I,I}/2 & \mathbf{1} \\ -\mathbf{1}^\top & 0 \end{pmatrix}$$
and $m^{\mathrm{HR}}(\emptyset) := 0$. -/
def mHR {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  if I.Nonempty then
    -(1 / 2 : ℝ) * Real.log (signedCayleyMenger (marginalVariogram Γ I)).det
  else 0

theorem mHR_def {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    mHR Γ I =
      if I.Nonempty then
        -(1 / 2 : ℝ) * Real.log (signedCayleyMenger (marginalVariogram Γ I)).det
      else 0 := by rfl

@[simp]
theorem mHR_empty {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    mHR Γ ∅ = 0 := by
  simp [mHR]

theorem mHR_of_nonempty {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) {I : Finset ι}
    (hI : I.Nonempty) :
    mHR Γ I = -(1 / 2 : ℝ) * Real.log (signedCayleyMenger (marginalVariogram Γ I)).det := by
  simp [mHR, hI]

/-- **Lemma 3.4(i)** (`arxiv_v1.tex:412`): for nonempty $I$,
$m^{\mathrm{HR}}(I) = -\frac{1}{2}\log(-\det \mathrm{CM}(\Gamma_{I,I}))$. -/
theorem mHR_eq_neg_half_log_neg_det_cayleyMenger {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {I : Finset ι} (hI : I.Nonempty) :
    mHR Γ I = -(1 / 2 : ℝ) * Real.log (-(cayleyMenger (marginalVariogram Γ I)).det) := by
  rw [mHR_of_nonempty Γ hI, det_signedCayleyMenger]

/-- Schur-complement representation (`arxiv_v1.tex:404`): for any anchor $k \in I$ with
$\Gamma_{kk} = 0$, $m^{\mathrm{HR}}(I) = -\frac{1}{2}\log\det(\Sigma^{(k)})$ on
$I \setminus \{k\}$. -/
theorem mHR_eq_neg_half_log_det_sigmaK {ι : Type*} [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} {I : Finset ι} {k : ι} (hk : k ∈ I) (hkk : Γ k k = 0) :
    mHR Γ I = -(1 / 2 : ℝ) * Real.log (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩).det := by
  have hkk' : marginalVariogram Γ I ⟨k, hk⟩ ⟨k, hk⟩ = 0 := by simp [hkk]
  rw [mHR_eq_neg_half_log_neg_det_cayleyMenger Γ ⟨k, hk⟩,
    det_cayleyMenger_eq_neg_det_sigmaK (k := ⟨k, hk⟩) hkk', neg_neg]

/-- **Proposition 3.2(i)** (`\label{prop: properties of mHR}`, `arxiv_v1.tex:374`):
$m^{\mathrm{HR}}(\{i\}) = 0$ for every $i \in \iota$ whenever $\Gamma_{ii} = 0$ (in particular for
every variogram $\Gamma$). -/
theorem mHR_singleton_of_diag_zero {ι : Type*} [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} {i : ι} (hii : Γ i i = 0) :
    mHR Γ {i} = 0 := by
  rw [mHR_eq_neg_half_log_det_sigmaK (Finset.mem_singleton_self i) hii]
  have : IsEmpty {x : ({i} : Finset ι) // x ≠ ⟨i, Finset.mem_singleton_self i⟩} :=
    ⟨fun ⟨⟨x, hx⟩, hne⟩ ↦ hne (Subtype.ext (Finset.mem_singleton.mp hx))⟩
  rw [Matrix.det_isEmpty, Real.log_one, mul_zero]

/-- **Proposition 3.2(i)** (`\label{prop: properties of mHR}`, `arxiv_v1.tex:374`) for any
variogram $\Gamma$: $m^{\mathrm{HR}}(\{i\}) = 0$. -/
@[simp]
theorem mHR_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (i : ι) :
    mHR Γ {i} = 0 :=
  mHR_singleton_of_diag_zero (hΓ.diag_eq_zero i)

/-- **Proposition 3.2(ii)** (`\label{prop: properties of mHR}`, `arxiv_v1.tex:375`):
for any variogram $\Gamma$ and distinct $i \neq j$,
$m^{\mathrm{HR}}(\{i, j\}) = -\frac{1}{2}\log(\Gamma_{ij})$. -/
theorem mHR_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j) :
    mHR Γ {i, j} = -(1 / 2 : ℝ) * Real.log (Γ i j) := by
  have hj : j ∈ ({i, j} : Finset ι) := by simp
  have hi : i ∈ ({i, j} : Finset ι) := by simp
  rw [mHR_eq_neg_half_log_det_sigmaK hj (hΓ.diag_eq_zero j)]
  let x₀ : {x : ({i, j} : Finset ι) // x ≠ ⟨j, hj⟩} :=
    ⟨⟨i, hi⟩, fun h ↦ hij (congrArg Subtype.val h)⟩
  let _ : Unique {x : ({i, j} : Finset ι) // x ≠ ⟨j, hj⟩} :=
    { default := x₀
      uniq := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rfl
        · exact absurd (Subtype.ext (Finset.mem_singleton.mp hx')) hne }
  rw [Matrix.det_unique]
  change -(1 / 2 : ℝ) * Real.log (sigmaK (marginalVariogram Γ {i, j}) ⟨j, hj⟩ x₀ x₀) = _
  simp only [sigmaK_apply, marginalVariogram_apply, x₀, hΓ.diag_eq_zero i, hΓ.apply_comm j i]
  congr 2
  ring

/-- Cofactor identity for the diagonal entries of the marginal precision matrix $\Theta(I)$
(`arxiv_v1.tex:382-384`): for $i \in I$,
$$\Theta(I)_{ii} = \frac{\det\mathrm{CM}(\Gamma_{I \setminus \{i\}, I \setminus \{i\}})}
{\det\mathrm{CM}(\Gamma_{I,I})}.$$ -/
theorem marginalPrecision_diag_eq_det_div {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {I : Finset ι} {i : ι} (hi : i ∈ I) :
    marginalPrecision Γ I ⟨i, hi⟩ ⟨i, hi⟩ =
      (cayleyMenger (marginalVariogram Γ (I.erase i))).det /
        (cayleyMenger (marginalVariogram Γ I)).det := by
  set M := cayleyMenger (marginalVariogram Γ I)
  have hinv : marginalPrecision Γ I ⟨i, hi⟩ ⟨i, hi⟩ =
      M.det⁻¹ * M.adjugate (Sum.inl ⟨i, hi⟩) (Sum.inl ⟨i, hi⟩) := by
    rw [marginalPrecision_def, precisionMatrix_apply, Matrix.inv_def]
    simp [M]
  rw [hinv, Matrix.adjugate_apply_self_eq_det_submatrix_ne M (Sum.inl ⟨i, hi⟩)]
  let e : ↥(I.erase i) ⊕ Unit ≃ {x : I ⊕ Unit // x ≠ Sum.inl ⟨i, hi⟩} :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨j, hj⟩ =>
          ⟨Sum.inl ⟨j, Finset.mem_of_mem_erase hj⟩, fun h ↦
            (Finset.ne_of_mem_erase hj) (congrArg Subtype.val (Sum.inl.inj h))⟩
        | Sum.inr () => ⟨Sum.inr (), by simp⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl ⟨j, hj⟩ =>
          Sum.inl ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ hx (by subst hji; rfl), hj⟩⟩
        | Sum.inr () => Sum.inr ()
      left_inv := fun s ↦ by
        rcases s with ⟨j, hj⟩ | ⟨⟩ <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with ⟨j, hj⟩ | ⟨⟩ <;> rfl }
  have hsub : (M.submatrix (Subtype.val : {x : I ⊕ Unit // x ≠ Sum.inl ⟨i, hi⟩} → I ⊕ Unit)
      Subtype.val).submatrix e e = cayleyMenger (marginalVariogram Γ (I.erase i)) := by
    ext (⟨j, hj⟩ | ⟨⟩) (⟨k, hk⟩ | ⟨⟩) <;> simp [M, e]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, div_eq_inv_mul]

/-- Every diagonal entry of the marginal precision matrix $\Theta(I)$ is strictly positive
whenever $|I| > 1$. -/
theorem marginalPrecision_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {i : ι} (hi : i ∈ I)
    (hcard : 1 < I.card) :
    0 < marginalPrecision Γ I ⟨i, hi⟩ ⟨i, hi⟩ := by
  have : Nonempty I := ⟨⟨i, hi⟩⟩
  have herase_ne : (I.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  have : Nonempty ↥(I.erase i) := herase_ne.to_subtype
  rw [marginalPrecision_diag_eq_det_div Γ hi]
  exact div_pos_of_neg_of_neg
    (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ (I.erase i)))
    (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ I))

/-- **Proposition 3.2(iii)** (`\label{prop: properties of mHR}`, `arxiv_v1.tex:376`):
for any variogram $\Gamma$ and $i \in I$ with $|I| > 1$,
$$m^{\mathrm{HR}}(I) - m^{\mathrm{HR}}(I \setminus \{i\}) =
  \frac{1}{2}\log(\Theta(I)_{ii}).$$ -/
theorem mHR_sub_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {i : ι} (hi : i ∈ I)
    (hcard : 1 < I.card) :
    mHR Γ I - mHR Γ (I.erase i) =
      (1 / 2 : ℝ) * Real.log (marginalPrecision Γ I ⟨i, hi⟩ ⟨i, hi⟩) := by
  have hI : I.Nonempty := ⟨i, hi⟩
  have hIe : (I.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  have : Nonempty I := hI.to_subtype
  have : Nonempty ↥(I.erase i) := hIe.to_subtype
  have hdetI : 0 < (signedCayleyMenger (marginalVariogram Γ I)).det :=
    det_signedCayleyMenger_pos (isVariogram_marginalVariogram hΓ I)
  have hdetIe : 0 < (signedCayleyMenger (marginalVariogram Γ (I.erase i))).det :=
    det_signedCayleyMenger_pos (isVariogram_marginalVariogram hΓ (I.erase i))
  have hratio : marginalPrecision Γ I ⟨i, hi⟩ ⟨i, hi⟩ =
      (signedCayleyMenger (marginalVariogram Γ (I.erase i))).det /
        (signedCayleyMenger (marginalVariogram Γ I)).det := by
    rw [marginalPrecision_diag_eq_det_div Γ hi, det_signedCayleyMenger, det_signedCayleyMenger,
      neg_div_neg_eq]
  rw [mHR_of_nonempty Γ hI, mHR_of_nonempty Γ hIe, hratio,
    Real.log_div hdetIe.ne' hdetI.ne']
  ring

/-- **Remark 3.3** (`arxiv_v1.tex:386-388`): every off-diagonal entry of a variogram $\Gamma$ is
recovered from $m^{\mathrm{HR}}$ via $\Gamma_{ij} = \exp(-2\,m^{\mathrm{HR}}(\{i, j\}))$. -/
theorem variogram_eq_exp_neg_two_mHR {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j) :
    Γ i j = Real.exp (-2 * mHR Γ {i, j}) := by
  rw [mHR_pair hΓ hij]
  have hmul : -2 * (-(1 / 2 : ℝ) * Real.log (Γ i j)) = Real.log (Γ i j) := by ring
  rw [hmul, Real.exp_log (hΓ.pos_of_ne hij)]

/-- **Remark 3.3 (Injectivity of $\Gamma \mapsto m^{\mathrm{HR}}$, `arxiv_v1.tex:386-388`)**:
two variograms with identical $m^{\mathrm{HR}}$ set functions are equal. -/
theorem isVariogram_eq_of_mHR_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ₁ Γ₂ : Matrix ι ι ℝ} (hΓ₁ : IsVariogram Γ₁) (hΓ₂ : IsVariogram Γ₂)
    (h : ∀ I : Finset ι, mHR Γ₁ I = mHR Γ₂ I) :
    Γ₁ = Γ₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hΓ₁.diag_eq_zero, hΓ₂.diag_eq_zero]
  · rw [variogram_eq_exp_neg_two_mHR hΓ₁ hij, variogram_eq_exp_neg_two_mHR hΓ₂ hij, h {i, j}]

end Papers.arxiv_2601_21931

end
