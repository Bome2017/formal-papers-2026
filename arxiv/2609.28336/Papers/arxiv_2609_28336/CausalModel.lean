module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_28336.ConfidenceIntervals

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Bivariate Causal Missing-Data Model, ATE Confidence Intervals, and Upper Bound

This module formalizes the bivariate causal missing-data carrier, realisable causal model,
univariate marginal reduction, ATE confidence interval classes, and the Minkowski-difference upper
bound from Section 4 and Appendix G of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `causalMnar` and `causalRealisableModel` ($\mathcal{M}_2(P,q,\eta)$, `eq:causal-model`), marginal
  membership lemmas, and `bivariate_univariate_reduction` (`lem:bivariate-univariate-reduction`).
- Average treatment effect `ate`, `CausalConfidenceInterval`, `RandCausalConfidenceInterval`,
  classes `ciClassATE`, `ciClassATERand`, `causalParamSet`, and minimax quantile lengths
  `minimaxLengthATE`, `minimaxLengthATERand` (`eq:minimax-quantile-causal`).
- Minkowski difference `ciDiff`, `prop_ATE_upper_bound` (`prop:ATE-upper-bound`), and
  `ciDiff_mem_ciClassATE_of_marginals`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Bivariate Missing-Data Carrier and Realisable Causal Model -/

section CausalModel

/-- First coordinate projection on `RStar × RStar`. -/
def coord0 (z : RStar × RStar) : RStar := z.1

/-- Second coordinate projection on `RStar × RStar`. -/
def coord1 (z : RStar × RStar) : RStar := z.2

lemma coord0_def (z : RStar × RStar) : coord0 z = z.1 := by rfl
lemma coord1_def (z : RStar × RStar) : coord1 z = z.2 := by rfl
@[simp] lemma coord0_mk (z₀ z₁ : RStar) : coord0 (z₀, z₁) = z₀ := by rfl
@[simp] lemma coord1_mk (z₀ z₁ : RStar) : coord1 (z₀, z₁) = z₁ := by rfl
lemma measurable_coord0 : Measurable coord0 := measurable_fst
lemma measurable_coord1 : Measurable coord1 := measurable_snd

/-- Componentwise missingness operator on `ℝ × ℝ`. -/
def ostar2 (x : ℝ × ℝ) (ω : Bool × Bool) : RStar × RStar := (ostar x.1 ω.1, ostar x.2 ω.2)

lemma ostar2_def (x : ℝ × ℝ) (ω : Bool × Bool) :
    ostar2 x ω = (ostar x.1 ω.1, ostar x.2 ω.2) := by rfl

lemma measurable_ostar2 : Measurable (Function.uncurry ostar2) :=
  (measurable_ostar_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    (measurable_ostar_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))

/-- Causal masking map `((x₀, x₁), a) ↦ (x₀ ⋆ !a, x₁ ⋆ a)`. -/
def causalMask (p : (ℝ × ℝ) × Bool) : RStar × RStar := (ostar p.1.1 (!p.2), ostar p.1.2 p.2)

lemma causalMask_def (p : (ℝ × ℝ) × Bool) :
    causalMask p = (ostar p.1.1 (!p.2), ostar p.1.2 p.2) := by rfl

@[simp] lemma causalMask_apply (x : ℝ × ℝ) (b : Bool) :
    causalMask (x, b) = (ostar x.1 (!b), ostar x.2 b) := by rfl

lemma measurable_causalMask : Measurable causalMask :=
  (measurable_ostar_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_of_countable (fun b : Bool ↦ !b)).comp measurable_snd))).prodMk
    (measurable_ostar_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- Bivariate causal MNAR class $\mathsf{MNAR}_P$ for $P \in \mathcal{P}(\mathbb{R}^2)$. -/
def causalMnar (P : Measure (ℝ × ℝ)) : Set (Measure (RStar × RStar)) :=
  {M : Measure (RStar × RStar) | ∃ γ : Measure ((ℝ × ℝ) × Bool), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = P ∧ M = γ.map causalMask}

lemma causalMnar_def (P : Measure (ℝ × ℝ)) :
    causalMnar P = {M : Measure (RStar × RStar) | ∃ γ : Measure ((ℝ × ℝ) × Bool),
      IsProbabilityMeasure γ ∧ γ.map Prod.fst = P ∧ M = γ.map causalMask} := by rfl

lemma mem_causalMnar_iff {P : Measure (ℝ × ℝ)} {M : Measure (RStar × RStar)} :
    M ∈ causalMnar P ↔ ∃ γ : Measure ((ℝ × ℝ) × Bool),
      IsProbabilityMeasure γ ∧ γ.map Prod.fst = P ∧ M = γ.map causalMask := by rfl

lemma mem_causalMnar_of_rv {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {P : Measure (ℝ × ℝ)} {X : Ω₀ → ℝ × ℝ} {A : Ω₀ → Bool}
    (hX : Measurable X) (hA : Measurable A) (hlaw : μ₀.map X = P) :
    μ₀.map (fun ω ↦ causalMask (X ω, A ω)) ∈ causalMnar P := by
  refine ⟨μ₀.map (fun ω ↦ (X ω, A ω)),
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hA).aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (hX.prodMk hA)]; exact hlaw
  · rw [Measure.map_map measurable_causalMask (hX.prodMk hA)]; rfl

lemma causalMnar.isProbabilityMeasure {P : Measure (ℝ × ℝ)} {Q : Measure (RStar × RStar)}
    (hQ : Q ∈ causalMnar P) : IsProbabilityMeasure Q := by
  rcases hQ with ⟨γ, hγ, -, rfl⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_causalMask.aemeasurable).mpr hγ

lemma causalMnar_map_fst {P : Measure (ℝ × ℝ)} {Q : Measure (RStar × RStar)}
    (hQ : Q ∈ causalMnar P) : Q.map Prod.fst ∈ mnar (P.map Prod.fst) := by
  rcases hQ with ⟨γ, hγ, hfst, rfl⟩
  have hm : Measurable (fun p : (ℝ × ℝ) × Bool ↦ (p.1.1, !p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_of_countable (fun b : Bool ↦ !b)).comp measurable_snd)
  rw [mnar_def]
  refine ⟨γ.map (fun p ↦ (p.1.1, !p.2)),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hγ, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← hfst, Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_fst measurable_causalMask,
      Measure.map_map measurable_ostar_uncurry hm]; rfl

lemma causalMnar_map_snd {P : Measure (ℝ × ℝ)} {Q : Measure (RStar × RStar)}
    (hQ : Q ∈ causalMnar P) : Q.map Prod.snd ∈ mnar (P.map Prod.snd) := by
  rcases hQ with ⟨γ, hγ, hfst, rfl⟩
  have hm : Measurable (fun p : (ℝ × ℝ) × Bool ↦ (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [mnar_def]
  refine ⟨γ.map (fun p ↦ (p.1.2, p.2)),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hγ, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← hfst, Measure.map_map measurable_snd measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd measurable_causalMask,
      Measure.map_map measurable_ostar_uncurry hm]; rfl

lemma causalMnar_map_swap {P : Measure (ℝ × ℝ)} {Q : Measure (RStar × RStar)}
    (hQ : Q ∈ causalMnar (P.map Prod.swap)) : Q.map Prod.swap ∈ causalMnar P := by
  rcases hQ with ⟨γ, hγ, hfst, rfl⟩
  have hm : Measurable (fun p : (ℝ × ℝ) × Bool ↦ (Prod.swap p.1, !p.2)) :=
    (measurable_swap.comp measurable_fst).prodMk
      ((measurable_of_countable (fun b : Bool ↦ !b)).comp measurable_snd)
  refine ⟨γ.map (fun p ↦ (Prod.swap p.1, !p.2)),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hγ, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm,
      show (Prod.fst ∘ fun p : (ℝ × ℝ) × Bool ↦ (Prod.swap p.1, !p.2)) =
        Prod.swap ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_swap measurable_fst, hfst,
      Measure.map_map measurable_swap measurable_swap,
      show Prod.swap ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from funext fun ⟨_, _⟩ ↦ rfl,
      Measure.map_id]
  · rw [Measure.map_map measurable_swap measurable_causalMask,
      Measure.map_map measurable_causalMask hm]
    congr 1; ext ⟨⟨_, _⟩, b⟩ <;> simp [causalMask]

/-- Realisable causal contamination model $\mathcal{M}_2(P, q, \eta)$ (`eq:causal-model`). -/
def causalRealisableModel (P : Measure (ℝ × ℝ)) (q η : ℝ) : Set (Measure (RStar × RStar)) :=
  {M : Measure (RStar × RStar) | 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ ∃ Q ∈ causalMnar P,
    M = ENNReal.ofReal (1 - η) •
        (ENNReal.ofReal (1 - q) •
            ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) +
         ENNReal.ofReal q •
            (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal)) +
      ENNReal.ofReal η • Q}

lemma causalRealisableModel_def (P : Measure (ℝ × ℝ)) (q η : ℝ) :
    causalRealisableModel P q η =
      {M : Measure (RStar × RStar) | 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ ∃ Q ∈ causalMnar P,
        M = ENNReal.ofReal (1 - η) •
            (ENNReal.ofReal (1 - q) •
                ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) +
             ENNReal.ofReal q •
                (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal)) +
          ENNReal.ofReal η • Q} := by rfl

lemma mem_causalRealisableModel_iff {P : Measure (ℝ × ℝ)} {q η : ℝ}
    {M : Measure (RStar × RStar)} :
    M ∈ causalRealisableModel P q η ↔ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ ∃ Q ∈ causalMnar P,
      M = ENNReal.ofReal (1 - η) •
          (ENNReal.ofReal (1 - q) •
              ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) +
           ENNReal.ofReal q •
              (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal)) +
        ENNReal.ofReal η • Q := by rfl

lemma isProb_ofReal_fst (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure ((P.map Prod.fst).map RStar.ofReal) :=
  (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr
    ((Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance)

lemma isProb_ofReal_snd (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure ((P.map Prod.snd).map RStar.ofReal) :=
  (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr
    ((Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance)

lemma causalRealisableModel.isProbabilityMeasure {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {M : Measure (RStar × RStar)} (hM : M ∈ causalRealisableModel P q η) :
    IsProbabilityMeasure M := by
  rcases hM with ⟨hq0, hq1, hη0, hη1, Q, hQ, rfl⟩
  have := causalMnar.isProbabilityMeasure hQ
  have := isProb_ofReal_fst P; have := isProb_ofReal_snd P
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hq0, show 1 - q + q = 1 by ring, ENNReal.ofReal_one,
    mul_one, ← ENNReal.ofReal_add (by linarith) hη0, show 1 - η + η = 1 by ring, ENNReal.ofReal_one]

private lemma causalMixture_map_fst (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    {q η : ℝ} (hq1 : q ≤ 1) (hη1 : η ≤ 1) (Q : Measure (RStar × RStar)) :
    (ENNReal.ofReal (1 - η) •
        (ENNReal.ofReal (1 - q) •
            ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) +
         ENNReal.ofReal q •
            (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal)) +
      ENNReal.ofReal η • Q).map Prod.fst =
    ENNReal.ofReal (1 - (1 - η) * q - η) • (P.map Prod.fst).map RStar.ofReal +
      ENNReal.ofReal ((1 - η) * q) • Measure.dirac RStar.star +
      ENNReal.ofReal η • Q.map Prod.fst := by
  have := isProb_ofReal_fst P; have := isProb_ofReal_snd P
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  simp only [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, measure_univ, one_smul, smul_add, smul_smul]
  rw [← ENNReal.ofReal_mul h1η, ← ENNReal.ofReal_mul h1η]
  congr 2; congr 2; ring

lemma causalRealisableModel_map_fst {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {M : Measure (RStar × RStar)} (hM : M ∈ causalRealisableModel P q η) :
    M.map Prod.fst ∈ realisableModel (P.map Prod.fst) ((1 - η) * q) η := by
  rcases hM with ⟨hq0, hq1, hη0, hη1, Q, hQ, rfl⟩
  rw [realisableModel_def]
  exact ⟨by nlinarith, hη0, by nlinarith, Q.map Prod.fst, causalMnar_map_fst hQ,
    causalMixture_map_fst P hq1 hη1 Q⟩

lemma causalRealisableModel_map_snd {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {M : Measure (RStar × RStar)} (hM : M ∈ causalRealisableModel P q η) :
    M.map Prod.snd ∈ realisableModel (P.map Prod.snd) ((1 - η) * (1 - q)) η := by
  rcases hM with ⟨hq0, hq1, hη0, hη1, Q, hQ, rfl⟩
  have := isProb_ofReal_fst P; have := isProb_ofReal_snd P
  rw [realisableModel_def]
  refine ⟨by nlinarith, hη0, by nlinarith, Q.map Prod.snd, causalMnar_map_snd hQ, ?_⟩
  simp only [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod, measure_univ, one_smul, smul_add, smul_smul]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    add_comm (ENNReal.ofReal ((1 - η) * (1 - q)) • Measure.dirac RStar.star)]
  congr 2; congr 2; ring

lemma causalRealisableModel_map_swap {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {M : Measure (RStar × RStar)}
    (hM : M ∈ causalRealisableModel (P.map Prod.swap) (1 - q) η) :
    M.map Prod.swap ∈ causalRealisableModel P q η := by
  rcases hM with ⟨hq0', hq1', hη0, hη1, Q, hQ, rfl⟩
  have := isProb_ofReal_fst P; have := isProb_ofReal_snd P
  have hswap_fst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  have hswap_snd : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := by
    rw [Measure.map_map measurable_snd measurable_swap]; rfl
  refine ⟨by linarith, by linarith, hη0, hη1, Q.map Prod.swap, causalMnar_map_swap hQ, ?_⟩
  simp only [hswap_fst, hswap_snd, show 1 - (1 - q) = q by ring,
    Measure.map_add _ _ measurable_swap, Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.prod_swap, add_comm (ENNReal.ofReal q • _)]

/-- First-marginal part of Lemma `lem:bivariate-univariate-reduction`. -/
theorem bivariate_univariate_reduction_fst (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {M₀' : Measure RStar} (hM₀' : M₀' ∈ realisableModel (P.map Prod.fst) ((1 - η) * q) η) :
    ∃ M ∈ causalRealisableModel P q η, M.map Prod.fst = M₀' := by
  rw [realisableModel_def] at hM₀'; rcases hM₀' with ⟨-, -, -, Q₀, hQ₀, rfl⟩
  rw [mnar_def] at hQ₀; rcases hQ₀ with ⟨γ₀, hγ₀, hγ₀_fst, rfl⟩
  have : IsProbabilityMeasure γ₀ := hγ₀
  let κ : Kernel (ℝ × Bool) ℝ := P.condKernel.comap Prod.fst measurable_fst
  let γ : Measure ((ℝ × ℝ) × Bool) :=
    (γ₀ ⊗ₘ κ).map (fun p : (ℝ × Bool) × ℝ ↦ ((p.1.1, p.2), !p.1.2))
  have hm_lift : Measurable (fun p : (ℝ × Bool) × ℝ ↦ ((p.1.1, p.2), !p.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_of_countable (fun b : Bool ↦ !b)).comp (measurable_snd.comp measurable_fst))
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hm_lift.aemeasurable).mpr inferInstance
  have hγ_fst : γ.map Prod.fst = P := by
    refine Measure.ext fun S hS ↦ ?_
    have hm1 : Measurable (fun p : (ℝ × Bool) × ℝ ↦ (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_fst hm_lift]
    change ((γ₀ ⊗ₘ κ).map (fun p : (ℝ × Bool) × ℝ ↦ (p.1.1, p.2))) S = P S
    rw [Measure.map_apply hm1 hS, Measure.compProd_apply (hm1 hS)]
    have hpre : ∀ p : ℝ × Bool,
        Prod.mk p ⁻¹' ((fun q : (ℝ × Bool) × ℝ ↦ (q.1.1, q.2)) ⁻¹' S) = Prod.mk p.1 ⁻¹' S :=
      fun _ ↦ rfl
    simp_rw [hpre, κ, Kernel.comap_apply]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst, hγ₀_fst]
    conv_rhs => rw [← Measure.disintegrate P P.condKernel, Measure.compProd_apply hS]
    rfl
  let Q : Measure (RStar × RStar) := γ.map causalMask
  have hQ_fst : Q.map Prod.fst = γ₀.map (fun p : ℝ × Bool ↦ ostar p.1 p.2) := by
    dsimp [Q, γ]
    rw [Measure.map_map measurable_fst measurable_causalMask,
      Measure.map_map (measurable_fst.comp measurable_causalMask) hm_lift,
      show ((Prod.fst ∘ causalMask) ∘ fun p : (ℝ × Bool) × ℝ ↦ ((p.1.1, p.2), !p.1.2)) =
        (fun p : ℝ × Bool ↦ ostar p.1 p.2) ∘ Prod.fst from
          funext fun ⟨⟨_, _⟩, _⟩ ↦ by simp [causalMask],
      ← Measure.map_map measurable_ostar_uncurry measurable_fst]
    have hcomp_fst : (γ₀ ⊗ₘ κ).map Prod.fst = γ₀ := Measure.ext fun S hS ↦ by
      rw [Measure.map_apply measurable_fst hS, ← Measure.fst_apply hS, Measure.fst_compProd]
    rw [hcomp_fst]
  refine ⟨_, ⟨hq0, hq1, hη0, hη1, Q, ⟨γ, hγ_prob, hγ_fst, rfl⟩, rfl⟩, ?_⟩
  rw [causalMixture_map_fst P hq1 hη1 Q, hQ_fst]

/-- Second-marginal part of Lemma `lem:bivariate-univariate-reduction`. -/
theorem bivariate_univariate_reduction_snd (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {M₁' : Measure RStar} (hM₁' : M₁' ∈ realisableModel (P.map Prod.snd) ((1 - η) * (1 - q)) η) :
    ∃ M ∈ causalRealisableModel P q η, M.map Prod.snd = M₁' := by
  have : IsProbabilityMeasure (P.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hswap_fst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  obtain ⟨M', hM'mem, hM'fst⟩ := bivariate_univariate_reduction_fst (P.map Prod.swap)
    (by linarith) (by linarith) hη0 hη1 (hswap_fst ▸ hM₁')
  refine ⟨M'.map Prod.swap, causalRealisableModel_map_swap hM'mem, ?_⟩
  rw [Measure.map_map measurable_snd measurable_swap]; exact hM'fst

/-- Lemma `lem:bivariate-univariate-reduction`. -/
theorem bivariate_univariate_reduction (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∀ M₀' ∈ realisableModel (P.map Prod.fst) ((1 - η) * q) η,
      ∃ M ∈ causalRealisableModel P q η, M.map Prod.fst = M₀') ∧
    (∀ M₁' ∈ realisableModel (P.map Prod.snd) ((1 - η) * (1 - q)) η,
      ∃ M ∈ causalRealisableModel P q η, M.map Prod.snd = M₁') :=
  ⟨fun _ h ↦ bivariate_univariate_reduction_fst P hq0 hq1 hη0 hη1 h,
   fun _ h ↦ bivariate_univariate_reduction_snd P hq0 hq1 hη0 hη1 h⟩

end CausalModel

/-! ### ATE, Causal Confidence Intervals, and Minkowski-Difference Upper Bound -/

section CausalCI

/-- Average treatment effect $\mathrm{ATE}_P = \mathbb{E}_{P_1}[X] - \mathbb{E}_{P_0}[X]$. -/
def ate (P : Measure (ℝ × ℝ)) : ℝ :=
  (∫ x, x ∂(P.map Prod.snd)) - (∫ x, x ∂(P.map Prod.fst))

lemma ate_def (P : Measure (ℝ × ℝ)) :
    ate P = (∫ x, x ∂(P.map Prod.snd)) - (∫ x, x ∂(P.map Prod.fst)) := by rfl

lemma ate_prod (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    ate (P₀.prod P₁) = (∫ x, x ∂P₁) - (∫ x, x ∂P₀) := by
  rw [ate_def, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
    one_smul, one_smul]

lemma ate_swap (P : Measure (ℝ × ℝ)) : ate (P.map Prod.swap) = -ate P := by
  rw [ate_def, ate_def, Measure.map_map measurable_snd measurable_swap,
    Measure.map_map measurable_fst measurable_swap]
  change (∫ x, x ∂(P.map Prod.fst)) - (∫ x, x ∂(P.map Prod.snd)) = _; ring

/-- A Borel measurable causal confidence interval on `Fin n → RStar × RStar`. -/
structure CausalConfidenceInterval (n : ℕ) where
  /-- Lower endpoint of the causal confidence interval. -/
  lower : (Fin n → RStar × RStar) → EReal
  /-- Upper endpoint of the causal confidence interval. -/
  upper : (Fin n → RStar × RStar) → EReal
  /-- Measurability of the lower endpoint. -/
  measurable_lower : Measurable lower
  /-- Measurability of the upper endpoint. -/
  measurable_upper : Measurable upper

namespace CausalConfidenceInterval

variable {n : ℕ}

/-- Real interval `[ci.lower z, ci.upper z] ∩ ℝ`. -/
def set (ci : CausalConfidenceInterval n) (z : Fin n → RStar × RStar) : Set ℝ :=
  intervalSet (ci.lower z) (ci.upper z)

/-- Extended length of `ci.set z` in `ℝ≥0∞`. -/
def length (ci : CausalConfidenceInterval n) (z : Fin n → RStar × RStar) : ℝ≥0∞ :=
  intervalLength (ci.lower z) (ci.upper z)

lemma set_def (ci : CausalConfidenceInterval n) (z : Fin n → RStar × RStar) :
    ci.set z = intervalSet (ci.lower z) (ci.upper z) := by rfl

lemma length_def (ci : CausalConfidenceInterval n) (z : Fin n → RStar × RStar) :
    ci.length z = intervalLength (ci.lower z) (ci.upper z) := by rfl

@[simp] lemma mem_set_iff {ci : CausalConfidenceInterval n} {z : Fin n → RStar × RStar} {x : ℝ} :
    x ∈ ci.set z ↔ ci.lower z ≤ (x : EReal) ∧ (x : EReal) ≤ ci.upper z := by
  rw [set_def, mem_intervalSet_iff]

lemma measurable_length (ci : CausalConfidenceInterval n) : Measurable ci.length :=
  measurable_intervalLength.comp (ci.measurable_lower.prodMk ci.measurable_upper)

lemma measurableSet_mem (ci : CausalConfidenceInterval n) (θ : ℝ) :
    MeasurableSet {z : Fin n → RStar × RStar | θ ∈ ci.set z} :=
  (ci.measurable_lower measurableSet_Iic).inter (ci.measurable_upper measurableSet_Ici)

lemma measurableSet_length_ge (ci : CausalConfidenceInterval n) (r : ℝ) :
    MeasurableSet {z : Fin n → RStar × RStar | ENNReal.ofReal r ≤ ci.length z} :=
  ci.measurable_length measurableSet_Ici

end CausalConfidenceInterval

/-- A randomized Borel measurable causal confidence interval on `Fin n → RStar × RStar`. -/
structure RandCausalConfidenceInterval (n : ℕ) where
  /-- Auxiliary probability space supplying external randomness. -/
  Aux : Type
  /-- Measurable space instance on `Aux`. -/
  instMeas : MeasurableSpace Aux
  /-- Probability law of the external randomness. -/
  auxMeasure : Measure Aux
  /-- Proof that `auxMeasure` is a probability measure. -/
  isProb : IsProbabilityMeasure auxMeasure
  /-- Lower endpoint as a jointly measurable function of `(ω, z)`. -/
  lower : Aux → (Fin n → RStar × RStar) → EReal
  /-- Upper endpoint as a jointly measurable function of `(ω, z)`. -/
  upper : Aux → (Fin n → RStar × RStar) → EReal
  /-- Joint measurability of `lower`. -/
  measurable_lower : @Measurable (Aux × (Fin n → RStar × RStar)) EReal
    (@MeasurableSpace.prod Aux (Fin n → RStar × RStar) instMeas inferInstance) inferInstance
    (Function.uncurry lower)
  /-- Joint measurability of `upper`. -/
  measurable_upper : @Measurable (Aux × (Fin n → RStar × RStar)) EReal
    (@MeasurableSpace.prod Aux (Fin n → RStar × RStar) instMeas inferInstance) inferInstance
    (Function.uncurry upper)

namespace RandCausalConfidenceInterval

variable {n : ℕ}

instance instMeasurableSpaceAux (ci : RandCausalConfidenceInterval n) :
    MeasurableSpace ci.Aux := ci.instMeas

instance instIsProbabilityMeasureAux (ci : RandCausalConfidenceInterval n) :
    IsProbabilityMeasure ci.auxMeasure := ci.isProb

/-- Real interval at auxiliary seed `ω` and data `z`. -/
def set (ci : RandCausalConfidenceInterval n) (ω : ci.Aux)
    (z : Fin n → RStar × RStar) : Set ℝ := intervalSet (ci.lower ω z) (ci.upper ω z)

/-- Extended length at auxiliary seed `ω` and data `z`. -/
def length (ci : RandCausalConfidenceInterval n) (ω : ci.Aux)
    (z : Fin n → RStar × RStar) : ℝ≥0∞ := intervalLength (ci.lower ω z) (ci.upper ω z)

/-- Deterministic causal confidence interval slice at fixed auxiliary seed `ω`. -/
def slice (ci : RandCausalConfidenceInterval n) (ω : ci.Aux) : CausalConfidenceInterval n where
  lower := ci.lower ω; upper := ci.upper ω
  measurable_lower := ci.measurable_lower.comp (measurable_const.prodMk measurable_id)
  measurable_upper := ci.measurable_upper.comp (measurable_const.prodMk measurable_id)

/-- Joint product probability measure `(auxMeasure ⊗ M^⊗n)` on `Aux × (Fin n → RStar × RStar)`. -/
def jointMeasure (ci : RandCausalConfidenceInterval n) (M : Measure (RStar × RStar)) :
    Measure (ci.Aux × (Fin n → RStar × RStar)) :=
  ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M)

lemma set_def (ci : RandCausalConfidenceInterval n) (ω : ci.Aux) (z : Fin n → RStar × RStar) :
    ci.set ω z = intervalSet (ci.lower ω z) (ci.upper ω z) := by rfl

lemma length_def (ci : RandCausalConfidenceInterval n) (ω : ci.Aux) (z : Fin n → RStar × RStar) :
    ci.length ω z = intervalLength (ci.lower ω z) (ci.upper ω z) := by rfl

@[simp] lemma mem_set_iff {ci : RandCausalConfidenceInterval n} {ω : ci.Aux}
    {z : Fin n → RStar × RStar} {x : ℝ} :
    x ∈ ci.set ω z ↔ ci.lower ω z ≤ (x : EReal) ∧ (x : EReal) ≤ ci.upper ω z := by
  rw [set_def, mem_intervalSet_iff]

lemma jointMeasure_def (ci : RandCausalConfidenceInterval n) (M : Measure (RStar × RStar)) :
    ci.jointMeasure M = ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M) := by rfl

lemma measurableSet_mem_prod (ci : RandCausalConfidenceInterval n) (θ : ℝ) :
    MeasurableSet {p : ci.Aux × (Fin n → RStar × RStar) | θ ∈ ci.set p.1 p.2} :=
  (ci.measurable_lower measurableSet_Iic).inter (ci.measurable_upper measurableSet_Ici)

lemma measurableSet_length_ge_prod (ci : RandCausalConfidenceInterval n) (r : ℝ) :
    MeasurableSet {p : ci.Aux × (Fin n → RStar × RStar) |
      ENNReal.ofReal r ≤ ci.length p.1 p.2} :=
  (measurable_intervalLength.comp (ci.measurable_lower.prodMk ci.measurable_upper))
    measurableSet_Ici

lemma covProb_eq_lintegral (ci : RandCausalConfidenceInterval n) (M : Measure (RStar × RStar))
    [IsProbabilityMeasure M] (θ : ℝ) :
    ci.jointMeasure M {p | θ ∈ ci.set p.1 p.2} =
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ci.slice ω).set z} ∂ci.auxMeasure := by
  rw [jointMeasure_def, Measure.prod_apply (ci.measurableSet_mem_prod θ)]; rfl

lemma lenGeProb_eq_lintegral (ci : RandCausalConfidenceInterval n) (M : Measure (RStar × RStar))
    [IsProbabilityMeasure M] (r : ℝ) :
    ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} =
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ (ci.slice ω).length z}
        ∂ci.auxMeasure := by
  rw [jointMeasure_def, Measure.prod_apply (ci.measurableSet_length_ge_prod r)]; rfl

end RandCausalConfidenceInterval

/-- Embed a deterministic causal confidence interval into `RandCausalConfidenceInterval n`. -/
def CausalConfidenceInterval.toRand {n : ℕ} (ci : CausalConfidenceInterval n) :
    RandCausalConfidenceInterval n where
  Aux := Unit; instMeas := inferInstance; auxMeasure := Measure.dirac (); isProb := inferInstance
  lower _ := ci.lower; upper _ := ci.upper
  measurable_lower := ci.measurable_lower.comp measurable_snd
  measurable_upper := ci.measurable_upper.comp measurable_snd

lemma CausalConfidenceInterval.toRand_covProb {n : ℕ} (ci : CausalConfidenceInterval n)
    (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] (θ : ℝ) :
    ci.toRand.jointMeasure M {p | θ ∈ ci.toRand.set p.1 p.2} =
      (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z} := by
  rw [RandCausalConfidenceInterval.covProb_eq_lintegral]
  change ∫⁻ _ : Unit, (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ ci.set z} ∂Measure.dirac () = _
  rw [lintegral_const, measure_univ, mul_one]

lemma CausalConfidenceInterval.toRand_lenGeProb {n : ℕ} (ci : CausalConfidenceInterval n)
    (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] (r : ℝ) :
    ci.toRand.jointMeasure M {p | ENNReal.ofReal r ≤ ci.toRand.length p.1 p.2} =
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} := by
  rw [RandCausalConfidenceInterval.lenGeProb_eq_lintegral]
  change ∫⁻ _ : Unit,
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} ∂Measure.dirac () = _
  rw [lintegral_const, measure_univ, mul_one]

/-- Causal lower-bound parameter set $\mathcal{I}_n'$ (`prop:ATE-lower-bound`). -/
def causalParamSet (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    min ((1 - p.2) * p.1 + p.2) ((1 - p.2) * (1 - p.1) + p.2) ≤ 1 - 1 / (2 * (n : ℝ))}

lemma causalParamSet_def (n : ℕ) :
    causalParamSet n =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        min ((1 - p.2) * p.1 + p.2) ((1 - p.2) * (1 - p.1) + p.2) ≤ 1 - 1 / (2 * (n : ℝ))} := by
  rfl

@[simp] lemma mem_causalParamSet_iff {n : ℕ} {q η : ℝ} :
    (q, η) ∈ causalParamSet n ↔ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
      min ((1 - η) * q + η) ((1 - η) * (1 - q) + η) ≤ 1 - 1 / (2 * (n : ℝ)) := by rfl

/-- Causal ATE confidence interval class $\widehat{\mathcal{CI}}^{\mathrm{ATE}}(\mathcal{P},
\mathcal{I})$. -/
def ciClassATE (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ))) (I : Set (ℝ × ℝ)) :
    Set (CausalConfidenceInterval n) :=
  {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
    ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | ate P ∈ ci.set z}}

/-- Randomized causal ATE confidence interval class. -/
def ciClassATERand (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ))) (I : Set (ℝ × ℝ)) :
    Set (RandCausalConfidenceInterval n) :=
  {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
    ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | ate P ∈ ci.set p.1 p.2}}

lemma ciClassATE_def (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ))) (I : Set (ℝ × ℝ)) :
    ciClassATE n α PSet I =
      {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
        ∀ M ∈ causalRealisableModel P q η,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | ate P ∈ ci.set z}} := by
  rfl

lemma mem_ciClassATE_iff {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)}
    {ci : CausalConfidenceInterval n} :
    ci ∈ ciClassATE n α PSet I ↔
      ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
        ∀ M ∈ causalRealisableModel P q η,
          ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | ate P ∈ ci.set z} := by
  rfl

lemma ciClassATERand_def (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ))) (I : Set (ℝ × ℝ)) :
    ciClassATERand n α PSet I =
      {ci | ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
        ∀ M ∈ causalRealisableModel P q η,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | ate P ∈ ci.set p.1 p.2}} := by rfl

lemma mem_ciClassATERand_iff {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)}
    {ci : RandCausalConfidenceInterval n} :
    ci ∈ ciClassATERand n α PSet I ↔
      ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
        ∀ M ∈ causalRealisableModel P q η,
          ENNReal.ofReal (1 - α) ≤ ci.jointMeasure M {p | ate P ∈ ci.set p.1 p.2} := by rfl

lemma toRand_mem_ciClassATERand {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)}
    {ci : CausalConfidenceInterval n} (hci : ci ∈ ciClassATE n α PSet I) :
    ci.toRand ∈ ciClassATERand n α PSet I := by
  intro P hP hPprob q η hqη M hM
  have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
  rw [ci.toRand_covProb M (ate P)]; exact hci P hP hPprob q η hqη M hM

/-- Minimax quantile length $L^{\mathrm{ATE}}_{n,q,\eta}(\widehat{\mathcal{CI}})$
(`eq:minimax-quantile-causal`). -/
def minimaxLengthATE (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ)))
    (C : Set (CausalConfidenceInterval n)) (q η : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ causalRealisableModel P q η,
      (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

/-- Randomized minimax quantile length. -/
def minimaxLengthATERand (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ)))
    (C : Set (RandCausalConfidenceInterval n)) (q η : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧
    (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ causalRealisableModel P q η,
      ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
    ENNReal.ofReal α}, ENNReal.ofReal r

lemma minimaxLengthATE_def (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ)))
    (C : Set (CausalConfidenceInterval n)) (q η : ℝ) :
    minimaxLengthATE n α PSet C q η =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
          ⨆ M ∈ causalRealisableModel P q η,
            (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := by rfl

lemma minimaxLengthATERand_def (n : ℕ) (α : ℝ) (PSet : Set (Measure (ℝ × ℝ)))
    (C : Set (RandCausalConfidenceInterval n)) (q η : ℝ) :
    minimaxLengthATERand n α PSet C q η =
      ⨅ r ∈ {r : ℝ | 0 < r ∧
        (⨅ ci ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
          ⨆ M ∈ causalRealisableModel P q η,
            ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) ≤
        ENNReal.ofReal α}, ENNReal.ofReal r := by rfl

lemma minimaxLengthATERand_le {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)}
    (q η : ℝ) :
    minimaxLengthATERand n α PSet (ciClassATERand n α PSet I) q η ≤
      minimaxLengthATE n α PSet (ciClassATE n α PSet I) q η := by
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, le_trans ?_ hinf⟩
  refine le_iInf₂ fun ci hci ↦ (iInf₂_le ci.toRand (toRand_mem_ciClassATERand hci)).trans ?_
  refine iSup₂_mono fun P _ ↦ iSup_mono fun _ ↦ iSup₂_mono fun M hM ↦ ?_
  have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
  rw [ci.toRand_lenGeProb M r]

/-! #### Minkowski Difference and Proposition `prop:ATE-upper-bound` -/

private lemma nonempty_intervalSet_iff {l u : EReal} :
    (intervalSet l u).Nonempty ↔ l ≤ u ∧ l ≠ ⊤ ∧ u ≠ ⊥ := by
  induction l using EReal.rec with
  | bot => induction u using EReal.rec with
    | bot => simp [intervalSet_bot_right]
    | coe b => exact ⟨fun _ ↦ ⟨bot_le, bot_ne_top, EReal.coe_ne_bot b⟩, fun _ ↦ ⟨b, by simp⟩⟩
    | top => exact ⟨fun _ ↦ ⟨bot_le, bot_ne_top, top_ne_bot⟩, fun _ ↦ ⟨0, by simp⟩⟩
  | coe a => induction u using EReal.rec with
    | bot => simp [intervalSet_bot_right]
    | coe b =>
      refine ⟨fun ⟨x, h1, h2⟩ ↦ ?_, fun ⟨hab, _, _⟩ ↦ ⟨a, by simp [hab]⟩⟩
      rw [EReal.coe_le_coe_iff] at h1 h2
      exact ⟨EReal.coe_le_coe_iff.mpr (h1.trans h2), EReal.coe_ne_top a, EReal.coe_ne_bot b⟩
    | top => exact ⟨fun _ ↦ ⟨le_top, EReal.coe_ne_top a, top_ne_bot⟩, fun _ ↦ ⟨a, by simp⟩⟩
  | top => simp [intervalSet_top_left]

private lemma measurableSet_nonempty_interval :
    MeasurableSet {p : EReal × EReal | p.1 ≤ p.2 ∧ p.1 ≠ ⊤ ∧ p.2 ≠ ⊥} :=
  (measurableSet_le measurable_fst measurable_snd).inter
    (((measurable_fst (MeasurableSet.singleton (⊤ : EReal))).compl).inter
      (measurable_snd (MeasurableSet.singleton (⊥ : EReal))).compl)

private def ciDiffGuard {n : ℕ} (ci₀ ci₁ : ConfidenceInterval n)
    (z : Fin n → RStar × RStar) : Prop :=
  let l₀ := ci₀.lower (fun i ↦ (z i).1); let u₀ := ci₀.upper (fun i ↦ (z i).1)
  let l₁ := ci₁.lower (fun i ↦ (z i).2); let u₁ := ci₁.upper (fun i ↦ (z i).2)
  (l₀ ≤ u₀ ∧ l₀ ≠ ⊤ ∧ u₀ ≠ ⊥) ∧ (l₁ ≤ u₁ ∧ l₁ ≠ ⊤ ∧ u₁ ≠ ⊥)

private lemma measurable_coord_pi0 {n : ℕ} :
    Measurable (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_coord_pi1 {n : ℕ} :
    Measurable (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)

private lemma measurableSet_ciDiffGuard {n : ℕ} (ci₀ ci₁ : ConfidenceInterval n) :
    MeasurableSet {z : Fin n → RStar × RStar | ciDiffGuard ci₀ ci₁ z} :=
  (((ci₀.measurable_lower.comp measurable_coord_pi0).prodMk
      (ci₀.measurable_upper.comp measurable_coord_pi0)) measurableSet_nonempty_interval).inter
    (((ci₁.measurable_lower.comp measurable_coord_pi1).prodMk
      (ci₁.measurable_upper.comp measurable_coord_pi1)) measurableSet_nonempty_interval)

/-- Minkowski difference `ci₁(Z(1)) - ci₀(Z(0)) = {b - a : a ∈ ci₀(Z(0)), b ∈ ci₁(Z(1))}`. -/
def ciDiff {n : ℕ} (ci₀ ci₁ : ConfidenceInterval n) : CausalConfidenceInterval n where
  lower z :=
    @ite _ (ciDiffGuard ci₀ ci₁ z) (Classical.propDecidable _)
      (ci₁.lower (fun i ↦ (z i).2) - ci₀.upper (fun i ↦ (z i).1)) ⊤
  upper z :=
    @ite _ (ciDiffGuard ci₀ ci₁ z) (Classical.propDecidable _)
      (ci₁.upper (fun i ↦ (z i).2) - ci₀.lower (fun i ↦ (z i).1)) ⊥
  measurable_lower := by
    classical
    exact Measurable.ite (measurableSet_ciDiffGuard ci₀ ci₁)
      ((ci₁.measurable_lower.comp measurable_coord_pi1).sub
        (ci₀.measurable_upper.comp measurable_coord_pi0)) measurable_const
  measurable_upper := by
    classical
    exact Measurable.ite (measurableSet_ciDiffGuard ci₀ ci₁)
      ((ci₁.measurable_upper.comp measurable_coord_pi1).sub
        (ci₀.measurable_lower.comp measurable_coord_pi0)) measurable_const

private lemma ereal_sub_le_coe_iff {l₁ u₀ : EReal} (hl₁ : l₁ ≠ ⊤) (hu₀ : u₀ ≠ ⊥) (x : ℝ) :
    l₁ - u₀ ≤ (x : EReal) ↔ l₁ - (x : EReal) ≤ u₀ := by
  induction l₁ using EReal.rec with
  | top => exact (hl₁ rfl).elim
  | bot => simp [EReal.bot_sub]
  | coe a₁ => induction u₀ using EReal.rec with
    | bot => exact (hu₀ rfl).elim
    | top => simp [EReal.sub_top]
    | coe b₀ =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith

private lemma coe_le_ereal_sub_iff {u₁ l₀ : EReal} (hu₁ : u₁ ≠ ⊥) (hl₀ : l₀ ≠ ⊤) (x : ℝ) :
    (x : EReal) ≤ u₁ - l₀ ↔ l₀ ≤ u₁ - (x : EReal) := by
  induction u₁ using EReal.rec with
  | bot => exact (hu₁ rfl).elim
  | top => simp [EReal.top_sub hl₀, EReal.top_sub (EReal.coe_ne_top x)]
  | coe b₁ => induction l₀ using EReal.rec with
    | top => exact (hl₀ rfl).elim
    | bot => simp [EReal.sub_bot (EReal.coe_ne_bot b₁)]
    | coe a₀ =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith

private lemma ereal_sub_coe_le_iff {l : EReal} (x a : ℝ) :
    l - (x : EReal) ≤ (a : EReal) ↔ l ≤ ((a + x : ℝ) : EReal) := by
  induction l using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | coe c => simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
  | top => simp [EReal.top_sub (EReal.coe_ne_top x)]

private lemma coe_le_ereal_sub_coe_iff {u : EReal} (x a : ℝ) :
    (a : EReal) ≤ u - (x : EReal) ↔ ((a + x : ℝ) : EReal) ≤ u := by
  induction u using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | coe c => simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
  | top => simp [EReal.top_sub (EReal.coe_ne_top x)]

private lemma intervalSet_minkowski_diff {l₀ u₀ l₁ u₁ : EReal}
    (h0 : l₀ ≤ u₀ ∧ l₀ ≠ ⊤ ∧ u₀ ≠ ⊥) (h1 : l₁ ≤ u₁ ∧ l₁ ≠ ⊤ ∧ u₁ ≠ ⊥) :
    intervalSet (l₁ - u₀) (u₁ - l₀) =
      {x : ℝ | ∃ a ∈ intervalSet l₀ u₀, ∃ b ∈ intervalSet l₁ u₁, x = b - a} := by
  rcases h0 with ⟨h0le, h0top, h0bot⟩; rcases h1 with ⟨h1le, h1top, h1bot⟩
  ext x
  simp only [mem_intervalSet_iff, Set.mem_ofPred_eq, ereal_sub_le_coe_iff h1top h0bot,
    coe_le_ereal_sub_iff h1bot h0top]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, h⟩ ↦ h ▸
    ⟨((ereal_sub_coe_le_iff (b - a) a).mpr (by rwa [add_sub_cancel])).trans ha2,
      ha1.trans ((coe_le_ereal_sub_coe_iff (b - a) a).mpr (by rwa [add_sub_cancel]))⟩⟩
  have hsub : l₁ - (x : EReal) ≤ u₁ - (x : EReal) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_left h1le _
  have hnt : max l₀ (l₁ - (x : EReal)) ≠ ⊤ := by
    intro heq
    rcases max_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h', _⟩
    · exact h0top rfl
    · induction l₁ using EReal.rec with
      | bot => simp [EReal.bot_sub] at h'
      | coe _ => rw [← EReal.coe_sub] at h'; exact EReal.coe_ne_top _ h'
      | top => exact h1top rfl
  have hnb : min u₀ (u₁ - (x : EReal)) ≠ ⊥ := by
    intro heq
    rcases min_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h', _⟩
    · exact h0bot rfl
    · induction u₁ using EReal.rec with
      | bot => exact h1bot rfl
      | coe _ => rw [← EReal.coe_sub] at h'; exact EReal.coe_ne_bot _ h'
      | top => simp [EReal.top_sub (EReal.coe_ne_top x)] at h'
  obtain ⟨a, ha⟩ := nonempty_intervalSet_iff.mpr
    ⟨max_le (le_min h0le hx2) (le_min hx1 hsub), hnt, hnb⟩
  rw [mem_intervalSet_iff, max_le_iff, le_min_iff] at ha
  exact ⟨a, ⟨ha.1.1, ha.2.1⟩, a + x,
    ⟨(ereal_sub_coe_le_iff x a).mp ha.1.2, (coe_le_ereal_sub_coe_iff x a).mp ha.2.2⟩, by ring⟩

private lemma intervalLength_eq_top_of_bot_or_top {l u : EReal}
    (h : l ≤ u ∧ l ≠ ⊤ ∧ u ≠ ⊥) (hinf : l = ⊥ ∨ u = ⊤) : intervalLength l u = ⊤ := by
  rcases h with ⟨_, htop, hbot⟩
  rcases hinf with rfl | rfl <;> [induction u using EReal.rec; induction l using EReal.rec] <;>
    simp_all

private lemma intervalLength_minkowski_diff_le {l₀ u₀ l₁ u₁ : EReal}
    (h0 : l₀ ≤ u₀ ∧ l₀ ≠ ⊤ ∧ u₀ ≠ ⊥) (h1 : l₁ ≤ u₁ ∧ l₁ ≠ ⊤ ∧ u₁ ≠ ⊥) :
    intervalLength (l₁ - u₀) (u₁ - l₀) ≤ intervalLength l₀ u₀ + intervalLength l₁ u₁ := by
  by_cases hinf0 : l₀ = ⊥ ∨ u₀ = ⊤
  · rw [intervalLength_eq_top_of_bot_or_top h0 hinf0, top_add]; exact le_top
  · by_cases hinf1 : l₁ = ⊥ ∨ u₁ = ⊤
    · rw [intervalLength_eq_top_of_bot_or_top h1 hinf1, add_top]; exact le_top
    · push Not at hinf0 hinf1
      lift l₀ to ℝ using ⟨h0.2.1, hinf0.1⟩; lift u₀ to ℝ using ⟨hinf0.2, h0.2.2⟩
      lift l₁ to ℝ using ⟨h1.2.1, hinf1.1⟩; lift u₁ to ℝ using ⟨hinf1.2, h1.2.2⟩
      rw [← EReal.coe_sub, ← EReal.coe_sub, add_comm]; exact intervalLength_sub_interval

lemma ciDiff_set {n : ℕ} (ci₀ ci₁ : ConfidenceInterval n) (z : Fin n → RStar × RStar) :
    (ciDiff ci₀ ci₁).set z =
      {x : ℝ | ∃ a ∈ ci₀.set (fun i ↦ (z i).1), ∃ b ∈ ci₁.set (fun i ↦ (z i).2), x = b - a} := by
  rw [CausalConfidenceInterval.set_def, ConfidenceInterval.set_def, ConfidenceInterval.set_def]
  dsimp [ciDiff]
  split_ifs with h
  · exact intervalSet_minkowski_diff h.1 h.2
  · rw [intervalSet_top_left]; symm; rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨a, ha, b, hb, -⟩
    exact h ⟨nonempty_intervalSet_iff.mp ⟨a, ha⟩, nonempty_intervalSet_iff.mp ⟨b, hb⟩⟩

lemma ciDiff_length_le {n : ℕ} (ci₀ ci₁ : ConfidenceInterval n) (z : Fin n → RStar × RStar) :
    (ciDiff ci₀ ci₁).length z ≤
      ci₀.length (fun i ↦ (z i).1) + ci₁.length (fun i ↦ (z i).2) := by
  rw [CausalConfidenceInterval.length_def, ConfidenceInterval.length_def,
    ConfidenceInterval.length_def]
  dsimp [ciDiff]
  split_ifs with h
  · exact intervalLength_minkowski_diff_le h.1 h.2
  · rw [intervalLength_top_left]; exact zero_le

/-- Proposition `prop:ATE-upper-bound`: Minkowski difference of `(1 - α/2)` marginal intervals. -/
theorem prop_ATE_upper_bound {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)}
    {ci₀ ci₁ : ConfidenceInterval n}
    (hcov₀ : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
      ∀ M ∈ causalRealisableModel P q η, ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | (∫ x, x ∂(P.map Prod.fst)) ∈
          ci₀.set (fun i ↦ (z i).1)})
    (hcov₁ : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ q η, (q, η) ∈ I →
      ∀ M ∈ causalRealisableModel P q η, ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | (∫ x, x ∂(P.map Prod.snd)) ∈
          ci₁.set (fun i ↦ (z i).2)}) :
    ciDiff ci₀ ci₁ ∈ ciClassATE n α PSet I ∧
      ∀ z : Fin n → RStar × RStar,
        (ciDiff ci₀ ci₁).length z ≤
          ci₀.length (fun i ↦ (z i).1) + ci₁.length (fun i ↦ (z i).2) := by
  refine ⟨?_, fun z ↦ ciDiff_length_le ci₀ ci₁ z⟩
  rw [mem_ciClassATE_iff]
  intro P hP hPprob q η hqη M hM
  have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar × RStar) := Measure.pi fun _ : Fin n ↦ M
  let A₀ := {z : Fin n → RStar × RStar | (∫ x, x ∂(P.map Prod.fst)) ∈ ci₀.set (fun i ↦ (z i).1)}
  let A₁ := {z : Fin n → RStar × RStar | (∫ x, x ∂(P.map Prod.snd)) ∈ ci₁.set (fun i ↦ (z i).2)}
  have hsub : A₀ ∩ A₁ ⊆ {z | ate P ∈ (ciDiff ci₀ ci₁).set z} := by
    rintro z ⟨hz0, hz1⟩; rw [Set.mem_ofPred_eq, ciDiff_set]
    exact ⟨∫ x, x ∂(P.map Prod.fst), hz0, ∫ x, x ∂(P.map Prod.snd), hz1, rfl⟩
  have hm0 : MeasurableSet A₀ := measurable_coord_pi0 (ci₀.measurableSet_mem _)
  have hm1 : MeasurableSet A₁ := measurable_coord_pi1 (ci₁.measurableSet_mem _)
  by_cases hα1 : 1 ≤ α
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le
  · push Not at hα1
    by_cases hα0 : α < 0
    · exfalso
      have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - α / 2) :=
        ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact not_le_of_gt hgt ((hcov₀ P hP hPprob q η hqη M hM).trans (prob_le_one (μ := μ)))
    · push Not at hα0
      have hc : ∀ (A : Set (Fin n → RStar × RStar)), MeasurableSet A →
          ENNReal.ofReal (1 - α / 2) ≤ μ A → μ Aᶜ ≤ ENNReal.ofReal (α / 2) := fun A hA hle ↦ by
        rw [prob_compl_eq_one_sub hA]; refine tsub_le_iff_right.mpr ?_
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (α / 2) + ENNReal.ofReal (1 - α / 2) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith), show α / 2 + (1 - α / 2) = 1
                by ring, ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (α / 2) + μ A := by gcongr
      have hunion : μ (A₀ ∩ A₁)ᶜ ≤ ENNReal.ofReal α := by
        rw [Set.compl_inter]
        calc μ (A₀ᶜ ∪ A₁ᶜ) ≤ μ A₀ᶜ + μ A₁ᶜ := measure_union_le _ _
          _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) :=
              add_le_add (hc A₀ hm0 (hcov₀ P hP hPprob q η hqη M hM))
                (hc A₁ hm1 (hcov₁ P hP hPprob q η hqη M hM))
          _ = ENNReal.ofReal α := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith), show α / 2 + α / 2 = α by ring]
      have htot : μ (A₀ ∩ A₁) + μ (A₀ ∩ A₁)ᶜ = 1 := by
        rw [measure_add_measure_compl (hm0.inter hm1), measure_univ]
      have hsum : ENNReal.ofReal (1 - α) + μ (A₀ ∩ A₁)ᶜ ≤ μ (A₀ ∩ A₁) + μ (A₀ ∩ A₁)ᶜ := by
        rw [htot]; calc ENNReal.ofReal (1 - α) + μ (A₀ ∩ A₁)ᶜ
            ≤ ENNReal.ofReal (1 - α) + ENNReal.ofReal α := by gcongr
          _ = 1 := by rw [← ENNReal.ofReal_add (by linarith) hα0]; simp
      exact ((ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hsum).trans (measure_mono hsub)

private lemma pi_map_fst {n : ℕ} (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] :
    (Measure.pi fun _ : Fin n ↦ M).map (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).1) =
      Measure.pi fun _ : Fin n ↦ M.map Prod.fst := by
  have : IsProbabilityMeasure (M.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have _ : ∀ _ : Fin n, SigmaFinite (M.map Prod.fst) := fun _ ↦ inferInstance
  exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ M) (f := fun _ ↦ Prod.fst)
    (fun _ ↦ measurable_fst.aemeasurable)

private lemma pi_map_snd {n : ℕ} (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] :
    (Measure.pi fun _ : Fin n ↦ M).map (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).2) =
      Measure.pi fun _ : Fin n ↦ M.map Prod.snd := by
  have : IsProbabilityMeasure (M.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have _ : ∀ _ : Fin n, SigmaFinite (M.map Prod.snd) := fun _ ↦ inferInstance
  exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ M) (f := fun _ ↦ Prod.snd)
    (fun _ ↦ measurable_snd.aemeasurable)

/-- Corollary of `prop_ATE_upper_bound` for marginal nonparametric confidence intervals. -/
theorem ciDiff_mem_ciClassATE_of_marginals {n : ℕ} {α : ℝ}
    {PSet : Set (Measure (ℝ × ℝ))} {I E₀ E₁ : Set (ℝ × ℝ)} {ci₀ ci₁ : ConfidenceInterval n}
    (hE₀ : ∀ q η, (q, η) ∈ I → ((1 - η) * q, η) ∈ E₀)
    (hE₁ : ∀ q η, (q, η) ∈ I → ((1 - η) * (1 - q), η) ∈ E₁)
    (hci₀ : ci₀ ∈ ciClassNonparam n (α / 2)
      ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet) E₀)
    (hci₁ : ci₁ ∈ ciClassNonparam n (α / 2)
      ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet) E₁) :
    ciDiff ci₀ ci₁ ∈ ciClassATE n α PSet I := by
  refine (prop_ATE_upper_bound (ci₀ := ci₀) (ci₁ := ci₁) ?_ ?_).1
  · intro P hP hPprob q η hqη M hM
    have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
    have hP0prob : IsProbabilityMeasure (P.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hPprob
    have hcov := (mem_ciClassNonparam_iff.mp hci₀) (P.map Prod.fst) ⟨P, hP, rfl⟩ hP0prob
      ((1 - η) * q) η (hE₀ q η hqη) (M.map Prod.fst) (causalRealisableModel_map_fst hM)
    rw [← pi_map_fst M, Measure.map_apply measurable_coord_pi0 (ci₀.measurableSet_mem _)] at hcov
    exact hcov
  · intro P hP hPprob q η hqη M hM
    have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
    have hP1prob : IsProbabilityMeasure (P.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hPprob
    have hcov := (mem_ciClassNonparam_iff.mp hci₁) (P.map Prod.snd) ⟨P, hP, rfl⟩ hP1prob
      ((1 - η) * (1 - q)) η (hE₁ q η hqη) (M.map Prod.snd) (causalRealisableModel_map_snd hM)
    rw [← pi_map_snd M, Measure.map_apply measurable_coord_pi1 (ci₁.measurableSet_mem _)] at hcov
    exact hcov

end CausalCI

end Papers.arxiv_2609_28336
