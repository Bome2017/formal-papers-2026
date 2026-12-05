module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import Papers.arxiv_2609_34353.ClosureCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core-Only Rate-Distortion Decomposition Under Closure Fidelity

This module formalizes the rate-distortion characterization for ego-conditioned V2X perceptual
sources under deductive closure fidelity:

1. **V2X closure rate-distortion function (`v2xRateDistortionBits`, `v2xRateDistortionNat`)**:
   the single-letter rate-distortion function $R_{\mathrm{V2X}}(D)$ minimizing mutual information
   $I(S; \widehat{S})$ over discrete test channels
   $W : \mathcal{S} \to \mathrm{PMF}(\widehat{\mathcal{S}})$ whose expected closure distortion
   $\mathbb{E}[d_{\mathrm{V2X}}(S, \widehat{S} \mid \mathcal{S})]$ is at most $D$.
2. **Core-only rate decomposition (`core_only_rate_decomposition`)**: whenever
   $A \subseteq \mathcal{S}$ generates the same closure $\mathrm{cn}(A) = \mathrm{cn}(\mathcal{S})$
   and the reconstruction alphabet satisfies
   $\widehat{\mathcal{S}} \subseteq \mathrm{cn}(\mathcal{S})$,
   $$R_{\mathrm{V2X}}(D) = P_A R^{(A)}(D / P_A),$$
   with value $0$ when $P_A = P_S(A) = 0$ (and $0 \le D$).
3. **Zero-distortion core entropy rate (`core_only_zero_distortion_rate`)**: when additionally
   $P_A > 0$, every core statement $a \in A$ has a nonempty zero-distortion reconstruction set
   $\mathcal{R}_0(a) \subseteq \widehat{\mathcal{S}}$, and distinct core statements have disjoint
   zero-distortion reconstruction sets,
   $$R_{\mathrm{V2X}}(0) = P_A H(\pi_A).$$
4. **Concrete V2X witness (`v2xExample_zero_distortion_rate`)**: evaluates
   $R_{\mathrm{V2X}}(0) = 2/3$ bits on the uniform three-statement V2X perceptual source whose
   irredundant core has cardinality $2$.

## Main declarations

- `Papers.«arxiv-2609.34353».rateDistortionBits`,
  `Papers.«arxiv-2609.34353».rateDistortion_eq_log_two_mul_rateDistortionBits`
- `Papers.«arxiv-2609.34353».v2xDistortion`, `Papers.«arxiv-2609.34353».v2xRateDistortionNat`,
  `Papers.«arxiv-2609.34353».v2xRateDistortionBits`
- `Papers.«arxiv-2609.34353».coreMass`, `Papers.«arxiv-2609.34353».coreCondPMF`,
  `Papers.«arxiv-2609.34353».v2xCoreDistortion`,
  `Papers.«arxiv-2609.34353».v2xCoreRateDistortionNat`,
  `Papers.«arxiv-2609.34353».v2xCoreRateDistortionBits`,
  `Papers.«arxiv-2609.34353».coreScaledRateDistortionBits`
- `Papers.«arxiv-2609.34353».core_only_rate_decomposition_of_pos`,
  `Papers.«arxiv-2609.34353».core_only_rate_decomposition`,
  `Papers.«arxiv-2609.34353».core_only_rate_decomposition_irredundantCore`
- `Papers.«arxiv-2609.34353».zeroDistortionSet`,
  `Papers.«arxiv-2609.34353».core_only_zero_distortion_rate_nat`,
  `Papers.«arxiv-2609.34353».core_only_zero_distortion_rate`,
  `Papers.«arxiv-2609.34353».v2xExample_zero_distortion_rate`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Section 3.1):
- `\label{thm:core-rate}` and `\label{eq:core-rate}`: `v2xRateDistortionBits`, `coreMass`,
  `coreCondPMF`, `v2xCoreRateDistortionBits`, `coreScaledRateDistortionBits`,
  `core_only_rate_decomposition_of_pos`, `core_only_rate_decomposition`,
  `core_only_rate_decomposition_irredundantCore`, `zeroDistortionSet`,
  `core_only_zero_distortion_rate_nat`, `core_only_zero_distortion_rate`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34353

section BitsConversion

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Base-2 discrete rate-distortion function (in bits), obtained by dividing the natural-base
rate-distortion function `rateDistortion p d D` by `Real.log 2`. -/
def rateDistortionBits (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  rateDistortion p d D / Real.log 2

/-- Definitional unfolding of `rateDistortionBits`. -/
lemma rateDistortionBits_def (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    rateDistortionBits p d D = rateDistortion p d D / Real.log 2 := rfl

/-- Natural-base `rateDistortion` equals `Real.log 2 * rateDistortionBits`. -/
theorem rateDistortion_eq_log_two_mul_rateDistortionBits (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    rateDistortion p d D = Real.log 2 * rateDistortionBits p d D := by
  rw [rateDistortionBits_def, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']

/-- Nonnegativity of `rateDistortionBits` whenever `rdFeasibleChannels p d D` is nonempty. -/
theorem rateDistortionBits_nonneg {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    0 ≤ rateDistortionBits p d D :=
  div_nonneg (rateDistortion_nonneg hne) (Real.log_pos (by norm_num)).le

/-- Any feasible test channel `W ∈ rdFeasibleChannels p d D` bounds `rateDistortionBits p d D`
from above by `channelMutualInfo p W`. -/
theorem rateDistortionBits_le_of_mem_rdFeasibleChannels {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels p d D) :
    rateDistortionBits p d D ≤ channelMutualInfo p W := by
  rw [rateDistortionBits_def,
    div_le_iff₀' (Real.log_pos (by norm_num)),
    ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  exact rateDistortion_le_of_mem_rdFeasibleChannels hW

end BitsConversion

section CoreMass

variable {𝕊 : Type*}

/-- Total probability mass $P_A = P_S(A) = \sum_{a \in A} P_S(a)$ assigned to a subset `A ⊆ S`. -/
def coreMass (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) : ℝ :=
  ∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal

/-- Definitional unfolding of `coreMass`. -/
lemma coreMass_def (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) :
    coreMass S pS A hAS = ∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal := rfl

private lemma sum_subtype_split {S A : Finset 𝕊} (hAS : A ⊆ S) (f : S → ℝ)
    [DecidablePred (fun s : S ↦ s.1 ∈ A)] :
    (∑ s : S, f s) =
      (∑ a : A, f ⟨a.1, hAS a.2⟩) +
        (∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)), f j.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S ↦ s.1 ∈ A)]
  congr 1
  · rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s : S ↦ s.1 ∈ A)) f]
    let e : A ≃ (Finset.univ.filter (fun s : S ↦ s.1 ∈ A)) :=
      { toFun := fun a ↦ ⟨⟨a.1, hAS a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
        invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.1 j.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact (Fintype.sum_equiv e (fun a : A ↦ f ⟨a.1, hAS a.2⟩) (fun j ↦ f j.1)
      (fun _ ↦ rfl)).symm
  · exact (Finset.sum_coe_sort (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)) f).symm

/-- Core probability mass is always nonnegative: `0 ≤ coreMass S pS A hAS`. -/
theorem coreMass_nonneg (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) :
    0 ≤ coreMass S pS A hAS :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Core probability mass never exceeds `1`: `coreMass S pS A hAS ≤ 1`. -/
theorem coreMass_le_one (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) :
    coreMass S pS A hAS ≤ 1 := by
  classical
  have hsplit := sum_subtype_split hAS (fun s : S ↦ (pS s).toReal)
  rw [pS.sum_toReal_eq_one, ← coreMass_def] at hsplit
  have hcomp_nn : 0 ≤ ∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)), (pS j.1).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  linarith

/-- Conditional source distribution $\pi_A = P_S(\cdot \mid A)$ on `A` when $P_A > 0$. -/
def coreCondPMF (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S)
    (hPA : 0 < coreMass S pS A hAS) : PMF A :=
  PMF.ofFintype (fun a : A ↦ ENNReal.ofReal ((pS ⟨a.1, hAS a.2⟩).toReal / coreMass S pS A hAS))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        div_nonneg ENNReal.toReal_nonneg hPA.le)]
      have hsum : (∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal / coreMass S pS A hAS) = 1 := by
        rw [← Finset.sum_div, ← coreMass_def, div_self hPA.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Pointwise evaluation of `(coreCondPMF S pS A hAS hPA a).toReal`. -/
@[simp, grind =]
lemma toReal_coreCondPMF_apply (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S)
    (hPA : 0 < coreMass S pS A hAS) (a : A) :
    (coreCondPMF S pS A hAS hPA a).toReal =
      (pS ⟨a.1, hAS a.2⟩).toReal / coreMass S pS A hAS := by
  rw [coreCondPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hPA.le)]

private lemma coreMass_mul_toReal_coreCondPMF (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS) (a : A) :
    coreMass S pS A hAS * (coreCondPMF S pS A hAS hPA a).toReal =
      (pS ⟨a.1, hAS a.2⟩).toReal := by
  rw [toReal_coreCondPMF_apply, mul_div_cancel₀ _ hPA.ne']

private lemma channelOutputPMF_extend_core (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS) (SHat : Finset 𝕊)
    (W_A : DiscreteChannel A SHat) [DecidablePred (fun s : S ↦ s.1 ∈ A)] :
    let π_A := coreCondPMF S pS A hAS hPA
    let W : DiscreteChannel S SHat := fun s ↦
      if hs : s.1 ∈ A then W_A ⟨s.1, hs⟩ else channelOutputPMF π_A W_A
    channelOutputPMF pS W = channelOutputPMF π_A W_A := by
  intro π_A W
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF pS W).apply_ne_top y)
    ((channelOutputPMF π_A W_A).apply_ne_top y),
    toReal_channelOutputPMF_apply,
    sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * (W s y).toReal)]
  have hA_sum :
      (∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal * (W ⟨a.1, hAS a.2⟩ y).toReal) =
        coreMass S pS A hAS * (channelOutputPMF π_A W_A y).toReal := by
    rw [toReal_channelOutputPMF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hW_a : W ⟨a.1, hAS a.2⟩ = W_A a := by
      dsimp only [W]
      exact dite_eq_left a.2
    rw [hW_a, ← mul_assoc, coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a]
  have hcomp_sum :
      (∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)),
        (pS j.1).toReal * (W j.1 y).toReal) =
        (1 - coreMass S pS A hAS) * (channelOutputPMF π_A W_A y).toReal := by
    have hW_j : ∀ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)),
        W j.1 y = channelOutputPMF π_A W_A y := fun j ↦ by
      have hj_not : j.1.1 ∉ A := (Finset.mem_filter.1 j.2).2
      have hWj : W j.1 = channelOutputPMF π_A W_A := by
        dsimp only [W]
        exact dite_eq_right hj_not
      rw [hWj]
    simp_rw [hW_j, ← Finset.sum_mul]
    congr 1
    have hsplit := sum_subtype_split hAS (fun s : S ↦ (pS s).toReal)
    rw [pS.sum_toReal_eq_one, ← coreMass_def] at hsplit
    linarith
  rw [hA_sum, hcomp_sum]
  ring

private lemma channelMutualInfoNat_extend_core (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS) (SHat : Finset 𝕊)
    (W_A : DiscreteChannel A SHat) [DecidablePred (fun s : S ↦ s.1 ∈ A)] :
    let π_A := coreCondPMF S pS A hAS hPA
    let W : DiscreteChannel S SHat := fun s ↦
      if hs : s.1 ∈ A then W_A ⟨s.1, hs⟩ else channelOutputPMF π_A W_A
    channelMutualInfoNat pS W = coreMass S pS A hAS * channelMutualInfoNat π_A W_A := by
  intro π_A W
  have hout := channelOutputPMF_extend_core S pS A hAS hPA SHat W_A
  dsimp only [π_A, W] at hout
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
    sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * pmfShannonEntropyReal (W s))]
  have hA_ent :
      (∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal * pmfShannonEntropyReal (W ⟨a.1, hAS a.2⟩)) =
        coreMass S pS A hAS *
          ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hW_a : W ⟨a.1, hAS a.2⟩ = W_A a := by
      dsimp only [W]
      exact dite_eq_left a.2
    rw [hW_a, ← mul_assoc, coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a]
  have hcomp_ent :
      (∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)),
        (pS j.1).toReal * pmfShannonEntropyReal (W j.1)) =
        (1 - coreMass S pS A hAS) * pmfShannonEntropyReal (channelOutputPMF π_A W_A) := by
    have hW_j : ∀ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)),
        W j.1 = channelOutputPMF π_A W_A := fun j ↦ by
      have hj_not : j.1.1 ∉ A := (Finset.mem_filter.1 j.2).2
      dsimp only [W]
      exact dite_eq_right hj_not
    simp_rw [hW_j, ← Finset.sum_mul]
    congr 1
    have hsplit := sum_subtype_split hAS (fun s : S ↦ (pS s).toReal)
    rw [pS.sum_toReal_eq_one, ← coreMass_def] at hsplit
    linarith
  rw [hA_ent, hcomp_ent]
  ring

private lemma coreMass_mul_channelMutualInfoNat_le (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS) (SHat : Finset 𝕊)
    (W : DiscreteChannel S SHat) :
    coreMass S pS A hAS *
        channelMutualInfoNat (coreCondPMF S pS A hAS hPA) (fun a : A ↦ W ⟨a.1, hAS a.2⟩) ≤
      channelMutualInfoNat pS W := by
  classical
  let π_A := coreCondPMF S pS A hAS hPA
  let W_A : DiscreteChannel A SHat := fun a ↦ W ⟨a.1, hAS a.2⟩
  let P_A := coreMass S pS A hAS
  let J : Finset S := Finset.univ.filter (fun s : S ↦ s.1 ∉ A)
  let P_J : ℝ := ∑ j : J, (pS j.1).toReal
  have hsplit_one := sum_subtype_split hAS (fun s : S ↦ (pS s).toReal)
  rw [pS.sum_toReal_eq_one, ← coreMass_def] at hsplit_one
  have hPJ_nn : 0 ≤ P_J := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hA_ent :
      (∑ a : A, (pS ⟨a.1, hAS a.2⟩).toReal * pmfShannonEntropyReal (W ⟨a.1, hAS a.2⟩)) =
        P_A * ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a]
  rcases eq_or_lt_of_le hPJ_nn with hPJ0 | hPJ_pos
  · have hj_zero : ∀ j : J, (pS j.1).toReal = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1 hPJ0.symm
      exact fun j ↦ hall j (Finset.mem_univ j)
    have hPA1 : P_A = 1 := by
      change coreMass S pS A hAS = 1
      change 1 = coreMass S pS A hAS + P_J at hsplit_one
      linarith
    have hout_eq : channelOutputPMF pS W = channelOutputPMF π_A W_A := by
      ext y
      rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF pS W).apply_ne_top y)
        ((channelOutputPMF π_A W_A).apply_ne_top y),
        toReal_channelOutputPMF_apply,
        sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * (W s y).toReal),
        toReal_channelOutputPMF_apply]
      have hcomp0 : (∑ j : J, (pS j.1).toReal * (W j.1 y).toReal) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hj_zero j, zero_mul]
      rw [hcomp0, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hPA1' : coreMass S pS A hAS = 1 := hPA1
      rw [← coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a, hPA1', one_mul]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout_eq,
      sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * pmfShannonEntropyReal (W s)), hA_ent]
    have hcomp_ent0 :
        (∑ j : J, (pS j.1).toReal * pmfShannonEntropyReal (W j.1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hj_zero j, zero_mul]
    rw [hcomp_ent0, add_zero]
    change P_A * (pmfShannonEntropyReal (channelOutputPMF π_A W_A) -
        ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a)) ≤
      pmfShannonEntropyReal (channelOutputPMF π_A W_A) -
        P_A * ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a)
    rw [hPA1, one_mul, one_mul]
  · let π_J : PMF J := PMF.ofFintype (fun j : J ↦ ENNReal.ofReal ((pS j.1).toReal / P_J)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hPJ_pos.le)]
      have hsum : (∑ j : J, (pS j.1).toReal / P_J) = 1 := by
        rw [← Finset.sum_div]
        exact div_self hPJ_pos.ne'
      rw [hsum, ENNReal.ofReal_one])
    let W_J : DiscreteChannel J SHat := fun j ↦ W j.1
    have hπJ_toReal : ∀ j : J, (π_J j).toReal = (pS j.1).toReal / P_J := fun j ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hPJ_pos.le)]
    let a_nn : ℝ≥0 := ⟨P_A, hPA.le⟩
    let b_nn : ℝ≥0 := ⟨P_J, hPJ_pos.le⟩
    have hab : a_nn + b_nn = 1 := Subtype.ext (by
      change P_A + P_J = 1
      change 1 = P_A + P_J at hsplit_one
      linarith)
    have hout_mix :
        channelOutputPMF pS W = (channelOutputPMF π_A W_A).mix hab (channelOutputPMF π_J W_J) := by
      ext y
      rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF pS W).apply_ne_top y)
        (((channelOutputPMF π_A W_A).mix hab (channelOutputPMF π_J W_J)).apply_ne_top y),
        toReal_channelOutputPMF_apply,
        sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * (W s y).toReal),
        PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ((channelOutputPMF π_A W_A).apply_ne_top y))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((channelOutputPMF π_J W_J).apply_ne_top y)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (pS ⟨a.1, hAS a.2⟩).toReal * (W ⟨a.1, hAS a.2⟩ y).toReal =
          P_A * ((π_A a).toReal * (W_A a y).toReal)
        rw [← mul_assoc, coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (pS j.1).toReal * (W j.1 y).toReal =
          P_J * ((π_J j).toReal * (W_J j y).toReal)
        rw [← mul_assoc, hπJ_toReal j, mul_div_cancel₀ _ hPJ_pos.ne']
    have hconc := add_mul_pmfShannonEntropyReal_le_mix hab
      (channelOutputPMF π_A W_A) (channelOutputPMF π_J W_J)
    rw [← hout_mix] at hconc
    have hJ_ent :
        (∑ j : J, (pS j.1).toReal * pmfShannonEntropyReal (W j.1)) =
          P_J * ∑ j : J, (π_J j).toReal * pmfShannonEntropyReal (W_J j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, hπJ_toReal j, mul_div_cancel₀ _ hPJ_pos.ne']
    have hmiJ_nn : 0 ≤ channelMutualInfoNat π_J W_J := channelMutualInfoNat_nonneg π_J W_J
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal] at hmiJ_nn
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      sum_subtype_split hAS (fun s : S ↦ (pS s).toReal * pmfShannonEntropyReal (W s)),
      hA_ent, hJ_ent]
    have hPJ_mul : 0 ≤ P_J * (pmfShannonEntropyReal (channelOutputPMF π_J W_J) -
        ∑ j : J, (π_J j).toReal * pmfShannonEntropyReal (W_J j)) :=
      mul_nonneg hPJ_pos.le hmiJ_nn
    change P_A * pmfShannonEntropyReal (channelOutputPMF π_A W_A) +
        P_J * pmfShannonEntropyReal (channelOutputPMF π_J W_J) ≤
      pmfShannonEntropyReal (channelOutputPMF pS W) at hconc
    change P_A * (pmfShannonEntropyReal (channelOutputPMF π_A W_A) -
        ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a)) ≤
      pmfShannonEntropyReal (channelOutputPMF pS W) -
        (P_A * ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W_A a) +
          P_J * ∑ j : J, (π_J j).toReal * pmfShannonEntropyReal (W_J j))
    linarith

end CoreMass

section OffCoreZeroReduction

variable {𝕊 : Type*}

private lemma expectedDistortion_eq_coreMass_mul_of_off_core_zero
    {S A SHat : Finset 𝕊} (hAS : A ⊆ S) {d : S → SHat → ℝ}
    (hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → d s y = 0)
    (pS : PMF S) (hPA : 0 < coreMass S pS A hAS) (W : DiscreteChannel S SHat) :
    expectedDistortion pS W d =
      coreMass S pS A hAS *
        expectedDistortion (coreCondPMF S pS A hAS hPA) (fun a : A ↦ W ⟨a.1, hAS a.2⟩)
          (fun a y ↦ d ⟨a.1, hAS a.2⟩ y) := by
  classical
  rw [expectedDistortion_def,
    sum_subtype_split hAS (fun s : S ↦
      ∑ y : SHat, (pS s).toReal * (W s y).toReal * d s y)]
  have hcomp_zero :
      (∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)),
        ∑ y : SHat, (pS j.1).toReal * (W j.1 y).toReal * d j.1 y) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [hoff j.1 y (Finset.mem_filter.1 j.2).2, mul_zero]
  rw [hcomp_zero, add_zero, expectedDistortion_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, coreMass_mul_toReal_coreCondPMF S pS A hAS hPA a]

/-- General natural-base rate-distortion decomposition when distortion vanishes off `A ⊆ S` and
`P_A > 0`. -/
theorem rateDistortionNat_eq_of_off_core_zero_of_pos (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (SHat : Finset 𝕊) {d : S → SHat → ℝ}
    (hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → d s y = 0)
    (D : ℝ) (hPA : 0 < coreMass S pS A hAS) :
    rateDistortion pS d D =
      coreMass S pS A hAS *
        rateDistortion (coreCondPMF S pS A hAS hPA) (fun a y ↦ d ⟨a.1, hAS a.2⟩ y)
          (D / coreMass S pS A hAS) := by
  classical
  let π_A := coreCondPMF S pS A hAS hPA
  let d_A : A → SHat → ℝ := fun a y ↦ d ⟨a.1, hAS a.2⟩ y
  let P_A := coreMass S pS A hAS
  have hfeas_iff : ∀ W : DiscreteChannel S SHat,
      W ∈ rdFeasibleChannels pS d D ↔
        (fun a : A ↦ W ⟨a.1, hAS a.2⟩) ∈ rdFeasibleChannels π_A d_A (D / P_A) := fun W ↦ by
    rw [mem_rdFeasibleChannels_iff, mem_rdFeasibleChannels_iff,
      expectedDistortion_eq_coreMass_mul_of_off_core_zero hAS hoff pS hPA W,
      ← le_div_iff₀' hPA]
  by_cases hne_A : (rdFeasibleChannels π_A d_A (D / P_A)).Nonempty
  · have hne_S : (rdFeasibleChannels pS d D).Nonempty := by
      obtain ⟨W_A, hW_A⟩ := hne_A
      let W : DiscreteChannel S SHat := fun s ↦
        if hs : s.1 ∈ A then W_A ⟨s.1, hs⟩ else channelOutputPMF π_A W_A
      refine ⟨W, (hfeas_iff W).2 ?_⟩
      have hres : (fun a : A ↦ W ⟨a.1, hAS a.2⟩) = W_A := by
        funext a
        dsimp only [W]
        exact dite_eq_left a.2
      rwa [hres]
    refine le_antisymm ?_ ?_
    · have hle_div : rateDistortion pS d D / P_A ≤ rateDistortion π_A d_A (D / P_A) := by
        rw [rateDistortion_def]
        refine le_csInf (hne_A.image _) ?_
        rintro _ ⟨W_A, hW_A, rfl⟩
        rw [div_le_iff₀' hPA]
        let W : DiscreteChannel S SHat := fun s ↦
          if hs : s.1 ∈ A then W_A ⟨s.1, hs⟩ else channelOutputPMF π_A W_A
        have hres : (fun a : A ↦ W ⟨a.1, hAS a.2⟩) = W_A := by
          funext a
          dsimp only [W]
          exact dite_eq_left a.2
        have hW_feas : W ∈ rdFeasibleChannels pS d D := (hfeas_iff W).2 (by rwa [hres])
        have hmi_eq := channelMutualInfoNat_extend_core S pS A hAS hPA SHat W_A
        exact (rateDistortion_le_of_mem_rdFeasibleChannels hW_feas).trans_eq hmi_eq
      exact (div_le_iff₀' hPA).1 hle_div
    · rw [rateDistortion_def]
      refine le_csInf (hne_S.image _) ?_
      rintro _ ⟨W, hW, rfl⟩
      have hW_A : (fun a : A ↦ W ⟨a.1, hAS a.2⟩) ∈ rdFeasibleChannels π_A d_A (D / P_A) :=
        (hfeas_iff W).1 hW
      exact (mul_le_mul_of_nonneg_left
        (rateDistortion_le_of_mem_rdFeasibleChannels hW_A) hPA.le).trans
        (coreMass_mul_channelMutualInfoNat_le S pS A hAS hPA SHat W)
  · have hempty_A : rdFeasibleChannels π_A d_A (D / P_A) = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 hne_A
    have hempty_S : rdFeasibleChannels pS d D = ∅ := by
      ext W
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hW
      have hW_A := (hfeas_iff W).1 hW
      rw [hempty_A] at hW_A
      exact hW_A
    rw [rateDistortion_def, rateDistortion_def, hempty_S, hempty_A, Set.image_empty,
      Set.image_empty, Real.sInf_empty, mul_zero]

/-- General base-2 rate-distortion decomposition when distortion vanishes off `A ⊆ S` and
`0 ≤ D`. -/
theorem rateDistortionBits_eq_scaled_of_off_core_zero (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (SHat : Finset 𝕊) {d : S → SHat → ℝ}
    (hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → d s y = 0) {D : ℝ} (hD : 0 ≤ D) :
    rateDistortionBits pS d D =
      if hPA : 0 < coreMass S pS A hAS then
        coreMass S pS A hAS *
          rateDistortionBits (coreCondPMF S pS A hAS hPA) (fun a y ↦ d ⟨a.1, hAS a.2⟩ y)
            (D / coreMass S pS A hAS)
      else 0 := by
  classical
  by_cases hPA : 0 < coreMass S pS A hAS
  · rw [dite_eq_left hPA, rateDistortionBits_def, rateDistortionBits_def,
      rateDistortionNat_eq_of_off_core_zero_of_pos S pS A hAS SHat hoff D hPA, mul_div_assoc]
  · rw [dite_eq_right hPA]
    have hPA0 : coreMass S pS A hAS = 0 :=
      le_antisymm (not_lt.1 hPA) (coreMass_nonneg S pS A hAS)
    rcases SHat.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · have hempty : rdFeasibleChannels pS d D = ∅ := by
        ext W
        simp only [Set.mem_empty_iff_false, iff_false]
        intro _
        obtain ⟨s₀, _⟩ := pS.support_nonempty
        obtain ⟨y, _⟩ := (W s₀).support_nonempty
        exact Finset.notMem_empty y.1 y.2
      rw [rateDistortionBits_def, rateDistortion_def, hempty, Set.image_empty, Real.sInf_empty,
        zero_div]
    · let W₀ : DiscreteChannel S SHat := fun _ ↦ PMF.pure ⟨y₀, hy₀⟩
      have hA_zero : ∀ a : A, (pS ⟨a.1, hAS a.2⟩).toReal = 0 := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1 hPA0
        exact fun a ↦ hall a (Finset.mem_univ a)
      have hfeas : W₀ ∈ rdFeasibleChannels pS d D := by
        rw [mem_rdFeasibleChannels_iff, expectedDistortion_def,
          sum_subtype_split hAS (fun s : S ↦
            ∑ y : SHat, (pS s).toReal * (W₀ s y).toReal * d s y)]
        have h1 : (∑ a : A, ∑ y : SHat,
            (pS ⟨a.1, hAS a.2⟩).toReal * (W₀ ⟨a.1, hAS a.2⟩ y).toReal *
              d ⟨a.1, hAS a.2⟩ y) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ by
            rw [hA_zero a, zero_mul, zero_mul]
        have h2 : (∑ j : (Finset.univ.filter (fun s : S ↦ s.1 ∉ A)), ∑ y : SHat,
            (pS j.1).toReal * (W₀ j.1 y).toReal * d j.1 y) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ by
            rw [hoff j.1 y (Finset.mem_filter.1 j.2).2, mul_zero]
        rw [h1, h2, add_zero]
        exact hD
      have hmi0 : channelMutualInfo pS W₀ = 0 := by
        have hout : channelOutputPMF pS W₀ = PMF.pure ⟨y₀, hy₀⟩ := by
          ext y
          simp only [channelOutputPMF_def, W₀, PMF.bind_const]
        rw [channelMutualInfo_def, hout]
        simp [W₀, pmfShannonEntropyReal_pure]
      refine le_antisymm ?_ (rateDistortionBits_nonneg ⟨W₀, hfeas⟩)
      rw [← hmi0]
      exact rateDistortionBits_le_of_mem_rdFeasibleChannels hfeas

/-- **General natural-base zero-distortion core entropy rate**: when `d ≥ 0` vanishes off `A ⊆ S`,
`P_A > 0`, every `a ∈ A` has a zero-distortion representative in `R0 a ⊆ SHat`, and distinct core
elements have disjoint zero-distortion sets `R0 a`,
$R_{\mathrm{nat}}(0) = P_A H_{\mathrm{nat}}(\pi_A)$. -/
theorem rateDistortionNat_zero_eq_of_off_core_zero (S : Finset 𝕊) (pS : PMF S) (A : Finset 𝕊)
    (hAS : A ⊆ S) (SHat : Finset 𝕊) {d : S → SHat → ℝ}
    (hnn : ∀ (s : S) (y : SHat), 0 ≤ d s y)
    (hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → d s y = 0)
    (hPA : 0 < coreMass S pS A hAS)
    (R0 : 𝕊 → Finset 𝕊)
    (hR0_sub : ∀ a ∈ A, R0 a ⊆ SHat)
    (hR0_zero : ∀ a ∈ A, ∀ y ∈ R0 a, ∀ (ha : a ∈ S) (hy : y ∈ SHat), d ⟨a, ha⟩ ⟨y, hy⟩ = 0)
    (hR0_of_zero : ∀ (a : A) (y : SHat), d ⟨a.1, hAS a.2⟩ y = 0 → y.1 ∈ R0 a.1)
    (hrep : ∀ a ∈ A, (R0 a).Nonempty)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (R0 a₁) (R0 a₂)) :
    rateDistortion pS d 0 =
      coreMass S pS A hAS * pmfShannonEntropyReal (coreCondPMF S pS A hAS hPA) := by
  classical
  let π_A := coreCondPMF S pS A hAS hPA
  let d_A : A → SHat → ℝ := fun a y ↦ d ⟨a.1, hAS a.2⟩ y
  rw [rateDistortionNat_eq_of_off_core_zero_of_pos S pS A hAS SHat hoff 0 hPA, zero_div]
  congr 1
  have hf_exists : ∀ a : A, ∃ y : SHat, d ⟨a.1, hAS a.2⟩ y = 0 := fun a ↦ by
    obtain ⟨sHat, hsHat⟩ := hrep a.1 a.2
    have hySHat : sHat ∈ SHat := hR0_sub a.1 a.2 hsHat
    exact ⟨⟨sHat, hySHat⟩, hR0_zero a.1 a.2 sHat hsHat (hAS a.2) hySHat⟩
  let f : A → SHat := fun a ↦ Classical.choose (hf_exists a)
  have hf_spec : ∀ a : A, d ⟨a.1, hAS a.2⟩ (f a) = 0 := fun a ↦
    Classical.choose_spec (hf_exists a)
  have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
    by_contra hne
    have h1 : (f a₁).1 ∈ R0 a₁.1 := hR0_of_zero a₁ (f a₁) (hf_spec a₁)
    have h2 : (f a₁).1 ∈ R0 a₂.1 := by
      rw [congrArg Subtype.val heq]
      exact hR0_of_zero a₂ (f a₂) (hf_spec a₂)
    exact Finset.disjoint_left.1
      (hdisj a₁.1 a₁.2 a₂.1 a₂.2 (fun h ↦ hne (Subtype.ext h))) h1 h2
  let W₀ : DiscreteChannel A SHat := fun a ↦ PMF.pure (f a)
  have hW₀_feas : W₀ ∈ rdFeasibleChannels π_A d_A 0 := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def]
    refine le_of_eq (Finset.sum_eq_zero fun a _ ↦ ?_)
    rw [Finset.sum_eq_single (f a)]
    · simp [W₀, d_A, hf_spec a]
    · intro y _ hy
      simp [W₀, PMF.pure_apply, hy]
    · intro hfa
      exact False.elim (hfa (Finset.mem_univ (f a)))
  have hW₀_mi : channelMutualInfoNat π_A W₀ = pmfShannonEntropyReal π_A := by
    have hout : channelOutputPMF π_A W₀ = π_A.map f := by
      ext y
      simp [channelOutputPMF_def, W₀, PMF.map]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
      pmfShannonEntropyReal_map_of_injective π_A hf_inj]
    simp [W₀, pmfShannonEntropyReal_pure]
  refine le_antisymm ?_ ?_
  · exact (rateDistortion_zero_le hW₀_feas).trans_eq hW₀_mi
  · rw [rateDistortion_def]
    have hne₀ : (rdFeasibleChannels π_A d_A 0).Nonempty := ⟨W₀, hW₀_feas⟩
    refine le_csInf (hne₀.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def] at hW
    have hterm_nn : ∀ a : A, ∀ y : SHat,
        0 ≤ (π_A a).toReal * (W a y).toReal * d_A a y := fun a y ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hnn ⟨a.1, hAS a.2⟩ y)
    have hterm_zero : ∀ a : A, ∀ y : SHat,
        (π_A a).toReal * (W a y).toReal * d_A a y = 0 := fun a y ↦ by
      have h1 : (π_A a).toReal * (W a y).toReal * d_A a y ≤
          ∑ y' : SHat, (π_A a).toReal * (W a y').toReal * d_A a y' :=
        Finset.single_le_sum (fun y' _ ↦ hterm_nn a y') (Finset.mem_univ y)
      have h2 : (∑ y' : SHat, (π_A a).toReal * (W a y').toReal * d_A a y') ≤ 0 :=
        (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun y' _ ↦ hterm_nn a' y')
          (Finset.mem_univ a)).trans hW
      exact le_antisymm (h1.trans h2) (hterm_nn a y)
    have hA_ne : Nonempty A := by
      rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · exfalso
        have h0 : coreMass S pS ∅ hAS = 0 := by simp [coreMass_def]
        linarith
      · exact ⟨⟨a₀, ha₀⟩⟩
    obtain ⟨a_def⟩ := hA_ne
    let g : SHat → A := fun y ↦
      if hy : ∃ a : A, d ⟨a.1, hAS a.2⟩ y = 0 then Classical.choose hy else a_def
    have hg_supp : ∀ (a : A) (y : SHat), g y ≠ a → (π_A a).toReal * (W a y).toReal = 0 :=
      fun a y hne ↦ by
        by_contra hmul
        have hπ_ne : (π_A a).toReal ≠ 0 := left_ne_zero_of_mul hmul
        have hW_ne : (W a y).toReal ≠ 0 := right_ne_zero_of_mul hmul
        have hd0 : d ⟨a.1, hAS a.2⟩ y = 0 := by
          have ht := hterm_zero a y
          rw [mul_assoc] at ht
          exact (mul_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left hπ_ne)).resolve_left hW_ne
        have hex : ∃ a' : A, d ⟨a'.1, hAS a'.2⟩ y = 0 := ⟨a, hd0⟩
        have hgy : g y = Classical.choose hex := dite_eq_left hex
        have hgy_d0 : d ⟨(g y).1, hAS (g y).2⟩ y = 0 := by
          rw [hgy]
          exact Classical.choose_spec hex
        by_cases hga : g y = a
        · exact hne hga
        · have h1 : y.1 ∈ R0 (g y).1 := hR0_of_zero (g y) y hgy_d0
          have h2 : y.1 ∈ R0 a.1 := hR0_of_zero a y hd0
          exact Finset.disjoint_left.1
            (hdisj (g y).1 (g y).2 a.1 a.2 (fun h ↦ hga (Subtype.ext h))) h1 h2
    let q_A : PMF SHat := channelOutputPMF π_A W
    have hmap_g : q_A.map g = π_A := by
      ext a
      rw [← ENNReal.toReal_eq_toReal_iff' ((q_A.map g).apply_ne_top a) (π_A.apply_ne_top a),
        PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ by
          split_ifs
          · exact q_A.apply_ne_top y
          · exact ENNReal.zero_ne_top),
        ← mul_one (π_A a).toReal, ← (W a).sum_toReal_eq_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hgy : a = g y
      · rw [ite_eq_left hgy]
        subst hgy
        rw [toReal_channelOutputPMF_apply, Finset.sum_eq_single (g y)]
        · intro a' _ ha'
          exact hg_supp a' y (Ne.symm ha')
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ (g y)))
      · rw [ite_eq_right hgy, ENNReal.toReal_zero]
        exact (hg_supp a y (Ne.symm hgy)).symm
    have hgroup := pmfShannonEntropyReal_grouping q_A g
    have hmap_ent : pmfShannonEntropyReal (q_A.map g) = pmfShannonEntropyReal π_A := by
      rw [hmap_g]
    have hcond_sum :
        (∑ a : A, if ha : (q_A.map g) a ≠ 0 then
          ((q_A.map g) a).toReal * pmfShannonEntropyReal (q_A.fiberCond g a ha) else 0) =
          ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : (q_A.map g) a ≠ 0
      · rw [dite_eq_left ha]
        have hπ_ne : π_A a ≠ 0 := by rwa [← hmap_g]
        have hπ_tr_ne : (π_A a).toReal ≠ 0 :=
          (ENNReal.toReal_pos hπ_ne (π_A.apply_ne_top a)).ne'
        have hfib_eq : q_A.fiberCond g a ha = W a := by
          ext y
          rw [← ENNReal.toReal_eq_toReal_iff' ((q_A.fiberCond g a ha).apply_ne_top y)
            ((W a).apply_ne_top y), PMF.fiberCond_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
          by_cases hgy : g y = a
          · have hmem : y ∈ g ⁻¹' {a} := hgy
            rw [Set.indicator_of_mem hmem]
            have hq_val : (q_A y).toReal = (π_A a).toReal * (W a y).toReal := by
              rw [toReal_channelOutputPMF_apply, Finset.sum_eq_single a]
              · intro a' _ ha'
                exact hg_supp a' y (hgy ▸ Ne.symm ha')
              · intro hmem'
                exact False.elim (hmem' (Finset.mem_univ a))
            have hmap_val : ((q_A.map g) a).toReal = (π_A a).toReal := by rw [hmap_g]
            rw [hq_val, hmap_val, mul_right_comm, mul_inv_cancel₀ hπ_tr_ne, one_mul]
          · have hnotMem : y ∉ g ⁻¹' {a} := hgy
            rw [Set.indicator_of_notMem hnotMem, ENNReal.toReal_zero, zero_mul]
            exact ((mul_eq_zero.1 (hg_supp a y hgy)).resolve_left hπ_tr_ne).symm
        rw [hfib_eq, hmap_g]
      · rw [dite_eq_right ha]
        have hπ0 : π_A a = 0 := by
          rw [← hmap_g]
          exact not_ne_iff.1 ha
        simp [hπ0]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    change pmfShannonEntropyReal q_A -
      ∑ a : A, (π_A a).toReal * pmfShannonEntropyReal (W a) ≥ pmfShannonEntropyReal π_A
    linarith

end OffCoreZeroReduction

section CoreRateDistortion

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Single-letter closure distortion $d_{\mathrm{V2X}}(s, \hat{s} \mid \mathcal{S})$ restricted to
source alphabet `S : Finset 𝕊` and reconstruction alphabet `SHat : Finset 𝕊`. -/
def v2xDistortion (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊)
    (s : S) (sHat : SHat) : ℝ :=
  closureDistortion cn S s.1 sHat.1

/-- Definitional unfolding of `v2xDistortion`. -/
lemma v2xDistortion_def (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊)
    (s : S) (sHat : SHat) :
    v2xDistortion cn S SHat s sHat = closureDistortion cn S s.1 sHat.1 := rfl

lemma v2xDistortion_nonneg (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊)
    (s : S) (sHat : SHat) :
    0 ≤ v2xDistortion cn S SHat s sHat :=
  closureDistortion_nonneg cn S s.1 sHat.1

/-- Natural-base V2X rate-distortion function $R_{\mathrm{V2X,nat}}(D)$ (in nats) for source
distribution `pS : PMF S` and reconstruction alphabet `SHat : Finset 𝕊`. -/
def v2xRateDistortionNat (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  rateDistortion pS (v2xDistortion cn S SHat) D

/-- Definitional unfolding of `v2xRateDistortionNat`. -/
lemma v2xRateDistortionNat_def (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (D : ℝ) :
    v2xRateDistortionNat cn S pS SHat D = rateDistortion pS (v2xDistortion cn S SHat) D := rfl

/-- Base-2 V2X rate-distortion function $R_{\mathrm{V2X}}(D)$ (in bits) for source distribution
`pS : PMF S` and reconstruction alphabet `SHat : Finset 𝕊`. -/
def v2xRateDistortionBits (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  rateDistortionBits pS (v2xDistortion cn S SHat) D

/-- Definitional unfolding of `v2xRateDistortionBits`. -/
lemma v2xRateDistortionBits_def (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (SHat : Finset 𝕊) (D : ℝ) :
    v2xRateDistortionBits cn S pS SHat D = rateDistortionBits pS (v2xDistortion cn S SHat) D := rfl

/-- Closure distortion $d_{\mathrm{V2X}}(a, \hat{s} \mid \mathcal{S})$ restricted to core elements
`a : A` and reconstructions `sHat : SHat`. -/
def v2xCoreDistortion (cn : ClosureOperator (Finset 𝕊)) (S A SHat : Finset 𝕊)
    (a : A) (sHat : SHat) : ℝ :=
  closureDistortion cn S a.1 sHat.1

/-- Definitional unfolding of `v2xCoreDistortion`. -/
lemma v2xCoreDistortion_def (cn : ClosureOperator (Finset 𝕊)) (S A SHat : Finset 𝕊)
    (a : A) (sHat : SHat) :
    v2xCoreDistortion cn S A SHat a sHat = closureDistortion cn S a.1 sHat.1 := rfl

/-- Natural-base core rate-distortion function $R^{(A)}_{\mathrm{nat}}(D')$ (in nats) of the
conditioned source $\pi_A$. -/
def v2xCoreRateDistortionNat (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (A : Finset 𝕊) (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS)
    (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  rateDistortion (coreCondPMF S pS A hAS hPA) (v2xCoreDistortion cn S A SHat) D

/-- Definitional unfolding of `v2xCoreRateDistortionNat`. -/
lemma v2xCoreRateDistortionNat_def (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (A : Finset 𝕊) (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS)
    (SHat : Finset 𝕊) (D : ℝ) :
    v2xCoreRateDistortionNat cn S pS A hAS hPA SHat D =
      rateDistortion (coreCondPMF S pS A hAS hPA) (v2xCoreDistortion cn S A SHat) D := rfl

/-- Base-2 core rate-distortion function $R^{(A)}(D')$ (in bits) of the conditioned source
$\pi_A$. -/
def v2xCoreRateDistortionBits (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (A : Finset 𝕊) (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS)
    (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  rateDistortionBits (coreCondPMF S pS A hAS hPA) (v2xCoreDistortion cn S A SHat) D

/-- Definitional unfolding of `v2xCoreRateDistortionBits`. -/
lemma v2xCoreRateDistortionBits_def (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (A : Finset 𝕊) (hAS : A ⊆ S) (hPA : 0 < coreMass S pS A hAS)
    (SHat : Finset 𝕊) (D : ℝ) :
    v2xCoreRateDistortionBits cn S pS A hAS hPA SHat D =
      rateDistortionBits (coreCondPMF S pS A hAS hPA) (v2xCoreDistortion cn S A SHat) D := rfl

/-- Scaled core rate-distortion term $P_A R^{(A)}(D / P_A)$ (in bits), defined as `0` when
$P_A = 0$. -/
def coreScaledRateDistortionBits (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S)
    (A : Finset 𝕊) (hAS : A ⊆ S) (SHat : Finset 𝕊) (D : ℝ) : ℝ :=
  if hPA : 0 < coreMass S pS A hAS then
    coreMass S pS A hAS * v2xCoreRateDistortionBits cn S pS A hAS hPA SHat
      (D / coreMass S pS A hAS)
  else 0

/-- Definitional unfolding of `coreScaledRateDistortionBits`. -/
lemma coreScaledRateDistortionBits_def (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (SHat : Finset 𝕊) (D : ℝ) :
    coreScaledRateDistortionBits cn S pS A hAS SHat D =
      if hPA : 0 < coreMass S pS A hAS then
        coreMass S pS A hAS * v2xCoreRateDistortionBits cn S pS A hAS hPA SHat
          (D / coreMass S pS A hAS)
      else 0 := rfl

@[simp]
lemma coreScaledRateDistortionBits_of_pos (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (SHat : Finset 𝕊) (D : ℝ)
    (hPA : 0 < coreMass S pS A hAS) :
    coreScaledRateDistortionBits cn S pS A hAS SHat D =
      coreMass S pS A hAS * v2xCoreRateDistortionBits cn S pS A hAS hPA SHat
        (D / coreMass S pS A hAS) :=
  dite_eq_left hPA

@[simp]
lemma coreScaledRateDistortionBits_of_eq_zero (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (SHat : Finset 𝕊) (D : ℝ)
    (hPA : coreMass S pS A hAS = 0) :
    coreScaledRateDistortionBits cn S pS A hAS SHat D = 0 :=
  dite_eq_right (by linarith)

/-- **Core-only rate-distortion decomposition (`P_A > 0` case)**:
if `A ⊆ S` generates `cn A = cn S`, `SHat ⊆ cn S`, and `0 < coreMass S pS A hAS`, then
$R_{\mathrm{V2X}}(D) = P_A R^{(A)}(D / P_A)$. -/
theorem core_only_rate_decomposition_of_pos (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (hcnA : cn A = cn S) (SHat : Finset 𝕊)
    (hSHat : SHat ⊆ cn S) (D : ℝ) (hPA : 0 < coreMass S pS A hAS) :
    v2xRateDistortionBits cn S pS SHat D =
      coreMass S pS A hAS * v2xCoreRateDistortionBits cn S pS A hAS hPA SHat
        (D / coreMass S pS A hAS) := by
  have hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → v2xDistortion cn S SHat s y = 0 := fun s y hs ↦
    closureDistortion_eq_zero_of_redundant cn hAS hcnA (Finset.mem_sdiff.2 ⟨s.2, hs⟩) (hSHat y.2)
  rw [v2xRateDistortionBits_def, v2xCoreRateDistortionBits_def, rateDistortionBits_def,
    rateDistortionBits_def,
    rateDistortionNat_eq_of_off_core_zero_of_pos S pS A hAS SHat hoff D hPA, mul_div_assoc]
  rfl

/-- **Core-only rate-distortion decomposition (Theorem 1)**:
if `A ⊆ S` generates `cn A = cn S`, `SHat ⊆ cn S`, and `0 ≤ D`, then
$R_{\mathrm{V2X}}(D) = P_A R^{(A)}(D / P_A)$, with right-hand side `0` when $P_A = 0$. -/
theorem core_only_rate_decomposition (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (hcnA : cn A = cn S) (SHat : Finset 𝕊)
    (hSHat : SHat ⊆ cn S) {D : ℝ} (hD : 0 ≤ D) :
    v2xRateDistortionBits cn S pS SHat D =
      coreScaledRateDistortionBits cn S pS A hAS SHat D := by
  have hoff : ∀ (s : S) (y : SHat), s.1 ∉ A → v2xDistortion cn S SHat s y = 0 := fun s y hs ↦
    closureDistortion_eq_zero_of_redundant cn hAS hcnA (Finset.mem_sdiff.2 ⟨s.2, hs⟩) (hSHat y.2)
  rw [v2xRateDistortionBits_def,
    rateDistortionBits_eq_scaled_of_off_core_zero S pS A hAS SHat hoff hD,
    coreScaledRateDistortionBits_def]
  rfl

/-- Specialization of `core_only_rate_decomposition` to the canonical irredundant core
`A = irredundantCore cn S`. -/
theorem core_only_rate_decomposition_irredundantCore [LinearOrder 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) (pS : PMF S) (SHat : Finset 𝕊)
    (hSHat : SHat ⊆ cn S) {D : ℝ} (hD : 0 ≤ D) :
    v2xRateDistortionBits cn S pS SHat D =
      coreScaledRateDistortionBits cn S pS (irredundantCore cn S)
        (irredundantCore_subset cn S) SHat D :=
  core_only_rate_decomposition cn S pS (irredundantCore cn S) (irredundantCore_subset cn S)
    (closure_irredundantCore cn S) SHat hSHat hD

/-- Zero-distortion reconstruction set
$\mathcal{R}_0(s) = \{\hat{s} \in \widehat{\mathcal{S}} :
d_{\mathrm{V2X}}(s, \hat{s} \mid \mathcal{S}) = 0\}$. -/
def zeroDistortionSet (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊)
    (s : 𝕊) : Finset 𝕊 :=
  SHat.filter (fun sHat ↦ closureDistortion cn S s sHat = 0)

/-- Definitional unfolding of `zeroDistortionSet`. -/
lemma zeroDistortionSet_def (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊) (s : 𝕊) :
    zeroDistortionSet cn S SHat s =
      SHat.filter (fun sHat ↦ closureDistortion cn S s sHat = 0) := rfl

@[simp, grind =]
lemma mem_zeroDistortionSet (cn : ClosureOperator (Finset 𝕊)) (S SHat : Finset 𝕊)
    (s sHat : 𝕊) :
    sHat ∈ zeroDistortionSet cn S SHat s ↔ sHat ∈ SHat ∧ closureDistortion cn S s sHat = 0 :=
  Finset.mem_filter

/-- **Natural-base zero-distortion core entropy rate**: under `P_A > 0`, representability of `A`
in `SHat`, and pairwise disjointness of zero-distortion reconstruction sets on `A`,
$R_{\mathrm{V2X,nat}}(0) = P_A H_{\mathrm{nat}}(\pi_A)$. -/
theorem core_only_zero_distortion_rate_nat (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (hcnA : cn A = cn S) (SHat : Finset 𝕊)
    (hSHat : SHat ⊆ cn S) (hPA : 0 < coreMass S pS A hAS)
    (hrep : ∀ a ∈ A, (zeroDistortionSet cn S SHat a).Nonempty)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint (zeroDistortionSet cn S SHat a₁) (zeroDistortionSet cn S SHat a₂)) :
    v2xRateDistortionNat cn S pS SHat 0 =
      coreMass S pS A hAS * pmfShannonEntropyReal (coreCondPMF S pS A hAS hPA) := by
  rw [v2xRateDistortionNat_def]
  exact rateDistortionNat_zero_eq_of_off_core_zero S pS A hAS SHat
    (fun s y ↦ closureDistortion_nonneg cn S s.1 y.1)
    (fun s y hs ↦ closureDistortion_eq_zero_of_redundant cn hAS hcnA
      (Finset.mem_sdiff.2 ⟨s.2, hs⟩) (hSHat y.2))
    hPA
    (zeroDistortionSet cn S SHat)
    (fun _ _ _ hy ↦ ((mem_zeroDistortionSet cn S SHat _ _).1 hy).1)
    (fun _ _ _ hy _ _ ↦ ((mem_zeroDistortionSet cn S SHat _ _).1 hy).2)
    (fun a y hd ↦ (mem_zeroDistortionSet cn S SHat a.1 y.1).2 ⟨y.2, hd⟩)
    hrep hdisj

/-- **Zero-distortion core entropy rate (Theorem 1, $D = 0$ case)**:
under `P_A > 0`, representability of `A` in `SHat`, and pairwise disjointness of zero-distortion
reconstruction sets on `A`,
$R_{\mathrm{V2X}}(0) = P_A H(\pi_A)$ (in bits). -/
theorem core_only_zero_distortion_rate (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    (pS : PMF S) (A : Finset 𝕊) (hAS : A ⊆ S) (hcnA : cn A = cn S) (SHat : Finset 𝕊)
    (hSHat : SHat ⊆ cn S) (hPA : 0 < coreMass S pS A hAS)
    (hrep : ∀ a ∈ A, (zeroDistortionSet cn S SHat a).Nonempty)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint (zeroDistortionSet cn S SHat a₁) (zeroDistortionSet cn S SHat a₂)) :
    v2xRateDistortionBits cn S pS SHat 0 =
      coreMass S pS A hAS * pmfEntropyBase 2 (coreCondPMF S pS A hAS hPA) := by
  rw [v2xRateDistortionBits_def, rateDistortionBits_def, ← v2xRateDistortionNat_def,
    core_only_zero_distortion_rate_nat cn S pS A hAS hcnA SHat hSHat hPA hrep hdisj,
    pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, mul_div_assoc]

end CoreRateDistortion

section ConcreteWitness

private lemma v2xExampleClosure_univ :
    v2xExampleClosure Finset.univ = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true]
  exact v2xExampleClosure.le_closure Finset.univ (Finset.mem_univ s)

private lemma mem_v2xExampleClosure_zero (T : Finset (Fin 3)) :
    (0 : Fin 3) ∈ v2xExampleClosure T ↔ (0 : Fin 3) ∈ T := by
  rw [v2xExampleClosure_def, mem_contextualClosure]
  change Sum.inr (0 : Fin 3) ∈ v2xRawRules (jointStatementSet {0} T) ↔ (0 : Fin 3) ∈ T
  rw [v2xRawRules_def]
  split_ifs <;> simp [mem_jointStatementSet_inr]

private lemma mem_v2xExampleClosure_one (T : Finset (Fin 3)) :
    (1 : Fin 3) ∈ v2xExampleClosure T ↔ (1 : Fin 3) ∈ T := by
  rw [v2xExampleClosure_def, mem_contextualClosure]
  change Sum.inr (1 : Fin 3) ∈ v2xRawRules (jointStatementSet {0} T) ↔ (1 : Fin 3) ∈ T
  rw [v2xRawRules_def]
  split_ifs <;> simp [mem_jointStatementSet_inr]

private lemma v2xExample_zeroDistortionSet_zero :
    zeroDistortionSet v2xExampleClosure Finset.univ Finset.univ 0 = {0} := by
  ext sHat
  rw [mem_zeroDistortionSet, closureDistortion_eq_zero_iff, v2xExampleClosure_univ]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [replaceStmt_self _ (Finset.mem_univ 0),
    v2xExampleClosure_univ]⟩
  rcases sHat with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · exfalso
    have h0 : (0 : Fin 3) ∈ v2xExampleClosure (replaceStmt Finset.univ 0 ⟨1, hn⟩) := by
      rw [← h]; exact Finset.mem_univ 0
    rw [mem_v2xExampleClosure_zero, replaceStmt_def] at h0
    simp at h0
  · exfalso
    have h0 : (0 : Fin 3) ∈ v2xExampleClosure (replaceStmt Finset.univ 0 ⟨2, hn⟩) := by
      rw [← h]; exact Finset.mem_univ 0
    rw [mem_v2xExampleClosure_zero, replaceStmt_def] at h0
    simp at h0
  · omega

private lemma v2xExample_zeroDistortionSet_one :
    zeroDistortionSet v2xExampleClosure Finset.univ Finset.univ 1 = {1} := by
  ext sHat
  rw [mem_zeroDistortionSet, closureDistortion_eq_zero_iff, v2xExampleClosure_univ]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [replaceStmt_self _ (Finset.mem_univ 1),
    v2xExampleClosure_univ]⟩
  rcases sHat with ⟨_ | _ | _ | n, hn⟩
  · exfalso
    have h1 : (1 : Fin 3) ∈ v2xExampleClosure (replaceStmt Finset.univ 1 ⟨0, hn⟩) := by
      rw [← h]; exact Finset.mem_univ 1
    rw [mem_v2xExampleClosure_one, replaceStmt_def] at h1
    simp at h1
  · rfl
  · exfalso
    have h1 : (1 : Fin 3) ∈ v2xExampleClosure (replaceStmt Finset.univ 1 ⟨2, hn⟩) := by
      rw [← h]; exact Finset.mem_univ 1
    rw [mem_v2xExampleClosure_one, replaceStmt_def] at h1
    simp at h1
  · omega

/-- Concrete evaluation of `v2xRateDistortionBits` on the three-statement V2X perceptual source
`v2xExampleClosure` under the uniform source distribution: because statement `2` is deduced from
`{0}` given the ego observation, the zero-distortion rate drops from `log₂ 3` bits to `2 / 3`
bits. -/
theorem v2xExample_zero_distortion_rate :
    let S : Finset (Fin 3) := Finset.univ
    let pS : PMF S := @PMF.uniformFintype S _ ⟨⟨0, Finset.mem_univ 0⟩⟩
    v2xRateDistortionBits v2xExampleClosure S pS S 0 = (2 : ℝ) / 3 := by
  intro S pS
  have hAS : v2xExampleCore ⊆ S := Finset.subset_univ _
  have hcnA : v2xExampleClosure v2xExampleCore = v2xExampleClosure S :=
    closure_irredundantCore v2xExampleClosure S
  have hSHat : S ⊆ v2xExampleClosure S := v2xExampleClosure.le_closure S
  have hPA : coreMass S pS v2xExampleCore hAS = (2 : ℝ) / 3 := by
    rw [coreMass_def]
    have hsum : (∑ a : v2xExampleCore, (pS ⟨a.1, hAS a.2⟩).toReal) =
        ∑ a ∈ v2xExampleCore, (3 : ℝ)⁻¹ := by
      rw [← Finset.sum_coe_sort v2xExampleCore]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [pS, S]
    rw [hsum, Finset.sum_const, v2xExampleCore_eq]
    norm_num
  have hPA_pos : 0 < coreMass S pS v2xExampleCore hAS := by linarith
  have hrep : ∀ a ∈ v2xExampleCore,
      (zeroDistortionSet v2xExampleClosure S S a).Nonempty := by
    intro a ha
    rw [v2xExampleCore_eq] at ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact ⟨0, by rw [v2xExample_zeroDistortionSet_zero]; exact Finset.mem_singleton_self 0⟩
    · have ha1 : a = 1 := Finset.mem_singleton.1 ha'
      subst ha1
      exact ⟨1, by rw [v2xExample_zeroDistortionSet_one]; exact Finset.mem_singleton_self 1⟩
  have hdisj : ∀ a₁ ∈ v2xExampleCore, ∀ a₂ ∈ v2xExampleCore, a₁ ≠ a₂ →
      Disjoint (zeroDistortionSet v2xExampleClosure S S a₁)
        (zeroDistortionSet v2xExampleClosure S S a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [v2xExampleCore_eq] at ha₁ ha₂
    rcases Finset.mem_insert.1 ha₁ with rfl | ha₁' <;>
      rcases Finset.mem_insert.1 ha₂ with rfl | ha₂'
    · exact False.elim (hne rfl)
    · have h2 : a₂ = 1 := Finset.mem_singleton.1 ha₂'
      subst h2
      rw [v2xExample_zeroDistortionSet_zero, v2xExample_zeroDistortionSet_one]
      simp
    · have h1 : a₁ = 1 := Finset.mem_singleton.1 ha₁'
      subst h1
      rw [v2xExample_zeroDistortionSet_one, v2xExample_zeroDistortionSet_zero]
      simp
    · exact False.elim (hne ((Finset.mem_singleton.1 ha₁').trans
        (Finset.mem_singleton.1 ha₂').symm))
  rw [core_only_zero_distortion_rate v2xExampleClosure S pS v2xExampleCore hAS hcnA S hSHat
    hPA_pos hrep hdisj, hPA]
  have hcard : Fintype.card v2xExampleCore = 2 := by
    rw [Fintype.card_coe, v2xExampleCore_eq]
    norm_num
  have hneCore : Nonempty v2xExampleCore := ⟨⟨0, by rw [v2xExampleCore_eq]; simp⟩⟩
  have hunif : coreCondPMF S pS v2xExampleCore hAS hPA_pos =
      @PMF.uniformFintype v2xExampleCore _ hneCore := by
    ext a
    have hunif_core : (@PMF.uniformFintype v2xExampleCore _ hneCore a).toReal = (2 : ℝ)⁻¹ := by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
      norm_num
    have hpS_val : (pS ⟨a.1, hAS a.2⟩).toReal = (3 : ℝ)⁻¹ := by
      simp [pS, S]
    rw [← ENNReal.toReal_eq_toReal_iff'
      ((coreCondPMF S pS v2xExampleCore hAS hPA_pos).apply_ne_top a)
      ((@PMF.uniformFintype v2xExampleCore _ hneCore).apply_ne_top a),
      toReal_coreCondPMF_apply, hPA, hpS_val, hunif_core]
    norm_num
  have hent : pmfEntropyBase 2 (coreCondPMF S pS v2xExampleCore hAS hPA_pos) = 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hunif, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, hcard, Nat.cast_ofNat,
      div_self hlog2.ne']
  rw [hent, mul_one]

end ConcreteWitness

end Papers.arxiv_2609_34353

end
