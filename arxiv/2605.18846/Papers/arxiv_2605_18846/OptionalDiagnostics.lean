/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Hayashi, "Lost and Found in
   Translation: Variational Diagnostics for Neural Codebook Channels", arXiv:2605.18846 (v1),
   https://arxiv.org/abs/2605.18846v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18846.Defs
public import Papers.arxiv_2605_18846.VariationalCertificate
public import Papers.arxiv_2605_18846.BregmanVoronoi
public import Papers.arxiv_2605_18846.FunctionalBayesReference
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Optional Geometric Diagnostics: Fisher Mismatch, Sufficiency, and VQ-VAE Limit

Formalizes Appendix E of Yusuke Hayashi, *Lost and Found in Translation: Variational Diagnostics
for Neural Codebook Channels* (`arXiv:2605.18846v1`), under standard Lean axioms
(`prop:geometric-reduction`, `prop:sufficient-statistic`, `prop:suff-stat`, `cor:cluster-agnostic`,
`assume:cluster-regularity`, `thm:formal-prop30`, `prop:spectrum`, `prop:vqvae-reduction`; with
`lem:joint-stationary` and measure-theoretic sufficiency imported from `FunctionalBayesReference`).
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set WithLp
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix

/-! ### Section 2: Geometric Reduction and Sufficient-Statistic Alignment -/
section SufficientStatistic
variable {𝓧 𝓩 : Type*} {K d N : ℕ}
/-- Bayes 0–1 minimum-risk classifier $\mathrm{arg\,min}_c (1 - p(c \mid u))$. -/
noncomputable def bayesMinRiskCode [NeZero K] (p : 𝓩 → Fin K → ℝ) (z : 𝓩) : Fin K :=
  genVoronoiAssign (fun u c ↦ 1 - p u c) id z
/-- Definitional unfolding of `bayesMinRiskCode`. -/
theorem bayesMinRiskCode_def [NeZero K] (p : 𝓩 → Fin K → ℝ) :
    bayesMinRiskCode p = fun z ↦ genVoronoiAssign (fun u c ↦ 1 - p u c) id z := by rfl
/-- Pointwise evaluation of `bayesMinRiskCode`. -/
@[simp] theorem bayesMinRiskCode_apply [NeZero K] (p : 𝓩 → Fin K → ℝ) (z : 𝓩) :
    bayesMinRiskCode p z = genVoronoiAssign (fun u c ↦ 1 - p u c) id z := by rfl
/-- Negative log-posterior classifier $\mathrm{arg\,min}_c (-\log p(c \mid u))$. -/
noncomputable def negLogPostCode [NeZero K] (p : 𝓩 → Fin K → ℝ) (z : 𝓩) : Fin K :=
  genVoronoiAssign (fun u c ↦ -Real.log (p u c)) id z
/-- Definitional unfolding of `negLogPostCode`. -/
theorem negLogPostCode_def [NeZero K] (p : 𝓩 → Fin K → ℝ) :
    negLogPostCode p = fun z ↦ genVoronoiAssign (fun u c ↦ -Real.log (p u c)) id z := by rfl
/-- Pointwise evaluation of `negLogPostCode`. -/
@[simp] theorem negLogPostCode_apply [NeZero K] (p : 𝓩 → Fin K → ℝ) (z : 𝓩) :
    negLogPostCode p z = genVoronoiAssign (fun u c ↦ -Real.log (p u c)) id z := by rfl
private lemma genVoronoiAssign_eq_of_strictOrder_pointwise [NeZero K] {U₁ U₂ G₁ G₂ : Type*}
    {l₁ : U₁ → G₁ → ℝ} {g₁ : Fin K → G₁} {u₁ : U₁} {l₂ : U₂ → G₂ → ℝ} {g₂ : Fin K → G₂} {u₂ : U₂}
    (hord : ∀ i j : Fin K, l₁ u₁ (g₁ i) < l₁ u₁ (g₁ j) ↔ l₂ u₂ (g₂ i) < l₂ u₂ (g₂ j)) :
    genVoronoiAssign l₁ g₁ u₁ = genVoronoiAssign l₂ g₂ u₂ := by
  set k := genVoronoiAssign l₂ g₂ u₂; have hk := (genVoronoiAssign_eq_iff l₂ g₂ k u₂).mp rfl
  exact (genVoronoiAssign_eq_iff l₁ g₁ k u₁).mpr ⟨fun j ↦ not_lt.mp fun hlt ↦
    not_lt_of_ge (hk.1 j) ((hord j k).mp hlt), fun j hj ↦ (hord k j).mpr (hk.2 j hj)⟩
/-- **Pairwise strict-order equivalence** (`prop:sufficient-statistic`(b)). -/
theorem genVoronoiAssign_eq_of_strictOrder_iff [NeZero K] {Φ Ψ : Fin K → 𝓩 → ℝ} {z : 𝓩}
    (hord : ∀ i j : Fin K, Φ i z < Φ j z ↔ Ψ i z < Ψ j z) :
    genVoronoiAssign (fun _ c ↦ Φ c z) id z = genVoronoiAssign (fun _ c ↦ Ψ c z) id z :=
  genVoronoiAssign_eq_of_strictOrder_pointwise hord
/-- **Bayes 0–1 and negative log-posterior equivalence** (`prop:sufficient-statistic`(a)). -/
theorem bayesMinRiskCode_eq_negLogPostCode [NeZero K] {p : 𝓩 → Fin K → ℝ} {z : 𝓩}
    (hp : ∀ c : Fin K, 0 < p z c) : bayesMinRiskCode p z = negLogPostCode p z := by
  rw [bayesMinRiskCode_apply, negLogPostCode_apply]
  refine genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ ?_; simp only [id_eq]
  exact (sub_lt_sub_iff_left 1).trans
    (neg_lt_neg_iff.trans (Real.log_lt_log_iff (hp j) (hp i))).symm
/-- **Hard-agreement iff negative log-posterior equality** (`prop:sufficient-statistic`(a)). -/
theorem bayesMinRiskCode_eq_iff_negLogPostCode_eq [NeZero K] {p₁ p₂ : 𝓩 → Fin K → ℝ} {z : 𝓩}
    (hp₁ : ∀ c, 0 < p₁ z c) (hp₂ : ∀ c, 0 < p₂ z c) :
    bayesMinRiskCode p₁ z = bayesMinRiskCode p₂ z ↔
      negLogPostCode p₁ z = negLogPostCode p₂ z :=
  by rw [bayesMinRiskCode_eq_negLogPostCode hp₁, bayesMinRiskCode_eq_negLogPostCode hp₂]
/-- **Geometric reduction** (`prop:geometric-reduction`). -/
theorem prop_geometric_reduction [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c)
    (hS : ∀ c, (S c).PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    bayesMinRiskCode (gaussianMixPosterior μ S π) z = encoderCodeMap μ S π z ∧
      negLogPostCode (gaussianMixPosterior μ S π) z = encoderCodeMap μ S π z := by
  have hpos := gaussianMixPosterior_pos μ hπ hS z
  suffices hnorm : negLogPostCode (gaussianMixPosterior μ S π) z = encoderCodeMap μ S π z from
    ⟨(bayesMinRiskCode_eq_negLogPostCode hpos).trans hnorm, hnorm⟩
  rw [negLogPostCode_apply, encoderCodeMap_apply]
  refine genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ ?_; simp only [id_eq]
  have hsum := Finset.sum_pos (fun k _ ↦ gaussianMixDensity_pos μ hπ hS k z) Finset.univ_nonempty
  rw [neg_lt_neg_iff, Real.log_lt_log_iff (hpos j) (hpos i), gaussianMixPosterior_apply,
    gaussianMixPosterior_apply, div_lt_div_iff_of_pos_right hsum, gaussianMixDensity_eq_exp μ hπ
    hS j z, gaussianMixDensity_eq_exp μ hπ hS i z, mul_lt_mul_iff_right₀ (by positivity),
    Real.exp_lt_exp, neg_lt_neg_iff]
/-- **Certificate inheritance under geometric reduction** (`prop:geometric-reduction`). -/
theorem geometric_reduction_variational_certificate [MeasurableSpace 𝓧] [NeZero K]
    (sys : VAECodebookSystem 𝓧 (EuclideanSpace ℝ (Fin d)) (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hS : ∀ c, (S c).PosDef)
    (hcEnc : sys.cEnc = bayesMinRiskCode (gaussianMixPosterior μ S π)) :
    sys.cEnc = encoderCodeMap μ S π ∧ avgVariationalGap sys.pData sys.qEnc sys.pPost = binaryKL
      ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩ ⟨avgModelDisagree sys,
        avgModelDisagree_mem_Icc sys⟩ + eventJensenSlack sys + eventFiberResidual sys ∧ binaryKL
      ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩ ⟨avgModelDisagree sys,
        avgModelDisagree_mem_Icc sys⟩ ≤ avgVariationalGap sys.pData sys.qEnc sys.pPost :=
  ⟨hcEnc ▸ funext fun z ↦ (prop_geometric_reduction μ hπ hS z).1,
    avgVariationalGap_eq_codebook_decomp sys, binaryKL_codebookAgreement_le_avgVariationalGap sys⟩
/-- **Sufficiency alignment** (`prop:sufficient-statistic`(c)–(d)):
1. When `pClassGivenD (dMap ·)` is strict-order compatible with `bregmanDivergence`, hard agreement
   between `bayesMinRiskCode (gaussianMixPosterior μ S π)` and `pClassGivenD ∘ dMap` is equivalent
   to agreement of `encoderCodeMap` and `decoderCodeMap`.
2. Adding energy-to-Bregman order compatibility yields both hard-code agreements.
3. Under conditional-independence sufficiency `C ⟂ᵢ Z | dMap(Z)` for `gaussianMixJointMeasure`,
   `gaussianMixPosterior` equals `(condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {·}`
   `P.snd`-a.e., `encoderCodeMap` matches its `bayesMinRiskCode` (and `decoderCodeMap` under
   Bregman order compatibility), and prior tilting to any positive `π'` transforms the posterior
   via `reweightPosterior` `P.snd`-a.e. -/
theorem prop_sufficient_statistic [NeZero K] {N : ℕ}
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hS : ∀ c, (S c).PosDef)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N))
    (dMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (hdMap : Measurable dMap) :
    (∀ (pClassGivenD : EuclideanSpace ℝ (Fin N) → Fin K → ℝ),
      (∀ z, ∀ i j : Fin K, pClassGivenD (dMap z) j < pClassGivenD (dMap z) i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) →
      ∀ z, (bayesMinRiskCode (gaussianMixPosterior μ S π) z =
          bayesMinRiskCode (fun u ↦ pClassGivenD (dMap u)) z ↔
            encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z)) ∧
    (∀ (pClassGivenD : EuclideanSpace ℝ (Fin N) → Fin K → ℝ),
      (∀ z, ∀ i j : Fin K, pClassGivenD (dMap z) j < pClassGivenD (dMap z) i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) →
      ∀ z, (∀ i j : Fin K, gaussianMixEnergy μ S π i z < gaussianMixEnergy μ S π j z ↔
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
            bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) →
        bayesMinRiskCode (gaussianMixPosterior μ S π) z =
          bayesMinRiskCode (fun u ↦ pClassGivenD (dMap u)) z ∧
          encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z) ∧
    (let P := gaussianMixJointMeasure μ S π hπ hπs
     Prod.fst ⟂ᵢ[dMap ∘ Prod.snd, hdMap.comp measurable_snd; P] Prod.snd →
     (∀ᵐ z ∂P.snd, ∀ c : Fin K,
       gaussianMixPosterior μ S π z c =
         (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c}) ∧
     (∀ᵐ z ∂P.snd,
       encoderCodeMap μ S π z =
         bayesMinRiskCode (fun u c ↦
           (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap u)).real {c}) z) ∧
     ((∀ᵐ z ∂P.snd, ∀ i j : Fin K,
         (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {j} <
           (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {i} ↔
           bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
             bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) →
       ∀ᵐ z ∂P.snd,
         encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z) ∧
     (∀ (π' : Fin K → ℝ), (∀ c, 0 < π' c) → ∑ c : Fin K, π' c = 1 →
       (∀ᵐ z ∂P.snd, ∀ c : Fin K,
         gaussianMixPosterior μ S π' z c =
           reweightPosterior
             (fun c ↦ (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c})
             π π' c) ∧
       (∀ᵐ z ∂P.snd,
         encoderCodeMap μ S π' z =
           bayesMinRiskCode (fun u ↦
             reweightPosterior
               (fun c ↦ (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap u)).real {c})
               π π') z))) := by
  have hdec_iff (pCD : EuclideanSpace ℝ (Fin N) → Fin K → ℝ)
      (hord : ∀ z, ∀ i j : Fin K, pCD (dMap z) j < pCD (dMap z) i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) z :
      bayesMinRiskCode (fun u ↦ pCD (dMap u)) z =
        decoderCodeMap bernoulliNegEntropy dProt dMap z := by
    rw [bayesMinRiskCode_apply, decoderCodeMap_apply]
    exact genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ by
      simpa [id_eq, sub_lt_sub_iff_left] using hord z i j
  have hpart1 (pCD : EuclideanSpace ℝ (Fin N) → Fin K → ℝ)
      (hord : ∀ z, ∀ i j : Fin K, pCD (dMap z) j < pCD (dMap z) i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) z :
      bayesMinRiskCode (gaussianMixPosterior μ S π) z =
          bayesMinRiskCode (fun u ↦ pCD (dMap u)) z ↔
        encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z := by
    rw [(prop_geometric_reduction μ hπ hS z).1, hdec_iff pCD hord z]
  refine ⟨hpart1, fun pCD hord z hord_en ↦ ?_, ?_⟩
  · have hcod : encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z := by
      rw [encoderCodeMap_apply, decoderCodeMap_apply]
      exact genVoronoiAssign_eq_of_strictOrder_pointwise hord_en
    exact ⟨(hpart1 pCD hord z).mpr hcod, hcod⟩
  · intro P hsuff
    have hpost_ae : ∀ᵐ z ∂P.snd, ∀ c : Fin K, gaussianMixPosterior μ S π z c =
        (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c} := by
      filter_upwards [condDistrib_gaussianMixJointMeasure μ hπ hπs hS,
        ae_eq_posterior_of_condIndepFun P hdMap hsuff] with z hz1 hz2 c
      exact (hz1 c).symm.trans (hz2 c)
    have hcode_ae : ∀ᵐ z ∂P.snd, encoderCodeMap μ S π z = bayesMinRiskCode (fun u c ↦
        (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap u)).real {c}) z :=
      hpost_ae.mono fun z hz ↦ by
        rw [← (prop_geometric_reduction μ hπ hS z).1, bayesMinRiskCode_apply,
          bayesMinRiskCode_apply]
        exact genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ by simp only [id_eq, hz]
    refine ⟨hpost_ae, hcode_ae, fun hord_cond ↦ ?_, fun π' hπ' _ ↦ ?_⟩
    · filter_upwards [hcode_ae, hord_cond] with z hz hzo
      rw [hz, bayesMinRiskCode_apply, decoderCodeMap_apply]
      exact genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ by
        simpa [id_eq, sub_lt_sub_iff_left] using hzo i j
    · have htilt_ae : ∀ᵐ z ∂P.snd, ∀ c : Fin K, gaussianMixPosterior μ S π' z c =
          reweightPosterior (fun c ↦
            (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c}) π π' c :=
        hpost_ae.mono fun z hz c ↦ by
          rw [← reweightPosterior_gaussianMixPosterior μ π' hπ hS z c]; congr 1; exact funext hz
      exact ⟨htilt_ae, htilt_ae.mono fun z hz ↦ by
        rw [← (prop_geometric_reduction μ hπ' hS z).1, bayesMinRiskCode_apply,
          bayesMinRiskCode_apply]
        exact genVoronoiAssign_eq_of_strictOrder_pointwise fun i j ↦ by simp only [id_eq, hz]⟩
/-- Negative half of `prop:sufficient-statistic`(d). -/
theorem hard_agreement_not_implies_sufficiency :
    ∃ p₁ p₂ : Fin 2 → ℝ, (∀ c, 0 < p₁ c) ∧ (∀ c, 0 < p₂ c) ∧ ∑ c, p₁ c = 1 ∧ ∑ c, p₂ c = 1 ∧
      genVoronoiAssign (fun (_ : Unit) c ↦ 1 - p₁ c) id () =
        genVoronoiAssign (fun (_ : Unit) c ↦ 1 - p₂ c) id () ∧ p₁ ≠ p₂ :=
  have h0 (p : Fin 2 → ℝ) (hp : p 1 < p 0) :
      genVoronoiAssign (fun (_ : Unit) c ↦ 1 - p c) id () = 0 := genVoronoiAssign_eq_of_strict
    _ _ fun j hj ↦ by fin_cases j; exacts [absurd rfl hj, by change 1 - p 0 < 1 - p 1; linarith]
  ⟨![3 / 4, 1 / 4], ![2 / 3, 1 / 3], fun c ↦ by fin_cases c <;> norm_num, fun c ↦ by
    fin_cases c <;> norm_num, by norm_num, by norm_num, (h0 _ (by norm_num)).trans
      (h0 _ (by norm_num)).symm, fun h ↦ by have := congrFun h 0; norm_num at this⟩
/-- Global-perturbation converse of `prop:sufficient-statistic`(d). -/
theorem eq_of_forall_prior_perturbation_bayesMinRiskCode [NeZero K] {p₁ p₂ π : Fin K → ℝ}
    (hp₁ : ∀ c, 0 < p₁ c) (hp₂ : ∀ c, 0 < p₂ c) (hπ : ∀ c, 0 < π c) (hs₁ : ∑ c, p₁ c = 1)
    (hs₂ : ∑ c, p₂ c = 1) (hagree : ∀ π' : Fin K → ℝ, (∀ c, 0 < π' c) → ∑ c, π' c = 1 →
      genVoronoiAssign (fun (_ : Unit) c ↦ 1 - reweightPosterior p₁ π π' c) id () =
        genVoronoiAssign (fun (_ : Unit) c ↦ 1 - reweightPosterior p₂ π π' c) id ()) :
    p₁ = p₂ := by
  by_contra hne; obtain ⟨i, j, hij⟩ : ∃ i j : Fin K, p₁ i / p₂ i < p₁ j / p₂ j := by
    by_contra hno; push Not at hno
    have hr c := (le_antisymm (hno c 0) (hno 0 c) ▸ div_mul_cancel₀ (p₁ c) (hp₂ c).ne').symm
    exact hne <| funext fun c ↦ by rw [hr c, ← show (1 : ℝ) = p₁ 0 / p₂ 0 by
      rw [← hs₁, Finset.sum_congr rfl fun k _ ↦ hr k, ← Finset.mul_sum, hs₂, mul_one], one_mul]
  have hij' : p₁ i / p₁ j < p₂ i / p₂ j := (div_lt_div_iff₀ (hp₁ j) (hp₂ j)).mpr
    (by linarith [(div_lt_div_iff₀ (hp₂ i) (hp₂ j)).mp hij])
  let r := (p₁ i / p₁ j + p₂ i / p₂ j) / 2; have hne_ij : i ≠ j := fun h ↦ by subst h; linarith
  have hr : 0 < r := by positivity [hp₁ i, hp₁ j, hp₂ i, hp₂ j]
  let m := min (r * p₁ j) (p₂ i); have hm : 0 < m := lt_min (mul_pos hr (hp₁ j)) (hp₂ i)
  let w : Fin K → ℝ := fun c ↦ if c = i then 1 else if c = j then r else m / 2
  have hw c : 0 < w c := by dsimp [w]; split_ifs <;> positivity
  let Z := ∑ c : Fin K, w c * π c; let π' : Fin K → ℝ := fun c ↦ w c * π c / Z
  have hZ : 0 < Z := Finset.sum_pos (fun c _ ↦ mul_pos (hw c) (hπ c)) Finset.univ_nonempty
  have hpick (q : Fin K → ℝ) (hq : ∀ l, 0 < q l) a₀ (ha : ∀ c ≠ a₀, w c * q c < w a₀ * q a₀) :
      genVoronoiAssign (fun (_ : Unit) c ↦ 1 - reweightPosterior q π π' c) id () = a₀ :=
    genVoronoiAssign_eq_of_strict _ _ fun c hc ↦ by
      have ht l : (π' l / π l) * q l = Z⁻¹ * (w l * q l) := by
        dsimp [π']; field_simp [(hπ l).ne']
      simpa only [id_eq, sub_lt_sub_iff_left, reweightPosterior_apply, ht, ← Finset.mul_sum,
        mul_div_mul_left _ _ (inv_ne_zero hZ.ne'), div_lt_div_iff_of_pos_right
          (Finset.sum_pos (fun l _ ↦ mul_pos (hw l) (hq l)) Finset.univ_nonempty)] using ha c hc
  have hsm (q : Fin K → ℝ) (hq : ∀ l, 0 < q l) (hs : ∑ l, q l = 1) {c} (hci : c ≠ i)
      (hcj : c ≠ j) : w c * q c < m := by
    have := (Finset.single_le_sum (fun l _ ↦ (hq l).le) (Finset.mem_univ c)).trans hs.le
    rw [show w c = m / 2 by simp [w, hci, hcj]]; nlinarith
  have hwi : w i = 1 := (by simp [w]); have hwj : w j = r := by simp [w, hne_ij.symm]
  exact hne_ij (((hpick p₁ hp₁ j fun c hcj ↦ if hci : c = i then by
    rw [hci, hwi, hwj, one_mul]; exact (div_lt_iff₀ (hp₁ j)).mp (by dsimp [r]; linarith)
  else by rw [hwj]; exact (hsm p₁ hp₁ hs₁ hci hcj).trans_le (min_le_left _ _)).symm.trans
    (hagree π' (fun c ↦ div_pos (mul_pos (hw c) (hπ c)) hZ)
      (by simp_rw [π', ← Finset.sum_div]; exact div_self hZ.ne'))).trans
    (hpick p₂ hp₂ i fun c hci ↦ if hcj : c = j then by
      rw [hcj, hwi, hwj, one_mul]; exact (lt_div_iff₀ (hp₂ j)).mp (by dsimp [r]; linarith)
    else by rw [hwi, one_mul]; exact (hsm p₂ hp₂ hs₂ hci hcj).trans_le (min_le_right _ _))).symm
/-- **Agreement from a.e. code-map equality**. -/
theorem codebookAgreement_eq_one_of_ae_eq [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {𝓚 : Type*} [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (hae : ∀ᵐ z ∂aggEncoder sys, sys.cEnc z = sys.cDec z) :
    codebookAgreement sys = 1 ∧ interCodeInterference sys = 0 :=
  have hi : interCodeInterference sys = 0 := by
    rw [interCodeInterference_def, Measure.real,
      show disagreeSet sys.cEnc sys.cDec = {a | ¬sys.cEnc a = sys.cDec a} from by ext; simp,
      ae_iff.mp hae]; simp
  ⟨by linarith [codebookAgreement_add_interference sys], hi⟩
/-- When `avgVariationalGap = 0` and `codebookAgreement sys = 1`, all three terms vanish. -/
theorem eventFiberResidual_eq_zero_of_agreement_eq_one_of_gap_eq_zero
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {𝓚 : Type*} [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (hA : codebookAgreement sys = 1)
    (hgap : avgVariationalGap sys.pData sys.qEnc sys.pPost = 0) :
    avgModelDisagree sys = 0 ∧ eventJensenSlack sys = 0 ∧ eventFiberResidual sys = 0 :=
  have hsum := add_eq_zero.mp ((avgVariationalGap_eq_codebook_decomp sys).symm.trans hgap)
  ⟨by linarith [hA, one_sub_codebookAgreement_eq_of_avgVariationalGap_eq_zero sys hgap],
    (add_eq_zero.mp hsum.1).2, hsum.2⟩
section SuffAlignment
variable [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩] [NeZero K]
  (sys : VAECodebookSystem 𝓧 𝓩 (Fin K))
private lemma agreement_eq_one_of_ae_strictOrder (Φ : Fin K → 𝓩 → ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (dProt : Fin K → EuclideanSpace ℝ (Fin N))
    (dMap : 𝓩 → EuclideanSpace ℝ (Fin N)) (hcEnc : sys.cEnc = fun z ↦
      genVoronoiAssign (fun u c ↦ Φ c u) id z) (hcDec : sys.cDec = decoderCodeMap F dProt dMap)
    (hord : ∀ᵐ z ∂aggEncoder sys, ∀ i j : Fin K, Φ i z < Φ j z ↔
      bregmanDivergence F (dMap z) (dProt i) < bregmanDivergence F (dMap z) (dProt j)) :
    codebookAgreement sys = 1 ∧
      (avgVariationalGap sys.pData sys.qEnc sys.pPost = 0 → eventFiberResidual sys = 0) :=
  have hA := (codebookAgreement_eq_one_of_ae_eq sys (hord.mono fun z hz ↦ by
    rw [congrFun hcEnc z, congrFun hcDec z, decoderCodeMap_apply]
    exact genVoronoiAssign_eq_of_strictOrder_pointwise hz)).1
  ⟨hA, fun hgap ↦ (eventFiberResidual_eq_zero_of_agreement_eq_one_of_gap_eq_zero sys hA hgap).2.2⟩
/-- **Repaired `prop:suff-stat`**: sufficiency + Bregman order yields `codebookAgreement = 1`. -/
theorem repaired_prop_suff_stat {𝓦 : Type*} (pClassGivenZ : 𝓩 → Fin K → ℝ)
    (pClassGivenD : 𝓦 → Fin K → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) (dMap : 𝓩 → EuclideanSpace ℝ (Fin N))
    (stat : 𝓩 → 𝓦) (hcEnc : sys.cEnc = bayesMinRiskCode pClassGivenZ)
    (hcDec : sys.cDec = decoderCodeMap F dProt dMap)
    (hsuff : ∀ᵐ z ∂aggEncoder sys, ∀ c : Fin K, pClassGivenZ z c = pClassGivenD (stat z) c)
    (hord : ∀ᵐ z ∂aggEncoder sys, ∀ i j : Fin K, pClassGivenD (stat z) j <
      pClassGivenD (stat z) i ↔ bregmanDivergence F (dMap z) (dProt i) < bregmanDivergence F
      (dMap z) (dProt j)) : codebookAgreement sys = 1 ∧
      (avgVariationalGap sys.pData sys.qEnc sys.pPost = 0 → eventFiberResidual sys = 0) := by
  refine agreement_eq_one_of_ae_strictOrder sys (fun c u ↦ 1 - pClassGivenZ u c)
    F dProt dMap (by rw [hcEnc, bayesMinRiskCode_def]) hcDec ?_
  filter_upwards [hsuff, hord] with z hzs hzo i j
  rw [hzs i, hzs j]; exact (sub_lt_sub_iff_left 1).trans (hzo i j)
/-- **Cluster-agnostic specialization** (`cor:cluster-agnostic`). -/
theorem cor_cluster_agnostic_affine (Φ : Fin K → 𝓩 → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (dProt : Fin K → EuclideanSpace ℝ (Fin N)) (dMap : 𝓩 → EuclideanSpace ℝ (Fin N))
    (hcEnc : sys.cEnc = fun z ↦ genVoronoiAssign (fun u c ↦ Φ c u) id z)
    (hcDec : sys.cDec = decoderCodeMap F dProt dMap) (a b : 𝓩 → ℝ)
    (ha : ∀ᵐ z ∂aggEncoder sys, 0 < a z) (haff : ∀ᵐ z ∂aggEncoder sys, ∀ c : Fin K,
      bregmanDivergence F (dMap z) (dProt c) = a z * Φ c z + b z) : codebookAgreement sys = 1 ∧
      (avgVariationalGap sys.pData sys.qEnc sys.pPost = 0 → eventFiberResidual sys = 0) := by
  refine agreement_eq_one_of_ae_strictOrder sys Φ F dProt dMap hcEnc hcDec ?_
  filter_upwards [ha, haff] with z hza hz i j; rw [hz i, hz j]
  exact ⟨fun h ↦ by linarith [mul_lt_mul_of_pos_left h hza], fun h ↦ by nlinarith⟩
end SuffAlignment
end SufficientStatistic

/-! ### Section 3: Fisher Mismatch and Cluster-Separation Diagnostic Bound -/
section FisherMismatch
open scoped Matrix.Norms.Frobenius
variable {d K : ℕ}
section MatrixFrobenius
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Optimal positive scale $a^\star(S, G) = \langle S, G\rangle_F / \|G\|_F^2$. -/
noncomputable def optimalFisherScale (S G : Matrix m n ℝ) : ℝ := ⟪S, G⟫_ℝ / ‖G‖ ^ 2
/-- Definitional unfolding of `optimalFisherScale`. -/
theorem optimalFisherScale_def (S G : Matrix m n ℝ) :
    optimalFisherScale S G = ⟪S, G⟫_ℝ / ‖G‖ ^ 2 := by rfl
/-- Fisher mismatch $\kappa(S, G) = \|S - a^\star(S, G) G\|_F$. -/
noncomputable def fisherMismatch (S G : Matrix m n ℝ) : ℝ :=
  ‖S - optimalFisherScale S G • G‖
/-- Definitional unfolding of `fisherMismatch`. -/
theorem fisherMismatch_def (S G : Matrix m n ℝ) :
    fisherMismatch S G = ‖S - optimalFisherScale S G • G‖ := by rfl
/-- Nonnegativity of `fisherMismatch`. -/
theorem fisherMismatch_nonneg (S G : Matrix m n ℝ) : 0 ≤ fisherMismatch S G :=
  fisherMismatch_def S G ▸ norm_nonneg _
/-- **Optimal Fisher scale positivity** (`app:diagnostic-bound`). -/
theorem optimalFisherScale_pos {S G : Matrix m n ℝ} (hG : G ≠ 0) (hSG : 0 < ⟪S, G⟫_ℝ) :
    0 < optimalFisherScale S G :=
  optimalFisherScale_def S G ▸ div_pos hSG (sq_pos_of_pos (norm_pos_iff.mpr hG))
/-- **Optimal Fisher scale minimizes Frobenius distance** (`app:diagnostic-bound`). -/
theorem fisherMismatch_le_frobeniusNorm_sub_smul (S G : Matrix m n ℝ) (a : ℝ) :
    fisherMismatch S G ≤ ‖S - a • G‖ := by
  by_cases hG : G = 0; · subst hG; simp [fisherMismatch_def, smul_zero]
  have hGG : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  have hsq (t : ℝ) : ‖S - t • G‖ ^ 2 = ‖S‖ ^ 2 - 2 * t * ⟪S, G⟫_ℝ + t ^ 2 * ‖G‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (t • G) S,
      Matrix.frobenius_inner_smul_left, real_inner_comm S G, conj_trivial]; ring
  refine fisherMismatch_def S G ▸ le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hsq, hsq, optimalFisherScale_def]; set s := ⟪S, G⟫_ℝ / ‖G‖ ^ 2
  rw [← div_mul_cancel₀ ⟪S, G⟫_ℝ hGG.ne']
  linarith [mul_nonneg (sq_nonneg (a - s)) hGG.le]
/-- Vanishing of `fisherMismatch` characterizes positive proportionality `S = a • G`. -/
theorem fisherMismatch_eq_zero_iff {S G : Matrix m n ℝ} (hG : G ≠ 0) (hSG : 0 < ⟪S, G⟫_ℝ) :
    fisherMismatch S G = 0 ↔ ∃ a : ℝ, 0 < a ∧ S = a • G :=
  ⟨fun h0 ↦ ⟨optimalFisherScale S G, optimalFisherScale_pos hG hSG,
      sub_eq_zero.mp (norm_eq_zero.mp (fisherMismatch_def S G ▸ h0))⟩,
    fun ⟨a, _, h⟩ ↦ le_antisymm ((h ▸ fisherMismatch_le_frobeniusNorm_sub_smul (a • G) G
      a).trans_eq <| by simp) (fisherMismatch_nonneg S G)⟩
/-- Operator norm of `A.toEuclideanLin` is bounded by the Frobenius norm `‖A‖`. -/
theorem norm_toEuclideanLin_le_frobeniusNorm [DecidableEq n] (A : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg v))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simpa only [sq, PiLp.toLp_apply, Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)
/-- Quadratic-form magnitude is bounded by the Frobenius norm times `‖v‖ ^ 2`. -/
theorem abs_inner_toEuclideanLin_le_frobeniusNorm [DecidableEq m] (A : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : |⟪v, A.toEuclideanLin v⟫_ℝ| ≤ ‖A‖ * ‖v‖ ^ 2 :=
  (abs_real_inner_le_norm v _).trans <| by
    nlinarith [norm_toEuclideanLin_le_frobeniusNorm A v, norm_nonneg v]
end MatrixFrobenius
/-- Pullback Fisher metric $G = J^\top \mathrm{diag}(d \odot (1 - d))^{-1} J$. -/
noncomputable def pullbackFisher (J : Matrix (Fin K) (Fin d) ℝ) (dVec : Fin K → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Jᵀ * Matrix.diagonal (fun k ↦ (dVec k * (1 - dVec k))⁻¹) * J
/-- Definitional unfolding of `pullbackFisher`. -/
theorem pullbackFisher_def (J : Matrix (Fin K) (Fin d) ℝ) (dVec : Fin K → ℝ) :
    pullbackFisher J dVec = Jᵀ * Matrix.diagonal (fun k ↦ (dVec k * (1 - dVec k))⁻¹) * J := by rfl
/-- Coordinate-invariant eigenvalue log-dispersion $\sum_i (\log \lambda_i)^2$. -/
noncomputable def eigenLogDispersion (lam : Fin d → ℝ) : ℝ := ∑ i : Fin d, (Real.log (lam i)) ^ 2
/-- Definitional unfolding of `eigenLogDispersion`. -/
theorem eigenLogDispersion_def (lam : Fin d → ℝ) :
    eigenLogDispersion lam = ∑ i : Fin d, (Real.log (lam i)) ^ 2 := by rfl
/-- Geometric score-margin band `{z | ∃ i ≠ j, |Ψ i z - Ψ j z| ≤ δ}`. -/
def scoreMarginBand {𝓩 : Type*} (Ψ : Fin K → 𝓩 → ℝ) (δ : ℝ) : Set 𝓩 :=
  {z | ∃ i j : Fin K, i ≠ j ∧ |Ψ i z - Ψ j z| ≤ δ}
/-- Definitional unfolding of `scoreMarginBand`. -/
theorem scoreMarginBand_def {𝓩 : Type*} (Ψ : Fin K → 𝓩 → ℝ) (δ : ℝ) :
    scoreMarginBand Ψ δ = {z | ∃ i j : Fin K, i ≠ j ∧ |Ψ i z - Ψ j z| ≤ δ} := by rfl
/-- Membership characterization for `scoreMarginBand`. -/
@[simp] theorem mem_scoreMarginBand_iff {𝓩 : Type*} (Ψ : Fin K → 𝓩 → ℝ) (δ : ℝ) (z : 𝓩) :
    z ∈ scoreMarginBand Ψ δ ↔ ∃ i j : Fin K, i ≠ j ∧ |Ψ i z - Ψ j z| ≤ δ := by rfl
/-- Canonical Fisher-pullback quadratic score matching `gaussianMixEnergy` up to
covariance–Fisher mismatch. -/
noncomputable def fisherQuadEnergy (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S G : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ)
    (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2⁻¹ * optimalFisherScale (S c)⁻¹ (G c) *
    ⟪z - μ c, (G c).toEuclideanLin (z - μ c)⟫_ℝ +
    2⁻¹ * Real.log (S c).det - Real.log (π c)
/-- Definitional unfolding of `fisherQuadEnergy`. -/
theorem fisherQuadEnergy_def (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S G : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K) :
    fisherQuadEnergy μ S G π c = fun z ↦
      2⁻¹ * optimalFisherScale (S c)⁻¹ (G c) *
        ⟪z - μ c, (G c).toEuclideanLin (z - μ c)⟫_ℝ +
        2⁻¹ * Real.log (S c).det - Real.log (π c) := by rfl
/-- Pointwise evaluation of `fisherQuadEnergy`. -/
@[simp] theorem fisherQuadEnergy_apply (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S G : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ)
    (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) :
    fisherQuadEnergy μ S G π c z =
      2⁻¹ * optimalFisherScale (S c)⁻¹ (G c) *
        ⟪z - μ c, (G c).toEuclideanLin (z - μ c)⟫_ℝ +
        2⁻¹ * Real.log (S c).det - Real.log (π c) := by rfl
/-- Positive semidefiniteness of `pullbackFisher` on interior Bernoulli probabilities. -/
theorem pullbackFisher_posSemidef (J : Matrix (Fin K) (Fin d) ℝ) {dVec : Fin K → ℝ}
    (hd : ∀ k, dVec k ∈ Set.Ioo (0 : ℝ) 1) : (pullbackFisher J dVec).PosSemidef := by
  rw [pullbackFisher_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun k ↦ inv_nonneg.mpr
    (mul_pos (hd k).1 (sub_pos.mpr (hd k).2)).le).conjTranspose_mul_mul_same J
/-- Positive definiteness of `pullbackFisher` for full-column-rank Jacobian `J`. -/
theorem pullbackFisher_posDef {J : Matrix (Fin K) (Fin d) ℝ} {dVec : Fin K → ℝ}
    (hd : ∀ k, dVec k ∈ Set.Ioo (0 : ℝ) 1) (hJ : Function.Injective J.mulVec) :
    (pullbackFisher J dVec).PosDef := by
  rw [pullbackFisher_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.diagonal fun k ↦
    inv_pos.mpr (mul_pos (hd k).1 (sub_pos.mpr (hd k).2))).conjTranspose_mul_mul_same hJ
/-- Positive-definite matrices on nonempty `ι` have strictly positive Frobenius inner product. -/
theorem frobeniusInner_pos_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) : 0 < ⟪A, B⟫_ℝ := by
  classical
  set U : Matrix ι ι ℝ := (hB.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.1.eigenvalues * Uᵀ := by simpa [U,
    Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1.spectral_theorem
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.1.eq, hB_eq,
    ← Matrix.mul_assoc A _ Uᵀ, Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc Uᵀ A _,
    ← Matrix.mul_assoc (Uᵀ * A) U _, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_pos (fun i _ ↦ mul_pos ?_ (hB.eigenvalues_pos i)) Finset.univ_nonempty
  convert (by simpa only [RCLike.re_to_real, star_trivial] using hA.re_dotProduct_pos fun h0 ↦
    hB.1.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congrFun h0 k) :
      0 < dotProduct (⇑(hB.1.eigenvectorBasis i)) (A *ᵥ ⇑(hB.1.eigenvectorBasis i))) using 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]
/-- Nonnegativity of `eigenLogDispersion`. -/
theorem eigenLogDispersion_nonneg (lam : Fin d → ℝ) : 0 ≤ eigenLogDispersion lam :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `eigenLogDispersion` vanishes on positive eigenvalues iff all eigenvalues equal `1`. -/
theorem eigenLogDispersion_eq_zero_iff {lam : Fin d → ℝ} (hpos : ∀ i, 0 < lam i) :
    eigenLogDispersion lam = 0 ↔ ∀ i, lam i = 1 :=
  (eigenLogDispersion_def lam ▸ Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).trans
    ⟨fun h i ↦ ((Real.log_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).resolve_left
      (hpos i).ne').resolve_right (by linarith [hpos i]), fun h i _ ↦ by simp [h i]⟩
/-- **Cluster separation on `B c = Metric.ball (μ c) (γ / L)`** (`assume:cluster-regularity`). -/
theorem cluster_separation_margin {N : ℕ} {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {dMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} {L γ : ℝ} (hL : 0 < L)
    (hd : ∀ u v, ‖dMap u - dMap v‖ ≤ L * ‖u - v‖) (hsep : ∀ c c' : Fin K, c ≠ c' →
      2 * γ ≤ ‖dMap (μ c) - dMap (μ c')‖) {c c' : Fin K} (hcc' : c ≠ c')
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball (μ c) (γ / L)) :
    ‖dMap z - dMap (μ c)‖ < γ ∧ γ < ‖dMap z - dMap (μ c')‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hnear : ‖dMap z - dMap (μ c)‖ < γ := (hd z (μ c)).trans_lt <| by
    simpa [mul_div_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left hz hL
  exact ⟨hnear, by linarith [hsep c c' hcc', norm_sub_rev (dMap z) (dMap (μ c)) ▸
    norm_sub_le_norm_sub_add_norm_sub (dMap (μ c)) (dMap z) (dMap (μ c'))]⟩
/-- **Outside-neighborhood tail bound** (`assume:cluster-regularity`(c)). -/
theorem measureReal_event_le_sum_ball_add_tail {𝓩 : Type*} [MeasurableSpace 𝓩]
    (ν : Measure 𝓩) [IsFiniteMeasure ν] (B : Fin K → Set 𝓩) (E : Set 𝓩) (c₀ : ℝ)
    (htail : ν.real (⋃ c : Fin K, B c)ᶜ ≤ Real.exp (-c₀)) :
    ν.real E ≤ (∑ c : Fin K, ν.real (B c ∩ E)) + Real.exp (-c₀) :=
  (measureReal_mono fun z hz ↦ (em (z ∈ ⋃ c : Fin K, B c)).imp (fun hU ↦
    let ⟨c, hc⟩ := Set.mem_iUnion.mp hU; Set.mem_iUnion.mpr ⟨c, hc, hz⟩) id).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_iUnion_fintype_le _) htail))
/-- **Local quadratic discrepancy bound on a radius-`R` neighborhood of `μc`**. -/
theorem abs_mahalanobisSq_sub_optimalFisher_le_of_le (μc : EuclideanSpace ℝ (Fin d))
    (Sc Gc : Matrix (Fin d) (Fin d) ℝ) {R : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z - μc‖ ≤ R) :
    |2⁻¹ * mahalanobisSq μc Sc z -
      2⁻¹ * optimalFisherScale Sc⁻¹ Gc * ⟪z - μc, Gc.toEuclideanLin (z - μc)⟫_ℝ| ≤
      2⁻¹ * R ^ 2 * fisherMismatch Sc⁻¹ Gc := by
  set a := optimalFisherScale Sc⁻¹ Gc
  rw [show 2⁻¹ * mahalanobisSq μc Sc z - 2⁻¹ * a * ⟪z - μc, Gc.toEuclideanLin (z - μc)⟫_ℝ =
      2⁻¹ * ⟪z - μc, (Sc⁻¹ - a • Gc).toEuclideanLin (z - μc)⟫_ℝ by
    rw [mahalanobisSq_def, show (Sc⁻¹ - a • Gc).toEuclideanLin (z - μc) = Sc⁻¹.toEuclideanLin
      (z - μc) - a • Gc.toEuclideanLin (z - μc) by simp, inner_sub_right, inner_smul_right]
    ring, abs_mul, abs_of_nonneg (by norm_num), fisherMismatch_def]
  exact (mul_le_mul_of_nonneg_left ((abs_inner_toEuclideanLin_le_frobeniusNorm _ (z - μc)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (z - μc)] : ‖z - μc‖ ^ 2 ≤ R ^ 2)
      (norm_nonneg _))) (by norm_num)).trans_eq (by ring)
/-- **Local quadratic discrepancy bound on `Metric.ball μc (γ / L)`**. -/
theorem abs_mahalanobisSq_sub_optimalFisher_le (μc : EuclideanSpace ℝ (Fin d))
    (Sc Gc : Matrix (Fin d) (Fin d) ℝ) {γ L : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.ball μc (γ / L)) :
    |2⁻¹ * mahalanobisSq μc Sc z -
      2⁻¹ * optimalFisherScale Sc⁻¹ Gc * ⟪z - μc, Gc.toEuclideanLin (z - μc)⟫_ℝ| ≤
      2⁻¹ * (γ / L) ^ 2 * fisherMismatch Sc⁻¹ Gc :=
  abs_mahalanobisSq_sub_optimalFisher_le_of_le μc Sc Gc
    (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
/-- **Gaussian-to-Fisher energy discrepancy bound** on a radius-`R` neighborhood of `μ j`. -/
theorem abs_gaussianMixEnergy_sub_fisherQuadEnergy_le
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S G : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (j : Fin K) {R : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z - μ j‖ ≤ R) :
    |gaussianMixEnergy μ S π j z - fisherQuadEnergy μ S G π j z| ≤
      2⁻¹ * R ^ 2 * fisherMismatch (S j)⁻¹ (G j) := by
  rw [gaussianMixEnergy_apply, fisherQuadEnergy_apply]
  convert abs_mahalanobisSq_sub_optimalFisher_le_of_le (μ j) (S j) (G j) hz using 2; ring
/-- **Affine-invariant score-margin band inclusion**: if `α * Φ j z` approximates `Ψ j z + b z`
within `δ` (`α > 0`) and their argmin assignments disagree at `z`, then `z` lies in
`scoreMarginBand Ψ (2 * δ)`. -/
theorem disagree_mem_scoreMarginBand_of_affine_bound [NeZero K] {𝓩 : Type*}
    {Φ Ψ : Fin K → 𝓩 → ℝ} {b : 𝓩 → ℝ} {z : 𝓩} {α δ : ℝ} (hα : 0 < α)
    (hbound : ∀ j : Fin K, |α * Φ j z - (Ψ j z + b z)| ≤ δ)
    (hne : genVoronoiAssign (fun u c ↦ Φ c u) id z ≠
      genVoronoiAssign (fun u c ↦ Ψ c u) id z) : z ∈ scoreMarginBand Ψ (2 * δ) := by
  let i := genVoronoiAssign (fun u c ↦ Φ c u) id z
  let k := genVoronoiAssign (fun u c ↦ Ψ c u) id z
  have hik : α * Φ i z ≤ α * Φ k z :=
    mul_le_mul_of_nonneg_left (((genVoronoiAssign_eq_iff _ id i z).mp rfl).1 k) hα.le
  have hki : Ψ k z ≤ Ψ i z := ((genVoronoiAssign_eq_iff _ id k z).mp rfl).1 i
  refine ⟨i, k, hne, ?_⟩; rw [abs_of_nonneg (sub_nonneg.mpr hki)]
  linarith [(abs_le.mp (hbound i)).1, (abs_le.mp (hbound k)).2]
/-- **Score-margin band inclusion**. -/
theorem disagree_mem_scoreMarginBand_of_uniform_bound [NeZero K] {𝓩 : Type*}
    {Φ Ψ : Fin K → 𝓩 → ℝ} {z : 𝓩} {δ : ℝ} (hbound : ∀ j : Fin K, |Φ j z - Ψ j z| ≤ δ)
    (hne : genVoronoiAssign (fun u c ↦ Φ c u) id z ≠
      genVoronoiAssign (fun u c ↦ Ψ c u) id z) : z ∈ scoreMarginBand Ψ (2 * δ) :=
  disagree_mem_scoreMarginBand_of_affine_bound (b := fun _ ↦ 0) one_pos
    (fun j ↦ by simpa using hbound j) hne
/-- **Rigorous cluster-margin and Fisher-mismatch diagnostic bound** (`thm:formal-prop30`),
connecting `encoderCodeMap`, `bernoulliNegEntropy`, and `pullbackFisher`. -/
theorem diagnostic_bound_fisher_mismatch {𝓧 : Type*} [MeasurableSpace 𝓧] {N : ℕ} [NeZero K]
    (sys : VAECodebookSystem 𝓧 (EuclideanSpace ℝ (Fin d)) (Fin K))
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (hπ : ∀ c, 0 < π c) (J : Fin K → Matrix (Fin N) (Fin d) ℝ)
    (dMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (hcEnc : sys.cEnc = encoderCodeMap μ S π)
    (hcDec : sys.cDec = decoderCodeMap bernoulliNegEntropy (fun c ↦ dMap (μ c)) dMap)
    {L γ R α ρ Cband c₀ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hR : ∀ c j : Fin K, ‖μ c - μ j‖ + γ / L ≤ R)
    (hDecRem : ∀ c : Fin K, ∀ z ∈ Metric.ball (μ c) (γ / L), ∀ j : Fin K,
      |α * bregmanDivergence bernoulliNegEntropy (dMap z) (dMap (μ j)) -
        (fisherQuadEnergy μ S (fun k ↦ pullbackFisher (J k) (fun i ↦ dMap (μ k) i)) π j z +
          b z)| ≤ ρ * R ^ 2)
    (hBand : ∀ c : Fin K, ∀ δ ≥ 0, (aggModelPosterior sys).real
      (Metric.ball (μ c) (γ / L) ∩ scoreMarginBand
        (fisherQuadEnergy μ S (fun k ↦ pullbackFisher (J k) (fun i ↦ dMap (μ k) i)) π) δ) ≤
      Cband * δ)
    (htail : (aggModelPosterior sys).real (⋃ c : Fin K, Metric.ball (μ c) (γ / L))ᶜ ≤
      Real.exp (-c₀)) :
    1 - codebookAgreement sys ≤
      Real.sqrt (avgVariationalGapReal sys.pData sys.qEnc sys.pPost / 2) +
        (K : ℝ) * Cband * R ^ 2 *
          ((Finset.univ.sup' Finset.univ_nonempty fun c ↦ (π c)⁻¹) *
            ∑ c : Fin K,
              π c * fisherMismatch (S c)⁻¹ (pullbackFisher (J c) (fun i ↦ dMap (μ c) i)) +
            2 * ρ) + Real.exp (-c₀) := by
  have := isProbabilityMeasure_aggModelPosterior sys
  let G : Fin K → Matrix (Fin d) (Fin d) ℝ := fun k ↦ pullbackFisher (J k) (fun i ↦ dMap (μ k) i)
  let Ψ := fisherQuadEnergy μ S G π
  let Mπ := Finset.univ.sup' Finset.univ_nonempty fun c : Fin K ↦ (π c)⁻¹
  let κS := ∑ c : Fin K, π c * fisherMismatch (S c)⁻¹ (G c)
  have hκ_nn c := mul_nonneg (hπ c).le (fisherMismatch_nonneg (S c)⁻¹ (G c))
  have hMπ : 0 ≤ Mπ := (inv_nonneg.mpr (hπ 0).le).trans <|
    Finset.le_sup' (fun c : Fin K ↦ (π c)⁻¹) (Finset.mem_univ (0 : Fin K))
  have hκS : 0 ≤ κS := Finset.sum_nonneg fun c _ ↦ hκ_nn c
  have hκ j : fisherMismatch (S j)⁻¹ (G j) ≤ Mπ * κS := by
    rw [← inv_mul_cancel_left₀ (hπ j).ne' (fisherMismatch (S j)⁻¹ (G j))]
    exact mul_le_mul (Finset.le_sup' (fun c ↦ (π c)⁻¹) (Finset.mem_univ j))
      (Finset.single_le_sum (fun c _ ↦ hκ_nn c) (Finset.mem_univ j)) (hκ_nn j) hMπ
  let δ := R ^ 2 * (Mπ * κS + 2 * ρ)
  have hsub c : Metric.ball (μ c) (γ / L) ∩ disagreeSet sys.cEnc sys.cDec ⊆
      Metric.ball (μ c) (γ / L) ∩ scoreMarginBand Ψ δ := fun z ⟨hzB, hzE⟩ ↦ ⟨hzB, by
    have hband {d₁} (hd : d₁ ≤ δ) : scoreMarginBand Ψ d₁ ⊆ scoreMarginBand Ψ δ :=
      fun _ ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.trans hd⟩
    by_cases h1 : sys.cEnc z = genVoronoiAssign (fun u k ↦ Ψ k u) id z
    · refine hband (by dsimp [δ]; nlinarith [sq_nonneg R, mul_nonneg hMπ hκS]) <|
        disagree_mem_scoreMarginBand_of_affine_bound
          (Φ := fun j u ↦ bregmanDivergence bernoulliNegEntropy (dMap u) (dMap (μ j)))
          (b := b) hα (fun j ↦ hDecRem c z hzB j) fun h2 ↦ (mem_disagreeSet_iff _ _ _).mp hzE <|
            h1.trans ((congrFun hcDec z).trans ((decoderCodeMap_apply ..).trans <|
              (genVoronoiAssign_eq_of_strictOrder_pointwise fun _ _ ↦ Iff.rfl).trans h2)).symm
    · refine hband (by dsimp [δ]; nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) hρ]) <|
        disagree_mem_scoreMarginBand_of_uniform_bound (fun j ↦
          (abs_gaussianMixEnergy_sub_fisherQuadEnergy_le μ S G π j (R := R) (by
            have hzc : ‖z - μ c‖ < γ / L := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
            linarith [norm_sub_le_norm_sub_add_norm_sub z (μ c) (μ j), hR c j])).trans
            (mul_le_mul_of_nonneg_left (hκ j) (by positivity))) ?_
      rwa [show genVoronoiAssign (fun u k ↦ gaussianMixEnergy μ S π k u) id z = sys.cEnc z by
        rw [hcEnc, encoderCodeMap_apply]; rfl]⟩
  have hsum : (∑ c : Fin K, (aggModelPosterior sys).real
      (Metric.ball (μ c) (γ / L) ∩ disagreeSet sys.cEnc sys.cDec)) ≤ (K : ℝ) * (Cband * δ) :=
    (Finset.sum_le_sum fun c _ ↦ (measureReal_mono (hsub c)).trans <| hBand c δ <|
      mul_nonneg (sq_nonneg _)
        (by linarith [mul_nonneg hMπ hκS])).trans_eq (by simp [Finset.sum_const])
  have htail_b := (avgModelDisagree_eq_aggModelPosterior sys ▸
    measureReal_event_le_sum_ball_add_tail (aggModelPosterior sys) _ _ c₀ htail).trans
    (add_le_add hsum le_rfl)
  dsimp [δ, Mπ, κS, G] at htail_b
  linarith [le_abs_self (1 - codebookAgreement sys - avgModelDisagree sys),
    abs_one_sub_agreement_sub_avgModelDisagree_le_pinsker sys hfin]
end FisherMismatch

/-! ### Section 4: Continuous–VQ Spectrum and Tier-3 Limit (`prop:spectrum`) -/
section VQVAELimit
variable {𝓧 : Type*} {d N K : ℕ}
section VQEncoder
variable [NeZero K] (e : Fin K → EuclideanSpace ℝ (Fin d))
/-- Nearest-codebook VQ-VAE encoder $c^{\mathrm{VQ}}_{\mathrm{enc}}(z) =
\mathrm{arg\,min}_k \|z - e_k\|^2$ (`prop:vqvae-reduction`). -/
noncomputable def vqEncoderCode (z : EuclideanSpace ℝ (Fin d)) : Fin K :=
  genVoronoiAssign (fun u k ↦ ‖u - e k‖ ^ 2) id z
/-- Definitional unfolding of `vqEncoderCode`. -/
theorem vqEncoderCode_def :
    vqEncoderCode e = fun z ↦ genVoronoiAssign (fun u k ↦ ‖u - e k‖ ^ 2) id z := by rfl
/-- Pointwise evaluation of `vqEncoderCode`. -/
@[simp] theorem vqEncoderCode_apply (z : EuclideanSpace ℝ (Fin d)) :
    vqEncoderCode e z = genVoronoiAssign (fun u k ↦ ‖u - e k‖ ^ 2) id z := by rfl
/-- Measurability of the nearest-codebook VQ-VAE encoder `vqEncoderCode`. -/
theorem measurable_vqEncoderCode : Measurable (vqEncoderCode e) :=
  vqEncoderCode_def e ▸ measurable_genVoronoiAssign _ _ fun _ ↦
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
/-- **VQ-VAE encoder reduction** (`prop:vqvae-reduction`). -/
theorem vqEncoderCode_eq_encoderCodeMap {σ : ℝ} (hσ : 0 < σ) (z : EuclideanSpace ℝ (Fin d)) :
    vqEncoderCode e z = encoderCodeMap e (fun _ ↦ (σ ^ 2) • 1) (fun _ ↦ (K : ℝ)⁻¹) z := by
  rw [encoderCodeMap_isotropic_eq_weight e hσ (fun _ ↦ rfl) (fun _ ↦ rfl) z, vqEncoderCode_apply]
  exact genVoronoiAssign_eq_of_strictOrder_pointwise fun _ _ ↦ Iff.rfl
/-- Inside `Metric.ball (e k) r` with `2 * r ≤ ‖e k - e j‖` (`j ≠ k`), `vqEncoderCode e z = k`. -/
theorem vqEncoderCode_eq_of_ball {k : Fin K} {r : ℝ}
    (hsep : ∀ j : Fin K, j ≠ k → 2 * r ≤ ‖e k - e j‖) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.ball (e k) r) : vqEncoderCode e z = k := by
  rw [Metric.mem_ball, dist_eq_norm] at hz; rw [vqEncoderCode_apply]
  refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_; change ‖z - e k‖ ^ 2 < ‖z - e j‖ ^ 2
  exact pow_lt_pow_left₀ (by linarith [hsep j hj, norm_sub_rev (e k) z ▸
    norm_sub_le_norm_sub_add_norm_sub (e k) z (e j)]) (norm_nonneg _) two_ne_zero
end VQEncoder
/-- **Bernoulli decoder interior cell existence** (`app:vqvae-limit`). -/
theorem decoderCodeMap_bernoulli_exists_ball_subset [NeZero K]
    {e : Fin K → EuclideanSpace ℝ (Fin d)} {dProt : Fin K → EuclideanSpace ℝ (Fin N)}
    {dMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hk_eq : ∀ c, dProt c = dMap (e c)) (hProt : ∀ c i, dProt c i ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : ∀ c c' : Fin K, c ≠ c' → dProt c ≠ dProt c')
    (hcont : ∀ c, ContinuousAt dMap (e c)) (k : Fin K) :
    ∃ r > 0, ∀ z ∈ Metric.ball (e k) r, decoderCodeMap bernoulliNegEntropy dProt dMap z = k := by
  have hc m : ContinuousAt (fun z ↦ bregmanDivergence bernoulliNegEntropy (dMap z) (dProt m))
      (e k) := by
    simp_rw [bregmanDivergence_def]
    exact ((continuous_bernoulliNegEntropy.continuousAt.comp (hcont k)).sub
      continuousAt_const).sub ((fderiv ℝ bernoulliNegEntropy
        (dProt m)).continuous.continuousAt.comp ((hcont k).sub continuousAt_const))
  have hpos {j} (hjk : j ≠ k) : 0 < bregmanDivergence bernoulliNegEntropy (dMap (e k))
      (dProt j) - bregmanDivergence bernoulliNegEntropy (dMap (e k)) (dProt k) := by
    rw [sub_pos, ← hk_eq k, bregmanDivergence_self,
      bregmanDivergence_bernoulliNegEntropy_eq_sum_binaryKL
        (fun i ↦ Ioo_subset_Icc_self (hProt k i)) (hProt j)]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp (mt PiLp.ext (hdist k j hjk.symm))
    exact Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨i₀, Finset.mem_univ i₀,
      ENNReal.toReal_pos (fun h0 ↦ hi₀ (congrArg Subtype.val (binaryKL_eq_zero_iff.mp h0)))
        (binaryKL_ne_top_of_pos_of_lt_one ⟨_, Ioo_subset_Icc_self (hProt k i₀)⟩
          (hProt j i₀).1 (hProt j i₀).2)⟩
  have hopen j (hjk : j ≠ k) := Metric.eventually_nhds_iff_ball.mp
    (((hc j).sub (hc k)).eventually (lt_mem_nhds (hpos hjk)))
  let rOf : Fin K → ℝ := fun j ↦ if h : j = k then 1 else (hopen j h).choose
  refine ⟨Finset.univ.inf' Finset.univ_nonempty rOf, (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
    dsimp [rOf]; split_ifs with h; exacts [one_pos, (hopen j h).choose_spec.1], fun z hz ↦ ?_⟩
  rw [decoderCodeMap_apply]; refine genVoronoiAssign_eq_of_strict _ _ fun j hj ↦
    sub_pos.mp ((hopen j hj).choose_spec.2 z (Metric.ball_subset_ball
      ((Finset.inf'_le rOf (Finset.mem_univ j)).trans_eq (by simp [rOf, hj])) hz))
/-- Isotropic Gaussian latent kernel on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def isotropicGaussianLatentKernel [MeasurableSpace 𝓧]
    (m : 𝓧 → EuclideanSpace ℝ (Fin d)) (σSq : ℝ≥0) (hm : Measurable m) :
    Kernel 𝓧 (EuclideanSpace ℝ (Fin d)) :=
  (diagGaussianKernel (fun x i ↦ m x i) (fun _ _ ↦ σSq) (measurable_pi_iff.mpr fun i ↦
    (PiLp.continuous_apply 2 _ i).measurable.comp hm) measurable_const).map (WithLp.toLp 2)
/-- Pointwise evaluation of `isotropicGaussianLatentKernel`. -/
@[simp] theorem isotropicGaussianLatentKernel_apply [MeasurableSpace 𝓧]
    (m : 𝓧 → EuclideanSpace ℝ (Fin d)) (σSq : ℝ≥0) (hm : Measurable m) (x : 𝓧) :
    isotropicGaussianLatentKernel m σSq hm x =
      (Measure.pi fun i : Fin d ↦ gaussianReal (m x i) σSq).map (WithLp.toLp 2) := by
  rw [isotropicGaussianLatentKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 (Fin d → ℝ)),
    diagGaussianKernel_apply]
/-- Definitional unfolding of `isotropicGaussianLatentKernel`. -/
theorem isotropicGaussianLatentKernel_def [MeasurableSpace 𝓧]
    (m : 𝓧 → EuclideanSpace ℝ (Fin d)) (σSq : ℝ≥0) (hm : Measurable m) :
    (isotropicGaussianLatentKernel m σSq hm : 𝓧 → Measure (EuclideanSpace ℝ (Fin d))) =
      fun x ↦ (Measure.pi fun i : Fin d ↦ gaussianReal (m x i) σSq).map (WithLp.toLp 2) :=
  funext fun x ↦ isotropicGaussianLatentKernel_apply m σSq hm x
/-- `isotropicGaussianLatentKernel` is a Markov kernel. -/
instance isMarkovKernel_isotropicGaussianLatentKernel [MeasurableSpace 𝓧]
    (m : 𝓧 → EuclideanSpace ℝ (Fin d)) (σSq : ℝ≥0) (hm : Measurable m) :
    IsMarkovKernel (isotropicGaussianLatentKernel m σSq hm) := by
  rw [isotropicGaussianLatentKernel]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
/-- **Isotropic Gaussian ball concentration** (`prop:vqvae-reduction`). -/
theorem measureReal_compl_ball_toLp_pi_gaussianReal_le (m : EuclideanSpace ℝ (Fin d)) (σSq : ℝ≥0)
    {r : ℝ} (hr : 0 < r) : ((Measure.pi fun i : Fin d ↦
      gaussianReal (m i) σSq).map (WithLp.toLp 2)).real (Metric.ball m r)ᶜ ≤
      (d : ℝ) * (σSq : ℝ) / r ^ 2 := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun i : Fin d ↦ gaussianReal (m i) σSq
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (Metric.ball m r)ᶜ =
      {z : Fin d → ℝ | r ^ 2 ≤ ∑ i : Fin d, (z i - m i) ^ 2} := by
    ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt,
      Set.mem_ofPred_eq, ← pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq]; rfl
  have hint (i : Fin d) : Integrable (fun z : Fin d → ℝ ↦ (z i - m i) ^ 2) μ :=
    (measurePreserving_eval (fun j ↦ gaussianReal (m j) σSq) i).integrable_comp_of_integrable
      (integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) (m i))
  have hterm (i : Fin d) : ∫ z, (z i - m i) ^ 2 ∂μ = (σSq : ℝ) := by
    rw [integral_comp_eval (μ := fun j ↦ gaussianReal (m j) σSq) (f := fun t ↦ (t - m i) ^ 2)
      (by fun_prop), integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) (m i),
      variance_id_gaussianReal, integral_id_gaussianReal]; simp
  rw [Measure.real, Measure.map_apply (WithLp.measurable_toLp 2 _)
    Metric.isOpen_ball.measurableSet.compl, hpre, ← Measure.real]
  exact (le_div_iff₀' (sq_pos_of_pos hr)).mpr <| by
    simpa [integral_finsetSum _ fun i _ ↦ hint i, hterm] using
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun z ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i - m i))
        (integrable_finsetSum Finset.univ fun i _ ↦ hint i) (r ^ 2)
/-- **Quantitative Tier-3 VQ-VAE agreement lower bound** (`prop:vqvae-reduction`). -/
theorem vqvae_codebookAgreement_ge_one_sub [MeasurableSpace 𝓧] (pData : Measure 𝓧)
    [IsProbabilityMeasure pData] (pPost : Kernel 𝓧 (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel pPost] (e : Fin K → EuclideanSpace ℝ (Fin d)) (kEnc : 𝓧 → Fin K)
    (hkEnc : Measurable kEnc) (cEnc cDec : EuclideanSpace ℝ (Fin d) → Fin K)
    (hcEnc : Measurable cEnc) (hcDec : Measurable cDec) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k : Fin K, Metric.ball (e k) r ⊆ agreeSet cEnc cDec) (σSq : ℝ≥0) :
    let qEnc := isotropicGaussianLatentKernel (fun x ↦ e (kEnc x)) σSq
      ((measurable_of_countable e).comp hkEnc)
    let sys : VAECodebookSystem 𝓧 (EuclideanSpace ℝ (Fin d)) (Fin K) :=
      ⟨pData, qEnc, pPost, cEnc, cDec, inferInstance, inferInstance, inferInstance, hcEnc, hcDec⟩
    1 - (d : ℝ) * (σSq : ℝ) / r ^ 2 ≤ codebookAgreement sys ∧
      interCodeInterference sys ≤ (d : ℝ) * (σSq : ℝ) / r ^ 2 := by
  intro qEnc sys; suffices hint : interCodeInterference sys ≤ (d : ℝ) * (σSq : ℝ) / r ^ 2 from
    ⟨by linarith [interCodeInterference_eq_one_sub sys], hint⟩
  have hm : Measurable fun x ↦ perExampleEncoderDisagree sys x := by
    simp_rw [perExampleEncoderDisagree_def, Measure.real]
    exact (Kernel.measurable_coe qEnc (measurableSet_disagreeSet hcEnc hcDec)).ennreal_toReal
  rw [interCodeInterference_eq_one_sub, ← avgEncoderDisagree_eq_one_sub_agreement,
    avgEncoderDisagree_def]
  refine (integral_mono (Integrable.of_mem_Icc 0 1 hm.aemeasurable <| Filter.Eventually.of_forall
    fun _ ↦ perExampleEncoderDisagree_def sys _ ▸ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (integrable_const _) fun x ↦ ?_).trans_eq (by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  rw [perExampleEncoderDisagree_def, isotropicGaussianLatentKernel_apply]
  exact (measureReal_mono (s₂ := (Metric.ball (e (kEnc x)) r)ᶜ) fun z hz hzin ↦
    (mem_disagreeSet_iff cEnc cDec z).mp hz ((mem_agreeSet_iff cEnc cDec z).mp
      (hball (kEnc x) hzin))).trans (measureReal_compl_ball_toLp_pi_gaussianReal_le _ _ hr)
/-- **Tier-3 VQ-VAE limit** (`prop:spectrum`, `prop:vqvae-reduction`). -/
theorem tendsto_vqvae_codebookAgreement_one [MeasurableSpace 𝓧] [NeZero K] (pData : Measure 𝓧)
    [IsProbabilityMeasure pData] (pPost : Kernel 𝓧 (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel pPost] (e : Fin K → EuclideanSpace ℝ (Fin d)) (kEnc : 𝓧 → Fin K)
    (hkEnc : Measurable kEnc) (dProt : Fin K → EuclideanSpace ℝ (Fin N))
    (dMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (hdMap : Measurable dMap)
    (hk_eq : ∀ c, dProt c = dMap (e c)) (hProt : ∀ c i, dProt c i ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : ∀ c c' : Fin K, c ≠ c' → dProt c ≠ dProt c') (hcont : ∀ c, ContinuousAt dMap (e c))
    (he_sep : ∃ r > 0, ∀ c c' : Fin K, c ≠ c' → 2 * r ≤ ‖e c - e c'‖) :
    Filter.Tendsto (fun σSq : ℝ≥0 ↦ codebookAgreement ⟨pData, isotropicGaussianLatentKernel
      (fun x ↦ e (kEnc x)) σSq ((measurable_of_countable e).comp hkEnc), pPost, vqEncoderCode e,
      decoderCodeMap bernoulliNegEntropy dProt dMap, inferInstance, inferInstance, inferInstance,
      measurable_vqEncoderCode e, measurable_decoderCodeMap_bernoulli dProt hdMap⟩)
      (nhds 0) (nhds 1) := by
  obtain ⟨r₀, hr₀, hsep₀⟩ := he_sep
  have hdec := decoderCodeMap_bernoulli_exists_ball_subset hk_eq hProt hdist hcont
  let r := min r₀ (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (hdec k).choose)
  have hr : 0 < r := lt_min hr₀ ((Finset.lt_inf'_iff _).mpr fun k _ ↦ (hdec k).choose_spec.1)
  have hball k : Metric.ball (e k) r ⊆ agreeSet (vqEncoderCode e)
      (decoderCodeMap bernoulliNegEntropy dProt dMap) := fun z hz ↦ (mem_agreeSet_iff _ _ _).mpr
    ((vqEncoderCode_eq_of_ball e (fun j hj ↦ hsep₀ k j hj.symm) (Metric.ball_subset_ball
      (min_le_left _ _) hz)).trans ((hdec k).choose_spec.2 z (Metric.ball_subset_ball
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))) hz)).symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (d : ℝ))).mul
      (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0)))).div_const (r ^ 2)))
    tendsto_const_nhds (fun σSq ↦ (vqvae_codebookAgreement_ge_one_sub pData pPost e kEnc hkEnc _ _
      (measurable_vqEncoderCode e) (measurable_decoderCodeMap_bernoulli dProt hdMap)
      hr hball σSq).1) (fun _ ↦ codebookAgreement_le_one _)
end VQVAELimit

/-! ### Section 5: Non-Vacuity Witnesses -/
section WitnessHelpers
private lemma hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹)
      ((1 + Real.exp (-t))⁻¹ * (1 - (1 + Real.exp (-t))⁻¹)) t := by
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  convert ((hasDerivAt_neg t).exp.const_add (1 : ℝ)).inv hpos.ne' using 1
  field_simp [hpos.ne']; ring
private lemma abs_sigmoid_sub_le (a b : ℝ) :
    |(1 + Real.exp (-a))⁻¹ - (1 + Real.exp (-b))⁻¹| ≤ 4⁻¹ * |a - b| := by
  have hbd (t : ℝ) : ‖deriv (fun u ↦ (1 + Real.exp (-u))⁻¹) t‖ ≤ 4⁻¹ := by
    rw [(hasDerivAt_sigmoid t).deriv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])).le))]
    nlinarith [sq_nonneg ((1 + Real.exp (-t))⁻¹ - 2⁻¹)]
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_sigmoid t).differentiableAt) (fun t _ ↦ hbd t)
    (Set.mem_univ b) (Set.mem_univ a)
private lemma abs_log_one_add_exp_sub_le (a b : ℝ) :
    |Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b)| ≤ |a - b| := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  have hd (t : ℝ) : HasDerivAt g (Real.exp t / (1 + Real.exp t)) t :=
    ((Real.hasDerivAt_exp t).const_add (1 : ℝ)).log (by positivity)
  have hbd (t : ℝ) : ‖deriv g t‖ ≤ 1 := by
    rw [(hd t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos t])
  simpa only [Real.norm_eq_abs, abs_sub_comm, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hd t).differentiableAt)
      (fun t _ ↦ hbd t) (Set.mem_univ b) (Set.mem_univ a)
private lemma norm_bernoulliSigmoid_sub_le (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖bernoulliSigmoid u - bernoulliSigmoid v‖ ≤ 4⁻¹ * ‖u - v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, bernoulliSigmoid_apply, mul_pow, sq_abs, Real.norm_eq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_sigmoid_sub_le (u i) (v i)) 2
private lemma continuous_bernoulliSigmoid2 : Continuous (bernoulliSigmoid (K := 2)) := by
  rw [bernoulliSigmoid_def]; exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    (continuous_const.add (Real.continuous_exp.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) k).continuous.neg)).inv₀
      fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'
private lemma abs_bregman_bernoulliSigmoid_le (z w : EuclideanSpace ℝ (Fin 2))
    (h : ‖z - w‖ ≤ 5 / 2) :
    |bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid z) (bernoulliSigmoid w)| ≤ 10 := by
  rw [← bregmanDivergence_bernoulliDualPot_eq_bernoulliNegEntropy w z,
    (hasGradientAt_bernoulliDualPot z).hasFDerivAt.bregmanDivergence_eq w,
    InnerProductSpace.toDual_apply_apply, bernoulliDualPot_apply, bernoulliDualPot_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  have hcoord (k : Fin 2) : |Real.log (1 + Real.exp (w k)) - Real.log (1 + Real.exp (z k)) -
      bernoulliSigmoid z k * (w k - z k)| ≤ 5 := by
    have hwk : |w k - z k| ≤ 5 / 2 := by
      rw [abs_sub_comm]; refine le_trans ?_ h
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - w) k
    have hsig : |bernoulliSigmoid z k| ≤ 1 := abs_le.mpr
      ⟨by linarith [(bernoulliSigmoid_mem_Ioo z k).1], (bernoulliSigmoid_mem_Ioo z k).2.le⟩
    have hm := mul_le_mul_of_nonneg_right hsig (abs_nonneg (w k - z k))
    linarith [abs_sub (Real.log (1 + Real.exp (w k)) - Real.log (1 + Real.exp (z k)))
      (bernoulliSigmoid z k * (w k - z k)), abs_log_one_add_exp_sub_le (w k) (z k),
      abs_mul (bernoulliSigmoid z k) (w k - z k)]
  rw [show (∑ k : Fin 2, Real.log (1 + Real.exp (w k))) -
      (∑ k : Fin 2, Real.log (1 + Real.exp (z k))) -
      dotProduct (w - z) (star (bernoulliSigmoid z)) = ∑ k : Fin 2, (Real.log (1 + Real.exp (w k))
      - Real.log (1 + Real.exp (z k)) - bernoulliSigmoid z k * (w k - z k)) by
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, star_trivial, PiLp.sub_apply]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
    rw [Fin.sum_univ_two]; linarith [hcoord 0, hcoord 1]
private lemma dirac_apply_eq_zero_of_notMem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x : α} {s : Set α} (hx : x ∉ s) : Measure.dirac x s = 0 :=
  le_antisymm ((measure_mono (Set.subset_compl_singleton_iff.mpr hx)).trans_eq <| by
    simp [Measure.dirac_apply' _ (measurableSet_singleton x).compl]) bot_le
private lemma log_one_add_exp_diff :
    Real.log (1 + Real.exp 1) - Real.log (1 + Real.exp (-1)) = 1 := by
  rw [← Real.log_div (by positivity) (by positivity), Real.exp_neg]; have := Real.exp_pos 1
  rw [show (1 + Real.exp 1) / (1 + (Real.exp 1)⁻¹) = Real.exp 1 by field_simp; ring, Real.log_exp]
private noncomputable def wMu : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[1, 0]]
private noncomputable def wZ0 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 20, 0]
private noncomputable def wS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal ![(2⁻¹ : ℝ), 1]
private noncomputable def wPi : Fin 2 → ℝ := ![5 / 8, 3 / 8]
private noncomputable def wJ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun c ↦ Matrix.diagonal fun i ↦ bernoulliSigmoid (wMu c) i * (1 - bernoulliSigmoid (wMu c) i)
private noncomputable def wG : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun c ↦ pullbackFisher (wJ c) (fun i ↦ bernoulliSigmoid (wMu c) i)
private noncomputable def wP1 : ℝ := (1 + Real.exp (-1))⁻¹ * (1 - (1 + Real.exp (-1))⁻¹)
private def wS0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
private noncomputable def wG0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![wP1, 4⁻¹]
private noncomputable def wB : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ 2⁻¹ * Real.log (2⁻¹) - Real.log (3 / 8)
private noncomputable def wM3 (a b c : ℝ≥0∞) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  a • Measure.dirac (wMu 0) + b • Measure.dirac (wMu 1) + c • Measure.dirac wZ0
private lemma wM3_apply (a b c : ℝ≥0∞) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    wM3 a b c s =
      a * Measure.dirac (wMu 0) s + b * Measure.dirac (wMu 1) s + c * Measure.dirac wZ0 s := by
  simp only [wM3, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
private noncomputable def wPM : Measure (EuclideanSpace ℝ (Fin 2)) := wM3 (3 / 8) (3 / 8) (1 / 4)
private noncomputable def wQM : Measure (EuclideanSpace ℝ (Fin 2)) := wM3 (1 / 4) (1 / 2) (1 / 4)
private lemma wLog_pi_diff : Real.log (wPi 0) - Real.log (wPi 1) = Real.log (5 / 3) := by
  rw [← Real.log_div (by norm_num [wPi]) (by norm_num [wPi])]; norm_num [wPi]
private lemma wP1_bounds : 0 < wP1 ∧ wP1 ≤ 4⁻¹ ∧ (19 : ℝ) / 100 < wP1 ∧ wP1 < 1 / 5 := by
  have hp1_eq : wP1 = Real.exp 1 / (1 + Real.exp 1) ^ 2 := by
    dsimp [wP1]; rw [Real.exp_neg]; have := Real.exp_pos 1; field_simp; ring
  have := Real.exp_one_gt_d9; have := Real.exp_one_lt_d9
  refine ⟨mul_pos (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by linarith [Real.exp_pos (-1)]))),
    by dsimp only [wP1]; nlinarith [sq_nonneg ((1 + Real.exp (-1))⁻¹ - 2⁻¹)],
    by rw [hp1_eq, lt_div_iff₀ (by positivity)]; nlinarith,
    by rw [hp1_eq, div_lt_iff₀ (by positivity)]; nlinarith⟩
open scoped Matrix.Norms.Frobenius in
private lemma wScale_bounds : 0 < optimalFisherScale wS0 wG0 ∧ optimalFisherScale wS0 wG0 < 7 ∧
    (24 : ℝ) / 10 < 2 * optimalFisherScale wS0 wG0 * wP1 ∧ 0 < fisherMismatch wS0 wG0 ∧
    ‖wG0‖ ≤ 2⁻¹ := by
  obtain ⟨_, hp1_le, hp1_lo, hp1_hi⟩ := wP1_bounds
  have hinner : ⟪wS0, wG0⟫_ℝ = 2 * wP1 + 4⁻¹ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [wS0, wG0, Fin.sum_univ_two]
  have hnorm : ‖wG0‖ ^ 2 = wP1 ^ 2 + 16⁻¹ := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [wG0, Fin.sum_univ_two]; ring
  have hscale : optimalFisherScale wS0 wG0 = (2 * wP1 + 4⁻¹) / (wP1 ^ 2 + 16⁻¹) := by
    rw [optimalFisherScale_def, hinner, hnorm]
  have hden : 0 < wP1 ^ 2 + 16⁻¹ := by positivity
  have hfm_pos : 0 < fisherMismatch wS0 wG0 :=
    lt_of_le_of_ne (fisherMismatch_nonneg wS0 wG0) (Ne.symm fun h0 ↦ by
      obtain ⟨a, _, ha⟩ := (fisherMismatch_eq_zero_iff (fun h ↦ by
        have := congrFun₂ h 1 1; simp [wG0] at this) (by linarith)).mp h0
      have h00 := congrFun₂ ha 0 0; have h11 := congrFun₂ ha 1 1
      simp [wS0, wG0] at h00 h11; nlinarith)
  refine ⟨by rw [hscale]; exact div_pos (by linarith) hden,
    by rw [hscale, div_lt_iff₀ hden]; nlinarith,
    by rw [hscale, show 2 * ((2 * wP1 + 4⁻¹) / (wP1 ^ 2 + 16⁻¹)) * wP1 =
      (2 * wP1 * (2 * wP1 + 4⁻¹)) / (wP1 ^ 2 + 16⁻¹) by ring, lt_div_iff₀ hden]; nlinarith,
    hfm_pos, le_of_sq_le_sq (by rw [hnorm]; nlinarith) (by norm_num)⟩
private lemma wS_inv (c : Fin 2) : (wS c)⁻¹ = wS0 := Matrix.inv_eq_right_inv <| by
  simp only [wS, wS0,
    Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
private lemma wS_det (c : Fin 2) : (wS c).det = 2⁻¹ := by
  simp [wS, Matrix.det_diagonal, Fin.prod_univ_two]
private lemma wG_eq (c : Fin 2) : wG c = wG0 := by
  simp only [wG, pullbackFisher_def, wJ, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    wG0]
  congr 1; ext i
  have hw : 0 < bernoulliSigmoid (wMu c) i * (1 - bernoulliSigmoid (wMu c) i) :=
    mul_pos (bernoulliSigmoid_mem_Ioo _ _).1 (sub_pos.mpr (bernoulliSigmoid_mem_Ioo _ _).2)
  rw [mul_inv_cancel₀ hw.ne', one_mul]
  fin_cases c <;> fin_cases i <;> simp only [wMu, bernoulliSigmoid_apply, wP1, Fin.zero_eta,
    Fin.isValue, Matrix.cons_val_zero, neg_neg] <;> norm_num
  have := Real.exp_pos 1; rw [Real.exp_neg]; field_simp; ring
private lemma wNorms : ‖wMu 0 - wMu 1‖ = 2 ∧ ‖wZ0 - wMu 0‖ = 21 / 20 ∧ ‖wZ0 - wMu 1‖ = 19 / 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq]; simp [wMu, wZ0, Fin.sum_univ_two]; norm_num)
private lemma wR_le (c j : Fin 2) : ‖wMu c - wMu j‖ + (8⁻¹ : ℝ) / 4⁻¹ ≤ 5 / 2 := by
  fin_cases c <;> fin_cases j <;> simp [wNorms.1, norm_sub_rev] <;> norm_num
private lemma wM3_prob {a b c : ℝ≥0} (h : a + b + c = 1) : IsProbabilityMeasure (wM3 a b c) := ⟨by
  rw [wM3_apply]; simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]; simpa [ENNReal.coe_add] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h⟩
private lemma wPM_prob : IsProbabilityMeasure wPM :=
  (show wPM = wM3 ((3 / 8 : ℝ≥0) : ℝ≥0∞) ((3 / 8 : ℝ≥0) : ℝ≥0∞) ((1 / 4 : ℝ≥0) : ℝ≥0∞) by
    simp [wPM, ENNReal.coe_div]) ▸ wM3_prob (by norm_num)
private lemma wQM_prob : IsProbabilityMeasure wQM :=
  (show wQM = wM3 ((1 / 4 : ℝ≥0) : ℝ≥0∞) ((1 / 2 : ℝ≥0) : ℝ≥0∞) ((1 / 4 : ℝ≥0) : ℝ≥0∞) by
    simp [wQM]) ▸ wM3_prob (by norm_num)
private lemma wNePts : wMu 0 ≠ wMu 1 ∧ wMu 0 ≠ wZ0 ∧ wMu 1 ≠ wZ0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h <;> norm_num [wMu, wZ0] at h0
private lemma wKL_pos_and_ne_top : 0 < klDiv wQM wPM ∧ klDiv wQM wPM ≠ ⊤ := by
  have _ := wPM_prob; have _ := wQM_prob
  have hpos : 0 < klDiv wQM wPM := pos_iff_ne_zero.mpr fun h0 ↦ by
    have hpt := congrArg (fun m : Measure _ ↦ (m {wMu 0}).toReal) (klDiv_eq_zero_iff.mp h0)
    simp [wQM, wPM, wM3_apply, Measure.dirac_apply', wNePts.1.symm, wNePts.2.1.symm] at hpt
    norm_num at hpt
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![wMu 0, wMu 1, wZ0]
  have hpts : Measurable pts := measurable_of_countable pts
  let mkF (a b c : ℝ≥0∞) : Measure (Fin 3) := a • .dirac 0 + b • .dirac 1 + c • .dirac 2
  have hmap a b c : (mkF a b c).map pts = wM3 a b c := by
    rw [Measure.map_add _ _ hpts, Measure.map_add _ _ hpts, Measure.map_smul _ hpts.aemeasurable,
      Measure.map_smul _ hpts.aemeasurable, Measure.map_smul _ hpts.aemeasurable,
      Measure.map_dirac, Measure.map_dirac, Measure.map_dirac]; rfl
  let pF := mkF (3 / 8) (3 / 8) (1 / 4); let qF := mkF (1 / 4) (1 / 2) (1 / 4)
  have _ : IsFiniteMeasure pF := ⟨by simp [pF, mkF, ENNReal.add_lt_top, ENNReal.div_lt_top]⟩
  have _ : IsFiniteMeasure qF := ⟨by simp [qF, mkF, ENNReal.add_lt_top]⟩
  have hac : qF ≪ pF := fun s hs ↦ by
    rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hle := (measure_mono (Set.singleton_subset_iff.mpr hi)).trans_eq hs
      rw [nonpos_iff_eq_zero] at hle; fin_cases i <;> simp [pF, mkF] at hle]; simp
  exact ⟨hpos, by
    rw [wQM, wPM, ← hmap (1 / 4) (1 / 2) (1 / 4), ← hmap (3 / 8) (3 / 8) (1 / 4)]
    exact ne_top_of_le_ne_top (klDiv_ne_top hac Integrable.of_finite) (klDiv_map_le qF pF hpts)⟩
private lemma wNe_sigmoid_mu (c c' : Fin 2) (hcc' : c ≠ c') :
    bernoulliSigmoid (wMu c) ≠ bernoulliSigmoid (wMu c') := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  fin_cases c <;> fin_cases c' <;> simp [wMu, bernoulliSigmoid_apply] at hcc' h0 <;>
    linarith [Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)]
private lemma hasFDerivAt_bernoulliSigmoid2 (c : Fin 2) :
    HasFDerivAt (bernoulliSigmoid (K := 2)) (wJ c).toEuclideanLin.toContinuousLinearMap
      (wMu c) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hi i := (hasDerivAt_sigmoid (wMu c i)).comp_hasFDerivAt (wMu c)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) i).hasFDerivAt
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp (wMu c) (hasFDerivAt_pi.mpr hi)
  rw [bernoulliSigmoid_def, show (fun θ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦
      (1 + Real.exp (-θ i))⁻¹) = fun x ↦ e.symm (fun i ↦ (1 + Real.exp (-x i))⁻¹) from
    funext fun x ↦ (PiLp.continuousLinearEquiv_symm_apply 2 ℝ (fun _ : Fin 2 ↦ ℝ)
      (fun i ↦ (1 + Real.exp (-x i))⁻¹)).symm]
  refine hcomp.congr_fderiv ?_
  ext v i; simp [e, wJ, bernoulliSigmoid_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, PiLp.proj_apply]
private lemma wCodes_at_mu :
    encoderCodeMap wMu wS wPi (wMu 0) = 0 ∧ encoderCodeMap wMu wS wPi (wMu 1) = 1 ∧
      decoderCodeMap bernoulliNegEntropy (fun c ↦ bernoulliSigmoid (wMu c))
        bernoulliSigmoid (wMu 0) = 0 ∧
      decoderCodeMap bernoulliNegEntropy (fun c ↦ bernoulliSigmoid (wMu c))
        bernoulliSigmoid (wMu 1) = 1 := by
  have hmah_ne {c j : Fin 2} (h : c ≠ j) : mahalanobisSq (wMu j) (wS j) (wMu c) = 8 := by
    rw [mahalanobisSq_def, wS_inv j, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases c <;> fin_cases j <;> simp_all [wS0, wMu, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num
  have hlog_le : Real.log (5 / 3 : ℝ) ≤ 2 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
  have hlog_pos : 0 < Real.log (5 / 3 : ℝ) := Real.log_pos (by norm_num)
  have henc (c : Fin 2) : encoderCodeMap wMu wS wPi (wMu c) = c :=
    (encoderCodeMap_apply wMu wS wPi _).trans <| genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ by
      rw [gaussianMixEnergy_apply, gaussianMixEnergy_apply, wS_det c, wS_det j,
        mahalanobisSq_self, hmah_ne hj.symm]
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        first | exact absurd rfl hj | linarith [wLog_pi_diff]
  have hdec (c : Fin 2) : decoderCodeMap bernoulliNegEntropy
      (fun k ↦ bernoulliSigmoid (wMu k)) bernoulliSigmoid (wMu c) = c :=
    let ⟨_, hr, hb⟩ := decoderCodeMap_bernoulli_exists_ball_subset (fun _ ↦ rfl)
      (fun k i ↦ bernoulliSigmoid_mem_Ioo (wMu k) i) wNe_sigmoid_mu
      (fun _ ↦ continuous_bernoulliSigmoid2.continuousAt) c
    hb (wMu c) (Metric.mem_ball_self hr)
  exact ⟨henc 0, henc 1, hdec 0, hdec 1⟩
private lemma wCodes_z0 : encoderCodeMap wMu wS wPi wZ0 = 0 ∧
    decoderCodeMap bernoulliNegEntropy (fun c ↦ bernoulliSigmoid (wMu c))
      bernoulliSigmoid wZ0 = 1 := by
  refine ⟨(encoderCodeMap_apply wMu wS wPi wZ0).trans <| genVoronoiAssign_eq_of_strict _ _
      fun j hj ↦ ?_, (decoderCodeMap_apply bernoulliNegEntropy _ _ wZ0).trans <|
      genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ ?_⟩
  · fin_cases j; · exact absurd rfl hj
    change gaussianMixEnergy wMu wS wPi 0 wZ0 < gaussianMixEnergy wMu wS wPi 1 wZ0
    rw [gaussianMixEnergy_apply, gaussianMixEnergy_apply, wS_det 0, wS_det 1]
    have hmah (c : Fin 2) : mahalanobisSq (wMu c) (wS c) wZ0 = 2 * (wZ0 0 - wMu c 0) ^ 2 := by
      rw [mahalanobisSq_def, wS_inv c, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases c <;> simp [wS0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two, wZ0, wMu] <;> ring
    have hlog_lt : (1 : ℝ) / 5 < Real.log (5 / 3) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num), ← inv_inv (Real.exp (1 / 5)), ← Real.exp_neg,
        inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    rw [hmah 0, hmah 1]
    simp only [wMu, wZ0, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply] at *
    linarith [wLog_pi_diff]
  · fin_cases j; swap; · exact absurd rfl hj
    change bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid wZ0) (bernoulliSigmoid (wMu 1))
      < bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid wZ0) (bernoulliSigmoid (wMu 0))
    simp only [← bregmanDivergence_bernoulliDualPot_eq_bernoulliNegEntropy,
      (hasGradientAt_bernoulliDualPot wZ0).hasFDerivAt.bregmanDivergence_eq,
      InnerProductSpace.toDual_apply_apply, bernoulliDualPot_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hsig_gt : (2⁻¹ : ℝ) < (1 + Real.exp (-(1 / 20 : ℝ)))⁻¹ :=
      (inv_lt_inv₀ (by norm_num) (by positivity)).mpr
        (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 20 : ℝ) < 0)])
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, star_trivial, PiLp.sub_apply,
      bernoulliSigmoid_apply, wMu, wZ0, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply,
      sub_self, zero_mul, add_zero]; linarith [log_one_add_exp_diff]
open scoped Matrix.Norms.Frobenius in
private lemma wDecRem (c : Fin 2) {z : EuclideanSpace ℝ (Fin 2)}
    (hzB : z ∈ Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹)) (j : Fin 2) :
    |(1 : ℝ) * bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid z)
        (bernoulliSigmoid (wMu j)) - (fisherQuadEnergy wMu wS wG wPi j z + wB z)| ≤
      5 * (5 / 2 : ℝ) ^ 2 := by
  obtain ⟨_, _, _, _, hG_norm⟩ := wScale_bounds
  have hzR : ‖z - wMu j‖ ≤ 5 / 2 := by
    have hzc : ‖z - wMu c‖ < (8⁻¹ : ℝ) / 4⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
    linarith [wR_le c j, norm_sub_le_norm_sub_add_norm_sub z (wMu c) (wMu j)]
  have hq_abs : |2⁻¹ * optimalFisherScale (wS j)⁻¹ (wG j) *
      ⟪z - wMu j, (wG j).toEuclideanLin (z - wMu j)⟫_ℝ| ≤ 11 := by
    rw [wS_inv j, wG_eq j, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [(abs_inner_toEuclideanLin_le_frobeniusNorm wG0 (z - wMu j)).trans (mul_le_mul
      hG_norm (pow_le_pow_left₀ (norm_nonneg _) hzR 2) (sq_nonneg _) (by positivity))]
  have hlog {x : ℝ} (h0 : 3 / 8 ≤ x) (h1 : x ≤ 1) : |Real.log x| ≤ 2 := by
    rw [← abs_neg, ← Real.log_inv,
      abs_of_nonneg (Real.log_nonneg ((one_le_inv₀ (by linarith)).mpr h1))]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 8) h0,
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith) : 0 < x⁻¹)]
  have hpsi : |fisherQuadEnergy wMu wS wG wPi j z + wB z| ≤ 17 := by
    rw [fisherQuadEnergy_apply, wS_det j]; dsimp [wB]
    set q := 2⁻¹ * optimalFisherScale (wS j)⁻¹ (wG j) *
      ⟪z - wMu j, (wG j).toEuclideanLin (z - wMu j)⟫_ℝ
    rw [show q + 2⁻¹ * Real.log 2⁻¹ - Real.log (wPi j) + (2⁻¹ * Real.log 2⁻¹ - Real.log (3 / 8)) =
      q + (Real.log 2⁻¹ - Real.log (wPi j) - Real.log (3 / 8)) by ring]
    linarith [abs_add_le q (Real.log (2⁻¹ : ℝ) - Real.log (wPi j) - Real.log (3 / 8 : ℝ)),
      abs_sub (Real.log (2⁻¹ : ℝ) - Real.log (wPi j)) (Real.log (3 / 8 : ℝ)),
      abs_sub (Real.log (2⁻¹ : ℝ)) (Real.log (wPi j)), hlog (by norm_num : (3 / 8 : ℝ) ≤ 2⁻¹)
      (by norm_num), hlog (by norm_num : (3 / 8 : ℝ) ≤ 3 / 8) (by norm_num),
      hlog (by fin_cases j <;> norm_num [wPi] : 3 / 8 ≤ wPi j) (by fin_cases j <;> norm_num [wPi])]
  rw [one_mul]; linarith [abs_bregman_bernoulliSigmoid_le z (wMu j) hzR, abs_sub
    (bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid z) (bernoulliSigmoid (wMu j)))
    (fisherQuadEnergy wMu wS wG wPi j z + wB z)]
private lemma wBand (c : Fin 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    wPM.real (Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹) ∩
      scoreMarginBand (fisherQuadEnergy wMu wS wG wPi) δ) ≤ (3 : ℝ) * δ := by
  have _ := wPM_prob; obtain ⟨_, _, ha_lo, _, _⟩ := wScale_bounds
  have hgap_μ (k : Fin 2) : (1 : ℝ) / 8 < |fisherQuadEnergy wMu wS wG wPi 0 (wMu k) -
      fisherQuadEnergy wMu wS wG wPi 1 (wMu k)| := by
    have hlog_le : Real.log (5 / 3 : ℝ) ≤ 2 / 3 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog_pos : 0 < Real.log (5 / 3 : ℝ) := Real.log_pos (by norm_num)
    rw [show fisherQuadEnergy wMu wS wG wPi 0 (wMu k) - fisherQuadEnergy wMu wS wG wPi 1 (wMu k) =
        2 * optimalFisherScale wS0 wG0 * wP1 * wMu k 0 - Real.log (5 / 3) by
      rw [fisherQuadEnergy_apply, fisherQuadEnergy_apply, wS_inv 0, wS_inv 1, wG_eq 0, wG_eq 1,
        wS_det 0, wS_det 1, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [wG0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Pi.star_apply, star_trivial, PiLp.sub_apply, Matrix.diagonal_apply,
        Fin.isValue, PiLp.toLp_apply, wMu, Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases k <;> simp <;> linarith [wLog_pi_diff]]
    fin_cases k
    · change (1 : ℝ) / 8 < |2 * optimalFisherScale wS0 wG0 * wP1 * (-1) - Real.log (5 / 3)|
      rw [abs_of_neg (by linarith)]; linarith
    · change (1 : ℝ) / 8 < |2 * optimalFisherScale wS0 wG0 * wP1 * 1 - Real.log (5 / 3)|
      rw [abs_of_pos (by linarith)]; linarith
  have hz0_out : wZ0 ∉ Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹) := by
    rw [Metric.mem_ball, dist_eq_norm]; fin_cases c
    · change ¬‖wZ0 - wMu 0‖ < _; rw [wNorms.2.1]; norm_num
    · change ¬‖wZ0 - wMu 1‖ < _; rw [wNorms.2.2]; norm_num
  have hother_out : wMu (1 - c) ∉ Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹) := by
    rw [Metric.mem_ball, dist_eq_norm]; fin_cases c <;> simp [wNorms.1, norm_sub_rev] <;> norm_num
  by_cases hlt : δ < 1 / 8
  · have hc_out : wMu c ∉ scoreMarginBand (fisherQuadEnergy wMu wS wG wPi) δ :=
      fun ⟨i, j, hij, h⟩ ↦ by
        fin_cases i <;> fin_cases j <;> dsimp at h <;>
          [exact hij rfl; linarith [hgap_μ c]; (rw [abs_sub_comm] at h; linarith [hgap_μ c]);
            exact hij rfl]
    set U := Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹) ∩
      scoreMarginBand (fisherQuadEnergy wMu wS wG wPi) δ
    have hzero : wPM U = 0 := by
      have h0 : wMu 0 ∉ U := by fin_cases c; exacts [fun h ↦ hc_out h.2, fun h ↦ hother_out h.1]
      have h1 : wMu 1 ∉ U := by fin_cases c; exacts [fun h ↦ hother_out h.1, fun h ↦ hc_out h.2]
      have hz' : wZ0 ∉ U := fun h ↦ hz0_out h.1
      rw [wPM, wM3_apply, dirac_apply_eq_zero_of_notMem h0, dirac_apply_eq_zero_of_notMem h1,
        dirac_apply_eq_zero_of_notMem hz']; simp
    simp only [Measure.real, hzero, ENNReal.toReal_zero]; linarith
  · refine (measureReal_mono Set.inter_subset_left).trans ?_
    have hmem : wMu c ∈ Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹) := Metric.mem_ball_self (by norm_num)
    have hval : wPM (Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹)) = 3 / 8 := by
      simp only [wPM, wM3_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
      fin_cases c
      · change wMu 0 ∈ _ at hmem; change wMu 1 ∉ _ at hother_out
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hother_out,
          Set.indicator_of_notMem hz0_out]; simp
      · change wMu 1 ∈ _ at hmem; change wMu 0 ∉ _ at hother_out
        rw [Set.indicator_of_notMem hother_out, Set.indicator_of_mem hmem,
          Set.indicator_of_notMem hz0_out]; simp
    rw [Measure.real, hval]; simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; linarith
end WitnessHelpers
/-- **Concrete non-degenerate 2D 2-cluster witness** simultaneously instantiating
`cluster_separation_margin` and `diagnostic_bound_fisher_mismatch` with `encoderCodeMap`,
`bernoulliNegEntropy`, `pullbackFisher`, strictly positive `fisherMismatch`, positive finite
`avgVariationalGap`, and `codebookAgreement < 1`. -/
theorem exists_nontrivial_fisherMismatch_diagnostic_witness :
    ∃ (sys : VAECodebookSystem Unit (EuclideanSpace ℝ (Fin 2)) (Fin 2))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (π : Fin 2 → ℝ) (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L γ R α ρ Cband c₀ : ℝ) (b : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ c, (S c).PosDef) ∧ (∀ c, 0 < π c) ∧ (∑ c : Fin 2, π c = 1) ∧
      μ 0 ≠ μ 1 ∧ dMap (μ 0) ≠ dMap (μ 1) ∧
      (∀ c, HasFDerivAt dMap (J c).toEuclideanLin.toContinuousLinearMap (μ c)) ∧
      (∃ z₀ z₁, sys.cEnc z₀ = 0 ∧ sys.cEnc z₁ = 1) ∧
      (∃ z₀ z₁, sys.cDec z₀ = 0 ∧ sys.cDec z₁ = 1) ∧
      (∀ c, 0 < fisherMismatch (S c)⁻¹ (pullbackFisher (J c) (fun i ↦ dMap (μ c) i))) ∧
      0 < avgVariationalGap sys.pData sys.qEnc sys.pPost ∧
      avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤ ∧
      codebookAgreement sys < 1 ∧
      sys.cEnc = encoderCodeMap μ S π ∧
      sys.cDec = decoderCodeMap bernoulliNegEntropy (fun c ↦ dMap (μ c)) dMap ∧
      (∀ c i, dMap (μ c) i ∈ Set.Ioo (0 : ℝ) 1) ∧
      0 < L ∧ (∀ u v, ‖dMap u - dMap v‖ ≤ L * ‖u - v‖) ∧
      0 < γ ∧ (∀ c c' : Fin 2, c ≠ c' → 2 * γ ≤ ‖dMap (μ c) - dMap (μ c')‖) ∧
      0 < α ∧ 0 ≤ ρ ∧ (∀ c j : Fin 2, ‖μ c - μ j‖ + γ / L ≤ R) ∧
      (∀ c : Fin 2, ∀ z ∈ Metric.ball (μ c) (γ / L), ∀ j : Fin 2,
        |α * bregmanDivergence bernoulliNegEntropy (dMap z) (dMap (μ j)) -
          (fisherQuadEnergy μ S (fun k ↦ pullbackFisher (J k) (fun i ↦ dMap (μ k) i)) π j z +
            b z)| ≤ ρ * R ^ 2) ∧
      (∀ c : Fin 2, ∀ δ ≥ 0, (aggModelPosterior sys).real
        (Metric.ball (μ c) (γ / L) ∩ scoreMarginBand
          (fisherQuadEnergy μ S (fun k ↦ pullbackFisher (J k) (fun i ↦ dMap (μ k) i)) π) δ) ≤
        Cband * δ) ∧
      0 < c₀ ∧
      (aggModelPosterior sys).real (⋃ c : Fin 2, Metric.ball (μ c) (γ / L))ᶜ ≤ Real.exp (-c₀) ∧
      1 - codebookAgreement sys ≤
        Real.sqrt (avgVariationalGapReal sys.pData sys.qEnc sys.pPost / 2) +
          (2 : ℝ) * Cband * R ^ 2 *
            ((Finset.univ.sup' Finset.univ_nonempty fun c ↦ (π c)⁻¹) *
              ∑ c : Fin 2,
                π c * fisherMismatch (S c)⁻¹ (pullbackFisher (J c) (fun i ↦ dMap (μ c) i)) +
              2 * ρ) + Real.exp (-c₀) := by
  have _ := wPM_prob; have _ := wQM_prob
  have hπ_pos (c : Fin 2) : 0 < wPi c := by fin_cases c <;> norm_num [wPi]
  let sys : VAECodebookSystem Unit (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    ⟨Measure.dirac (), Kernel.const Unit wQM, Kernel.const Unit wPM,
      encoderCodeMap wMu wS wPi,
      decoderCodeMap bernoulliNegEntropy (fun c ↦ bernoulliSigmoid (wMu c)) bernoulliSigmoid,
      inferInstance, inferInstance, inferInstance, measurable_encoderCodeMap wMu wS wPi,
      measurable_decoderCodeMap_bernoulli _ continuous_bernoulliSigmoid2.measurable⟩
  have haggP : aggModelPosterior sys = wPM :=
    aggModelPosterior_def sys ▸ Measure.dirac_bind (Kernel.measurable (Kernel.const Unit wPM)) ()
  have haggQ : aggEncoder sys = wQM :=
    aggEncoder_def sys ▸ Measure.dirac_bind (Kernel.measurable (Kernel.const Unit wQM)) ()
  have hgap_eq : avgVariationalGap sys.pData sys.qEnc sys.pPost = klDiv wQM wPM := by
    have hm : Measurable fun x ↦ variationalGap sys.qEnc sys.pPost x := by
      simp_rw [variationalGap_def]; exact Kernel.measurable_klDiv sys.qEnc sys.pPost
    rw [avgVariationalGap_def, show sys.pData = Measure.dirac () from rfl,
      lintegral_dirac' _ hm, variationalGap_def]; rfl
  have hagree_lt : codebookAgreement sys < 1 := by
    have hz0 : wZ0 ∈ disagreeSet sys.cEnc sys.cDec := (mem_disagreeSet_iff _ _ _).mpr <| by
      rw [show sys.cEnc wZ0 = 0 from wCodes_z0.1, show sys.cDec wZ0 = 1 from wCodes_z0.2]; decide
    have hint_ge : (1 : ℝ) / 4 ≤ interCodeInterference sys := by
      rw [interCodeInterference_def, haggQ]
      refine le_trans ?_ (measureReal_mono (Set.singleton_subset_iff.mpr hz0))
      rw [Measure.real, show wQM {wZ0} = 1 / 4 by
        simp [wQM, wM3_apply, Measure.dirac_apply', wNePts.2.1, wNePts.2.2]]; norm_num
    linarith [codebookAgreement_add_interference sys]
  have hsep : ∀ c c' : Fin 2, c ≠ c' →
      2 * (8⁻¹ : ℝ) ≤ ‖bernoulliSigmoid (wMu c) - bernoulliSigmoid (wMu c')‖ := by
    have hd01 : 2 * (8⁻¹ : ℝ) ≤ ‖bernoulliSigmoid (wMu 0) - bernoulliSigmoid (wMu 1)‖ := by
      have hcoord : |(1 + Real.exp 1)⁻¹ - (1 + Real.exp (-1))⁻¹| ≤
          ‖bernoulliSigmoid (wMu 0) - bernoulliSigmoid (wMu 1)‖ := by
        simpa [wMu, bernoulliSigmoid_apply, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (bernoulliSigmoid (wMu 0) - bernoulliSigmoid (wMu 1)) 0
      have hdiff : (1 + Real.exp (-1))⁻¹ - (1 + Real.exp 1)⁻¹ =
          (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
        rw [Real.exp_neg]; have := Real.exp_pos 1; field_simp; ring
      have hlb : (4⁻¹ : ℝ) ≤ (Real.exp 1 - 1) / (Real.exp 1 + 1) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hcoord; linarith
    intro c c' hcc'; fin_cases c <;> fin_cases c'
    exacts [absurd rfl hcc', hd01, by rwa [norm_sub_rev], absurd rfl hcc']
  have htail : (aggModelPosterior sys).real
      (⋃ c : Fin 2, Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹))ᶜ ≤ Real.exp (-1) := by
    rw [haggP]; set S := (⋃ c : Fin 2, Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹))ᶜ
    have hμ c : wMu c ∉ S :=
      not_not.mpr <| Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self (by norm_num)⟩
    have hz : wZ0 ∈ S := fun h ↦ by
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h; rw [Metric.mem_ball, dist_eq_norm] at hc
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
        [rw [wNorms.2.1] at hc; rw [wNorms.2.2] at hc] <;> norm_num at hc
    rw [Measure.real, show wPM S = 1 / 4 by simp [wPM, wM3_apply, hμ 0, hμ 1, hz],
      Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    norm_num; linarith [Real.exp_one_lt_d9]
  have hBand' c δ (hδ : 0 ≤ δ) : (aggModelPosterior sys).real (Metric.ball (wMu c) ((8⁻¹ : ℝ) / 4⁻¹)
      ∩ scoreMarginBand (fisherQuadEnergy wMu wS wG wPi) δ) ≤ (3 : ℝ) * δ := haggP ▸ wBand c hδ
  exact ⟨sys, wMu, wS, wPi, wJ, bernoulliSigmoid, 4⁻¹, 8⁻¹, 5 / 2, 1, 5, 3, 1, wB,
    fun _ ↦ Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, hπ_pos,
    by simp [wPi, Fin.sum_univ_two]; norm_num, wNePts.1, wNe_sigmoid_mu 0 1 (by decide),
    hasFDerivAt_bernoulliSigmoid2, ⟨wMu 0, wMu 1, wCodes_at_mu.1, wCodes_at_mu.2.1⟩,
    ⟨wMu 0, wMu 1, wCodes_at_mu.2.2.1, wCodes_at_mu.2.2.2⟩,
    fun c ↦ by rw [wS_inv c, show pullbackFisher (wJ c) _ = wG c from rfl, wG_eq c]; exact
      wScale_bounds.2.2.2.1,
    hgap_eq ▸ wKL_pos_and_ne_top.1, hgap_eq ▸ wKL_pos_and_ne_top.2, hagree_lt, rfl, rfl,
    fun c i ↦ bernoulliSigmoid_mem_Ioo (wMu c) i, by norm_num, norm_bernoulliSigmoid_sub_le,
    by norm_num, hsep, one_pos, by norm_num, wR_le, wDecRem, hBand', one_pos, htail,
    by simpa using diagnostic_bound_fisher_mismatch sys (hgap_eq ▸ wKL_pos_and_ne_top.2) wMu wS
        wPi hπ_pos wJ bernoulliSigmoid rfl rfl (L := 4⁻¹) (γ := 8⁻¹) (R := 5 / 2) (α := 1)
        (ρ := 5) (Cband := 3) (c₀ := 1) one_pos (by norm_num) wB wR_le wDecRem hBand' htail⟩
/-- Nontrivial witnesses for Section 3 (concrete 2D 2-cluster Fisher-mismatch diagnostic system
instantiating `diagnostic_bound_fisher_mismatch`) and Section 4 (2D 2-code VQ-VAE with Bernoulli
Bregman decoder `cDec` and `codebookAgreement → 1`). -/
theorem exists_nontrivial_optionalDiagnostics_witnesses :
    (∃ (sys : VAECodebookSystem Unit (EuclideanSpace ℝ (Fin 2)) (Fin 2))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (π : Fin 2 → ℝ) (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ c, (S c).PosDef) ∧ (∀ c, 0 < π c) ∧ (∑ c : Fin 2, π c = 1) ∧
      μ 0 ≠ μ 1 ∧ dMap (μ 0) ≠ dMap (μ 1) ∧
      (∀ c, HasFDerivAt dMap (J c).toEuclideanLin.toContinuousLinearMap (μ c)) ∧
      (∃ z₀ z₁, sys.cEnc z₀ = 0 ∧ sys.cEnc z₁ = 1) ∧
      (∃ z₀ z₁, sys.cDec z₀ = 0 ∧ sys.cDec z₁ = 1) ∧
      (∀ c, 0 < fisherMismatch (S c)⁻¹ (pullbackFisher (J c) (fun i ↦ dMap (μ c) i))) ∧
      0 < avgVariationalGap sys.pData sys.qEnc sys.pPost ∧
      avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤ ∧
      codebookAgreement sys < 1 ∧
      sys.cEnc = encoderCodeMap μ S π ∧
      sys.cDec = decoderCodeMap bernoulliNegEntropy (fun c ↦ dMap (μ c)) dMap ∧
      (∀ c i, dMap (μ c) i ∈ Set.Ioo (0 : ℝ) 1)) ∧
    (∃ (e dProt : Fin 2 → EuclideanSpace ℝ (Fin 2))
        (dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hdMap : Measurable dMap),
      e 0 ≠ e 1 ∧ dProt 0 ≠ dProt 1 ∧ (∀ c, dProt c = dMap (e c)) ∧
      (∀ c i, dProt c i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Filter.Tendsto (fun σSq : ℝ≥0 ↦ codebookAgreement ⟨uniformBoolMeasure,
        isotropicGaussianLatentKernel (fun b ↦ e (if b then 1 else 0)) σSq
          (measurable_of_countable _), Kernel.const Bool (Measure.dirac (!₂[0, 0])),
        vqEncoderCode e, decoderCodeMap bernoulliNegEntropy dProt dMap, inferInstance,
        inferInstance, inferInstance, measurable_vqEncoderCode e,
        measurable_decoderCodeMap_bernoulli dProt hdMap⟩) (nhds 0) (nhds 1)) := by
  obtain ⟨sys, μ, S, π, J, dMap, _, _, _, _, _, _, _, _, hS, hπ, hπs, hμne, hdne, hderiv,
    henc, hdec, hfm, hgap_pos, hgap_fin, hA, hcEnc, hcDec, hIoo, _⟩ :=
    exists_nontrivial_fisherMismatch_diagnostic_witness
  have hsep : ∃ r > 0, ∀ c c' : Fin 2, c ≠ c' → 2 * r ≤ ‖wMu c - wMu c'‖ :=
    ⟨1, one_pos, fun c c' h ↦ by fin_cases c <;> fin_cases c' <;> simp_all [wNorms.1, norm_sub_rev]⟩
  refine ⟨⟨sys, μ, S, π, J, dMap, hS, hπ, hπs, hμne, hdne, hderiv, henc, hdec, hfm, hgap_pos,
      hgap_fin, hA, hcEnc, hcDec, hIoo⟩,
    wMu, fun c ↦ bernoulliSigmoid (wMu c), bernoulliSigmoid,
    continuous_bernoulliSigmoid2.measurable, wNePts.1, wNe_sigmoid_mu 0 1 (by decide), fun _ ↦ rfl,
    fun c i ↦ bernoulliSigmoid_mem_Ioo (wMu c) i,
    tendsto_vqvae_codebookAgreement_one uniformBoolMeasure
      (Kernel.const Bool (Measure.dirac (!₂[0, 0]))) wMu (fun b ↦ if b then 1 else 0)
      (measurable_of_countable _) _ bernoulliSigmoid continuous_bernoulliSigmoid2.measurable
      (fun _ ↦ rfl) (fun c i ↦ bernoulliSigmoid_mem_Ioo (wMu c) i) wNe_sigmoid_mu
      (fun _ ↦ continuous_bernoulliSigmoid2.continuousAt) hsep⟩

/-- **Concrete non-injective sufficient-statistic witness** exercising `prop_sufficient_statistic`
on 2D Gaussian mixtures with means `wMu`, identity covariances, symmetric prior `![1 / 2, 1 / 2]`,
the non-injective projection-sigmoid statistic `z ↦ bernoulliSigmoid (!₂[z 0, 0])`, and a
non-constant softmax-Bregman classifier `pClassGivenD`. -/
theorem exists_nontrivial_prop_sufficient_statistic_witness :
    ∃ (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (π : Fin 2 → ℝ) (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin 2, π c = 1)
      (dProt : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hdMap : Measurable dMap)
      (pClassGivenD : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ),
      μ 0 ≠ μ 1 ∧ dProt 0 ≠ dProt 1 ∧ (∀ c, dProt c = dMap (μ c)) ∧
      (∀ c, (S c).PosDef) ∧
      (∀ c i, dProt c i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ¬ Function.Injective dMap ∧
      Prod.fst ⟂ᵢ[dMap ∘ Prod.snd, hdMap.comp measurable_snd;
        gaussianMixJointMeasure μ S π hπ hπs] Prod.snd ∧
      (∀ u c, 0 < pClassGivenD u c) ∧
      (∀ u, ∑ c : Fin 2, pClassGivenD u c = 1) ∧
      (∃ z₀ z₁, pClassGivenD (dMap z₀) 1 < pClassGivenD (dMap z₀) 0 ∧
        pClassGivenD (dMap z₁) 0 < pClassGivenD (dMap z₁) 1) ∧
      (∃ z₀ z₁, encoderCodeMap μ S π z₀ = 0 ∧ encoderCodeMap μ S π z₁ = 1) ∧
      (∃ z₀ z₁, decoderCodeMap bernoulliNegEntropy dProt dMap z₀ = 0 ∧
        decoderCodeMap bernoulliNegEntropy dProt dMap z₁ = 1) ∧
      (∀ z, ∀ i j : Fin 2, pClassGivenD (dMap z) j < pClassGivenD (dMap z) i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j)) ∧
      (∀ z, bayesMinRiskCode (gaussianMixPosterior μ S π) z =
        bayesMinRiskCode (fun u ↦ pClassGivenD (dMap u)) z ↔
          encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z) ∧
      (let P := gaussianMixJointMeasure μ S π hπ hπs
       (∀ᵐ z ∂P.snd, ∀ c : Fin 2,
         gaussianMixPosterior μ S π z c =
           (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c}) ∧
       (∀ᵐ z ∂P.snd,
         encoderCodeMap μ S π z =
           bayesMinRiskCode (fun u c ↦
             (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap u)).real {c}) z) ∧
       (∀ᵐ z ∂P.snd,
         encoderCodeMap μ S π z = decoderCodeMap bernoulliNegEntropy dProt dMap z) ∧
       (∀ (π' : Fin 2 → ℝ), (∀ c, 0 < π' c) → ∑ c : Fin 2, π' c = 1 →
         (∀ᵐ z ∂P.snd, ∀ c : Fin 2,
           gaussianMixPosterior μ S π' z c =
             reweightPosterior
               (fun c ↦ (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {c})
               π π' c) ∧
         (∀ᵐ z ∂P.snd,
           encoderCodeMap μ S π' z =
             bayesMinRiskCode (fun u ↦
               reweightPosterior
                 (fun c ↦ (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap u)).real {c})
                 π π') z))) := by
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hS : ∀ c, (S c).PosDef := fun _ ↦ Matrix.PosDef.one
  have hπ : ∀ c, 0 < π c := fun c ↦ by fin_cases c <;> norm_num [π]
  have hπs : ∑ c : Fin 2, π c = 1 := by simp [π, Fin.sum_univ_two]; norm_num
  let dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    bernoulliSigmoid (!₂[z 0, 0])
  let dProt : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun c ↦ dMap (wMu c)
  have hμ1 : ∀ c, wMu c 1 = 0 := fun c ↦ by fin_cases c <;> simp [wMu]
  have hdProt_eq c : dProt c = bernoulliSigmoid (wMu c) := by
    dsimp [dProt, dMap]; congr 1; ext i; fin_cases i <;> simp [hμ1 c]
  let pClassGivenD : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun w c ↦
    Real.exp (-bregmanDivergence bernoulliNegEntropy w (dProt c)) /
      ∑ k : Fin 2, Real.exp (-bregmanDivergence bernoulliNegEntropy w (dProt k))
  have hden_pos w : 0 < ∑ k : Fin 2, Real.exp (-bregmanDivergence bernoulliNegEntropy w (dProt k))
    := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hord z (i j : Fin 2) : pClassGivenD (dMap z) j < pClassGivenD (dMap z) i ↔
      bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j) := by
    dsimp only [pClassGivenD]
    rw [div_lt_div_iff_of_pos_right (hden_pos (dMap z)), Real.exp_lt_exp, neg_lt_neg_iff]
  have henergy01 z : gaussianMixEnergy wMu S π 0 z - gaussianMixEnergy wMu S π 1 z = 2 * z 0
      := by
    have hE (c : Fin 2) : gaussianMixEnergy wMu S π c z = 2⁻¹ * ‖z - wMu c‖ ^ 2 - Real.log 2⁻¹ := by
      rw [gaussianMixEnergy_apply, mahalanobisSq_one,
        show π c = 2⁻¹ by fin_cases c <;> norm_num [π]]; simp [S]
    rw [hE 0, hE 1, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [wMu]; ring
  have hpost_en z (i j : Fin 2) :
      gaussianMixPosterior wMu S π z j < gaussianMixPosterior wMu S π z i ↔
        gaussianMixEnergy wMu S π i z < gaussianMixEnergy wMu S π j z := by
    have hden :=
      Finset.sum_pos (fun k _ ↦ gaussianMixDensity_pos wMu hπ hS k z) Finset.univ_nonempty
    rw [gaussianMixPosterior_apply, gaussianMixPosterior_apply, div_lt_div_iff_of_pos_right hden,
      gaussianMixDensity_eq_exp wMu hπ hS j z, gaussianMixDensity_eq_exp wMu hπ hS i z,
      mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp, neg_lt_neg_iff]
  have hbreg01 z : bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 0) -
      bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 1) =
      -1 + 2 * (1 + Real.exp (-z 0))⁻¹ := by
    rw [hdProt_eq 0, hdProt_eq 1]; dsimp only [dMap]
    simp only [← bregmanDivergence_bernoulliDualPot_eq_bernoulliNegEntropy,
      (hasGradientAt_bernoulliDualPot (!₂[z 0, 0])).hasFDerivAt.bregmanDivergence_eq,
      InnerProductSpace.toDual_apply_apply, bernoulliDualPot_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, star_trivial, PiLp.sub_apply,
      bernoulliSigmoid_apply, wMu, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply,
      sub_self, zero_mul, add_zero]; linarith [log_one_add_exp_diff]
  have hbreg_iff z : bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 0) <
      bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 1) ↔ z 0 < 0 := by
    rw [← sub_neg, hbreg01 z, show -1 + 2 * (1 + Real.exp (-z 0))⁻¹ < 0 ↔
        (1 + Real.exp (-z 0))⁻¹ < (2⁻¹ : ℝ) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      inv_lt_inv₀ (by positivity) (by norm_num), ← neg_pos, ← Real.one_lt_exp_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hbreg_gt z : bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 1) <
      bregmanDivergence bernoulliNegEntropy (dMap z) (dProt 0) ↔ 0 < z 0 := by
    rw [← sub_pos, hbreg01 z, show (0 : ℝ) < -1 + 2 * (1 + Real.exp (-z 0))⁻¹ ↔
        (2⁻¹ : ℝ) < (1 + Real.exp (-z 0))⁻¹ from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      inv_lt_inv₀ (by norm_num) (by positivity), ← neg_lt_zero, ← Real.exp_lt_one_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hord_all z (i j : Fin 2) :
      gaussianMixPosterior wMu S π z j < gaussianMixPosterior wMu S π z i ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j) := by
    rw [hpost_en z i j]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp
    · rw [← sub_neg, henergy01 z, hbreg_iff z]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [← sub_pos, henergy01 z, hbreg_gt z]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp
  let P := gaussianMixJointMeasure wMu S π hπ hπs
  have hsuff := condIndepFun_bernoulliSigmoid_projZero_gaussianMixJointMeasure wMu S hπ hπs hμ1
    (fun _ ↦ rfl)
  have hsuff_concl := (prop_sufficient_statistic wMu hπ hπs hS dProt dMap
    measurable_bernoulliSigmoid_projZero).2.2 hsuff
  have hord_cond : ∀ᵐ z ∂P.snd, ∀ i j : Fin 2,
      (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {j} <
        (condDistrib Prod.fst (dMap ∘ Prod.snd) P (dMap z)).real {i} ↔
        bregmanDivergence bernoulliNegEntropy (dMap z) (dProt i) <
          bregmanDivergence bernoulliNegEntropy (dMap z) (dProt j) :=
    hsuff_concl.1.mono fun z hz i j ↦ by rw [← hz j, ← hz i]; exact hord_all z i j
  have henc (c : Fin 2) : encoderCodeMap wMu S π (wMu c) = c :=
    (encoderCodeMap_apply wMu S π _).trans <| genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ by
      fin_cases c <;> fin_cases j <;> [exact absurd rfl hj;
        exact sub_neg.mp ((henergy01 (wMu 0)).symm ▸ by norm_num [wMu]);
        exact sub_pos.mp ((henergy01 (wMu 1)).symm ▸ by norm_num [wMu]); exact absurd rfl hj]
  have hdec (c : Fin 2) : decoderCodeMap bernoulliNegEntropy dProt dMap (wMu c) = c :=
    (decoderCodeMap_apply bernoulliNegEntropy dProt dMap _).trans <|
      genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ by
        fin_cases c <;> fin_cases j <;> [exact absurd rfl hj;
          exact (hbreg_iff (wMu 0)).mpr (by norm_num [wMu]);
          exact (hbreg_gt (wMu 1)).mpr (by norm_num [wMu]); exact absurd rfl hj]
  exact ⟨wMu, S, π, hπ, hπs, dProt, dMap, measurable_bernoulliSigmoid_projZero, pClassGivenD,
    wNePts.1, by rw [hdProt_eq 0, hdProt_eq 1]; exact wNe_sigmoid_mu 0 1 (by decide), fun _ ↦ rfl,
    hS, fun c i ↦ hdProt_eq c ▸ bernoulliSigmoid_mem_Ioo (wMu c) i,
    not_injective_bernoulliSigmoid_projZero, hsuff, fun u c ↦ div_pos (Real.exp_pos _) (hden_pos u),
    fun u ↦ by simp_rw [pClassGivenD, ← Finset.sum_div]; exact div_self (hden_pos u).ne',
    ⟨wMu 0, wMu 1, (hord (wMu 0) 0 1).mpr ((hbreg_iff (wMu 0)).mpr (by norm_num [wMu])),
      (hord (wMu 1) 1 0).mpr ((hbreg_gt (wMu 1)).mpr (by norm_num [wMu]))⟩,
    ⟨wMu 0, wMu 1, henc 0, henc 1⟩, ⟨wMu 0, wMu 1, hdec 0, hdec 1⟩, hord,
    (prop_sufficient_statistic wMu hπ hπs hS dProt dMap measurable_bernoulliSigmoid_projZero).1
      pClassGivenD hord, hsuff_concl.1, hsuff_concl.2.1, hsuff_concl.2.2.1 hord_cond,
    hsuff_concl.2.2.2⟩
end Papers.arxiv_2605_18846
