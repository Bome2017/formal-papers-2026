module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26776.Birnbaum

import Mathlib.Tactic.FieldSimp

/-!
# Canonical Statistical Procedures and Invariance Memberships

Formalizes the concrete functional and relation-valued statistical procedures of Section 3 of
`arXiv:2609.26776` together with their invariance memberships under `L`, `S`, and `C`:

- `mlEstimateSet`, `evMLSet`, `evMLReal`, and `evMLSet_mem_preservesClass_relL`:
  maximum-likelihood set estimators and their `L`-, `C`-, and `S`-preservation.
- `IsUnbiasedEstimator`, `IsUMVUE`, `umvueSet`, `evUMVUE`: uniformly minimum-variance
  unbiased estimators (`UMVUE`s).
- `likelihoodRatio`, `pValueReal`, `evPValue`, and `evPValue_mem_preservesClass_relS`: the
  generalized likelihood-ratio lower-tail `p`-value and its preservation of `S` via the finite
  Neyman–Fisher factorization on effective supports.
- `posteriorDenom`, `posteriorPMF`, `posteriorMass`, `sum_posteriorMass_eq_one`, `evPosterior`,
  and `evPosterior_mem_preservesClass_relL`: Bayesian posterior probabilities under `L`.
- `evRelL`, `evRelS`, `evRelC`, `evBayes`, and `evFrequentist`: Evans' relation-valued
  procedures, Bayesian inference information `(c f_{E, •}(x), π)`, and `1 - α` frequentist
  confidence-region procedures.

## Source correspondence

- `\label{thetaprocedure_estimatives}` (`\label{MLE}`, `\label{UMVUE}`): `mlEstimateSet`,
  `evMLSet`, `evMLReal`, `IsUnbiasedEstimator`, `IsUMVUE`, `umvueSet`, `evUMVUE`.
- `\label{pvalue_and_posterior}` (`\label{LR}`) and `\label{preservs_S}`: `likelihoodRatio`,
  `pValueReal`, `evPValue`, `evPValue_mem_preservesClass_relS`.
- `\label{posterior-procedure}`: `posteriorDenom`, `posteriorPMF`, `posteriorMass`,
  `sum_posteriorMass_eq_one`, `evPosterior`, `posteriorDenom_pos_of_pos`,
  `evPosterior_mem_preservesClass_relL`.
- `\label{Evans_proc}`: `evRelL`, `evRelS`, `evRelC`.
- `\label{bayes-procedure}`: `evBayes`, `evBayes_mem_preservesClass_relL`.
- `\label{frequentist-procedure}`: `IsConfidenceRegionProc`, `evFrequentist`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_26776

universe u w

section MLEAndUMVUE

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Set of maximum-likelihood parameter estimates for inference base `I = (E, x)`. -/
def mlEstimateSet (I : InferenceBase.{u, w} Θ) : Set Θ :=
  {θ₀ : Θ | ∀ θ : Θ, I.model.mass θ I.obs ≤ I.model.mass θ₀ I.obs}

/-- Definitional unfolding of `mlEstimateSet`. -/
lemma mlEstimateSet_def (I : InferenceBase.{u, w} Θ) :
    mlEstimateSet I = {θ₀ : Θ | ∀ θ : Θ, I.model.mass θ I.obs ≤ I.model.mass θ₀ I.obs} := rfl

/-- Membership characterization for `mlEstimateSet`. -/
@[simp, grind =]
lemma mem_mlEstimateSet_iff (I : InferenceBase.{u, w} Θ) (θ₀ : Θ) :
    θ₀ ∈ mlEstimateSet I ↔ ∀ θ : Θ, I.model.mass θ I.obs ≤ I.model.mass θ₀ I.obs := Iff.rfl

/-- Since `Θ` is finite and nonempty, `mlEstimateSet I` is always nonempty. -/
theorem mlEstimateSet_nonempty (I : InferenceBase.{u, w} Θ) :
    (mlEstimateSet I).Nonempty := by
  obtain ⟨θ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun θ ↦ I.model.mass θ I.obs) Finset.univ_nonempty
  exact ⟨θ₀, fun θ ↦ hmax θ (Finset.mem_univ θ)⟩

/-- Maximum-likelihood set estimator `Ev_{ml}` with codomain `Set Θ`. -/
def evMLSet : Procedure (InferenceBase.{u, w} Θ) (Set Θ) :=
  graphProcedure mlEstimateSet

/-- Definitional unfolding of `evMLSet`. -/
lemma evMLSet_def :
    (evMLSet.{u, w} (Θ := Θ)) = graphProcedure mlEstimateSet := rfl

/-- Maximum-likelihood set estimator `Ev_{ml}` viewed in `Set ℝ` via an embedding `val : Θ → ℝ`. -/
def evMLReal (val : Θ → ℝ) : Procedure (InferenceBase.{u, w} Θ) (Set ℝ) :=
  graphProcedure (fun I ↦ val '' mlEstimateSet I)

/-- Definitional unfolding of `evMLReal`. -/
lemma evMLReal_def (val : Θ → ℝ) :
    (evMLReal.{u, w} (Θ := Θ) val) = graphProcedure (fun I ↦ val '' mlEstimateSet I) := rfl

/-- Maximum-likelihood set estimates preserve `relL`: `Ev_{ml} ∈ G_L^(2^Θ)`. -/
theorem evMLSet_mem_preservesClass_relL :
    (evMLSet.{u, w} (Θ := Θ)) ∈ preservesClass (relL.{u, w} (Θ := Θ)) (Set Θ) := by
  rw [mem_preservesClass_iff, evMLSet_def, preservesRel_graphProcedure_iff]
  rintro I₁ I₂ ⟨k, hk, hlik⟩
  ext θ₀
  simp only [mem_mlEstimateSet_iff]
  constructor
  · intro h θ
    have h1 := h θ
    rw [hlik θ, hlik θ₀] at h1
    exact (mul_le_mul_iff_right₀ hk).mp h1
  · intro h θ
    rw [hlik θ, hlik θ₀]
    exact mul_le_mul_of_nonneg_left (h θ) hk.le

/-- `Ev_{ml}` preserves `relC`: `Ev_{ml} ∈ G_C^(2^Θ)`. -/
theorem evMLSet_mem_preservesClass_relC :
    (evMLSet.{u, w} (Θ := Θ)) ∈ preservesClass (relC.{u, w} (Θ := Θ)) (Set Θ) := by
  rw [← bt1_preservesClass_relL_eq_relC]
  exact evMLSet_mem_preservesClass_relL

/-- `Ev_{ml}` preserves `relS`: `Ev_{ml} ∈ G_S^(2^Θ)`. -/
theorem evMLSet_mem_preservesClass_relS :
    (evMLSet.{u, w} (Θ := Θ)) ∈ preservesClass (relS.{u, w} (Θ := Θ)) (Set Θ) :=
  bt1_preservesClass_relL_subset_relS (Set Θ) evMLSet_mem_preservesClass_relL

/-- `Ev_{ml}` viewed in `Set ℝ` preserves `relL`. -/
theorem evMLReal_mem_preservesClass_relL (val : Θ → ℝ) :
    (evMLReal.{u, w} (Θ := Θ) val) ∈ preservesClass (relL.{u, w} (Θ := Θ)) (Set ℝ) := by
  rw [mem_preservesClass_iff, evMLReal_def, preservesRel_graphProcedure_iff]
  intro I₁ I₂ hL
  have heq := (preservesRel_graphProcedure_iff _ _).mp
    ((mem_preservesClass_iff _ _).mp (evMLSet_mem_preservesClass_relL.{u, w} (Θ := Θ))) hL
  rw [heq]

/-- An estimator `h : E.X → ℝ` is unbiased for `val : Θ → ℝ` on `E` if its expectation under
`E.mass θ` equals `val θ` for all `θ ∈ Θ`. -/
def IsUnbiasedEstimator (val : Θ → ℝ) (E : StatisticalModel.{u, w} Θ) (h : E.X → ℝ) : Prop :=
  ∀ θ : Θ, ∑ x : E.X, h x * E.mass θ x = val θ

/-- Definitional unfolding of `IsUnbiasedEstimator`. -/
lemma isUnbiasedEstimator_def (val : Θ → ℝ) (E : StatisticalModel.{u, w} Θ) (h : E.X → ℝ) :
    IsUnbiasedEstimator val E h = ∀ θ : Θ, ∑ x : E.X, h x * E.mass θ x = val θ := rfl

/-- An unbiased estimator `htilde` is uniformly minimum-variance (`UMVUE`) on `E` if its
MSE/variance is at most that of every unbiased estimator `h` at every `θ ∈ Θ`. -/
def IsUMVUE (val : Θ → ℝ) (E : StatisticalModel.{u, w} Θ) (htilde : E.X → ℝ) : Prop :=
  IsUnbiasedEstimator val E htilde ∧
    ∀ h : E.X → ℝ, IsUnbiasedEstimator val E h → ∀ θ : Θ,
      ∑ x : E.X, (htilde x - val θ) ^ 2 * E.mass θ x ≤ ∑ x : E.X, (h x - val θ) ^ 2 * E.mass θ x

/-- Definitional unfolding of `IsUMVUE`. -/
lemma isUMVUE_def (val : Θ → ℝ) (E : StatisticalModel.{u, w} Θ) (htilde : E.X → ℝ) :
    IsUMVUE val E htilde =
      (IsUnbiasedEstimator val E htilde ∧
        ∀ h : E.X → ℝ, IsUnbiasedEstimator val E h → ∀ θ : Θ,
          ∑ x : E.X, (htilde x - val θ) ^ 2 * E.mass θ x ≤
            ∑ x : E.X, (h x - val θ) ^ 2 * E.mass θ x) := rfl

/-- Set `{h(x) | h ∈ 𝒯_E}` of realized UMVUE values at inference base `I = (E, x)`. -/
def umvueSet (val : Θ → ℝ) (I : InferenceBase.{u, w} Θ) : Set ℝ :=
  {r : ℝ | ∃ h : I.model.X → ℝ, IsUMVUE val I.model h ∧ h I.obs = r}

/-- Definitional unfolding of `umvueSet`. -/
lemma umvueSet_def (val : Θ → ℝ) (I : InferenceBase.{u, w} Θ) :
    umvueSet val I = {r : ℝ | ∃ h : I.model.X → ℝ, IsUMVUE val I.model h ∧ h I.obs = r} := rfl

/-- The UMVUE set procedure `Ev_{umvue} : ℐ → 2^ℝ`. -/
def evUMVUE (val : Θ → ℝ) : Procedure (InferenceBase.{u, w} Θ) (Set ℝ) :=
  graphProcedure (umvueSet val)

/-- Definitional unfolding of `evUMVUE`. -/
lemma evUMVUE_def (val : Θ → ℝ) :
    (evUMVUE.{u, w} (Θ := Θ) val) = graphProcedure (umvueSet val) := rfl

end MLEAndUMVUE

section LikelihoodRatioPValue

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Supremum of `E.pmf θ z` over a subset `S ⊆ Θ` in `ℝ≥0∞`. -/
noncomputable def supPMF (E : StatisticalModel.{u, w} Θ) (S : Set Θ) (z : E.X) : ℝ≥0∞ :=
  ⨆ θ ∈ S, E.pmf θ z

/-- Definitional unfolding of `supPMF`. -/
lemma supPMF_def (E : StatisticalModel.{u, w} Θ) (S : Set Θ) (z : E.X) :
    supPMF E S z = ⨆ θ ∈ S, E.pmf θ z := rfl

/-- Null-to-alternative generalized likelihood ratio `LR(E, z, Θ₀)` in `ℝ≥0∞`, where `a / 0 = ∞`
for `a > 0` and `0 / 0 = 0`. -/
noncomputable def likelihoodRatio (E : StatisticalModel.{u, w} Θ) (z : E.X)
    (Θ₀ : Set Θ) : ℝ≥0∞ :=
  supPMF E Θ₀ z / supPMF E Θ₀ᶜ z

/-- Definitional unfolding of `likelihoodRatio`. -/
lemma likelihoodRatio_def (E : StatisticalModel.{u, w} Θ) (z : E.X) (Θ₀ : Set Θ) :
    likelihoodRatio E z Θ₀ = supPMF E Θ₀ z / supPMF E Θ₀ᶜ z := rfl

/-- Induced-model likelihood ratio `LR(E_T, t, Θ₀)` for a statistic `T : E.X → Y` in `ℝ≥0∞`. -/
noncomputable def inducedLikelihoodRatio (E : StatisticalModel.{u, w} Θ) {Y : Type*}
    (T : E.X → Y) (t : Y) (Θ₀ : Set Θ) : ℝ≥0∞ :=
  (⨆ θ ∈ Θ₀, (E.pmf θ).map T t) / (⨆ θ ∈ Θ₀ᶜ, (E.pmf θ).map T t)

/-- Definitional unfolding of `inducedLikelihoodRatio`. -/
lemma inducedLikelihoodRatio_def (E : StatisticalModel.{u, w} Θ) {Y : Type*}
    (T : E.X → Y) (t : Y) (Θ₀ : Set Θ) :
    inducedLikelihoodRatio E T t Θ₀ =
      (⨆ θ ∈ Θ₀, (E.pmf θ).map T t) / (⨆ θ ∈ Θ₀ᶜ, (E.pmf θ).map T t) := rfl

private lemma pmf_eq_ofReal_mul_map_of_sufficient (E : StatisticalModel.{u, w} Θ) {Y : Type*}
    {T : E.X → Y} (hT : IsSufficient E T) (z : E.X) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : Θ, E.pmf θ z = ENNReal.ofReal c * (E.pmf θ).map T (T z) := by
  obtain ⟨c, hc0, hfac⟩ := isSufficient_factor_pos E hT z
  refine ⟨c, hc0, fun θ ↦ ?_⟩
  have hreal : E.mass θ z = c * ((E.pmf θ).map T (T z)).toReal := by
    rw [map_pmf_toReal_eq_inducedMass]
    exact hfac θ
  have h1 : E.pmf θ z = ENNReal.ofReal (E.mass θ z) := by
    rw [StatisticalModel.mass_def, ENNReal.ofReal_toReal ((E.pmf θ).apply_ne_top z)]
  have h2 : (E.pmf θ).map T (T z) = ENNReal.ofReal (((E.pmf θ).map T (T z)).toReal) :=
    (ENNReal.ofReal_toReal (((E.pmf θ).map T).apply_ne_top (T z))).symm
  rw [h1, h2, hreal, ENNReal.ofReal_mul hc0.le]

/-- Factorization invariance of the generalized likelihood ratio under any sufficient statistic:
`LR(E, z, Θ₀) = LR(E_T, T(z), Θ₀)`. -/
theorem likelihoodRatio_eq_induced_of_sufficient (E : StatisticalModel.{u, w} Θ) {Y : Type*}
    {T : E.X → Y} (hT : IsSufficient E T) (z : E.X) (Θ₀ : Set Θ) :
    likelihoodRatio E z Θ₀ = inducedLikelihoodRatio E T (T z) Θ₀ := by
  obtain ⟨c, hc0, hpmf⟩ := pmf_eq_ofReal_mul_map_of_sufficient E hT z
  have hsup : ∀ S : Set Θ, (⨆ θ ∈ S, E.pmf θ z) =
      ENNReal.ofReal c * (⨆ θ ∈ S, (E.pmf θ).map T (T z)) := by
    intro S
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun θ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ hpmf θ
  rw [likelihoodRatio_def, inducedLikelihoodRatio_def, supPMF_def, supPMF_def, hsup Θ₀, hsup Θ₀ᶜ]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc0).ne' ENNReal.ofReal_ne_top

/-- Rejection region `A_x = {y ∈ E.X | LR(E, y, Θ₀) ≤ LR(E, x, Θ₀)}`. -/
def lrRejectionSet (E : StatisticalModel.{u, w} Θ) (x : E.X) (Θ₀ : Set Θ) : Set E.X :=
  {y : E.X | likelihoodRatio E y Θ₀ ≤ likelihoodRatio E x Θ₀}

/-- Definitional unfolding of `lrRejectionSet`. -/
lemma lrRejectionSet_def (E : StatisticalModel.{u, w} Θ) (x : E.X) (Θ₀ : Set Θ) :
    lrRejectionSet E x Θ₀ = {y : E.X | likelihoodRatio E y Θ₀ ≤ likelihoodRatio E x Θ₀} := rfl

/-- Real-valued lower-tail likelihood-ratio `p`-value `max_{θ ∈ Θ₀} ℙ_{E, θ}(A_x)`. -/
noncomputable def pValueReal (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty)
    (I : InferenceBase.{u, w} Θ) : ℝ := by
  classical
  let F : Finset Θ := Finset.univ.filter (· ∈ Θ₀)
  have hF : F.Nonempty := let ⟨θ, hθ⟩ := h₀; ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hθ⟩⟩
  exact F.sup' hF fun θ ↦ I.model.eventProb θ (lrRejectionSet I.model I.obs Θ₀)

/-- Definitional unfolding of `pValueReal` for any decidability predicate on `Θ₀`. -/
lemma pValueReal_def (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty) (I : InferenceBase.{u, w} Θ)
    [DecidablePred (· ∈ Θ₀)] :
    pValueReal Θ₀ h₀ I =
      (Finset.univ.filter (· ∈ Θ₀)).sup'
        (let ⟨θ, hθ⟩ := h₀; ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hθ⟩⟩)
        (fun θ ↦ I.model.eventProb θ (lrRejectionSet I.model I.obs Θ₀)) := by
  dsimp only [pValueReal]
  congr!

/-- When `Θ₀` is nonempty, `pValueReal Θ₀ h₀ I` equals the finite maximum of `eventProb` over
`Θ₀` and lies in `[0, 1]`. -/
theorem pValueReal_eq_sup'_and_mem_Icc {Θ₀ : Set Θ} (h₀ : Θ₀.Nonempty)
    (I : InferenceBase.{u, w} Θ) :
    pValueReal Θ₀ h₀ I ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ θ₀ ∈ Θ₀, pValueReal Θ₀ h₀ I =
        I.model.eventProb θ₀ (lrRejectionSet I.model I.obs Θ₀) := by
  classical
  rw [pValueReal_def]
  let F : Finset Θ := Finset.univ.filter (· ∈ Θ₀)
  have hF : F.Nonempty := let ⟨θ, hθ⟩ := h₀; ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hθ⟩⟩
  obtain ⟨θ₀, hθ₀F, hmax⟩ :=
    Finset.exists_mem_eq_sup' hF (fun θ ↦ I.model.eventProb θ (lrRejectionSet I.model I.obs Θ₀))
  have hθ₀ : θ₀ ∈ Θ₀ := (Finset.mem_filter.mp hθ₀F).2
  refine ⟨?_, θ₀, hθ₀, hmax⟩
  rw [hmax]
  exact ⟨I.model.eventProb_nonneg θ₀ _, I.model.eventProb_le_one θ₀ _⟩

/-- The `p`-value takes values in `[0, 1]`. -/
theorem pValueReal_mem_Icc {Θ₀ : Set Θ} (h₀ : Θ₀.Nonempty)
    (I : InferenceBase.{u, w} Θ) :
    pValueReal Θ₀ h₀ I ∈ Set.Icc (0 : ℝ) 1 :=
  (pValueReal_eq_sup'_and_mem_Icc h₀ I).1

/-- Lower-tail likelihood-ratio `p`-value function mapped into `[0, 1]`. -/
noncomputable def pValueIcc (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty)
    (I : InferenceBase.{u, w} Θ) : Set.Icc (0 : ℝ) 1 :=
  ⟨pValueReal Θ₀ h₀ I, pValueReal_mem_Icc h₀ I⟩

/-- Lower-tail likelihood-ratio `p`-value procedure `Ev_{p-value} : ℐ → [0, 1]`. -/
noncomputable def evPValue (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty) :
    Procedure (InferenceBase.{u, w} Θ) (Set.Icc (0 : ℝ) 1) :=
  graphProcedure (pValueIcc Θ₀ h₀)

/-- Definitional unfolding of `evPValue`. -/
lemma evPValue_def (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty) :
    (evPValue.{u, w} (Θ := Θ) Θ₀ h₀) = graphProcedure (pValueIcc Θ₀ h₀) := rfl

private lemma eventProb_preimage_set {E : StatisticalModel.{u, w} Θ} {Y : Type*} [Fintype Y]
    (T : E.X → Y) (B : Set Y) [DecidablePred (· ∈ B)] (θ : Θ) :
    E.eventProb θ (T ⁻¹' B) = ∑ t : Y, if t ∈ B then inducedMass E T θ t else 0 := by
  classical
  rw [StatisticalModel.eventProb_def]
  have hsum : (∑ t : Y, if t ∈ B then inducedMass E T θ t else 0) =
      ∑ t : Y, ∑ x : E.X, if t ∈ B then (if T x = t then E.mass θ x else 0) else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with ht
    · exact inducedMass_def E T θ t
    · simp
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : T x ∈ B
  · rw [Finset.sum_eq_single (T x)]
    · simp [hx]
    · intro t _ hne
      simp [hne.symm]
    · intro habs
      exact absurd (Finset.mem_univ (T x)) habs
  · rw [Finset.sum_eq_zero]
    · simp [hx]
    · intro t _
      split_ifs with ht htx
      · exact absurd (htx ▸ ht) hx
      · rfl
      · rfl

/-- The lower-tail likelihood-ratio `p`-value preserves `relS`: `Ev_{p-value} ∈ G_S^([0, 1])`. -/
theorem evPValue_mem_preservesClass_relS (Θ₀ : Set Θ) (h₀ : Θ₀.Nonempty) :
    (evPValue.{u, w} (Θ := Θ) Θ₀ h₀) ∈
      preservesClass (relS.{u, w} (Θ := Θ)) (Set.Icc (0 : ℝ) 1) := by
  classical
  rw [mem_preservesClass_iff, evPValue_def, preservesRel_graphProcedure_iff]
  intro I₁ I₂ hS
  ext1
  change pValueReal Θ₀ h₀ I₁ = pValueReal Θ₀ h₀ I₂
  rcases hS with ⟨Y₁, Y₂, inst₁, inst₂, T₁, hT₁, code₁, hcode₁, T₂, hT₂, code₂, hcode₂,
    hm₁, hm₂, h, hmass, hobs⟩
  let B₁ : Set Y₁ := {u | inducedLikelihoodRatio I₁.model T₁ u Θ₀ ≤
    inducedLikelihoodRatio I₁.model T₁ (T₁ I₁.obs) Θ₀}
  let B₂ : Set Y₂ := {u | inducedLikelihoodRatio I₂.model T₂ u Θ₀ ≤
    inducedLikelihoodRatio I₂.model T₂ (T₂ I₂.obs) Θ₀}
  have hA₁ : lrRejectionSet I₁.model I₁.obs Θ₀ = T₁ ⁻¹' B₁ := by
    ext y
    simp only [lrRejectionSet_def, Set.mem_ofPred_eq, Set.mem_preimage, B₁,
      likelihoodRatio_eq_induced_of_sufficient I₁.model hm₁.1]
  have hA₂ : lrRejectionSet I₂.model I₂.obs Θ₀ = T₂ ⁻¹' B₂ := by
    ext y
    simp only [lrRejectionSet_def, Set.mem_ofPred_eq, Set.mem_preimage, B₂,
      likelihoodRatio_eq_induced_of_sufficient I₂.model hm₂.1]
  have hmap_eq : ∀ (θ : Θ) (t : Y₂),
      (I₁.model.pmf θ).map T₁ (h t) = (I₂.model.pmf θ).map T₂ t := by
    intro θ t
    have hm' : inducedMass I₁.model T₁ θ (h t) = inducedMass I₂.model T₂ θ t := by
      simpa only [@inducedModel_mass Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁,
        @inducedModel_mass Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂] using hmass θ t
    exact (ENNReal.toReal_eq_toReal_iff' (((I₁.model.pmf θ).map T₁).apply_ne_top (h t))
      (((I₂.model.pmf θ).map T₂).apply_ne_top t)).mp (by
        simpa only [map_pmf_toReal_eq_inducedMass] using hm')
  have hLR_eq : ∀ t : Y₂,
      inducedLikelihoodRatio I₁.model T₁ (h t) Θ₀ =
        inducedLikelihoodRatio I₂.model T₂ t Θ₀ := by
    intro t
    simp only [inducedLikelihoodRatio_def]
    congr 1
    · refine iSup_congr fun θ ↦ iSup_congr fun _ ↦ hmap_eq θ t
    · refine iSup_congr fun θ ↦ iSup_congr fun _ ↦ hmap_eq θ t
  have hB_iff : ∀ t : Y₂, h t ∈ B₁ ↔ t ∈ B₂ := by
    intro t
    simp only [B₁, B₂, Set.mem_ofPred_eq, hobs, hLR_eq]
  have hev_eq : ∀ θ : Θ,
      I₁.model.eventProb θ (lrRejectionSet I₁.model I₁.obs Θ₀) =
        I₂.model.eventProb θ (lrRejectionSet I₂.model I₂.obs Θ₀) := by
    intro θ
    rw [hA₁, hA₂, @eventProb_preimage_set _ _ _ I₁.model Y₁ inst₁ T₁ B₁ _ θ,
      @eventProb_preimage_set _ _ _ I₂.model Y₂ inst₂ T₂ B₂ _ θ, ← Fintype.sum_equiv h
      (fun t ↦ if t ∈ B₂ then inducedMass I₂.model T₂ θ t else 0)
      (fun t ↦ if t ∈ B₁ then inducedMass I₁.model T₁ θ t else 0)]
    intro t
    have hm' : inducedMass I₁.model T₁ θ (h t) = inducedMass I₂.model T₂ θ t := by
      simpa only [@inducedModel_mass Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁,
        @inducedModel_mass Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂] using hmass θ t
    simp only [hB_iff t, hm']
  rw [pValueReal_def, pValueReal_def]
  exact Finset.sup'_congr _ rfl fun θ _ ↦ hev_eq θ

end LikelihoodRatioPValue

section PosteriorBayesFrequentistAndEvans

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Prior normalizing constant `∑_{θ ∈ Θ} f_{E, θ}(x) π(θ)` for prior `π : PMF Θ`. -/
noncomputable def posteriorDenom (π : PMF Θ) (I : InferenceBase.{u, w} Θ) : ℝ :=
  ∑ θ : Θ, I.model.mass θ I.obs * (π θ).toReal

/-- Definitional unfolding of `posteriorDenom`. -/
lemma posteriorDenom_def (π : PMF Θ) (I : InferenceBase.{u, w} Θ) :
    posteriorDenom π I = ∑ θ : Θ, I.model.mass θ I.obs * (π θ).toReal := rfl

/-- Any strictly positive prior guarantees positive posterior denominator on every inference base
in `ℐ` by effective support. -/
theorem posteriorDenom_pos_of_pos {π : PMF Θ} (hπ : ∀ θ : Θ, 0 < π θ)
    (I : InferenceBase.{u, w} Θ) :
    0 < posteriorDenom π I := by
  obtain ⟨θ₀, hθ₀⟩ := I.model.effective_mass I.obs
  have hπ₀ : 0 < (π θ₀).toReal :=
    ENNReal.toReal_pos (hπ θ₀).ne' (π.apply_ne_top θ₀)
  have hterm : 0 < I.model.mass θ₀ I.obs * (π θ₀).toReal := mul_pos hθ₀ hπ₀
  have hle : I.model.mass θ₀ I.obs * (π θ₀).toReal ≤ posteriorDenom π I :=
    Finset.single_le_sum (fun θ _ ↦ mul_nonneg (I.model.mass_nonneg θ I.obs) ENNReal.toReal_nonneg)
      (Finset.mem_univ θ₀)
  exact lt_of_lt_of_le hterm hle

/-- Posterior probability mass function `π(· | x)` on `Θ` under positive normalizer `hpos`. -/
noncomputable def posteriorPMF (π : PMF Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) : PMF Θ :=
  pmfOfReal (fun θ ↦ (I.model.mass θ I.obs * (π θ).toReal) / posteriorDenom π I)
    (fun θ ↦ div_nonneg (mul_nonneg (I.model.mass_nonneg θ I.obs) ENNReal.toReal_nonneg) hpos.le)
    (by rw [← Finset.sum_div, ← posteriorDenom_def, div_self hpos.ne'])

/-- Posterior mass function `π(θ | x) = f_{E, θ}(x) π(θ) / ∑_{θ'} f_{E, θ'}(x) π(θ')`. -/
noncomputable def posteriorMass (π : PMF Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) (θ : Θ) : ℝ :=
  (posteriorPMF π I hpos θ).toReal

/-- Definitional unfolding of `posteriorMass`. -/
lemma posteriorMass_def (π : PMF Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) (θ : Θ) :
    posteriorMass π I hpos θ = (I.model.mass θ I.obs * (π θ).toReal) / posteriorDenom π I := by
  dsimp only [posteriorMass, posteriorPMF]
  exact pmfOfReal_toReal _ _ _ θ

/-- Nonnegativity of `posteriorMass`. -/
lemma posteriorMass_nonneg (π : PMF Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) (θ : Θ) :
    0 ≤ posteriorMass π I hpos θ :=
  ENNReal.toReal_nonneg

/-- Total posterior mass sums to `1` across `Θ`. -/
@[simp, grind =]
theorem sum_posteriorMass_eq_one (π : PMF Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) :
    ∑ θ : Θ, posteriorMass π I hpos θ = 1 :=
  (posteriorPMF π I hpos).sum_toReal_eq_one

/-- Posterior probabilities over `Θ₀ ⊆ Θ` in `ℝ`. -/
noncomputable def posteriorProbReal (π : PMF Θ) (Θ₀ : Set Θ)
    (I : InferenceBase.{u, w} Θ) (hpos : 0 < posteriorDenom π I) : ℝ :=
  by classical exact ∑ θ : Θ, if θ ∈ Θ₀ then posteriorMass π I hpos θ else 0

/-- Definitional unfolding of `posteriorProbReal`. -/
lemma posteriorProbReal_def (π : PMF Θ) (Θ₀ : Set Θ) (I : InferenceBase.{u, w} Θ)
    (hpos : 0 < posteriorDenom π I) [DecidablePred (· ∈ Θ₀)] :
    posteriorProbReal π Θ₀ I hpos =
      ∑ θ : Θ, if θ ∈ Θ₀ then posteriorMass π I hpos θ else 0 := by
  dsimp only [posteriorProbReal]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ Θ₀ <;> simp [hθ]

/-- Posterior probability of `Θ₀` lies in `[0, 1]`. -/
theorem posteriorProbReal_mem_Icc (π : PMF Θ) (Θ₀ : Set Θ)
    (I : InferenceBase.{u, w} Θ) (hpos : 0 < posteriorDenom π I) :
    posteriorProbReal π Θ₀ I hpos ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [posteriorProbReal_def]
  refine ⟨Finset.sum_nonneg fun θ _ ↦ by
      split_ifs <;> [exact posteriorMass_nonneg π I hpos θ; exact le_rfl],
    le_trans (Finset.sum_le_sum fun θ _ ↦ by
      split_ifs <;> [exact le_rfl; exact posteriorMass_nonneg π I hpos θ])
      (sum_posteriorMass_eq_one π I hpos).le⟩

/-- Bayesian posterior procedure `Ev_π : ℐ → [0, 1]` for a prior `π`, subset `Θ₀ ⊆ Θ`, and
everywhere-positive normalizer `hpos`. -/
noncomputable def evPosterior (π : PMF Θ) (Θ₀ : Set Θ)
    (hpos : ∀ I : InferenceBase.{u, w} Θ, 0 < posteriorDenom π I) :
    Procedure (InferenceBase.{u, w} Θ) (Set.Icc (0 : ℝ) 1) :=
  graphProcedure (fun I ↦ ⟨posteriorProbReal π Θ₀ I (hpos I),
    posteriorProbReal_mem_Icc π Θ₀ I (hpos I)⟩)

/-- Definitional unfolding of `evPosterior`. -/
lemma evPosterior_def (π : PMF Θ) (Θ₀ : Set Θ)
    (hpos : ∀ I : InferenceBase.{u, w} Θ, 0 < posteriorDenom π I) :
    (evPosterior.{u, w} (Θ := Θ) π Θ₀ hpos) =
      graphProcedure (fun I ↦ ⟨posteriorProbReal π Θ₀ I (hpos I),
        posteriorProbReal_mem_Icc π Θ₀ I (hpos I)⟩) :=
  rfl

/-- Posterior probabilities preserve `relL`: `Ev_π ∈ G_L^([0, 1])`. -/
theorem evPosterior_mem_preservesClass_relL (π : PMF Θ) (Θ₀ : Set Θ)
    (hpos : ∀ I : InferenceBase.{u, w} Θ, 0 < posteriorDenom π I) :
    (evPosterior.{u, w} (Θ := Θ) π Θ₀ hpos) ∈
      preservesClass (relL.{u, w} (Θ := Θ)) (Set.Icc (0 : ℝ) 1) := by
  classical
  rw [mem_preservesClass_iff, evPosterior_def, preservesRel_graphProcedure_iff]
  rintro I₁ I₂ ⟨k, hk, hlik⟩
  ext1
  change posteriorProbReal π Θ₀ I₁ (hpos I₁) = posteriorProbReal π Θ₀ I₂ (hpos I₂)
  rw [posteriorProbReal_def, posteriorProbReal_def]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  split_ifs
  · simp only [posteriorMass_def, posteriorDenom_def]
    have hnum : I₁.model.mass θ I₁.obs * (π θ).toReal =
        k * (I₂.model.mass θ I₂.obs * (π θ).toReal) := by
      rw [hlik θ, mul_assoc]
    have hden : (∑ θ' : Θ, I₁.model.mass θ' I₁.obs * (π θ').toReal) =
        k * ∑ θ' : Θ, I₂.model.mass θ' I₂.obs * (π θ').toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      rw [hlik θ', mul_assoc]
    rw [hnum, hden, mul_div_mul_left _ _ hk.ne']
  · rfl

/-- Evans' relation-valued likelihood procedure (`𝒜 = ℐ`). -/
def evRelL : Procedure (InferenceBase.{u, w} Θ) (InferenceBase.{u, w} Θ) :=
  {p | relL p.1 p.2}

/-- Evans' relation-valued sufficiency procedure (`𝒜 = ℐ`). -/
def evRelS : Procedure (InferenceBase.{u, w} Θ) (InferenceBase.{u, w} Θ) :=
  {p | relS p.1 p.2}

/-- Evans' relation-valued conditionality procedure (`𝒜 = ℐ`). -/
def evRelC : Procedure (InferenceBase.{u, w} Θ) (InferenceBase.{u, w} Θ) :=
  {p | relC p.1 p.2}

/-- Evans' likelihood procedure preserves `relL`. -/
theorem evRelL_mem_preservesClass_relL :
    (evRelL.{u, w} (Θ := Θ)) ∈
      preservesClass (relL.{u, w} (Θ := Θ)) (InferenceBase.{u, w} Θ) := by
  intro I₁ I₂ h₁₂
  ext I
  simp only [mem_outputSet_iff, evRelL, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ equivalence_relL.trans (equivalence_relL.symm h₁₂) h,
    fun h ↦ equivalence_relL.trans h₁₂ h⟩

/-- Bayesian inference information procedure `Ev_B ⊆ ℐ × (ℒ_Θ × Π_Θ)`: pairs `(I, (g, π))`
where `g = c * f_{E, •}(x)` for some `c > 0` and `π ∈ PMF Θ`. -/
def evBayes : Procedure (InferenceBase.{u, w} Θ) ((Θ → ℝ) × PMF Θ) :=
  {p | ∃ c : ℝ, 0 < c ∧ p.2.1 = fun θ ↦ c * p.1.model.mass θ p.1.obs}

/-- Definitional unfolding of `evBayes`. -/
lemma evBayes_def :
    (evBayes.{u, w} (Θ := Θ)) =
      {p | ∃ c : ℝ, 0 < c ∧ p.2.1 = fun θ ↦ c * p.1.model.mass θ p.1.obs} := rfl

/-- The Bayesian inference information procedure preserves `relL`:
`Ev_B ∈ G_L^(ℒ_Θ × Π_Θ)`. -/
theorem evBayes_mem_preservesClass_relL :
    (evBayes.{u, w} (Θ := Θ)) ∈
      preservesClass (relL.{u, w} (Θ := Θ)) ((Θ → ℝ) × PMF Θ) := by
  intro I₁ I₂ ⟨k, hk, hlik⟩
  ext ⟨g, π⟩
  simp only [mem_outputSet_iff, evBayes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * k, mul_pos hc hk, funext fun θ ↦ ?_⟩
    rw [hlik θ, mul_assoc]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * k⁻¹, mul_pos hc (inv_pos.mpr hk), funext fun θ ↦ ?_⟩
    rw [hlik θ]
    field_simp [hk.ne']

/-- A confidence-region procedure `CR : E.X → Set Θ` has nominal level `1 - α` on `E` if its
coverage probability is at least `1 - α` for every `θ ∈ Θ`. -/
def IsConfidenceRegionProc (E : StatisticalModel.{u, w} Θ) (α : ℝ)
    (CR : E.X → Set Θ) : Prop :=
  ∀ θ : Θ, 1 - α ≤ E.eventProb θ {z : E.X | θ ∈ CR z}

/-- Definitional unfolding of `IsConfidenceRegionProc`. -/
lemma isConfidenceRegionProc_def (E : StatisticalModel.{u, w} Θ) (α : ℝ)
    (CR : E.X → Set Θ) :
    IsConfidenceRegionProc E α CR =
      ∀ θ : Θ, 1 - α ≤ E.eventProb θ {z : E.X | θ ∈ CR z} := rfl

/-- Frequentist `1 - α` confidence-region procedure `Ev_F ⊆ ℐ × 2^Θ`. -/
def evFrequentist (α : ℝ) : Procedure (InferenceBase.{u, w} Θ) (Set Θ) :=
  {p | ∃ CR : p.1.model.X → Set Θ, IsConfidenceRegionProc p.1.model α CR ∧ p.2 = CR p.1.obs}

/-- Definitional unfolding of `evFrequentist`. -/
lemma evFrequentist_def (α : ℝ) :
    (evFrequentist.{u, w} (Θ := Θ) α) =
      {p | ∃ CR : p.1.model.X → Set Θ, IsConfidenceRegionProc p.1.model α CR ∧
        p.2 = CR p.1.obs} := rfl

/-- For `α ∈ (0, 1)`, `Set.univ` is always in `outputSet (evFrequentist α) I`. -/
theorem univ_mem_outputSet_evFrequentist {α : ℝ} (hα0 : 0 ≤ α)
    (I : InferenceBase.{u, w} Θ) :
    Set.univ ∈ outputSet (evFrequentist α) I := by
  refine ⟨fun _ ↦ Set.univ, fun θ ↦ ?_, rfl⟩
  have huniv : {z : I.model.X | θ ∈ (Set.univ : Set Θ)} = Set.univ := by ext z; simp
  rw [huniv, I.model.eventProb_univ]
  linarith

end PosteriorBayesFrequentistAndEvans

end Papers.arxiv_2609_26776
