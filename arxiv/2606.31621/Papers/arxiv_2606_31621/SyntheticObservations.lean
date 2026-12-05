module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_31621.FixedEvent
public import «Papers».arxiv_2606_31621.RollingEvent
public import «Papers».arxiv_2606_31621.RevisionCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Synthetic Observations and Conditional Product Distributions

This module formalizes the first part of Section 4 (`\label{syn_PITs}`) and the Appendix proof of
Lemma 4.3 (`\label{F_inv_U}`) from *Calibrated Probability Forecast Sequences and Measure-Valued
Martingales* (`arXiv:2606.31621v1`):

* `IsProductCondLaw`: conditional product distribution
  `ℒ((X_0, ..., X_{m-1}) | Ψ) = ν_0 ⊗ ... ⊗ ν_{m-1}` (Section 4, Eq. 316), together with
  marginal extraction (`isProductCondLaw_marginal`), conditional law given prefix histories
  (`isProductCondLaw_condLaw_given_prefix`, Eq. 335), conditional expectation invariance under
  past synthetic observations (`isProductCondLaw_condExp_given_prefix`, Eq. 362), and Dirac
  extension (`isProductCondLaw_snoc_dirac`, Eqs. 414 & 447).
* `synthetic_observations_iff`: equivalence between `(μ_0, ..., μ_n)` being a measure-valued
  martingale and `(μ_0, ..., μ_{n-1})` being auto-calibrated as a rolling-event forecast sequence
  for synthetic observations `(X_0, ..., X_{n-1})` (Proposition 4.2
  `\label{synthetic_observations}`, lines 313–366).
* `quantile_uniform_product_condLaw`: conditional product law of inverse-CDF synthetic
  observations `(F_0⁻¹(U_0), ..., F_{m-1}⁻¹(U_{m-1}))` given `σ(F_0, ..., F_{m-1}, Ψ)`
  (Lemma 4.3 `\label{F_inv_U}`, lines 383–389 & Appendix lines 979–1000), together with its
  clamped quantile helper `clampedSynObs` and `quantile_clamped_product_condLaw`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4 (`\label{syn_PITs}`), lines 313–389: `IsProductCondLaw`, `synthetic_observations_iff`
  (`\label{synthetic_observations}`), `quantile_uniform_product_condLaw` (`\label{F_inv_U}`).
* Appendix (`\label{appn}`), lines 979–1000: proof of `\label{F_inv_U}`.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Conditional Product Distributions `IsProductCondLaw` -/

section ProductCondLaw

/-- Predicate expressing that `(X_0, ..., X_{m-1})` has regular conditional distribution
`ν_0 ⊗ ... ⊗ ν_{m-1}` given `Ψ` (Section 4, Eq. 316). -/
def IsProductCondLaw {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    {m : ℕ} (X : Fin m → Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (ν : Fin m → Ω → ProbabilityMeasure S) : Prop :=
  ∀ (A : Fin m → Set S), (∀ j, MeasurableSet (A j)) →
    P[(⋂ j, X j ⁻¹' A j).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
      fun ω ↦ ∏ j, (ν j ω : Measure S).real (A j)

/-- Unfolding characterization of `IsProductCondLaw`. -/
theorem isProductCondLaw_def {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    {m : ℕ} (X : Fin m → Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (ν : Fin m → Ω → ProbabilityMeasure S) :
    IsProductCondLaw X Ψ P ν ↔
      ∀ (A : Fin m → Set S), (∀ j, MeasurableSet (A j)) →
        P[(⋂ j, X j ⁻¹' A j).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
          fun ω ↦ ∏ j, (ν j ω : Measure S).real (A j) := by
  unfold IsProductCondLaw
  rfl

private lemma abs_indicator_le_one {α : Type*} (E : Set α) (x : α) :
    |E.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ E <;> simp [hx]

private lemma probMeasure_real_mem_Icc {S : Type*} [MeasurableSpace S]
    (η : ProbabilityMeasure S) (E : Set S) :
    (η : Measure S).real E ∈ Icc (0 : ℝ) 1 := by
  rw [Measure.real]
  exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (η : Measure S)))⟩

private lemma prod_probMeasure_real_mem_Icc {S : Type*} [MeasurableSpace S] {m : ℕ}
    (ν : Fin m → ProbabilityMeasure S) (A : Fin m → Set S) :
    (∏ j : Fin m, (ν j : Measure S).real (A j)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun j _ ↦ (probMeasure_real_mem_Icc (ν j) (A j)).1, ?_⟩
  exact Finset.prod_le_one₀ (s := Finset.univ)
    (f := fun j : Fin m ↦ (ν j : Measure S).real (A j))
    (fun j _ ↦ (probMeasure_real_mem_Icc (ν j) (A j)).1)
    (fun j _ ↦ (probMeasure_real_mem_Icc (ν j) (A j)).2)

private lemma measurable_prod_probMeasure_real {Ω S : Type*} [MeasurableSpace S]
    {Ψ : MeasurableSpace Ω} {m : ℕ}
    {ν : Fin m → Ω → ProbabilityMeasure S} (hν : ∀ j, Measurable[Ψ] (ν j))
    {A : Fin m → Set S} (hA : ∀ j, MeasurableSet (A j)) :
    Measurable[Ψ] (fun ω ↦ ∏ j : Fin m, (ν j ω : Measure S).real (A j)) :=
  Finset.measurable_prod Finset.univ fun j _ ↦
    @measurable_real_apply_of_measurable Ω S Ψ _ (ν j) (hν j) (A j) (hA j)

private lemma integrable_prod_probMeasure_real {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ) {m : ℕ}
    {ν : Fin m → Ω → ProbabilityMeasure S} (hν : ∀ j, Measurable[Ψ] (ν j))
    {A : Fin m → Set S} (hA : ∀ j, MeasurableSet (A j))
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] :
    Integrable (fun ω ↦ ∏ j : Fin m, (ν j ω : Measure S).real (A j)) P := by
  refine Integrable.of_bound
    ((measurable_prod_probMeasure_real hν hA).mono hΨ le_rfl).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := prod_probMeasure_real_mem_Icc (fun j ↦ ν j ω) A
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2

private lemma setIntegral_eq_of_isPiSystem_sup_strictPrefix
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    {P : Measure[mΩ] Ω} {Φ : MeasurableSpace Ω} (hΦ : Φ ≤ mΩ)
    {n : ℕ} {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j)) (i : Fin n)
    {f g : Ω → ℝ} (hf_int : Integrable f P) (hg_int : Integrable g P)
    (h_univ : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P)
    (h_rect : ∀ (C : Set Ω) (A : Fin n → Set S),
      MeasurableSet[Φ] C → (∀ j, MeasurableSet (A j)) →
      ∫ ω in C ∩ ⋂ (j : Fin n) (_ : j < i), X j ⁻¹' A j, g ω ∂P =
        ∫ ω in C ∩ ⋂ (j : Fin n) (_ : j < i), X j ⁻¹' A j, f ω ∂P)
    {E : Set Ω} (hE : MeasurableSet[Φ ⊔ strictPrefixSigma X i] E) :
    ∫ ω in E, g ω ∂P = ∫ ω in E, f ω ∂P := by
  let Ψ₂ : MeasurableSpace Ω := Φ ⊔ strictPrefixSigma X i
  have hΨ₂ : Ψ₂ ≤ mΩ := sup_le hΦ (strictPrefixSigma_le hX i)
  let p : Set (Set Ω) :=
    {E : Set Ω | ∃ (C : Set Ω) (A : Fin n → Set S),
      MeasurableSet[Φ] C ∧ (∀ j, MeasurableSet (A j)) ∧
      E = C ∩ ⋂ (j : Fin n) (_ : j < i), X j ⁻¹' A j}
  have hp_pi : IsPiSystem p := by
    rintro _ ⟨C₁, A₁, hC₁, hA₁, rfl⟩ _ ⟨C₂, A₂, hC₂, hA₂, rfl⟩ _
    refine ⟨C₁ ∩ C₂, fun j ↦ A₁ j ∩ A₂ j, hC₁.inter hC₂, fun j ↦ (hA₁ j).inter (hA₂ j), ?_⟩
    ext ω; simp only [mem_inter_iff, mem_iInter, mem_preimage]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, fun j hj ↦ ⟨h2 j hj, h4 j hj⟩⟩,
      fun ⟨⟨h1, h3⟩, h24⟩ ↦ ⟨⟨h1, fun j hj ↦ (h24 j hj).1⟩, ⟨h3, fun j hj ↦ (h24 j hj).2⟩⟩⟩
  have hp_gen : Ψ₂ = MeasurableSpace.generateFrom p := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro C hC
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨C, fun _ ↦ univ, hC, fun _ ↦ MeasurableSet.univ, ?_⟩
        ext ω; simp
      · refine iSup₂_le fun j hji _ ⟨A₀, hA₀, hS⟩ ↦ ?_
        subst hS
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨univ, fun k ↦ if k = j then A₀ else univ, MeasurableSet.univ,
            fun k ↦ by
              dsimp
              split_ifs
              · exact hA₀
              · exact MeasurableSet.univ,
            ?_⟩
        ext ω; simp only [univ_inter, mem_preimage, mem_iInter]
        refine ⟨fun h k _ ↦ ?_, fun h ↦ by simpa using h j hji⟩
        split_ifs with hkj
        · subst hkj; exact h
        · exact mem_univ _
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨C, A, hC, hA, rfl⟩
      refine (le_sup_left (a := Φ) (b := strictPrefixSigma X i) C hC).inter ?_
      refine MeasurableSet.biInter (Set.to_countable _) fun j hji ↦ ?_
      exact le_sup_right (a := Φ) (b := strictPrefixSigma X i) _
        (le_strictPrefixSigma X hji _ ⟨A j, hA j, rfl⟩)
  refine MeasurableSpace.induction_on_inter (m := Ψ₂)
    (C := fun S _ ↦ ∫ ω in S, g ω ∂P = ∫ ω in S, f ω ∂P) hp_gen hp_pi (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨C, A, hC, hA, rfl⟩; exact h_rect C A hC hA
  · intro F hF ih
    have hFmΩ : MeasurableSet[mΩ] F := hΨ₂ F hF
    have h_compl_f : ∫ ω in Fᶜ, f ω ∂P = (∫ ω, f ω ∂P) - ∫ ω in F, f ω ∂P := by
      rw [← integral_add_compl hFmΩ hf_int]; ring
    have h_compl_g : ∫ ω in Fᶜ, g ω ∂P = (∫ ω, g ω ∂P) - ∫ ω in F, g ω ∂P := by
      rw [← integral_add_compl hFmΩ hg_int]; ring
    rw [h_compl_g, h_compl_f, ih, h_univ]
  · intro s h_disj h_meas ih
    rw [integral_iUnion (fun k ↦ hΨ₂ _ (h_meas k)) h_disj hg_int.integrableOn,
      integral_iUnion (fun k ↦ hΨ₂ _ (h_meas k)) h_disj hf_int.integrableOn]
    simp_rw [ih]

/-- Marginal extraction: if `(X_0, ..., X_{m-1})` has conditional product distribution
`ν_0 ⊗ ... ⊗ ν_{m-1}` given `Ψ`, then each coordinate `X_k` has regular conditional distribution
`ν_k` given `Ψ`. -/
theorem isProductCondLaw_marginal {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {m : ℕ} {X : Fin m → Ω → S} {Ψ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {ν : Fin m → Ω → ProbabilityMeasure S}
    (hΨ : Ψ ≤ mΩ) (hprod : IsProductCondLaw X Ψ P ν) (k : Fin m)
    (hXk : Measurable[mΩ] (X k)) (hνk : Measurable[Ψ] (ν k)) :
    IsCondLawVersion (X k) Ψ P (ν k) := by
  classical
  refine isCondLawVersion_iff.mpr ⟨hνk, fun B hB ↦ ?_⟩
  let A : Fin m → Set S := fun j ↦ if j = k then B else univ
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ by
    dsimp only [A]
    split_ifs
    · exact hB
    · exact MeasurableSet.univ
  have h_inter : (⋂ j, X j ⁻¹' A j) = X k ⁻¹' B := by
    ext ω; simp only [mem_iInter, mem_preimage, A]
    refine ⟨fun h ↦ by simpa using h k, fun h j ↦ ?_⟩
    split_ifs with hjk
    · subst hjk; exact h
    · exact mem_univ _
  have h_prod : (fun ω ↦ ∏ j, (ν j ω : Measure S).real (A j)) =
      fun ω ↦ (ν k ω : Measure S).real B := by
    ext ω
    refine (Finset.prod_eq_single k (fun j _ hjk ↦ ?_)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    · simp [A, hjk]
    · simp [A]
  have h1 := hprod A hA
  rw [h_inter, h_prod] at h1
  exact h1.symm.trans (condLaw_apply_ae_eq_condExp P hΨ hXk hB).symm

/-- Conditional distribution given full forecast sequence and strict prefix of synthetic
observations (Section 4, Eq. 335):
`ℒ(X_i | μ_0, ..., μ_n, X_0, ..., X_{i-1}) = μ_{i+1}`. -/
theorem isProductCondLaw_condLaw_given_prefix {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {n : ℕ}
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hprod : IsProductCondLaw X (tupleSigma μ) P (fun j ↦ μ j.succ)) (i : Fin n) :
    IsCondLawVersion (X i) (tupleSigma μ ⊔ strictPrefixSigma X i) P (μ i.succ) := by
  classical
  let Ψ₁ : MeasurableSpace Ω := tupleSigma μ
  let Ψ₂ : MeasurableSpace Ω := tupleSigma μ ⊔ strictPrefixSigma X i
  have hΨ₁ : Ψ₁ ≤ mΩ := tupleSigma_le hμ
  have hΨ₂ : Ψ₂ ≤ mΩ := sup_le hΨ₁ (strictPrefixSigma_le hX i)
  have hμ_succ_Ψ₁ : Measurable[Ψ₁] (μ i.succ) := measurable_at_tupleSigma μ i.succ
  refine isCondLawVersion_iff.mpr ⟨hμ_succ_Ψ₁.mono le_sup_left le_rfl, fun B hB ↦ ?_⟩
  let f : Ω → ℝ := (X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := fun ω ↦ (μ i.succ ω : Measure S).real B
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator ((hX i) hB)
  have hg_Ψ₁ : StronglyMeasurable[Ψ₁] g :=
    (@measurable_real_apply_of_measurable Ω S Ψ₁ _ (μ i.succ) hμ_succ_Ψ₁ B hB).stronglyMeasurable
  have hg_meas : StronglyMeasurable[Ψ₂] g := hg_Ψ₁.mono le_sup_left
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_meas.mono hΨ₂).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      have hm := probMeasure_real_mem_Icc (μ i.succ ω) B
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  have h_univ : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P := by
    have h_m := isProductCondLaw_marginal hΨ₁ hprod i (hX i) hμ_succ_Ψ₁
    rw [← integral_condExp (μ := P) hΨ₁ (f := f),
      integral_congr_ae (((isCondLawVersion_iff.mp h_m).2 B hB).trans
        (condLaw_apply_ae_eq_condExp P hΨ₁ (hX i) hB)).symm]
  have h_ce : P[f | Ψ₂] =ᵐ[P] g := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hΨ₂ hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun E hE _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
    refine setIntegral_eq_of_isPiSystem_sup_strictPrefix hΨ₁ hX i hf_int hg_int h_univ
      (fun C A hC hA ↦ ?_) hE
    let A₁ : Fin n → Set S := fun j ↦ if j < i then A j else if j = i then B else univ
    let A₂ : Fin n → Set S := fun j ↦ if j < i then A j else univ
    have hA₁ : ∀ j, MeasurableSet (A₁ j) := fun j ↦ by
      dsimp only [A₁]
      split_ifs
      · exact hA j
      · exact hB
      · exact MeasurableSet.univ
    have hA₂ : ∀ j, MeasurableSet (A₂ j) := fun j ↦ by
      dsimp only [A₂]
      split_ifs
      · exact hA j
      · exact MeasurableSet.univ
    let W : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      (μ j.succ ω : Measure S).real (A j)
    have h_prod₁ : (fun ω ↦ ∏ j, (μ j.succ ω : Measure S).real (A₁ j)) =
        fun ω ↦ g ω * W ω := by
      ext ω
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j < i)]
      have h_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          (μ j.succ ω : Measure S).real (A₁ j)) = W ω :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j < i := (Finset.mem_filter.mp hj).2; simp [A₁, hji]
      have h_ge : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i),
          (μ j.succ ω : Measure S).real (A₁ j)) = g ω := by
        refine (Finset.prod_eq_single i (fun j hj hji ↦ ?_) (fun hi ↦ ?_)).trans ?_
        · have hnot : ¬ j < i := (Finset.mem_filter.mp hj).2; simp [A₁, hnot, hji]
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
        · simp [A₁, g]
      rw [h_lt, h_ge, mul_comm]
    have h_prod₂ : (fun ω ↦ ∏ j, (μ j.succ ω : Measure S).real (A₂ j)) = W := by
      ext ω
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j < i)]
      have h_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          (μ j.succ ω : Measure S).real (A₂ j)) = W ω :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j < i := (Finset.mem_filter.mp hj).2; simp [A₂, hji]
      have h_ge : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i),
          (μ j.succ ω : Measure S).real (A₂ j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hnot : ¬ j < i := (Finset.mem_filter.mp hj).2; simp [A₂, hnot]
      rw [h_lt, h_ge, mul_one]
    let S_past : Set Ω := ⋂ (j : Fin n) (_ : j < i), X j ⁻¹' A j
    have hS_past_meas : MeasurableSet[mΩ] S_past :=
      MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hX j) (hA j)
    have h_inter₁ : (⋂ j, X j ⁻¹' A₁ j) = S_past ∩ (X i ⁻¹' B) := by
      ext ω; simp only [S_past, mem_iInter, mem_inter_iff, mem_preimage, A₁]
      refine ⟨fun h ↦ ⟨fun j hji ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
      · have hj := h j; simp only [hji, ↓reduceIte] at hj; exact hj
      · have hi := h i; simp only [lt_irrefl, ↓reduceIte] at hi; exact hi
      · split_ifs with hji hjeq
        · exact h1 j hji
        · subst hjeq; exact h2
        · exact mem_univ _
    have h_inter₂ : (⋂ j, X j ⁻¹' A₂ j) = S_past := by
      ext ω; simp only [S_past, mem_iInter, mem_preimage, A₂]
      refine ⟨fun h j hji ↦ ?_, fun h j ↦ ?_⟩
      · have hj := h j; simp only [hji, ↓reduceIte] at hj; exact hj
      · split_ifs with hji
        · exact h j hji
        · exact mem_univ _
    have h_set_f : ∫ ω in C ∩ S_past, f ω ∂P =
        ∫ ω in C, (⋂ j, X j ⁻¹' A₁ j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [h_inter₁, ← integral_indicator ((hΨ₁ C hC).inter hS_past_meas),
        ← integral_indicator (hΨ₁ C hC)]
      congr 1; ext ω
      by_cases hωC : ω ∈ C <;> by_cases hωS : ω ∈ S_past <;>
        by_cases hωB : ω ∈ X i ⁻¹' B <;> simp [f, hωC, hωS, hωB]
    have h_set_g : ∫ ω in C ∩ S_past, g ω ∂P =
        ∫ ω in C, g ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [← integral_indicator ((hΨ₁ C hC).inter hS_past_meas), ← integral_indicator (hΨ₁ C hC)]
      congr 1; ext ω; by_cases hωC : ω ∈ C <;> by_cases hωS : ω ∈ S_past <;> simp [hωC, hωS]
    have h_ce1 := hprod A₁ hA₁; rw [h_prod₁] at h_ce1
    have h_int1 : ∫ ω in C, (⋂ j, X j ⁻¹' A₁ j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in C, g ω * W ω ∂P := by
      have h_ind_int : Integrable ((⋂ j, X j ⁻¹' A₁ j).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (MeasurableSet.iInter fun j ↦ (hX j) (hA₁ j))
      rw [← setIntegral_condExp hΨ₁ h_ind_int hC]
      exact setIntegral_congr_ae (hΨ₁ C hC) (h_ce1.mono fun _ hω _ ↦ hω)
    have h_ce2 := hprod A₂ hA₂; rw [h_inter₂, h_prod₂] at h_ce2
    have h_ind_S_int : Integrable (S_past.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hS_past_meas
    have h_mul_int : Integrable (fun ω ↦ g ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      h_ind_S_int.bdd_mul (hg_Ψ₁.mono hΨ₁).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          have hm := probMeasure_real_mem_Icc (μ i.succ ω) B
          rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
    have h_ce_mul : P[fun ω ↦ g ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω | Ψ₁] =ᵐ[P]
        fun ω ↦ g ω * W ω := by
      have h_pull : P[fun ω ↦ g ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω | Ψ₁] =ᵐ[P]
          g * P[S_past.indicator (fun _ ↦ (1 : ℝ)) | Ψ₁] :=
        condExp_mul_of_stronglyMeasurable_left hg_Ψ₁ h_mul_int h_ind_S_int
      filter_upwards [h_pull, h_ce2] with ω hp hw
      dsimp only [Ψ₁] at hp
      simp only [Pi.mul_apply] at hp; rw [hp, hw]
    have h_int2 : ∫ ω in C, g ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in C, g ω * W ω ∂P := by
      rw [← setIntegral_condExp hΨ₁ h_mul_int hC]
      exact setIntegral_congr_ae (hΨ₁ C hC) (h_ce_mul.mono fun _ hω _ ↦ hω)
    rw [h_set_g, h_set_f, h_int2, h_int1]
  exact h_ce.symm.trans (condLaw_apply_ae_eq_condExp P hΨ₂ (hX i) hB).symm

/-- Conditional expectation invariance under past synthetic observations (Section 4, Eq. 362):
`𝔼[μ_{i+1} | μ_0, ..., μ_i, X_0, ..., X_{i-1}] = 𝔼[μ_{i+1} | μ_0, ..., μ_i]`. -/
theorem isProductCondLaw_condExp_given_prefix {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {n : ℕ}
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hprod : IsProductCondLaw X (tupleSigma μ) P (fun j ↦ μ j.succ)) (i : Fin n) :
    IsCondExpectationProbMeasure (μ i.succ) (prefixSigma μ i.castSucc ⊔ strictPrefixSigma X i) P
      (condExpProbMeasure (μ i.succ) (prefixSigma μ i.castSucc) P) := by
  classical
  let Φ₁ : MeasurableSpace Ω := prefixSigma μ i.castSucc
  let Φ₂ : MeasurableSpace Ω := prefixSigma μ i.castSucc ⊔ strictPrefixSigma X i
  let Ψ₁ : MeasurableSpace Ω := tupleSigma μ
  have hΦ₁ : Φ₁ ≤ mΩ := prefixSigma_le hμ i.castSucc
  have hΦ₂ : Φ₂ ≤ mΩ := sup_le hΦ₁ (strictPrefixSigma_le hX i)
  have hΨ₁ : Ψ₁ ≤ mΩ := tupleSigma_le hμ
  let ν : Ω → ProbabilityMeasure S := condExpProbMeasure (μ i.succ) Φ₁ P
  have hν_Φ₁ : Measurable[Φ₁] ν := measurable_condExpProbMeasure (μ i.succ) Φ₁ P
  refine (isCondExpectationProbMeasure_iff _ _ _ _).mpr
    ⟨hν_Φ₁.mono le_sup_left le_rfl, fun B hB ↦ ?_⟩
  let g : Ω → ℝ := fun ω ↦ (ν ω : Measure S).real B
  let f : Ω → ℝ := fun ω ↦ (μ i.succ ω : Measure S).real B
  have hg_Φ₁ : StronglyMeasurable[Φ₁] g :=
    (@measurable_real_apply_of_measurable Ω S Φ₁ _ ν hν_Φ₁ B hB).stronglyMeasurable
  have hg_Φ₂ : StronglyMeasurable[Φ₂] g := hg_Φ₁.mono le_sup_left
  have hf_Ψ₁ : StronglyMeasurable[Ψ₁] f :=
    (@measurable_real_apply_of_measurable Ω S Ψ₁ _ (μ i.succ)
      (measurable_at_tupleSigma μ i.succ) B hB).stronglyMeasurable
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_Φ₂.mono hΦ₂).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      have hm := probMeasure_real_mem_Icc (ν ω) B
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  have hf_int : Integrable f P :=
    Integrable.of_bound (hf_Ψ₁.mono hΨ₁).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      have hm := probMeasure_real_mem_Icc (μ i.succ ω) B
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  have h_ce_Φ₁ : g =ᵐ[P] P[f | Φ₁] :=
    condExpProbMeasure_apply_ae_eq_condExp P hΦ₁ (hμ i.succ) hB
  have h_univ : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P := by
    rw [integral_congr_ae h_ce_Φ₁, integral_condExp (μ := P) hΦ₁ (f := f)]
  refine ae_eq_condExp_of_forall_setIntegral_eq hΦ₂ hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun E hE _ ↦ ?_) hg_Φ₂.aestronglyMeasurable
  refine setIntegral_eq_of_isPiSystem_sup_strictPrefix hΦ₁ hX i hf_int hg_int h_univ
    (fun C A hC hA ↦ ?_) hE
  let A₂ : Fin n → Set S := fun j ↦ if j < i then A j else univ
  have hA₂ : ∀ j, MeasurableSet (A₂ j) := fun j ↦ by
    dsimp only [A₂]
    split_ifs
    · exact hA j
    · exact MeasurableSet.univ
  let W : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
    (μ j.succ ω : Measure S).real (A j)
  have hW_Φ₁ : StronglyMeasurable[Φ₁] W := by
    refine (Finset.measurable_prod (Finset.univ.filter (fun j : Fin n ↦ j < i))
      fun j hj ↦ ?_).stronglyMeasurable
    have hji : j < i := (Finset.mem_filter.mp hj).2
    exact @measurable_real_apply_of_measurable Ω S Φ₁ _ (μ j.succ)
      (measurable_at_prefixSigma μ (Fin.le_def.mpr (Nat.succ_le_of_lt hji))) (A j) (hA j)
  have h_prod₂ : (fun ω ↦ ∏ j, (μ j.succ ω : Measure S).real (A₂ j)) = W := by
    ext ω
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j < i)]
    have h_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        (μ j.succ ω : Measure S).real (A₂ j)) = W ω :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hji : j < i := (Finset.mem_filter.mp hj).2; simp [A₂, hji]
    have h_ge : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i),
        (μ j.succ ω : Measure S).real (A₂ j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hnot : ¬ j < i := (Finset.mem_filter.mp hj).2; simp [A₂, hnot]
    rw [h_lt, h_ge, mul_one]
  let S_past : Set Ω := ⋂ (j : Fin n) (_ : j < i), X j ⁻¹' A j
  have hS_past_meas : MeasurableSet[mΩ] S_past :=
    MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hX j) (hA j)
  have h_inter₂ : (⋂ j, X j ⁻¹' A₂ j) = S_past := by
    ext ω; simp only [S_past, mem_iInter, mem_preimage, A₂]
    refine ⟨fun h j hji ↦ ?_, fun h j ↦ ?_⟩
    · have hj := h j; simp only [hji, ↓reduceIte] at hj; exact hj
    · split_ifs with hji
      · exact h j hji
      · exact mem_univ _
  have h_ce2 := hprod A₂ hA₂; rw [h_inter₂, h_prod₂] at h_ce2
  have h_ind_S_int : Integrable (S_past.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS_past_meas
  have h_reduction : ∀ (h : Ω → ℝ), StronglyMeasurable[Ψ₁] h → (∀ ω, |h ω| ≤ 1) →
      ∫ ω in C ∩ S_past, h ω ∂P = ∫ ω in C, h ω * W ω ∂P := by
    intro h hh_meas hh_bdd
    have h_stepA : ∫ ω in C ∩ S_past, h ω ∂P =
        ∫ ω in C, h ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [← integral_indicator ((hΦ₁ C hC).inter hS_past_meas), ← integral_indicator (hΦ₁ C hC)]
      congr 1; ext ω; by_cases hωC : ω ∈ C <;> by_cases hωS : ω ∈ S_past <;> simp [hωC, hωS]
    have h_hmul_int : Integrable (fun ω ↦ h ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      h_ind_S_int.bdd_mul (hh_meas.mono hΨ₁).aestronglyMeasurable (Eventually.of_forall hh_bdd)
    have h_ce_h : P[fun ω ↦ h ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω | Ψ₁] =ᵐ[P]
        fun ω ↦ h ω * W ω := by
      have h_pull : P[fun ω ↦ h ω * S_past.indicator (fun _ ↦ (1 : ℝ)) ω | Ψ₁] =ᵐ[P]
          h * P[S_past.indicator (fun _ ↦ (1 : ℝ)) | Ψ₁] :=
        condExp_mul_of_stronglyMeasurable_left hh_meas h_hmul_int h_ind_S_int
      filter_upwards [h_pull, h_ce2] with ω hp hw
      dsimp only [Ψ₁, S_past] at hp
      simp only [Pi.mul_apply] at hp; rw [hp, hw]
    rw [h_stepA,
      ← setIntegral_condExp hΨ₁ h_hmul_int (prefixSigma_le_tupleSigma μ i.castSucc C hC)]
    exact setIntegral_congr_ae (hΦ₁ C hC) (h_ce_h.mono fun _ hω _ ↦ hω)
  have hg_bdd : ∀ ω, |g ω| ≤ 1 := fun ω ↦ by
    have hm := probMeasure_real_mem_Icc (ν ω) B
    rw [abs_of_nonneg hm.1]; exact hm.2
  have hf_bdd : ∀ ω, |f ω| ≤ 1 := fun ω ↦ by
    have hm := probMeasure_real_mem_Icc (μ i.succ ω) B
    rw [abs_of_nonneg hm.1]; exact hm.2
  rw [h_reduction g (hg_Φ₁.mono (prefixSigma_le_tupleSigma μ i.castSucc)) hg_bdd,
    h_reduction f hf_Ψ₁ hf_bdd]
  have hW_bdd : ∀ ω, |W ω| ≤ 1 := fun ω ↦ by
    have h_nonneg : 0 ≤ W ω := Finset.prod_nonneg fun j _ ↦ (probMeasure_real_mem_Icc _ _).1
    rw [abs_of_nonneg h_nonneg]
    exact Finset.prod_le_one₀ (fun j _ ↦ (probMeasure_real_mem_Icc _ _).1)
      (fun j _ ↦ (probMeasure_real_mem_Icc _ _).2)
  have hfW_int : Integrable (fun ω ↦ f ω * W ω) P :=
    hf_int.mul_bdd (hW_Φ₁.mono hΦ₁).aestronglyMeasurable (Eventually.of_forall hW_bdd)
  have h_ce_fW : P[fun ω ↦ f ω * W ω | Φ₁] =ᵐ[P] fun ω ↦ g ω * W ω := by
    have h_pull : P[fun ω ↦ f ω * W ω | Φ₁] =ᵐ[P] P[f | Φ₁] * W :=
      condExp_mul_of_stronglyMeasurable_right hW_Φ₁ hfW_int hf_int
    filter_upwards [h_pull, h_ce_Φ₁] with ω hp hgω
    simp only [Pi.mul_apply] at hp; rw [hp, ← hgω]
  rw [← setIntegral_condExp hΦ₁ hfW_int hC]
  exact setIntegral_congr_ae (hΦ₁ C hC) (h_ce_fW.mono fun _ hω _ ↦ hω.symm)

private lemma tupleSigma_snoc_dirac {Ω S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n : ℕ} (μ : Fin (n + 1) → Ω → ProbabilityMeasure S) (Y : Ω → S) :
    tupleSigma (Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ
      (fun ω ↦ diracProbMeasure (Y ω))) =
      tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance := by
  let d : Ω → ProbabilityMeasure S := fun ω ↦ diracProbMeasure (Y ω)
  have hd_comap : MeasurableSpace.comap d inferInstance =
      MeasurableSpace.comap Y inferInstance := by
    refine le_antisymm ?_ ?_
    · exact (measurable_diracProbMeasure.comp (Measurable.of_comap_le le_rfl)).comap_le
    · refine Measurable.comap_le ?_
      let emb : S → ℝ := MeasureTheory.embeddingReal S
      have hemb : MeasurableEmbedding emb := MeasureTheory.measurableEmbedding_embeddingReal S
      refine hemb.measurable_comp_iff.mp ?_
      refine measurable_of_Iic fun r ↦ ?_
      let B : Set S := emb ⁻¹' Iic r
      have hB : MeasurableSet B := hemb.measurable measurableSet_Iic
      have h_pre : (emb ∘ Y) ⁻¹' Iic r = {ω | (d ω : Measure S).real B = 1} := by
        ext ω
        simp only [Function.comp_apply, mem_preimage, mem_Iic, Set.mem_ofPred_eq, d,
          diracProbMeasure_real_apply _ hB]
        by_cases hω : Y ω ∈ B <;> simp [B] at hω <;> simp [B, hω]
      rw [h_pre]
      have hm : Measurable[MeasurableSpace.comap d inferInstance]
          (fun ω ↦ (d ω : Measure S).real B) :=
        @measurable_real_apply_of_measurable Ω S (MeasurableSpace.comap d inferInstance) _ d
          (Measurable.of_comap_le le_rfl) B hB
      exact hm (measurableSet_singleton (1 : ℝ))
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last, hd_comap]; exact le_sup_right
    · intro k; rw [Fin.snoc_castSucc]; exact (le_tupleSigma μ k).trans le_sup_left
  · refine sup_le ?_ ?_
    · refine iSup_le fun k ↦ ?_
      have h_eq : MeasurableSpace.comap (μ k) inferInstance =
          MeasurableSpace.comap (Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ d
            k.castSucc) inferInstance := by rw [Fin.snoc_castSucc]
      rw [h_eq]; exact le_tupleSigma _ k.castSucc
    · rw [← hd_comap]
      have h_eq : MeasurableSpace.comap d inferInstance =
          MeasurableSpace.comap (Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ d
            (Fin.last (n + 1))) inferInstance := by rw [Fin.snoc_last]
      rw [h_eq]; exact le_tupleSigma _ (Fin.last (n + 1))

/-- Appending a terminal observation `Y` with Dirac forecast `δ_Y` extends a conditional product
distribution `(X_0, ..., X_{n-1}) | (μ_0, ..., μ_n, Y) ~ μ_1 ⊗ ... ⊗ μ_n` to
`(X_0, ..., X_{n-1}, Y) | (μ_0, ..., μ_n, δ_Y) ~ μ_1 ⊗ ... ⊗ μ_n ⊗ δ_Y`
(Section 4, Eqs. 414 & 447). -/
theorem isProductCondLaw_snoc_dirac {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] {n : ℕ}
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    {Y : Ω → S} (hY : Measurable[mΩ] Y)
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hprod : IsProductCondLaw X (tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance) P
      (fun j ↦ μ j.succ)) :
    IsProductCondLaw
      (Fin.snoc (α := fun _ ↦ Ω → S) X Y)
      (tupleSigma (Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ
        (fun ω ↦ diracProbMeasure (Y ω))))
      P
      (fun j ↦ Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ
        (fun ω ↦ diracProbMeasure (Y ω)) j.succ) := by
  let Ψ : MeasurableSpace Ω := tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance
  have hΨ : Ψ ≤ mΩ := sup_le (tupleSigma_le hμ) hY.comap_le
  rw [tupleSigma_snoc_dirac]
  intro A hA
  let E_init : Set Ω := ⋂ j : Fin n, X j ⁻¹' A j.castSucc
  let E_last : Set Ω := Y ⁻¹' A (Fin.last n)
  have hE_init : MeasurableSet[mΩ] E_init :=
    MeasurableSet.iInter fun j ↦ (hX j) (hA j.castSucc)
  have hE_last_Ψ : MeasurableSet[Ψ] E_last :=
    (le_sup_right : MeasurableSpace.comap Y inferInstance ≤ Ψ) E_last
      ⟨A (Fin.last n), hA (Fin.last n), rfl⟩
  have h_inter : (⋂ j : Fin (n + 1),
      Fin.snoc (α := fun _ ↦ Ω → S) X Y j ⁻¹' A j) = E_init ∩ E_last := by
    ext ω; simp only [mem_iInter, mem_inter_iff, mem_preimage, E_init, E_last]
    refine ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last n)⟩, ?_⟩
    rintro ⟨h1, h2⟩ j
    refine Fin.lastCases (by simpa using h2) (fun k ↦ by simpa using h1 k) j
  have h_prod : (fun ω ↦ ∏ j : Fin (n + 1),
      (Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ
        (fun ω ↦ diracProbMeasure (Y ω)) j.succ ω : Measure S).real (A j)) =
      fun ω ↦ (∏ j : Fin n, (μ j.succ ω : Measure S).real (A j.castSucc)) *
        E_last.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last,
      diracProbMeasure_real_apply (Y ω) (hA (Fin.last n))]
    rfl
  have h_ind_mul : (E_init ∩ E_last).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ E_last.indicator (fun _ ↦ (1 : ℝ)) ω * E_init.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; by_cases h1 : ω ∈ E_init <;> by_cases h2 : ω ∈ E_last <;> simp [h1, h2]
  rw [h_inter, h_prod, h_ind_mul]
  have h_last_meas : StronglyMeasurable[Ψ] (E_last.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE_last_Ψ
  have h_init_int : Integrable (E_init.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE_init
  have h_mul_int : Integrable
      (fun ω ↦ E_last.indicator (fun _ ↦ (1 : ℝ)) ω * E_init.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    h_init_int.bdd_mul (h_last_meas.mono hΨ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ abs_indicator_le_one E_last ω)
  have h_pull : P[fun ω ↦ E_last.indicator (fun _ ↦ (1 : ℝ)) ω *
        E_init.indicator (fun _ ↦ (1 : ℝ)) ω | Ψ] =ᵐ[P]
      E_last.indicator (fun _ ↦ (1 : ℝ)) * P[E_init.indicator (fun _ ↦ (1 : ℝ)) | Ψ] :=
    condExp_mul_of_stronglyMeasurable_left h_last_meas h_mul_int h_init_int
  have h_base := hprod (fun j : Fin n ↦ A j.castSucc) (fun j ↦ hA j.castSucc)
  filter_upwards [h_pull, h_base] with ω hp hb
  dsimp only [Ψ, E_init] at hp
  simp only [Pi.mul_apply] at hp; rw [hp, hb, mul_comm]

end ProductCondLaw

/-! ### Section 2: Martingale / Rolling Auto-Calibration Equivalence (Proposition 4.2) -/

section SyntheticObservations

/-- **Proposition 4.2 (`\label{synthetic_observations}`, lines 313–366)**:
Let `μ_0, ..., μ_n` be random probability measures on a standard Borel space `S` and let
`X_0, ..., X_{n-1}` be synthetic observations with
`ℒ((X_0, ..., X_{n-1}) | μ_0, ..., μ_n) = μ_1 ⊗ ... ⊗ μ_n`.
Then `(μ_0, ..., μ_n)` is a measure-valued martingale if and only if `(μ_0, ..., μ_{n-1})` is
auto-calibrated as a rolling-event probability forecast sequence for `(X_0, ..., X_{n-1})`. -/
theorem synthetic_observations_iff {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {n : ℕ}
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hprod : IsProductCondLaw X (tupleSigma μ) P (fun j ↦ μ j.succ)) :
    IsMeasureMartingale P μ ↔ IsRollingAutoCalibrated X P (fun i : Fin n ↦ μ i.castSucc) := by
  let μ_cast : Fin n → Ω → ProbabilityMeasure S := fun i ↦ μ i.castSucc
  have h_step_iff : ∀ i : Fin n,
      IsCondExpectationProbMeasure (μ i.succ) (prefixSigma μ i.castSucc) P (μ i.castSucc) ↔
        IsCondLawVersion (X i) (rollingSigma μ_cast X i) P (μ_cast i) := by
    intro i
    have h_prefix_eq : prefixSigma μ_cast i = prefixSigma μ i.castSucc := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun j hji ↦ le_prefixSigma μ (Fin.castSucc_le_castSucc_iff.mpr hji)
      · refine iSup₂_le fun k hki ↦ ?_
        have hk_lt : k.1 < n := Nat.lt_of_le_of_lt hki i.2
        let j : Fin n := ⟨k.1, hk_lt⟩
        have hk_eq : k = j.castSucc := Fin.ext rfl
        rw [hk_eq]; exact le_prefixSigma μ_cast (Fin.le_def.mpr hki)
    let Ψ_roll : MeasurableSpace Ω := prefixSigma μ i.castSucc ⊔ strictPrefixSigma X i
    let Ψ_full : MeasurableSpace Ω := tupleSigma μ ⊔ strictPrefixSigma X i
    have h_roll_eq : rollingSigma μ_cast X i = Ψ_roll := by
      dsimp only [Ψ_roll]
      unfold rollingSigma
      rw [h_prefix_eq]
    have hΨ_roll_le_full : Ψ_roll ≤ Ψ_full :=
      sup_le_sup (prefixSigma_le_tupleSigma μ i.castSucc) le_rfl
    have hΨ_full : Ψ_full ≤ mΩ := sup_le (tupleSigma_le hμ) (strictPrefixSigma_le hX i)
    have hΨ_roll : Ψ_roll ≤ mΩ := hΨ_roll_le_full.trans hΨ_full
    have hΨ_pref : prefixSigma μ i.castSucc ≤ mΩ := prefixSigma_le hμ i.castSucc
    have h_law_full := isProductCondLaw_condLaw_given_prefix hμ hX hprod i
    have h_ce_roll := isProductCondLaw_condExp_given_prefix hμ hX hprod i
    have h_bridge : ∀ B : Set S, MeasurableSet B →
        P[(X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | Ψ_roll] =ᵐ[P]
          P[fun ω ↦ (μ i.succ ω : Measure S).real B | prefixSigma μ i.castSucc] := by
      intro B hB
      have h1 : P[(X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | Ψ_roll] =ᵐ[P]
          P[P[(X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | Ψ_full] | Ψ_roll] :=
        (condExp_condExp_of_le hΨ_roll_le_full hΨ_full).symm
      have h2 : P[(X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | Ψ_full] =ᵐ[P]
          fun ω ↦ (μ i.succ ω : Measure S).real B :=
        (condLaw_apply_ae_eq_condExp P hΨ_full (hX i) hB).symm.trans
          ((isCondLawVersion_iff.mp h_law_full).2 B hB).symm
      have h3 : P[P[(X i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | Ψ_full] | Ψ_roll] =ᵐ[P]
          P[fun ω ↦ (μ i.succ ω : Measure S).real B | Ψ_roll] := condExp_congr_ae h2
      have h4 : P[fun ω ↦ (μ i.succ ω : Measure S).real B | Ψ_roll] =ᵐ[P]
          fun ω ↦ (condExpProbMeasure (μ i.succ) (prefixSigma μ i.castSucc) P ω :
            Measure S).real B :=
        ((isCondExpectationProbMeasure_iff _ _ _ _).mp h_ce_roll).2 B hB |>.symm
      have h5 : (fun ω ↦ (condExpProbMeasure (μ i.succ) (prefixSigma μ i.castSucc) P ω :
            Measure S).real B) =ᵐ[P]
          P[fun ω ↦ (μ i.succ ω : Measure S).real B | prefixSigma μ i.castSucc] :=
        condExpProbMeasure_apply_ae_eq_condExp P hΨ_pref (hμ i.succ) hB
      exact h1.trans (h3.trans (h4.trans h5))
    rw [h_roll_eq]
    constructor
    · intro h_ce
      refine isCondLawVersion_iff.mpr
        ⟨((isCondExpectationProbMeasure_iff _ _ _ _).mp h_ce).1.mono le_sup_left le_rfl,
          fun B hB ↦ ?_⟩
      exact (((isCondExpectationProbMeasure_iff _ _ _ _).mp h_ce).2 B hB).trans
        ((h_bridge B hB).symm.trans (condLaw_apply_ae_eq_condExp P hΨ_roll (hX i) hB).symm)
    · intro h_ver
      refine (isCondExpectationProbMeasure_iff _ _ _ _).mpr
        ⟨measurable_at_prefixSigma μ le_rfl, fun B hB ↦ ?_⟩
      exact ((isCondLawVersion_iff.mp h_ver).2 B hB).trans
        ((condLaw_apply_ae_eq_condExp P hΨ_roll (hX i) hB).trans (h_bridge B hB))
  rw [isMeasureMartingale_iff, isRollingAutoCalibrated_def]
  constructor
  · rintro ⟨_, h_mart⟩ i
    have hi : i.castSucc.1 + 1 < n + 1 := by simp only [Fin.val_castSucc]; omega
    exact (h_step_iff i).mp (h_mart i.castSucc hi)
  · intro h_roll
    refine ⟨hμ, fun j hj ↦ ?_⟩
    have hj_lt : j.1 < n := Nat.lt_of_succ_lt_succ hj
    let i : Fin n := ⟨j.1, hj_lt⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    have h_succ : (⟨j.1 + 1, hj⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
    convert (h_step_iff i).mpr (h_roll i)

end SyntheticObservations

/-! ### Section 3: Inverse-CDF Synthetic Observations (Lemma 4.3) -/

section QuantileSyntheticObs

/-- Clamping map sending `(0, 1)` to itself and outside points to `1 / 2`. -/
noncomputable def clampIoo (t : ℝ) : Ioo (0 : ℝ) 1 :=
  if h : t ∈ Ioo (0 : ℝ) 1 then ⟨t, h⟩
  else ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

/-- Clamping acts as the identity on `(0, 1)`. -/
theorem clampIoo_eq_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (clampIoo t : ℝ) = t := by
  simp [clampIoo, ht]

/-- Measurability of `clampIoo`. -/
theorem measurable_clampIoo : Measurable clampIoo :=
  Measurable.dite (s := Ioo (0 : ℝ) 1)
    (f := fun t : Ioo (0 : ℝ) 1 ↦ t)
    (g := fun _ ↦ (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : Ioo (0 : ℝ) 1))
    measurable_id measurable_const measurableSet_Ioo

/-- Joint measurability of `(F, u) ↦ F⁻¹(clampIoo u)`. -/
theorem measurable_quantileCdf_clamped :
    Measurable (fun p : CdfFun × ℝ ↦ quantileCdf p.1 (clampIoo p.2).1) :=
  measurable_quantileCdf.comp (measurable_fst.prodMk (measurable_clampIoo.comp measurable_snd))

/-- Clamped inverse-CDF synthetic observations `(F₁⁻¹(U₀), ..., Fₙ⁻¹(U_{n-1}))`. -/
noncomputable def clampedSynObs {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (U : Fin n → Ω → ℝ) : Fin n → Ω → ℝ :=
  fun j ω ↦ quantileCdf (F j.succ ω) (clampIoo (U j ω)).1

/-- Unapplied unfolding characterization of `clampedSynObs`. -/
theorem clampedSynObs_def {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (U : Fin n → Ω → ℝ) :
    clampedSynObs F U = fun j ω ↦ quantileCdf (F j.succ ω) (clampIoo (U j ω)).1 := by
  unfold clampedSynObs
  rfl

/-- Coordinate function equality for `clampedSynObs`. -/
theorem clampedSynObs_coord {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (U : Fin n → Ω → ℝ) (j : Fin n) :
    clampedSynObs F U j = fun ω ↦ quantileCdf (F j.succ ω) (clampIoo (U j ω)).1 := by
  unfold clampedSynObs
  rfl

/-- Pointwise evaluation of `clampedSynObs`. -/
@[simp] theorem clampedSynObs_apply {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (U : Fin n → Ω → ℝ) (j : Fin n) (ω : Ω) :
    clampedSynObs F U j ω = quantileCdf (F j.succ ω) (clampIoo (U j ω)).1 := by
  unfold clampedSynObs
  rfl

/-- Measurability of each coordinate of `clampedSynObs`. -/
theorem measurable_clampedSynObs {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU : ∀ j, Measurable[mΩ] (U j)) (j : Fin n) :
    Measurable[mΩ] (clampedSynObs F U j) :=
  measurable_quantileCdf_clamped.comp ((hF j.succ).prodMk (hU j))

/-- A uniform `𝒰([0, 1])` random variable lies in `(0, 1)` almost surely. -/
theorem ae_mem_Ioo_of_hasLaw_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable[mΩ] U)
    (hLaw : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
  have h_ioc : P (U ⁻¹' Ioc (0 : ℝ) 1) = 1 := by
    rw [← Measure.map_apply (mα := mΩ) hU measurableSet_Ioc, hLaw.map_eq,
      Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]
  have h_one : P (U ⁻¹' {1}) = 0 := by
    rw [← Measure.map_apply (mα := mΩ) hU (measurableSet_singleton 1), hLaw.map_eq,
      Measure.restrict_apply (measurableSet_singleton 1)]
    have h_inter : ({1} : Set ℝ) ∩ Ioc 0 1 = {1} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr ⟨zero_lt_one, le_rfl⟩)
    rw [h_inter, Real.volume_singleton]
  have h_ae1 : ∀ᵐ ω ∂P, U ω ∈ Ioc (0 : ℝ) 1 := by
    have h_not : {a | U a ∉ Ioc 0 1} = (U ⁻¹' Ioc (0 : ℝ) 1)ᶜ := rfl
    rw [ae_iff, h_not, prob_compl_eq_zero_iff (hU measurableSet_Ioc)]
    exact h_ioc
  have h_ae_ne1 : ∀ᵐ ω ∂P, U ω ≠ 1 := by
    rw [ae_iff]; simpa [preimage, mem_singleton_iff] using h_one
  filter_upwards [h_ae1, h_ae_ne1] with ω h1 hne1
  exact ⟨h1.1, lt_of_le_of_ne h1.2 hne1⟩

private lemma measure_map_pi_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {m : ℕ} {U : Fin m → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P) :
    @Measure.map Ω (Fin m → ℝ) mΩ inferInstance (fun ω j ↦ U j ω) P =
      Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := by
  have hU_pi : Measurable[mΩ] (fun ω j ↦ U j ω) := measurable_pi_iff.mpr hU_meas
  have h_fin : ∀ _ : Fin m,
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (mα := mΩ) hU_pi (MeasurableSet.univ_pi hs)]
  have h_pre : (fun ω j ↦ U j ω) ⁻¹' (Set.univ.pi s) = ⋂ j ∈ (Finset.univ : Finset (Fin m)),
      U j ⁻¹' s j := by ext ω; simp [Set.mem_pi]
  rw [h_pre, ((ProbabilityTheory.iIndepFun_iff (fun _ ↦ inferInstance) U) P).mp hU_indep
    Finset.univ (fun j _ ↦ ⟨s j, hs j, rfl⟩)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.map_apply (mα := mΩ) (hU_meas j) (hs j), (hU_law j).map_eq]

/-- Clamped version of Lemma 4.3 for `F_j⁻¹(clampIoo (U_j))`. -/
theorem quantile_clamped_product_condLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {m : ℕ}
    {F : Fin m → Ω → CdfFun} (hF : ∀ j, Measurable[mΩ] (F j))
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {U : Fin m → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    (hU_indep_FΨ : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma F ⊔ Ψ) P) :
    IsProductCondLaw (fun j ω ↦ quantileCdf (F j ω) (clampIoo (U j ω)).1)
      (tupleSigma F ⊔ Ψ) P (fun j ω ↦ phiCdf.symm (F j ω)) := by
  classical
  let Φ : MeasurableSpace Ω := tupleSigma F ⊔ Ψ
  have hΦ : Φ ≤ mΩ := sup_le (tupleSigma_le hF) hΨ
  let X : Fin m → Ω → ℝ := fun j ω ↦ quantileCdf (F j ω) (clampIoo (U j ω)).1
  have hX : ∀ j, Measurable[mΩ] (X j) := fun j ↦
    measurable_quantileCdf_clamped.comp ((hF j).prodMk (hU_meas j))
  let ν : Fin m → Ω → ProbabilityMeasure ℝ := fun j ω ↦ phiCdf.symm (F j ω)
  have hν_Φ : ∀ j, Measurable[Φ] (ν j) := fun j ↦
    phiCdf.symm.measurable.comp ((measurable_at_tupleSigma F j).mono le_sup_left le_rfl)
  have hU_Ioo : ∀ᵐ ω ∂P, ∀ j : Fin m, U j ω ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ ae_mem_Ioo_of_hasLaw_uniform (hU_meas j) (hU_law j)
  have h_fin_unif : ∀ _ : Fin m,
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have h_Iic : ∀ y : Fin m → ℝ,
      P[(⋂ j, X j ⁻¹' Iic (y j)).indicator (fun _ ↦ (1 : ℝ)) | Φ] =ᵐ[P]
        fun ω ↦ ∏ j, (ν j ω : Measure ℝ).real (Iic (y j)) := by
    intro y
    let U_vec : Ω → (Fin m → ℝ) := fun ω j ↦ U j ω
    have hU_vec_meas : Measurable[mΩ] U_vec :=
      (@measurable_pi_iff Ω (Fin m) (fun _ ↦ ℝ) mΩ _ U_vec).mpr hU_meas
    have hU_vec_comap : MeasurableSpace.comap U_vec inferInstance ≤ tupleSigma U :=
      Measurable.comap_le
        ((@measurable_pi_iff Ω (Fin m) (fun _ ↦ ℝ) (tupleSigma U) _ U_vec).mpr fun j ↦
          measurable_at_tupleSigma U j)
    have hU_vec_indep : ProbabilityTheory.Indep
        (MeasurableSpace.comap U_vec inferInstance) Φ P := by
      rw [ProbabilityTheory.Indep_iff] at hU_indep_FΨ ⊢
      intro A B hA hB; exact hU_indep_FΨ A B (hU_vec_comap A hA) hB
    let F_vec : Ω → (Fin m → CdfFun) := fun ω j ↦ F j ω
    have hF_vec_Φ : Measurable[Φ] F_vec :=
      (@measurable_pi_iff Ω (Fin m) (fun _ ↦ CdfFun) Φ _ F_vec).mpr fun j ↦
        (measurable_at_tupleSigma F j).mono le_sup_left le_rfl
    let R_box : (Fin m → CdfFun) → Set (Fin m → ℝ) := fun f ↦ Set.univ.pi fun j ↦ Iic (f j (y j))
    let S_box : Set ((Fin m → CdfFun) × (Fin m → ℝ)) := {p | p.2 ∈ R_box p.1}
    have hS_box : MeasurableSet S_box := by
      have h_eq : S_box = ⋂ j : Fin m,
          {p : (Fin m → CdfFun) × (Fin m → ℝ) | p.2 j ≤ p.1 j (y j)} := by
        ext p; simp only [S_box, R_box, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Iic,
          forall_true_left, mem_iInter]
      rw [h_eq]
      refine MeasurableSet.iInter fun j ↦ measurableSet_le ?_ ?_
      · exact (measurable_pi_apply j).comp measurable_snd
      · exact (measurable_eval_cdfFun (y j)).comp ((measurable_pi_apply j).comp measurable_fst)
    let f_box : (Fin m → CdfFun) × (Fin m → ℝ) → ℝ := S_box.indicator (fun _ ↦ (1 : ℝ))
    have hf_box : Measurable f_box := measurable_const.indicator hS_box
    have hf_bdd : ∃ C : ℝ, ∀ p, |f_box p| ≤ C := ⟨1, fun p ↦ abs_indicator_le_one S_box p⟩
    have h_indep_ce := condExp_comp_of_indep hΦ hF_vec_Φ hU_vec_meas hU_vec_indep hf_box hf_bdd
    rw [measure_map_pi_uniform hU_meas hU_law hU_indep] at h_indep_ce
    have h_ae_ind : (⋂ j, X j ⁻¹' Iic (y j)).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        fun ω ↦ f_box (F_vec ω, U_vec ω) := by
      filter_upwards [hU_Ioo] with ω hω
      have h_iff : ω ∈ ⋂ j, X j ⁻¹' Iic (y j) ↔ (F_vec ω, U_vec ω) ∈ S_box := by
        simp only [mem_iInter, mem_preimage, mem_Iic, S_box, R_box, Set.mem_ofPred_eq,
          Set.mem_pi, mem_univ, forall_true_left, X, F_vec, U_vec]
        refine forall_congr' fun j ↦ ?_
        rw [clampIoo_eq_of_mem (hω j)]
        exact quantileCdf_le_iff (F j ω) (hω j) (y j)
      by_cases hmem : ω ∈ ⋂ j, X j ⁻¹' Iic (y j)
      · have hmem' : (F_vec ω, U_vec ω) ∈ S_box := h_iff.mp hmem; simp [f_box, hmem, hmem']
      · have hmem' : (F_vec ω, U_vec ω) ∉ S_box := fun h ↦ hmem (h_iff.mpr h)
        simp [f_box, hmem, hmem']
    have h_ce_congr : P[(⋂ j, X j ⁻¹' Iic (y j)).indicator (fun _ ↦ (1 : ℝ)) | Φ] =ᵐ[P]
        P[fun ω ↦ f_box (F_vec ω, U_vec ω) | Φ] := condExp_congr_ae h_ae_ind
    filter_upwards [h_ce_congr, h_indep_ce] with ω h1 h2
    rw [h1, h2]
    have h_slice : (fun u : Fin m → ℝ ↦ f_box (F_vec ω, u)) =
        (R_box (F_vec ω)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      by_cases hu : u ∈ R_box (F_vec ω)
      · have hu' : (F_vec ω, u) ∈ S_box := hu; simp [f_box, hu, hu']
      · have hu' : (F_vec ω, u) ∉ S_box := hu; simp [f_box, hu, hu']
    have hR_meas : MeasurableSet (R_box (F_vec ω)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    rw [h_slice, integral_indicator hR_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.pi_pi]
    simp only [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [phiCdf_symm_measure_Iic, Measure.restrict_apply measurableSet_Iic]
    have h_inter_Ioc : Iic (F j ω (y j)) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (F j ω (y j)) := by
      ext z; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hz1, hz0, _⟩ ↦ ⟨hz0, hz1⟩,
        fun ⟨hz0, hz1⟩ ↦ ⟨hz1, hz0, hz1.trans ((F j ω).le_one (y j))⟩⟩
    rw [h_inter_Ioc, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ((F j ω).nonneg (y j))]
  intro A hA
  let gA : Ω → ℝ := fun ω ↦ ∏ j, (ν j ω : Measure ℝ).real (A j)
  have hgA_meas : StronglyMeasurable[Φ] gA :=
    (measurable_prod_probMeasure_real hν_Φ hA).stronglyMeasurable
  have hgA_int : Integrable gA P := integrable_prod_probMeasure_real hΦ hν_Φ hA P
  have hfA_int : Integrable ((⋂ j, X j ⁻¹' A j).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (MeasurableSet.iInter fun j ↦ (hX j) (hA j))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΦ hfA_int
    (fun _ _ _ ↦ hgA_int.integrableOn) (fun B hB _ ↦ ?_) hgA_meas.aestronglyMeasurable).symm
  have hBmΩ : MeasurableSet[mΩ] B := hΦ B hB
  suffices h_ind : ∀ (k : ℕ) (hk : k ≤ m) (A' : Fin m → Set ℝ),
      (∀ j, MeasurableSet (A' j)) →
      (∀ j : Fin m, k ≤ j.1 → ∃ y : ℝ, A' j = Iic y) →
      ∫ ω in B, (∏ j, (ν j ω : Measure ℝ).real (A' j)) ∂P =
        ∫ ω in B, (⋂ j, X j ⁻¹' A' j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P from
    h_ind m le_rfl A hA (fun j hj ↦ absurd j.2 (not_lt_of_ge hj))
  intro k
  induction k with
  | zero =>
    intro _ A' _ h_all_Iic
    let y : Fin m → ℝ := fun j ↦ (h_all_Iic j (Nat.zero_le j.1)).choose
    have hA'_eq : A' = fun j ↦ Iic (y j) := funext fun j ↦
      (h_all_Iic j (Nat.zero_le j.1)).choose_spec
    rw [hA'_eq]
    have h_int_Iic : Integrable ((⋂ j, X j ⁻¹' Iic (y j)).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (MeasurableSet.iInter fun j ↦ (hX j) measurableSet_Iic)
    rw [← setIntegral_condExp hΦ h_int_Iic hB]
    refine setIntegral_congr_ae hBmΩ ?_
    filter_upwards [h_Iic y] with ω hω _
    exact hω.symm
  | succ k ih =>
    intro hk A' hA' h_tail
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let j₀ : Fin m := ⟨k, hk_lt⟩
    let S₀ : Set Ω := B ∩ ⋂ (j : Fin m) (_ : j ≠ j₀), X j ⁻¹' A' j
    have hS₀ : MeasurableSet[mΩ] S₀ :=
      hBmΩ.inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hX j) (hA' j))
    let μ₁ : Measure ℝ := @Measure.map Ω ℝ mΩ inferInstance (X j₀) (P.restrict S₀)
    have hμ₁ : IsFiniteMeasure μ₁ :=
      ⟨by
        dsimp only [μ₁]
        rw [Measure.map_apply (mα := mΩ) (hX j₀) MeasurableSet.univ, preimage_univ]
        exact measure_lt_top _ _⟩
    let w : Ω → ℝ≥0∞ := fun ω ↦ B.indicator (fun _ ↦ ∏ j ∈ Finset.univ.erase j₀,
      (ν j ω : Measure ℝ) (A' j)) ω
    have hw_meas : Measurable[mΩ] w := by
      refine Measurable.indicator ?_ hBmΩ
      refine Finset.measurable_prod (Finset.univ.erase j₀) fun j _ ↦ ?_
      exact (Measure.measurable_coe (hA' j)).comp
        (measurable_subtype_coe.comp ((hν_Φ j).mono hΦ le_rfl))
    let μ₂ : Measure ℝ := Measure.ofMeasurable
      (fun E _ ↦ ∫⁻ ω, w ω * (ν j₀ ω : Measure ℝ) E ∂P)
      (by simp)
      (fun f hf h_disj ↦ by
        have h_term : ∀ n : ℕ, Measurable[mΩ] (fun ω ↦ w ω * (ν j₀ ω : Measure ℝ) (f n)) :=
          fun n ↦ hw_meas.mul ((Measure.measurable_coe (hf n)).comp
            (measurable_subtype_coe.comp ((hν_Φ j₀).mono hΦ le_rfl)))
        have h_pt : (fun ω ↦ w ω * (ν j₀ ω : Measure ℝ) (⋃ n, f n)) =
            fun ω ↦ ∑' n, w ω * (ν j₀ ω : Measure ℝ) (f n) := by
          ext ω; rw [measure_iUnion h_disj hf, ENNReal.tsum_mul_left]
        rw [h_pt, lintegral_tsum (fun n ↦ (h_term n).aemeasurable)])
    have hμ₂_apply : ∀ {E : Set ℝ}, MeasurableSet E →
        μ₂ E = ∫⁻ ω, w ω * (ν j₀ ω : Measure ℝ) E ∂P := fun hE ↦
      Measure.ofMeasurable_apply _ hE
    have hμ₂ : IsFiniteMeasure μ₂ :=
      ⟨by
        rw [hμ₂_apply MeasurableSet.univ]
        have h_le : ∫⁻ ω, w ω * (ν j₀ ω : Measure ℝ) univ ∂P ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [measure_univ, mul_one]
          by_cases hω : ω ∈ B
          · simp only [w, Set.indicator_of_mem hω]
            exact Finset.prod_le_one fun j _ ↦ prob_le_one
          · simp [w, hω]
        exact h_le.trans_lt (by simp)⟩
    have h_eval_eq : ∀ E : Set ℝ, MeasurableSet E →
        (μ₁ E).toReal = ∫ ω in B,
          (⋂ j, X j ⁻¹' Function.update A' j₀ E j).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ∧
        (μ₂ E).toReal = ∫ ω in B,
          (∏ j, (ν j ω : Measure ℝ).real (Function.update A' j₀ E j)) ∂P := by
      intro E hE
      have h_upd_meas : ∀ j, MeasurableSet (Function.update A' j₀ E j) := fun j ↦ by
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simp [hE]
        · simp [hjj₀, hA' j]
      constructor
      · dsimp only [μ₁]
        rw [Measure.map_apply (mα := mΩ) (hX j₀) hE, Measure.restrict_apply ((hX j₀) hE)]
        have h_set_eq : (X j₀ ⁻¹' E) ∩ S₀ =
            B ∩ ⋂ j, X j ⁻¹' Function.update A' j₀ E j := by
          ext ω; simp only [S₀, mem_inter_iff, mem_preimage, mem_iInter, Function.update_apply]
          refine ⟨fun ⟨hEω, hBω, h_rest⟩ ↦ ⟨hBω, fun j ↦ ?_⟩,
            fun ⟨hBω, h_all⟩ ↦ ⟨by simpa using h_all j₀, hBω, fun j hjj₀ ↦ ?_⟩⟩
          · split_ifs with hjj₀
            · subst hjj₀; exact hEω
            · exact h_rest j hjj₀
          · have hj := h_all j; simp only [hjj₀, ↓reduceIte] at hj; exact hj
        rw [h_set_eq, setIntegral_indicator (MeasurableSet.iInter fun j ↦ (hX j) (h_upd_meas j)),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      · rw [hμ₂_apply hE]
        have h_prod_enn : (fun ω ↦ w ω * (ν j₀ ω : Measure ℝ) E) =
            fun ω ↦ ENNReal.ofReal (B.indicator
              (fun ω ↦ ∏ j, (ν j ω : Measure ℝ).real (Function.update A' j₀ E j)) ω) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp only [w, Set.indicator_of_mem hω]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
              ENNReal.ofReal_mul (probMeasure_real_mem_Icc _ _).1,
              ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (probMeasure_real_mem_Icc _ _).1)]
            simp only [Function.update_self, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp only [Function.update_of_ne hjj₀]
          · simp [w, hω]
        rw [h_prod_enn, ← ofReal_integral_eq_lintegral_ofReal, ENNReal.toReal_ofReal,
          integral_indicator hBmΩ]
        · exact integral_nonneg fun ω ↦ by
            by_cases hω : ω ∈ B
            · simp only [Set.indicator_of_mem hω]
              exact Finset.prod_nonneg fun _ _ ↦ (probMeasure_real_mem_Icc _ _).1
            · simp [hω]
        · exact (integrable_prod_probMeasure_real hΦ hν_Φ h_upd_meas P).indicator hBmΩ
        · exact Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ B
            · simp only [Set.indicator_of_mem hω]
              exact Finset.prod_nonneg fun _ _ ↦ (probMeasure_real_mem_Icc _ _).1
            · simp [hω]
    have h_meas_eq : μ₁ = μ₂ := by
      refine Measure.ext_of_Iic μ₁ μ₂ fun y ↦ ?_
      have h_upd_meas : ∀ j, MeasurableSet (Function.update A' j₀ (Iic y) j) := fun j ↦ by
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simp
        · simp [hjj₀, hA' j]
      have h_upd_tail : ∀ j : Fin m, k ≤ j.1 →
          ∃ z : ℝ, Function.update A' j₀ (Iic y) j = Iic z := by
        intro j hkj
        rcases eq_or_lt_of_le hkj with h_eq | h_gt
        · have hjj₀ : j = j₀ := Fin.ext h_eq.symm
          subst hjj₀; exact ⟨y, by simp⟩
        · have hjj₀ : j ≠ j₀ := fun h ↦ by subst h; exact lt_irrefl _ h_gt
          rw [Function.update_of_ne hjj₀]; exact h_tail j (Nat.succ_le_of_lt h_gt)
      obtain ⟨h1, h2⟩ := h_eval_eq (Iic y) measurableSet_Iic
      have h_ih := ih (Nat.le_of_succ_le hk) (Function.update A' j₀ (Iic y)) h_upd_meas h_upd_tail
      have h_toReal : (μ₁ (Iic y)).toReal = (μ₂ (Iic y)).toReal := by rw [h1, h2, h_ih]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_toReal
    obtain ⟨h1, h2⟩ := h_eval_eq (A' j₀) (hA' j₀)
    have h_upd_self : Function.update A' j₀ (A' j₀) = A' := Function.update_eq_self j₀ A'
    rw [h_upd_self] at h1 h2; rw [← h2, ← h_meas_eq, h1]

/-- **Lemma 4.3 (`\label{F_inv_U}`, lines 383–389 & Appendix lines 979–1000)**:
Let `F_0, ..., F_{m-1}` be random distribution functions, `Ψ ≤ mΩ` a sub-`σ`-algebra, and
`U_0, ..., U_{m-1}` i.i.d. `𝒰([0, 1])` random variables independent of `σ(F_0, ..., F_{m-1}, Ψ)`.
Then `(F_0⁻¹(U_0), ..., F_{m-1}⁻¹(U_{m-1}))` has regular conditional distribution
`ϕ⁻¹(F_0) ⊗ ... ⊗ ϕ⁻¹(F_{m-1})` given `σ(F_0, ..., F_{m-1}, Ψ)`. -/
theorem quantile_uniform_product_condLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {m : ℕ}
    {F : Fin m → Ω → CdfFun} (hF : ∀ j, Measurable[mΩ] (F j))
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {U : Fin m → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    (hU_indep_FΨ : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma F ⊔ Ψ) P) :
    IsProductCondLaw (fun j ω ↦ quantileCdf (F j ω) (U j ω)) (tupleSigma F ⊔ Ψ) P
      (fun j ω ↦ phiCdf.symm (F j ω)) := by
  have h_clamped := quantile_clamped_product_condLaw hF hΨ hU_meas hU_law hU_indep hU_indep_FΨ
  have hU_Ioo : ∀ᵐ ω ∂P, ∀ j : Fin m, U j ω ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ ae_mem_Ioo_of_hasLaw_uniform (hU_meas j) (hU_law j)
  intro A hA
  have h_ae_ind : (⋂ j, (fun ω ↦ quantileCdf (F j ω) (U j ω)) ⁻¹' A j).indicator
      (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      (⋂ j, (fun ω ↦ quantileCdf (F j ω) (clampIoo (U j ω)).1) ⁻¹' A j).indicator
        (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hU_Ioo] with ω hω
    have h_eq : (∀ j, quantileCdf (F j ω) (U j ω) ∈ A j) ↔
        ∀ j, quantileCdf (F j ω) (clampIoo (U j ω)).1 ∈ A j :=
      forall_congr' fun j ↦ by rw [clampIoo_eq_of_mem (hω j)]
    by_cases hmem : ∀ j, quantileCdf (F j ω) (U j ω) ∈ A j
    · have hmem' := h_eq.mp hmem
      simp [mem_iInter, hmem, hmem']
    · have hmem' : ¬ ∀ j, quantileCdf (F j ω) (clampIoo (U j ω)).1 ∈ A j :=
        fun h ↦ hmem (h_eq.mpr h)
      simp [mem_iInter, hmem, hmem']
  exact (condExp_congr_ae h_ae_ind).trans (h_clamped A hA)

end QuantileSyntheticObs

end Papers.arxiv_2606_31621
