module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import PaperLib.Probability.Concentration.KearnsSaul
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Tilted
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Core Definitions for Distribution-Dependent Improvements of McDiarmid's Inequality

Shared canonical definitions and API lemmas for `Papers/arxiv-2610.17736`:

1. `martonCostSq`: Marton's transportation cost $\mathcal{M}^2(\nu, \mu)$ defined as an infimum
   over `TauCeti.IsCoupling`.
2. `coordTransportConst` and `totalTransportConst`: coordinatewise and total Rényi/KL
   transportation constants $\kappa_{\alpha, i}$ and $C_\alpha = \sum_i \kappa_{\alpha, i}$.
3. `logMeanWeight`: the logarithmic-mean weight $\psi(r) = (1 - 2r) / \log((1 - r) / r)$
   (equal to `4 * ProbabilityTheory.kearnsSaulConst r` on `[0, 1]`), with full symmetry,
   boundedness, and strictness API.
4. `gilardoniSet` and `gilardoniWeight`: the Radon–Nikodym event $A_\star = \{d\nu/d\mu \ge 1\}$
   and the distribution-dependent weight $\Gamma_\alpha(\nu, \mu)$.
5. `renyiCorrection`: the exponential-tilt divergence gap
   $E_\alpha(\lambda) = D(\nu_\lambda \Vert \mu) - D_\alpha(\nu_\lambda \Vert \mu)$.

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`):
  - `eq:marton-cost`: `martonCostSq`.
  - `eq:kappa`: `coordTransportConst`, `totalTransportConst`.
  - Section 4.1 (`psi`): `logMeanWeight`.
  - `eq:refined-gilardoni`: `gilardoniSet`, `gilardoniWeight`.
  - `eq:correction-divergence`: `renyiCorrection`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

/-! ### 1. Marton's transportation cost -/

section MartonCost

/-- **Marton's squared transportation cost** $\mathcal{M}^2(\nu, \mu)$ between measures on a
finite product space `∀ i, X i`, defined as the infimum of $\sum_i \gamma(X_i \neq Y_i)^2$ over
all couplings $\gamma \in \Pi(\mu, \nu)$ (`TauCeti.IsCoupling γ μ ν`). -/
noncomputable def martonCostSq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i)) : ℝ :=
  sInf ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
    ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) '' {γ | TauCeti.IsCoupling γ μ ν})

/-- Definitional unfolding of `martonCostSq`. -/
theorem martonCostSq_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i)) :
    martonCostSq ν μ = sInf ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
      ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) '' {γ | TauCeti.IsCoupling γ μ ν}) := by rfl

private lemma martonCostSq_bddBelow {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i)) :
    BddBelow ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
      ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) '' {γ | TauCeti.IsCoupling γ μ ν}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `martonCostSq ν μ`. -/
theorem martonCostSq_nonneg {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i)) :
    0 ≤ martonCostSq ν μ := by
  rw [martonCostSq_def]
  exact Real.sInf_nonneg fun x hx ↦ by
    obtain ⟨γ, _, rfl⟩ := hx
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Upper bound on `martonCostSq ν μ` from any explicit coupling `γ` of `μ` and `ν`. -/
theorem martonCostSq_le_of_isCoupling {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {ν μ : Measure (∀ i, X i)}
    {γ : Measure ((∀ i, X i) × (∀ i, X i))} (hγ : TauCeti.IsCoupling γ μ ν) :
    martonCostSq ν μ ≤ ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2 := by
  rw [martonCostSq_def]
  exact csInf_le (martonCostSq_bddBelow ν μ) ⟨γ, hγ, rfl⟩

/-- Lower bound on `martonCostSq ν μ` for probability measures from a uniform bound over all
couplings `γ` of `μ` and `ν`. -/
theorem le_martonCostSq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {ν μ : Measure (∀ i, X i)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ}
    (hr : ∀ γ : Measure ((∀ i, X i) × (∀ i, X i)), TauCeti.IsCoupling γ μ ν →
      r ≤ ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) :
    r ≤ martonCostSq ν μ := by
  rw [martonCostSq_def]
  refine le_csInf ⟨_, ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hr γ hγ

/-- Symmetry of Marton's transportation cost: `martonCostSq ν μ = martonCostSq μ ν`. -/
theorem martonCostSq_comm {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i)) :
    martonCostSq ν μ = martonCostSq μ ν := by
  have hswap (ρ σ : Measure (∀ i, X i)) : martonCostSq ρ σ ≤ martonCostSq σ ρ := by
    by_cases hne : {γ : Measure ((∀ i, X i) × (∀ i, X i)) | TauCeti.IsCoupling γ ρ σ}.Nonempty
    · rw [martonCostSq_def σ ρ]
      refine le_csInf ⟨_, ⟨hne.some, hne.some_mem, rfl⟩⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      refine (martonCostSq_le_of_isCoupling hγ.swap).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      congr 1
      have hset : (MeasurableEquiv.prodComm :
          ((∀ i, X i) × (∀ i, X i)) ≃ᵐ ((∀ i, X i) × (∀ i, X i))) ⁻¹'
          {p | p.1 i ≠ p.2 i} = {p | p.1 i ≠ p.2 i} := by
        ext ⟨p1, p2⟩
        simp [MeasurableEquiv.prodComm, ne_comm]
      have hmap : (γ.map Prod.swap) {p | p.1 i ≠ p.2 i} = γ {p | p.1 i ≠ p.2 i} := by
        change (γ.map (MeasurableEquiv.prodComm :
          ((∀ i, X i) × (∀ i, X i)) ≃ᵐ ((∀ i, X i) × (∀ i, X i)))) {p | p.1 i ≠ p.2 i} = _
        rw [MeasurableEquiv.map_apply, hset]
      rw [measureReal_def, hmap, ← measureReal_def]
    · have hne' : ¬ {γ : Measure ((∀ i, X i) × (∀ i, X i)) | TauCeti.IsCoupling γ σ ρ}.Nonempty :=
        fun ⟨γ, hγ⟩ ↦ hne ⟨γ.map Prod.swap, hγ.swap⟩
      have hempty₁ : ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
          ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) ''
          {γ | TauCeti.IsCoupling γ σ ρ}) = ∅ := by
        rw [Set.image_eq_empty, Set.not_nonempty_iff_eq_empty.mp hne']
      have hempty₂ : ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
          ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) ''
          {γ | TauCeti.IsCoupling γ ρ σ}) = ∅ := by
        rw [Set.image_eq_empty, Set.not_nonempty_iff_eq_empty.mp hne]
      rw [martonCostSq_def ρ σ, martonCostSq_def σ ρ, hempty₁, hempty₂]
  exact le_antisymm (hswap ν μ) (hswap μ ν)

/-- **Marginal total-variation lower bound for couplings**: for any coupling `γ` of probability
measures `μ` and `ν` on `∀ i, X i`, the coordinate disagreement probability satisfies
`probTvDist (μ.map (· i)) (ν.map (· i)) ≤ γ.real {p | p.1 i ≠ p.2 i}`. -/
theorem probTvDist_map_le_coupling_disagree {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : Measure (∀ i, X i)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure ((∀ i, X i) × (∀ i, X i))} (hγ : TauCeti.IsCoupling γ μ ν) (i : ι) :
    probTvDist (μ.map (· i)) (ν.map (· i)) ≤ γ.real {p | p.1 i ≠ p.2 i} := by
  let proj : (∀ j, X j) → X i := fun x ↦ x i
  have hproj : Measurable proj := measurable_pi_apply i
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have _ : IsProbabilityMeasure (μ.map proj) :=
    ⟨by rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (ν.map proj) :=
    ⟨by rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  change probTvDist (μ.map proj) (ν.map proj) ≤ _
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let S₁ : Set ((∀ j, X j) × (∀ j, X j)) := Prod.fst ⁻¹' (proj ⁻¹' B)
    let S₂ : Set ((∀ j, X j) × (∀ j, X j)) := Prod.snd ⁻¹' (proj ⁻¹' B)
    let D : Set ((∀ j, X j) × (∀ j, X j)) := {p | p.1 i ≠ p.2 i}
    have hpre : MeasurableSet (proj ⁻¹' B) := hproj hB
    have hfst_map : γ.map Prod.fst = μ := hγ.fst_eq
    have hsnd_map : γ.map Prod.snd = ν := hγ.snd_eq
    have hμB : (μ.map proj).real B = γ.real S₁ := by
      rw [measureReal_def, Measure.map_apply hproj hB, ← hfst_map,
        Measure.map_apply measurable_fst hpre, ← measureReal_def]
    have hνB : (ν.map proj).real B = γ.real S₂ := by
      rw [measureReal_def, Measure.map_apply hproj hB, ← hsnd_map,
        Measure.map_apply measurable_snd hpre, ← measureReal_def]
    have h12 : γ.real S₁ - γ.real S₂ ≤ γ.real D := by
      have hsub : S₁ ⊆ S₂ ∪ D := fun p hp ↦ by
        by_cases heq : p.1 i = p.2 i
        · exact Or.inl (show p.2 i ∈ B by
            have hp' : p.1 i ∈ B := hp
            rwa [← heq])
        · exact Or.inr heq
      have hm := measureReal_mono hsub (measure_ne_top γ _)
      have hu := measureReal_union_le (μ := γ) S₂ D
      linarith
    have h21 : γ.real S₂ - γ.real S₁ ≤ γ.real D := by
      have hsub : S₂ ⊆ S₁ ∪ D := fun p hp ↦ by
        by_cases heq : p.1 i = p.2 i
        · exact Or.inl (show p.1 i ∈ B by
            have hp' : p.2 i ∈ B := hp
            rwa [heq])
        · exact Or.inr heq
      have hm := measureReal_mono hsub (measure_ne_top γ _)
      have hu := measureReal_union_le (μ := γ) S₁ D
      linarith
    change |(μ.map proj).real B - (ν.map proj).real B| ≤ γ.real D
    rw [hμB, hνB]
    exact abs_sub_le_iff.mpr ⟨h12, h21⟩
  · simp [hB, measureReal_nonneg]

/-- **Marginal total-variation lower bound for Marton's cost**: for probability measures `μ, ν`
on `∀ i, X i`, `∑ i, probTvDist (μ.map (· i)) (ν.map (· i)) ^ 2 ≤ martonCostSq ν μ`. -/
theorem sum_probTvDist_sq_le_martonCostSq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑ i : ι, probTvDist (μ.map (· i)) (ν.map (· i)) ^ 2 ≤ martonCostSq ν μ := by
  refine le_martonCostSq fun γ hγ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  exact pow_le_pow_left₀ (probTvDist_nonneg _ _) (probTvDist_map_le_coupling_disagree hγ i) 2

/-- Coordinatewise measurable equivalences preserve Marton's transportation cost. -/
theorem martonCostSq_map_piCongrRight {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (e : ∀ i, X i ≃ᵐ Y i) (ν μ : Measure (∀ i, X i)) :
    martonCostSq (ν.map (MeasurableEquiv.piCongrRight e))
      (μ.map (MeasurableEquiv.piCongrRight e)) = martonCostSq ν μ := by
  let E : (∀ i, X i) ≃ᵐ (∀ i, Y i) := MeasurableEquiv.piCongrRight e
  let EE : ((∀ i, X i) × (∀ i, X i)) ≃ᵐ ((∀ i, Y i) × (∀ i, Y i)) := E.prodCongr E
  have hEE_coe : (EE : (∀ i, X i) × (∀ i, X i) → (∀ i, Y i) × (∀ i, Y i)) = Prod.map E E := rfl
  have hEE_symm_coe :
      (EE.symm : (∀ i, Y i) × (∀ i, Y i) → (∀ i, X i) × (∀ i, X i)) = Prod.map E.symm E.symm := rfl
  have hpres (γ : Measure ((∀ i, X i) × (∀ i, X i))) (i : ι) :
      (γ.map EE).real {p | p.1 i ≠ p.2 i} = γ.real {p | p.1 i ≠ p.2 i} := by
    have hpre : EE ⁻¹' {p : (∀ i, Y i) × (∀ i, Y i) | p.1 i ≠ p.2 i} =
        {p : (∀ i, X i) × (∀ i, X i) | p.1 i ≠ p.2 i} := by
      ext ⟨p1, p2⟩
      change E p1 i ≠ E p2 i ↔ p1 i ≠ p2 i
      change e i (p1 i) ≠ e i (p2 i) ↔ p1 i ≠ p2 i
      exact (e i).injective.ne_iff
    rw [measureReal_def, MeasurableEquiv.map_apply, hpre, ← measureReal_def]
  have himg : ((fun γ : Measure ((∀ i, Y i) × (∀ i, Y i)) ↦
        ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) ''
        {γ | TauCeti.IsCoupling γ (μ.map E) (ν.map E)}) =
      ((fun γ : Measure ((∀ i, X i) × (∀ i, X i)) ↦
        ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2) '' {γ | TauCeti.IsCoupling γ μ ν}) := by
    ext r
    constructor
    · rintro ⟨γ', hγ', rfl⟩
      have hγ : TauCeti.IsCoupling (γ'.map EE.symm) μ ν := by
        have hmap := hγ'.map E.symm.measurable E.symm.measurable
        rwa [← hEE_symm_coe, E.map_symm_map, E.map_symm_map] at hmap
      refine ⟨γ'.map EE.symm, hγ, Finset.sum_congr rfl fun i _ ↦ ?_⟩
      congr 1
      have hpre : EE.symm ⁻¹' {p : (∀ i, X i) × (∀ i, X i) | p.1 i ≠ p.2 i} =
          {p : (∀ i, Y i) × (∀ i, Y i) | p.1 i ≠ p.2 i} := by
        ext ⟨p1, p2⟩
        change E.symm p1 i ≠ E.symm p2 i ↔ p1 i ≠ p2 i
        change (e i).symm (p1 i) ≠ (e i).symm (p2 i) ↔ p1 i ≠ p2 i
        exact (e i).symm.injective.ne_iff
      rw [measureReal_def, MeasurableEquiv.map_apply, hpre, ← measureReal_def]
    · rintro ⟨γ, hγ, rfl⟩
      have hγ' : TauCeti.IsCoupling (γ.map EE) (μ.map E) (ν.map E) := by
        rw [hEE_coe]
        exact hγ.map E.measurable E.measurable
      exact ⟨γ.map EE, hγ', Finset.sum_congr rfl fun i _ ↦ by rw [hpres γ i]⟩
  change martonCostSq (ν.map E) (μ.map E) = martonCostSq ν μ
  rw [martonCostSq_def, martonCostSq_def, himg]

end MartonCost

/-! ### 2. Rényi divergence finiteness/positivity and coordinate transport constants -/

section CoordTransport

/-- For `α < 1` and probability measures `ρ, μ` with `ρ ≪ μ`, `renyiDiv (ENNReal.ofReal α) ρ μ`
is finite. -/
theorem renyiDiv_ofReal_ne_top_of_ac {X : Type*} [MeasurableSpace X] {ρ μ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hρμ : ρ ≪ μ)
    {α : ℝ} (hα₁ : α < 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞ := by
  have hlt : ENNReal.ofReal α < 1 := ENNReal.ofReal_lt_one.mpr hα₁
  rw [ne_eq, InformationTheory.renyiDiv_eq_top_iff_mutuallySingular hlt]
  intro hsing
  obtain ⟨S, hS, hρS, hμS⟩ := hsing
  have hρSc : ρ Sᶜ = 0 := hρμ hμS
  have h1 : ρ Set.univ = 0 := by
    rw [← measure_add_measure_compl hS, hρS, hρSc, zero_add]
  simp at h1

/-- For `0 < α` and distinct probability measures `ρ ≠ μ`, `renyiDiv (ENNReal.ofReal α) ρ μ` is
strictly positive. -/
theorem renyiDiv_ofReal_pos_of_ne {X : Type*} [MeasurableSpace X] {ρ μ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hne : ρ ≠ μ) {α : ℝ} (hα : 0 < α) :
    0 < InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ := by
  rw [pos_iff_ne_zero]
  intro h0
  exact hne ((InformationTheory.renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.mpr hα).ne').mp h0)

/-- Integrability of a measurable function bounded on `[a, b]` under any finite measure. -/
theorem integrable_of_mem_Icc {X : Type*} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {g : X → ℝ} (hg : Measurable g) {a b : ℝ}
    (hab : ∀ x, g x ∈ Set.Icc a b) :
    Integrable g η :=
  Integrable.of_bound hg.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hab x).1, le_max_left |a| |b|, neg_abs_le a],
      by linarith [(hab x).2, le_max_right |a| |b|, le_abs_self b]⟩)

/-- Span bound on expectation differences under normalized total variation: if `g` is measurable and
takes values in `[a, b]`, then `|∫ g ∂ρ - ∫ g ∂μ| ≤ (b - a) * probTvDist ρ μ`. -/
theorem abs_integral_sub_le_span_mul_probTvDist {X : Type*} [MeasurableSpace X]
    {ρ μ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) :
    |∫ x, g x ∂ρ - ∫ x, g x ∂μ| ≤ (b - a) * probTvDist ρ μ := by
  have hba : 0 ≤ b - a := by
    by_cases hne : Nonempty X
    · obtain ⟨x⟩ := hne
      linarith [(hab x).1, (hab x).2]
    · have hzero : IsEmpty X := not_nonempty_iff.mp hne
      have hρ0 : ρ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hzero]
      simp at hρ0
  have hg_int_ρ : Integrable g ρ := integrable_of_mem_Icc hg hab
  have hg_int_μ : Integrable g μ := integrable_of_mem_Icc hg hab
  let c : ℝ := (a + b) / 2
  let h : X → ℝ := fun x ↦ g x - c
  have hh_meas : Measurable h := hg.sub_const c
  have hh_bound : ∀ x, |h x| ≤ (b - a) / 2 := fun x ↦ abs_le.mpr ⟨by
    dsimp [h, c]; linarith [(hab x).1, (hab x).2], by
    dsimp [h, c]; linarith [(hab x).1, (hab x).2]⟩
  have heval := abs_integral_sub_integral_le_two_mul_probTvDist ρ μ hh_meas (by positivity)
    (ae_of_all _ hh_bound) (ae_of_all _ hh_bound)
  have hdiff : ∫ x, h x ∂ρ - ∫ x, h x ∂μ = ∫ x, g x ∂ρ - ∫ x, g x ∂μ := by
    dsimp [h]
    rw [integral_sub hg_int_ρ (integrable_const c), integral_sub hg_int_μ (integrable_const c),
      integral_const, integral_const, probReal_univ, probReal_univ, one_smul]
    ring
  rw [hdiff] at heval
  exact heval.trans_eq (by ring)

/-- **Coordinatewise transportation constant** $\kappa_\alpha(\mu, g)$ from `eq:kappa`:
`sSup` of `(∫ g ∂ρ - ∫ g ∂μ) ^ 2 / (2 * (renyiDiv (ENNReal.ofReal α) ρ μ).toReal)` over all
probability measures `ρ ≪ μ` with `ρ ≠ μ` and finite Rényi divergence (together with `0` so
Dirac marginals give `0`). At `α = 1`, this coincides with the KL constant $\kappa_{1, i}$. -/
noncomputable def coordTransportConst (α : ℝ) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) ((fun ρ : Measure X ↦
    (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 /
      (2 * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal)) ''
    {ρ : Measure X | IsProbabilityMeasure ρ ∧ ρ ≪ μ ∧ ρ ≠ μ ∧
      InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞}))

/-- Definitional unfolding of `coordTransportConst`. -/
theorem coordTransportConst_def (α : ℝ) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) :
    coordTransportConst α μ g = sSup (insert (0 : ℝ) ((fun ρ : Measure X ↦
      (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 /
        (2 * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal)) ''
      {ρ : Measure X | IsProbabilityMeasure ρ ∧ ρ ≪ μ ∧ ρ ≠ μ ∧
        InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞})) := by rfl

/-- Total product transportation constant $C_\alpha = \sum_i \kappa_{\alpha, i}$. -/
noncomputable def totalTransportConst (α : ℝ) {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → ℝ) : ℝ :=
  ∑ i : ι, coordTransportConst α (μ i) (f i)

/-- Definitional unfolding of `totalTransportConst`. -/
theorem totalTransportConst_def (α : ℝ) {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → ℝ) :
    totalTransportConst α μ f = ∑ i : ι, coordTransportConst α (μ i) (f i) := by rfl

private lemma probTvDist_sq_le_renyiDiv_of_pos {X : Type*} [MeasurableSpace X]
    {ρ μ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞) :
    (if α ≤ 1 / 2 then α / (1 - α) else 1) * probTvDist ρ μ ^ 2 ≤
      (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal := by
  have htv_eq : (etvDist ρ μ / 2) ^ 2 = ENNReal.ofReal (probTvDist ρ μ ^ 2) := by
    rw [probTvDist_def, tvDist, ENNReal.ofReal_pow (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      ENNReal.ofReal_toReal (etvDist_ne_top ρ μ), div_eq_mul_inv, mul_comm]
  split_ifs with hhalf
  · have h1α : 0 < 1 - α := by linarith
    have hmul := mul_etvDist_div_two_sq_le_renyiDiv_ofReal (μ := ρ) (ν := μ) hα hhalf
    rw [htv_eq, ← ENNReal.ofReal_mul (div_nonneg hα.le h1α.le)] at hmul
    have hreal := ENNReal.toReal_mono hfin hmul
    rwa [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hα.le h1α.le) (sq_nonneg _))] at hreal
  · have hgt_half : 1 / 2 < α := not_le.mp hhalf
    have hhalf_eq : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    have hle_half : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← hhalf_eq]
      exact ENNReal.ofReal_le_ofReal hgt_half.le
    have hhalf_renyi := mul_etvDist_div_two_sq_le_renyiDiv_ofReal (μ := ρ) (ν := μ)
      (α := 1 / 2) (by norm_num) le_rfl
    have hmono := renyiDiv_mono (μ := ρ) (ν := μ) hle_half
    rw [hhalf_eq, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, ENNReal.ofReal_one,
      one_mul, htv_eq] at hhalf_renyi
    have hreal := ENNReal.toReal_mono hfin (hhalf_renyi.trans hmono)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ← one_mul (probTvDist ρ μ ^ 2)] at hreal

/-- The admissible ratio set defining `coordTransportConst α μ g` is bounded above whenever
`0 < α` and `g` is measurable and bounded in `[a, b]`. -/
theorem coordTransportConst_bddAbove {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) :
    BddAbove (insert (0 : ℝ) ((fun ρ : Measure X ↦
      (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 /
        (2 * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal)) ''
      {ρ : Measure X | IsProbabilityMeasure ρ ∧ ρ ≪ μ ∧ ρ ≠ μ ∧
        InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞})) := by
  let c : ℝ := if α ≤ 1 / 2 then α / (1 - α) else 1
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs with hhalf
    · exact div_pos hα (by linarith)
    · exact one_pos
  refine ⟨(b - a) ^ 2 / (2 * c), ?_⟩
  rintro y (rfl | ⟨ρ, ⟨hρ_prob, _, hρ_ne, hfin⟩, rfl⟩)
  · exact div_nonneg (sq_nonneg _) (by positivity)
  · have _ : IsProbabilityMeasure ρ := hρ_prob
    have hpos_div : 0 < InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ :=
      renyiDiv_ofReal_pos_of_ne hρ_ne hα
    have hpos_real : 0 < (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal :=
      ENNReal.toReal_pos hpos_div.ne' hfin
    have hspan := abs_integral_sub_le_span_mul_probTvDist (ρ := ρ) (μ := μ) hg hab
    have hsq : (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 ≤ (b - a) ^ 2 * probTvDist ρ μ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hspan 2
      rwa [sq_abs, mul_pow] at h1
    have hrenyi := probTvDist_sq_le_renyiDiv_of_pos (ρ := ρ) (μ := μ) hα hfin
    change _ ≤ (b - a) ^ 2 / (2 * c)
    rw [div_le_div_iff₀ (mul_pos two_pos hpos_real) (mul_pos two_pos hc_pos)]
    calc (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 * (2 * c)
        ≤ ((b - a) ^ 2 * probTvDist ρ μ ^ 2) * (2 * c) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (b - a) ^ 2 * (2 * (c * probTvDist ρ μ ^ 2)) := by ring
      _ ≤ (b - a) ^ 2 * (2 * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrenyi zero_le_two) (sq_nonneg _)

/-- Nonnegativity of `coordTransportConst α μ g`. -/
theorem coordTransportConst_nonneg (α : ℝ) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) :
    0 ≤ coordTransportConst α μ g := by
  rw [coordTransportConst_def]
  refine Real.sSup_nonneg ?_
  rintro y (rfl | ⟨ρ, _, rfl⟩)
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two ENNReal.toReal_nonneg)

/-- Nonnegativity of `totalTransportConst α μ f`. -/
theorem totalTransportConst_nonneg (α : ℝ) {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → ℝ) :
    0 ≤ totalTransportConst α μ f :=
  Finset.sum_nonneg fun i _ ↦ coordTransportConst_nonneg α (μ i) (f i)

/-- **Fundamental coordinatewise transport inequality (`eq:coordinate-bound`)**: for `0 < α`,
a measurable function `g` taking values in `[a, b]`, and any probability measure `ρ ≪ μ` with
finite `renyiDiv (ENNReal.ofReal α) ρ μ`, we have
`(∫ g ∂ρ - ∫ g ∂μ) ^ 2 ≤ 2 * coordTransportConst α μ g * (renyiDiv (ENNReal.ofReal α) ρ μ).toReal`.
-/
theorem sq_integral_sub_le_two_mul_coordTransportConst {X : Type*} [MeasurableSpace X]
    {μ ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (hρμ : ρ ≪ μ)
    {α : ℝ} (hα : 0 < α) (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) :
    (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 ≤
      2 * coordTransportConst α μ g *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal := by
  by_cases hne : ρ = μ
  · subst hne; simp
  · have hpos_div : 0 < InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ :=
      renyiDiv_ofReal_pos_of_ne hne hα
    have hpos_real : 0 < (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal :=
      ENNReal.toReal_pos hpos_div.ne' hfin
    have hle : (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 /
        (2 * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal) ≤
        coordTransportConst α μ g := by
      rw [coordTransportConst_def]
      exact le_csSup (coordTransportConst_bddAbove hα hg hab)
        (Or.inr ⟨ρ, ⟨inferInstance, hρμ, hne, hfin⟩, rfl⟩)
    have hmul := (div_le_iff₀ (mul_pos two_pos hpos_real)).mp hle
    linarith

/-- Square-root form of `eq:coordinate-bound`:
`|∫ g ∂ρ - ∫ g ∂μ| ≤ √(2 * coordTransportConst α μ g * (renyiDiv (ENNReal.ofReal α) ρ μ).toReal)`.
-/
theorem abs_integral_sub_le_sqrt_two_mul_coordTransportConst {X : Type*} [MeasurableSpace X]
    {μ ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (hρμ : ρ ≪ μ)
    {α : ℝ} (hα : 0 < α) (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) :
    |∫ x, g x ∂ρ - ∫ x, g x ∂μ| ≤
      √(2 * coordTransportConst α μ g *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_integral_sub_le_two_mul_coordTransportConst hρμ hα hfin hg hab)

/-- Upper-bound criterion for `coordTransportConst α μ g` (minimality in `eq:kappa`): if `0 ≤ K`
and `(∫ g ∂ρ - ∫ g ∂μ) ^ 2 ≤ 2 * K * (renyiDiv (ENNReal.ofReal α) ρ μ).toReal` for all admissible
probability measures `ρ ≪ μ`, then `coordTransportConst α μ g ≤ K`. -/
theorem coordTransportConst_le_of_forall {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α K : ℝ} (hK : 0 ≤ K) {g : X → ℝ}
    (h : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ρ ≪ μ → ρ ≠ μ →
      InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞ →
      (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 ≤
        2 * K * (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal) :
    coordTransportConst α μ g ≤ K := by
  rw [coordTransportConst_def]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro y (rfl | ⟨ρ, ⟨hρ_prob, hρμ, hne, hfin⟩, rfl⟩)
  · exact hK
  · by_cases hpos : 0 < (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal
    · rw [div_le_iff₀ (mul_pos two_pos hpos)]
      linarith [h ρ hρ_prob hρμ hne hfin]
    · have hzero : (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal = 0 :=
        le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      simp [hzero, hK]

/-- For a constant summand `Function.const X c`, `coordTransportConst α μ (Function.const X c) = 0`.
-/
@[simp, grind =]
theorem coordTransportConst_const (α : ℝ) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    coordTransportConst α μ (Function.const X c) = 0 := by
  refine le_antisymm (coordTransportConst_le_of_forall le_rfl fun ρ hρ _ _ _ ↦ ?_)
    (coordTransportConst_nonneg α μ _)
  have _ : IsProbabilityMeasure ρ := hρ
  simp [probReal_univ]

/-- Adding a constant shift `c` to a measurable bounded function `g` leaves
`coordTransportConst α μ g` unchanged. -/
theorem coordTransportConst_add_const_of_mem_Icc (α : ℝ) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g)
    {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) (c : ℝ) :
    coordTransportConst α μ (fun x ↦ g x + c) = coordTransportConst α μ g := by
  have hint (η : Measure X) [IsProbabilityMeasure η] : Integrable g η :=
    integrable_of_mem_Icc hg hab
  rw [coordTransportConst_def, coordTransportConst_def]
  congr 2
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ.1
  have hdiff : ∫ x, (g x + c) ∂ρ - ∫ x, (g x + c) ∂μ = ∫ x, g x ∂ρ - ∫ x, g x ∂μ := by
    rw [integral_add (hint ρ) (integrable_const c), integral_add (hint μ) (integrable_const c),
      integral_const, integral_const, probReal_univ, probReal_univ]
    ring
  rw [hdiff]

/-- Order antitonicity of `coordTransportConst`: since `renyiDiv` is nondecreasing in `α`,
`0 < α ≤ β` implies `coordTransportConst β μ g ≤ coordTransportConst α μ g` for bounded
measurable `g`. In particular, for `0 < α ≤ 1`,
`coordTransportConst 1 μ g ≤ coordTransportConst α μ g`. -/
theorem coordTransportConst_anti_of_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (hab : ∀ x, g x ∈ Set.Icc a b) :
    coordTransportConst β μ g ≤ coordTransportConst α μ g := by
  refine coordTransportConst_le_of_forall (coordTransportConst_nonneg α μ g)
    fun ρ hρ hρμ _ hfinβ ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ
  have hle_div : InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≤
      InformationTheory.renyiDiv (ENNReal.ofReal β) ρ μ :=
    renyiDiv_mono (ENNReal.ofReal_le_ofReal hαβ)
  have hfinα : InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ ≠ ∞ :=
    (hle_div.trans_lt (lt_top_iff_ne_top.mpr hfinβ)).ne
  have hreal : (InformationTheory.renyiDiv (ENNReal.ofReal α) ρ μ).toReal ≤
      (InformationTheory.renyiDiv (ENNReal.ofReal β) ρ μ).toReal :=
    ENNReal.toReal_mono hfinβ hle_div
  exact (sq_integral_sub_le_two_mul_coordTransportConst hρμ hα hfinα hg hab).trans
    (mul_le_mul_of_nonneg_left hreal
      (mul_nonneg zero_le_two (coordTransportConst_nonneg α μ g)))

/-- Order antitonicity of `totalTransportConst`: for `0 < α ≤ β` and bounded measurable summands
`f i`, `totalTransportConst β μ f ≤ totalTransportConst α μ f`. -/
theorem totalTransportConst_anti_of_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    totalTransportConst β μ f ≤ totalTransportConst α μ f :=
  Finset.sum_le_sum fun i _ ↦ coordTransportConst_anti_of_le hα hαβ (hf i) (hab i)

end CoordTransport

/-! ### 3. Logarithmic-mean weight $\psi(r)$ and distribution-dependent Gilardoni weight -/

section LogMeanAndGilardoni

/-- **Logarithmic-mean weight** $\psi(r)$ from Section 4.1:
$\psi(r) = \frac{1 - 2r}{\log((1 - r)/r)}$ for $r \in (0, 1) \setminus \{1/2\}$, with continuous
values $\psi(1/2) = 1/2$ and $\psi(0) = \psi(1) = 0$ (and `0` outside `[0, 1]`).
On `[0, 1]`, `logMeanWeight r = 4 * ProbabilityTheory.kearnsSaulConst r`. -/
noncomputable def logMeanWeight (r : ℝ) : ℝ :=
  if r ≤ 0 ∨ 1 ≤ r then 0
  else if r = 1 / 2 then 1 / 2
  else (1 - 2 * r) / Real.log ((1 - r) / r)

/-- Definitional unfolding of `logMeanWeight`. -/
theorem logMeanWeight_def (r : ℝ) :
    logMeanWeight r =
      if r ≤ 0 ∨ 1 ≤ r then 0
      else if r = 1 / 2 then 1 / 2
      else (1 - 2 * r) / Real.log ((1 - r) / r) := by rfl

/-- Boundary value `logMeanWeight 0 = 0`. -/
@[simp, grind =]
theorem logMeanWeight_zero : logMeanWeight 0 = 0 := by simp [logMeanWeight_def]

/-- Boundary value `logMeanWeight 1 = 0`. -/
@[simp, grind =]
theorem logMeanWeight_one : logMeanWeight 1 = 0 := by simp [logMeanWeight_def]

/-- Midpoint value `logMeanWeight (1 / 2) = 1 / 2`. -/
@[grind =]
theorem logMeanWeight_half : logMeanWeight (1 / 2) = 1 / 2 := by
  rw [logMeanWeight_def]
  norm_num

/-- Formula for `logMeanWeight r` when `r ∈ (0, 1)` and `r ≠ 1 / 2`. -/
theorem logMeanWeight_of_mem_Ioo_of_ne {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hne : r ≠ 1 / 2) :
    logMeanWeight r = (1 - 2 * r) / Real.log ((1 - r) / r) := by
  have hnot : ¬ (r ≤ 0 ∨ 1 ≤ r) := by rintro (h | h) <;> linarith [hr.1, hr.2]
  rw [logMeanWeight_def, ite_eq_right hnot, ite_eq_right hne]

/-- Exact bridge to `ProbabilityTheory.kearnsSaulConst`: on `[0, 1]`,
`logMeanWeight r = 4 * kearnsSaulConst r`. -/
theorem logMeanWeight_eq_four_mul_kearnsSaulConst {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    logMeanWeight r = 4 * kearnsSaulConst r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · rw [logMeanWeight_zero, kearnsSaulConst_of_ne (by norm_num), bernoulliLogOdds_apply]
    norm_num
  rcases hr.2.eq_or_lt with rfl | hr1
  · rw [logMeanWeight_one, kearnsSaulConst_of_ne (by norm_num), bernoulliLogOdds_apply]
    norm_num
  by_cases hhalf : r = 1 / 2
  · subst hhalf
    rw [logMeanWeight_half, kearnsSaulConst_half]
    norm_num
  · rw [logMeanWeight_of_mem_Ioo_of_ne ⟨hr0, hr1⟩ hhalf, kearnsSaulConst_of_ne hhalf,
      bernoulliLogOdds_apply]
    ring

/-- Symmetry `logMeanWeight (1 - r) = logMeanWeight r`. -/
theorem logMeanWeight_one_sub (r : ℝ) : logMeanWeight (1 - r) = logMeanWeight r := by
  by_cases hr : r ≤ 0 ∨ 1 ≤ r
  · have h1r : 1 - r ≤ 0 ∨ 1 ≤ 1 - r := by
      rcases hr with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    rw [logMeanWeight_def (1 - r), ite_eq_left h1r, logMeanWeight_def r, ite_eq_left hr]
  · push Not at hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have h1rIcc : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [logMeanWeight_eq_four_mul_kearnsSaulConst h1rIcc,
      logMeanWeight_eq_four_mul_kearnsSaulConst hrIcc, kearnsSaulConst_one_sub]

/-- Strict positivity `0 < logMeanWeight r` for `r ∈ (0, 1)`. -/
theorem logMeanWeight_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < logMeanWeight r := by
  rw [logMeanWeight_eq_four_mul_kearnsSaulConst ⟨hr.1.le, hr.2.le⟩]
  exact mul_pos (by norm_num) (kearnsSaulConst_pos hr)

/-- Global nonnegativity `0 ≤ logMeanWeight r` for all `r : ℝ`. -/
theorem logMeanWeight_nonneg (r : ℝ) : 0 ≤ logMeanWeight r := by
  by_cases hr : r ≤ 0 ∨ 1 ≤ r
  · rw [logMeanWeight_def, ite_eq_left hr]
  · push Not at hr
    exact (logMeanWeight_pos hr).le

/-- Strict upper bound `logMeanWeight r < 1 / 2` for `r ≠ 1 / 2`. -/
theorem logMeanWeight_lt_half_of_ne {r : ℝ} (hne : r ≠ 1 / 2) : logMeanWeight r < 1 / 2 := by
  by_cases hr : r ≤ 0 ∨ 1 ≤ r
  · rw [logMeanWeight_def, ite_eq_left hr]
    norm_num
  · push Not at hr
    suffices hlt_lt : ∀ u : ℝ, 0 < u → u < 1 / 2 → logMeanWeight u < 1 / 2 by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_lt r hr.1 hlt
      · rw [← logMeanWeight_one_sub]
        exact hlt_lt (1 - r) (by linarith [hr.2]) (by linarith)
    intro u hu0 hu_half
    rw [logMeanWeight_of_mem_Ioo_of_ne ⟨hu0, by linarith⟩ hu_half.ne]
    set t : ℝ := Real.log ((1 - u) / u) / 2
    have hlog_pos : 0 < Real.log ((1 - u) / u) :=
      Real.log_pos ((one_lt_div hu0).mpr (by linarith))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hexp2t : Real.exp (2 * t) = (1 - u) / u := by
      have h2t : 2 * t = Real.log ((1 - u) / u) := by dsimp [t]; ring
      rw [h2t, Real.exp_log (div_pos (by linarith) hu0)]
    have htanh_gt : 1 - 2 * u < t := by
      have hexp_t_pos : 0 < Real.exp t := Real.exp_pos t
      have hexp_nt : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      have hexp_sq : Real.exp t ^ 2 = (1 - u) / u := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, hexp2t]
      have h12u : 1 - 2 * u = (Real.exp t ^ 2 - 1) / (Real.exp t ^ 2 + 1) := by
        rw [hexp_sq]; field_simp [hu0.ne']; ring
      have htanh : Real.sinh t / Real.cosh t = (Real.exp t ^ 2 - 1) / (Real.exp t ^ 2 + 1) := by
        rw [Real.sinh_eq, Real.cosh_eq, hexp_nt]
        field_simp [hexp_t_pos.ne']
      have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
      have hsinh_lt_tcosh : Real.sinh t < t * Real.cosh t := by
        let f : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
        have hf_deriv (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
          have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
          exact (hd.congr_deriv (by simp only [id_eq, one_mul]; ring)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        have hf_mono : StrictMonoOn f (Set.Ici 0) := by
          refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
            (continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt).continuousOn
            (fun x _ ↦ (hf_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
          rw [interior_Ici, Set.mem_Ioi] at hx
          exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
        have hf_pos : 0 < f t := by
          simpa [f] using hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_pos.le) ht_pos
        dsimp [f] at hf_pos
        linarith
      rw [h12u, ← htanh]
      exact (div_lt_iff₀ hcosh_pos).mpr hsinh_lt_tcosh
    rw [div_lt_iff₀ hlog_pos]
    dsimp [t] at htanh_gt
    linarith

/-- Global upper bound `logMeanWeight r ≤ 1 / 2` for all `r : ℝ`. -/
theorem logMeanWeight_le_half (r : ℝ) : logMeanWeight r ≤ 1 / 2 := by
  by_cases h : r = 1 / 2
  · rw [h, logMeanWeight_half]
  · exact (logMeanWeight_lt_half_of_ne h).le

/-- Vanishing characterization on `[0, 1]`: for `r ∈ [0, 1]`, `logMeanWeight r = 0` iff
`r = 0 ∨ r = 1`. -/
theorem logMeanWeight_eq_zero_iff_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    logMeanWeight r = 0 ↔ r = 0 ∨ r = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra! hne
  exact (logMeanWeight_pos ⟨lt_of_le_of_ne hr.1 hne.1.symm, lt_of_le_of_ne hr.2 hne.2⟩).ne' h0

/-- **Radon–Nikodym exceedance event** $A_\star = \{x \mid 1 \le (d\nu/d\mu)(x)\}$ from
Corollary 1 (`cor:refined-gilardoni`). -/
noncomputable def gilardoniSet {X : Type*} [MeasurableSpace X] (ν μ : Measure X) : Set X :=
  {x | (1 : ℝ≥0∞) ≤ ν.rnDeriv μ x}

/-- Definitional unfolding of `gilardoniSet`. -/
theorem gilardoniSet_def {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    gilardoniSet ν μ = {x | (1 : ℝ≥0∞) ≤ ν.rnDeriv μ x} := by rfl

/-- Measurability of `gilardoniSet ν μ`. -/
theorem measurableSet_gilardoniSet {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    MeasurableSet (gilardoniSet ν μ) :=
  measurableSet_le measurable_const (Measure.measurable_rnDeriv ν μ)

/-- **Distribution-dependent Gilardoni weight** $\Gamma_\alpha(\nu, \mu)$ from Corollary 1
(`eq:refined-gilardoni`):
`α * logMeanWeight (μ.real A_⋆) + (1 - α) * logMeanWeight (ν.real A_⋆)` where
`A_⋆ = gilardoniSet ν μ`. -/
noncomputable def gilardoniWeight (α : ℝ) {X : Type*} [MeasurableSpace X]
    (ν μ : Measure X) : ℝ :=
  α * logMeanWeight (μ.real (gilardoniSet ν μ)) +
    (1 - α) * logMeanWeight (ν.real (gilardoniSet ν μ))

/-- Definitional unfolding of `gilardoniWeight`. -/
theorem gilardoniWeight_def (α : ℝ) {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    gilardoniWeight α ν μ =
      α * logMeanWeight (μ.real (gilardoniSet ν μ)) +
        (1 - α) * logMeanWeight (ν.real (gilardoniSet ν μ)) := by rfl

/-- Nonnegativity of `gilardoniWeight α ν μ` for `0 ≤ α ≤ 1`. -/
theorem gilardoniWeight_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    0 ≤ gilardoniWeight α ν μ :=
  add_nonneg (mul_nonneg hα₀ (logMeanWeight_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hα₁) (logMeanWeight_nonneg _))

/-- Uniform upper bound `gilardoniWeight α ν μ ≤ 1 / 2` for `0 ≤ α ≤ 1`. -/
theorem gilardoniWeight_le_half {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    gilardoniWeight α ν μ ≤ 1 / 2 := by
  rw [gilardoniWeight_def]
  have h1 := mul_le_mul_of_nonneg_left (logMeanWeight_le_half (μ.real (gilardoniSet ν μ))) hα₀
  have h2 := mul_le_mul_of_nonneg_left (logMeanWeight_le_half (ν.real (gilardoniSet ν μ)))
    (sub_nonneg.mpr hα₁)
  linarith

end LogMeanAndGilardoni

/-! ### 4. Exponential-tilt Rényi correction $E_\alpha(\lambda)$ -/

section RenyiCorrection

/-- **Exponential-tilt Rényi divergence correction** $E_\alpha(\lambda)$ from
`eq:correction-divergence`:
`D(ν_λ ‖ μ) - D_α(ν_λ ‖ μ)`, where `ν_λ = μ.tilted (fun x ↦ l * f x)`. -/
noncomputable def renyiCorrection (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (l : ℝ) : ℝ :=
  (InformationTheory.klDiv (μ.tilted (fun x ↦ l * f x)) μ).toReal -
    (InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun x ↦ l * f x)) μ).toReal

/-- Definitional unfolding of `renyiCorrection`. -/
theorem renyiCorrection_def (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (l : ℝ) :
    renyiCorrection α μ f l =
      (InformationTheory.klDiv (μ.tilted (fun x ↦ l * f x)) μ).toReal -
        (InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun x ↦ l * f x)) μ).toReal := by
  rfl

/-- At `l = 0`, `renyiCorrection α μ f 0 = 0` for any probability measure `μ`. -/
@[simp, grind =]
theorem renyiCorrection_zero (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    renyiCorrection α μ f 0 = 0 := by
  have htilt : μ.tilted (fun x : Ω ↦ (0 : ℝ) * f x) = μ := by
    simp [zero_mul]
  rw [renyiCorrection_def, htilt, klDiv_self, renyiDiv_self]
  simp

end RenyiCorrection

end Papers.arxiv_2610_17736
