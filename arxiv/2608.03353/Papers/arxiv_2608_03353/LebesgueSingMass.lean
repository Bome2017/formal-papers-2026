module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2608_03353.SettingAndOverlap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Lebesgue Decomposition, Singular Mass, and Truncation

This module formalizes the Lebesgue decomposition, the variational singular mass and its six
equivalent characterizations, total variation splitting, monotonicity along invariant Markov
dynamics, self-improvement of mutual absolute continuity, the density of the absolutely continuous
part, and density truncation on an arbitrary measurable space `(𝓧, 𝓑_𝓧)`.

## Main declarations

* `Papers.arxiv_2608_03353.acPart` and `Papers.arxiv_2608_03353.singPart`: the absolutely
  continuous and singular parts of a measure with respect to a reference measure, with existence and
  uniqueness (`Papers.arxiv_2608_03353.lebesgue_decomposition`,
  `Papers.arxiv_2608_03353.eq_acPart_and_singPart_of_add`).
* `Papers.arxiv_2608_03353.singularMassAdmissible` and
  `Papers.arxiv_2608_03353.singularMass`: the variational singular mass `sing(α | β)` and its
  basic bounds.
* `Papers.arxiv_2608_03353.sSup_singularMassAdmissible_eq_acPart_real_univ`,
  `Papers.arxiv_2608_03353.singularMass_eq_singPart_real_univ`,
  `Papers.arxiv_2608_03353.singularMass_eq_univ_sub_acPart`,
  `Papers.arxiv_2608_03353.singularMass_eq_sSup_null`,
  `Papers.arxiv_2608_03353.singularMass_eq_real_reversed_density_eq_zero`,
  `Papers.arxiv_2608_03353.singularMass_eq_sInf_supTVDist_finite`, and
  `Papers.arxiv_2608_03353.singularMass_eq_sInf_supTVDist_prob`: all six descriptions of the
  singular mass, together with carrier mass splitting and vanishing/full-mass criteria.
* `Papers.arxiv_2608_03353.supTVDist_eq_singularMass_add_posPart` and
  `Papers.arxiv_2608_03353.tendsto_singularMass_of_tendsto_supTVDist`: exact total variation
  splitting and necessity of vanishing of both singular masses.
* `Papers.arxiv_2608_03353.mutualAbsCont_comp`,
  `Papers.arxiv_2608_03353.singularMass_comp_le`,
  `Papers.arxiv_2608_03353.singularMass_target_comp_le`, and
  `Papers.arxiv_2608_03353.eventually_mutualAbsCont_of_exists`: propagation of absolute
  continuity, monotonicity of both singular masses, and self-improvement of
  `MeasureTheory.MutuallyAbsolutelyContinuous`.
* `Papers.arxiv_2608_03353.acDensity` and
  `Papers.arxiv_2608_03353.singularMass_eq_real_acDensity_eq_zero`: nonnegative finite-valued
  density of the absolutely continuous part and expression for the reversed singular mass.
* `Papers.arxiv_2608_03353.exists_dominated_prob_supTVDist_le`: truncation of a `π`-absolutely
  continuous probability measure to a dominated probability measure within `ε` in total variation.

## Source correspondence

* `\label{thm:lebesgue}` — `acPart`, `singPart`, `lebesgue_decomposition`, and
  `eq_acPart_and_singPart_of_add`.
* `\label{def:singmass}` — `singularMassAdmissible`, `singularMass`, and range bounds.
* `\label{prop:singforms}`,
  and `\label{rem:singdist}` — the six characterizations, carrier splitting, and vanishing/full-mass
  equivalences.
* `\label{cor:singtv}` and `\label{eq:singsplit}` — `supTVDist_eq_singularMass_add_posPart`,
  `supTVDist_eq_singularMass_add_posPart_symm`, `singularMass_le_supTVDist_left`,
  `singularMass_le_supTVDist_right`, and `tendsto_singularMass_of_tendsto_supTVDist`.
* `\label{lem:monotone}` and `\label{cor:selfimprovement}` — parts `(i)`–`(v)` on
  `MeasureTheory.MutuallyAbsolutelyContinuous`, `mutualAbsCont_pow_subset_succ`, and
  `eventually_mutualAbsCont_of_exists`.
* `\label{def:lebesgue}` and `\label{eq:acpositive}` — `acDensity`,
  `withDensity_acDensity_eq_acPart`, `singularMass_eq_real_acDensity_eq_zero`, and
  `absolutelyContinuous_iff_ae_pos_acDensity`.
* `\label{lem:truncation}` — `exists_dominated_prob_supTVDist_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Lebesgue Decomposition -/

section LebesgueDecomposition

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The absolutely continuous part `α_{\ll β}` of `α` with respect to the reference measure
`β`. -/
noncomputable def acPart (α β : Measure 𝓧) : Measure 𝓧 :=
  β.withDensity (α.rnDeriv β)

theorem acPart_def (α β : Measure 𝓧) : acPart α β = β.withDensity (α.rnDeriv β) := rfl

/-- The singular part `α_{\setminus β}` of `α` with respect to the reference measure `β`. -/
noncomputable def singPart (α β : Measure 𝓧) : Measure 𝓧 :=
  α.singularPart β

theorem singPart_def (α β : Measure 𝓧) : singPart α β = α.singularPart β := rfl

/-- The absolutely continuous part `acPart α β` is absolutely continuous with respect to `β`. -/
theorem acPart_absolutelyContinuous (α β : Measure 𝓧) : acPart α β ≪ β :=
  withDensity_absolutelyContinuous β (α.rnDeriv β)

/-- The singular part `singPart α β` is mutually singular with respect to `β`. -/
theorem singPart_mutuallySingular (α β : Measure 𝓧) : singPart α β ⟂ₘ β :=
  Measure.mutuallySingular_singularPart α β

/-- There exists a measurable `β`-null set carrying `singPart α β`. -/
theorem exists_carrier_singPart (α β : Measure 𝓧) :
    ∃ S : Set 𝓧, MeasurableSet S ∧ β S = 0 ∧ singPart α β Sᶜ = 0 :=
  (singPart_mutuallySingular α β).symm

/-- The absolutely continuous part `acPart α β` is dominated by `α`. -/
theorem acPart_le (α β : Measure 𝓧) : acPart α β ≤ α :=
  Measure.withDensity_rnDeriv_le α β

/-- The singular part `singPart α β` is dominated by `α`. -/
theorem singPart_le (α β : Measure 𝓧) : singPart α β ≤ α :=
  Measure.singularPart_le α β

instance instIsFiniteMeasureAcPart (α β : Measure 𝓧) [IsFiniteMeasure α] :
    IsFiniteMeasure (acPart α β) :=
  isFiniteMeasure_of_le α (acPart_le α β)

instance instIsFiniteMeasureSingPart (α β : Measure 𝓧) [IsFiniteMeasure α] :
    IsFiniteMeasure (singPart α β) :=
  isFiniteMeasure_of_le α (singPart_le α β)

instance instSigmaFiniteAcPart (α β : Measure 𝓧) [SigmaFinite α] :
    SigmaFinite (acPart α β) :=
  Measure.sigmaFinite_of_le α (acPart_le α β)

instance instSigmaFiniteSingPart (α β : Measure 𝓧) [SigmaFinite α] :
    SigmaFinite (singPart α β) :=
  Measure.sigmaFinite_of_le α (singPart_le α β)

/-- For `σ`-finite measures `μ` and `ν`, `ν` decomposes as `acPart ν μ + singPart ν μ`. -/
theorem eq_acPart_add_singPart (ν μ : Measure 𝓧) [SigmaFinite μ] [SigmaFinite ν] :
    ν = acPart ν μ + singPart ν μ := by
  rw [acPart, singPart, add_comm]
  exact Measure.haveLebesgueDecomposition_add ν μ

/-- Symmetric form `acPart ν μ + singPart ν μ = ν`. -/
theorem acPart_add_singPart (ν μ : Measure 𝓧) [SigmaFinite μ] [SigmaFinite ν] :
    acPart ν μ + singPart ν μ = ν :=
  (eq_acPart_add_singPart ν μ).symm

/-- Existence and properties of the Lebesgue decomposition for `σ`-finite measures `μ` and `ν`. -/
theorem lebesgue_decomposition (μ ν : Measure 𝓧) [SigmaFinite μ] [SigmaFinite ν] :
    ν = acPart ν μ + singPart ν μ ∧
      acPart ν μ ≪ μ ∧
      (∃ S : Set 𝓧, MeasurableSet S ∧ μ S = 0 ∧ singPart ν μ Sᶜ = 0) ∧
      (acPart ν μ = μ.withDensity (ν.rnDeriv μ) ∧ Measurable (ν.rnDeriv μ)) ∧
      acPart ν μ ≤ ν ∧
      singPart ν μ ≤ ν :=
  ⟨eq_acPart_add_singPart ν μ, acPart_absolutelyContinuous ν μ, exists_carrier_singPart ν μ,
    ⟨rfl, Measure.measurable_rnDeriv ν μ⟩, acPart_le ν μ, singPart_le ν μ⟩

/-- Uniqueness of the Lebesgue decomposition (carrier form): any decomposition `ν = α₁ + σ₁` with
`α₁ ≪ μ` and `σ₁` carried by a measurable `μ`-null set agrees with `acPart ν μ` and
`singPart ν μ`. -/
theorem eq_acPart_and_singPart_of_add {μ ν α₁ σ₁ : Measure 𝓧} [SigmaFinite μ] [SigmaFinite ν]
    (hadd : ν = α₁ + σ₁) (hac : α₁ ≪ μ)
    (hsg : ∃ S : Set 𝓧, MeasurableSet S ∧ μ S = 0 ∧ σ₁ Sᶜ = 0) :
    α₁ = acPart ν μ ∧ σ₁ = singPart ν μ := by
  obtain ⟨S₁, hS₁, hS₁μ, hS₁σ⟩ := hsg
  obtain ⟨S₂, hS₂, hS₂μ, hS₂sg⟩ := exists_carrier_singPart ν μ
  set S : Set 𝓧 := S₁ ∪ S₂
  have hS : MeasurableSet S := hS₁.union hS₂
  have hSμ : μ S = 0 := measure_union_null hS₁μ hS₂μ
  have hα₁_inter : ∀ E : Set 𝓧, α₁ (E ∩ S) = 0 := fun E ↦
    hac (measure_mono_null Set.inter_subset_right hSμ)
  have hac_inter : ∀ E : Set 𝓧, acPart ν μ (E ∩ S) = 0 := fun E ↦
    (acPart_absolutelyContinuous ν μ) (measure_mono_null Set.inter_subset_right hSμ)
  have hσ₁_diff : ∀ E : Set 𝓧, σ₁ (E \ S) = 0 := fun E ↦
    measure_mono_null (fun _ hx ↦ fun hx1 ↦ hx.2 (Or.inl hx1)) hS₁σ
  have hsg_diff : ∀ E : Set 𝓧, singPart ν μ (E \ S) = 0 := fun E ↦
    measure_mono_null (fun _ hx ↦ fun hx2 ↦ hx.2 (Or.inr hx2)) hS₂sg
  have hdec := eq_acPart_add_singPart ν μ
  constructor <;> ext E hE
  · calc
      α₁ E = α₁ (E ∩ S) + α₁ (E \ S) := (measure_inter_add_sdiff E hS).symm
      _ = α₁ (E \ S) + σ₁ (E \ S) := by rw [hα₁_inter E, zero_add, hσ₁_diff E, add_zero]
      _ = ν (E \ S) := by rw [hadd, add_apply]
      _ = acPart ν μ (E \ S) + singPart ν μ (E \ S) := by
        conv_lhs => rw [hdec, add_apply]
      _ = acPart ν μ (E ∩ S) + acPart ν μ (E \ S) := by
        rw [hac_inter E, zero_add, hsg_diff E, add_zero]
      _ = acPart ν μ E := measure_inter_add_sdiff E hS
  · calc
      σ₁ E = σ₁ (E ∩ S) + σ₁ (E \ S) := (measure_inter_add_sdiff E hS).symm
      _ = α₁ (E ∩ S) + σ₁ (E ∩ S) := by rw [hσ₁_diff E, add_zero, hα₁_inter E, zero_add]
      _ = ν (E ∩ S) := by rw [hadd, add_apply]
      _ = acPart ν μ (E ∩ S) + singPart ν μ (E ∩ S) := by
        conv_lhs => rw [hdec, add_apply]
      _ = singPart ν μ (E ∩ S) + singPart ν μ (E \ S) := by
        rw [hac_inter E, zero_add, hsg_diff E, add_zero]
      _ = singPart ν μ E := measure_inter_add_sdiff E hS

/-- Uniqueness of the Lebesgue decomposition (mutual singularity form). -/
theorem eq_acPart_and_singPart_of_add_of_mutuallySingular {μ ν α₁ σ₁ : Measure 𝓧}
    [SigmaFinite μ] [SigmaFinite ν] (hadd : ν = α₁ + σ₁) (hac : α₁ ≪ μ) (hsg : σ₁ ⟂ₘ μ) :
    α₁ = acPart ν μ ∧ σ₁ = singPart ν μ :=
  eq_acPart_and_singPart_of_add hadd hac hsg.symm

end LebesgueDecomposition

/-! ### Singular Mass -/

section SingularMass

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The set `Σ(α | β)` of total masses `γ(𝓧)` of nonnegative measures `γ ≤ α` with `γ ≪ β`. -/
noncomputable def singularMassAdmissible (α β : Measure 𝓧) : Set ℝ :=
  (fun γ : Measure 𝓧 ↦ γ.real Set.univ) '' {γ : Measure 𝓧 | γ ≤ α ∧ γ ≪ β}

theorem singularMassAdmissible_def (α β : Measure 𝓧) :
    singularMassAdmissible α β =
      (fun γ : Measure 𝓧 ↦ γ.real Set.univ) '' {γ : Measure 𝓧 | γ ≤ α ∧ γ ≪ β} := rfl

/-- The singular mass `sing(α | β) = α(𝓧) - sup Σ(α | β)` of `α` with respect to `β`. -/
noncomputable def singularMass (α β : Measure 𝓧) : ℝ :=
  α.real Set.univ - sSup (singularMassAdmissible α β)

theorem singularMass_def (α β : Measure 𝓧) :
    singularMass α β = α.real Set.univ - sSup (singularMassAdmissible α β) := rfl

/-- The admissible mass set `Σ(α | β)` is always nonempty, containing `0`. -/
theorem nonempty_singularMassAdmissible (α β : Measure 𝓧) :
    (singularMassAdmissible α β).Nonempty :=
  ⟨0, 0, ⟨Measure.zero_le α, Measure.AbsolutelyContinuous.zero β⟩, by simp⟩

/-- When `α` is finite, `Σ(α | β)` is bounded above by `α(𝓧)`. -/
theorem bddAbove_singularMassAdmissible (α β : Measure 𝓧) [IsFiniteMeasure α] :
    BddAbove (singularMassAdmissible α β) :=
  ⟨α.real Set.univ, by
    rintro _ ⟨γ, ⟨hγα, -⟩, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top α Set.univ) (hγα Set.univ)⟩

/-- For a finite measure `α`, `singularMass α β ≥ 0`. -/
theorem singularMass_nonneg (α β : Measure 𝓧) [IsFiniteMeasure α] :
    0 ≤ singularMass α β := by
  rw [singularMass]
  have hle : sSup (singularMassAdmissible α β) ≤ α.real Set.univ := by
    refine csSup_le (nonempty_singularMassAdmissible α β) ?_
    rintro _ ⟨γ, ⟨hγα, -⟩, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top α Set.univ) (hγα Set.univ)
  linarith

/-- For a finite measure `α`, `singularMass α β ≤ α.real Set.univ`. -/
theorem singularMass_le_univ (α β : Measure 𝓧) [IsFiniteMeasure α] :
    singularMass α β ≤ α.real Set.univ := by
  rw [singularMass]
  have hnn : 0 ≤ sSup (singularMassAdmissible α β) := by
    have h0 : (0 : ℝ) ∈ singularMassAdmissible α β :=
      ⟨0, ⟨Measure.zero_le α, Measure.AbsolutelyContinuous.zero β⟩, by simp⟩
    exact le_csSup (bddAbove_singularMassAdmissible α β) h0
  linarith

/-- For a finite measure `α`, `singularMass α β` lies in `[0, α.real Set.univ]`. -/
theorem singularMass_mem_Icc (α β : Measure 𝓧) [IsFiniteMeasure α] :
    singularMass α β ∈ Set.Icc 0 (α.real Set.univ) :=
  ⟨singularMass_nonneg α β, singularMass_le_univ α β⟩

/-- For a probability measure `α`, `singularMass α β ≤ 1`. -/
theorem singularMass_le_one (α β : Measure 𝓧) [IsProbabilityMeasure α] :
    singularMass α β ≤ 1 := by
  simpa using singularMass_le_univ α β

end SingularMass

/-! ### Six Descriptions of the Singular Mass -/

section SingularMassDescriptions

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem measureReal_add_apply (μ₁ μ₂ : Measure 𝓧) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (A : Set 𝓧) :
    (μ₁ + μ₂).real A = μ₁.real A + μ₂.real A := by
  simp only [Measure.real, add_apply]
  exact ENNReal.toReal_add (measure_ne_top μ₁ A) (measure_ne_top μ₂ A)

private theorem measureReal_le_of_le' {μ ν : Measure 𝓧} [IsFiniteMeasure ν] (h : μ ≤ ν)
    (A : Set 𝓧) : μ.real A ≤ ν.real A :=
  ENNReal.toReal_mono (measure_ne_top ν A) (h A)

/-- `acPart α β` belongs to the admissible family `{γ | γ ≤ α ∧ γ ≪ β}`. -/
theorem acPart_mem_admissible (α β : Measure 𝓧) :
    acPart α β ∈ {γ : Measure 𝓧 | γ ≤ α ∧ γ ≪ β} :=
  ⟨acPart_le α β, acPart_absolutelyContinuous α β⟩

/-- `(acPart α β).real Set.univ` attains the maximum of `singularMassAdmissible α β`. -/
theorem isGreatest_singularMassAdmissible (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    IsGreatest (singularMassAdmissible α β) ((acPart α β).real Set.univ) := by
  refine ⟨⟨acPart α β, acPart_mem_admissible α β, rfl⟩, ?_⟩
  rintro _ ⟨γ, ⟨hγα, hγβ⟩, rfl⟩
  let _ : IsFiniteMeasure γ := isFiniteMeasure_of_le α hγα
  obtain ⟨S, hS, hβS, hsingSc⟩ := exists_carrier_singPart α β
  have hγS : γ S = 0 := hγβ hβS
  have hacS : acPart α β S = 0 := acPart_absolutelyContinuous α β hβS
  have hγ_eq : γ Set.univ = γ Sᶜ := by
    rw [← measure_add_measure_compl hS, hγS, zero_add]
  have hac_eq : acPart α β Set.univ = acPart α β Sᶜ := by
    rw [← measure_add_measure_compl hS, hacS, zero_add]
  have hαSc : α Sᶜ = acPart α β Sᶜ := by
    conv_lhs => rw [eq_acPart_add_singPart α β, add_apply, hsingSc, add_zero]
  refine ENNReal.toReal_mono (measure_ne_top (acPart α β) Set.univ) ?_
  calc
    γ Set.univ = γ Sᶜ := hγ_eq
    _ ≤ α Sᶜ := hγα Sᶜ
    _ = acPart α β Set.univ := hαSc.trans hac_eq.symm

/-- **Variational form**: `sSup (singularMassAdmissible α β) = (acPart α β).real Set.univ`. -/
theorem sSup_singularMassAdmissible_eq_acPart_real_univ (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    sSup (singularMassAdmissible α β) = (acPart α β).real Set.univ :=
  (isGreatest_singularMassAdmissible α β).csSup_eq

/-- **Mass left over by the absolutely continuous part**:
`singularMass α β = α.real Set.univ - (acPart α β).real Set.univ`. -/
theorem singularMass_eq_univ_sub_acPart (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β = α.real Set.univ - (acPart α β).real Set.univ := by
  rw [singularMass, sSup_singularMassAdmissible_eq_acPart_real_univ]

/-- **Mass of the singular part**: `singularMass α β = (singPart α β).real Set.univ`. -/
theorem singularMass_eq_singPart_real_univ (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β = (singPart α β).real Set.univ := by
  have hadd : α.real Set.univ = (acPart α β).real Set.univ + (singPart α β).real Set.univ := by
    conv_lhs => rw [eq_acPart_add_singPart α β]
    exact measureReal_add_apply (acPart α β) (singPart α β) Set.univ
  rw [singularMass_eq_univ_sub_acPart, hadd, add_sub_cancel_left]

/-- Any `β`-null set has `acPart α β`-measure zero. -/
theorem acPart_apply_eq_zero_of_null {α β : Measure 𝓧} {S : Set 𝓧} (hβS : β S = 0) :
    acPart α β S = 0 :=
  acPart_absolutelyContinuous α β hβS

/-- A measurable `β`-null carrier `S` of `singPart α β` has `acPart α β S = 0` and splits the
mass of `α` into `α.real S = singularMass α β` and `α.real Sᶜ = α.real Set.univ - singularMass α β`.
-/
theorem carrier_splits_mass {α β : Measure 𝓧} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {S : Set 𝓧} (hS : MeasurableSet S) (hβS : β S = 0) (hsingSc : singPart α β Sᶜ = 0) :
    acPart α β S = 0 ∧
      α.real S = singularMass α β ∧
      α.real Sᶜ = α.real Set.univ - singularMass α β := by
  have hacS : acPart α β S = 0 := acPart_apply_eq_zero_of_null hβS
  have hαS : α S = singPart α β Set.univ := by
    calc
      α S = acPart α β S + singPart α β S := by
        conv_lhs => rw [eq_acPart_add_singPart α β, add_apply]
      _ = singPart α β S := by rw [hacS, zero_add]
      _ = singPart α β S + singPart α β Sᶜ := by rw [hsingSc, add_zero]
      _ = singPart α β Set.univ := measure_add_measure_compl hS
  have hS_eq : α.real S = singularMass α β := by
    rw [singularMass_eq_singPart_real_univ, Measure.real, hαS]; rfl
  have hpart : α.real S + α.real Sᶜ = α.real Set.univ := by
    simpa using measureReal_add_measureReal_compl hS (μ := α)
  exact ⟨hacS, hS_eq, by linarith⟩

/-- A measurable `β`-null carrier `S` of `singPart α β` has `α.real S = singularMass α β`. -/
theorem measureReal_carrier_eq_singularMass {α β : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {S : Set 𝓧} (hS : MeasurableSet S)
    (hβS : β S = 0) (hsingSc : singPart α β Sᶜ = 0) :
    α.real S = singularMass α β :=
  (carrier_splits_mass hS hβS hsingSc).2.1

/-- On the complement of a measurable `β`-null carrier `S` of `singPart α β`,
`α.real Sᶜ = α.real Set.univ - singularMass α β`. -/
theorem measureReal_compl_carrier_eq_sub_singularMass {α β : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {S : Set 𝓧} (hS : MeasurableSet S)
    (hβS : β S = 0) (hsingSc : singPart α β Sᶜ = 0) :
    α.real Sᶜ = α.real Set.univ - singularMass α β :=
  (carrier_splits_mass hS hβS hsingSc).2.2

/-- Every `β`-null set has `α`-mass at most `singularMass α β`. -/
theorem measureReal_le_singularMass_of_null {α β : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {A : Set 𝓧} (hβA : β A = 0) :
    α.real A ≤ singularMass α β := by
  have hαA : α A = singPart α β A := by
    conv_lhs => rw [eq_acPart_add_singPart α β, add_apply, acPart_apply_eq_zero_of_null hβA,
      zero_add]
  rw [singularMass_eq_singPart_real_univ, Measure.real, hαA]
  exact ENNReal.toReal_mono (measure_ne_top (singPart α β) Set.univ) (measure_mono (subset_univ A))

/-- `singularMass α β` attains the maximum of `α.real A` over measurable `β`-null sets `A`. -/
theorem isGreatest_null_measureReal (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    IsGreatest ((fun A : Set 𝓧 ↦ α.real A) '' {A : Set 𝓧 | MeasurableSet A ∧ β A = 0})
      (singularMass α β) := by
  obtain ⟨S, hS, hβS, hsingSc⟩ := exists_carrier_singPart α β
  refine ⟨⟨S, ⟨hS, hβS⟩, measureReal_carrier_eq_singularMass hS hβS hsingSc⟩, ?_⟩
  rintro _ ⟨A, ⟨_, hβA⟩, rfl⟩
  exact measureReal_le_singularMass_of_null hβA

/-- **Largest mass hidden on a `β`-null set**:
`singularMass α β = sSup ((fun A ↦ α.real A) '' {A | MeasurableSet A ∧ β A = 0})`. -/
theorem singularMass_eq_sSup_null (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β =
      sSup ((fun A : Set 𝓧 ↦ α.real A) '' {A : Set 𝓧 | MeasurableSet A ∧ β A = 0}) :=
  (isGreatest_null_measureReal α β).csSup_eq.symm

/-- **Null set of the reversed density**: for any measurable `g : 𝓧 → ℝ≥0∞` satisfying
`acPart β α = α.withDensity g`, `singularMass α β = α.real {x | g x = 0}`. -/
theorem singularMass_eq_real_reversed_density_eq_zero {α β : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {g : 𝓧 → ℝ≥0∞} (hg : Measurable g)
    (hden : acPart β α = α.withDensity g) :
    singularMass α β = α.real {x : 𝓧 | g x = 0} := by
  set Z : Set 𝓧 := {x : 𝓧 | g x = 0}
  have hZ : MeasurableSet Z := hg (measurableSet_singleton 0)
  obtain ⟨S', hS', hαS', hsingS'c⟩ := exists_carrier_singPart β α
  have hadd : α = α.restrict Zᶜ + α.restrict Z :=
    (Measure.restrict_add_restrict_compl hZ).symm.trans (add_comm _ _)
  have hac : α.restrict Zᶜ ≪ β := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hβA ↦ ?_
    have hdenA : ∫⁻ x in A, g x ∂α = 0 := by
      rw [← withDensity_apply g hA, ← hden]
      exact le_antisymm ((acPart_le β α A).trans hβA.le) zero_le
    have hae : g =ᵐ[α.restrict A] 0 := (lintegral_eq_zero_iff hg).mp hdenA
    have hnull : (α.restrict A) Zᶜ = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply hZ.compl] at hnull
    rwa [Measure.restrict_apply hA, inter_comm]
  have hsg : ∃ E : Set 𝓧, MeasurableSet E ∧ β E = 0 ∧ (α.restrict Z) Eᶜ = 0 := by
    refine ⟨Z \ S', hZ.diff hS', ?_, ?_⟩
    · have hβ_ac : acPart β α (Z \ S') = 0 := by
        rw [hden, withDensity_apply g (hZ.diff hS'),
          setLIntegral_congr_fun (hZ.diff hS') fun _ hx ↦ hx.1, lintegral_zero]
      have hβ_sg : singPart β α (Z \ S') = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hsingS'c
      conv_lhs => rw [eq_acPart_add_singPart β α, add_apply, hβ_ac, hβ_sg, zero_add]
    · rw [Measure.restrict_apply (hZ.diff hS').compl,
        show (Z \ S')ᶜ ∩ Z = Z ∩ S' by ext x; simp; tauto]
      exact measure_mono_null Set.inter_subset_right hαS'
  obtain ⟨-, hsg_eq⟩ := eq_acPart_and_singPart_of_add hadd hac hsg
  rw [singularMass_eq_singPart_real_univ, ← hsg_eq, measureReal_restrict_apply_univ Z]

/-- Specialization of `singularMass_eq_real_reversed_density_eq_zero` to `ℝ≥0`-valued
densities `g : 𝓧 → ℝ≥0`. -/
theorem singularMass_eq_real_reversed_nnreal_density_eq_zero {α β : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {g : 𝓧 → ℝ≥0} (hg : Measurable g)
    (hden : acPart β α = α.withDensity fun x ↦ (g x : ℝ≥0∞)) :
    singularMass α β = α.real {x : 𝓧 | g x = 0} := by
  have h := singularMass_eq_real_reversed_density_eq_zero hg.coe_nnreal_ennreal hden
  simpa only [ENNReal.coe_eq_zero] using h

/-- Lower bound for total variation distance to any `β`-absolutely continuous finite measure. -/
theorem singularMass_le_supTVDist_of_ac {α β γ : Measure 𝓧}
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ] (hγβ : γ ≪ β) :
    singularMass α β ≤ supTVDist α γ := by
  obtain ⟨S, hS, hβS, hsingSc⟩ := exists_carrier_singPart α β
  have hγS : γ.real S = 0 := by simp [Measure.real, hγβ hβS]
  calc
    singularMass α β = α.real S := (measureReal_carrier_eq_singularMass hS hβS hsingSc).symm
    _ = α.real S - γ.real S := by rw [hγS, sub_zero]
    _ ≤ |α.real S - γ.real S| := le_abs_self _
    _ ≤ supTVDist α γ := abs_measureReal_sub_le_supTVDist α γ hS

/-- `acPart α β` attains the infimum distance `singularMass α β` to `β`-absolutely continuous
finite measures. -/
theorem supTVDist_acPart_eq_singularMass (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    supTVDist α (acPart α β) = singularMass α β := by
  refine le_antisymm ?_ (singularMass_le_supTVDist_of_ac (acPart_absolutelyContinuous α β))
  refine supTVDist_le_iff.mpr fun A _ ↦ ?_
  have hdiff : α.real A - (acPart α β).real A = (singPart α β).real A := by
    have hαA : α.real A = (acPart α β).real A + (singPart α β).real A := by
      conv_lhs => rw [eq_acPart_add_singPart α β]
      exact measureReal_add_apply (acPart α β) (singPart α β) A
    rw [hαA]
    ring
  rw [hdiff, abs_of_nonneg measureReal_nonneg, singularMass_eq_singPart_real_univ]
  exact measureReal_le_of_le' le_rfl _ |>.trans
    (ENNReal.toReal_mono (measure_ne_top (singPart α β) Set.univ) (measure_mono (subset_univ A)))

/-- `singularMass α β` is the minimum of `supTVDist α γ` over finite measures `γ ≪ β`. -/
theorem isLeast_supTVDist_ac_finite (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    IsLeast ((fun γ : Measure 𝓧 ↦ supTVDist α γ) ''
      {γ : Measure 𝓧 | IsFiniteMeasure γ ∧ γ ≪ β}) (singularMass α β) := by
  refine ⟨⟨acPart α β, ⟨inferInstance, acPart_absolutelyContinuous α β⟩,
    supTVDist_acPart_eq_singularMass α β⟩, ?_⟩
  rintro _ ⟨γ, ⟨hγ_fin, hγβ⟩, rfl⟩
  let _ := hγ_fin
  exact singularMass_le_supTVDist_of_ac hγβ

/-- **Distance to finite measures with a density**:
`singularMass α β = sInf ((fun γ ↦ supTVDist α γ) '' {γ | IsFiniteMeasure γ ∧ γ ≪ β})`. -/
theorem singularMass_eq_sInf_supTVDist_finite (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β = sInf ((fun γ : Measure 𝓧 ↦ supTVDist α γ) ''
      {γ : Measure 𝓧 | IsFiniteMeasure γ ∧ γ ≪ β}) :=
  (isLeast_supTVDist_ac_finite α β).csInf_eq.symm

/-- For probability measures `α` and `β`, there is a `β`-absolutely continuous probability measure
`γ` realizing `supTVDist α γ = singularMass α β`. -/
theorem exists_prob_ac_supTVDist_eq_singularMass (α β : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    ∃ γ : Measure 𝓧, IsProbabilityMeasure γ ∧ γ ≪ β ∧ supTVDist α γ = singularMass α β := by
  set s : ℝ := singularMass α β
  have hs_le : s ≤ 1 := singularMass_le_one α β
  rcases eq_or_lt_of_le hs_le with hs1 | hs_lt
  · refine ⟨β, inferInstance, Measure.AbsolutelyContinuous.rfl, le_antisymm ?_ ?_⟩
    · exact hs1 ▸ supTVDist_le_one α β
    · exact singularMass_le_supTVDist_of_ac Measure.AbsolutelyContinuous.rfl
  · have hpos : 0 < 1 - s := sub_pos.mpr hs_lt
    have hs_nn : 0 ≤ s := singularMass_nonneg α β
    have hac_mass : (acPart α β).real Set.univ = 1 - s := by
      have h := singularMass_eq_univ_sub_acPart α β
      rw [probReal_univ] at h
      linarith
    set γ : Measure 𝓧 := ENNReal.ofReal (1 - s)⁻¹ • acPart α β
    have hγ_prob : IsProbabilityMeasure γ := ⟨by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, hac_mass,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
        ENNReal.ofReal_one]⟩
    have hγ_ac : γ ≪ β := (acPart_absolutelyContinuous α β).smul_left _
    refine ⟨γ, hγ_prob, hγ_ac, le_antisymm ?_ (singularMass_le_supTVDist_of_ac hγ_ac)⟩
    refine supTVDist_le_iff.mpr fun A _ ↦ ?_
    have hγA : γ.real A = (1 - s)⁻¹ * (acPart α β).real A := by
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
    have hdiff : α.real A - γ.real A =
        (singPart α β).real A - (s / (1 - s)) * (acPart α β).real A := by
      have hαA : α.real A = (acPart α β).real A + (singPart α β).real A := by
        conv_lhs => rw [eq_acPart_add_singPart α β]
        exact measureReal_add_apply (acPart α β) (singPart α β) A
      rw [hαA, hγA]
      field_simp [hpos.ne']
      ring
    have hsg_le : (singPart α β).real A ≤ s := by
      rw [show s = (singPart α β).real Set.univ from singularMass_eq_singPart_real_univ α β]
      exact ENNReal.toReal_mono (measure_ne_top (singPart α β) Set.univ)
        (measure_mono (subset_univ A))
    have hac_le : (acPart α β).real A ≤ 1 - s := by
      rw [← hac_mass]
      exact ENNReal.toReal_mono (measure_ne_top (acPart α β) Set.univ)
        (measure_mono (subset_univ A))
    have hterm_le : (s / (1 - s)) * (acPart α β).real A ≤ s := by
      have h1 : (s / (1 - s)) * (acPart α β).real A ≤ (s / (1 - s)) * (1 - s) :=
        mul_le_mul_of_nonneg_left hac_le (div_nonneg hs_nn hpos.le)
      rwa [div_mul_cancel₀ s hpos.ne'] at h1
    have hsg_nn : 0 ≤ (singPart α β).real A := measureReal_nonneg
    have hterm_nn : 0 ≤ (s / (1 - s)) * (acPart α β).real A :=
      mul_nonneg (div_nonneg hs_nn hpos.le) measureReal_nonneg
    rw [hdiff, abs_le]
    constructor <;> linarith

/-- `singularMass α β` is the minimum of `supTVDist α γ` over probability measures `γ ≪ β`. -/
theorem isLeast_supTVDist_ac_prob (α β : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    IsLeast ((fun γ : Measure 𝓧 ↦ supTVDist α γ) ''
      {γ : Measure 𝓧 | IsProbabilityMeasure γ ∧ γ ≪ β}) (singularMass α β) := by
  obtain ⟨γ, hγ_prob, hγ_ac, hγ_eq⟩ := exists_prob_ac_supTVDist_eq_singularMass α β
  refine ⟨⟨γ, ⟨hγ_prob, hγ_ac⟩, hγ_eq⟩, ?_⟩
  rintro _ ⟨γ', ⟨hγ'_prob, hγ'β⟩, rfl⟩
  let _ := hγ'_prob
  exact singularMass_le_supTVDist_of_ac hγ'β

/-- **Distance to probability laws with a density**:
`singularMass α β = sInf ((fun γ ↦ supTVDist α γ) '' {γ | IsProbabilityMeasure γ ∧ γ ≪ β})`. -/
theorem singularMass_eq_sInf_supTVDist_prob (α β : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    singularMass α β = sInf ((fun γ : Measure 𝓧 ↦ supTVDist α γ) ''
      {γ : Measure 𝓧 | IsProbabilityMeasure γ ∧ γ ≪ β}) :=
  (isLeast_supTVDist_ac_prob α β).csInf_eq.symm

/-- `singularMass α β = 0` if and only if `α ≪ β`. -/
theorem singularMass_eq_zero_iff (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β = 0 ↔ α ≪ β := by
  rw [singularMass_eq_singPart_real_univ, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
    singPart, Measure.singularPart_eq_zero]

/-- `singularMass α β = α.real Set.univ` if and only if `α ⟂ₘ β`. -/
theorem singularMass_eq_univ_iff (α β : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    singularMass α β = α.real Set.univ ↔ α ⟂ₘ β := by
  rw [singularMass_eq_univ_sub_acPart]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (acPart α β).real Set.univ = 0 := by linarith
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero, acPart] at h0
    exact (Measure.withDensity_rnDeriv_eq_zero α β).mp h0
  · have h0 : acPart α β = 0 := (Measure.withDensity_rnDeriv_eq_zero α β).mpr h
    simp [h0]

/-- For a probability measure `α`, `singularMass α β = 1` if and only if `α ⟂ₘ β`. -/
theorem singularMass_eq_one_iff (α β : Measure 𝓧)
    [IsProbabilityMeasure α] [IsFiniteMeasure β] :
    singularMass α β = 1 ↔ α ⟂ₘ β := by
  simpa using singularMass_eq_univ_iff α β

end SingularMassDescriptions

/-! ### Total Variation Splitting and Necessity -/

section TotalVariationSplitting

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Exact splitting of `supTVDist α ρ` into `singularMass α ρ` and the positive Jordan excess
of `acPart α ρ - ρ`. -/
theorem supTVDist_eq_singularMass_add_posPart (α ρ : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure ρ] :
    supTVDist α ρ = singularMass α ρ +
      ((acPart α ρ).toSignedMeasure - ρ.toSignedMeasure).toJordanDecomposition.posPart.real
        Set.univ := by
  set h : SignedMeasure 𝓧 := α.toSignedMeasure - ρ.toSignedMeasure
  set s₂ : SignedMeasure 𝓧 := (acPart α ρ).toSignedMeasure - ρ.toSignedMeasure
  have hh_univ : h Set.univ = 0 := by
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  have htv : supTVDist α ρ = h.toJordanDecomposition.posPart.real Set.univ := by
    rw [supTVDist_eq_signedSupNorm_sub, posPart_real_univ_eq_signedSupNorm hh_univ]
  have hh_split : h = (singPart α ρ).toSignedMeasure + s₂ := by
    ext A hA
    simp only [h, s₂, _root_.add_apply, _root_.sub_apply,
      Measure.toSignedMeasure_apply_measurable hA]
    have hαA : α.real A = (acPart α ρ).real A + (singPart α ρ).real A := by
      conv_lhs => rw [eq_acPart_add_singPart α ρ]
      exact measureReal_add_apply (acPart α ρ) (singPart α ρ) A
    rw [hαA]
    ring
  obtain ⟨S, hS, hρS, hsingSc⟩ := exists_carrier_singPart α ρ
  have hs₂_zero_sub : ∀ A : Set 𝓧, MeasurableSet A → A ⊆ S → s₂ A = 0 := fun A hA hAS ↦ by
    have hρA : ρ A = 0 := measure_mono_null hAS hρS
    have hacA : acPart α ρ A = 0 := acPart_absolutelyContinuous α ρ hρA
    rw [Measure.toSignedMeasure_sub_apply hA, Measure.real, Measure.real, hacA, hρA]
    simp
  have hs₂_negS : s₂.toJordanDecomposition.negPart S = 0 := by
    obtain ⟨E, hE, -, -, hposE, hnegEc, -, -⟩ := exists_hahnSet s₂
    have hSE : s₂.toJordanDecomposition.negPart (S ∩ E) = 0 := by
      rw [hnegEc, Measure.restrict_apply (hS.inter hE), inter_assoc, inter_compl_self, inter_empty,
        measure_empty]
    have hSEc : s₂.toJordanDecomposition.negPart (S ∩ Eᶜ) = 0 := by
      have hposSEc : s₂.toJordanDecomposition.posPart (S ∩ Eᶜ) = 0 := by
        rw [hposE, Measure.restrict_apply (hS.inter hE.compl), inter_assoc, compl_inter_self,
          inter_empty, measure_empty]
      have hs₂SEc : s₂ (S ∩ Eᶜ) = 0 :=
        hs₂_zero_sub (S ∩ Eᶜ) (hS.inter hE.compl) Set.inter_subset_left
      rw [s₂.apply_eq_posPart_real_sub_negPart_real (hS.inter hE.compl), Measure.real, Measure.real,
        hposSEc, ENNReal.toReal_zero, zero_sub, neg_eq_zero, ENNReal.toReal_eq_zero_iff] at hs₂SEc
      exact hs₂SEc.resolve_right (measure_ne_top _ _)
    rw [← measure_inter_add_sdiff S hE, Set.sdiff_eq, hSE, hSEc, zero_add]
  have hsing_ms : singPart α ρ ⟂ₘ s₂.toJordanDecomposition.negPart :=
    ⟨Sᶜ, hS.compl, hsingSc, by simpa only [compl_compl] using hs₂_negS⟩
  set j : JordanDecomposition 𝓧 :=
    { posPart := singPart α ρ + s₂.toJordanDecomposition.posPart
      negPart := s₂.toJordanDecomposition.negPart
      mutuallySingular := hsing_ms.add_left s₂.toJordanDecomposition.mutuallySingular }
  have hj_eq : j.toSignedMeasure = h := by
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_add, add_sub_assoc,
      ← JordanDecomposition.toSignedMeasure, s₂.toSignedMeasure_toJordanDecomposition, ← hh_split]
  have hj_uniq : h.toJordanDecomposition = j :=
    JordanDecomposition.toSignedMeasure_injective
      (h.toSignedMeasure_toJordanDecomposition.trans hj_eq.symm)
  rw [htv, hj_uniq, singularMass_eq_singPart_real_univ]
  exact measureReal_add_apply (singPart α ρ) s₂.toJordanDecomposition.posPart Set.univ

/-- Symmetric exact splitting of `supTVDist α ρ` into `singularMass ρ α` and the positive Jordan
excess of `acPart ρ α - α`. -/
theorem supTVDist_eq_singularMass_add_posPart_symm (α ρ : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure ρ] :
    supTVDist α ρ = singularMass ρ α +
      ((acPart ρ α).toSignedMeasure - α.toSignedMeasure).toJordanDecomposition.posPart.real
        Set.univ := by
  rw [supTVDist_comm, supTVDist_eq_singularMass_add_posPart]

/-- `singularMass α ρ ≤ supTVDist α ρ` for probability measures `α` and `ρ`. -/
theorem singularMass_le_supTVDist_left (α ρ : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure ρ] :
    singularMass α ρ ≤ supTVDist α ρ := by
  rw [supTVDist_eq_singularMass_add_posPart]
  exact le_add_of_nonneg_right measureReal_nonneg

/-- `singularMass ρ α ≤ supTVDist α ρ` for probability measures `α` and `ρ`. -/
theorem singularMass_le_supTVDist_right (α ρ : Measure 𝓧)
    [IsProbabilityMeasure α] [IsProbabilityMeasure ρ] :
    singularMass ρ α ≤ supTVDist α ρ := by
  rw [supTVDist_comm]
  exact singularMass_le_supTVDist_left ρ α

/-- Total variation convergence `supTVDist ((T ^ n) x) π → 0` forces both singular masses
`singularMass ((T ^ n) x) π` and `singularMass π ((T ^ n) x)` to vanish in the limit. -/
theorem tendsto_singularMass_of_tendsto_supTVDist (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (π : Measure 𝓧) [IsProbabilityMeasure π] (x : 𝓧)
    (hconv : Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0) :=
  ⟨squeeze_zero (fun _ ↦ singularMass_nonneg _ _) (fun _ ↦ singularMass_le_supTVDist_left _ _)
      hconv,
    squeeze_zero (fun _ ↦ singularMass_nonneg _ _) (fun _ ↦ singularMass_le_supTVDist_right _ _)
      hconv⟩

/-- Total variation convergence `supTVDist ((T ^ n) ∘ₘ μ) π → 0` forces both singular masses
along `(T ^ n) ∘ₘ μ` to vanish in the limit. -/
theorem tendsto_singularMass_comp_of_tendsto_supTVDist (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (π μ : Measure 𝓧) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hconv : Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)) atTop (𝓝 0) :=
  ⟨squeeze_zero (fun _ ↦ singularMass_nonneg _ _) (fun _ ↦ singularMass_le_supTVDist_left _ _)
      hconv,
    squeeze_zero (fun _ ↦ singularMass_nonneg _ _) (fun _ ↦ singularMass_le_supTVDist_right _ _)
      hconv⟩

end TotalVariationSplitting

/-! ### Propagation, Monotonicity, and Self-Improvement -/

section PropagationAndMonotonicity

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem kernel_pow_add_apply (T : Kernel 𝓧 𝓧) (k m : ℕ) (x : 𝓧) :
    (T ^ (k + m) : Kernel 𝓧 𝓧) x = (T ^ k : Kernel 𝓧 𝓧) ∘ₘ ((T ^ m : Kernel 𝓧 𝓧) x) := by
  rw [ProbabilityTheory.Kernel.pow_add, ProbabilityTheory.Kernel.comp_apply]

private theorem kernel_pow_succ_comp (T : Kernel 𝓧 𝓧) (n : ℕ) (μ : Measure 𝓧) :
    (T ^ (n + 1) : Kernel 𝓧 𝓧) ∘ₘ μ = T ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
  rw [Nat.add_comm n 1, ProbabilityTheory.Kernel.pow_add, pow_one, ← Measure.comp_assoc]

/-- Absolute continuity with respect to an invariant measure `π` propagates forward under `T`. -/
theorem ac_comp_of_invariant {T : Kernel 𝓧 𝓧} {π ν : Measure 𝓧} (hπ : T.Invariant π)
    (hν : ν ≪ π) : (T ∘ₘ ν) ≪ π := by
  rw [← hπ.def]
  exact hν.comp_right T

/-- Domination of an invariant measure `π` propagates forward under `T`. -/
theorem invariant_ac_comp {T : Kernel 𝓧 𝓧} {π ν : Measure 𝓧} (hπ : T.Invariant π)
    (hν : π ≪ ν) : π ≪ (T ∘ₘ ν) :=
  hπ.def ▸ hν.comp_right T

/-- Mutual absolute continuity with an invariant measure `π` propagates forward under `T`. -/
theorem mutualAbsCont_comp {T : Kernel 𝓧 𝓧} {π ν : Measure 𝓧} (hπ : T.Invariant π)
    (hν : MutuallyAbsolutelyContinuous ν π) : MutuallyAbsolutelyContinuous (T ∘ₘ ν) π :=
  ⟨ac_comp_of_invariant hπ hν.1, invariant_ac_comp hπ hν.2⟩

/-- Once `(T ^ m) x ≪ π` holds for an invariant measure `π`, it holds at every later time
`n ≥ m`. -/
theorem ac_pow_apply_of_le {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} (hπ : T.Invariant π) {x : 𝓧}
    {m : ℕ} (hm : (T ^ m : Kernel 𝓧 𝓧) x ≪ π) {n : ℕ} (hmn : m ≤ n) :
    (T ^ n : Kernel 𝓧 𝓧) x ≪ π := by
  rw [← Nat.sub_add_cancel hmn, kernel_pow_add_apply, ← (hπ.pow (n - m)).def]
  exact hm.comp_right (T ^ (n - m))

/-- Once `π ≪ (T ^ m) x` holds for an invariant measure `π`, it holds at every later time
`n ≥ m`. -/
theorem invariant_ac_pow_apply_of_le {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} (hπ : T.Invariant π) {x : 𝓧}
    {m : ℕ} (hm : π ≪ (T ^ m : Kernel 𝓧 𝓧) x) {n : ℕ} (hmn : m ≤ n) :
    π ≪ (T ^ n : Kernel 𝓧 𝓧) x := by
  rw [← Nat.sub_add_cancel hmn, kernel_pow_add_apply]
  exact (hπ.pow (n - m)).def ▸ (hm.comp_right (T ^ (n - m)))

/-- Once `(T ^ m) x` and `π` are mutually absolutely continuous, the same holds for all
`n ≥ m`. -/
theorem mutualAbsCont_pow_apply_of_le {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} (hπ : T.Invariant π)
    {x : 𝓧} {m : ℕ} (hm : MutuallyAbsolutelyContinuous ((T ^ m : Kernel 𝓧 𝓧) x) π) {n : ℕ}
    (hmn : m ≤ n) :
    MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π :=
  ⟨ac_pow_apply_of_le hπ hm.1 hmn, invariant_ac_pow_apply_of_le hπ hm.2 hmn⟩

/-- **Self-improvement (set inclusion)**: `{x | (T ^ n) x ~ π} ⊆ {x | (T ^ (n + 1)) x ~ π}`. -/
theorem mutualAbsCont_pow_subset_succ {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} (hπ : T.Invariant π)
    (n : ℕ) :
    {x : 𝓧 | MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π} ⊆
      {x : 𝓧 | MutuallyAbsolutelyContinuous ((T ^ (n + 1) : Kernel 𝓧 𝓧) x) π} :=
  fun _ hx ↦ mutualAbsCont_pow_apply_of_le hπ hx (Nat.le_succ n)

/-- **Self-improvement (eventual persistence)**: if every state reaches mutual absolute continuity
with `π` at some positive time `n ≥ 1`, then from every state `x` there is `n₀ ≥ 1` such that
`(T ^ n) x ~ π` for all `n ≥ n₀`. -/
theorem eventually_mutualAbsCont_of_exists {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} (hπ : T.Invariant π)
    (h : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π) :
    ∀ x : 𝓧, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n ≥ n₀, MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π := by
  intro x
  obtain ⟨n₀, hn₀, hmut⟩ := h x
  exact ⟨n₀, hn₀, fun n hmn ↦ mutualAbsCont_pow_apply_of_le hπ hmut hmn⟩

/-- Monotonicity of `singularMass` in the first measure:
`σ ≤ α → singularMass σ π ≤ singularMass α π`. -/
theorem singularMass_mono_left {σ α π : Measure 𝓧} [IsFiniteMeasure α] [IsFiniteMeasure π]
    (hσα : σ ≤ α) : singularMass σ π ≤ singularMass α π := by
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le α hσα
  obtain ⟨S, hS, hπS, hsingSc⟩ := exists_carrier_singPart α π
  set β : Measure 𝓧 := σ.restrict Sᶜ
  have hβσ : β ≤ σ := Measure.restrict_le_self
  have hβπ : β ≪ π := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_
    have hacA : acPart α π A = 0 := acPart_absolutelyContinuous α π hπA
    have hα_diff : α (A \ S) = 0 := by
      have hac_diff : acPart α π (A \ S) = 0 :=
        measure_mono_null Set.sdiff_subset hacA
      have hsg_diff : singPart α π (A \ S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hsingSc
      conv_lhs => rw [eq_acPart_add_singPart α π, add_apply, hac_diff, hsg_diff, zero_add]
    have hβA : β A ≤ α (A \ S) := by
      rw [Measure.restrict_apply hA, ← Set.sdiff_eq]
      exact hσα (A \ S)
    exact le_antisymm (hβA.trans hα_diff.le) zero_le
  have hmem : β.real Set.univ ∈ singularMassAdmissible σ π := ⟨β, ⟨hβσ, hβπ⟩, rfl⟩
  have hsup : β.real Set.univ ≤ sSup (singularMassAdmissible σ π) :=
    le_csSup (bddAbove_singularMassAdmissible σ π) hmem
  have hβ_univ : β.real Set.univ = σ.real Sᶜ := measureReal_restrict_apply_univ Sᶜ
  have hσ_part : σ.real S + σ.real Sᶜ = σ.real Set.univ := by
    simpa using measureReal_add_measureReal_compl hS (μ := σ)
  have hσ_le : σ.real S ≤ α.real S := measureReal_le_of_le' hσα S
  have hαS : α.real S = singularMass α π :=
    measureReal_carrier_eq_singularMass hS hπS hsingSc
  rw [singularMass]
  linarith

/-- One-step contraction of `singularMass (· | π)` under a `π`-invariant Markov kernel `T`. -/
theorem singularMass_comp_le {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π α : Measure 𝓧}
    [IsFiniteMeasure α] (hπ : T.Invariant π) :
    singularMass (T ∘ₘ α) π ≤ singularMass α π := by
  have hcomp_univ : (T ∘ₘ α).real Set.univ = α.real Set.univ := by
    rw [Measure.real, Measure.real, Measure.bind_apply MeasurableSet.univ T.aemeasurable]
    simp
  have hsub : singularMassAdmissible α π ⊆ singularMassAdmissible (T ∘ₘ α) π := by
    rintro _ ⟨β, ⟨hβα, hβπ⟩, rfl⟩
    refine ⟨T ∘ₘ β, ⟨Measure.le_iff.mpr fun A hA ↦ ?_, ac_comp_of_invariant hπ hβπ⟩, ?_⟩
    · rw [Measure.bind_apply hA T.aemeasurable, Measure.bind_apply hA T.aemeasurable]
      exact lintegral_mono' hβα le_rfl
    · dsimp only
      rw [Measure.real, Measure.real, Measure.bind_apply MeasurableSet.univ T.aemeasurable]
      simp
  have hsup : sSup (singularMassAdmissible α π) ≤ sSup (singularMassAdmissible (T ∘ₘ α) π) :=
    csSup_le_csSup (bddAbove_singularMassAdmissible (T ∘ₘ α) π)
      (nonempty_singularMassAdmissible α π) hsub
  rw [singularMass, singularMass, hcomp_univ]
  linarith

/-- Along an invariant Markov chain, `n ↦ singularMass ((T ^ n) ∘ₘ μ) π` is non-increasing. -/
theorem antitone_singularMass_comp_pow (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {π : Measure 𝓧}
    (hπ : T.Invariant π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Antitone fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [kernel_pow_succ_comp]
    exact singularMass_comp_le hπ

/-- One-step contraction of the reversed singular mass `singularMass π (·)` under a
`π`-invariant Markov kernel `T`. -/
theorem singularMass_target_comp_le {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π ν : Measure 𝓧}
    [IsFiniteMeasure π] [IsFiniteMeasure ν] (hπ : T.Invariant π) :
    singularMass π (T ∘ₘ ν) ≤ singularMass π ν := by
  set α' : Measure 𝓧 := acPart π ν
  have hcomp_le : T ∘ₘ α' ≤ π := by
    calc
      T ∘ₘ α' ≤ T ∘ₘ π := Measure.le_iff.mpr fun A hA ↦ by
        rw [Measure.bind_apply hA T.aemeasurable, Measure.bind_apply hA T.aemeasurable]
        exact lintegral_mono' (acPart_le π ν) le_rfl
      _ = π := hπ.def
  have hcomp_ac : T ∘ₘ α' ≪ T ∘ₘ ν := (acPart_absolutelyContinuous π ν).comp_right T
  have hcomp_univ : (T ∘ₘ α').real Set.univ = α'.real Set.univ := by
    rw [Measure.real, Measure.real, Measure.bind_apply MeasurableSet.univ T.aemeasurable]
    simp
  have hsup : (T ∘ₘ α').real Set.univ ≤ sSup (singularMassAdmissible π (T ∘ₘ ν)) :=
    le_csSup (bddAbove_singularMassAdmissible π (T ∘ₘ ν)) ⟨T ∘ₘ α', ⟨hcomp_le, hcomp_ac⟩, rfl⟩
  have hα'_univ : α'.real Set.univ = π.real Set.univ - singularMass π ν := by
    rw [singularMass_eq_univ_sub_acPart π ν]
    ring
  rw [singularMass]
  linarith

/-- For every initial state `x : 𝓧`, `n ↦ singularMass π ((T ^ n) x)` is non-increasing. -/
theorem antitone_singularMass_target_pow_apply (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) (x : 𝓧) :
    Antitone fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Nat.add_comm n 1, kernel_pow_add_apply, pow_one]
    exact singularMass_target_comp_le hπ

end PropagationAndMonotonicity

/-! ### Density of the Absolutely Continuous Part -/

section DensityOfACPart

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The finite-valued nonnegative density `g_α(x) = (dα / dβ)(x).toNNReal` of `acPart α β` with
respect to `β`. -/
noncomputable def acDensity (α β : Measure 𝓧) (x : 𝓧) : ℝ≥0 :=
  (α.rnDeriv β x).toNNReal

theorem acDensity_def (α β : Measure 𝓧) (x : 𝓧) :
    acDensity α β x = (α.rnDeriv β x).toNNReal := rfl

/-- `acDensity α β` is a measurable `ℝ≥0`-valued function. -/
@[fun_prop]
theorem measurable_acDensity (α β : Measure 𝓧) : Measurable (acDensity α β) :=
  (Measure.measurable_rnDeriv α β).ennreal_toNNReal

/-- For a `σ`-finite measure `α`, `β.withDensity (acDensity α β)` equals `acPart α β`. -/
theorem withDensity_acDensity_eq_acPart (α β : Measure 𝓧) [SigmaFinite α] :
    β.withDensity (fun x ↦ (acDensity α β x : ℝ≥0∞)) = acPart α β := by
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top α β] with x hx
  exact ENNReal.coe_toNNReal hx.ne

/-- Every `σ`-finite measure `ν` admits a finite-valued `ℝ≥0` density for `acPart ν μ`. -/
theorem exists_nnreal_density_acPart (ν μ : Measure 𝓧) [SigmaFinite ν] :
    ∃ g : 𝓧 → ℝ≥0, Measurable g ∧ acPart ν μ = μ.withDensity (fun x ↦ (g x : ℝ≥0∞)) :=
  ⟨acDensity ν μ, measurable_acDensity ν μ, (withDensity_acDensity_eq_acPart ν μ).symm⟩

/-- On every measurable set `A`, `acPart α β A = ∫⁻ x in A, acDensity α β x ∂β`. -/
theorem acPart_apply_eq_setLIntegral_acDensity (α β : Measure 𝓧) [SigmaFinite α]
    {A : Set 𝓧} (hA : MeasurableSet A) :
    acPart α β A = ∫⁻ x in A, (acDensity α β x : ℝ≥0∞) ∂β := by
  rw [← withDensity_acDensity_eq_acPart α β, withDensity_apply _ hA]

/-- On every measurable set `A`, `(acPart α β).real A = ∫ x in A, (acDensity α β x : ℝ) ∂β`. -/
theorem acPart_real_apply_eq_setIntegral_acDensity (α β : Measure 𝓧) [IsFiniteMeasure α]
    {A : Set 𝓧} (hA : MeasurableSet A) :
    (acPart α β).real A = ∫ x in A, (acDensity α β x : ℝ) ∂β := by
  have hlin := integral_toReal (μ := β.restrict A)
    (measurable_acDensity α β).coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
  simp only [ENNReal.coe_toReal] at hlin
  rw [Measure.real, acPart_apply_eq_setLIntegral_acDensity α β hA, hlin]

/-- The reversed singular mass `singularMass π α` equals `π.real {x | acDensity α π x = 0}`. -/
theorem singularMass_eq_real_acDensity_eq_zero (α π : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure π] :
    singularMass π α = π.real {x : 𝓧 | acDensity α π x = 0} :=
  singularMass_eq_real_reversed_nnreal_density_eq_zero (measurable_acDensity α π)
    (withDensity_acDensity_eq_acPart α π).symm

/-- `π ≪ α` if and only if `acDensity α π > 0` `π`-almost everywhere. -/
theorem absolutelyContinuous_iff_ae_pos_acDensity (α π : Measure 𝓧)
    [IsFiniteMeasure α] [IsFiniteMeasure π] :
    π ≪ α ↔ ∀ᵐ x ∂π, 0 < acDensity α π x := by
  rw [← singularMass_eq_zero_iff π α, singularMass_eq_real_acDensity_eq_zero α π,
    measureReal_eq_zero_iff, ae_iff]
  simp [pos_iff_ne_zero]

end DensityOfACPart

/-! ### Truncation of an Absolutely Continuous Density -/

section TruncationLemma

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Truncation lemma**: every `π`-absolutely continuous probability measure `ν` can be
approximated within any `ε ∈ (0, 1)` in total variation by a probability measure `ρ ≤ M • π` for
some constant `M ≥ 1`. -/
theorem exists_dominated_prob_supTVDist_le {π ν : Measure 𝓧}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (hν : ν ≪ π)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
      ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ν ρ ≤ ε := by
  set f : 𝓧 → ℝ≥0∞ := ν.rnDeriv π
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν π
  have hf_fin : ∀ᵐ x ∂π, f x < ⊤ := Measure.rnDeriv_lt_top ν π
  have hν_eq : π.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν π hν
  have hf_int : ∫⁻ x, f x ∂π = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply f MeasurableSet.univ, hν_eq, measure_univ]
  set fTrunc : ℕ → 𝓧 → ℝ≥0∞ := fun n x ↦ min (f x) ((n : ℝ≥0∞) + 1)
  have hfTrunc_meas : ∀ n : ℕ, Measurable (fTrunc n) := fun n ↦
    hf_meas.min measurable_const
  set c : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, fTrunc n x ∂π
  have hc_le_one : ∀ n : ℕ, c n ≤ 1 := fun n ↦
    (lintegral_mono fun _ ↦ min_le_left _ _).trans_eq hf_int
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    have hmono : ∀ᵐ x ∂π, Monotone (fun n ↦ fTrunc n x) :=
      Eventually.of_forall fun x m n hmn ↦
        min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hmn) 1)
    have hpt : ∀ᵐ x ∂π, Tendsto (fun n ↦ fTrunc n x) atTop (𝓝 (f x)) := by
      filter_upwards [hf_fin] with x hx
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx.ne
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : f x ≤ (n : ℝ≥0∞) + 1 :=
        hN.le.trans ((Nat.cast_le.mpr hn).trans le_self_add)
      exact min_eq_left hle
    simpa only [hf_int] using lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hfTrunc_meas n).aemeasurable) hmono hpt
  have hlt1 : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp hc_tendsto).1 (ENNReal.ofReal (1 - ε)) hlt1).exists
  set c₀ : ℝ≥0∞ := c n₀
  have hc₀_pos : 0 < c₀ := (ENNReal.ofReal_pos.mpr (by linarith)).trans hn₀
  have hc₀_le : c₀ ≤ 1 := hc_le_one n₀
  have hc₀_ne_top : c₀ ≠ ⊤ := (hc₀_le.trans_lt ENNReal.one_lt_top).ne
  set M₀ : ℝ := (n₀ : ℝ) + 1
  have hM₀_ge : 1 ≤ M₀ := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hM₀_eq : ENNReal.ofReal M₀ = (n₀ : ℝ≥0∞) + 1 := by
    dsimp [M₀]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n₀) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  set fTilde : 𝓧 → ℝ≥0∞ := fun x ↦ c₀⁻¹ * fTrunc n₀ x
  have hfTilde_meas : Measurable fTilde := (hfTrunc_meas n₀).const_mul c₀⁻¹
  have hfTilde_le_top : ∀ x : 𝓧, fTilde x < ⊤ := fun x ↦
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hc₀_pos)
      ((min_le_right _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n₀,
        ENNReal.one_lt_top⟩))
  have hfTilde_fin : ∀ᵐ x ∂π, fTilde x < ⊤ := Eventually.of_forall hfTilde_le_top
  have hfTilde_int : ∫⁻ x, fTilde x ∂π = 1 := by
    rw [lintegral_const_mul _ (hfTrunc_meas n₀)]
    exact ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_ne_top
  set ρ : Measure 𝓧 := π.withDensity fTilde
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_withDensity hfTilde_int
  have hc₀_real_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_ne_top
  have hc₀_real_le : c₀.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc₀_le
  set M : ℝ := M₀ / c₀.toReal
  have hM_ge : 1 ≤ M := hM₀_ge.trans (le_div_self (by positivity) hc₀_real_pos hc₀_real_le)
  have hM_eq : ENNReal.ofReal M = c₀⁻¹ * ENNReal.ofReal M₀ := by
    dsimp [M]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_real_pos.le),
      ENNReal.ofReal_inv_of_pos hc₀_real_pos, ENNReal.ofReal_toReal hc₀_ne_top]
  have hρ_dom : ρ ≤ ENNReal.ofReal M • π := Measure.le_iff.mpr fun A hA ↦ by
    rw [withDensity_apply fTilde hA, smul_apply, smul_eq_mul,
      ← setLIntegral_const A (ENNReal.ofReal M)]
    refine setLIntegral_mono' hA fun x _ ↦ ?_
    rw [hM_eq]
    exact mul_le_mul' le_rfl (hM₀_eq ▸ min_le_right _ _)
  have htv_eq : supTVDist ν ρ = (1 / 2 : ℝ) * ∫ x, |(f x).toReal - (fTilde x).toReal| ∂π := by
    rw [← hν_eq]
    exact supTVDist_withDensity_eq_half_integral_abs hf_meas hfTilde_meas hf_fin hfTilde_fin
      hf_int hfTilde_int
  have hf_intb : Integrable (fun x ↦ (f x).toReal) π :=
    integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable (by simp [hf_int])
  have hfTrunc_intb : Integrable (fun x ↦ (fTrunc n₀ x).toReal) π :=
    integrable_toReal_of_lintegral_ne_top (hfTrunc_meas n₀).aemeasurable hc₀_ne_top
  have hfTilde_intb : Integrable (fun x ↦ (fTilde x).toReal) π :=
    integrable_toReal_of_lintegral_ne_top hfTilde_meas.aemeasurable (by simp [hfTilde_int])
  have hf_bochner : ∫ x, (f x).toReal ∂π = 1 := by
    rw [integral_toReal hf_meas.aemeasurable hf_fin, hf_int, ENNReal.toReal_one]
  have hfTrunc_bochner : ∫ x, (fTrunc n₀ x).toReal ∂π = c₀.toReal := by
    have hfin : ∀ᵐ x ∂π, fTrunc n₀ x < ⊤ := Eventually.of_forall fun x ↦
      (min_le_right _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n₀,
        ENNReal.one_lt_top⟩)
    rw [integral_toReal (hfTrunc_meas n₀).aemeasurable hfin]
  have hfTilde_bochner : ∫ x, (fTilde x).toReal ∂π = 1 := by
    rw [integral_toReal hfTilde_meas.aemeasurable hfTilde_fin, hfTilde_int, ENNReal.toReal_one]
  have habs_intb : Integrable (fun x ↦ |(f x).toReal - (fTilde x).toReal|) π :=
    (hf_intb.sub hfTilde_intb).abs
  have hae_le : ∀ᵐ x ∂π, |(f x).toReal - (fTilde x).toReal| ≤
      ((f x).toReal - (fTrunc n₀ x).toReal) + ((fTilde x).toReal - (fTrunc n₀ x).toReal) := by
    filter_upwards [hf_fin] with x hfx
    have h1 : (fTrunc n₀ x).toReal ≤ (f x).toReal :=
      ENNReal.toReal_mono hfx.ne (min_le_left _ _)
    have h2 : (fTrunc n₀ x).toReal ≤ (fTilde x).toReal := by
      refine ENNReal.toReal_mono (hfTilde_le_top x).ne ?_
      have hinv_ge : 1 ≤ c₀⁻¹ := ENNReal.one_le_inv.mpr hc₀_le
      simpa using mul_le_mul' hinv_ge (le_refl (fTrunc n₀ x))
    calc
      |(f x).toReal - (fTilde x).toReal|
          ≤ |(f x).toReal - (fTrunc n₀ x).toReal| + |(fTrunc n₀ x).toReal - (fTilde x).toReal| :=
        abs_sub_le _ _ _
      _ = ((f x).toReal - (fTrunc n₀ x).toReal) + ((fTilde x).toReal - (fTrunc n₀ x).toReal) := by
        rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
  have hsub1 : Integrable (fun x ↦ (f x).toReal - (fTrunc n₀ x).toReal) π :=
    hf_intb.sub hfTrunc_intb
  have hsub2 : Integrable (fun x ↦ (fTilde x).toReal - (fTrunc n₀ x).toReal) π :=
    hfTilde_intb.sub hfTrunc_intb
  have hint_le : ∫ x, |(f x).toReal - (fTilde x).toReal| ∂π ≤ 2 * (1 - c₀.toReal) := by
    calc
      ∫ x, |(f x).toReal - (fTilde x).toReal| ∂π
          ≤ ∫ x, (((f x).toReal - (fTrunc n₀ x).toReal) +
              ((fTilde x).toReal - (fTrunc n₀ x).toReal)) ∂π :=
        integral_mono_ae habs_intb (hsub1.add hsub2) hae_le
      _ = (∫ x, (f x).toReal ∂π - ∫ x, (fTrunc n₀ x).toReal ∂π) +
            (∫ x, (fTilde x).toReal ∂π - ∫ x, (fTrunc n₀ x).toReal ∂π) := by
        rw [integral_add hsub1 hsub2, integral_sub hf_intb hfTrunc_intb,
          integral_sub hfTilde_intb hfTrunc_intb]
      _ = 2 * (1 - c₀.toReal) := by rw [hf_bochner, hfTrunc_bochner, hfTilde_bochner]; ring
  have hc₀_ge : 1 - ε ≤ c₀.toReal := by
    have h := ENNReal.toReal_mono hc₀_ne_top hn₀.le
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  refine ⟨M, hM_ge, ρ, hρ_prob, hρ_dom, ?_⟩
  rw [htv_eq]
  linarith

end TruncationLemma

end Papers.arxiv_2608_03353
