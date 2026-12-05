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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Condexp

/-!
# Conditional Laws, Measure-Valued Conditional Expectations, and Disintegration

This module formalizes the foundational probability-kernel and filtration machinery used across
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`):

* `diracProbMeasure`: the Dirac probability measure `δ_s` as a `MeasureTheory.ProbabilityMeasure`
  and its measurability.
* `condLaw` and `IsCondLawVersion`: the regular conditional distribution `ℒ(Y | Ψ)` of a random
  element `Y` in a standard Borel space given a sub-`σ`-algebra `Ψ`, its `Ψ`-measurability,
  essential uniqueness, and indicator conditional expectation identity.
* `condExpProbMeasure`: the conditional expectation `𝔼[μ | Ψ]` of a random probability measure `μ`
  on a standard Borel space, constructed via disintegration of the composition product measure,
  together with essential uniqueness, the tower property, and the Dirac bridge.
* `disintegration_condExp` and `disintegration_setLIntegral`: the Disintegration Theorem for
  `(Ψ ⊗ 𝒯)`-measurable functions on standard Borel spaces.
* `condExp_comp_of_indep`, `uniformUnit_eq_Icc`, and `hasLaw_uniform_and_indep_iff_condExp_Iic`:
  conditional expectation when an argument is independent of `Ψ`, equivalence of `𝒰((0, 1])`
  and `𝒰([0, 1])`, and the CDF characterization of uniform variables independent of `Ψ`.
* `tupleSigma`, `prefixSigma`, `strictPrefixSigma`, `rollingSigma`, and
  `iIndepFun_of_indep_strictPrefixSigma`: generated filtrations and sequential independence.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Dirac and Random Probability Measures -/

section ProbabilityMeasureAPI

/-- The Dirac probability measure `δ_y` on a measurable space `S`. -/
noncomputable def diracProbMeasure {S : Type*} [MeasurableSpace S] (y : S) :
    ProbabilityMeasure S :=
  ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩

@[simp]
theorem toMeasure_diracProbMeasure {S : Type*} [MeasurableSpace S] (y : S) :
    (diracProbMeasure y : Measure S) = Measure.dirac y := by
  unfold diracProbMeasure
  rfl

theorem diracProbMeasure_real_apply {S : Type*} [MeasurableSpace S] (y : S)
    {A : Set S} (hA : MeasurableSet A) :
    (diracProbMeasure y : Measure S).real A = A.indicator (fun _ ↦ (1 : ℝ)) y := by
  rw [toMeasure_diracProbMeasure, Measure.real, Measure.dirac_apply' y hA]
  by_cases hy : y ∈ A <;> simp [hy]

theorem measurable_diracProbMeasure {S : Type*} [MeasurableSpace S] :
    Measurable (diracProbMeasure : S → ProbabilityMeasure S) := by
  unfold diracProbMeasure
  exact Measurable.subtype_mk Measure.measurable_dirac

theorem measurable_probabilityMeasure_iff {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {μ : α → ProbabilityMeasure S} :
    Measurable μ ↔ ∀ A : Set S, MeasurableSet A → Measurable fun a ↦ (μ a : Measure S) A := by
  constructor
  · intro hμ A hA
    exact (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hμ)
  · intro h
    have h_meas : Measurable fun a ↦ (μ a : Measure S) :=
      Measure.measurable_of_measurable_coe _ h
    exact h_meas.subtype_mk

theorem measurable_real_apply_of_measurable {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {μ : α → ProbabilityMeasure S} (hμ : Measurable μ) {A : Set S} (hA : MeasurableSet A) :
    Measurable fun a ↦ (μ a : Measure S).real A := by
  have h1 : Measurable fun a ↦ (μ a : Measure S) A :=
    (measurable_probabilityMeasure_iff.mp hμ) A hA
  exact ENNReal.measurable_toReal.comp h1

private theorem measure_real_eq_of_forall_Iic_rat {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ q : ℚ, ν₁ (Iic (q : ℝ)) = ν₂ (Iic (q : ℝ))) :
    ν₁ = ν₂ := by
  refine Measure.ext_of_Iic ν₁ ν₂ fun r ↦ ?_
  have hq_ex : ∀ n : ℕ, ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < r + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right r (by positivity))
  let q : ℕ → ℚ := fun n ↦ (hq_ex n).choose
  have hq_gt : ∀ n : ℕ, r < (q n : ℝ) := fun n ↦ (hq_ex n).choose_spec.1
  have hq_lt : ∀ n : ℕ, (q n : ℝ) < r + 1 / ((n : ℝ) + 1) := fun n ↦ (hq_ex n).choose_spec.2
  have h_iInter : Iic r = ⋂ n : ℕ, Iic (q n : ℝ) := by
    ext x
    simp only [mem_Iic, mem_iInter]
    refine ⟨fun hx n ↦ hx.trans (hq_gt n).le, fun hx ↦ ?_⟩
    have h_le : ∀ n : ℕ, x ≤ r + 1 / ((n : ℝ) + 1) := fun n ↦ (hx n).trans (hq_lt n).le
    have h_lim : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h_lim
    exact ge_of_tendsto' h_lim h_le
  have h_dir : Directed (· ⊇ ·) (fun n : ℕ ↦ Iic (q n : ℝ)) := by
    intro m n
    obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn (lt_min (hq_gt m) (hq_gt n))
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((q₀ : ℝ) - r))
    have hpos : 0 < (q₀ : ℝ) - r := sub_pos.mpr hq₀_gt
    have hk1 : 1 < (k : ℝ) * ((q₀ : ℝ) - r) := (div_lt_iff₀ hpos).mp hk
    have hk' : 1 / ((k : ℝ) + 1) ≤ (q₀ : ℝ) - r :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    refine ⟨k, ?_, ?_⟩
    · refine Iic_subset_Iic.mpr ?_
      exact (hq_lt k).le.trans (by linarith [(lt_min_iff.mp hq₀_lt).1])
    · refine Iic_subset_Iic.mpr ?_
      exact (hq_lt k).le.trans (by linarith [(lt_min_iff.mp hq₀_lt).2])
  rw [h_iInter,
    h_dir.measure_iInter (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top ν₁ _⟩,
    h_dir.measure_iInter (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top ν₂ _⟩]
  congr 1
  ext n
  exact h (q n)

private theorem ae_eq_of_forall_apply_ae_eq {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] {P : Measure[mΩ] Ω}
    {μ₁ μ₂ : Ω → ProbabilityMeasure S}
    (h : ∀ A : Set S, MeasurableSet A →
      (fun ω ↦ (μ₁ ω : Measure S).real A) =ᵐ[P] (fun ω ↦ (μ₂ ω : Measure S).real A)) :
    μ₁ =ᵐ[P] μ₂ := by
  let f : S → ℝ := MeasureTheory.embeddingReal S
  have hf : MeasurableEmbedding f := MeasureTheory.measurableEmbedding_embeddingReal S
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P,
      (μ₁ ω : Measure S) (f ⁻¹' Iic (q : ℝ)) = (μ₂ ω : Measure S) (f ⁻¹' Iic (q : ℝ)) := by
    intro q
    have hAq : MeasurableSet (f ⁻¹' Iic (q : ℝ)) := hf.measurable measurableSet_Iic
    filter_upwards [h (f ⁻¹' Iic (q : ℝ)) hAq] with ω hω
    have h1 : ((μ₁ ω : Measure S) (f ⁻¹' Iic (q : ℝ))).toReal =
        ((μ₂ ω : Measure S) (f ⁻¹' Iic (q : ℝ))).toReal := hω
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  have h_all : ∀ᵐ ω ∂P, ∀ q : ℚ,
      (μ₁ ω : Measure S) (f ⁻¹' Iic (q : ℝ)) = (μ₂ ω : Measure S) (f ⁻¹' Iic (q : ℝ)) :=
    ae_all_iff.mpr hq
  filter_upwards [h_all] with ω hω
  apply Subtype.ext
  apply hf.map_injective
  have h1 : IsFiniteMeasure ((μ₁ ω : Measure S).map f) :=
    ⟨by
      rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ, measure_univ]
      exact ENNReal.one_lt_top⟩
  have h2 : IsFiniteMeasure ((μ₂ ω : Measure S).map f) :=
    ⟨by
      rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ, measure_univ]
      exact ENNReal.one_lt_top⟩
  refine @measure_real_eq_of_forall_Iic_rat _ _ h1 h2 fun q ↦ ?_
  rw [Measure.map_apply hf.measurable measurableSet_Iic,
    Measure.map_apply hf.measurable measurableSet_Iic]
  exact hω q

end ProbabilityMeasureAPI

/-! ### Section 2: Regular Conditional Distribution `condLaw` -/

section CondLaw

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  [StandardBorelSpace S] [Nonempty S]

/-- The regular conditional distribution `ℒ(Y | Ψ)` of a random element `Y : Ω → S` given a
sub-`σ`-algebra `Ψ` on `(Ω, mΩ, P)`. -/
noncomputable def condLaw (Y : Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] : Ω → ProbabilityMeasure S :=
  fun ω ↦ ⟨@ProbabilityTheory.condDistrib Ω Ω S _ _ _ mΩ Ψ Y id P _ ω, inferInstance⟩

@[simp]
theorem toMeasure_condLaw (Y : Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (ω : Ω) :
    (condLaw Y Ψ P ω : Measure S) =
      @ProbabilityTheory.condDistrib Ω Ω S _ _ _ mΩ Ψ Y id P _ ω := by
  unfold condLaw
  rfl

theorem measurable_condLaw (Y : Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] :
    Measurable[Ψ] (condLaw Y Ψ P) := by
  rw [measurable_probabilityMeasure_iff]
  intro A hA
  have hm := ProbabilityTheory.measurable_condDistrib (mα := mΩ) (mβ := Ψ)
    (Y := Y) (X := id) (μ := P) hA
  rw [MeasurableSpace.comap_id] at hm
  simpa only [toMeasure_condLaw, id_eq] using hm

theorem condLaw_apply_ae_eq_condExp {Y : Ω → S} {Ψ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (hΨ : Ψ ≤ mΩ) (hY : Measurable[mΩ] Y) {A : Set S}
    (hA : MeasurableSet A) :
    (fun ω ↦ (condLaw Y Ψ P ω : Measure S).real A) =ᵐ[P]
      P[(Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | Ψ] := by
  have hid : Measurable[mΩ, Ψ] (id : Ω → Ω) := fun _ hs ↦ hΨ _ hs
  have h := ProbabilityTheory.condDistrib_ae_eq_condExp (mα := mΩ) (mβ := Ψ)
    (Y := Y) (X := id) (μ := P) hid hY hA
  simpa only [toMeasure_condLaw, id_eq, MeasurableSpace.comap_id] using h

/-- Predicate expressing that `μ : Ω → ProbabilityMeasure S` is a version of the regular
conditional distribution `ℒ(Y | Ψ)`. -/
def IsCondLawVersion (Y : Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (μ : Ω → ProbabilityMeasure S) : Prop :=
  Measurable[Ψ] μ ∧
    ∀ A : Set S, MeasurableSet A →
      (fun ω ↦ (μ ω : Measure S).real A) =ᵐ[P] (fun ω ↦ (condLaw Y Ψ P ω : Measure S).real A)

theorem isCondLawVersion_iff {Y : Ω → S} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {μ : Ω → ProbabilityMeasure S} :
    IsCondLawVersion Y Ψ P μ ↔
      Measurable[Ψ] μ ∧
        ∀ A : Set S, MeasurableSet A →
          (fun ω ↦ (μ ω : Measure S).real A) =ᵐ[P]
            (fun ω ↦ (condLaw Y Ψ P ω : Measure S).real A) := by
  unfold IsCondLawVersion
  rfl

theorem isCondLawVersion_condLaw (Y : Ω → S) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] :
    IsCondLawVersion Y Ψ P (condLaw Y Ψ P) :=
  ⟨measurable_condLaw Y Ψ P, fun _ _ ↦ EventuallyEq.rfl⟩

theorem ae_eq_condLaw_of_isCondLawVersion {Y : Ω → S} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {μ : Ω → ProbabilityMeasure S}
    (hμ : IsCondLawVersion Y Ψ P μ) :
    μ =ᵐ[P] condLaw Y Ψ P :=
  @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P μ (condLaw Y Ψ P)
    (isCondLawVersion_iff.mp hμ).2

theorem condLaw_eq_dirac_of_measurable {Y : Ω → S} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hΨ : Ψ ≤ mΩ) (hY : Measurable[Ψ] Y) :
    condLaw Y Ψ P =ᵐ[P] fun ω ↦ diracProbMeasure (Y ω) := by
  refine @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P _ _ fun A hA ↦ ?_
  have h1 := condLaw_apply_ae_eq_condExp P hΨ (hY.mono hΨ le_rfl) hA
  have h_meas : StronglyMeasurable[Ψ] ((Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (hY hA)
  have h_int : Integrable ((Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ((hY.mono hΨ le_rfl) hA)
  have h2 : P[(Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =
      (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hΨ h_meas h_int
  filter_upwards [h1] with ω hω
  rw [hω, h2, diracProbMeasure_real_apply (Y ω) hA]
  rfl

end CondLaw

/-! ### Section 3: Conditional Expectation of Random Probability Measures -/

section CondExpProbMeasure

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  [StandardBorelSpace S] [Nonempty S]

private noncomputable def condExpProbMeasureAux (μ : Ω → ProbabilityMeasure S)
    (hμ : Measurable[mΩ] μ) (Ψ : MeasurableSpace Ω) (hΨ : Ψ ≤ mΩ) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] : Ω → ProbabilityMeasure S :=
  let κ : @ProbabilityTheory.Kernel Ω S mΩ inferInstance :=
    @ProbabilityTheory.Kernel.mk Ω S mΩ inferInstance
      (fun ω ↦ (μ ω : Measure S)) (measurable_subtype_coe.comp hμ)
  have hκ : @ProbabilityTheory.IsMarkovKernel Ω S mΩ inferInstance κ :=
    ⟨fun ω ↦ by dsimp only [κ]; exact (μ ω).prop⟩
  let ρ₀ : @Measure (Ω × S) (mΩ.prod inferInstance) :=
    @Measure.compProd Ω S mΩ inferInstance P κ
  have hρ₀ : @IsProbabilityMeasure (Ω × S) (mΩ.prod inferInstance) ρ₀ :=
    ⟨by
      dsimp only [ρ₀]
      rw [← univ_prod_univ,
        Measure.compProd_apply_prod (mα := mΩ) MeasurableSet.univ MeasurableSet.univ]
      simp⟩
  let hid1 : Measurable[mΩ.prod inferInstance, Ψ] (Prod.fst : Ω × S → Ω) :=
    fun _ hs ↦ measurable_fst (hΨ _ hs)
  let hid : Measurable[mΩ.prod inferInstance, Ψ.prod inferInstance] (id : Ω × S → Ω × S) :=
    hid1.prodMk measurable_snd
  let ρ : @Measure (Ω × S) (Ψ.prod inferInstance) :=
    @Measure.map (Ω × S) (Ω × S) (mΩ.prod inferInstance) (Ψ.prod inferInstance) id ρ₀
  have hρ_fin : @IsFiniteMeasure (Ω × S) (Ψ.prod inferInstance) ρ :=
    ⟨by
      dsimp only [ρ]
      rw [Measure.map_apply (mα := mΩ.prod inferInstance) (mβ := Ψ.prod inferInstance)
        hid MeasurableSet.univ, preimage_univ, hρ₀.measure_univ]
      exact ENNReal.one_lt_top⟩
  fun ω ↦ ⟨(@Measure.condKernel Ω S Ψ inferInstance _ _ ρ hρ_fin) ω, inferInstance⟩

/-- The conditional expectation `𝔼[μ | Ψ]` of a random probability measure `μ` on a standard
Borel space given a sub-`σ`-algebra `Ψ`. -/
noncomputable def condExpProbMeasure (μ : Ω → ProbabilityMeasure S) (Ψ : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] : Ω → ProbabilityMeasure S := by
  classical
  exact if h : Measurable[mΩ] μ ∧ Ψ ≤ mΩ then
    condExpProbMeasureAux μ h.1 Ψ h.2 P
  else
    fun _ ↦ diracProbMeasure (Classical.arbitrary S)

theorem measurable_condExpProbMeasure (μ : Ω → ProbabilityMeasure S) (Ψ : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] :
    Measurable[Ψ] (condExpProbMeasure μ Ψ P) := by
  classical
  unfold condExpProbMeasure
  split_ifs with h
  · rw [measurable_probabilityMeasure_iff]
    intro A hA
    exact ProbabilityTheory.Kernel.measurable_coe _ hA
  · exact measurable_const

theorem condExpProbMeasure_apply_ae_eq_condExp {μ : Ω → ProbabilityMeasure S}
    {Ψ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) [IsProbabilityMeasure P]
    (hΨ : Ψ ≤ mΩ) (hμ : Measurable[mΩ] μ) {A : Set S} (hA : MeasurableSet A) :
    (fun ω ↦ (condExpProbMeasure μ Ψ P ω : Measure S).real A) =ᵐ[P]
      P[fun ω ↦ (μ ω : Measure S).real A | Ψ] := by
  classical
  have hcond : Measurable[mΩ] μ ∧ Ψ ≤ mΩ := ⟨hμ, hΨ⟩
  have h_def : condExpProbMeasure μ Ψ P = condExpProbMeasureAux μ hμ Ψ hΨ P := by
    unfold condExpProbMeasure
    exact dite_eq_left hcond
  rw [h_def]
  let κ : @ProbabilityTheory.Kernel Ω S mΩ inferInstance :=
    @ProbabilityTheory.Kernel.mk Ω S mΩ inferInstance
      (fun ω ↦ (μ ω : Measure S)) (measurable_subtype_coe.comp hμ)
  have hκ : @ProbabilityTheory.IsMarkovKernel Ω S mΩ inferInstance κ :=
    ⟨fun ω ↦ by dsimp only [κ]; exact (μ ω).prop⟩
  let ρ₀ : @Measure (Ω × S) (mΩ.prod inferInstance) :=
    @Measure.compProd Ω S mΩ inferInstance P κ
  have hρ₀ : @IsProbabilityMeasure (Ω × S) (mΩ.prod inferInstance) ρ₀ :=
    ⟨by
      dsimp only [ρ₀]
      rw [← univ_prod_univ,
        Measure.compProd_apply_prod (mα := mΩ) MeasurableSet.univ MeasurableSet.univ]
      simp⟩
  let hid1 : Measurable[mΩ.prod inferInstance, Ψ] (Prod.fst : Ω × S → Ω) :=
    fun _ hs ↦ measurable_fst (hΨ _ hs)
  let hid : Measurable[mΩ.prod inferInstance, Ψ.prod inferInstance] (id : Ω × S → Ω × S) :=
    hid1.prodMk measurable_snd
  let ρ : @Measure (Ω × S) (Ψ.prod inferInstance) :=
    @Measure.map (Ω × S) (Ω × S) (mΩ.prod inferInstance) (Ψ.prod inferInstance) id ρ₀
  have hρ_fin : @IsFiniteMeasure (Ω × S) (Ψ.prod inferInstance) ρ :=
    ⟨by
      dsimp only [ρ]
      rw [Measure.map_apply (mα := mΩ.prod inferInstance) (mβ := Ψ.prod inferInstance)
        hid MeasurableSet.univ, preimage_univ, hρ₀.measure_univ]
      exact ENNReal.one_lt_top⟩
  have hρ_fst : @Measure.fst Ω S Ψ inferInstance ρ = P.trim hΨ := by
    ext B hB
    rw [Measure.fst_apply hB, trim_measurableSet_eq hΨ hB, ← prod_univ]
    have hpre : MeasurableSet[Ψ.prod inferInstance] (B ×ˢ (univ : Set S)) :=
      hB.prod MeasurableSet.univ
    dsimp only [ρ]
    rw [Measure.map_apply (mα := mΩ.prod inferInstance) (mβ := Ψ.prod inferInstance) hid hpre]
    simp only [preimage_id_eq, id_eq]
    dsimp only [ρ₀]
    rw [Measure.compProd_apply_prod (mα := mΩ) (hΨ B hB) MeasurableSet.univ]
    simp only [measure_univ, lintegral_one, Measure.restrict_apply_univ]
  have hf_int : Integrable (fun ω ↦ (μ ω : Measure S).real A) P := by
    refine Integrable.of_bound
      (@measurable_real_apply_of_measurable Ω S mΩ _ μ hμ A hA).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Measure.real, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (μ ω : Measure S)))
  have hg_meas : StronglyMeasurable[Ψ]
      (fun ω ↦ (condExpProbMeasureAux μ hμ Ψ hΨ P ω : Measure S).real A) := by
    have hm : Measurable[Ψ]
        (fun ω ↦ (condExpProbMeasureAux μ hμ Ψ hΨ P ω : Measure S).real A) :=
      ENNReal.measurable_toReal.comp (ProbabilityTheory.Kernel.measurable_coe _ hA)
    exact hm.stronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hΨ hf_int
    (fun B _ _ ↦ (Integrable.of_bound (hg_meas.mono hΨ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)).integrableOn)
    (fun B hB _ ↦ ?_) hg_meas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Measure.real, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := (condExpProbMeasureAux μ hμ Ψ hΨ P ω : Measure S)))
  · have h_lhs : ∫ ω in B, (condExpProbMeasureAux μ hμ Ψ hΨ P ω : Measure S).real A ∂P =
        (∫⁻ ω in B, (ρ.condKernel ω) A ∂P).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ by rw [Measure.real]; exact ENNReal.toReal_nonneg)
        (hg_meas.mono hΨ).aestronglyMeasurable]
      congr 1
      refine setLIntegral_congr_fun (hΨ B hB) fun ω _ ↦ ?_
      change ENNReal.ofReal ((ρ.condKernel ω).real A) = ρ.condKernel ω A
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    have h_rhs : ∫ ω in B, (μ ω : Measure S).real A ∂P =
        (∫⁻ ω in B, (μ ω : Measure S) A ∂P).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ by rw [Measure.real]; exact ENNReal.toReal_nonneg)
        (@measurable_real_apply_of_measurable Ω S mΩ _ μ hμ A hA).aestronglyMeasurable]
      congr 1
      refine setLIntegral_congr_fun (hΨ B hB) fun ω _ ↦ ?_
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [h_lhs, h_rhs]
    congr 1
    have h_trim : ∫⁻ ω in B, (ρ.condKernel ω) A ∂P =
        ∫⁻ ω in B, (ρ.condKernel ω) A ∂(P.trim hΨ) :=
      (setLIntegral_trim hΨ (ProbabilityTheory.Kernel.measurable_coe _ hA) hB).symm
    rw [h_trim, ← hρ_fst,
      @Measure.setLIntegral_condKernel_eq_measure_prod Ω S Ψ inferInstance _ _ ρ hρ_fin B hB A hA]
    have hBA : MeasurableSet[Ψ.prod inferInstance] (B ×ˢ A) := hB.prod hA
    dsimp only [ρ]
    rw [Measure.map_apply (mα := mΩ.prod inferInstance) (mβ := Ψ.prod inferInstance) hid hBA]
    simp only [preimage_id_eq, id_eq]
    dsimp only [ρ₀]
    rw [Measure.compProd_apply_prod (mα := mΩ) (hΨ B hB) hA]
    dsimp only [κ]
    rfl

theorem ae_eq_condExpProbMeasure_of_forall_apply {μ μ' : Ω → ProbabilityMeasure S}
    {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hΨ : Ψ ≤ mΩ) (hμ : Measurable[mΩ] μ)
    (h : ∀ A : Set S, MeasurableSet A →
      (fun ω ↦ (μ' ω : Measure S).real A) =ᵐ[P] P[fun ω ↦ (μ ω : Measure S).real A | Ψ]) :
    μ' =ᵐ[P] condExpProbMeasure μ Ψ P := by
  refine @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P _ _ fun A hA ↦ ?_
  exact (h A hA).trans (condExpProbMeasure_apply_ae_eq_condExp P hΨ hμ hA).symm

theorem condExpProbMeasure_condLaw_ae_eq {Y : Ω → S} {Ψ₁ Ψ₂ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hΨ₁₂ : Ψ₁ ≤ Ψ₂) (hΨ₂ : Ψ₂ ≤ mΩ) (hY : Measurable[mΩ] Y) :
    condExpProbMeasure (condLaw Y Ψ₂ P) Ψ₁ P =ᵐ[P] condLaw Y Ψ₁ P := by
  have hΨ₁ : Ψ₁ ≤ mΩ := hΨ₁₂.trans hΨ₂
  have h_meas : Measurable[mΩ] (condLaw Y Ψ₂ P) := (measurable_condLaw Y Ψ₂ P).mono hΨ₂ le_rfl
  refine @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P _ _ fun A hA ↦ ?_
  have h1 := condExpProbMeasure_apply_ae_eq_condExp P hΨ₁ h_meas hA
  have h2 := condExp_congr_ae (m := Ψ₁) (condLaw_apply_ae_eq_condExp P hΨ₂ hY hA)
  have h3 := condExp_condExp_of_le (μ := P) hΨ₁₂ hΨ₂ (f := (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)))
  have h4 := condLaw_apply_ae_eq_condExp P hΨ₁ hY hA
  exact h1.trans (h2.trans (h3.trans h4.symm))

theorem condExpProbMeasure_dirac_ae_eq_condLaw {Y : Ω → S} {Ψ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hΨ : Ψ ≤ mΩ) (hY : Measurable[mΩ] Y) :
    condExpProbMeasure (fun ω ↦ diracProbMeasure (Y ω)) Ψ P =ᵐ[P] condLaw Y Ψ P := by
  have h_meas : Measurable[mΩ] (fun ω ↦ diracProbMeasure (Y ω)) :=
    measurable_diracProbMeasure.comp hY
  refine @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P _ _ fun A hA ↦ ?_
  have h1 := condExpProbMeasure_apply_ae_eq_condExp P hΨ h_meas hA
  have h_eq : (fun ω ↦ (diracProbMeasure (Y ω) : Measure S).real A) =
      (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rw [diracProbMeasure_real_apply (Y ω) hA]
    rfl
  rw [h_eq] at h1
  exact h1.trans (condLaw_apply_ae_eq_condExp P hΨ hY hA).symm

theorem condExpProbMeasure_congr_ae {μ₁ μ₂ : Ω → ProbabilityMeasure S}
    {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hΨ : Ψ ≤ mΩ) (hμ₁ : Measurable[mΩ] μ₁) (hμ₂ : Measurable[mΩ] μ₂)
    (h : μ₁ =ᵐ[P] μ₂) :
    condExpProbMeasure μ₁ Ψ P =ᵐ[P] condExpProbMeasure μ₂ Ψ P := by
  refine @ae_eq_of_forall_apply_ae_eq Ω S mΩ _ _ P _ _ fun A hA ↦ ?_
  have h1 := condExpProbMeasure_apply_ae_eq_condExp P hΨ hμ₁ hA
  have h2 := condExpProbMeasure_apply_ae_eq_condExp P hΨ hμ₂ hA
  have h3 : (fun ω ↦ (μ₁ ω : Measure S).real A) =ᵐ[P]
      (fun ω ↦ (μ₂ ω : Measure S).real A) := by
    filter_upwards [h] with ω hω
    rw [hω]
  exact h1.trans ((condExp_congr_ae (m := Ψ) h3).trans h2.symm)

end CondExpProbMeasure

/-! ### Section 4: Disintegration Theorem -/

section Disintegration

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace T]
  [StandardBorelSpace T] [Nonempty T]

/-- Disintegration Theorem (conditional expectation form): for a `Ψ`-measurable-in-the-first-coord
integrable function `H : Ω × T → ℝ` and a random element `η : Ω → T`, the conditional expectation
`𝔼[H(ω, η(ω)) | Ψ]` equals `ω ↦ ∫ t, H(ω, t) ∂ℒ(η | Ψ)(ω)` almost surely. -/
theorem disintegration_condExp {η : Ω → T} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hη : Measurable[mΩ] η) (hΨ : Ψ ≤ mΩ)
    {H : Ω × T → ℝ} (hH : Measurable[Ψ.prod inferInstance] H)
    (hH_int : Integrable (fun ω ↦ H (ω, η ω)) P) :
    P[fun ω ↦ H (ω, η ω) | Ψ] =ᵐ[P] fun ω ↦ ∫ t, H (ω, t) ∂(condLaw η Ψ P ω) := by
  have hid : Measurable[mΩ, Ψ] (id : Ω → Ω) := fun _ hs ↦ hΨ _ hs
  have h := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib (mα := mΩ) (mβ := Ψ)
    (X := id) (Y := η) (μ := P) hid hη.aemeasurable hH.stronglyMeasurable hH_int
  simpa only [id_eq, MeasurableSpace.comap_id, toMeasure_condLaw] using h

/-- Disintegration Theorem (nonnegative Lebesgue integral form): for a
`(Ψ ⊗ 𝒯)`-measurable function `H : Ω × T → ℝ≥0∞` and `A ∈ Ψ`,
`∫⁻ ω in A, H(ω, η(ω)) ∂P = ∫⁻ ω in A, ∫⁻ t, H(ω, t) ∂ℒ(η | Ψ)(ω) ∂P`. -/
theorem disintegration_setLIntegral {η : Ω → T} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hη : Measurable[mΩ] η) (hΨ : Ψ ≤ mΩ)
    {H : Ω × T → ℝ≥0∞} (hH : Measurable[Ψ.prod inferInstance] H)
    {A : Set Ω} (hA : MeasurableSet[Ψ] A) :
    ∫⁻ ω in A, H (ω, η ω) ∂P = ∫⁻ ω in A, ∫⁻ t, H (ω, t) ∂(condLaw η Ψ P ω) ∂P := by
  have hid : Measurable[mΩ, Ψ] (id : Ω → Ω) := fun _ hs ↦ hΨ _ hs
  have h_pair : Measurable[mΩ, Ψ.prod inferInstance] (fun ω ↦ (ω, η ω)) :=
    hid.prodMk hη
  have h_comp : (@Measure.map Ω Ω mΩ Ψ id P) ⊗ₘ
      (@ProbabilityTheory.condDistrib Ω Ω T _ _ _ mΩ Ψ η id P _) =
      @Measure.map Ω (Ω × T) mΩ (Ψ.prod inferInstance) (fun ω ↦ (ω, η ω)) P :=
    ProbabilityTheory.compProd_map_condDistrib (mα := mΩ) (mβ := Ψ)
      (X := id) (Y := η) (μ := P) hid.aemeasurable hη.aemeasurable
  have h_ind_meas : Measurable[Ψ.prod inferInstance] ((A ×ˢ (univ : Set T)).indicator H) :=
    hH.indicator (hA.prod MeasurableSet.univ)
  have h_ind_eq : ∀ ω, A.indicator (fun x ↦ H (x, η x)) ω =
      ((A ×ˢ (univ : Set T)).indicator H) (ω, η ω) := by
    intro ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have h_lhs : ∫⁻ ω in A, H (ω, η ω) ∂P =
      ∫⁻ p in A ×ˢ univ, H p ∂(@Measure.map Ω (Ω × T) mΩ (Ψ.prod inferInstance)
        (fun ω ↦ (ω, η ω)) P) := by
    rw [← lintegral_indicator (hΨ A hA)]
    simp_rw [h_ind_eq]
    rw [← @lintegral_map Ω (Ω × T) mΩ (Ψ.prod inferInstance) P
        ((A ×ˢ univ).indicator H) (fun ω ↦ (ω, η ω)) h_ind_meas h_pair,
      lintegral_indicator (hA.prod MeasurableSet.univ) H]
  rw [h_lhs, ← h_comp,
    @Measure.setLIntegral_compProd Ω T Ψ inferInstance
      (@Measure.map Ω Ω mΩ Ψ id P)
      (@ProbabilityTheory.condDistrib Ω Ω T _ _ _ mΩ Ψ η id P _) _ _ H hH A hA
      (univ : Set T) MeasurableSet.univ]
  have h_map_id : @Measure.map Ω Ω mΩ Ψ id P = P.trim hΨ := by
    ext s hs
    rw [Measure.map_apply (mα := mΩ) (mβ := Ψ) hid hs, trim_measurableSet_eq hΨ hs]
    rfl
  rw [h_map_id]
  simp_rw [setLIntegral_univ]
  have h_meas_int : Measurable[Ψ]
      (fun ω ↦ ∫⁻ t, H (ω, t) ∂(@ProbabilityTheory.condDistrib Ω Ω T _ _ _ mΩ Ψ η id P _ ω)) :=
    hH.lintegral_kernel_prod_right'
  rw [setLIntegral_trim hΨ h_meas_int hA]
  refine setLIntegral_congr_fun (hΨ A hA) fun ω _ ↦ ?_
  simp only [toMeasure_condLaw]

end Disintegration

/-! ### Section 5: Conditional Independence and Uniform Independence Characterization -/

section CondIndepUniform

/-- Conditional expectation of `f(X, V)` given `Ψ` when `X` is `Ψ`-measurable and `V` is
independent of `Ψ`. -/
theorem condExp_comp_of_indep {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {X : Ω → α} (hX : Measurable[Ψ] X) {V : Ω → β} (hV : Measurable[mΩ] V)
    (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap V inferInstance) Ψ P)
    {f : α × β → ℝ} (hf : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ p : α × β, |f p| ≤ C) :
    P[fun ω ↦ f (X ω, V ω) | Ψ] =ᵐ[P]
      fun ω ↦ ∫ v, f (X ω, v) ∂(@Measure.map Ω β mΩ inferInstance V P) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hX_mΩ : Measurable[mΩ] X := hX.mono hΨ le_rfl
  let PV : Measure β := @Measure.map Ω β mΩ inferInstance V P
  have hPV : IsProbabilityMeasure PV :=
    ⟨by rw [Measure.map_apply (mα := mΩ) hV MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hf_int : Integrable (fun ω ↦ f (X ω, V ω)) P :=
    Integrable.of_bound (hf.comp (hX_mΩ.prodMk hV)).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hC _).trans (le_max_left C 0))
  have hg_alpha : StronglyMeasurable (fun x : α ↦ ∫ v, f (x, v) ∂PV) :=
    hf.stronglyMeasurable.integral_prod_right'
  have hg_meas : Measurable[Ψ] (fun ω ↦ ∫ v, f (X ω, v) ∂PV) :=
    hg_alpha.measurable.comp hX
  have hg_bdd : ∀ ω, |∫ v, f (X ω, v) ∂PV| ≤ max C 0 := by
    intro ω
    calc |∫ v, f (X ω, v) ∂PV|
        ≤ ∫ v, |f (X ω, v)| ∂PV := abs_integral_le_integral_abs
      _ ≤ ∫ _, max C 0 ∂PV :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun v ↦ (hC _).trans (le_max_left C 0))
      _ = max C 0 := by simp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΨ hf_int
    (fun B _ _ ↦ (Integrable.of_bound (hg_meas.mono hΨ le_rfl).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hg_bdd ω)).integrableOn)
    (fun B hB _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  have hBmΩ : MeasurableSet[mΩ] B := hΨ B hB
  let Q : Measure[mΩ] Ω := @Measure.restrict Ω mΩ P B
  have hQX : IsFiniteMeasure (@Measure.map Ω α mΩ inferInstance X Q) :=
    ⟨by
      rw [Measure.map_apply (mα := mΩ) hX_mΩ MeasurableSet.univ, preimage_univ]
      exact measure_lt_top Q univ⟩
  have h_prod : @Measure.map Ω (α × β) mΩ inferInstance (fun ω ↦ (X ω, V ω)) Q =
      (@Measure.map Ω α mΩ inferInstance X Q).prod PV := by
    refine (Measure.prod_eq fun A E hA hE ↦ ?_).symm
    rw [Measure.map_apply (mα := mΩ) (hX_mΩ.prodMk hV) (hA.prod hE),
      Measure.map_apply (mα := mΩ) hX_mΩ hA,
      Measure.map_apply (mα := mΩ) hV hE]
    dsimp only [Q]
    rw [@Measure.restrict_apply Ω mΩ P B _ ((hX_mΩ.prodMk hV) (hA.prod hE)),
      @Measure.restrict_apply Ω mΩ P B _ (hX_mΩ hA)]
    have h_inter : (fun ω ↦ (X ω, V ω)) ⁻¹' (A ×ˢ E) ∩ B = (X ⁻¹' A ∩ B) ∩ (V ⁻¹' E) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    rw [h_inter]
    have hXA_B : MeasurableSet[Ψ] (X ⁻¹' A ∩ B) := (hX hA).inter hB
    have hVE : MeasurableSet[MeasurableSpace.comap V inferInstance] (V ⁻¹' E) := ⟨E, hE, rfl⟩
    exact (ProbabilityTheory.Indep_iff _ _ P).mp hindep.symm _ _ hXA_B hVE
  have h_f_int_Q : Integrable (fun ω ↦ f (X ω, V ω)) Q := hf_int.integrableOn
  have h_f_int_prod : Integrable f ((@Measure.map Ω α mΩ inferInstance X Q).prod PV) := by
    rw [← h_prod]
    exact (integrable_map_measure (m := mΩ) hf.aestronglyMeasurable
      (hX_mΩ.prodMk hV).aemeasurable).mpr h_f_int_Q
  calc ∫ ω in B, ∫ v, f (X ω, v) ∂PV ∂P
      = ∫ x, ∫ v, f (x, v) ∂PV ∂(@Measure.map Ω α mΩ inferInstance X Q) :=
        (integral_map (m := mΩ) hX_mΩ.aemeasurable hg_alpha.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂((@Measure.map Ω α mΩ inferInstance X Q).prod PV) :=
        (integral_prod f h_f_int_prod).symm
    _ = ∫ p, f p ∂(@Measure.map Ω (α × β) mΩ inferInstance (fun ω ↦ (X ω, V ω)) Q) := by
        rw [← h_prod]
    _ = ∫ ω in B, f (X ω, V ω) ∂P :=
        integral_map (m := mΩ) (hX_mΩ.prodMk hV).aemeasurable hf.aestronglyMeasurable

/-- The Lebesgue measure restricted to `(0, 1]` equals the Lebesgue measure restricted to `[0, 1]`.
-/
theorem uniformUnit_eq_Icc :
    (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- A real random variable `Z` has law `𝒰([0, 1])` and is independent of `Ψ` if and only if
`ℙ(Z ≤ t | Ψ) = t` almost surely for all `t ∈ (0, 1)`. -/
theorem hasLaw_uniform_and_indep_iff_condExp_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Measurable[mΩ] Z) :
    (ProbabilityTheory.HasLaw Z ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap Z inferInstance) Ψ P) ↔
      ∀ t ∈ Ioo (0 : ℝ) 1,
        P[(Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P] fun _ ↦ t := by
  have h_inter_Ioc : ∀ t : ℝ, Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 (min 1 t) := by
    intro t
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]
    tauto
  constructor
  · rintro ⟨hLaw, hindep⟩ t ⟨ht0, ht1⟩
    have hf_meas : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        ((Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator ⟨Iic t, measurableSet_Iic, rfl⟩
    have h1 := MeasureTheory.condExp_indep_eq hZ.comap_le hΨ hf_meas hindep
    have h_int : ∫ ω, (Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = t := by
      rw [integral_indicator (hZ measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, ← Measure.map_apply (mα := mΩ) hZ measurableSet_Iic,
        hLaw.map_eq, Measure.restrict_apply measurableSet_Iic, h_inter_Ioc,
        min_eq_right ht1.le, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0.le]
    filter_upwards [h1] with ω hω
    rw [hω, h_int]
  · intro hcond
    have h_prob_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, P (Z ⁻¹' Iic t) = ENNReal.ofReal t := by
      intro t ht
      have h_int_eq : P.real (Z ⁻¹' Iic t) = t := by
        have h_ind : ∫ ω, (Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            P.real (Z ⁻¹' Iic t) := by
          rw [integral_indicator (hZ measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one]
        rw [← h_ind,
          ← integral_condExp (μ := P) hΨ (f := (Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ))),
          integral_congr_ae (hcond t ht)]
        simp
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Z ⁻¹' Iic t)), ← measureReal_def, h_int_eq]
    have h_lim_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h0
    have h_prob_zero : P (Z ⁻¹' Iic (0 : ℝ)) = 0 := by
      have h_iInter : Iic (0 : ℝ) = ⋂ n : ℕ, Iic (1 / ((n : ℝ) + 2)) := by
        ext x
        simp only [mem_Iic, mem_iInter]
        refine ⟨fun hx n ↦ hx.trans (by positivity), fun hx ↦ ?_⟩
        exact ge_of_tendsto' h_lim_zero hx
      have h_anti : Antitone (fun n : ℕ ↦ Z ⁻¹' Iic (1 / ((n : ℝ) + 2))) := by
        intro m n hmn
        refine preimage_mono (Iic_subset_Iic.mpr ?_)
        gcongr
      rw [h_iInter, preimage_iInter,
        h_anti.measure_iInter (fun _ ↦ (hZ measurableSet_Iic).nullMeasurableSet)
          ⟨0, measure_ne_top P _⟩]
      have h_vals : (fun n : ℕ ↦ P (Z ⁻¹' Iic (1 / ((n : ℝ) + 2)))) =
          fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
        ext n
        refine h_prob_Ioo _ ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      rw [h_vals]
      refine le_antisymm ?_ bot_le
      have h_lim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 2)))
          atTop (𝓝 0) := by
        have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim_zero
        rw [ENNReal.ofReal_zero] at h0
        exact h0
      exact ge_of_tendsto' h_lim_enn (fun n ↦
        iInf_le (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 2))) n)
    have h_prob_one : P (Z ⁻¹' Iic (1 : ℝ)) = 1 := by
      have h_iUnion : Iio (1 : ℝ) = ⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 2)) := by
        ext x
        simp only [mem_Iio, mem_iUnion, mem_Iic]
        refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self 1 (by positivity))⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
        refine ⟨n, ?_⟩
        have hpos : 0 < 1 - x := sub_pos.mpr hx
        have hn1 : 1 < (n : ℝ) * (1 - x) := (div_lt_iff₀ hpos).mp hn
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 - x :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      have h_mono : Monotone (fun n : ℕ ↦ Z ⁻¹' Iic (1 - 1 / ((n : ℝ) + 2))) := by
        intro m n hmn
        refine preimage_mono (Iic_subset_Iic.mpr ?_)
        gcongr
      have h_iio : P (Z ⁻¹' Iio (1 : ℝ)) = 1 := by
        rw [h_iUnion, preimage_iUnion, h_mono.measure_iUnion]
        have h_vals : (fun n : ℕ ↦ P (Z ⁻¹' Iic (1 - 1 / ((n : ℝ) + 2)))) =
            fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) := by
          ext n
          refine h_prob_Ioo _ ⟨?_, sub_lt_self 1 (by positivity)⟩
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        rw [h_vals]
        refine le_antisymm
          (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (sub_le_self 1 (by positivity))) ?_
        have h_lim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h_lim_zero
        rw [sub_zero] at h_lim
        have h_lim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)))
            atTop (𝓝 1) := by
          have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim
          rw [ENNReal.ofReal_one] at h1
          exact h1
        exact le_of_tendsto' h_lim_enn (fun n ↦
          le_iSup (fun m : ℕ ↦ ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2))) n)
      exact le_antisymm prob_le_one
        (h_iio.symm.trans_le (measure_mono (preimage_mono Iio_subset_Iic_self)))
    have h_prob_all : ∀ t : ℝ, P (Z ⁻¹' Iic t) =
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) (Iic t) := by
      intro t
      rw [Measure.restrict_apply measurableSet_Iic, h_inter_Ioc]
      rcases le_or_gt t 0 with ht0 | ht0
      · have h_sub : P (Z ⁻¹' Iic t) ≤ P (Z ⁻¹' Iic 0) :=
          measure_mono (preimage_mono (Iic_subset_Iic.mpr ht0))
        rw [h_prob_zero] at h_sub
        rw [le_bot_iff.mp h_sub, bot_eq_zero, min_eq_right (ht0.trans zero_le_one),
          Ioc_eq_empty_of_le ht0, measure_empty]
      · rcases lt_or_ge t 1 with ht1 | ht1
        · rw [h_prob_Ioo t ⟨ht0, ht1⟩, min_eq_right ht1.le, Real.volume_Ioc, sub_zero]
        · have h_sup : P (Z ⁻¹' Iic 1) ≤ P (Z ⁻¹' Iic t) :=
            measure_mono (preimage_mono (Iic_subset_Iic.mpr ht1))
          rw [h_prob_one] at h_sup
          rw [le_antisymm prob_le_one h_sup, min_eq_left ht1, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_one]
    have hLaw : ProbabilityTheory.HasLaw Z ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
      refine ⟨hZ.aemeasurable, ?_⟩
      refine Measure.ext_of_Iic _ _ fun t ↦ ?_
      rw [Measure.map_apply (mα := mΩ) hZ measurableSet_Iic]
      exact h_prob_all t
    refine ⟨hLaw, ?_⟩
    refine ProbabilityTheory.IndepSets.indep (m1 := MeasurableSpace.comap Z inferInstance)
      (m2 := Ψ) hZ.comap_le hΨ
      (p1 := range fun t : ℝ ↦ Z ⁻¹' Iic t) (p2 := {B : Set Ω | MeasurableSet[Ψ] B})
      ?_ ?_ ?_ MeasurableSpace.generateFrom_measurableSet.symm ?_
    · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ _
      refine ⟨min t₁ t₂, ?_⟩
      ext ω
      simp [le_min_iff]
    · intro B₁ hB₁ B₂ hB₂ _
      exact hB₁.inter hB₂
    · rw [Real.measurableSpace, borel_eq_generateFrom_Iic ℝ, MeasurableSpace.comap_generateFrom]
      congr 1
      ext s
      simp
    · rw [ProbabilityTheory.IndepSets_iff]
      intro S₁ S₂ hS₁ hS₂
      rcases hS₁ with ⟨t, rfl⟩
      have hB : MeasurableSet[Ψ] S₂ := hS₂
      rcases le_or_gt t 0 with ht0 | ht0
      · have h0 : P (Z ⁻¹' Iic t) = 0 := by
          rw [h_prob_all t, Measure.restrict_apply measurableSet_Iic, h_inter_Ioc,
            min_eq_right (ht0.trans zero_le_one), Ioc_eq_empty_of_le ht0, measure_empty]
        have h0' : P (Z ⁻¹' Iic t ∩ S₂) = 0 :=
          le_bot_iff.mp ((measure_mono inter_subset_left).trans_eq h0)
        rw [h0, h0', zero_mul]
      · rcases lt_or_ge t 1 with ht1 | ht1
        · have h_setInt : P.real (S₂ ∩ Z ⁻¹' Iic t) = t * P.real S₂ := by
            have h_ind : ∫ ω in S₂, (Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
                P.real (S₂ ∩ Z ⁻¹' Iic t) := by
              rw [setIntegral_indicator (hZ measurableSet_Iic),
                setIntegral_const, smul_eq_mul, mul_one]
            rw [← h_ind,
              ← setIntegral_condExp (μ := P) hΨ
                ((integrable_const (1 : ℝ)).indicator (hZ measurableSet_Iic)) hB,
              setIntegral_congr_ae (hΨ S₂ hB) ((hcond t ⟨ht0, ht1⟩).mono fun _ hω _ ↦ hω),
              setIntegral_const, smul_eq_mul, mul_comm]
          rw [inter_comm, ← ENNReal.ofReal_toReal (measure_ne_top P (S₂ ∩ Z ⁻¹' Iic t)),
            ← measureReal_def, h_setInt, ENNReal.ofReal_mul ht0.le,
            ← h_prob_Ioo t ⟨ht0, ht1⟩, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top P S₂)]
        · have h1 : P (Z ⁻¹' Iic t) = 1 := by
            rw [h_prob_all t, Measure.restrict_apply measurableSet_Iic, h_inter_Ioc,
              min_eq_left ht1, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
          have h_compl : P ((Z ⁻¹' Iic t)ᶜ) = 0 := by
            rw [prob_compl_eq_zero_iff (hZ measurableSet_Iic)]
            exact h1
          have h_diff : P (S₂ \ Z ⁻¹' Iic t) = 0 :=
            le_bot_iff.mp
              ((measure_mono (Set.sdiff_subset_compl S₂ (Z ⁻¹' Iic t))).trans_eq h_compl)
          have h_eqB : P (Z ⁻¹' Iic t ∩ S₂) = P S₂ := by
            rw [inter_comm, ← MeasureTheory.measure_inter_add_sdiff S₂ (hZ measurableSet_Iic),
              h_diff, add_zero]
          rw [h_eqB, h1, one_mul]

end CondIndepUniform

/-! ### Section 6: Tuple, Prefix, and Rolling `σ`-Algebras -/

section Filtrations

/-- The `σ`-algebra `σ(X_i : i ∈ ι)` generated by an indexed family of random elements. -/
@[expose, instance_reducible]
def tupleSigma {Ω : Type*} {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (X i) inferInstance

theorem le_tupleSigma {Ω : Type*} {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : ι) :
    MeasurableSpace.comap (X i) inferInstance ≤ tupleSigma X := by
  unfold tupleSigma
  exact le_iSup (fun j ↦ MeasurableSpace.comap (X j) inferInstance) i

theorem measurable_at_tupleSigma {Ω : Type*} {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : ι) :
    Measurable[tupleSigma X] (X i) :=
  Measurable.of_comap_le (le_tupleSigma X i)

theorem tupleSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, Measurable[mΩ] (X i)) :
    tupleSigma X ≤ mΩ := by
  unfold tupleSigma
  exact iSup_le fun i ↦ (hX i).comap_le

/-- The prefix `σ`-algebra `σ(X_j : j ≤ i)` up to and including index `i : Fin n`. -/
@[expose, instance_reducible]
def prefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : Fin n) : MeasurableSpace Ω :=
  ⨆ (j : Fin n) (_ : j ≤ i), MeasurableSpace.comap (X j) inferInstance

theorem le_prefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hji : j ≤ i) :
    MeasurableSpace.comap (X j) inferInstance ≤ prefixSigma X i := by
  unfold prefixSigma
  exact le_iSup_of_le j (le_iSup_of_le hji le_rfl)

theorem measurable_at_prefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hji : j ≤ i) :
    Measurable[prefixSigma X i] (X j) :=
  Measurable.of_comap_le (le_prefixSigma X hji)

theorem prefixSigma_mono {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hij : i ≤ j) :
    prefixSigma X i ≤ prefixSigma X j := by
  unfold prefixSigma
  exact iSup₂_le fun k hki ↦ le_iSup_of_le k (le_iSup_of_le (hki.trans hij) le_rfl)

theorem prefixSigma_le_tupleSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : Fin n) :
    prefixSigma X i ≤ tupleSigma X := by
  unfold prefixSigma
  exact iSup₂_le fun j _ ↦ le_tupleSigma X j

theorem prefixSigma_le_of_forall_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} {i : Fin n}
    (hX : ∀ j ≤ i, Measurable[mΩ] (X j)) :
    prefixSigma X i ≤ mΩ :=
  iSup₂_le fun j hji ↦ (hX j hji).comap_le

theorem prefixSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, Measurable[mΩ] (X i))
    (i : Fin n) :
    prefixSigma X i ≤ mΩ :=
  (prefixSigma_le_tupleSigma X i).trans (tupleSigma_le hX)

/-- The strict prefix `σ`-algebra `σ(X_j : j < i)` strictly preceding index `i : Fin n`. -/
@[expose, instance_reducible]
def strictPrefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : Fin n) : MeasurableSpace Ω :=
  ⨆ (j : Fin n) (_ : j < i), MeasurableSpace.comap (X j) inferInstance

theorem le_strictPrefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hji : j < i) :
    MeasurableSpace.comap (X j) inferInstance ≤ strictPrefixSigma X i := by
  unfold strictPrefixSigma
  exact le_iSup_of_le j (le_iSup_of_le hji le_rfl)

theorem measurable_at_strictPrefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hji : j < i) :
    Measurable[strictPrefixSigma X i] (X j) :=
  Measurable.of_comap_le (le_strictPrefixSigma X hji)

theorem strictPrefixSigma_le_prefixSigma {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : Fin n) :
    strictPrefixSigma X i ≤ prefixSigma X i := by
  unfold strictPrefixSigma
  exact iSup₂_le fun j hji ↦ le_prefixSigma X hji.le

theorem strictPrefixSigma_mono {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) {i j : Fin n} (hij : i ≤ j) :
    strictPrefixSigma X i ≤ strictPrefixSigma X j := by
  unfold strictPrefixSigma
  exact iSup₂_le fun k hki ↦ le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hki hij) le_rfl)

theorem prefixSigma_eq_strictPrefixSigma_sup {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (i : Fin n) :
    prefixSigma X i = strictPrefixSigma X i ⊔ MeasurableSpace.comap (X i) inferInstance := by
  refine le_antisymm ?_ (sup_le (strictPrefixSigma_le_prefixSigma X i)
    (le_prefixSigma X le_rfl))
  unfold prefixSigma
  refine iSup₂_le fun j hji ↦ ?_
  rcases lt_or_eq_of_le hji with hlt | rfl
  · exact (le_strictPrefixSigma X hlt).trans le_sup_left
  · exact le_sup_right

theorem strictPrefixSigma_le_of_forall_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} {i : Fin n}
    (hX : ∀ j < i, Measurable[mΩ] (X j)) :
    strictPrefixSigma X i ≤ mΩ :=
  iSup₂_le fun j hji ↦ (hX j hji).comap_le

theorem strictPrefixSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, Measurable[mΩ] (X i))
    (i : Fin n) :
    strictPrefixSigma X i ≤ mΩ :=
  (strictPrefixSigma_le_prefixSigma X i).trans (prefixSigma_le hX i)

/-- The rolling-event history `σ`-algebra `σ(μ_0, Y_0, ..., μ_{i-1}, Y_{i-1}, μ_i)`. -/
@[expose, instance_reducible]
def rollingSigma {Ω : Type*} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Ω → α i) (Y : ∀ i, Ω → β i) (i : Fin n) : MeasurableSpace Ω :=
  prefixSigma μ i ⊔ strictPrefixSigma Y i

theorem prefixSigma_le_rollingSigma {Ω : Type*} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Ω → α i) (Y : ∀ i, Ω → β i) (i : Fin n) :
    prefixSigma μ i ≤ rollingSigma μ Y i := by
  unfold rollingSigma
  exact le_sup_left

theorem strictPrefixSigma_le_rollingSigma {Ω : Type*} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Ω → α i) (Y : ∀ i, Ω → β i) (i : Fin n) :
    strictPrefixSigma Y i ≤ rollingSigma μ Y i := by
  unfold rollingSigma
  exact le_sup_right

theorem measurable_fst_at_rollingSigma {Ω : Type*} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Ω → α i) (Y : ∀ i, Ω → β i) (i : Fin n) :
    Measurable[rollingSigma μ Y i] (μ i) :=
  (measurable_at_prefixSigma μ le_rfl).mono (prefixSigma_le_rollingSigma μ Y i) le_rfl

theorem rollingSigma_mono {Ω : Type*} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Ω → α i) (Y : ∀ i, Ω → β i) {i j : Fin n} (hij : i ≤ j) :
    rollingSigma μ Y i ≤ rollingSigma μ Y j := by
  unfold rollingSigma
  exact sup_le_sup (prefixSigma_mono μ hij) (strictPrefixSigma_mono Y hij)

theorem rollingSigma_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {α β : Fin n → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {μ : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i} {i : Fin n}
    (hμ : ∀ j ≤ i, Measurable[mΩ] (μ j)) (hY : ∀ j < i, Measurable[mΩ] (Y j)) :
    rollingSigma μ Y i ≤ mΩ :=
  sup_le (prefixSigma_le_of_forall_le hμ) (strictPrefixSigma_le_of_forall_lt hY)

theorem rollingSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {α β : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {μ : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hμ : ∀ i, Measurable[mΩ] (μ i)) (hY : ∀ i, Measurable[mΩ] (Y i)) (i : Fin n) :
    rollingSigma μ Y i ≤ mΩ :=
  sup_le (prefixSigma_le hμ i) (strictPrefixSigma_le hY i)

/-- If each `Z i` is independent of the strict past `σ(Z_0, ..., Z_{i-1})`, then
`(Z_0, ..., Z_{n-1})` are mutually independent (`ProbabilityTheory.iIndepFun`). -/
theorem iIndepFun_of_indep_strictPrefixSigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {Z : ∀ i, Ω → α i}
    (hindep : ∀ i : Fin n,
      ProbabilityTheory.Indep (MeasurableSpace.comap (Z i) inferInstance)
        (strictPrefixSigma Z i) P) :
    ProbabilityTheory.iIndepFun Z P := by
  rw [ProbabilityTheory.iIndepFun_iff]
  suffices h_card : ∀ (k : ℕ) (s : Finset (Fin n)), s.card = k →
      ∀ {f : Fin n → Set Ω},
        (∀ i ∈ s, MeasurableSet[(inferInstance : MeasurableSpace (α i)).comap (Z i)] (f i)) →
        P (⋂ i ∈ s, f i) = ∏ i ∈ s, P (f i) from
    fun s _ hf ↦ h_card s.card s rfl hf
  intro k
  induction k with
  | zero =>
    intro s hs _ _
    rw [Finset.card_eq_zero.mp hs]
    simp
  | succ k ih =>
    intro s hs f hf
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.max' hs_ne
    let s' := s.erase i
    have hi_mem : i ∈ s := Finset.max'_mem s hs_ne
    have hi_not_mem : i ∉ s' := Finset.notMem_erase i s
    have h_insert : insert i s' = s := Finset.insert_erase hi_mem
    have h_card' : s'.card = k := by
      rw [Finset.card_erase_of_mem hi_mem, hs]
      simp
    have h_lt : ∀ j ∈ s', j < i := fun j hj ↦
      lt_of_le_of_ne (Finset.le_max' s j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
    have h_past_meas : MeasurableSet[strictPrefixSigma Z i] (⋂ j ∈ s', f j) := by
      refine MeasurableSet.biInter s'.countable_toSet fun j hj ↦ ?_
      exact le_strictPrefixSigma Z (h_lt j hj) _
        (hf j (Finset.mem_of_mem_erase hj))
    rw [← h_insert, Finset.set_biInter_insert, Finset.prod_insert hi_not_mem]
    have h_ind := (ProbabilityTheory.Indep_iff _ _ P).mp (hindep i)
      (f i) (⋂ j ∈ s', f j) (hf i hi_mem) h_past_meas
    rw [h_ind, ih s' h_card' fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)]

/-- Conversely, if `(Z_0, ..., Z_{n-1})` are mutually independent and measurable, then each `Z i`
is independent of `strictPrefixSigma Z i`. -/
theorem indep_strictPrefixSigma_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {Z : ∀ i, Ω → α i}
    (hZ : ∀ i, Measurable[mΩ] (Z i)) (hi : ProbabilityTheory.iIndepFun Z P) (i : Fin n) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (Z i) inferInstance)
      (strictPrefixSigma Z i) P := by
  have h1 : ProbabilityTheory.Indep
      (⨆ (j : Fin n) (_ : j ∈ ({i} : Set (Fin n))),
        MeasurableSpace.comap (Z j) inferInstance)
      (⨆ (j : Fin n) (_ : j ∈ {j : Fin n | j < i}),
        MeasurableSpace.comap (Z j) inferInstance) P := by
    refine ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (hZ j).comap_le) hi.iIndep ?_
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl i
  have h_left : (⨆ (j : Fin n) (_ : j ∈ ({i} : Set (Fin n))),
      MeasurableSpace.comap (Z j) inferInstance) =
      MeasurableSpace.comap (Z i) inferInstance := by
    simp
  rw [h_left] at h1
  exact h1

end Filtrations

end Papers.arxiv_2606_31621
