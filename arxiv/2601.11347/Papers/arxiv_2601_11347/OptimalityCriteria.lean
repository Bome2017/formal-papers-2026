module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2601.11347/README.md. -/

public import Papers.arxiv_2601_11347.ExtendedEPower

/-!
# GRO, GROW, and REGROW Optimality Criteria (arXiv:2601.11347)

Formalizes the general optimality criteria `GRO`, `GROW`, and `REGROW` and their domination
reductions from Section 3 of Sebastian Arnold and Eugenio Clerico, *"Optimal e-values for testing
the mean of a bounded random variable against a composite alternative"*
(`arXiv.tex`, lines 224--251, `arXiv:2601.11347`).

## Main declarations

- `gro`, `IsGROEVar`, `grow`, `IsGROWEVar`, `regrow`, `IsREGROWEVar`, `ePower_le_gro`,
  `gro_nonneg`, `gro_le_coe_of_bdd`, `gro_ne_top_of_bdd`, `gro_ne_bot`, `gro_eq_zero_of_mem`,
  `gro_le_erealLog_of_le_smul`, `sInf_ePower_le_grow`, `grow_nonneg`,
  `sInf_ePower_sub_gro_le_regrow`, `regrow_nonpos`, `isGROEVar_of_forall_le`,
  `isGROWEVar_of_forall_le`, `isREGROWEVar_of_forall_le`, `gro_eq_sSup_of_domination`,
  `grow_eq_sSup_of_domination`, `regrow_eq_sSup_of_domination`, `eExpectation_erealLog_sub_gro`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347`):
- **Section 3 (*GRO*, lines 225--232)**:
  `gro`, `IsGROEVar`, `ePower_le_gro`, `gro_nonneg`, `gro_ne_bot`, `gro_eq_zero_of_mem`.
- **Section 3 (*GROW*, Eq. (4), lines 236--242)**:
  `grow`, `IsGROWEVar`, `grow_nonneg`, `grow_eq_sSup_of_domination`.
- **Section 3 (*REGROW*, Eq. (5), lines 243--251)**:
  `regrow`, `IsREGROWEVar`, `regrow_nonpos`, `regrow_eq_sSup_of_domination`,
  `eExpectation_erealLog_sub_gro`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### General optimality criteria: GRO, GROW, and REGROW -/

section OptimalityCriteria

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The optimal growth rate (GRO value) for testing null `PSet` against simple alternative `Q`. -/
noncomputable def gro (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω) : EReal :=
  sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧ r = ePower Q E }

/-- Definitional expansion of `gro`. -/
lemma gro_def (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω) :
    gro PSet Q = sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧ r = ePower Q E } :=
  rfl

/-- Predicate stating that `E` is a GRO e-variable for `PSet` against simple alternative `Q`. -/
def IsGROEVar (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω)
    (E : Ω → ℝ) : Prop :=
  IsEVariableFor PSet E ∧ ePower Q E = gro PSet Q

/-- Definitional expansion of `IsGROEVar`. -/
lemma isGROEVar_def (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω) (E : Ω → ℝ) :
    IsGROEVar PSet Q E = (IsEVariableFor PSet E ∧ ePower Q E = gro PSet Q) :=
  rfl

/-- Characterization of `IsGROEVar`. -/
lemma isGROEVar_iff {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω} {E : Ω → ℝ} :
    IsGROEVar PSet Q E ↔ IsEVariableFor PSet E ∧ ePower Q E = gro PSet Q :=
  Iff.rfl

/-- The worst-case optimal growth rate (GROW value) for testing `PSet` against `QSet`. -/
noncomputable def grow (PSet QSet : Set (ProbabilityMeasure Ω)) : EReal :=
  sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧
    r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } }

/-- Definitional expansion of `grow`. -/
lemma grow_def (PSet QSet : Set (ProbabilityMeasure Ω)) :
    grow PSet QSet = sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧
      r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } } :=
  rfl

/-- Predicate stating that `E` is a GROW e-variable for null `PSet` against `QSet`. -/
def IsGROWEVar (PSet QSet : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) : Prop :=
  IsEVariableFor PSet E ∧ sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } = grow PSet QSet

/-- Definitional expansion of `IsGROWEVar`. -/
lemma isGROWEVar_def (PSet QSet : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsGROWEVar PSet QSet E =
      (IsEVariableFor PSet E ∧ sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } = grow PSet QSet) :=
  rfl

/-- Characterization of `IsGROWEVar`. -/
lemma isGROWEVar_iff {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ} :
    IsGROWEVar PSet QSet E ↔
      IsEVariableFor PSet E ∧ sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } = grow PSet QSet :=
  Iff.rfl

/-- The worst-case optimal relative growth rate (REGROW value) for testing `PSet` against
`QSet`. -/
noncomputable def regrow (PSet QSet : Set (ProbabilityMeasure Ω)) : EReal :=
  sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧
    r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } }

/-- Definitional expansion of `regrow`. -/
lemma regrow_def (PSet QSet : Set (ProbabilityMeasure Ω)) :
    regrow PSet QSet = sSup { r : EReal | ∃ E : Ω → ℝ, IsEVariableFor PSet E ∧
      r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } } :=
  rfl

/-- Predicate stating that `E` is a REGROW e-variable for null `PSet` against `QSet`. -/
def IsREGROWEVar (PSet QSet : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) : Prop :=
  IsEVariableFor PSet E ∧
    sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } = regrow PSet QSet

/-- Definitional expansion of `IsREGROWEVar`. -/
lemma isREGROWEVar_def (PSet QSet : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsREGROWEVar PSet QSet E =
      (IsEVariableFor PSet E ∧
        sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } = regrow PSet QSet) :=
  rfl

/-- Characterization of `IsREGROWEVar`. -/
lemma isREGROWEVar_iff {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ} :
    IsREGROWEVar PSet QSet E ↔
      IsEVariableFor PSet E ∧
        sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } = regrow PSet QSet :=
  Iff.rfl

/-- Every e-variable for `PSet` has e-power under `Q` at most `gro PSet Q`. -/
theorem ePower_le_gro {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω}
    {E : Ω → ℝ} (hE : IsEVariableFor PSet E) : ePower Q E ≤ gro PSet Q :=
  le_sSup ⟨E, hE, rfl⟩

/-- The GRO value is always nonnegative because `1` is an e-variable. -/
theorem gro_nonneg (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω) :
    0 ≤ gro PSet Q :=
  (ePower_one Q).symm.trans_le (ePower_le_gro (isEVariableFor_one PSet))

/-- The GRO value is never `⊥`. -/
theorem gro_ne_bot (PSet : Set (ProbabilityMeasure Ω)) (Q : ProbabilityMeasure Ω) :
    gro PSet Q ≠ ⊥ :=
  ((EReal.bot_lt_coe 0).trans_le (gro_nonneg PSet Q)).ne'

/-- If every e-variable for `PSet` has e-power under `Q` bounded above by `(C : EReal)`, then
`gro PSet Q ≤ (C : EReal)`. -/
theorem gro_le_coe_of_bdd {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω} {C : ℝ}
    (hC : ∀ E : Ω → ℝ, IsEVariableFor PSet E → ePower Q E ≤ (C : EReal)) :
    gro PSet Q ≤ (C : EReal) :=
  sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ hC E hE

/-- If every e-variable for `PSet` has e-power under `Q` bounded above by `(C : EReal)`, then
`gro PSet Q ≠ ⊤`. -/
theorem gro_ne_top_of_bdd {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω} {C : ℝ}
    (hC : ∀ E : Ω → ℝ, IsEVariableFor PSet E → ePower Q E ≤ (C : EReal)) :
    gro PSet Q ≠ ⊤ :=
  ((gro_le_coe_of_bdd hC).trans_lt (EReal.coe_lt_top C)).ne

/-- When `Q ∈ PSet`, `gro PSet Q = 0`. -/
theorem gro_eq_zero_of_mem {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω}
    (hQ : Q ∈ PSet) : gro PSet Q = 0 := by
  refine le_antisymm ?_ (gro_nonneg PSet Q)
  refine sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ ?_
  have hEV : IsEVariable E (Q : Measure Ω) := hE.isEVariable hQ
  exact (ePower_le_log_integral_of_isEVariable Q hEV).trans
    ((erealLog_mono hEV.integral_le_one).trans_eq erealLog_one)

/-- Radon-Nikodym bound on `gro`: if `P ∈ PSet` and `Q ≤ ENNReal.ofReal M • P` with `0 < M`,
then `gro PSet Q ≤ erealLog M`. -/
theorem gro_le_erealLog_of_le_smul {PSet : Set (ProbabilityMeasure Ω)}
    {P Q : ProbabilityMeasure Ω} (hP : P ∈ PSet) {M : ℝ} (hM : 0 < M)
    (hQ : (Q : Measure Ω) ≤ ENNReal.ofReal M • (P : Measure Ω)) :
    gro PSet Q ≤ erealLog M := by
  rw [erealLog_of_pos hM]
  refine gro_le_coe_of_bdd fun E hE ↦ ?_
  have hlinP : ∫⁻ x, ENNReal.ofReal (E x) ∂(P : Measure Ω) ≤ 1 :=
    (isEVariableFor_iff_lintegral_le_one.mp hE).2.2 P hP
  have hlinQ : ∫⁻ x, ENNReal.ofReal (E x) ∂(Q : Measure Ω) ≤ ENNReal.ofReal M := by
    calc
      ∫⁻ x, ENNReal.ofReal (E x) ∂(Q : Measure Ω)
          ≤ ∫⁻ x, ENNReal.ofReal (E x) ∂(ENNReal.ofReal M • (P : Measure Ω)) :=
        lintegral_mono' hQ le_rfl
      _ = ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (E x) ∂(P : Measure Ω) := by
        rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ENNReal.ofReal M * 1 := mul_le_mul_of_nonneg_left hlinP (by positivity)
      _ = ENNReal.ofReal M := mul_one _
  have hintQ : Integrable E (Q : Measure Ω) :=
    (lintegral_ofReal_ne_top_iff_integrable hE.measurable.aestronglyMeasurable
      (Eventually.of_forall hE.nonneg)).mp (hlinQ.trans_lt ENNReal.ofReal_lt_top).ne
  have hleM : ∫ x, E x ∂(Q : Measure Ω) ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM.le,
      ofReal_integral_eq_lintegral_ofReal hintQ (Eventually.of_forall hE.nonneg)]
    exact hlinQ
  have hadd_int : Integrable (fun x ↦ Real.log M + E x / M) (Q : Measure Ω) :=
    (integrable_const (Real.log M)).add (hintQ.div_const M)
  have hpt : ∀ x, erealLog (E x) ≤ ((Real.log M + E x / M - 1 : ℝ) : EReal) := fun x ↦ by
    by_cases hx : 0 < E x
    · rw [erealLog_of_pos hx, EReal.coe_le_coe_iff]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx hM)
      rw [Real.log_div hx.ne' hM.ne'] at hlog
      linarith
    · rw [erealLog_of_nonpos (not_lt.mp hx)]; exact bot_le
  calc
    ePower Q E ≤ eExpectation Q (fun x ↦ ((Real.log M + E x / M - 1 : ℝ) : EReal)) :=
      eExpectation_mono Q hpt
    _ = ((∫ x, (Real.log M + E x / M - 1) ∂(Q : Measure Ω) : ℝ) : EReal) :=
      eExpectation_coe_of_integrable Q (hadd_int.sub (integrable_const 1))
    _ ≤ (Real.log M : EReal) := by
      rw [EReal.coe_le_coe_iff, integral_sub hadd_int (integrable_const 1),
        integral_add (f := fun _ ↦ Real.log M) (g := fun x ↦ E x / M)
          (integrable_const (Real.log M)) (hintQ.div_const M),
        integral_div, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
        one_mul, one_mul]
      linarith [(div_le_one hM).mpr hleM]

/-- Worst-case e-power of any valid e-variable is bounded above by `grow PSet QSet`. -/
theorem sInf_ePower_le_grow {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ}
    (hE : IsEVariableFor PSet E) :
    sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } ≤ grow PSet QSet :=
  le_sSup ⟨E, hE, rfl⟩

/-- When `QSet.Nonempty`, the GROW value is nonnegative (achieved at least by `1`). -/
theorem grow_nonneg {PSet QSet : Set (ProbabilityMeasure Ω)} (hQ : QSet.Nonempty) :
    0 ≤ grow PSet QSet := by
  obtain ⟨Q₀, hQ₀⟩ := hQ
  have hset : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q 1 } = 0 :=
    le_antisymm ((sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q 1 })
      ⟨Q₀, hQ₀, rfl⟩).trans_eq (ePower_one Q₀))
      (le_sInf fun _ ⟨Q, _, hs⟩ ↦ hs ▸ (ePower_one Q).ge)
  exact hset ▸ sInf_ePower_le_grow (isEVariableFor_one PSet)

/-- Worst-case relative e-power of any valid e-variable is bounded above by `regrow PSet QSet`. -/
theorem sInf_ePower_sub_gro_le_regrow {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ}
    (hE : IsEVariableFor PSet E) :
    sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } ≤ regrow PSet QSet :=
  le_sSup ⟨E, hE, rfl⟩

/-- When `QSet.Nonempty`, the REGROW value is always nonpositive. -/
theorem regrow_nonpos {PSet QSet : Set (ProbabilityMeasure Ω)} (hQ : QSet.Nonempty) :
    regrow PSet QSet ≤ 0 := by
  obtain ⟨Q₀, hQ₀⟩ := hQ
  refine sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ ?_
  refine (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q })
    ⟨Q₀, hQ₀, rfl⟩).trans ?_
  exact EReal.sub_nonpos.mpr (ePower_le_gro hE)

/-- An e-variable for `PSet` maximizing `ePower Q` over `ℰ(PSet)` is GRO. -/
theorem isGROEVar_of_forall_le {PSet : Set (ProbabilityMeasure Ω)} {Q : ProbabilityMeasure Ω}
    {E : Ω → ℝ} (hE : IsEVariableFor PSet E)
    (hmax : ∀ E' : Ω → ℝ, IsEVariableFor PSet E' → ePower Q E' ≤ ePower Q E) :
    IsGROEVar PSet Q E :=
  ⟨hE, le_antisymm (ePower_le_gro hE) (sSup_le fun _ ⟨E', hE', hr⟩ ↦ hr ▸ hmax E' hE')⟩

/-- An e-variable for `PSet` maximizing worst-case e-power over `QSet` is GROW. -/
theorem isGROWEVar_of_forall_le {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ}
    (hE : IsEVariableFor PSet E)
    (hmax : ∀ E' : Ω → ℝ, IsEVariableFor PSet E' →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E' } ≤
        sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E }) :
    IsGROWEVar PSet QSet E :=
  ⟨hE, le_antisymm (sInf_ePower_le_grow hE) (sSup_le fun _ ⟨E', hE', hr⟩ ↦ hr ▸ hmax E' hE')⟩

/-- An e-variable for `PSet` maximizing worst-case relative e-power over `QSet` is REGROW. -/
theorem isREGROWEVar_of_forall_le {PSet QSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ}
    (hE : IsEVariableFor PSet E)
    (hmax : ∀ E' : Ω → ℝ, IsEVariableFor PSet E' →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E' - gro PSet Q } ≤
        sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q }) :
    IsREGROWEVar PSet QSet E :=
  ⟨hE, le_antisymm (sInf_ePower_sub_gro_le_regrow hE)
    (sSup_le fun _ ⟨E', hE', hr⟩ ↦ hr ▸ hmax E' hE')⟩

/-- Domination reduction for `gro`: if `𝒞 ⊆ ℰ(PSet)` dominates all e-variables for `PSet`,
then `gro PSet Q` equals the supremum over `𝒞`. -/
theorem gro_eq_sSup_of_domination {PSet : Set (ProbabilityMeasure Ω)} (Q : ProbabilityMeasure Ω)
    {𝒞 : Set (Ω → ℝ)} (hsub : ∀ E ∈ 𝒞, IsEVariableFor PSet E)
    (hdom : ∀ E : Ω → ℝ, IsEVariableFor PSet E → ∃ E' ∈ 𝒞, ∀ x, E x ≤ E' x) :
    gro PSet Q = sSup { r : EReal | ∃ E ∈ 𝒞, r = ePower Q E } := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨E, hE𝒞, hr⟩ ↦ hr ▸ ePower_le_gro (hsub E hE𝒞))
  refine sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ ?_
  obtain ⟨E', hE'𝒞, hle⟩ := hdom E hE
  exact (ePower_mono Q hle).trans (le_sSup ⟨E', hE'𝒞, rfl⟩)

/-- Domination reduction for `grow`: if `𝒞 ⊆ ℰ(PSet)` dominates all e-variables for `PSet`,
then `grow PSet QSet` equals the supremum over `𝒞`. -/
theorem grow_eq_sSup_of_domination {PSet QSet : Set (ProbabilityMeasure Ω)}
    {𝒞 : Set (Ω → ℝ)} (hsub : ∀ E ∈ 𝒞, IsEVariableFor PSet E)
    (hdom : ∀ E : Ω → ℝ, IsEVariableFor PSet E → ∃ E' ∈ 𝒞, ∀ x, E x ≤ E' x) :
    grow PSet QSet = sSup { r : EReal | ∃ E ∈ 𝒞,
      r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } } := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨E, hE𝒞, hr⟩ ↦ hr ▸ sInf_ePower_le_grow (hsub E hE𝒞))
  refine sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ ?_
  obtain ⟨E', hE'𝒞, hle⟩ := hdom E hE
  have hinf : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } ≤
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E' } :=
    le_sInf fun _ ⟨Q, hQ, hs⟩ ↦ hs ▸
      (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E }) ⟨Q, hQ, rfl⟩).trans
        (ePower_mono Q hle)
  exact hinf.trans (le_sSup ⟨E', hE'𝒞, rfl⟩)

/-- Domination reduction for `regrow`: if `𝒞 ⊆ ℰ(PSet)` dominates all e-variables for `PSet`,
then `regrow PSet QSet` equals the supremum over `𝒞`. -/
theorem regrow_eq_sSup_of_domination {PSet QSet : Set (ProbabilityMeasure Ω)}
    {𝒞 : Set (Ω → ℝ)} (hsub : ∀ E ∈ 𝒞, IsEVariableFor PSet E)
    (hdom : ∀ E : Ω → ℝ, IsEVariableFor PSet E → ∃ E' ∈ 𝒞, ∀ x, E x ≤ E' x) :
    regrow PSet QSet = sSup { r : EReal | ∃ E ∈ 𝒞,
      r = sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } } := by
  refine le_antisymm ?_
    (sSup_le fun _ ⟨E, hE𝒞, hr⟩ ↦ hr ▸ sInf_ePower_sub_gro_le_regrow (hsub E hE𝒞))
  refine sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ ?_
  obtain ⟨E', hE'𝒞, hle⟩ := hdom E hE
  have hinf : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q } ≤
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E' - gro PSet Q } :=
    le_sInf fun _ ⟨Q, hQ, hs⟩ ↦ hs ▸
      (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro PSet Q })
        ⟨Q, hQ, rfl⟩).trans (EReal.sub_le_sub (ePower_mono Q hle) le_rfl)
  exact hinf.trans (le_sSup ⟨E', hE'𝒞, rfl⟩)

/-- When `gro PSet Q ≠ ⊤`, subtracting `gro PSet Q` inside `eExpectation` equals
`ePower Q E - gro PSet Q`. -/
theorem eExpectation_erealLog_sub_gro {PSet : Set (ProbabilityMeasure Ω)}
    {Q : ProbabilityMeasure Ω} {E : Ω → ℝ} (hE : Measurable E) (hfin : gro PSet Q ≠ ⊤) :
    eExpectation Q (fun x ↦ erealLog (E x) - gro PSet Q) = ePower Q E - gro PSet Q := by
  have hbot : gro PSet Q ≠ ⊥ := gro_ne_bot PSet Q
  lift gro PSet Q to ℝ using ⟨hfin, hbot⟩ with r
  exact eExpectation_sub_coe Q (measurable_erealLog.comp hE) r

end OptimalityCriteria

end Papers.arxiv_2601_11347
