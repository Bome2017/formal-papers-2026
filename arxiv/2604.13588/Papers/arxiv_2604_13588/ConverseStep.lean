module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2604_13588.Formulation

/-!
# One-Hop One-Time-Step Mutual-Information Recurrence for Tandem BECs

This module establishes the information-theoretic building blocks and one-hop one-time-step mutual
information recurrence for communicating over a heterogeneous tandem of binary erasure channels
with global state information (GSI). We define base-2 discrete Shannon entropy, conditional
entropy, mutual information, conditional mutual information, and binary entropy, define the prefix
observation random variables on `TandemSampleSpace`, and prove the exact erasure-gate mutual
information increment identity together with its hop-`0` and hop-`(i + 1)` linear and ratio upper
bounds.

## Main declarations

- `Papers.«arxiv-2604.13588».instMeasurableSpaceBECOutput`,
  `Papers.«arxiv-2604.13588».instDiscreteMeasurableSpaceBECOutput`: scoped discrete
  measurable-space instances on `BECOutput`.
- `Papers.«arxiv-2604.13588».shannonEntropyBits`, `Papers.«arxiv-2604.13588».condEntropyBits`,
  `Papers.«arxiv-2604.13588».mutualInfoBits`, `Papers.«arxiv-2604.13588».condMutualInfoBits`,
  `Papers.«arxiv-2604.13588».binEntropyBits`: base-2 Shannon entropy, conditional entropy, mutual
  information, conditional mutual information, and binary entropy normalized by $\log 2$.
- `Papers.«arxiv-2604.13588».tandemMsg`, `Papers.«arxiv-2604.13588».gsiRxPrefix`,
  `Papers.«arxiv-2604.13588».linkStatePrefix`, `Papers.«arxiv-2604.13588».gsiObsPrefix`: message,
  channel-output prefix, and network-state prefix random variables on `TandemSampleSpace`.
- `Papers.«arxiv-2604.13588».mutualInfoBits_rxPrefix_stateSucc_eq`: invariance of prefix mutual
  information under appending one future network-state time slice.
- `Papers.«arxiv-2604.13588».mutualInfoBits_gsiObsPrefix_succ_sub`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_hop_zero_step_le`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_hop_zero_ratio_le`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_hop_succ_step_le`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_hop_succ_ratio_le`: one-hop one-time-step mutual
  information identity and inequalities in linear and ratio forms.

## Source correspondence

Corresponds to `arXiv_v1/sec_converse.tex`
(`\label{lem: conv_1hopt1timegap}`, `\label{eq: MI_1i1n_ratio_0}`,
`\label{eq: MI_1i1n_ratio_gen}`) in `arXiv:2604.13588v1`.
-/

public section

namespace Papers.arxiv_2604_13588

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Discrete Measurable Space on `BECOutput` -/

/-- Discrete measurable-space instance on `BECOutput` (`Option Bool`). -/
scoped instance instMeasurableSpaceBECOutput : MeasurableSpace BECOutput := ⊤

/-- Singleton-measurable / discrete measurable-space instance on `BECOutput`. -/
scoped instance instDiscreteMeasurableSpaceBECOutput : DiscreteMeasurableSpace BECOutput :=
  ⟨fun _ ↦ trivial⟩

/-! ### Base-2 Entropy, Conditional Entropy, and Mutual Information -/

/-- Base-2 discrete Shannon entropy `H_2(U)` (in bits) of a finite-valued random variable `U`
under measure `P`. -/
noncomputable def shannonEntropyBits {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log 2

/-- Unfolding equation for `shannonEntropyBits`. -/
theorem shannonEntropyBits_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBits U P = InformationTheory.shannonEntropyRVReal U P / Real.log 2 := by rfl

/-- Base-2 discrete conditional Shannon entropy `H_2(U | V)` (in bits) of `U` given `V` under
measure `P`. -/
noncomputable def condEntropyBits {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

/-- Unfolding equation for `condEntropyBits`. -/
theorem condEntropyBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBits U V P = InformationTheory.condEntropyRVReal U V P / Real.log 2 := by rfl

/-- Base-2 mutual information `I_2(U; V)` (in bits) between random variables `U` and `V` under
measure `P`. -/
noncomputable def mutualInfoBits {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2

/-- Unfolding equation for `mutualInfoBits`. -/
theorem mutualInfoBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoBits U V P = (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2 := by rfl

/-- Base-2 conditional mutual information `I_2(U; V | W)` (in bits) of `U` and `V` given `W`
under measure `P`. -/
noncomputable def condMutualInfoBits {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  InformationTheory.condMutualInfoRVReal U V W P / Real.log 2

/-- Unfolding equation for `condMutualInfoBits`. -/
theorem condMutualInfoBits_def {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoBits U V W P =
      InformationTheory.condMutualInfoRVReal U V W P / Real.log 2 := by rfl

/-- Base-2 binary entropy function `h_2(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Unfolding equation for `binEntropyBits`. -/
theorem binEntropyBits_def (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by rfl

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Nonnegativity of base-2 mutual information `mutualInfoBits`. -/
theorem mutualInfoBits_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutualInfoBits U V P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Nonnegativity of base-2 conditional entropy `condEntropyBits`. -/
theorem condEntropyBits_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyBits U V P :=
  div_nonneg (InformationTheory.condEntropyRVReal_nonneg U V P) log_two_pos.le

/-- Nonnegativity of base-2 conditional mutual information `condMutualInfoBits`. -/
theorem condMutualInfoBits_nonneg {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    0 ≤ condMutualInfoBits U V W P :=
  div_nonneg (InformationTheory.condMutualInfoRVReal_nonneg hU hV hW) log_two_pos.le

/-- Entropy-reduction identity `I_2(U; V) = H_2(U) - H_2(U | V)` in bits. -/
theorem mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBits U V P = shannonEntropyBits U P - condEntropyBits U V P := by
  rw [mutualInfoBits_def, shannonEntropyBits_def, condEntropyBits_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div]

/-- Upper bound `binEntropyBits p ≤ 1` for all `p : ℝ`. -/
theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  rw [binEntropyBits_def, div_le_one log_two_pos]; exact Real.binEntropy_le_log_two

/-- Characterization `binEntropyBits p = 1 ↔ p = 1 / 2`. -/
theorem binEntropyBits_eq_one_iff (p : ℝ) : binEntropyBits p = 1 ↔ p = 1 / 2 := by
  rw [binEntropyBits_def, div_eq_one_iff_eq log_two_pos.ne', Real.binEntropy_eq_log_two, one_div]

/-- Continuity of `binEntropyBits` on `ℝ`. -/
theorem continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-! ### Tandem Observation Random Variables -/

/-- Source message random variable `M : TandemSampleSpace m k t → Fin (2 ^ m)`. -/
def tandemMsg (m k t : ℕ) (ω : TandemSampleSpace m k t) : Fin (2 ^ m) := ω.1

/-- Unfolding equation for `tandemMsg`. -/
theorem tandemMsg_def (m k t : ℕ) : tandemMsg m k t = fun ω ↦ ω.1 := by rfl

@[simp]
theorem tandemMsg_apply (m k t : ℕ) (ω : TandemSampleSpace m k t) :
    tandemMsg m k t ω = ω.1 := by rfl

/-- Prefix `Y_i[0..n-1]` of the first `n` channel outputs on hop `i` under GSI policy `pol`. -/
def gsiRxPrefix {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ) (hn : n ≤ t)
    (ω : TandemSampleSpace m k t) : Fin n → BECOutput :=
  fun r ↦ gsiRx pol ω i ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩

/-- Unfolding equation for `gsiRxPrefix`. -/
theorem gsiRxPrefix_def {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ)
    (hn : n ≤ t) (ω : TandemSampleSpace m k t) :
    gsiRxPrefix pol i n hn ω = fun r ↦ gsiRx pol ω i ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩ := by rfl

@[simp]
theorem gsiRxPrefix_apply {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ)
    (hn : n ≤ t) (ω : TandemSampleSpace m k t) (r : Fin n) :
    gsiRxPrefix pol i n hn ω r = gsiRx pol ω i ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩ := by rfl

/-- Prefix `S^n` of all network link-state indicators across hops `0..k-1` and times `0..n-1`. -/
def linkStatePrefix {m k t : ℕ} (n : ℕ) (hn : n ≤ t)
    (ω : TandemSampleSpace m k t) : Fin k × Fin n → Bool :=
  fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn⟩)

/-- Unfolding equation for `linkStatePrefix`. -/
theorem linkStatePrefix_def {m k t : ℕ} (n : ℕ) (hn : n ≤ t)
    (ω : TandemSampleSpace m k t) :
    linkStatePrefix n hn ω = fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn⟩) := by
  rfl

@[simp]
theorem linkStatePrefix_apply {m k t : ℕ} (n : ℕ) (hn : n ≤ t)
    (ω : TandemSampleSpace m k t) (p : Fin k × Fin n) :
    linkStatePrefix n hn ω p = ω.2 (p.1, ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn⟩) := by
  rfl

/-- Joint observation `(Y_i[0..n-1], S^n)` available from hop `i` outputs and global states
after `n` channel uses. -/
def gsiObsPrefix {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ) (hn : n ≤ t)
    (ω : TandemSampleSpace m k t) : (Fin n → BECOutput) × (Fin k × Fin n → Bool) :=
  (gsiRxPrefix pol i n hn ω, linkStatePrefix n hn ω)

/-- Unfolding equation for `gsiObsPrefix`. -/
theorem gsiObsPrefix_def {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ)
    (hn : n ≤ t) (ω : TandemSampleSpace m k t) :
    gsiObsPrefix pol i n hn ω = (gsiRxPrefix pol i n hn ω, linkStatePrefix n hn ω) := by
  rfl

@[simp]
theorem gsiObsPrefix_fst {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ)
    (hn : n ≤ t) (ω : TandemSampleSpace m k t) :
    (gsiObsPrefix pol i n hn ω).1 = gsiRxPrefix pol i n hn ω := by
  rfl

@[simp]
theorem gsiObsPrefix_snd {m k t : ℕ} (pol : GSIRelayPolicy m k t) (i : Fin k) (n : ℕ)
    (hn : n ≤ t) (ω : TandemSampleSpace m k t) :
    (gsiObsPrefix pol i n hn ω).2 = linkStatePrefix n hn ω := by
  rfl

/-- Base-2 Shannon entropy of the uniform `m`-bit message `tandemMsg m k t` equals `m`. -/
theorem shannonEntropyBits_tandemMsg (m k t : ℕ) (ε : ℕ → ℝ) :
    shannonEntropyBits (tandemMsg m k t) (tandemMeasure m k t ε) = (m : ℝ) := by
  rw [shannonEntropyBits_def, InformationTheory.shannonEntropyRVReal_def]
  have hmap : (tandemMeasure m k t ε).map (tandemMsg m k t) = msgMeasure m := by
    rw [tandemMeasure_eq_prod]
    exact Measure.fst_prod
  rw [hmap]
  have hunif : ∀ msg : Fin (2 ^ m),
      msgMeasure m {msg} = (Fintype.card (Fin (2 ^ m)) : ℝ≥0∞)⁻¹ := by
    intro msg
    rw [msgMeasure_singleton, Fintype.card_fin]
    simp
  rw [(InformationTheory.shannonEntropyReal_eq_log_card_iff (msgMeasure m)).mpr hunif,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ log_two_pos.ne']

/-- Base-2 Shannon entropy of a uniform `1`-bit message equals `1`. -/
theorem shannonEntropyBits_tandemMsg_one (k t : ℕ) (ε : ℕ → ℝ) :
    shannonEntropyBits (tandemMsg 1 k t) (tandemMeasure 1 k t ε) = 1 := by
  simpa using shannonEntropyBits_tandemMsg 1 k t ε

/-! ### Causality, Past-Future Independence, and Erasure-Gate Conditional Entropy -/

private theorem condEntropyRVReal_eq_sum {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (A : Ω → X) (B : Ω → Y) (P : Measure Ω)
    (hA : Measurable A) (hB : Measurable B) :
    InformationTheory.condEntropyRVReal A B P =
      ∑ y : Y, ∑ x : X,
        P.real {ω | A ω = x ∧ B ω = y} *
          Real.log (P.real {ω | B ω = y} / P.real {ω | A ω = x ∧ B ω = y}) := by
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  have hAB : Measurable (fun ω ↦ (A ω, B ω)) := hA.prodMk hB
  have hsnd : (P.map fun ω ↦ (A ω, B ω)).snd = P.map B := by
    rw [Measure.snd, Measure.map_map measurable_snd hAB]
    rfl
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hxy : (P.map fun ω ↦ (A ω, B ω)).real {(x, y)} = P.real {ω | A ω = x ∧ B ω = y} := by
    rw [measureReal_def, Measure.map_apply hAB MeasurableSet.of_discrete, ← measureReal_def]
    congr 1
    ext ω
    simp
  have hy : (P.map fun ω ↦ (A ω, B ω)).snd.real {y} = P.real {ω | B ω = y} := by
    rw [hsnd, measureReal_def, Measure.map_apply hB MeasurableSet.of_discrete, ← measureReal_def]
    rfl
  rw [hxy, hy]

private theorem measureReal_eq_zero_of_subset_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s t : Set Ω} (hst : s ⊆ t) (ht : P.real t = 0) :
    P.real s = 0 :=
  le_antisymm ((measureReal_mono hst).trans_eq ht) measureReal_nonneg

private theorem condEntropyRVReal_erasure_gate {Ω Φ X W Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Φ] [DiscreteMeasurableSpace Φ]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [Fintype Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (π₁ : Ω → Φ) (R : Ω → Γ) (hπ₁ : Measurable π₁) (hR : Measurable R)
    (hindep : ∀ (S : Set Φ) (r : Γ),
      P.real {ω | π₁ ω ∈ S ∧ R ω = r} = P.real {ω | π₁ ω ∈ S} * P.real {ω | R ω = r})
    (u₀ : Φ → X) (z₀ : Φ → Bool) (c₀ : Φ → W) (gate : Γ → Bool) :
    let U : Ω → X := fun ω ↦ u₀ (π₁ ω)
    let Z : Ω → Bool := fun ω ↦ z₀ (π₁ ω)
    let C : Ω → W := fun ω ↦ c₀ (π₁ ω)
    let Zout : Ω → BECOutput := fun ω ↦ if gate (R ω) then some (Z ω) else none
    InformationTheory.condEntropyRVReal U (fun ω ↦ ((Zout ω, R ω), C ω)) P =
      P.real {ω | gate (R ω) = true} *
          InformationTheory.condEntropyRVReal U (fun ω ↦ (Z ω, C ω)) P +
        P.real {ω | gate (R ω) = false} *
          InformationTheory.condEntropyRVReal U C P := by
  classical
  intro U Z C Zout
  have hU : Measurable U := Measurable.of_discrete.comp hπ₁
  have hZ : Measurable Z := Measurable.of_discrete.comp hπ₁
  have hC : Measurable C := Measurable.of_discrete.comp hπ₁
  have hZout : Measurable Zout := by
    have hg : Measurable (fun p : Bool × Bool ↦ if p.1 then some p.2 else (none : BECOutput)) :=
      Measurable.of_discrete
    exact hg.comp ((Measurable.of_discrete.comp hR).prodMk hZ)
  rw [condEntropyRVReal_eq_sum U (fun ω ↦ ((Zout ω, R ω), C ω)) P hU
    ((hZout.prodMk hR).prodMk hC)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset BECOutput)) (t := (Finset.univ : Finset Γ))]
  have hfiber : ∀ r : Γ,
      (∑ y : BECOutput, ∑ c : W, ∑ x : X,
          P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((y, r), c)} *
            Real.log (P.real {ω | ((Zout ω, R ω), C ω) = ((y, r), c)} /
              P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((y, r), c)})) =
        if gate r then
          P.real {ω | R ω = r} * InformationTheory.condEntropyRVReal U (fun ω ↦ (Z ω, C ω)) P
        else
          P.real {ω | R ω = r} * InformationTheory.condEntropyRVReal U C P := by
    intro r
    by_cases hr : P.real {ω | R ω = r} = 0
    · have hzero : ∀ (y : BECOutput) (c : W) (x : X),
          P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((y, r), c)} = 0 := by
        intro y c x
        refine measureReal_eq_zero_of_subset_zero (fun ω hω ↦ ?_) hr
        exact (Prod.ext_iff.mp (Prod.ext_iff.mp hω.2).1).2
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
      simp [hr]
    · cases hgr : gate r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Fintype.sum_option]
        have hsome : ∀ b : Bool,
            (∑ c : W, ∑ x : X,
              P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((some b, r), c)} *
                Real.log (P.real {ω | ((Zout ω, R ω), C ω) = ((some b, r), c)} /
                  P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((some b, r), c)})) = 0 := by
          intro b
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
          have hemp : {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((some b, r), c)} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ h2
            obtain ⟨hpair, _⟩ := Prod.ext_iff.mp h2
            obtain ⟨hz, hrr⟩ := Prod.ext_iff.mp hpair
            dsimp only at hz hrr
            have hz' : Zout ω = none :=
              ite_eq_right_iff.mpr fun hg ↦ absurd (hrr ▸ hg) (by simp [hgr])
            rw [hz'] at hz; simp at hz
          rw [hemp]; simp
        simp_rw [hsome, Finset.sum_const_zero, add_zero]
        rw [condEntropyRVReal_eq_sum U C P hU hC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hset1 : {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((none, r), c)} =
            {ω | π₁ ω ∈ {z | u₀ z = x ∧ c₀ z = c} ∧ R ω = r} := by
          ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Zout, U, C]
          exact ⟨fun ⟨hx, ⟨_, hrr⟩, hc⟩ ↦ ⟨⟨hx, hc⟩, hrr⟩,
            fun ⟨⟨hx, hc⟩, hrr⟩ ↦ ⟨hx, ⟨by rw [hrr, hgr]; rfl, hrr⟩, hc⟩⟩
        have hset2 : {ω | ((Zout ω, R ω), C ω) = ((none, r), c)} =
            {ω | π₁ ω ∈ {z | c₀ z = c} ∧ R ω = r} := by
          ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Zout, C]
          exact ⟨fun ⟨⟨_, hrr⟩, hc⟩ ↦ ⟨hc, hrr⟩,
            fun ⟨hc, hrr⟩ ↦ ⟨⟨by rw [hrr, hgr]; rfl, hrr⟩, hc⟩⟩
        rw [hset1, hset2, hindep, hindep, mul_div_mul_right _ _ hr]
        change (P.real {ω | U ω = x ∧ C ω = c} * P.real {ω | R ω = r}) *
            Real.log (P.real {ω | C ω = c} / P.real {ω | U ω = x ∧ C ω = c}) = _
        ring
      · simp only [↓reduceIte]
        rw [Fintype.sum_option]
        have hnone :
            (∑ c : W, ∑ x : X,
              P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((none, r), c)} *
                Real.log (P.real {ω | ((Zout ω, R ω), C ω) = ((none, r), c)} /
                  P.real {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((none, r), c)})) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
          have hemp : {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((none, r), c)} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ h2
            obtain ⟨hpair, _⟩ := Prod.ext_iff.mp h2
            obtain ⟨hz, hrr⟩ := Prod.ext_iff.mp hpair
            dsimp only at hz hrr
            have hz' : Zout ω = some (Z ω) :=
              ite_eq_left_iff.mpr fun hg ↦ absurd (hrr ▸ hgr) hg
            rw [hz'] at hz; simp at hz
          rw [hemp]; simp
        rw [hnone, zero_add, condEntropyRVReal_eq_sum U (fun ω ↦ (Z ω, C ω)) P hU (hZ.prodMk hC),
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hset1 : {ω | U ω = x ∧ ((Zout ω, R ω), C ω) = ((some b, r), c)} =
            {ω | π₁ ω ∈ {z | u₀ z = x ∧ (z₀ z, c₀ z) = (b, c)} ∧ R ω = r} := by
          ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Zout, U, Z, C]
          constructor
          · rintro ⟨hx, ⟨hz, hrr⟩, hc⟩
            rw [hrr, hgr] at hz; simp only [↓reduceIte, Option.some.injEq] at hz
            exact ⟨⟨hx, hz, hc⟩, hrr⟩
          · exact fun ⟨⟨hx, hz, hc⟩, hrr⟩ ↦ ⟨hx, ⟨by rw [hrr, hgr, hz]; rfl, hrr⟩, hc⟩
        have hset2 : {ω | ((Zout ω, R ω), C ω) = ((some b, r), c)} =
            {ω | π₁ ω ∈ {z | (z₀ z, c₀ z) = (b, c)} ∧ R ω = r} := by
          ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Zout, Z, C]
          constructor
          · rintro ⟨⟨hz, hrr⟩, hc⟩
            rw [hrr, hgr] at hz; simp only [↓reduceIte, Option.some.injEq] at hz
            exact ⟨⟨hz, hc⟩, hrr⟩
          · exact fun ⟨⟨hz, hc⟩, hrr⟩ ↦ ⟨⟨by rw [hrr, hgr, hz]; rfl, hrr⟩, hc⟩
        rw [hset1, hset2, hindep, hindep, mul_div_mul_right _ _ hr]
        change (P.real {ω | U ω = x ∧ (Z ω, C ω) = (b, c)} * P.real {ω | R ω = r}) *
            Real.log (P.real {ω | (Z ω, C ω) = (b, c)} /
              P.real {ω | U ω = x ∧ (Z ω, C ω) = (b, c)}) = _
        ring
  simp_rw [hfiber]
  have hpart : ∀ b : Bool,
      P.real {ω | gate (R ω) = b} =
        ∑ r ∈ Finset.univ.filter (fun r : Γ ↦ gate r = b), P.real {ω | R ω = r} := by
    intro b
    have hunion : {ω | gate (R ω) = b} =
        ⋃ r ∈ Finset.univ.filter (fun r : Γ ↦ gate r = b), {ω | R ω = r} := by ext ω; simp
    rw [hunion, measureReal_biUnion_finset]
    · exact fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    · exact fun r _ ↦ hR (MeasurableSet.singleton r)
  have hsplit :
      (∑ r : Γ,
        if gate r then
          P.real {ω | R ω = r} * InformationTheory.condEntropyRVReal U (fun ω ↦ (Z ω, C ω)) P
        else
          P.real {ω | R ω = r} * InformationTheory.condEntropyRVReal U C P) =
      (∑ r ∈ Finset.univ.filter (fun r : Γ ↦ gate r = true), P.real {ω | R ω = r}) *
          InformationTheory.condEntropyRVReal U (fun ω ↦ (Z ω, C ω)) P +
      (∑ r ∈ Finset.univ.filter (fun r : Γ ↦ gate r = false), P.real {ω | R ω = r}) *
          InformationTheory.condEntropyRVReal U C P := by
    simp only [Bool.eq_false_iff]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_ite]
  rw [hsplit, ← hpart true, ← hpart false]

private theorem condEntropyRVReal_indep_extra {Ω Φ X W Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Φ] [DiscreteMeasurableSpace Φ]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [Fintype Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (π₁ : Ω → Φ) (R : Ω → Γ) (hπ₁ : Measurable π₁) (hR : Measurable R)
    (hindep : ∀ (S : Set Φ) (r : Γ),
      P.real {ω | π₁ ω ∈ S ∧ R ω = r} = P.real {ω | π₁ ω ∈ S} * P.real {ω | R ω = r})
    (u₀ : Φ → X) (c₀ : Φ → W) :
    InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω)) (fun ω ↦ (R ω, c₀ (π₁ ω))) P =
      InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω)) (fun ω ↦ c₀ (π₁ ω)) P := by
  have hgate := condEntropyRVReal_erasure_gate π₁ R hπ₁ hR hindep u₀ (fun _ ↦ false) c₀
    (fun _ ↦ false)
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hgate
  have hfalse : P.real {ω : Ω | false = true} = 0 := by simp
  have htrue : P.real {ω : Ω | false = false} = 1 := by simp [measureReal_def]
  rw [hfalse, zero_mul, zero_add, htrue, one_mul] at hgate
  have hU : AEMeasurable (fun ω ↦ u₀ (π₁ ω)) P := (Measurable.of_discrete.comp hπ₁).aemeasurable
  have hC : Measurable (fun ω ↦ c₀ (π₁ ω)) := Measurable.of_discrete.comp hπ₁
  have hle1 : InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω))
        (fun ω ↦ (((none : BECOutput), R ω), c₀ (π₁ ω))) P ≤
      InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω)) (fun ω ↦ (R ω, c₀ (π₁ ω))) P :=
    InformationTheory.condEntropyRVReal_le_comp_right hU
      (((measurable_const.prodMk hR).prodMk hC).aemeasurable)
      (h := fun p : (BECOutput × Γ) × W ↦ (p.1.2, p.2)) Measurable.of_discrete
  have hle2 : InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω))
        (fun ω ↦ (R ω, c₀ (π₁ ω))) P ≤
      InformationTheory.condEntropyRVReal (fun ω ↦ u₀ (π₁ ω))
        (fun ω ↦ (((none : BECOutput), R ω), c₀ (π₁ ω))) P :=
    InformationTheory.condEntropyRVReal_le_comp_right hU ((hR.prodMk hC).aemeasurable)
      (h := fun q : Γ × W ↦ (((none : BECOutput), q.1), q.2)) Measurable.of_discrete
  exact (le_antisymm hle2 hle1).trans hgate

private abbrev PastState (m k t n : ℕ) :=
  Fin (2 ^ m) × ({q : Fin k × Fin t // q.2.1 < n} → Bool)

private def pastProj (m k t n : ℕ) (ω : TandemSampleSpace m k t) : PastState m k t n :=
  (ω.1, fun q ↦ ω.2 q.1)

private def futureProj (m k t n : ℕ) (ω : TandemSampleSpace m k t) :
    {q : Fin k × Fin t // ¬ q.2.1 < n} → Bool :=
  fun q ↦ ω.2 q.1

private def embedPast {m k t n : ℕ} (z : PastState m k t n) : TandemSampleSpace m k t :=
  (z.1, fun q ↦ if h : q.2.1 < n then z.2 ⟨q, h⟩ else false)

private def linkStateSlice (m k t : ℕ) (n : Fin t) (ω : TandemSampleSpace m k t) :
    Fin k → Bool :=
  fun j ↦ ω.2 (j, n)

private theorem tandemMeasure_past_future_indep (m k t : ℕ) (ε : ℕ → ℝ) (n : ℕ)
    (S₁ : Set (PastState m k t n))
    (S₂ : Set ({q : Fin k × Fin t // ¬ q.2.1 < n} → Bool)) :
    (tandemMeasure m k t ε).real {ω | pastProj m k t n ω ∈ S₁ ∧ futureProj m k t n ω ∈ S₂} =
      (tandemMeasure m k t ε).real {ω | pastProj m k t n ω ∈ S₁} *
        (tandemMeasure m k t ε).real {ω | futureProj m k t n ω ∈ S₂} := by
  let ν : Fin k × Fin t → Measure Bool := fun p ↦
    ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k × Fin t ↦ Bool)
    (fun q : Fin k × Fin t ↦ q.2.1 < n)
  have hmp : MeasurePreserving e (linkStateMeasure k t ε)
      ((Measure.pi fun q : {q // q.2.1 < n} ↦ ν q.1).prod
        (Measure.pi fun q : {q // ¬ q.2.1 < n} ↦ ν q.1)) := by
    rw [linkStateMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd ν (fun q : Fin k × Fin t ↦ q.2.1 < n)
  let μ_lt := Measure.pi fun q : {q : Fin k × Fin t // q.2.1 < n} ↦ ν q.1
  let μ_ge := Measure.pi fun q : {q : Fin k × Fin t // ¬ q.2.1 < n} ↦ ν q.1
  have hjoint : ∀ (A : Set (PastState m k t n))
      (B : Set ({q : Fin k × Fin t // ¬ q.2.1 < n} → Bool)),
      tandemMeasure m k t ε {ω | pastProj m k t n ω ∈ A ∧ futureProj m k t n ω ∈ B} =
        (∫⁻ msg, μ_lt {u | (msg, u) ∈ A} ∂msgMeasure m) * μ_ge B := by
    intro A B
    rw [tandemMeasure_eq_prod, Measure.prod_apply MeasurableSet.of_discrete]
    have hslice : ∀ msg : Fin (2 ^ m),
        linkStateMeasure k t ε
            (Prod.mk msg ⁻¹' {ω | pastProj m k t n ω ∈ A ∧ futureProj m k t n ω ∈ B}) =
          μ_lt {u | (msg, u) ∈ A} * μ_ge B := by
      intro msg
      have hpre : Prod.mk msg ⁻¹' {ω | pastProj m k t n ω ∈ A ∧ futureProj m k t n ω ∈ B} =
          e ⁻¹' ({u | (msg, u) ∈ A} ×ˢ B) := by
        ext s
        rfl
      rw [hpre, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
        Measure.prod_prod]
    simp_rw [hslice, lintegral_mul_const _ Measurable.of_discrete]
  have hpast : tandemMeasure m k t ε {ω | pastProj m k t n ω ∈ S₁} =
      ∫⁻ msg, μ_lt {u | (msg, u) ∈ S₁} ∂msgMeasure m := by
    have h := hjoint S₁ Set.univ
    simp only [Set.mem_univ, and_true, measure_univ, mul_one] at h
    exact h
  have hfut : tandemMeasure m k t ε {ω | futureProj m k t n ω ∈ S₂} = μ_ge S₂ := by
    have h := hjoint Set.univ S₂
    simp only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, lintegral_const,
      one_mul] at h
    exact h
  rw [measureReal_def, hjoint S₁ S₂, ← hpast, ← hfut, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]

private theorem tandemMeasure_past_slice_indep (m k t : ℕ) (ε : ℕ → ℝ) (n : Fin t)
    (S : Set (PastState m k t n.1)) (r : Fin k → Bool) :
    (tandemMeasure m k t ε).real {ω | pastProj m k t n.1 ω ∈ S ∧ linkStateSlice m k t n ω = r} =
      (tandemMeasure m k t ε).real {ω | pastProj m k t n.1 ω ∈ S} *
        (tandemMeasure m k t ε).real {ω | linkStateSlice m k t n ω = r} := by
  let S₂ : Set ({q : Fin k × Fin t // ¬ q.2.1 < n.1} → Bool) :=
    {g | (fun j : Fin k ↦ g ⟨(j, n), Nat.lt_irrefl n.1⟩) = r}
  exact tandemMeasure_past_future_indep m k t ε n.1 S S₂

private theorem gsiTx_congr_past {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    {ω₁ ω₂ : TandemSampleSpace m k t} {nBound : ℕ}
    (hmsg : ω₁.1 = ω₂.1)
    (hs : ∀ (j : Fin k) (u : Fin t), u.1 < nBound → ω₁.2 (j, u) = ω₂.2 (j, u))
    (i : Fin k) (n : Fin t) (hn : n.1 ≤ nBound) :
    gsiTx pol ω₁ i n = gsiTx pol ω₂ i n := by
  obtain ⟨iVal, hi⟩ := i
  induction iVal generalizing n with
  | zero =>
      rw [gsiTx_zero, gsiTx_zero, hmsg]
      congr 1
      ext p
      exact hs p.1 ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩ (Nat.lt_of_lt_of_le p.2.2 hn)
  | succ iVal ih =>
      have prevHi : iVal < k := Nat.lt_of_succ_lt hi
      rw [gsiTx_succ, gsiTx_succ]
      have hrx :
          (fun r : Fin n.1 ↦
            gsiRx pol ω₁ ⟨iVal, prevHi⟩ ⟨r.1, Nat.lt_trans r.2 n.2⟩) =
          (fun r : Fin n.1 ↦
            gsiRx pol ω₂ ⟨iVal, prevHi⟩ ⟨r.1, Nat.lt_trans r.2 n.2⟩) := by
        ext r
        have hlt : r.1 < nBound := Nat.lt_of_lt_of_le r.2 hn
        rw [gsiRx_def, gsiRx_def, hs ⟨iVal, prevHi⟩ ⟨r.1, Nat.lt_trans r.2 n.2⟩ hlt,
          ih ⟨r.1, Nat.lt_trans r.2 n.2⟩ hlt.le prevHi]
      have hst :
          (fun p : Fin k × Fin n.1 ↦ ω₁.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)) =
          (fun p : Fin k × Fin n.1 ↦ ω₂.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)) := by
        ext p
        exact hs p.1 ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩ (Nat.lt_of_lt_of_le p.2.2 hn)
      rw [hrx, hst]

private theorem gsiRx_congr_past {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    {ω₁ ω₂ : TandemSampleSpace m k t} {nBound : ℕ}
    (hmsg : ω₁.1 = ω₂.1)
    (hs : ∀ (j : Fin k) (u : Fin t), u.1 < nBound → ω₁.2 (j, u) = ω₂.2 (j, u))
    (i : Fin k) (n : Fin t) (hn : n.1 < nBound) :
    gsiRx pol ω₁ i n = gsiRx pol ω₂ i n := by
  rw [gsiRx_def, gsiRx_def, hs i n hn, gsiTx_congr_past pol hmsg hs i n hn.le]

private theorem embedPast_pastProj_snd {m k t b : ℕ} (ω : TandemSampleSpace m k t)
    (j : Fin k) (u : Fin t) (hu : u.1 < b) :
    (embedPast (pastProj m k t b ω)).2 (j, u) = ω.2 (j, u) := by
  dsimp [embedPast, pastProj]
  exact dite_eq_left_iff.mpr fun h ↦ absurd hu h

private theorem gsiTx_embedPast_pastProj {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ω : TandemSampleSpace m k t) (i : Fin k) (n : Fin t) :
    gsiTx pol (embedPast (pastProj m k t n.1 ω)) i n = gsiTx pol ω i n :=
  gsiTx_congr_past pol (ω₁ := embedPast (pastProj m k t n.1 ω)) (ω₂ := ω)
    rfl (embedPast_pastProj_snd ω) i n le_rfl

private theorem gsiObsPrefix_embedPast_pastProj {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (i : Fin k) (n : ℕ) (hn : n ≤ t) (ω : TandemSampleSpace m k t) :
    gsiObsPrefix pol i n hn (embedPast (pastProj m k t n ω)) = gsiObsPrefix pol i n hn ω := by
  rw [gsiObsPrefix_def, gsiObsPrefix_def]
  refine Prod.ext (funext fun r ↦ ?_)
    (funext fun p ↦ embedPast_pastProj_snd ω p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn⟩ p.2.2)
  dsimp only
  rw [gsiRxPrefix_apply, gsiRxPrefix_apply]
  exact gsiRx_congr_past pol (ω₁ := embedPast (pastProj m k t n ω)) (ω₂ := ω)
    rfl (embedPast_pastProj_snd ω) i ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩ r.2

private theorem condEntropyRVReal_gsiObsPrefix_succ_eq {m k t : ℕ}
    (pol : GSIRelayPolicy m k t) (ε : ℕ → ℝ) (i : Fin k) (n : ℕ) (hn1 : n + 1 ≤ t) :
    InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (gsiObsPrefix pol i (n + 1) hn1) (tandemMeasure m k t ε) =
      InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
          gsiObsPrefix pol i n (Nat.le_of_succ_le hn1) ω))
        (tandemMeasure m k t ε) := by
  let hn0 : n ≤ t := Nat.le_of_succ_le hn1
  let P := tandemMeasure m k t ε
  let splitObs : ((Fin (n + 1) → BECOutput) × (Fin k × Fin (n + 1) → Bool)) →
      ((BECOutput × (Fin k → Bool)) × ((Fin n → BECOutput) × (Fin k × Fin n → Bool))) :=
    fun obs ↦
      ((obs.1 ⟨n, Nat.lt_succ_self n⟩, fun j ↦ obs.2 (j, ⟨n, Nat.lt_succ_self n⟩)),
        (fun r ↦ obs.1 ⟨r.1, Nat.lt_succ_of_lt r.2⟩,
          fun p ↦ obs.2 (p.1, ⟨p.2.1, Nat.lt_succ_of_lt p.2.2⟩)))
  let mergeObs :
      ((BECOutput × (Fin k → Bool)) × ((Fin n → BECOutput) × (Fin k × Fin n → Bool))) →
        ((Fin (n + 1) → BECOutput) × (Fin k × Fin (n + 1) → Bool)) :=
    fun q ↦
      (fun r ↦ if hr : r.1 < n then q.2.1 ⟨r.1, hr⟩ else q.1.1,
        fun p ↦ if hp : p.2.1 < n then q.2.2 (p.1, ⟨p.2.1, hp⟩) else q.1.2 p.1)
  have hsplit_comp : splitObs ∘ gsiObsPrefix pol i (n + 1) hn1 =
      fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
        gsiObsPrefix pol i n hn0 ω) := by
    funext ω; rfl
  have hmerge_comp : mergeObs ∘
      (fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
        gsiObsPrefix pol i n hn0 ω)) = gsiObsPrefix pol i (n + 1) hn1 := by
    funext ω
    refine Prod.ext (funext fun r ↦ ?_) (funext fun p ↦ ?_)
    · dsimp [mergeObs, gsiObsPrefix, gsiRxPrefix]
      split_ifs with hr
      · rfl
      · have heq : (⟨n, hn1⟩ : Fin t) = ⟨r.1, Nat.lt_of_lt_of_le r.2 hn1⟩ := by
          ext; dsimp only; have := r.2; omega
        rw [heq]
    · dsimp [mergeObs, gsiObsPrefix, linkStatePrefix, linkStateSlice]
      split_ifs with hp
      · rfl
      · have heq : (⟨n, hn1⟩ : Fin t) = ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn1⟩ := by
          ext; dsimp only; have := p.2.2; omega
        rw [heq]
  have hM : AEMeasurable (tandemMsg m k t) P := Measurable.of_discrete.aemeasurable
  have hle1 : InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (gsiObsPrefix pol i (n + 1) hn1) P ≤
      InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
          gsiObsPrefix pol i n hn0 ω)) P := by
    rw [← hsplit_comp]
    exact InformationTheory.condEntropyRVReal_le_comp_right hM
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hle2 : InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
          gsiObsPrefix pol i n hn0 ω)) P ≤
      InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (gsiObsPrefix pol i (n + 1) hn1) P := by
    rw [← hmerge_comp]
    exact InformationTheory.condEntropyRVReal_le_comp_right hM
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  exact le_antisymm hle1 hle2

/-- Appending the independent network-state slice at time `n` without the hop-`i` output at time
`n` leaves the mutual information with the message unchanged:
`I_2(M; Y_i[0..n-1], S^{n+1}) = I_2(M; Y_i[0..n-1], S^n)`. -/
theorem mutualInfoBits_rxPrefix_stateSucc_eq {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : Fin k) (n : ℕ) (hn1 : n + 1 ≤ t) :
    mutualInfoBits (tandemMsg m k t)
        (fun ω ↦ (gsiRxPrefix pol i n (Nat.le_of_succ_le hn1) ω, linkStatePrefix (n + 1) hn1 ω))
        (tandemMeasure m k t ε) =
      mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i n (Nat.le_of_succ_le hn1))
        (tandemMeasure m k t ε) := by
  let hn0 : n ≤ t := Nat.le_of_succ_le hn1
  let P := tandemMeasure m k t ε
  let splitSt : ((Fin n → BECOutput) × (Fin k × Fin (n + 1) → Bool)) →
      ((Fin k → Bool) × ((Fin n → BECOutput) × (Fin k × Fin n → Bool))) :=
    fun obs ↦
      (fun j ↦ obs.2 (j, ⟨n, Nat.lt_succ_self n⟩),
        (obs.1, fun p ↦ obs.2 (p.1, ⟨p.2.1, Nat.lt_succ_of_lt p.2.2⟩)))
  let mergeSt : ((Fin k → Bool) × ((Fin n → BECOutput) × (Fin k × Fin n → Bool))) →
      ((Fin n → BECOutput) × (Fin k × Fin (n + 1) → Bool)) :=
    fun q ↦
      (q.2.1, fun p ↦ if hp : p.2.1 < n then q.2.2 (p.1, ⟨p.2.1, hp⟩) else q.1 p.1)
  have hsplit_eq : splitSt ∘
      (fun ω ↦ (gsiRxPrefix pol i n hn0 ω, linkStatePrefix (n + 1) hn1 ω)) =
      fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω, gsiObsPrefix pol i n hn0 ω) := by
    funext ω; rfl
  have hmerge_eq : mergeSt ∘
      (fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω, gsiObsPrefix pol i n hn0 ω)) =
      fun ω ↦ (gsiRxPrefix pol i n hn0 ω, linkStatePrefix (n + 1) hn1 ω) := by
    funext ω
    refine Prod.ext rfl (funext fun p ↦ ?_)
    dsimp [mergeSt, gsiObsPrefix, linkStatePrefix, linkStateSlice]
    split_ifs with hp
    · rfl
    · have heq : (⟨n, hn1⟩ : Fin t) = ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 hn1⟩ := by
        ext; dsimp only; have := p.2.2; omega
      rw [heq]
  have hM : AEMeasurable (tandemMsg m k t) P := Measurable.of_discrete.aemeasurable
  have hce1 : InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ (gsiRxPrefix pol i n hn0 ω, linkStatePrefix (n + 1) hn1 ω)) P =
      InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω, gsiObsPrefix pol i n hn0 ω)) P := by
    refine le_antisymm ?_ ?_
    · rw [← hsplit_eq]
      exact InformationTheory.condEntropyRVReal_le_comp_right hM
        Measurable.of_discrete.aemeasurable Measurable.of_discrete
    · rw [← hmerge_eq]
      exact InformationTheory.condEntropyRVReal_le_comp_right hM
        Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hce2 : InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω, gsiObsPrefix pol i n hn0 ω)) P =
      InformationTheory.condEntropyRVReal (tandemMsg m k t) (gsiObsPrefix pol i n hn0) P := by
    have hind := condEntropyRVReal_indep_extra (P := P)
      (pastProj m k t n) (linkStateSlice m k t ⟨n, hn1⟩)
      Measurable.of_discrete Measurable.of_discrete
      (tandemMeasure_past_slice_indep m k t ε ⟨n, hn1⟩)
      (fun z ↦ z.1) (fun z ↦ gsiObsPrefix pol i n hn0 (embedPast z))
    have hL : (fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω,
          gsiObsPrefix pol i n hn0 (embedPast (pastProj m k t n ω)))) =
        fun ω ↦ (linkStateSlice m k t ⟨n, hn1⟩ ω, gsiObsPrefix pol i n hn0 ω) :=
      funext fun ω ↦ Prod.ext rfl (gsiObsPrefix_embedPast_pastProj pol i n hn0 ω)
    have hCeq : (fun ω ↦ gsiObsPrefix pol i n hn0 (embedPast (pastProj m k t n ω))) =
        gsiObsPrefix pol i n hn0 :=
      funext (gsiObsPrefix_embedPast_pastProj pol i n hn0)
    rw [show (fun ω ↦ (pastProj m k t n ω).1) = tandemMsg m k t from rfl, hL, hCeq] at hind
    exact hind
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM
      Measurable.of_discrete.aemeasurable,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM
      Measurable.of_discrete.aemeasurable,
    condEntropyBits_def, condEntropyBits_def, hce1, hce2]

/-! ### One-Hop One-Time-Step Mutual-Information Recurrence -/

/-- Exact one-step mutual-information increment identity across any hop `i`:
`I_2(M; Y_i[0..n], S^{n+1}) - I_2(M; Y_i[0..n-1], S^n)` equals
`(1 - ε_i) I_2(M; X_i[n] | Y_i[0..n-1], S^n)`. -/
theorem mutualInfoBits_gsiObsPrefix_succ_sub {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : Fin k) (n : ℕ) (hn1 : n + 1 ≤ t) (hε : 0 ≤ ε i.1 ∧ ε i.1 ≤ 1) :
    mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i (n + 1) hn1) (tandemMeasure m k t ε) -
        mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε) =
      (1 - ε i.1) *
        condMutualInfoBits (tandemMsg m k t) (fun ω ↦ gsiTx pol ω i ⟨n, hn1⟩)
          (gsiObsPrefix pol i n (Nat.le_of_succ_le hn1)) (tandemMeasure m k t ε) := by
  have hM : AEMeasurable (tandemMsg m k t) (tandemMeasure m k t ε) :=
    Measurable.of_discrete.aemeasurable
  have hObs1 : AEMeasurable (gsiObsPrefix pol i (n + 1) hn1) (tandemMeasure m k t ε) :=
    Measurable.of_discrete.aemeasurable
  have hObs0 : AEMeasurable (gsiObsPrefix pol i n (Nat.le_of_succ_le hn1))
      (tandemMeasure m k t ε) :=
    Measurable.of_discrete.aemeasurable
  have hTx : AEMeasurable (fun ω ↦ gsiTx pol ω i ⟨n, hn1⟩) (tandemMeasure m k t ε) :=
    Measurable.of_discrete.aemeasurable
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hObs1,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hObs0,
    condEntropyBits_def, condEntropyBits_def, condMutualInfoBits_def,
    condEntropyRVReal_gsiObsPrefix_succ_eq pol ε i n hn1]
  let u₀ : PastState m k t n → Fin (2 ^ m) := fun z ↦ z.1
  let z₀ : PastState m k t n → Bool := fun z ↦ gsiTx pol (embedPast z) i ⟨n, hn1⟩
  let c₀ : PastState m k t n → (Fin n → BECOutput) × (Fin k × Fin n → Bool) :=
    fun z ↦ gsiObsPrefix pol i n (Nat.le_of_succ_le hn1) (embedPast z)
  have hgate := condEntropyRVReal_erasure_gate (P := tandemMeasure m k t ε)
    (pastProj m k t n) (linkStateSlice m k t ⟨n, hn1⟩)
    Measurable.of_discrete Measurable.of_discrete
    (tandemMeasure_past_slice_indep m k t ε ⟨n, hn1⟩) u₀ z₀ c₀ (fun r ↦ r i)
  have hLHS_rv :
      (fun ω ↦
        ((if linkStateSlice m k t ⟨n, hn1⟩ ω i then some (z₀ (pastProj m k t n ω)) else none,
          linkStateSlice m k t ⟨n, hn1⟩ ω),
         c₀ (pastProj m k t n ω))) =
      (fun ω ↦ ((gsiRx pol ω i ⟨n, hn1⟩, linkStateSlice m k t ⟨n, hn1⟩ ω),
        gsiObsPrefix pol i n (Nat.le_of_succ_le hn1) ω)) := by
    funext ω
    refine Prod.ext (Prod.ext ?_ rfl)
      (gsiObsPrefix_embedPast_pastProj pol i n (Nat.le_of_succ_le hn1) ω)
    change (if ω.2 (i, ⟨n, hn1⟩) then some (gsiTx pol (embedPast (pastProj m k t n ω)) i ⟨n, hn1⟩)
      else none) = gsiRx pol ω i ⟨n, hn1⟩
    rw [gsiRx_def, gsiTx_embedPast_pastProj pol ω i ⟨n, hn1⟩]
  have hZC_rv :
      (fun ω ↦ (z₀ (pastProj m k t n ω), c₀ (pastProj m k t n ω))) =
      (fun ω ↦ (gsiTx pol ω i ⟨n, hn1⟩, gsiObsPrefix pol i n (Nat.le_of_succ_le hn1) ω)) := by
    funext ω
    exact Prod.ext (gsiTx_embedPast_pastProj pol ω i ⟨n, hn1⟩)
      (gsiObsPrefix_embedPast_pastProj pol i n (Nat.le_of_succ_le hn1) ω)
  have hC_rv : (fun ω ↦ c₀ (pastProj m k t n ω)) =
      gsiObsPrefix pol i n (Nat.le_of_succ_le hn1) :=
    funext (gsiObsPrefix_embedPast_pastProj pol i n (Nat.le_of_succ_le hn1))
  dsimp only at hgate
  rw [show (fun ω ↦ u₀ (pastProj m k t n ω)) = tandemMsg m k t from rfl,
    hLHS_rv, hZC_rv, hC_rv] at hgate
  have htrue : (tandemMeasure m k t ε).real
      {ω | linkStateSlice m k t ⟨n, hn1⟩ ω i = true} = 1 - ε i.1 :=
    tandemMeasure_link_true m k t ε i ⟨n, hn1⟩ hε
  have hfalse : (tandemMeasure m k t ε).real
      {ω | linkStateSlice m k t ⟨n, hn1⟩ ω i = false} = ε i.1 :=
    tandemMeasure_link_false m k t ε i ⟨n, hn1⟩ hε
  rw [htrue, hfalse] at hgate
  rw [hgate, InformationTheory.condMutualInfoRVReal_eq_cond_sub hM hTx hObs0]
  ring

private theorem condMutualInfoBits_hop_succ_le {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : ℕ) (hi : i + 1 < k) (n : ℕ) (hn1 : n + 1 ≤ t) :
    condMutualInfoBits (tandemMsg m k t) (fun ω ↦ gsiTx pol ω ⟨i + 1, hi⟩ ⟨n, hn1⟩)
        (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1)) (tandemMeasure m k t ε) ≤
      mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i, Nat.lt_of_succ_lt hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε) -
        mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε) := by
  let hn0 : n ≤ t := Nat.le_of_succ_le hn1
  let prev : Fin k := ⟨i, Nat.lt_of_succ_lt hi⟩
  let curr : Fin k := ⟨i + 1, hi⟩
  let P := tandemMeasure m k t ε
  let detMap : ((Fin n → BECOutput) × (Fin k × Fin n → Bool)) →
      Bool × ((Fin n → BECOutput) × (Fin k × Fin n → Bool)) :=
    fun obs ↦
      (pol.relayTx prev ⟨n, hn1⟩ obs.1 obs.2,
        (fun r ↦
          if obs.2 (curr, r) then
            some (pol.relayTx prev ⟨r.1, Nat.lt_of_lt_of_le r.2 hn0⟩
              (fun u ↦ obs.1 ⟨u.1, Nat.lt_trans u.2 r.2⟩)
              (fun p ↦ obs.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 r.2⟩)))
          else none,
         obs.2))
  have hcomp : detMap ∘ gsiObsPrefix pol prev n hn0 =
      fun ω ↦ (gsiTx pol ω curr ⟨n, hn1⟩, gsiObsPrefix pol curr n hn0 ω) := by
    funext ω
    refine Prod.ext ?_ (Prod.ext (funext fun r ↦ ?_) rfl)
    · exact (gsiTx_succ pol ω i hi ⟨n, hn1⟩).symm
    · dsimp [detMap, gsiObsPrefix, gsiRxPrefix, linkStatePrefix]
      rw [gsiRx_def, gsiTx_succ pol ω i hi ⟨r.1, Nat.lt_of_lt_of_le r.2 hn0⟩]
      rfl
  have hM : AEMeasurable (tandemMsg m k t) P := Measurable.of_discrete.aemeasurable
  have hPrev : AEMeasurable (gsiObsPrefix pol prev n hn0) P :=
    Measurable.of_discrete.aemeasurable
  have hCurr : AEMeasurable (gsiObsPrefix pol curr n hn0) P :=
    Measurable.of_discrete.aemeasurable
  have hTx : AEMeasurable (fun ω ↦ gsiTx pol ω curr ⟨n, hn1⟩) P :=
    Measurable.of_discrete.aemeasurable
  have hdpi : InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (gsiObsPrefix pol prev n hn0) P ≤
      InformationTheory.condEntropyRVReal (tandemMsg m k t)
        (fun ω ↦ (gsiTx pol ω curr ⟨n, hn1⟩, gsiObsPrefix pol curr n hn0 ω)) P := by
    rw [← hcomp]
    exact InformationTheory.condEntropyRVReal_le_comp_right hM hPrev Measurable.of_discrete
  rw [condMutualInfoBits_def,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hPrev,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hCurr,
    condEntropyBits_def, condEntropyBits_def,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hM hTx hCurr]
  have hsub :
      InformationTheory.condEntropyRVReal (tandemMsg m k t) (gsiObsPrefix pol curr n hn0) P -
          InformationTheory.condEntropyRVReal (tandemMsg m k t)
            (fun ω ↦ (gsiTx pol ω curr ⟨n, hn1⟩, gsiObsPrefix pol curr n hn0 ω)) P ≤
        InformationTheory.condEntropyRVReal (tandemMsg m k t) (gsiObsPrefix pol curr n hn0) P -
          InformationTheory.condEntropyRVReal (tandemMsg m k t) (gsiObsPrefix pol prev n hn0) P :=
    sub_le_sub_left hdpi _
  have hdiv := div_le_div_of_nonneg_right hsub log_two_pos.le
  rw [sub_div, sub_div] at hdiv
  rw [sub_div]
  linarith

/-- One-step mutual-information upper bound on hop `0` for a `1`-bit message:
`I_2(M; Y_0[0..n], S^{n+1}) - I_2(M; Y_0[0..n-1], S^n)` is at most
`(1 - ε_0) (1 - I_2(M; Y_0[0..n-1], S^n))`. -/
theorem mutualInfoBits_hop_zero_step_le {k t : ℕ} (hk : 0 < k) (pol : GSIRelayPolicy 1 k t)
    (ε : ℕ → ℝ) (n : ℕ) (hn1 : n + 1 ≤ t) (hε : 0 ≤ ε 0 ∧ ε 0 ≤ 1) :
    mutualInfoBits (tandemMsg 1 k t) (gsiObsPrefix pol ⟨0, hk⟩ (n + 1) hn1)
          (tandemMeasure 1 k t ε) -
        mutualInfoBits (tandemMsg 1 k t) (gsiObsPrefix pol ⟨0, hk⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure 1 k t ε) ≤
      (1 - ε 0) *
        (1 - mutualInfoBits (tandemMsg 1 k t)
          (gsiObsPrefix pol ⟨0, hk⟩ n (Nat.le_of_succ_le hn1)) (tandemMeasure 1 k t ε)) := by
  let hn0 : n ≤ t := Nat.le_of_succ_le hn1
  let P := tandemMeasure 1 k t ε
  rw [mutualInfoBits_gsiObsPrefix_succ_sub pol ε ⟨0, hk⟩ n hn1 hε]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hε.2)
  have hM : AEMeasurable (tandemMsg 1 k t) P := Measurable.of_discrete.aemeasurable
  have hObs0 : AEMeasurable (gsiObsPrefix pol ⟨0, hk⟩ n hn0) P :=
    Measurable.of_discrete.aemeasurable
  have hTx : AEMeasurable (fun ω ↦ gsiTx pol ω ⟨0, hk⟩ ⟨n, hn1⟩) P :=
    Measurable.of_discrete.aemeasurable
  rw [condMutualInfoBits_def,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hObs0,
    shannonEntropyBits_tandemMsg_one k t ε, sub_sub_cancel, condEntropyBits_def,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hM hTx hObs0]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  linarith [InformationTheory.condEntropyRVReal_nonneg (tandemMsg 1 k t)
    (fun ω ↦ (gsiTx pol ω ⟨0, hk⟩ ⟨n, hn1⟩, gsiObsPrefix pol ⟨0, hk⟩ n hn0 ω)) P]

/-- Ratio form of the one-step mutual-information bound on hop `0` for a `1`-bit message when
`I_2(M; Y_0[0..n-1], S^n) < 1`. -/
theorem mutualInfoBits_hop_zero_ratio_le {k t : ℕ} (hk : 0 < k) (pol : GSIRelayPolicy 1 k t)
    (ε : ℕ → ℝ) (n : ℕ) (hn1 : n + 1 ≤ t) (hε : 0 ≤ ε 0 ∧ ε 0 ≤ 1)
    (hden : mutualInfoBits (tandemMsg 1 k t)
      (gsiObsPrefix pol ⟨0, hk⟩ n (Nat.le_of_succ_le hn1)) (tandemMeasure 1 k t ε) < 1) :
    (mutualInfoBits (tandemMsg 1 k t) (gsiObsPrefix pol ⟨0, hk⟩ (n + 1) hn1)
          (tandemMeasure 1 k t ε) -
        mutualInfoBits (tandemMsg 1 k t) (gsiObsPrefix pol ⟨0, hk⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure 1 k t ε)) /
      (1 - mutualInfoBits (tandemMsg 1 k t)
        (gsiObsPrefix pol ⟨0, hk⟩ n (Nat.le_of_succ_le hn1)) (tandemMeasure 1 k t ε)) ≤
      1 - ε 0 := by
  rw [div_le_iff₀ (sub_pos.mpr hden)]
  exact mutualInfoBits_hop_zero_step_le hk pol ε n hn1 hε

/-- One-step mutual-information upper bound across relay hop `i + 1`:
`I_2(M; Y_{i+1}[0..n], S^{n+1}) - I_2(M; Y_{i+1}[0..n-1], S^n)` is at most
`(1 - ε_{i+1}) (I_2(M; Y_i[0..n-1], S^n) - I_2(M; Y_{i+1}[0..n-1], S^n))`. -/
theorem mutualInfoBits_hop_succ_step_le {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : ℕ) (hi : i + 1 < k) (n : ℕ) (hn1 : n + 1 ≤ t)
    (hε : 0 ≤ ε (i + 1) ∧ ε (i + 1) ≤ 1) :
    mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol ⟨i + 1, hi⟩ (n + 1) hn1)
          (tandemMeasure m k t ε) -
        mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε) ≤
      (1 - ε (i + 1)) *
        (mutualInfoBits (tandemMsg m k t)
            (gsiObsPrefix pol ⟨i, Nat.lt_of_succ_lt hi⟩ n (Nat.le_of_succ_le hn1))
            (tandemMeasure m k t ε) -
          mutualInfoBits (tandemMsg m k t)
            (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1))
            (tandemMeasure m k t ε)) := by
  rw [mutualInfoBits_gsiObsPrefix_succ_sub pol ε ⟨i + 1, hi⟩ n hn1 hε]
  exact mul_le_mul_of_nonneg_left (condMutualInfoBits_hop_succ_le pol ε i hi n hn1)
    (sub_nonneg.mpr hε.2)

/-- Ratio form of the one-step mutual-information bound across relay hop `i + 1` when the
mutual-information gap across hop `i + 1` is strictly positive. -/
theorem mutualInfoBits_hop_succ_ratio_le {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : ℕ) (hi : i + 1 < k) (n : ℕ) (hn1 : n + 1 ≤ t)
    (hε : 0 ≤ ε (i + 1) ∧ ε (i + 1) ≤ 1)
    (hden : mutualInfoBits (tandemMsg m k t)
        (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1)) (tandemMeasure m k t ε) <
      mutualInfoBits (tandemMsg m k t)
        (gsiObsPrefix pol ⟨i, Nat.lt_of_succ_lt hi⟩ n (Nat.le_of_succ_le hn1))
        (tandemMeasure m k t ε)) :
    (mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol ⟨i + 1, hi⟩ (n + 1) hn1)
          (tandemMeasure m k t ε) -
        mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε)) /
      (mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i, Nat.lt_of_succ_lt hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε) -
        mutualInfoBits (tandemMsg m k t)
          (gsiObsPrefix pol ⟨i + 1, hi⟩ n (Nat.le_of_succ_le hn1))
          (tandemMeasure m k t ε)) ≤
      1 - ε (i + 1) := by
  rw [div_le_iff₀ (sub_pos.mpr hden)]
  exact mutualInfoBits_hop_succ_step_le pol ε i hi n hn1 hε

end Papers.arxiv_2604_13588
