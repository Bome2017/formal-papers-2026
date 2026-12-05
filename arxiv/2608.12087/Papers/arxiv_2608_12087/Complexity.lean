module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keramat Hasani, Frank Werner, "Parallel
   Machine Scheduling with a Singler Server and Loading-Unloading Operations", arXiv:2608.12087,
   https://arxiv.org/abs/2608.12087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ThreePartition.PolyTime
public import Papers.arxiv_2608_12087.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of the Variable-Machine Loading--Unloading Scheduling Problem

This module formalizes Section 3 of Hasani and Werner on the
computational complexity of the decision problem $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$ when the
number of parallel machines $m$ is given as part of the input, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_12087.SchedulingDecisionInstance`, `encodeUnaryScheduling`,
  `encodeBinaryScheduling`, `computableInPolyTime_unaryToBinary_scheduling`: decision instance
  carrier, prefix-free unary and binary encodings, and polynomial-time unary-to-binary conversion.
- `Papers.arxiv_2608_12087.SchedulingDecisionInstance.IsWellFormed`,
  `SchedulingDecisionInstance.procFn`, `SchedulingDecisionInstance.HasScheduleLe`,
  `schedulingDecisionLanguage`, `yesWitnessScheduling`, `noWitnessScheduling`: well-formedness,
  schedule feasibility with makespan at most $T$, and concrete separating witnesses.
- `Papers.arxiv_2608_12087.schedulingDecisionLanguage_inNP_binary`,
  `schedulingDecisionLanguage_inNP_unary`: unconditional membership of the decision problem in
  $\mathrm{NP}$ under both binary and unary encodings.
- `Papers.arxiv_2608_12087.tpIsCoreRegime`, `tpCoreSchedulingInstance`,
  `threePartitionToScheduling`, `threePartitionToScheduling_isWellFormed`,
  `threePartitionToScheduling_mem_iff`: modular polynomial-weight reduction from $3$-Partition
  with $e_i = 2 m a_i$, $p_i = 2 m a_i - 2$, and $T = 2 m B + 2 m - 2$, and bidirectional
  equisatisfiability.
- `Papers.arxiv_2608_12087.computableInPolyTime_threePartitionToScheduling`,
  `polyTimeManyOneReducible_threePartition_scheduling`,
  `polyTimeManyOneReducible_threeSAT_scheduling`,
  `isStronglyNPHard_schedulingDecision`,
  `schedulingDecisionLanguage_isStronglyNPComplete`,
  `schedulingDecisionLanguage_isNPComplete_unary`,
  `schedulingDecisionLanguage_isNPComplete_binary`: polynomial-time computability of the unary
  reduction and unconditional strong $\mathrm{NP}$-completeness (as well as unary and binary
  $\mathrm{NP}$-completeness) of $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$.

## Source correspondence

- : `SchedulingDecisionInstance`, `schedulingDecisionLanguage`,
  `tpCoreSchedulingInstance`, `threePartitionToScheduling`.
- : `schedulingDecisionLanguage_inNP_binary`,
  `schedulingDecisionLanguage_inNP_unary`, `threePartitionToScheduling_mem_iff`,
  `polyTimeManyOneReducible_threePartition_scheduling`,
  `polyTimeManyOneReducible_threeSAT_scheduling`,
  `isStronglyNPHard_schedulingDecision`,
  `schedulingDecisionLanguage_isStronglyNPComplete`,
  `schedulingDecisionLanguage_isNPComplete_unary`,
  `schedulingDecisionLanguage_isNPComplete_binary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12087

open Computability

/-! ### 1. Decision Carrier, Encodings, and Concrete Witnesses -/

/-- A decision instance of $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$ with variable machine count
`numMachines` ($m$), job processing times `processingTimes` ($p_0, \dots, p_{n-1}$), and target
makespan `targetMakespan` ($T$). -/
@[ext] structure SchedulingDecisionInstance where
  /-- Number of identical parallel machines $m$. -/
  numMachines : ℕ
  /-- List of job processing times $p_0, \dots, p_{n-1}$. -/
  processingTimes : List ℕ
  /-- Target makespan bound $T$. -/
  targetMakespan : ℕ
  deriving DecidableEq, Repr

namespace SchedulingDecisionInstance

/-- Flattened natural-number list representation `m :: T :: processingTimes` of `I`. -/
def toNatList (I : SchedulingDecisionInstance) : List ℕ :=
  I.numMachines :: I.targetMakespan :: I.processingTimes

lemma toNatList_def (I : SchedulingDecisionInstance) :
    I.toNatList = I.numMachines :: I.targetMakespan :: I.processingTimes := by rfl

theorem toNatList_injective : Function.Injective toNatList := by
  intro ⟨m₁, p₁, T₁⟩ ⟨m₂, p₂, T₂⟩ h
  simp only [toNatList, List.cons.injEq] at h
  exact SchedulingDecisionInstance.ext h.1 h.2.2 h.2.1

end SchedulingDecisionInstance

/-- Prefix-free unary bit-string encoding of a `SchedulingDecisionInstance`. -/
def encodeUnaryScheduling (I : SchedulingDecisionInstance) : List Bool :=
  encodeUnaryNatList I.toNatList

lemma encodeUnaryScheduling_def (I : SchedulingDecisionInstance) :
    encodeUnaryScheduling I = encodeUnaryNatList I.toNatList := by rfl

/-- Compact binary bit-string encoding of a `SchedulingDecisionInstance`. -/
def encodeBinaryScheduling (I : SchedulingDecisionInstance) : List Bool :=
  encodeBinaryNatList I.toNatList

lemma encodeBinaryScheduling_def (I : SchedulingDecisionInstance) :
    encodeBinaryScheduling I = encodeBinaryNatList I.toNatList := by rfl

theorem encodeUnaryScheduling_injective : Function.Injective encodeUnaryScheduling :=
  encodeUnaryNatList_injective.comp SchedulingDecisionInstance.toNatList_injective

theorem encodeBinaryScheduling_injective : Function.Injective encodeBinaryScheduling :=
  encodeBinaryNatList_injective.comp SchedulingDecisionInstance.toNatList_injective

/-- Polynomial-time unary-to-binary conversion for `SchedulingDecisionInstance`. -/
theorem computableInPolyTime_unaryToBinary_scheduling :
    ComputableInPolyTime encodeUnaryScheduling encodeBinaryScheduling id := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_unaryToBinaryNatList with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun I.toNatList }⟩

namespace SchedulingDecisionInstance

/-- Well-formedness of a scheduling decision instance: $m \ge 1$, $n \ge 1$, and $p_j \ge 1$ for
every job $j$. -/
def IsWellFormed (I : SchedulingDecisionInstance) : Prop :=
  1 ≤ I.numMachines ∧ 1 ≤ I.processingTimes.length ∧ ∀ p ∈ I.processingTimes, 1 ≤ p

lemma isWellFormed_def (I : SchedulingDecisionInstance) :
    I.IsWellFormed =
      (1 ≤ I.numMachines ∧ 1 ≤ I.processingTimes.length ∧ ∀ p ∈ I.processingTimes, 1 ≤ p) := by
  rfl

@[simp, grind =] lemma isWellFormed_iff {I : SchedulingDecisionInstance} :
    I.IsWellFormed ↔
      1 ≤ I.numMachines ∧ 1 ≤ I.processingTimes.length ∧ ∀ p ∈ I.processingTimes, 1 ≤ p := Iff.rfl

instance instDecidableIsWellFormed (I : SchedulingDecisionInstance) : Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable
    (1 ≤ I.numMachines ∧ 1 ≤ I.processingTimes.length ∧ ∀ p ∈ I.processingTimes, 1 ≤ p))

/-- Indexed processing-time function `Fin I.processingTimes.length → ℕ` of `I`. -/
def procFn (I : SchedulingDecisionInstance) : Fin I.processingTimes.length → ℕ :=
  fun j ↦ I.processingTimes[j.1]'j.2

lemma procFn_def (I : SchedulingDecisionInstance) :
    I.procFn = fun j ↦ I.processingTimes[j.1]'j.2 := by rfl

@[simp, grind =] lemma procFn_apply (I : SchedulingDecisionInstance)
    (j : Fin I.processingTimes.length) :
    I.procFn j = I.processingTimes[j.1]'j.2 := by rfl

theorem IsWellFormed.isPosProc {I : SchedulingDecisionInstance} (hI : I.IsWellFormed) :
    IsPosProc I.procFn :=
  isPosProc_iff.mpr fun j ↦ hI.2.2 (I.processingTimes[j.1]'j.2) (List.getElem_mem j.2)

/-- Existence of a feasible integral schedule on `I.numMachines` machines with makespan at most
`I.targetMakespan`. -/
def HasScheduleLe (I : SchedulingDecisionInstance) : Prop :=
  ∃ σ : Schedule I.numMachines I.processingTimes.length,
    IsFeasible I.procFn σ ∧ makespan I.procFn σ ≤ I.targetMakespan

lemma hasScheduleLe_def (I : SchedulingDecisionInstance) :
    I.HasScheduleLe =
      ∃ σ : Schedule I.numMachines I.processingTimes.length,
        IsFeasible I.procFn σ ∧ makespan I.procFn σ ≤ I.targetMakespan := by rfl

@[simp, grind =] lemma hasScheduleLe_iff {I : SchedulingDecisionInstance} :
    I.HasScheduleLe ↔
      ∃ σ : Schedule I.numMachines I.processingTimes.length,
        IsFeasible I.procFn σ ∧ makespan I.procFn σ ≤ I.targetMakespan := Iff.rfl

end SchedulingDecisionInstance

/-- The decision language of $P, S1 \mid s_j = t_j = 1 \mid C_{\max}$: well-formed instances
admitting a feasible integral schedule with $C_{\max} \le T$. -/
def schedulingDecisionLanguage : Set SchedulingDecisionInstance :=
  {I | I.IsWellFormed ∧ I.HasScheduleLe}

lemma schedulingDecisionLanguage_def :
    schedulingDecisionLanguage =
      {I : SchedulingDecisionInstance | I.IsWellFormed ∧ I.HasScheduleLe} := by rfl

@[simp, grind =] lemma mem_schedulingDecisionLanguage_iff {I : SchedulingDecisionInstance} :
    I ∈ schedulingDecisionLanguage ↔ I.IsWellFormed ∧ I.HasScheduleLe := Iff.rfl

/-- Concrete positive scheduling witness: $m = 2$, $p = [1, 1]$, $T = 5$ (scheduled at $(0, 0)$
and $(1, 1)$ with server slots $0, 2, 1, 3$ and $C_{\max} = 4 \le 5$). -/
def yesWitnessScheduling : SchedulingDecisionInstance := ⟨2, [1, 1], 5⟩

/-- Concrete negative well-formed scheduling witness: $m = 2$, $p = [1, 1]$, $T = 3$ (infeasible
since $2n = 4 > 3$). -/
def noWitnessScheduling : SchedulingDecisionInstance := ⟨2, [1, 1], 3⟩

theorem yesWitnessScheduling_isWellFormed : yesWitnessScheduling.IsWellFormed := by decide

theorem noWitnessScheduling_isWellFormed : noWitnessScheduling.IsWellFormed := by decide

theorem yesWitnessScheduling_mem : yesWitnessScheduling ∈ schedulingDecisionLanguage := by
  refine ⟨yesWitnessScheduling_isWellFormed, ?_⟩
  let σ : Schedule yesWitnessScheduling.numMachines yesWitnessScheduling.processingTimes.length :=
    { loadTime := fun j ↦ j.1
      machine := fun j ↦ ⟨j.1, j.2⟩ }
  refine ⟨σ, ?_, ?_⟩
  · rw [isFeasible_iff_nonOverlap]
    refine ⟨fun x y hxy ↦ ?_, fun j₁ j₂ hne hmach ↦ ?_⟩
    · rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
        fin_cases j₁ <;> fin_cases j₂ <;>
        simp [σ, unloadTime_def, offset_def, yesWitnessScheduling] at hxy ⊢
    · fin_cases j₁ <;> fin_cases j₂ <;> simp [σ, Fin.ext_iff] at hne hmach
  · rw [makespan_le_iff]; intro j; fin_cases j <;>
      simp [σ, compTime_def, execLen_def, yesWitnessScheduling]

theorem noWitnessScheduling_not_mem : noWitnessScheduling ∉ schedulingDecisionLanguage := by
  rintro ⟨_, σ, hσ, hC⟩
  have h4 := two_mul_le_makespan hσ
  change 2 * 2 ≤ makespan noWitnessScheduling.procFn σ at h4
  change makespan noWitnessScheduling.procFn σ ≤ 3 at hC
  omega

theorem exists_mem_and_not_mem_schedulingDecisionLanguage :
    ∃ I₁ I₂ : SchedulingDecisionInstance,
      I₁.IsWellFormed ∧ I₂.IsWellFormed ∧
        I₁ ∈ schedulingDecisionLanguage ∧ I₂ ∉ schedulingDecisionLanguage :=
  ⟨yesWitnessScheduling, noWitnessScheduling, yesWitnessScheduling_isWellFormed,
    noWitnessScheduling_isWellFormed, yesWitnessScheduling_mem, noWitnessScheduling_not_mem⟩

/-! ### 2. Polynomial-Time Combinators and Unconditional Membership in $\mathrm{NP}$ -/

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end PolyCombinators

private def rawBinDelimBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD (2 * q) false))).length

private def rawBinItemBits (p : List Bool × ℕ) : List Bool :=
  (List.range (p.1.length / 2)).flatMap fun q ↦
    if p.1.getD (2 * q) false && decide (rawBinDelimBefore p.1 q = p.2) then
      [p.1.getD (2 * q + 1) false]
    else []

private def rawBinItemVal (p : List Bool × ℕ) : ℕ := natOfBits (rawBinItemBits p)

private lemma rawEncBinList_pair_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega⟩

private lemma getD_rawEncBinList_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma rawList_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma rawBinDelimBefore_cons (d : ℕ) (ds : List ℕ) :
    (∀ q ≤ (encodeBinaryNat d).length, rawBinDelimBefore (encodeBinaryNatList (d :: ds)) q = 0) ∧
    (∀ r, rawBinDelimBefore (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + r) =
      rawBinDelimBefore (encodeBinaryNatList ds) r + 1) := by
  let m := (encodeBinaryNat d).length
  have h1 : ∀ q ≤ m, rawBinDelimBefore (encodeBinaryNatList (d :: ds)) q = 0 := fun q hq ↦ by
    rw [rawBinDelimBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro x hx
    rw [((getD_rawEncBinList_cons d ds x).1 ((List.mem_range.mp hx).trans_le hq)).1]; simp
  refine ⟨h1, fun r ↦ ?_⟩
  rw [rawBinDelimBefore, rawList_range_add (m + 1) r, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have ha : ((List.range m).filter fun q ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length = 0 := h1 m le_rfl
  have hb : ([m].filter fun q ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, m, (getD_rawEncBinList_cons d ds 0).2.1,
      Bool.not_false]; rfl
  have hc : (((List.range r).map (m + 1 + ·)).filter fun q ↦
      !((encodeBinaryNatList (d :: ds)).getD (2 * q) false)).length =
      rawBinDelimBefore (encodeBinaryNatList ds) r := by
    rw [List.filter_map, List.length_map, rawBinDelimBefore]; congr 1
    exact List.filter_congr fun x _ ↦ by
      dsimp only [Function.comp_def]; rw [(getD_rawEncBinList_cons d ds x).2.2.1]
  omega

private lemma rawBinItemBits_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    rawBinItemBits (encodeBinaryNatList ds, i) = encodeBinaryNat (ds.getD i 0) := by
  induction ds generalizing i with
  | nil => simp [rawBinItemBits]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let B := (encodeBinaryNatList ds).length / 2
    let f (q : ℕ) : List Bool :=
      if L.getD (2 * q) false && decide (rawBinDelimBefore L q = i) then [L.getD (2 * q + 1) false]
      else []
    dsimp only [rawBinItemBits]
    change (List.range (L.length / 2)).flatMap f = encodeBinaryNat ((d :: ds).getD i 0)
    rw [(rawEncBinList_pair_props ds).2 d, rawList_range_add (m + 1) B, List.range_succ,
      List.flatMap_append, List.flatMap_append]
    have hmid : [m].flatMap f = [] := by
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; dsimp only [f, L, m]
      rw [(getD_rawEncBinList_cons d ds 0).2.1]; rfl
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]; intro q hq; rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
        dsimp only [f, L, m]; rw [(rawBinDelimBefore_cons d ds).2 r]; simp
      rw [hpost, List.append_nil, List.getD_cons_zero]
      have hcongr : (List.range m).flatMap f =
          (List.range m).flatMap (fun q ↦ [(encodeBinaryNat d).getD q false]) :=
        List.flatMap_congr fun q hq ↦ by
          have hqm : q < m := List.mem_range.mp hq; dsimp only [f, L]
          rw [((getD_rawEncBinList_cons d ds q).1 hqm).1,
            (rawBinDelimBefore_cons d ds).1 q hqm.le,
            ((getD_rawEncBinList_cons d ds q).1 hqm).2]; rfl
      have hfl : ∀ (g : ℕ → Bool) (k : ℕ),
          (List.range k).flatMap (fun q ↦ [g q]) = (List.range k).map g := fun g k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [List.range_succ, List.flatMap_append, List.map_append, ihk]; rfl
      rw [hcongr, hfl]
      refine List.ext_getElem (by simp [m]) fun q _ hq₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hq₂, Option.getD_some]
    | succ i' =>
      have hpre : (List.range m).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]; intro q hq; dsimp only [f, L]
        rw [(rawBinDelimBefore_cons d ds).1 q (List.mem_range.mp hq).le]; simp
      rw [hpre, List.nil_append, List.getD_cons_succ, ← ih i', rawBinItemBits,
        List.flatMap_map]
      refine List.flatMap_congr fun r _ ↦ ?_; dsimp only [f, L]
      rw [(getD_rawEncBinList_cons d ds r).2.2.1, (rawBinDelimBefore_cons d ds).2 r,
        (getD_rawEncBinList_cons d ds r).2.2.2]; simp

private lemma rawBinItemVal_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    rawBinItemVal (encodeBinaryNatList ds, i) = ds.getD i 0 := by
  rw [rawBinItemVal, rawBinItemBits_encodeBinaryNatList, natOfBits_encodeBinaryNat]

private lemma computableInPolyTime_rawBinItemBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) rawBinItemBits := by
  let eid := (id : List Bool → List Bool)
  let enc0 := encodeProdList eid unaryUnit
  let encQ := encodeProdList enc0 unaryUnit
  let encR := encodeProdList encQ unaryUnit
  have hB0 : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length eid)) (pnat 2)
  have hLQ : ComputableInPolyTime encQ eid (fun x : (List Bool × ℕ) × ℕ ↦ x.1.1) :=
    pfst.comp pfst
  have hLR : ComputableInPolyTime encR eid (fun y : ((List Bool × ℕ) × ℕ) × ℕ ↦ y.1.1.1) :=
    pfst.comp hLQ
  have hdelim : ComputableInPolyTime encQ unaryUnit
      (fun x : (List Bool × ℕ) × ℕ ↦ rawBinDelimBefore x.1.1 x.2) :=
    psnd.count_lt (pgetD hLR (pmul (pnat 2) psnd)).not
  have hcond := (pgetD hLQ (pmul (pnat 2) psnd)).and (peq hdelim (pfst.comp psnd))
  have hbit := (pgetD hLQ (padd (pmul (pnat 2) psnd) (pnat 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (hB0.build_flatMap_bool (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_rawBinItemVal :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      encodeBinaryNat rawBinItemVal :=
  (computableInPolyTime_rawBinItemBits.comp computableInPolyTime_stripTrailingFalse).of_encode_eq
    fun p ↦ (stripTrailingFalse_eq_encodeBinaryNat (rawBinItemBits p)).symm

private lemma encodeBinaryNat_cons_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma length_encodeBinaryNat_mono {a b : ℕ} (hab : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have hb0 : b ≠ 0 := by omega
      rw [encodeBinaryNat_cons_of_ne_zero a ha0, encodeBinaryNat_cons_of_ne_zero b hb0,
        List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide))
        (by omega))

private lemma length_encodeBinaryNatList_le_of_bound (ds : List ℕ) (B : ℕ)
    (hB : ∀ d ∈ ds, (encodeBinaryNat d).length ≤ B) :
    (encodeBinaryNatList ds).length ≤ ds.length * (2 * B + 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.length_cons]
    have hd := hB d (List.mem_cons_self ..)
    have hds := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    have h2 : 2 * (encodeBinaryNat d).length + 2 ≤ 2 * B + 2 := by omega
    have hmul : (ds.length + 1) * (2 * B + 2) = ds.length * (2 * B + 2) + (2 * B + 2) :=
      Nat.add_one_mul _ _
    simp only [List.length_cons, List.length_nil] at hd hds ⊢
    omega

private lemma length_encodeBinaryNat_le_length_encodeBinaryNatList_of_mem {ds : List ℕ} {x : ℕ}
    (hx : x ∈ ds) : (encodeBinaryNat x).length ≤ (encodeBinaryNatList ds).length := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => cases hx
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact (ih hmem).trans (by omega)

/-- `schedulingDecisionLanguage` belongs unconditionally to `InNP encodeBinaryScheduling`. -/
theorem schedulingDecisionLanguage_inNP_binary :
    InNP encodeBinaryScheduling schedulingDecisionLanguage := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryScheduling eid
  let encJ := encodeProdList enc unaryUnit
  let encJK := encodeProdList encJ unaryUnit
  have hList : ComputableInPolyTime encodeBinaryScheduling encodeBinaryNatList
      SchedulingDecisionInstance.toNatList := (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hJobsLen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.processingTimes.length) :=
    (psub ((pfst.comp hList).comp computableInPolyTime_length_binaryNatList) (pnat 2)).of_eq
      fun ⟨_, _⟩ ↦ by simp [SchedulingDecisionInstance.toNatList]
  have hInVal {α αΓ : Type} {ea : α → List αΓ}
      {fI : α → SchedulingDecisionInstance} {idx : α → ℕ}
      (hfI : ComputableInPolyTime ea encodeBinaryScheduling fI)
      (hidx : ComputableInPolyTime ea unaryUnit idx) :
      ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fI x).toNatList.getD (idx x) 0) :=
    ((hfI.comp hList).prodMk hidx).comp computableInPolyTime_getD_binaryNatList
  have hmVal := hInVal (ea := enc) pfst (pnat 0)
  have hTVal := hInVal (ea := enc) pfst (pnat 1)
  have hmPos := ((pconst (ea := enc) (eb := encodeBinaryNat) 1).prodMk hmVal).comp
    computableInPolyTime_le_binary
  have hnPos := plt (pnat (ea := enc) 0) hJobsLen
  have hpValJ := hInVal (ea := encJ) (pfst.comp pfst) (padd psnd (pnat 2))
  have hmValJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (SchedulingDecisionInstance × List Bool) × ℕ ↦
        q.1.1.toNatList.getD 0 0) := pfst.comp hmVal
  have hTValJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (SchedulingDecisionInstance × List Bool) × ℕ ↦
        q.1.1.toNatList.getD 1 0) := pfst.comp hTVal
  have hMachJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (SchedulingDecisionInstance × List Bool) × ℕ ↦ rawBinItemVal (q.1.2, q.2)) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_rawBinItemVal
  have hLoadJ : ComputableInPolyTime encJ encodeBinaryNat
      (fun q : (SchedulingDecisionInstance × List Bool) × ℕ ↦
        rawBinItemVal (q.1.2, q.1.1.processingTimes.length + q.2)) :=
    ((pfst.comp psnd).prodMk (padd (pfst.comp hJobsLen) psnd)).comp
      computableInPolyTime_rawBinItemVal
  have hpPosJ := ((pconst (ea := encJ) (eb := encodeBinaryNat) 1).prodMk hpValJ).comp
    computableInPolyTime_le_binary
  have hMachLtJ := (((hMachJ.prodMk (pconst (eb := encodeBinaryNat) 1)).comp
    computableInPolyTime_add_binary).prodMk hmValJ).comp computableInPolyTime_le_binary
  have hCompJ := (((hLoadJ.prodMk hpValJ).comp computableInPolyTime_add_binary).prodMk
    (pconst (eb := encodeBinaryNat) 2)).comp computableInPolyTime_add_binary
  have hCompLeJ := (hCompJ.prodMk hTValJ).comp computableInPolyTime_le_binary
  have hSingleJobOk := hJobsLen.forall_lt ((hpPosJ.and hMachLtJ).and hCompLeJ)
  have hMach₁ : ComputableInPolyTime encJK encodeBinaryNat
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦
        rawBinItemVal (r.1.1.2, r.1.2)) := pfst.comp hMachJ
  have hMach₂ : ComputableInPolyTime encJK encodeBinaryNat
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦
        rawBinItemVal (r.1.1.2, r.2)) :=
    (((pfst.comp pfst).comp psnd).prodMk psnd).comp computableInPolyTime_rawBinItemVal
  have hS₁ : ComputableInPolyTime encJK encodeBinaryNat
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦
        rawBinItemVal (r.1.1.2, r.1.1.1.processingTimes.length + r.1.2)) := pfst.comp hLoadJ
  have hS₂ : ComputableInPolyTime encJK encodeBinaryNat
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦
        rawBinItemVal (r.1.1.2, r.1.1.1.processingTimes.length + r.2)) :=
    (((pfst.comp pfst).comp psnd).prodMk
      (padd ((pfst.comp pfst).comp hJobsLen) psnd)).comp computableInPolyTime_rawBinItemVal
  have hp₁ : ComputableInPolyTime encJK encodeBinaryNat
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.toNatList.getD (r.1.2 + 2) 0) :=
    (pfst (ea := encJ) (eb := unaryUnit) (βΓ := Unit)).comp hpValJ
  have hI_JK : ComputableInPolyTime encJK encodeBinaryScheduling
      (fun r : ((SchedulingDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1) :=
    ((pfst (ea := encJ) (eb := unaryUnit) (βΓ := Unit)).comp
      (pfst (ea := enc) (eb := unaryUnit) (βΓ := Unit))).comp
      (pfst (ea := encodeBinaryScheduling) (eb := eid) (βΓ := Bool))
  have hp₂ := hInVal (ea := encJK) hI_JK (padd psnd (pnat 2))
  have hU₁ := (((hS₁.prodMk hp₁).comp computableInPolyTime_add_binary).prodMk
    (pconst (ea := encJK) (eb := encodeBinaryNat) 1)).comp computableInPolyTime_add_binary
  have hU₂ := (((hS₂.prodMk hp₂).comp computableInPolyTime_add_binary).prodMk
    (pconst (ea := encJK) (eb := encodeBinaryNat) 1)).comp computableInPolyTime_add_binary
  have hC₁ := (pfst (ea := encJ) (eb := unaryUnit) (βΓ := Unit)).comp hCompJ
  have hC₂ := (((hS₂.prodMk hp₂).comp computableInPolyTime_add_binary).prodMk
    (pconst (ea := encJK) (eb := encodeBinaryNat) 2)).comp computableInPolyTime_add_binary
  have hSrvPair := (((((hS₁.prodMk hS₂).comp computableInPolyTime_eq_binary).not).and
    (((hS₁.prodMk hU₂).comp computableInPolyTime_eq_binary).not)).and
    (((hU₁.prodMk hS₂).comp computableInPolyTime_eq_binary).not)).and
    (((hU₁.prodMk hU₂).comp computableInPolyTime_eq_binary).not)
  have hMachPair := (((hMach₁.prodMk hMach₂).comp computableInPolyTime_eq_binary).not).or
    (((hC₁.prodMk hS₂).comp computableInPolyTime_le_binary).or
      ((hC₂.prodMk hS₁).comp computableInPolyTime_le_binary))
  have hPairGuard := ComputableInPolyTime.ite (plt (pfst.comp psnd) psnd)
    (hSrvPair.and hMachPair) (pconst true)
  have hAllPairs := hJobsLen.forall_lt ((pfst.comp hJobsLen).forall_lt hPairGuard)
  have hV := ((hmPos.and hnPos).and hSingleJobOk).and hAllPairs
  refine inNP_iff.mpr ⟨Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X,
    _, hV, fun I ↦ ?_⟩
  have hget_p : ∀ (k : ℕ) (hk : k < I.processingTimes.length),
      I.toNatList.getD (k + 2) 0 = I.processingTimes[k]'hk := fun k hk ↦ by
    simp [SchedulingDecisionInstance.toNatList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk]
  constructor
  · rintro ⟨hvalid, σ, hσ, hC⟩
    let n := I.processingTimes.length
    let machList : List ℕ := (List.finRange n).map fun j ↦ (σ.machine j).1
    let loadList : List ℕ := (List.finRange n).map fun j ↦ σ.loadTime j
    let w : List Bool := encodeBinaryNatList (machList ++ loadList)
    have hw_len : w.length ≤
        (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X : Polynomial ℕ).eval
          (encodeBinaryScheduling I).length := by
      let Lin := (encodeBinaryScheduling I).length
      have hn_le : n ≤ Lin := by
        have hlen := length_le_length_encodeBinaryNatList I.toNatList
        rw [SchedulingDecisionInstance.toNatList_def, List.length_cons, List.length_cons] at hlen
        exact (by omega : n ≤ n + 2).trans hlen
      have hm_len : (encodeBinaryNat I.numMachines).length ≤ Lin :=
        length_encodeBinaryNat_le_length_encodeBinaryNatList_of_mem
          (by simp [SchedulingDecisionInstance.toNatList])
      have hT_len : (encodeBinaryNat I.targetMakespan).length ≤ Lin :=
        length_encodeBinaryNat_le_length_encodeBinaryNatList_of_mem
          (by simp [SchedulingDecisionInstance.toNatList])
      have hBound : ∀ d ∈ machList ++ loadList, (encodeBinaryNat d).length ≤ Lin := by
        intro d hd
        rcases List.mem_append.mp hd with hm_mem | hl_mem
        · rcases List.mem_map.mp hm_mem with ⟨j, _, rfl⟩
          exact (length_encodeBinaryNat_mono (σ.machine j).2.le).trans hm_len
        · rcases List.mem_map.mp hl_mem with ⟨j, _, rfl⟩
          have hle : σ.loadTime j ≤ I.targetMakespan :=
            (loadTime_lt_compTime I.procFn σ j).le.trans
              ((compTime_le_makespan I.procFn σ j).trans hC)
          exact (length_encodeBinaryNat_mono hle).trans hT_len
      have hlen_w := length_encodeBinaryNatList_le_of_bound (machList ++ loadList) Lin hBound
      rw [List.length_append, show machList.length = n by simp [machList],
        show loadList.length = n by simp [loadList]] at hlen_w
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      nlinarith
    have hw_mach : ∀ j : Fin n, rawBinItemVal (w, j.1) = (σ.machine j).1 := fun j ↦ by
      rw [rawBinItemVal_encodeBinaryNatList, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [machList]),
        List.getElem?_eq_getElem (by simp [machList])]
      simp [machList]
    have hw_load : ∀ j : Fin n, rawBinItemVal (w, n + j.1) = σ.loadTime j := fun j ↦ by
      rw [rawBinItemVal_encodeBinaryNatList, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [machList]),
        show n + j.1 - machList.length = j.1 by simp [machList],
        List.getElem?_eq_getElem (by simp [loadList])]
      simp [loadList]
    refine ⟨w, hw_len, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Function.comp_apply]
    have hget_m : I.toNatList.getD 0 0 = I.numMachines := rfl
    have hget_T : I.toNatList.getD 1 0 = I.targetMakespan := rfl
    rw [hget_m, hget_T]
    refine ⟨⟨⟨hvalid.1, hvalid.2.1⟩, fun j hj ↦ ?_⟩, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    · have hp_pos := hvalid.2.2 (I.processingTimes[j]'hj) (List.getElem_mem hj)
      have hcomp := (compTime_le_makespan I.procFn σ ⟨j, hj⟩).trans hC
      rw [compTime_def, execLen_def, SchedulingDecisionInstance.procFn_apply] at hcomp
      rw [hget_p j hj, hw_mach ⟨j, hj⟩, hw_load ⟨j, hj⟩]
      exact ⟨⟨hp_pos, (σ.machine ⟨j, hj⟩).2⟩, by omega⟩
    · split_ifs with hlt
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hw_load ⟨j₁, hj₁⟩, hw_load ⟨j₂, hj₂⟩]
          exact fun h ↦ absurd (Fin.ext_iff.mp (hσ.loadTime_injective h)) (Nat.ne_of_lt hlt)
        · rw [hw_load ⟨j₁, hj₁⟩, hw_load ⟨j₂, hj₂⟩, hget_p j₂ hj₂]
          have hne := hσ.loadTime_ne_unloadTime ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
          rw [unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply] at hne
          omega
        · rw [hw_load ⟨j₁, hj₁⟩, hw_load ⟨j₂, hj₂⟩, hget_p j₁ hj₁]
          have hne := (hσ.loadTime_ne_unloadTime ⟨j₂, hj₂⟩ ⟨j₁, hj₁⟩).symm
          rw [unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply] at hne
          omega
        · rw [hw_load ⟨j₁, hj₁⟩, hw_load ⟨j₂, hj₂⟩, hget_p j₁ hj₁, hget_p j₂ hj₂]
          have hinj := hσ.unloadTime_injective
          intro h
          have heq_u : unloadTime I.procFn σ ⟨j₁, hj₁⟩ = unloadTime I.procFn σ ⟨j₂, hj₂⟩ := by
            simp only [unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply]; omega
          exact absurd (Fin.ext_iff.mp (hinj heq_u)) (Nat.ne_of_lt hlt)
        · rw [hw_mach ⟨j₁, hj₁⟩, hw_mach ⟨j₂, hj₂⟩, hw_load ⟨j₁, hj₁⟩, hw_load ⟨j₂, hj₂⟩,
            hget_p j₁ hj₁, hget_p j₂ hj₂]
          by_cases hm_eq : (σ.machine ⟨j₁, hj₁⟩).1 = (σ.machine ⟨j₂, hj₂⟩).1
          · right
            have hnon := hσ.compTime_le_loadTime_or
              (fun h ↦ absurd (Fin.ext_iff.mp h) (Nat.ne_of_lt hlt)) (Fin.ext hm_eq)
            simpa only [compTime_def, execLen_def, SchedulingDecisionInstance.procFn_apply,
              Nat.add_assoc] using hnon
          · exact Or.inl hm_eq
      · trivial
  · rintro ⟨w, _, hVw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Function.comp_apply] at hVw
    have hget_m : I.toNatList.getD 0 0 = I.numMachines := rfl
    have hget_T : I.toNatList.getD 1 0 = I.targetMakespan := rfl
    rw [hget_m, hget_T] at hVw
    obtain ⟨⟨⟨hm_pos, hn_pos⟩, hsingle⟩, hpairs⟩ := hVw
    have hvalid : I.IsWellFormed := by
      refine ⟨hm_pos, hn_pos, fun p hp ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hs := (hsingle j hj).1.1
      rwa [hget_p j hj] at hs
    let σ : Schedule I.numMachines I.processingTimes.length :=
      { loadTime := fun j ↦ rawBinItemVal (w, I.processingTimes.length + j.1)
        machine := fun j ↦ ⟨rawBinItemVal (w, j.1), by
          have hm_lt := (hsingle j.1 j.2).1.2; omega⟩ }
    have hpair_ord : ∀ {j₁ j₂ : Fin I.processingTimes.length}, j₁ < j₂ →
        σ.loadTime j₁ ≠ σ.loadTime j₂ ∧
        σ.loadTime j₁ ≠ unloadTime I.procFn σ j₂ ∧
        unloadTime I.procFn σ j₁ ≠ σ.loadTime j₂ ∧
        unloadTime I.procFn σ j₁ ≠ unloadTime I.procFn σ j₂ ∧
        (σ.machine j₁ = σ.machine j₂ →
          compTime I.procFn σ j₁ ≤ σ.loadTime j₂ ∨ compTime I.procFn σ j₂ ≤ σ.loadTime j₁) := by
      intro j₁ j₂ hlt
      have hp := hpairs j₁.1 j₁.2 j₂.1 j₂.2
      simp only [show j₁.1 < j₂.1 from hlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hp
      obtain ⟨⟨⟨⟨hss, hsu⟩, hus⟩, huu⟩, hmach⟩ := hp
      rw [hget_p j₂.1 j₂.2] at hsu
      rw [hget_p j₁.1 j₁.2] at hus
      rw [hget_p j₁.1 j₁.2, hget_p j₂.1 j₂.2] at huu hmach
      refine ⟨hss, ?_, ?_, ?_, fun hm_eq ↦ ?_⟩
      · simpa only [σ, unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply,
          Nat.add_assoc] using hsu
      · simpa only [σ, unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply,
          Nat.add_assoc] using hus
      · simp only [σ, unloadTime_def, offset_def, SchedulingDecisionInstance.procFn_apply]; omega
      · rcases hmach with hm_ne | hnon
        · exact absurd (congrArg Fin.val hm_eq) hm_ne
        · simpa only [compTime_def, execLen_def, SchedulingDecisionInstance.procFn_apply,
            Nat.add_assoc] using hnon
    refine ⟨hvalid, σ, ?_, ?_⟩
    · rw [isFeasible_iff_nonOverlap]
      refine ⟨fun x y hxy ↦ ?_, fun j₁ j₂ hne hmach ↦ ?_⟩
      · rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at hxy
        · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hxy (hpair_ord hlt).1
          · rfl
          · exact absurd hxy.symm (hpair_ord hgt).1
        · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hxy (hpair_ord hlt).2.1
          · exact absurd hxy (loadTime_lt_unloadTime I.procFn σ j₁).ne
          · exact absurd hxy.symm (hpair_ord hgt).2.2.1
        · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hxy (hpair_ord hlt).2.2.1
          · exact absurd hxy (loadTime_lt_unloadTime I.procFn σ j₁).ne.symm
          · exact absurd hxy.symm (hpair_ord hgt).2.1
        · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hxy (hpair_ord hlt).2.2.2.1
          · rfl
          · exact absurd hxy.symm (hpair_ord hgt).2.2.2.1
      · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact (hpair_ord hlt).2.2.2.2 hmach
        · exact absurd rfl hne
        · exact ((hpair_ord hgt).2.2.2.2 hmach.symm).symm
    · rw [makespan_le_iff]; intro j
      have hc := (hsingle j.1 j.2).2
      rw [hget_p j.1 j.2] at hc
      rw [compTime_def, execLen_def, SchedulingDecisionInstance.procFn_apply]
      omega

/-- `schedulingDecisionLanguage` belongs unconditionally to `InNP encodeUnaryScheduling`. -/
theorem schedulingDecisionLanguage_inNP_unary :
    InNP encodeUnaryScheduling schedulingDecisionLanguage :=
  InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨id, computableInPolyTime_unaryToBinary_scheduling, fun _ ↦ Iff.rfl⟩)
    schedulingDecisionLanguage_inNP_binary

/-! ### 3. Modular Reduction from $3$-Partition and Bidirectional Equisatisfiability -/

/-- Guard selecting the non-trivial core regime (`I.IsWellFormed` and `2 ≤ I.numTriples`) for the
$3$-Partition reduction. -/
def tpIsCoreRegime (I : ThreePartitionInstance) : Bool :=
  decide I.IsWellFormed && decide (2 ≤ I.numTriples)

lemma tpIsCoreRegime_def (I : ThreePartitionInstance) :
    tpIsCoreRegime I = (decide I.IsWellFormed && decide (2 ≤ I.numTriples)) := by rfl

@[simp, grind =] lemma tpIsCoreRegime_eq_true_iff {I : ThreePartitionInstance} :
    tpIsCoreRegime I = true ↔ I.IsWellFormed ∧ 2 ≤ I.numTriples := by
  simp [tpIsCoreRegime]

/-- Core scheduling instance constructed from a $3$-Partition instance `I` (`m = I.numTriples`,
$p_i = 2 m a_i - 2$, $T = 2 m B + 2 m - 2$). -/
def tpCoreSchedulingInstance (I : ThreePartitionInstance) : SchedulingDecisionInstance :=
  ⟨I.numTriples, I.items.map (fun a ↦ 2 * I.numTriples * a - 2),
    2 * I.numTriples * I.bound + 2 * I.numTriples - 2⟩

lemma tpCoreSchedulingInstance_def (I : ThreePartitionInstance) :
    tpCoreSchedulingInstance I =
      ⟨I.numTriples, I.items.map (fun a ↦ 2 * I.numTriples * a - 2),
        2 * I.numTriples * I.bound + 2 * I.numTriples - 2⟩ := by rfl

/-- Total polynomial-weight Karp reduction from `ThreePartitionInstance` to
`SchedulingDecisionInstance`. -/
def threePartitionToScheduling (I : ThreePartitionInstance) : SchedulingDecisionInstance :=
  if tpIsCoreRegime I then tpCoreSchedulingInstance I
  else if decide I.IsWellFormed then yesWitnessScheduling
  else noWitnessScheduling

lemma threePartitionToScheduling_def (I : ThreePartitionInstance) :
    threePartitionToScheduling I =
      if tpIsCoreRegime I then tpCoreSchedulingInstance I
      else if decide I.IsWellFormed then yesWitnessScheduling
      else noWitnessScheduling := by rfl

theorem tpCoreSchedulingInstance_isWellFormed {I : ThreePartitionInstance}
    (hcore : tpIsCoreRegime I = true) :
    (tpCoreSchedulingInstance I).IsWellFormed := by
  obtain ⟨hI, hm2⟩ := tpIsCoreRegime_eq_true_iff.mp hcore
  rw [tpCoreSchedulingInstance_def, SchedulingDecisionInstance.isWellFormed_iff]
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · simp [hI.1]; omega
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    have ha_pos := (hI.2.1 a ha).1
    have h4 : 4 ≤ 2 * I.numTriples * a := by nlinarith
    omega

theorem threePartitionToScheduling_isWellFormed (I : ThreePartitionInstance) :
    (threePartitionToScheduling I).IsWellFormed := by
  rw [threePartitionToScheduling_def]
  split_ifs with h1 h2
  · exact tpCoreSchedulingInstance_isWellFormed h1
  · exact yesWitnessScheduling_isWellFormed
  · exact noWitnessScheduling_isWellFormed

private lemma sum_fin_getElem (l : List ℕ) : ∑ k : Fin l.length, l[k.1] = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (f := fun k : Fin (xs.length + 1) ↦ (x :: xs)[k.1])

private lemma tpCore_execLen_eq {I : ThreePartitionInstance} (hcore : tpIsCoreRegime I = true)
    (i : Fin (tpCoreSchedulingInstance I).processingTimes.length) :
    execLen (tpCoreSchedulingInstance I).procFn i =
      2 * I.numTriples * I.items[i.1]'(by simpa [tpCoreSchedulingInstance] using i.2) := by
  obtain ⟨hI, hm2⟩ := tpIsCoreRegime_eq_true_iff.mp hcore
  have hi : i.1 < I.items.length := by simpa [tpCoreSchedulingInstance] using i.2
  have ha_pos := (hI.2.1 (I.items[i.1]'hi) (List.getElem_mem hi)).1
  have h4 : 4 ≤ 2 * I.numTriples * (I.items[i.1]'hi) := by nlinarith
  have hp_eq : (tpCoreSchedulingInstance I).processingTimes[i.1]'i.2 =
      2 * I.numTriples * (I.items[i.1]'hi) - 2 := by
    simp [tpCoreSchedulingInstance]
  rw [execLen_def, SchedulingDecisionInstance.procFn_apply, hp_eq]
  omega

private lemma tpCore_offset_eq {I : ThreePartitionInstance} (hcore : tpIsCoreRegime I = true)
    (i : Fin (tpCoreSchedulingInstance I).processingTimes.length) :
    offset (tpCoreSchedulingInstance I).procFn i =
      2 * I.numTriples * I.items[i.1]'(by simpa [tpCoreSchedulingInstance] using i.2) - 1 := by
  rw [offset_eq_execLen_sub_one, tpCore_execLen_eq hcore i]

private lemma tpCore_forward {I : ThreePartitionInstance} (hcore : tpIsCoreRegime I = true)
    (hp : I.HasThreePartition) :
    (tpCoreSchedulingInstance I).HasScheduleLe := by
  obtain ⟨hI, hm2⟩ := tpIsCoreRegime_eq_true_iff.mp hcore
  let J := tpCoreSchedulingInstance I
  have hlen : J.processingTimes.length = I.items.length := by simp [J, tpCoreSchedulingInstance]
  obtain ⟨A₀, hdisj₀, huniv₀, hcard_sum₀⟩ :=
    (ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition I).mp hp
  let e : Fin J.processingTimes.length ≃ Fin I.items.length := finCongr hlen
  let A : Fin I.numTriples → Finset (Fin J.processingTimes.length) :=
    fun j ↦ (A₀ j).map e.symm.toEmbedding
  have hA_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      simp only [A, Finset.mem_map, Equiv.toEmbedding_apply] at hi₁ hi₂
      rcases hi₁ with ⟨k₁, hk₁, rfl⟩
      rcases hi₂ with ⟨k₂, hk₂, heq⟩
      exact Finset.disjoint_left.mp (hdisj₀ hne) hk₁ (e.symm.injective heq ▸ hk₂)
  have hA_univ : Finset.univ.biUnion A = Finset.univ := by
    ext i; simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    have hi : e i ∈ Finset.univ.biUnion A₀ := huniv₀.symm ▸ Finset.mem_univ (e i)
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    exact iff_true_intro ⟨j, e i, hj, e.symm_apply_apply i⟩
  have hA_sum : ∀ j : Fin I.numTriples,
      ∑ i ∈ A j, I.items[(e i).1] = I.bound := fun j ↦ by
    simp only [A, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    exact (hcard_sum₀ j).2
  have hex_mach : ∀ i : Fin J.processingTimes.length, ∃ j : Fin I.numTriples, i ∈ A j := fun i ↦ by
    have hi : i ∈ Finset.univ.biUnion A := hA_univ.symm ▸ Finset.mem_univ i
    simpa using hi
  let mach : Fin J.processingTimes.length → Fin I.numTriples :=
    fun i ↦ Classical.choose (hex_mach i)
  have hmach_mem : ∀ i, i ∈ A (mach i) := fun i ↦ Classical.choose_spec (hex_mach i)
  let σ : Schedule J.numMachines J.processingTimes.length :=
    { loadTime := fun i ↦
        2 * (mach i).1 + ∑ k ∈ (A (mach i)).filter (· < i), execLen J.procFn k
      machine := mach }
  have hord_same : ∀ {i₁ i₂ : Fin J.processingTimes.length},
      mach i₁ = mach i₂ → i₁ < i₂ → compTime J.procFn σ i₁ ≤ σ.loadTime i₂ := by
    intro i₁ i₂ hmach hlt
    let j := mach i₁
    have hsub : insert i₁ ((A j).filter (· < i₁)) ⊆ (A j).filter (· < i₂) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_filter] at hk ⊢
      rcases hk with hk_eq | ⟨hkA, hki₁⟩
      · rw [hk_eq]; exact ⟨hmach_mem i₁, hlt⟩
      · exact ⟨hkA, hki₁.trans hlt⟩
    have hnotmem : i₁ ∉ (A j).filter (· < i₁) :=
      fun h ↦ lt_irrefl i₁ (Finset.mem_filter.mp h).2
    have hsum := Finset.sum_le_sum_of_subset (f := execLen J.procFn) hsub
    rw [Finset.sum_insert hnotmem] at hsum
    have hcomp₁ : compTime J.procFn σ i₁ =
        (2 * (mach i₁).1 + ∑ k ∈ (A j).filter (· < i₁), execLen J.procFn k) +
          execLen J.procFn i₁ := by
      rw [compTime_def]
    have hload₂ : σ.loadTime i₂ =
        2 * (mach i₁).1 + ∑ k ∈ (A j).filter (· < i₂), execLen J.procFn k := by
      dsimp only [σ, j]; rw [hmach]
    rw [hcomp₁, hload₂]
    omega
  have hload_mod : ∀ i : Fin J.processingTimes.length,
      (σ.loadTime i + 1) % (2 * I.numTriples) = 2 * (mach i).1 + 1 := by
    intro i
    let Q := ∑ k ∈ (A (mach i)).filter (· < i), I.items[(e k).1]
    have hsum_eq : ∑ k ∈ (A (mach i)).filter (· < i), execLen J.procFn k =
        2 * I.numTriples * Q := by
      simp only [Q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ tpCore_execLen_eq hcore k
    have hlt_mod : 2 * (mach i).1 + 1 < 2 * I.numTriples := by have := (mach i).2; omega
    have hrew : σ.loadTime i + 1 = (2 * (mach i).1 + 1) + 2 * I.numTriples * Q := by
      dsimp only [σ]; rw [hsum_eq]; omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_mod]
  have hunload_mod : ∀ i : Fin J.processingTimes.length,
      (unloadTime J.procFn σ i + 1) % (2 * I.numTriples) = 2 * (mach i).1 := by
    intro i
    let Q := ∑ k ∈ (A (mach i)).filter (· < i), I.items[(e k).1]
    have hsum_eq : ∑ k ∈ (A (mach i)).filter (· < i), execLen J.procFn k =
        2 * I.numTriples * Q := by
      simp only [Q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ tpCore_execLen_eq hcore k
    have ha_pos := (hI.2.1 (I.items[(e i).1]'(e i).2) (List.getElem_mem (e i).2)).1
    have hlt_mod : 2 * (mach i).1 < 2 * I.numTriples := by have := (mach i).2; omega
    have hrew : unloadTime J.procFn σ i + 1 =
        2 * (mach i).1 + 2 * I.numTriples * (Q + I.items[(e i).1]) := by
      rw [unloadTime_def, tpCore_offset_eq hcore i]
      dsimp only [σ]; rw [hsum_eq]
      have hpos : 1 ≤ 2 * I.numTriples * I.items[(e i).1] := by nlinarith
      have hdist : 2 * I.numTriples * (Q + I.items[(e i).1]) =
          2 * I.numTriples * Q + 2 * I.numTriples * I.items[(e i).1] := Nat.mul_add ..
      change 2 * (mach i).1 + 2 * I.numTriples * Q +
          (2 * I.numTriples * I.items[(e i).1] - 1) + 1 =
        2 * (mach i).1 + 2 * I.numTriples * (Q + I.items[(e i).1])
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_mod]
  refine ⟨σ, ?_, ?_⟩
  · rw [isFeasible_iff_nonOverlap]
    refine ⟨fun x y hxy ↦ ?_, fun i₁ i₂ hne hmach ↦ ?_⟩
    · rcases x with i₁ | i₁ <;> rcases y with i₂ | i₂ <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      · change σ.loadTime i₁ = σ.loadTime i₂ at hxy
        have hmod := congrArg (fun t ↦ (t + 1) % (2 * I.numTriples)) hxy
        rw [hload_mod i₁, hload_mod i₂] at hmod
        have hmach_eq : mach i₁ = mach i₂ := Fin.ext (by omega)
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hord_same hmach_eq hlt; have := loadTime_lt_compTime J.procFn σ i₁; omega
        · rfl
        · have := hord_same hmach_eq.symm hgt; have := loadTime_lt_compTime J.procFn σ i₂; omega
      · change σ.loadTime i₁ = unloadTime J.procFn σ i₂ at hxy
        have hmod := congrArg (fun t ↦ (t + 1) % (2 * I.numTriples)) hxy
        rw [hload_mod i₁, hunload_mod i₂] at hmod
        omega
      · change unloadTime J.procFn σ i₁ = σ.loadTime i₂ at hxy
        have hmod := congrArg (fun t ↦ (t + 1) % (2 * I.numTriples)) hxy
        rw [hunload_mod i₁, hload_mod i₂] at hmod
        omega
      · change unloadTime J.procFn σ i₁ = unloadTime J.procFn σ i₂ at hxy
        have hmod := congrArg (fun t ↦ (t + 1) % (2 * I.numTriples)) hxy
        rw [hunload_mod i₁, hunload_mod i₂] at hmod
        have hmach_eq : mach i₁ = mach i₂ := Fin.ext (by omega)
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hord_same hmach_eq hlt
          have := loadTime_lt_unloadTime J.procFn σ i₂
          have := unloadTime_lt_compTime J.procFn σ i₁; omega
        · rfl
        · have := hord_same hmach_eq.symm hgt
          have := loadTime_lt_unloadTime J.procFn σ i₁
          have := unloadTime_lt_compTime J.procFn σ i₂; omega
    · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact Or.inl (hord_same hmach hlt)
      · exact absurd rfl hne
      · exact Or.inr (hord_same hmach.symm hgt)
  · rw [makespan_le_iff]; intro i
    let j := mach i
    have hsub : insert i ((A j).filter (· < i)) ⊆ A j := by
      intro k hk
      rcases Finset.mem_insert.mp hk with hk_eq | hk'
      · rw [hk_eq]; exact hmach_mem i
      · exact (Finset.mem_filter.mp hk').1
    have hnotmem : i ∉ (A j).filter (· < i) :=
      fun h ↦ lt_irrefl i (Finset.mem_filter.mp h).2
    have hsum_le : ∑ k ∈ insert i ((A j).filter (· < i)), execLen J.procFn k ≤
        ∑ k ∈ A j, execLen J.procFn k := Finset.sum_le_sum_of_subset (f := execLen J.procFn) hsub
    rw [Finset.sum_insert hnotmem] at hsum_le
    have hsum_Aj : ∑ k ∈ A j, execLen J.procFn k = 2 * I.numTriples * I.bound := by
      calc ∑ k ∈ A j, execLen J.procFn k
          = ∑ k ∈ A j, 2 * I.numTriples * I.items[(e k).1] :=
            Finset.sum_congr rfl fun k _ ↦ tpCore_execLen_eq hcore k
        _ = 2 * I.numTriples * ∑ k ∈ A j, I.items[(e k).1] := (Finset.mul_sum ..).symm
        _ = 2 * I.numTriples * I.bound := by rw [hA_sum j]
    have hj_le : (mach i).1 ≤ I.numTriples - 1 := by have := (mach i).2; omega
    have hcomp : compTime J.procFn σ i =
        (2 * (mach i).1 + ∑ k ∈ (A j).filter (· < i), execLen J.procFn k) +
          execLen J.procFn i := by
      rw [compTime_def]
    have hT : J.targetMakespan = 2 * I.numTriples * I.bound + 2 * I.numTriples - 2 := rfl
    rw [hcomp, hT]
    omega

private lemma tpCore_backward {I : ThreePartitionInstance} (hcore : tpIsCoreRegime I = true)
    (hs : (tpCoreSchedulingInstance I).HasScheduleLe) :
    I.HasThreePartition := by
  classical
  obtain ⟨hI, hm2⟩ := tpIsCoreRegime_eq_true_iff.mp hcore
  let J := tpCoreSchedulingInstance I
  have hlen : J.processingTimes.length = I.items.length := by simp [J, tpCoreSchedulingInstance]
  let e : Fin J.processingTimes.length ≃ Fin I.items.length := finCongr hlen
  obtain ⟨σ, hσ, hC⟩ := hs
  let F : Fin I.numTriples → Finset (Fin J.processingTimes.length) :=
    fun j ↦ Finset.univ.filter (fun i ↦ σ.machine i = j)
  have hF_load : ∀ j : Fin I.numTriples, ∑ i ∈ F j, execLen J.procFn i ≤ J.targetMakespan := by
    intro j
    have hsum_eq : ∑ i ∈ F j, execLen J.procFn i =
        ∑ t ∈ Finset.range J.targetMakespan,
          ((F j).filter fun i ↦ t ∈ Finset.Ico (σ.loadTime i) (compTime J.procFn σ i)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub :
          Finset.Ico (σ.loadTime i) (compTime J.procFn σ i) ⊆ Finset.range J.targetMakespan :=
        fun t ht ↦ Finset.mem_range.mpr
          ((Finset.mem_Ico.mp ht).2.trans_le ((compTime_le_makespan J.procFn σ i).trans hC))
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Nat.card_Ico, compTime_def]
      omega
    rw [hsum_eq]
    calc ∑ t ∈ Finset.range J.targetMakespan,
          ((F j).filter fun i ↦ t ∈ Finset.Ico (σ.loadTime i) (compTime J.procFn σ i)).card
        ≤ ∑ _t ∈ Finset.range J.targetMakespan, 1 := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
          by_contra hne
          have h1 := Finset.mem_filter.mp hi₁
          have h2 := Finset.mem_filter.mp hi₂
          have hm1 : (σ.machine i₁ : Fin I.numTriples) = j := (Finset.mem_filter.mp h1.1).2
          have hm2' : (σ.machine i₂ : Fin I.numTriples) = j := (Finset.mem_filter.mp h2.1).2
          exact Finset.disjoint_left.mp (hσ.disjoint_Ico hne (hm1.trans hm2'.symm)) h1.2 h2.2
      _ = J.targetMakespan := by simp
  have hF_sum_le : ∀ j : Fin I.numTriples, ∑ i ∈ F j, I.items[(e i).1] ≤ I.bound := by
    intro j
    have h1 := hF_load j
    have hrew : ∑ i ∈ F j, execLen J.procFn i = 2 * I.numTriples * ∑ i ∈ F j, I.items[(e i).1] := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ tpCore_execLen_eq hcore i
    have hT : J.targetMakespan = 2 * I.numTriples * I.bound + 2 * I.numTriples - 2 := rfl
    rw [hrew, hT] at h1
    have hlt :
        2 * I.numTriples * ∑ i ∈ F j, I.items[(e i).1] < 2 * I.numTriples * (I.bound + 1) := by
      have hm_pos : 1 ≤ 2 * I.numTriples := by omega
      have hmul :
          2 * I.numTriples * (I.bound + 1) = 2 * I.numTriples * I.bound + 2 * I.numTriples :=
        (Nat.mul_add (2 * I.numTriples) I.bound 1).trans (by simp)
      omega
    nlinarith
  have hF_tot : ∑ j : Fin I.numTriples, ∑ i ∈ F j, I.items[(e i).1] =
      ∑ _j ∈ (Finset.univ : Finset (Fin I.numTriples)), I.bound := by
    have hpart : ∑ j : Fin I.numTriples, ∑ i ∈ F j, I.items[(e i).1] =
        ∑ i : Fin J.processingTimes.length, I.items[(e i).1] := by
      have hfilt : ∀ j : Fin I.numTriples,
          F j = Finset.univ.filter (fun i : Fin J.processingTimes.length ↦ (σ.machine i).1 = j.1) :=
        fun j ↦ Finset.filter_congr fun i _ ↦ Fin.ext_iff
      simp_rw [hfilt, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : (σ.machine i).1 < I.numTriples := (σ.machine i).2
      have heq : (∑ j : Fin I.numTriples, if (σ.machine i).1 = j.1 then I.items[(e i).1] else 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin I.numTriples)),
            if j = ⟨(σ.machine i).1, hi_lt⟩ then I.items[(e i).1] else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hval : (σ.machine i).1 = j.1
        · have hj : j = ⟨(σ.machine i).1, hi_lt⟩ := Fin.ext hval.symm
          rw [ite_eq_left hval, ite_eq_left hj]
        · have hj : j ≠ ⟨(σ.machine i).1, hi_lt⟩ := fun h ↦ hval (congrArg Fin.val h).symm
          rw [ite_eq_right hval, ite_eq_right hj]
      rw [heq, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hpart, Equiv.sum_comp e (fun k : Fin I.items.length ↦ I.items[k.1]),
      sum_fin_getElem, hI.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hF_sum_eq : ∀ j : Fin I.numTriples, ∑ i ∈ F j, I.items[(e i).1] = I.bound :=
    fun j ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hF_sum_le j)).mp hF_tot j (Finset.mem_univ j)
  let g : Fin I.items.length → Fin I.numTriples := fun k ↦ σ.machine (e.symm k)
  refine ⟨g, fun j ↦ ?_⟩
  have hfib : Finset.univ.filter (fun k : Fin I.items.length ↦ g k = j) =
      (F j).map e.toEmbedding := by
    ext k
    simp only [F, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    refine ⟨fun hk ↦ ⟨e.symm k, hk, e.apply_symm_apply k⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    have hval : (σ.machine i).1 = j.1 := Fin.ext_iff.mp hi
    exact Fin.ext hval
  have hsum_g : ∑ k ∈ Finset.univ.filter (fun k ↦ g k = j), I.items[k.1] = I.bound := by
    rw [hfib, Finset.sum_map]
    exact hF_sum_eq j
  exact ⟨hI.card_eq_three_of_sum_eq_bound (by omega) hsum_g, hsum_g⟩

/-- Bidirectional equisatisfiability of `threePartitionToScheduling` into
`schedulingDecisionLanguage` relative to `threePartitionLanguage`. -/
theorem threePartitionToScheduling_mem_iff (I : ThreePartitionInstance) :
    threePartitionToScheduling I ∈ schedulingDecisionLanguage ↔ I ∈ threePartitionLanguage := by
  rw [mem_schedulingDecisionLanguage_iff, mem_threePartitionLanguage_iff,
    threePartitionToScheduling_def]
  by_cases h1 : tpIsCoreRegime I = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hI := (tpIsCoreRegime_eq_true_iff.mp h1).1
    exact ⟨fun ⟨_, hs⟩ ↦ ⟨hI, tpCore_backward h1 hs⟩,
      fun ⟨_, hp⟩ ↦ ⟨tpCoreSchedulingInstance_isWellFormed h1, tpCore_forward h1 hp⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : decide I.IsWellFormed = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have hI : I.IsWellFormed := of_decide_eq_true h2
      have hm_lt : I.numTriples ≤ 1 := by
        by_contra hge
        exact h1 (tpIsCoreRegime_eq_true_iff.mpr ⟨hI, by omega⟩)
      refine ⟨fun _ ↦ ⟨hI, ?_⟩, fun _ ↦ yesWitnessScheduling_mem⟩
      rcases (by omega : I.numTriples = 0 ∨ I.numTriples = 1) with hm0 | hm1
      · refine ⟨fun i ↦ ⟨0, by have hlen1 := hI.1; have hi2 := i.2; omega⟩, fun j ↦ ?_⟩
        exact absurd j.2 (by omega)
      · refine ⟨fun _ ↦ ⟨0, by omega⟩, fun j ↦ ?_⟩
        have hall : Finset.univ.filter (fun i : Fin I.items.length ↦
            (⟨0, by omega⟩ : Fin I.numTriples) = j) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (Fin.ext (show 0 = j.1 by have hj2 := j.2; omega))
        refine ⟨?_, ?_⟩
        · rw [hall, Finset.card_univ, Fintype.card_fin, hI.1, hm1]
        · rw [hall, sum_fin_getElem, hI.2.2, hm1, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      exact ⟨fun h ↦ absurd h noWitnessScheduling_not_mem,
        fun ⟨hI, _⟩ ↦ absurd (decide_eq_true hI) h2⟩

/-! ### 4. Polynomial-Time Computability and Strong $\mathrm{NP}$-Completeness -/

/-- `threePartitionToScheduling` is computable in polynomial time under the prefix-free unary
encodings `encodeUnaryThreePartition` and `encodeUnaryScheduling`. -/
theorem computableInPolyTime_threePartitionToScheduling :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryScheduling
      threePartitionToScheduling := by
  let eid := (id : List Bool → List Bool)
  let encI := encodeProdList encodeUnaryThreePartition unaryUnit
  have hList : ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.toNatList := (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hm : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.numTriples) :=
    ((hList.prodMk (pconst 0)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hB : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.bound) :=
    ((hList.prodMk (pconst 1)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hn : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.items.length) :=
    (psub (hList.comp computableInPolyTime_length_unaryNatList) (pnat 2)).of_eq fun _ ↦ by
      dsimp only [Function.comp_apply]
      rw [ThreePartitionInstance.toNatList_def]
      simp
  have haI : ComputableInPolyTime encI unaryUnit
      (fun q : ThreePartitionInstance × ℕ ↦ q.1.items.getD q.2 0) :=
    (((pfst.comp hList).prodMk (padd psnd (pnat 2))).comp
      computableInPolyTime_getD_unaryNatList).of_eq fun ⟨_, _⟩ ↦ rfl
  have hBI : ComputableInPolyTime encI unaryUnit (fun q : ThreePartitionInstance × ℕ ↦ q.1.bound) :=
    pfst.comp hB
  have hLenEq := peq hn (pmul (pnat 3) hm)
  have hItemPos := plt (pnat 0) haI
  have hItemLow := plt hBI (pmul (pnat 4) haI)
  have hItemHigh := plt (pmul (pnat 2) haI) hBI
  have hAllBounds := hn.forall_lt ((hItemPos.and hItemLow).and hItemHigh)
  have hRepItem : ComputableInPolyTime encI eid
      (fun q : ThreePartitionInstance × ℕ ↦ List.replicate (q.1.items.getD q.2 0) true) :=
    (haI.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hItemsSum : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.items.sum) :=
    ((hn.build_flatMap_bool hRepItem).comp (computableInPolyTime_length eid)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply, eid, id_eq]
      have hlen_sum : ∀ (k : ℕ) (f : ℕ → ℕ),
          ((List.range k).flatMap (fun i ↦ List.replicate (f i) true)).length =
            ∑ i ∈ Finset.range k, f i := fun k f ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih, List.length_replicate, Finset.sum_range_succ]
      rw [hlen_sum]
      induction I.items with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.sum_cons,
          Nat.add_comm _ x, ← ih]
        exact congrArg (x + ·) (Finset.sum_congr rfl fun _ _ ↦ List.getD_cons_succ)
  have hSumEq := peq hItemsSum (pmul hm hB)
  have hWF : ComputableInPolyTime encodeUnaryThreePartition encodeBool
      (fun I ↦ decide I.IsWellFormed) :=
    ((hLenEq.and hAllBounds).and hSumEq).of_eq fun I ↦ by
      by_cases h : I.IsWellFormed
      · obtain ⟨h1, h2, h3⟩ := h
        have hwf : I.IsWellFormed := ⟨h1, h2, h3⟩
        rw [decide_eq_true hwf]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨h1, fun i hi ↦ ?_⟩, h3⟩
        obtain ⟨hb1, hb2, hb3⟩ := h2 (I.items[i]'hi) (List.getElem_mem hi)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        omega
      · rw [decide_eq_false h]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false,
          List.mem_range]
        by_cases h1 : I.items.length = 3 * I.numTriples
        · by_cases h3 : I.items.sum = I.numTriples * I.bound
          · left; right
            have hnot2 : ¬ ∀ a ∈ I.items, 0 < a ∧ I.bound < 4 * a ∧ 2 * a < I.bound :=
              fun h2 ↦ h ⟨h1, h2, h3⟩
            push Not at hnot2
            obtain ⟨a, ha, hfail⟩ := hnot2
            obtain ⟨i, hi, ha_eq⟩ := List.getElem_of_mem ha
            subst ha_eq
            refine ⟨i, hi, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            by_cases h0 : 0 < I.items[i]'hi
            · by_cases hlow : I.bound < 4 * (I.items[i]'hi)
              · have hhigh := hfail h0 hlow
                simp [show ¬ 2 * I.items[i]'hi < I.bound by omega]
              · simp [hlow]
            · simp [h0]
          · exact Or.inr h3
        · exact Or.inl (Or.inl h1)
  have hCorePred : ComputableInPolyTime encodeUnaryThreePartition encodeBool tpIsCoreRegime :=
    hWF.and (plt (pnat 1) hm |>.of_eq fun I ↦ by
      by_cases hm2 : 2 ≤ I.numTriples <;> simp [hm2] <;> omega)
  have hT : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ 2 * I.numTriples * I.bound + 2 * I.numTriples - 2) :=
    psub (padd (pmul (pmul (pnat 2) hm) hB) (pmul (pnat 2) hm)) (pnat 2)
  have hUnaryNat : ComputableInPolyTime unaryUnit eid encodeUnaryNat :=
    (papp (((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate) (pconst [false])).of_eq fun n ↦
      (encodeUnaryNat_def n).symm
  have hEncM : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryNat I.numTriples) := hm.comp hUnaryNat
  have hEncT : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryNat (2 * I.numTriples * I.bound + 2 * I.numTriples - 2)) :=
    hT.comp hUnaryNat
  have hJobTok : ComputableInPolyTime encI eid
      (fun q : ThreePartitionInstance × ℕ ↦
        encodeUnaryNat (2 * q.1.numTriples * (q.1.items.getD q.2 0) - 2)) :=
    (psub (pmul (pmul (pnat 2) (pfst.comp hm)) haI) (pnat 2)).comp hUnaryNat
  have hCoreBits : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryScheduling (tpCoreSchedulingInstance I)) := by
    refine (papp (papp hEncM hEncT) (hn.build_flatMap_bool hJobTok)).of_eq fun I ↦ ?_
    dsimp only [Function.comp_apply, eid, id_eq]
    rw [encodeUnaryScheduling_def, tpCoreSchedulingInstance_def,
      SchedulingDecisionInstance.toNatList_def, encodeUnaryNatList_cons, encodeUnaryNatList_cons,
      ← List.append_assoc, encodeUnaryNatList_def]
    congr 1
    induction I.items with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.getD_cons_zero,
        List.map_cons, List.flatMap_cons, List.flatMap_map]
      congr 1
  have hCoreEnc : ComputableInPolyTime encodeUnaryThreePartition encodeUnaryScheduling
      tpCoreSchedulingInstance := by
    rcases computableInPolyTime_iff.mp hCoreBits with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
  exact ComputableInPolyTime.ite hCorePred hCoreEnc
    (ComputableInPolyTime.ite hWF (pconst yesWitnessScheduling) (pconst noWitnessScheduling))

/-- Polynomial-time many-one reduction from `threePartitionLanguage` to
`schedulingDecisionLanguage` under prefix-free unary encodings. -/
theorem polyTimeManyOneReducible_threePartition_scheduling :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryScheduling
      threePartitionLanguage schedulingDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threePartitionToScheduling, computableInPolyTime_threePartitionToScheduling,
      fun I ↦ (threePartitionToScheduling_mem_iff I).symm⟩

/-- Strong $\mathrm{NP}$-hardness of `schedulingDecisionLanguage` relative to the strong
$\mathrm{NP}$-hardness of `threePartitionLanguage`. -/
theorem isStronglyNPHard_schedulingDecision_of_threePartition
    (h3P : IsStronglyNPHard encodeUnaryThreePartition threePartitionLanguage) :
    IsStronglyNPHard encodeUnaryScheduling schedulingDecisionLanguage := by
  let embed : SchedulingDecisionInstance → ThreePartitionInstance :=
    fun J ↦ ⟨J.numMachines, J.targetMakespan, J.processingTimes⟩
  let retract : ThreePartitionInstance → SchedulingDecisionInstance :=
    fun I ↦ ⟨I.numTriples, I.items, I.bound⟩
  have hembed : ComputableInPolyTime encodeUnaryScheduling encodeUnaryThreePartition embed :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hretract : ComputableInPolyTime encodeUnaryThreePartition encodeUnaryScheduling retract :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact h3P.of_retract_manyOneReducible polyTimeManyOneReducible_threePartition_scheduling
    embed retract hembed hretract fun _ ↦ rfl

/-- Strong $\mathrm{NP}$-completeness of `schedulingDecisionLanguage` relative to the strong
$\mathrm{NP}$-hardness of `threePartitionLanguage`. -/
theorem schedulingDecisionLanguage_isStronglyNPComplete_of_threePartition
    (h3P : IsStronglyNPHard encodeUnaryThreePartition threePartitionLanguage) :
    IsStronglyNPComplete encodeBinaryScheduling encodeUnaryScheduling schedulingDecisionLanguage :=
  ⟨schedulingDecisionLanguage_inNP_binary,
    isStronglyNPHard_schedulingDecision_of_threePartition h3P⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `schedulingDecisionLanguage`
under `(encodeThreeSAT, encodeUnaryScheduling)`. -/
theorem polyTimeManyOneReducible_threeSAT_scheduling :
    PolyTimeManyOneReducible encodeThreeSAT encodeUnaryScheduling
      threeSATLanguage schedulingDecisionLanguage :=
  polyTimeManyOneReducible_threeSAT_threePartition.trans
    polyTimeManyOneReducible_threePartition_scheduling

/-- Unconditional strong $\mathrm{NP}$-hardness of `schedulingDecisionLanguage` under the unary
encoding `encodeUnaryScheduling`. -/
theorem isStronglyNPHard_schedulingDecision :
    IsStronglyNPHard encodeUnaryScheduling schedulingDecisionLanguage :=
  isStronglyNPHard_schedulingDecision_of_threePartition isStronglyNPHard_threePartition

/-- Unconditional strong $\mathrm{NP}$-completeness of `schedulingDecisionLanguage` relative to
`(encodeBinaryScheduling, encodeUnaryScheduling)`. -/
theorem schedulingDecisionLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryScheduling encodeUnaryScheduling schedulingDecisionLanguage :=
  schedulingDecisionLanguage_isStronglyNPComplete_of_threePartition
    isStronglyNPHard_threePartition

/-- Unconditional $\mathrm{NP}$-completeness of `schedulingDecisionLanguage` under the unary
encoding `encodeUnaryScheduling`. -/
theorem schedulingDecisionLanguage_isNPComplete_unary :
    IsNPComplete encodeUnaryScheduling schedulingDecisionLanguage :=
  schedulingDecisionLanguage_isStronglyNPComplete.isNPComplete_unary
    computableInPolyTime_unaryToBinary_scheduling

/-- Unconditional $\mathrm{NP}$-completeness of `schedulingDecisionLanguage` under the binary
encoding `encodeBinaryScheduling`. -/
theorem schedulingDecisionLanguage_isNPComplete_binary :
    IsNPComplete encodeBinaryScheduling schedulingDecisionLanguage :=
  schedulingDecisionLanguage_isStronglyNPComplete.isNPComplete_binary
    computableInPolyTime_unaryToBinary_scheduling
    polyTimeManyOneReducible_threeSAT_scheduling

end Papers.arxiv_2608_12087
