module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.HornClosure
public import Papers.arxiv_2609_13317.WitnessProfiles
import Mathlib.Data.Set.Card

/-!
# Global Completeness of the Fifteen-Property Catalogue and Consistency Summaries

This module formalizes Section 10.4 and Section 11 of `arXiv:2609.13317v1`:
- **Strict kernel-evaluated Horn closure**: `fastFoldRules`, `fastStepMask`, and `fastClosureMask`,
  proved extensionally equal to `hornStepMask` and `hornClosureMask` across all `Nat` inputs.
- **Maximal consistent and minimal inconsistent summaries (`mcs1`--`mcs6`, `mis01`--`mis17`)**:
  the six inclusion-maximal consistent sets (identifying `mcs1`--`mcs6` with
  `W37, W23, W25, W26, W21, W35`), the proof that `mcs4` (`(\mathbb{Q}, <)`) has no finite model,
  and the seventeen inclusion-minimal inconsistent sets.
- **Kernel-checked global coverage across all $2^{15} = 32{,}768$ subsets**: every 15-bit mask
  either reaches $\bot$ (`HornInconsistent`) and contains at least one of the 17 minimal
  inconsistent sets, or avoids $\bot$, is contained in at least one of the 6 maximal consistent
  sets, and has every unprovable property refuted by one of the 37 certified witness profiles
  `W01`--`W37`.
- **Completeness of the catalogue (`catalogue_complete`)** and **irredundant axiom bases
  (`irredundantAxiomBasis_iff_mem_misList`, `minCard_irredundantAxiomBasis_eq_two`)**.

## Main declarations

- `listMask`, `hornRulesLit`, `fastFoldRules`, `fastStepMask`, `fastClosureMask`,
  `fastClosureMask_eq`.
- `wProfileList`, `wCritNegList`, `mcs1`--`mcs6`, `mcsList`, `mis01`--`mis17`, `misList`,
  `minCardMisList`.
- `isConsistent_iff_exists_mcs`, `isConsistent_iff_forall_not_mis`,
  `maximalConsistent_iff_mem_mcsList`, `minimalInconsistent_iff_mem_misList`,
  `not_exists_finite_model_mcs4`.
- `catalogue_complete`, `IrredundantAxiomBasis`, `irredundantAxiomBasis_iff_mem_misList`,
  `minCard_irredundantAxiomBasis_eq_two`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`:
  `catalogue_complete`, `mcs1`--`mcs6`, `mis01`--`mis17`, `not_exists_finite_model_mcs4`,
  `irredundantAxiomBasis_iff_mem_misList`, `minCard_irredundantAxiomBasis_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel RelProperty

universe u

/-! ### List masks and strict kernel evaluator for the 38-rule Horn closure -/

private lemma testBit_shiftLeft_one (i j : Nat) :
    (1 <<< i).testBit j = (i == j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hij : i ≤ j
  · have hsub : (1 : Nat).testBit (j - i) = (j - i == 0) := by
      rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
      · simp [h0]
      · have hlt : 1 < 2 ^ (j - i) := Nat.one_lt_two_pow (Nat.ne_of_gt hpos)
        simp [Nat.testBit_lt_two_pow hlt, Nat.ne_of_gt hpos]
    simp only [hij, decide_true, Bool.true_and, hsub]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : j - i ≠ 0 := by omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h ↦ hij (le_of_eq h)
    simp [hij, hne]

/-- Encode a finite list `L : List RelProperty` as a 15-bit natural number mask. -/
def listMask (L : List RelProperty) : Nat :=
  L.foldl (fun acc p ↦ acc ||| (1 <<< p.bitIdx)) 0

private lemma foldl_listMask_spec (L : List RelProperty) (init : Nat) (hinit : init < 2 ^ 15) :
    (L.foldl (fun acc p ↦ acc ||| (1 <<< p.bitIdx)) init) < 2 ^ 15 ∧
      ∀ k, (L.foldl (fun acc p ↦ acc ||| (1 <<< p.bitIdx)) init).testBit k =
        (init.testBit k || decide (∃ p ∈ L, p.bitIdx = k)) := by
  induction L generalizing init with
  | nil => exact ⟨hinit, fun k ↦ by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hstep : (init ||| (1 <<< p.bitIdx)) < 2 ^ 15 :=
      Nat.or_lt_two_pow hinit (by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) p.bitIdx_lt)
    obtain ⟨hlt, hbit⟩ := ih (init ||| (1 <<< p.bitIdx)) hstep
    refine ⟨hlt, fun k ↦ ?_⟩
    rw [hbit k, Nat.testBit_or, testBit_shiftLeft_one]
    by_cases hpk : p.bitIdx = k
    · subst hpk; simp
    · have hbeq : (p.bitIdx == k) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hpk (beq_iff_eq.mp h)
      simp [hpk, hbeq]

/-- Bit `p.bitIdx` of `listMask L` is `true` if and only if `p ∈ L`. -/
@[simp]
theorem testBit_listMask_iff (L : List RelProperty) (p : RelProperty) :
    (listMask L).testBit p.bitIdx = true ↔ p ∈ L := by
  have h := (foldl_listMask_spec L 0 (by decide)).2 p.bitIdx
  rw [listMask, h]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq,
    RelProperty.bitIdx_injective.eq_iff, exists_eq_right]

/-- Every list mask satisfies `listMask L < 32768`. -/
theorem listMask_lt (L : List RelProperty) : listMask L < 32768 :=
  (foldl_listMask_spec L 0 (by decide)).1

/-- Literal `(premiseMask, conclusionMask)` table equal to `hornRules` for kernel reduction. -/
def hornRulesLit : List (Nat × Nat) :=
  [ (1, 516)
  , (8, 8192)
  , (32, 18)
  , (128, 2)
  , (1024, 2049)
  , (2048, 16384)
  , (4096, 25088)
  , (16393, 4096)
  , (257, 1024)
  , (2049, 1024)
  , (4097, 72)
  , (16385, 8192)
  , (18, 32)
  , (66, 32)
  , (76, 1)
  , (16652, 2048)
  , (324, 8192)
  , (16452, 8192)
  , (388, 8)
  , (16516, 8192)
  , (24, 64)
  , (72, 4096)
  , (2056, 256)
  , (4104, 64)
  , (272, 64)
  , (4112, 64)
  , (288, 64)
  , (2112, 256)
  , (8576, 8)
  , (4352, 64)
  , (6144, 320)
  , (3, 65536)
  , (4098, 32768)
  , (196, 65536)
  , (40, 32768)
  , (8384, 32768)
  , (640, 32768)
  , (32768, 29690)
  ]

private lemma hornRulesLit_eq : hornRulesLit = hornRules := by decide

/-- Tail-recursive rule folder that forces evaluation of each intermediate mask in the kernel. -/
def fastFoldRules : List (Nat × Nat) → Nat → Nat
  | [], s => s
  | (prem, conseq) :: rs, s =>
    let s' := if (s &&& prem) == prem then s ||| conseq else s
    match s' with
    | 0 => fastFoldRules rs 0
    | k + 1 => fastFoldRules rs (k + 1)

private lemma fastFoldRules_eq_foldl (rs : List (Nat × Nat)) (s : Nat) :
    fastFoldRules rs s = rs.foldl (fun acc r ↦ fireRule r.1 r.2 acc) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨prem, conseq⟩
    simp only [fastFoldRules, List.foldl_cons, fireRule_def]
    cases (if (s &&& prem) == prem then s ||| conseq else s) with
    | zero => exact ih 0
    | succ k => exact ih (k + 1)

/-- Strict single-pass Horn consequence operator over `hornRulesLit`. -/
def fastStepMask (s : Nat) : Nat :=
  fastFoldRules hornRulesLit s

/-- Extensional equality between `fastStepMask` and `hornStepMask`. -/
theorem fastStepMask_eq (s : Nat) : fastStepMask s = hornStepMask s := by
  rw [fastStepMask, fastFoldRules_eq_foldl, hornRulesLit_eq, hornStepMask_def]

/-- Strict bounded fixed-point iteration of `fastStepMask`. -/
def fastClosureLoop : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    let s' := fastStepMask s
    match s' with
    | 0 => if (0 : Nat) == s then 0 else fastClosureLoop fuel 0
    | k + 1 => if k + 1 == s then k + 1 else fastClosureLoop fuel (k + 1)

private lemma fastClosureLoop_eq (fuel s : Nat) :
    fastClosureLoop fuel s = hornClosureLoop fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold fastClosureLoop
    rw [hornClosureLoop_succ]
    dsimp only
    rw [fastStepMask_eq]
    rcases hstep : hornStepMask s with _ | k
    · dsimp only
      by_cases hs : (0 : Nat) = s
      · subst hs; simp
      · have hbeq : ((0 : Nat) == s) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hs (beq_iff_eq.mp h)
        simp [hbeq, ih 0]
    · dsimp only
      by_cases hs : k + 1 = s
      · subst hs; simp
      · have hbeq : (k + 1 == s) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hs (beq_iff_eq.mp h)
        simp [hbeq, ih (k + 1)]

/-- Fast strict 17-bit Horn closure mask equal to `hornClosureMask` on all inputs. -/
def fastClosureMask (m : Nat) : Nat :=
  fastClosureLoop 17 m

/-- Definitional bridge: `fastClosureMask m = hornClosureMask m` for every `m : Nat`. -/
theorem fastClosureMask_eq (m : Nat) : fastClosureMask m = hornClosureMask m :=
  fastClosureLoop_eq 17 m

/-! ### The 37 witness lists and critical negative lists -/

/-- Explicit property list for meet-irreducible profile `W_{k+1}` (`k : Fin 37`). -/
def wProfileList (k : Fin 37) : List RelProperty :=
  match k.1 with
  | 0  => [.p2, .p3, .p5, .p6, .p8]
  | 1  => [.p2, .p5, .p6, .p7, .p8, .p9]
  | 2  => [.p1, .p3, .p5, .p7, .p10]
  | 3  => [.p2, .p3, .p5, .p6, .p7, .p10]
  | 4  => [.p2, .p3, .p5, .p6, .p8, .p14]
  | 5  => [.p2, .p3, .p4, .p8, .p9, .p14]
  | 6  => [.p1, .p3, .p4, .p10, .p14]
  | 7  => [.p1, .p3, .p5, .p7, .p10, .p14]
  | 8  => [.p2, .p3, .p4, .p9, .p10, .p14]
  | 9  => [.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p14]
  | 10 => [.p2, .p5, .p6, .p7, .p8, .p15]
  | 11 => [.p2, .p5, .p6, .p7, .p8, .p9, .p12, .p15]
  | 12 => [.p2, .p3, .p5, .p6, .p10, .p12, .p15]
  | 13 => [.p2, .p3, .p9, .p10, .p12, .p15]
  | 14 => [.p2, .p5, .p6, .p7, .p9, .p10, .p12, .p15]
  | 15 => [.p2, .p3, .p4, .p8, .p14, .p15]
  | 16 => [.p2, .p3, .p5, .p6, .p8, .p14, .p15]
  | 17 => [.p2, .p3, .p4, .p10, .p14, .p15]
  | 18 => [.p2, .p3, .p5, .p6, .p7, .p10, .p14, .p15]
  | 19 => [.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p14, .p15]
  | 20 => [.p2, .p3, .p5, .p6, .p8, .p12, .p14, .p15]
  | 21 => [.p2, .p3, .p5, .p6, .p7, .p9, .p12, .p14, .p15]
  | 22 => [.p2, .p3, .p4, .p8, .p9, .p12, .p14, .p15]
  | 23 => [.p2, .p3, .p5, .p6, .p10, .p12, .p14, .p15]
  | 24 => [.p2, .p3, .p4, .p9, .p10, .p12, .p14, .p15]
  | 25 => [.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p12, .p14, .p15]
  | 26 => [.p1, .p3, .p5, .p10, .p11, .p12, .p14, .p15]
  | 27 => [.p1, .p3, .p9, .p10, .p11, .p12, .p14, .p15]
  | 28 => [.p1, .p3, .p5, .p7, .p9, .p10, .p11, .p12, .p14, .p15]
  | 29 => [.p3, .p10, .p13, .p14, .p15]
  | 30 => [.p1, .p3, .p4, .p5, .p7, .p10, .p13, .p14, .p15]
  | 31 => [.p3, .p5, .p7, .p9, .p10, .p13, .p14, .p15]
  | 32 => [.p2, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p13, .p14, .p15]
  | 33 => [.p3, .p5, .p7, .p9, .p10, .p12, .p13, .p14, .p15]
  | 34 => [.p2, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p12, .p13, .p14, .p15]
  | 35 => [.p1, .p3, .p4, .p7, .p9, .p10, .p11, .p12, .p13, .p14, .p15]
  | _  => [.p1, .p3, .p4, .p5, .p7, .p9, .p10, .p11, .p12, .p13, .p14, .p15]

/-- Explicit critical negative property list for profile `W_{k+1}` (`k : Fin 37`). -/
def wCritNegList (k : Fin 37) : List RelProperty :=
  match k.1 with
  | 0  => [.p14]
  | 1  => [.p15]
  | 2  => [.p14]
  | 3  => [.p14]
  | 4  => [.p15]
  | 5  => [.p12, .p15]
  | 6  => [.p7, .p13, .p15]
  | 7  => [.p15]
  | 8  => [.p12, .p15]
  | 9  => [.p15]
  | 10 => [.p9]
  | 11 => [.p4, .p10, .p13, .p14]
  | 12 => [.p14]
  | 13 => [.p14]
  | 14 => [.p14]
  | 15 => [.p9, .p12]
  | 16 => [.p12]
  | 17 => [.p9, .p12]
  | 18 => [.p9]
  | 19 => [.p12]
  | 20 => [.p1, .p4, .p7, .p9, .p10, .p11, .p13]
  | 21 => [.p10]
  | 22 => [.p1, .p5, .p6, .p7, .p10, .p11, .p13]
  | 23 => [.p7, .p9]
  | 24 => [.p1, .p5, .p6, .p7, .p8, .p11, .p13]
  | 25 => [.p1, .p4, .p8, .p11, .p13]
  | 26 => [.p7, .p9]
  | 27 => [.p7]
  | 28 => [.p4, .p13]
  | 29 => [.p7]
  | 30 => [.p9, .p11, .p12]
  | 31 => [.p12]
  | 32 => [.p12]
  | 33 => [.p1, .p4, .p11]
  | 34 => [.p1, .p3, .p11]
  | 35 => [.p5]
  | _  => [.p2, .p6, .p8]

private def propListToSet : List RelProperty → Set RelProperty
  | [] => ∅
  | [a] => {a}
  | a :: b :: L => insert a (propListToSet (b :: L))

private lemma mem_propListToSet_iff (L : List RelProperty) (p : RelProperty) :
    p ∈ propListToSet L ↔ p ∈ L := by
  match L with
  | [] => simp [propListToSet]
  | [a] => simp [propListToSet]
  | a :: b :: L =>
    simp only [propListToSet, Set.mem_insert_iff, List.mem_cons]
    have ih := mem_propListToSet_iff (b :: L) p
    simp only [List.mem_cons] at ih
    rw [ih]

private lemma wProfile_eq_propListToSet (k : Fin 37) :
    wProfile k = propListToSet (wProfileList k) := by
  rcases k with ⟨k, hk⟩
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma wCritNeg_eq_propListToSet (k : Fin 37) :
    wCritNeg k = propListToSet (wCritNegList k) := by
  rcases k with ⟨k, hk⟩
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma mem_wProfile_iff_mem_wProfileList (k : Fin 37) (p : RelProperty) :
    p ∈ wProfile k ↔ p ∈ wProfileList k := by
  rw [wProfile_eq_propListToSet, mem_propListToSet_iff]

private lemma mem_wCritNeg_iff_mem_wCritNegList (k : Fin 37) (p : RelProperty) :
    p ∈ wCritNeg k ↔ p ∈ wCritNegList k := by
  rw [wCritNeg_eq_propListToSet, mem_propListToSet_iff]

/-! ### The six maximal consistent sets (M1--M6) and seventeen minimal inconsistent sets -/

/-- Maximal consistent set `M1` (`= wProfile37`, witnessed by one reflexive point). -/
abbrev mcs1 : Set RelProperty := wProfile37

/-- Definitional expansion of `mcs1`. -/
lemma mcs1_def : mcs1 = wProfile37 := rfl

/-- Membership characterization for `mcs1`. -/
lemma mem_mcs1_iff {p : RelProperty} :
    p ∈ mcs1 ↔
      p = .p1 ∨ p = .p3 ∨ p = .p4 ∨ p = .p5 ∨ p = .p7 ∨ p = .p9 ∨ p = .p10 ∨ p = .p11 ∨
        p = .p12 ∨ p = .p13 ∨ p = .p14 ∨ p = .p15 :=
  mem_wProfile37_iff

/-- Maximal consistent set `M2` (`= wProfile23`, witnessed by two symmetric irreflexive points). -/
abbrev mcs2 : Set RelProperty := wProfile23

/-- Definitional expansion of `mcs2`. -/
lemma mcs2_def : mcs2 = wProfile23 := rfl

/-- Membership characterization for `mcs2`. -/
lemma mem_mcs2_iff {p : RelProperty} :
    p ∈ mcs2 ↔
      p = .p2 ∨ p = .p3 ∨ p = .p4 ∨ p = .p8 ∨ p = .p9 ∨ p = .p12 ∨ p = .p14 ∨ p = .p15 :=
  mem_wProfile23_iff

/-- Maximal consistent set `M3` (`= wProfile25`, witnessed by the complete irreflexive relation on
three points). -/
abbrev mcs3 : Set RelProperty := wProfile25

/-- Definitional expansion of `mcs3`. -/
lemma mcs3_def : mcs3 = wProfile25 := rfl

/-- Membership characterization for `mcs3`. -/
lemma mem_mcs3_iff {p : RelProperty} :
    p ∈ mcs3 ↔
      p = .p2 ∨ p = .p3 ∨ p = .p4 ∨ p = .p9 ∨ p = .p10 ∨ p = .p12 ∨ p = .p14 ∨ p = .p15 :=
  mem_wProfile25_iff

/-- Maximal consistent set `M4` (`= wProfile26`, witnessed by $(\mathbb{Q}, <)$). -/
abbrev mcs4 : Set RelProperty := wProfile26

/-- Definitional expansion of `mcs4`. -/
lemma mcs4_def : mcs4 = wProfile26 := rfl

/-- Membership characterization for `mcs4`. -/
lemma mem_mcs4_iff {p : RelProperty} :
    p ∈ mcs4 ↔
      p = .p2 ∨ p = .p3 ∨ p = .p5 ∨ p = .p6 ∨ p = .p7 ∨ p = .p9 ∨ p = .p10 ∨ p = .p12 ∨
        p = .p14 ∨ p = .p15 :=
  mem_wProfile26_iff

/-- Maximal consistent set `M5` (`= wProfile21`, witnessed by a directed three-cycle). -/
abbrev mcs5 : Set RelProperty := wProfile21

/-- Definitional expansion of `mcs5`. -/
lemma mcs5_def : mcs5 = wProfile21 := rfl

/-- Membership characterization for `mcs5`. -/
lemma mem_mcs5_iff {p : RelProperty} :
    p ∈ mcs5 ↔
      p = .p2 ∨ p = .p3 ∨ p = .p5 ∨ p = .p6 ∨ p = .p8 ∨ p = .p12 ∨ p = .p14 ∨ p = .p15 :=
  mem_wProfile21_iff

/-- Maximal consistent set `M6` (`= wProfile35`, witnessed by the empty relation on one point). -/
abbrev mcs6 : Set RelProperty := wProfile35

/-- Definitional expansion of `mcs6`. -/
lemma mcs6_def : mcs6 = wProfile35 := rfl

/-- Membership characterization for `mcs6`. -/
lemma mem_mcs6_iff {p : RelProperty} :
    p ∈ mcs6 ↔
      p = .p2 ∨ p = .p4 ∨ p = .p5 ∨ p = .p6 ∨ p = .p7 ∨ p = .p8 ∨ p = .p9 ∨ p = .p10 ∨
        p = .p12 ∨ p = .p13 ∨ p = .p14 ∨ p = .p15 :=
  mem_wProfile35_iff

/-- Ordered list of all six maximal consistent sets `M1`--`M6`. -/
def mcsList : List (Set RelProperty) :=
  [mcs1, mcs2, mcs3, mcs4, mcs5, mcs6]

/-- Definitional expansion of `mcsList`. -/
lemma mcsList_def : mcsList = [mcs1, mcs2, mcs3, mcs4, mcs5, mcs6] := rfl

/-- Membership characterization for `mcsList`. -/
lemma mem_mcsList_iff {M : Set RelProperty} :
    M ∈ mcsList ↔ M = mcs1 ∨ M = mcs2 ∨ M = mcs3 ∨ M = mcs4 ∨ M = mcs5 ∨ M = mcs6 := by
  simp [mcsList]

/-- Minimal inconsistent set 1: $\{\mathbf{P1}, \mathbf{P2}\}$. -/
abbrev mis01 : Set RelProperty := {.p1, .p2}

/-- Minimal inconsistent set 2: $\{\mathbf{P1}, \mathbf{P6}\}$. -/
abbrev mis02 : Set RelProperty := {.p1, .p6}

/-- Minimal inconsistent set 3: $\{\mathbf{P1}, \mathbf{P8}\}$. -/
abbrev mis03 : Set RelProperty := {.p1, .p8}

/-- Minimal inconsistent set 4: $\{\mathbf{P2}, \mathbf{P3}, \mathbf{P4}, \mathbf{P5}\}$. -/
abbrev mis04 : Set RelProperty := {.p2, .p3, .p4, .p5}

/-- Minimal inconsistent set 5: $\{\mathbf{P2}, \mathbf{P3}, \mathbf{P4}, \mathbf{P7}\}$. -/
abbrev mis05 : Set RelProperty := {.p2, .p3, .p4, .p7}

/-- Minimal inconsistent set 6: $\{\mathbf{P2}, \mathbf{P3}, \mathbf{P13}\}$. -/
abbrev mis06 : Set RelProperty := {.p2, .p3, .p13}

/-- Minimal inconsistent set 7: $\{\mathbf{P2}, \mathbf{P11}\}$. -/
abbrev mis07 : Set RelProperty := {.p2, .p11}

/-- Minimal inconsistent set 8: $\{\mathbf{P3}, \mathbf{P4}, \mathbf{P5}, \mathbf{P8}\}$. -/
abbrev mis08 : Set RelProperty := {.p3, .p4, .p5, .p8}

/-- Minimal inconsistent set 9: $\{\mathbf{P3}, \mathbf{P4}, \mathbf{P6}\}$. -/
abbrev mis09 : Set RelProperty := {.p3, .p4, .p6}

/-- Minimal inconsistent set 10: $\{\mathbf{P3}, \mathbf{P5}, \mathbf{P8}, \mathbf{P9}\}$. -/
abbrev mis10 : Set RelProperty := {.p3, .p5, .p8, .p9}

/-- Minimal inconsistent set 11: $\{\mathbf{P3}, \mathbf{P6}, \mathbf{P8}, \mathbf{P9}\}$. -/
abbrev mis11 : Set RelProperty := {.p3, .p6, .p8, .p9}

/-- Minimal inconsistent set 12: $\{\mathbf{P3}, \mathbf{P6}, \mathbf{P13}\}$. -/
abbrev mis12 : Set RelProperty := {.p3, .p6, .p13}

/-- Minimal inconsistent set 13: $\{\mathbf{P3}, \mathbf{P7}, \mathbf{P8}\}$. -/
abbrev mis13 : Set RelProperty := {.p3, .p7, .p8}

/-- Minimal inconsistent set 14: $\{\mathbf{P3}, \mathbf{P8}, \mathbf{P10}\}$. -/
abbrev mis14 : Set RelProperty := {.p3, .p8, .p10}

/-- Minimal inconsistent set 15: $\{\mathbf{P3}, \mathbf{P8}, \mathbf{P13}\}$. -/
abbrev mis15 : Set RelProperty := {.p3, .p8, .p13}

/-- Minimal inconsistent set 16: $\{\mathbf{P6}, \mathbf{P11}\}$. -/
abbrev mis16 : Set RelProperty := {.p6, .p11}

/-- Minimal inconsistent set 17: $\{\mathbf{P8}, \mathbf{P11}\}$. -/
abbrev mis17 : Set RelProperty := {.p8, .p11}

/-- Ordered list of all seventeen minimal inconsistent sets. -/
def misList : List (Set RelProperty) :=
  [ mis01, mis02, mis03, mis04, mis05, mis06, mis07, mis08, mis09,
    mis10, mis11, mis12, mis13, mis14, mis15, mis16, mis17 ]

/-- The six minimal inconsistent sets of minimum cardinality two (`cor:axiom-bases`). -/
def minCardMisList : List (Set RelProperty) :=
  [mis01, mis02, mis03, mis07, mis16, mis17]

/-- Property lists corresponding to `mcs1`--`mcs6`. -/
def mcsLists : List (List RelProperty) :=
  [ wProfileList 36, wProfileList 22, wProfileList 24,
    wProfileList 25, wProfileList 20, wProfileList 34 ]

/-- Property lists corresponding to `mis01`--`mis17`. -/
def misLists : List (List RelProperty) :=
  [ [.p1, .p2]
  , [.p1, .p6]
  , [.p1, .p8]
  , [.p2, .p3, .p4, .p5]
  , [.p2, .p3, .p4, .p7]
  , [.p2, .p3, .p13]
  , [.p2, .p11]
  , [.p3, .p4, .p5, .p8]
  , [.p3, .p4, .p6]
  , [.p3, .p5, .p8, .p9]
  , [.p3, .p6, .p8, .p9]
  , [.p3, .p6, .p13]
  , [.p3, .p7, .p8]
  , [.p3, .p8, .p10]
  , [.p3, .p8, .p13]
  , [.p6, .p11]
  , [.p8, .p11]
  ]

private lemma mcsList_eq_map :
    mcsList = mcsLists.map (fun L ↦ {p : RelProperty | p ∈ L}) := by
  simp only [mcsList, mcsLists, List.map_cons, List.map_nil]
  refine congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg (fun x ↦ [x]) ?_))))) <;>
  · ext p; cases p <;> decide

private lemma misList_eq_map :
    misList = misLists.map (fun L ↦ {p : RelProperty | p ∈ L}) := by
  simp only [misList, misLists, List.map_cons, List.map_nil]
  refine congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
    (congrArg₂ (· :: ·) ?_ (congrArg (fun x ↦ [x]) ?_)))))))))))))))) <;>
  · ext p; simp

/-! ### Kernel-checked global coverage over all $2^{15} = 32{,}768$ property masks -/

/-- Literal `(wProfileMask, wCritNegMask)` table for all 37 certified witness profiles. -/
def witnessMaskPairs : List (Nat × Nat) :=
  [ (182, 8192), (498, 16384), (597, 8192), (630, 8192), (8374, 16384)
  , (8590, 18432), (8717, 20544), (8789, 16384), (8974, 18432), (9078, 16384)
  , (16626, 256), (18930, 12808), (18998, 8192), (19206, 8192), (19314, 8192)
  , (24718, 2304), (24758, 2048), (25102, 2304), (25206, 256), (25462, 2048)
  , (26806, 5961), (26998, 512), (27022, 5745), (27190, 320), (27406, 5361)
  , (27510, 5257), (28181, 320), (28421, 64), (28501, 4104), (29188, 64)
  , (29277, 3328), (29524, 2048), (29690, 2048), (31572, 1033), (31738, 1029)
  , (32589, 16), (32605, 162)
  ]

private lemma witnessMaskPairs_eq :
    witnessMaskPairs =
      (List.finRange 37).map fun k ↦ (listMask (wProfileList k), listMask (wCritNegList k)) := by
  decide

/-- Literal 15-bit masks for the six maximal consistent sets `M1`--`M6`. -/
def mcsMasks : List Nat :=
  [32605, 27022, 27406, 27510, 26806, 31738]

private lemma mcsMasks_eq : mcsMasks = mcsLists.map listMask := by
  decide

/-- Literal 15-bit masks for the seventeen minimal inconsistent sets `MIS01`--`MIS17`. -/
def misMasks : List Nat :=
  [3, 33, 129, 30, 78, 4102, 1026, 156, 44, 404, 420, 4132, 196, 644, 4228, 1056, 1152]

private lemma misMasks_eq : misMasks = misLists.map listMask := by
  decide

/-- Bitwise union of `wCritNeg` masks over all certified witness profiles `W_k` containing
`cPos` (with forced intermediate `Nat` reduction for fast kernel checking). -/
def coverCritNegMask (cPos : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (w, neg) :: rest, acc =>
    let acc' := if (cPos &&& w) == cPos then acc ||| neg else acc
    match acc' with
    | 0 => coverCritNegMask cPos rest 0
    | k + 1 => coverCritNegMask cPos rest (k + 1)

private lemma testBit_coverCritNegMask_iff (cPos : Nat) (pairs : List (Nat × Nat))
    (init k : Nat) :
    (coverCritNegMask cPos pairs init).testBit k = true ↔
      init.testBit k = true ∨ ∃ p ∈ pairs, (cPos &&& p.1) == cPos ∧ p.2.testBit k = true := by
  induction pairs generalizing init with
  | nil => simp [coverCritNegMask]
  | cons p ps ih =>
    rcases p with ⟨w, neg⟩
    simp only [coverCritNegMask, List.mem_cons, exists_eq_or_imp]
    split_ifs with hsub
    · have hor : (init ||| neg).testBit k = true ↔
          init.testBit k = true ∨ neg.testBit k = true := by
        rw [Nat.testBit_or, Bool.or_eq_true]
      rcases hval : init ||| neg with _ | n <;>
      · dsimp only
        rw [ih, ← hval, hor]
        tauto
    · rcases hval : init with _ | n <;>
      · dsimp only
        rw [ih, ← hval]
        simp [hsub]

/-- Global Boolean predicate verified by kernel reduction on every 15-bit mask `m < 32768`:
1. `c.testBit 16` agrees with containing at least one of the 17 minimal inconsistent sets.
2. `!c.testBit 16` agrees with being contained in at least one of the 6 maximal consistent sets.
3. Whenever `!c.testBit 16`, `(cPos ||| coverCritNegMask cPos witnessMaskPairs 0) == 32767`, so
   every property absent from `cPos` is refuted by a certified witness profile containing `cPos`. -/
def globalMaskValid (m : Nat) : Bool :=
  let c := fastClosureMask m
  let bot := c.testBit 16
  let hasMis := misMasks.any fun b ↦ (m &&& b) == b
  let hasMcs := mcsMasks.any fun u ↦ (m &&& u) == m
  let cPos := c &&& 32767
  let witnessOk :=
    if bot then true
    else (cPos ||| coverCritNegMask cPos witnessMaskPairs 0) == 32767
  (bot == hasMis) && ((!bot) == hasMcs) && witnessOk

private theorem globalMaskValid_o0 :
    checkPow2Masks 12 0 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o1 :
    checkPow2Masks 12 4096 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o2 :
    checkPow2Masks 12 8192 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o3 :
    checkPow2Masks 12 12288 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o4 :
    checkPow2Masks 12 16384 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o5 :
    checkPow2Masks 12 20480 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o6 :
    checkPow2Masks 12 24576 globalMaskValid = true := by
  decide

private theorem globalMaskValid_o7 :
    checkPow2Masks 12 28672 globalMaskValid = true := by
  decide

private theorem globalMaskValid_all :
    checkPow2Masks 15 0 globalMaskValid = true := by
  have h13_0 : checkPow2Masks 13 0 globalMaskValid = true := by
    rw [checkPow2Masks_succ, globalMaskValid_o0, show 0 + 1 <<< 12 = 4096 by decide,
      globalMaskValid_o1, Bool.and_self]
  have h13_1 : checkPow2Masks 13 8192 globalMaskValid = true := by
    rw [checkPow2Masks_succ, globalMaskValid_o2, show 8192 + 1 <<< 12 = 12288 by decide,
      globalMaskValid_o3, Bool.and_self]
  have h13_2 : checkPow2Masks 13 16384 globalMaskValid = true := by
    rw [checkPow2Masks_succ, globalMaskValid_o4, show 16384 + 1 <<< 12 = 20480 by decide,
      globalMaskValid_o5, Bool.and_self]
  have h13_3 : checkPow2Masks 13 24576 globalMaskValid = true := by
    rw [checkPow2Masks_succ, globalMaskValid_o6, show 24576 + 1 <<< 12 = 28672 by decide,
      globalMaskValid_o7, Bool.and_self]
  have h14_0 : checkPow2Masks 14 0 globalMaskValid = true := by
    rw [checkPow2Masks_succ, h13_0, show 0 + 1 <<< 13 = 8192 by decide, h13_1, Bool.and_self]
  have h14_1 : checkPow2Masks 14 16384 globalMaskValid = true := by
    rw [checkPow2Masks_succ, h13_2, show 16384 + 1 <<< 13 = 24576 by decide, h13_3, Bool.and_self]
  rw [checkPow2Masks_succ, h14_0, show 0 + 1 <<< 14 = 16384 by decide, h14_1, Bool.and_self]

private lemma globalMaskValid_of_lt {m : Nat} (hm : m < 32768) :
    globalMaskValid m = true :=
  checkPow2Masks_spec 15 0 globalMaskValid globalMaskValid_all m (Nat.zero_le m) hm

private lemma subset_of_and_eq_left {Γ : Set RelProperty} {L : List RelProperty}
    (h : ((theoryMask Γ &&& listMask L) == theoryMask Γ) = true) :
    ∀ p ∈ Γ, p ∈ L := by
  intro p hp
  have heq : theoryMask Γ &&& listMask L = theoryMask Γ := beq_iff_eq.mp h
  have hbit : (theoryMask Γ).testBit p.bitIdx = true := testBit_theoryMask_iff.mpr hp
  have hand : (theoryMask Γ &&& listMask L).testBit p.bitIdx = true := by rw [heq, hbit]
  rw [Nat.testBit_and, hbit, Bool.true_and] at hand
  exact (testBit_listMask_iff L p).mp hand

private lemma subset_of_and_eq_right {Γ : Set RelProperty} {L : List RelProperty}
    (h : ((theoryMask Γ &&& listMask L) == listMask L) = true) :
    ∀ p ∈ L, p ∈ Γ := by
  intro p hp
  have heq : theoryMask Γ &&& listMask L = listMask L := beq_iff_eq.mp h
  have hbit : (listMask L).testBit p.bitIdx = true := (testBit_listMask_iff L p).mpr hp
  have hand : (theoryMask Γ &&& listMask L).testBit p.bitIdx = true := by rw [heq, hbit]
  rw [Nat.testBit_and, hbit, Bool.and_true] at hand
  exact testBit_theoryMask_iff.mp hand

private lemma testBit_32767_of_lt {i : Nat} (hi : i < 15) :
    (32767 : Nat).testBit i = true := by
  rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

private lemma testBit_closedPos_iff (Γ : Set RelProperty) (p : RelProperty) :
    ((fastClosureMask (theoryMask Γ) &&& 32767).testBit p.bitIdx = true) ↔
      p ∈ HornClosure Γ := by
  rw [fastClosureMask_eq, Nat.testBit_and, mem_hornClosure_iff_testBit,
    testBit_32767_of_lt p.bitIdx_lt, Bool.and_true]

private lemma subset_wProfile_of_and_eq {Γ : Set RelProperty} {k : Fin 37}
    (h : (((fastClosureMask (theoryMask Γ) &&& 32767) &&& listMask (wProfileList k)) ==
      (fastClosureMask (theoryMask Γ) &&& 32767)) = true) :
    Γ ⊆ wProfile k := by
  intro p hp
  rw [mem_wProfile_iff_mem_wProfileList, ← testBit_listMask_iff]
  have hcl : p ∈ HornClosure Γ := HornProvable.ax hp
  have hbit : (fastClosureMask (theoryMask Γ) &&& 32767).testBit p.bitIdx = true :=
    (testBit_closedPos_iff Γ p).mpr hcl
  have heq := beq_iff_eq.mp h
  have hand :
      ((fastClosureMask (theoryMask Γ) &&& 32767) &&& listMask (wProfileList k)).testBit
        p.bitIdx = true := by rw [heq, hbit]
  rw [Nat.testBit_and, hbit, Bool.true_and] at hand
  exact hand

private lemma testBit16_false_of_not_hornInconsistent {Γ : Set RelProperty}
    (hbot : ¬ HornInconsistent Γ) :
    (fastClosureMask (theoryMask Γ)).testBit 16 = false := by
  rw [fastClosureMask_eq]
  exact Bool.eq_false_iff.mpr fun h ↦ hbot ((hornInconsistent_iff_testBit Γ).mpr h)

private lemma exists_witness_of_not_mem_hornClosure {Γ : Set RelProperty} {p : RelProperty}
    (hbot : ¬ HornInconsistent Γ) (hp : p ∉ HornClosure Γ) :
    ∃ k : Fin 37, Γ ⊆ wProfile k ∧ p ∈ wCritNeg k := by
  have hg := globalMaskValid_of_lt (theoryMask_lt Γ)
  dsimp only [globalMaskValid] at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  have hwit :
      (if (fastClosureMask (theoryMask Γ)).testBit 16 = true then true
      else ((fastClosureMask (theoryMask Γ) &&& 32767) |||
        coverCritNegMask (fastClosureMask (theoryMask Γ) &&& 32767)
          witnessMaskPairs 0) == 32767) = true := hg.2
  rw [testBit16_false_of_not_hornInconsistent hbot] at hwit
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hwit
  have hcov :
      ((fastClosureMask (theoryMask Γ) &&& 32767) |||
        coverCritNegMask (fastClosureMask (theoryMask Γ) &&& 32767)
          witnessMaskPairs 0).testBit p.bitIdx = true := by
    rw [hwit]
    exact testBit_32767_of_lt p.bitIdx_lt
  rw [Nat.testBit_or] at hcov
  have hpos0 : (fastClosureMask (theoryMask Γ) &&& 32767).testBit p.bitIdx = false :=
    Bool.eq_false_iff.mpr fun h ↦ hp ((testBit_closedPos_iff Γ p).mp h)
  rw [hpos0, Bool.false_or, testBit_coverCritNegMask_iff] at hcov
  rcases hcov with hzero | ⟨q, hqmem, hsub, hneg⟩
  · simp at hzero
  · rw [witnessMaskPairs_eq, List.mem_map] at hqmem
    rcases hqmem with ⟨k, _, rfl⟩
    refine ⟨k, subset_wProfile_of_and_eq hsub, ?_⟩
    rw [mem_wCritNeg_iff_mem_wCritNegList, ← testBit_listMask_iff]
    exact hneg

/-! ### Consistency, MCS/MIS classification, and `catalogue_complete` (`thm:catalogue-complete`) -/

private lemma isConsistent_mcs_mem : ∀ M ∈ mcsList, IsConsistent.{u} M := by
  intro M hM
  simp only [mcsList, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile37.{u}
    exact isConsistent_of_satisfiesTheory R hR
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile23.{u}
    exact isConsistent_of_satisfiesTheory R hR
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile25.{u}
    exact isConsistent_of_satisfiesTheory R hR
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile26.{u}
    exact isConsistent_of_satisfiesTheory R hR
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile21.{u}
    exact isConsistent_of_satisfiesTheory R hR
  · obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile35.{u}
    exact isConsistent_of_satisfiesTheory R hR

private lemma hornInconsistent_misLists :
    (misLists.all fun L ↦ (fastClosureMask (listMask L)).testBit 16) = true := by
  decide

/-- Equality of 15-bit masks for extensionally equal property sets and lists. -/
theorem theoryMask_eq_listMask {Γ : Set RelProperty} {L : List RelProperty}
    (hiff : ∀ p, p ∈ Γ ↔ p ∈ L) : theoryMask Γ = listMask L := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · obtain ⟨p, rfl⟩ : ∃ p : RelProperty, p.bitIdx = k := by
      rcases (by omega :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨.p1, rfl⟩
      · exact ⟨.p2, rfl⟩
      · exact ⟨.p3, rfl⟩
      · exact ⟨.p4, rfl⟩
      · exact ⟨.p5, rfl⟩
      · exact ⟨.p6, rfl⟩
      · exact ⟨.p7, rfl⟩
      · exact ⟨.p8, rfl⟩
      · exact ⟨.p9, rfl⟩
      · exact ⟨.p10, rfl⟩
      · exact ⟨.p11, rfl⟩
      · exact ⟨.p12, rfl⟩
      · exact ⟨.p13, rfl⟩
      · exact ⟨.p14, rfl⟩
      · exact ⟨.p15, rfl⟩
    apply Bool.eq_iff_iff.mpr
    rw [testBit_theoryMask_iff, testBit_listMask_iff]
    exact hiff p
  · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (theoryMask_lt Γ) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (listMask_lt L) hpow)]

private lemma not_isConsistent_mis_mem : ∀ B ∈ misList, ¬ IsConsistent.{u} B := by
  rw [misList_eq_map]
  intro B hB
  rcases List.mem_map.mp hB with ⟨L, hL, rfl⟩
  have hall := List.all_eq_true.mp hornInconsistent_misLists L hL
  have hmask : theoryMask {p : RelProperty | p ∈ L} = listMask L :=
    theoryMask_eq_listMask fun _ ↦ Iff.rfl
  have hbot : HornInconsistent {p : RelProperty | p ∈ L} := by
    rw [hornInconsistent_iff_testBit, ← fastClosureMask_eq, hmask]
    exact hall
  exact not_isConsistent_of_hornInconsistent hbot

/-- Semantic consistency is equivalent to not reaching $\bot$ in the Horn closure. -/
theorem isConsistent_iff_not_hornInconsistent (Γ : Set RelProperty) :
    IsConsistent.{u} Γ ↔ ¬ HornInconsistent Γ := by
  refine ⟨fun hcon hbot ↦ not_isConsistent_of_hornInconsistent hbot hcon, fun hnotbot ↦ ?_⟩
  have hex : ∃ p : RelProperty, p ∉ HornClosure Γ := by
    by_cases h1 : RelProperty.p1 ∈ HornClosure Γ
    · exact ⟨.p2, fun h2 ↦ hnotbot (.bot_p1_p2 h1 h2)⟩
    · exact ⟨.p1, h1⟩
  rcases hex with ⟨p, hp⟩
  obtain ⟨k, hsub, _⟩ := exists_witness_of_not_mem_hornClosure hnotbot hp
  obtain ⟨D, _, R, hR, _⟩ := exists_model_wProfile.{u} k
  exact isConsistent_of_satisfiesTheory R (fun q hq ↦ hR q (hsub hq))

/-- A property set `Γ` is consistent if and only if it is contained in at least one of `M1`--`M6`
(`thm:catalogue-complete`(iii)). -/
theorem isConsistent_iff_exists_mcs (Γ : Set RelProperty) :
    IsConsistent.{u} Γ ↔ ∃ M ∈ mcsList, Γ ⊆ M := by
  refine ⟨fun hcon ↦ ?_, fun ⟨M, hM, hsub⟩ ↦ (isConsistent_mcs_mem.{u} M hM).mono_subset hsub⟩
  have hnotbot : ¬ HornInconsistent Γ := (isConsistent_iff_not_hornInconsistent.{u} Γ).mp hcon
  have hg := globalMaskValid_of_lt (theoryMask_lt Γ)
  dsimp only [globalMaskValid] at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  have hmcs :
      ((!(fastClosureMask (theoryMask Γ)).testBit 16) ==
        mcsMasks.any fun v ↦ (theoryMask Γ &&& v) == theoryMask Γ) = true := hg.1.2
  rw [testBit16_false_of_not_hornInconsistent hnotbot, Bool.not_false] at hmcs
  have hany : (mcsMasks.any fun v ↦ (theoryMask Γ &&& v) == theoryMask Γ) = true :=
    (beq_iff_eq.mp hmcs).symm
  rw [mcsMasks_eq, List.any_map] at hany
  rcases List.any_eq_true.mp hany with ⟨L, hL, hsub⟩
  rw [mcsList_eq_map]
  exact ⟨{p | p ∈ L}, List.mem_map.mpr ⟨L, hL, rfl⟩, subset_of_and_eq_left hsub⟩

/-- A property set `Γ` is consistent if and only if it contains none of the seventeen minimal
inconsistent sets (`thm:catalogue-complete`(iii)). -/
theorem isConsistent_iff_forall_not_mis (Γ : Set RelProperty) :
    IsConsistent.{u} Γ ↔ ∀ B ∈ misList, ¬ (B ⊆ Γ) := by
  refine ⟨fun hcon B hB hsub ↦ not_isConsistent_mis_mem.{u} B hB (hcon.mono_subset hsub),
    fun hno ↦ ?_⟩
  rw [isConsistent_iff_not_hornInconsistent.{u}]
  intro hbot
  have hg := globalMaskValid_of_lt (theoryMask_lt Γ)
  dsimp only [globalMaskValid] at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  have hmis :
      ((fastClosureMask (theoryMask Γ)).testBit 16 ==
        misMasks.any fun b ↦ (theoryMask Γ &&& b) == b) = true := hg.1.1
  have hbit16 : (fastClosureMask (theoryMask Γ)).testBit 16 = true := by
    rw [fastClosureMask_eq]
    exact (hornInconsistent_iff_testBit Γ).mp hbot
  rw [hbit16] at hmis
  have hany : (misMasks.any fun b ↦ (theoryMask Γ &&& b) == b) = true :=
    (beq_iff_eq.mp hmis).symm
  rw [misMasks_eq, List.any_map] at hany
  rcases List.any_eq_true.mp hany with ⟨L, hL, hsub⟩
  rw [misList_eq_map] at hno
  exact hno {p | p ∈ L} (List.mem_map.mpr ⟨L, hL, rfl⟩) (subset_of_and_eq_right hsub)

/-- Completeness of the fifteen-property catalogue:
for any `Γ : Set RelProperty` and `p : RelProperty` on non-empty domains in universe `u`:
1. If `HornInconsistent Γ`, then `¬ IsConsistent.{u} Γ`.
2. Otherwise, `Entails.{u} Γ p ↔ p ∈ HornClosure Γ`.
3. `IsConsistent.{u} Γ ↔ (∃ M ∈ mcsList, Γ ⊆ M)`, equivalently `∀ B ∈ misList, ¬ (B ⊆ Γ)`. -/
theorem catalogue_complete (Γ : Set RelProperty) (p : RelProperty) :
    (HornInconsistent Γ → ¬ IsConsistent.{u} Γ) ∧
    (¬ HornInconsistent Γ → (Entails.{u} Γ p ↔ p ∈ HornClosure Γ)) ∧
    (IsConsistent.{u} Γ ↔ ∃ M ∈ mcsList, Γ ⊆ M) ∧
    (IsConsistent.{u} Γ ↔ ∀ B ∈ misList, ¬ (B ⊆ Γ)) := by
  refine ⟨not_isConsistent_of_hornInconsistent, fun hnotbot ↦ ?_,
    isConsistent_iff_exists_mcs.{u} Γ, isConsistent_iff_forall_not_mis.{u} Γ⟩
  refine ⟨fun hent ↦ ?_, entails_of_mem_hornClosure⟩
  by_contra hp
  obtain ⟨k, hsub, hpneg⟩ := exists_witness_of_not_mem_hornClosure hnotbot hp
  obtain ⟨D, _, R, hR, hneg⟩ := exists_model_wProfile.{u} k
  exact hneg p hpneg (hent D R fun q hq ↦ hR q (hsub hq))

/-! ### Inclusion-maximality of M1--M6 and inclusion-minimality of MIS01--MIS17 -/

private lemma mcsLists_antichain :
    (mcsLists.all fun A ↦ mcsLists.all fun B ↦
      if A.all (fun p ↦ B.contains p) then A == B else true) = true := by
  decide

private lemma misLists_antichain :
    (misLists.all fun A ↦ misLists.all fun B ↦
      if A.all (fun p ↦ B.contains p) then A == B else true) = true := by
  decide

private lemma eq_of_list_sub_antichain {LL : List (List RelProperty)}
    (hanti : (LL.all fun A ↦ LL.all fun B ↦
      if A.all (fun p ↦ B.contains p) then A == B else true) = true)
    {A B : List RelProperty} (hA : A ∈ LL) (hB : B ∈ LL)
    (hsub : {p : RelProperty | p ∈ A} ⊆ {p : RelProperty | p ∈ B}) :
    ({p : RelProperty | p ∈ A} : Set RelProperty) = {p : RelProperty | p ∈ B} := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hanti A hA) B hB
  have hsubBool : A.all (fun p ↦ B.contains p) = true := by
    rw [List.all_eq_true]
    intro p hp
    exact List.contains_iff_mem.mpr (hsub hp)
  rw [hsubBool] at h1
  simp only [↓reduceIte, beq_iff_eq] at h1
  subst h1
  rfl

/-- `M1`--`M6` are precisely the inclusion-maximal consistent subsets of `RelProperty`. -/
theorem maximalConsistent_iff_mem_mcsList (M : Set RelProperty) :
    (IsConsistent.{u} M ∧ ∀ Γ : Set RelProperty, IsConsistent.{u} Γ → M ⊆ Γ → Γ = M) ↔
      M ∈ mcsList := by
  refine ⟨fun ⟨hcon, hmax⟩ ↦ ?_, fun hM ↦ ⟨isConsistent_mcs_mem.{u} M hM, fun Γ hΓ hsub ↦ ?_⟩⟩
  · obtain ⟨M', hM', hsub⟩ := (isConsistent_iff_exists_mcs.{u} M).mp hcon
    exact (hmax M' (isConsistent_mcs_mem.{u} M' hM') hsub).symm ▸ hM'
  · obtain ⟨M', hM', hsub'⟩ := (isConsistent_iff_exists_mcs.{u} Γ).mp hΓ
    rw [mcsList_eq_map] at hM hM'
    rcases List.mem_map.mp hM with ⟨A, hA, rfl⟩
    rcases List.mem_map.mp hM' with ⟨B, hB, rfl⟩
    have heq := eq_of_list_sub_antichain mcsLists_antichain hA hB (fun x hx ↦ hsub' (hsub hx))
    exact Set.Subset.antisymm (heq ▸ hsub') hsub

/-- `MIS01`--`MIS17` are precisely the inclusion-minimal inconsistent subsets of `RelProperty`. -/
theorem minimalInconsistent_iff_mem_misList (B : Set RelProperty) :
    (¬ IsConsistent.{u} B ∧ ∀ Γ : Set RelProperty, ¬ IsConsistent.{u} Γ → Γ ⊆ B → Γ = B) ↔
      B ∈ misList := by
  refine ⟨fun ⟨hinc, hmin⟩ ↦ ?_, fun hB ↦ ⟨not_isConsistent_mis_mem.{u} B hB, fun Γ hΓ hsub ↦ ?_⟩⟩
  · by_contra hnot
    have hcon : IsConsistent.{u} B := by
      rw [isConsistent_iff_forall_not_mis.{u}]
      intro B' hB' hsub
      exact hnot (hmin B' (not_isConsistent_mis_mem.{u} B' hB') hsub ▸ hB')
    exact hinc hcon
  · have hnotcon : ¬ (∀ C ∈ misList, ¬ (C ⊆ Γ)) :=
      fun h ↦ hΓ ((isConsistent_iff_forall_not_mis.{u} Γ).mpr h)
    push Not at hnotcon
    rcases hnotcon with ⟨B', hB', hsub'⟩
    rw [misList_eq_map] at hB hB'
    rcases List.mem_map.mp hB' with ⟨A, hA, rfl⟩
    rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩
    have heq := eq_of_list_sub_antichain misLists_antichain hA hC (fun x hx ↦ hsub (hsub' hx))
    exact Set.Subset.antisymm hsub (heq.symm ▸ hsub')

/-- As noted in Section 11.1 (`(\mathbb{Q}, <)`), `mcs4` has no finite non-empty model. -/
theorem not_exists_finite_model_mcs4 :
    ¬ ∃ (D : Type u) (_ : Finite D) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R mcs4 := by
  rintro ⟨D, _, _, R, hR⟩
  have h2 : R.IsIrrefl := hR .p2 (by simp)
  have h3 : IsSerial R := hR .p3 (by simp)
  have h7 : R.IsTrans := hR .p7 (by simp)
  exact not_isIrrefl_and_isSerial_and_isTrans_of_finite R ⟨h2, h3, h7⟩

/-! ### Corollary 11.1 (`cor:axiom-bases`): Irredundant axiom bases for the full theory -/

/-- A subset `B : Set RelProperty` is an *irredundant axiom basis* for `E = Set.univ` when `B`
entails all fifteen properties while removing any member `p ∈ B` destroys universal entailment. -/
def IrredundantAxiomBasis (B : Set RelProperty) : Prop :=
  (∀ q : RelProperty, Entails.{u} B q) ∧ ∀ p ∈ B, ¬ ∀ q : RelProperty, Entails.{u} (B \ {p}) q

private lemma forall_entails_iff_not_isConsistent (Γ : Set RelProperty) :
    (∀ q : RelProperty, Entails.{u} Γ q) ↔ ¬ IsConsistent.{u} Γ := by
  refine ⟨fun hall ⟨D, hne, R, hR⟩ ↦ ?_, fun hinc q D hne R hR ↦ ?_⟩
  · exact absurd ⟨hall .p1 D R hR, hall .p2 D R hR⟩ (not_isRefl_and_isIrrefl R)
  · exact absurd ⟨D, hne, R, hR⟩ hinc

/-- Corollary 11.1: the irredundant axiom bases for the full
fifteen-property theory are precisely the seventeen minimal inconsistent sets. -/
theorem irredundantAxiomBasis_iff_mem_misList (B : Set RelProperty) :
    IrredundantAxiomBasis.{u} B ↔ B ∈ misList := by
  rw [← minimalInconsistent_iff_mem_misList.{u}]
  simp only [IrredundantAxiomBasis, forall_entails_iff_not_isConsistent.{u}]
  refine and_congr Iff.rfl ⟨fun hirr Γ hΓ hsub ↦ ?_, fun hmin p hp hinc ↦ ?_⟩
  · by_contra hne
    obtain ⟨p, hpB, hpΓ⟩ : ∃ p, p ∈ B ∧ p ∉ Γ := by
      by_contra h
      push Not at h
      exact hne (Set.Subset.antisymm hsub h)
    have hsub' : Γ ⊆ B \ {p} := fun x hx ↦ ⟨hsub hx, fun hxp ↦ hpΓ (hxp ▸ hx)⟩
    exact hirr p hpB (fun hcon ↦ hΓ (hcon.mono_subset hsub'))
  · have heq := hmin (B \ {p}) hinc Set.sdiff_subset
    rw [← heq] at hp
    exact hp.2 rfl

private lemma minCard_misLists_check :
    (misLists.all fun L ↦ 2 ≤ L.length) &&
      (misLists.filter (fun L ↦ L.length == 2) ==
        [ [.p1, .p2], [.p1, .p6], [.p1, .p8], [.p2, .p11], [.p6, .p11], [.p8, .p11] ]) &&
      misLists.all (fun L ↦ decide L.Nodup) = true := by
  decide

private lemma natCard_set_of_mem_list {L : List RelProperty} (hnodup : L.Nodup) :
    Nat.card {p : RelProperty | p ∈ L} = L.length := by
  classical
  have heq : ({p : RelProperty | p ∈ L} : Set RelProperty) = (L.toFinset : Set RelProperty) := by
    ext p; simp
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

/-- Corollary 11.1: every irredundant axiom basis has at least two
elements, and those of minimum cardinality two are precisely the six bases
`{.p1, .p2}`, `{.p1, .p6}`, `{.p1, .p8}`, `{.p2, .p11}`, `{.p6, .p11}`, `{.p8, .p11}`. -/
theorem minCard_irredundantAxiomBasis_eq_two :
    (∀ B : Set RelProperty, IrredundantAxiomBasis.{u} B → 2 ≤ Nat.card B) ∧
    (∀ B : Set RelProperty,
      (IrredundantAxiomBasis.{u} B ∧ Nat.card B = 2) ↔ B ∈ minCardMisList) := by
  have hchk := minCard_misLists_check
  rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hfilt⟩, hnodup⟩
  have hlenAll := List.all_eq_true.mp hlen
  have hnodupAll := List.all_eq_true.mp hnodup
  have hcard : ∀ B ∈ misList, 2 ≤ Nat.card B := by
    rw [misList_eq_map]
    intro B hB
    rcases List.mem_map.mp hB with ⟨L, hL, rfl⟩
    rw [natCard_set_of_mem_list (of_decide_eq_true (hnodupAll L hL))]
    exact of_decide_eq_true (hlenAll L hL)
  refine ⟨fun B hB ↦ hcard B ((irredundantAxiomBasis_iff_mem_misList.{u} B).mp hB), fun B ↦ ?_⟩
  rw [irredundantAxiomBasis_iff_mem_misList.{u}]
  have hfiltEq :
      misLists.filter (fun L ↦ L.length == 2) =
        [ [.p1, .p2], [.p1, .p6], [.p1, .p8], [.p2, .p11], [.p6, .p11], [.p8, .p11] ] :=
    beq_iff_eq.mp hfilt
  have hminMap :
      minCardMisList =
        (misLists.filter (fun L ↦ L.length == 2)).map (fun L ↦ {p : RelProperty | p ∈ L}) := by
    rw [hfiltEq]
    simp only [minCardMisList, List.map_cons, List.map_nil]
    refine congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_
      (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg (fun x ↦ [x]) ?_))))) <;>
    · ext p; simp
  rw [misList_eq_map, hminMap]
  refine ⟨fun ⟨hB, hB2⟩ ↦ ?_, fun hB ↦ ?_⟩
  · rcases List.mem_map.mp hB with ⟨L, hL, rfl⟩
    rw [natCard_set_of_mem_list (of_decide_eq_true (hnodupAll L hL))] at hB2
    exact List.mem_map.mpr ⟨L, List.mem_filter.mpr ⟨hL, beq_iff_eq.mpr hB2⟩, rfl⟩
  · rcases List.mem_map.mp hB with ⟨L, hL, rfl⟩
    rcases List.mem_filter.mp hL with ⟨hLmis, hL2⟩
    refine ⟨List.mem_map.mpr ⟨L, hLmis, rfl⟩, ?_⟩
    rw [natCard_set_of_mem_list (of_decide_eq_true (hnodupAll L hLmis))]
    exact beq_iff_eq.mp hL2

end Papers.arxiv_2609_13317
