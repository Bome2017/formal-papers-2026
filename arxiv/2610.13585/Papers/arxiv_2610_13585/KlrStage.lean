module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.PaperEncoding

import TauCeti.Computability.Primrec.List

/-!
# Stage Construction and Local Tree Invariants (`arXiv:2610.13585v1`, Section 4)

Defines the single-stage iterative betting construction (Phases F, R, and C) from Section 4 of
Tomislav Petrović, *"How far is Kolmogorov-Loveland randomness from Martin-Löf randomness?"*
(`arXiv:2610.13585v1`, `KLR=_EMLR.tex`, `L398-507`), provides
unwinding and definitional API lemmas, and proves primitive recursiveness / computability of all
stage leaf and branch transition operators.

## Main declarations

- `StageLeaf`, `BetEmit`, `StageExit`, `StageState`, `StageIterResult`.
- `stageEtaF`, `stageNuF`, `stageEtaR`, `stageNuR`, `stageThresh`, `stageHeight`, `stageWord`.
- `allBitAssignments`, `countZCompletions`, `condMeasZ`, `bitOfAssign`, `wordOfAssign`.
- `phaseFBranch`, `phaseRHighBranch`, `phaseCBranchEven`, `phaseCBranchF`.
- `phaseFOnLeaf`, `phaseROnLeaf`, `phaseCOnRLeaf`, `phaseCOnFLeaf`.
- `stageGridBound`, `stageMakeExits`, `stagePhaseF`, `stagePhaseR`, `stagePhaseC`,
  `stageStepWithWord`, `stageStep`, `stageRun`, `stageFMinus`, `stageRMinus`, `stageFPrime`,
  `stageFPlus`, `stageRPrime`, `stageRPlus`, `stageGrid`, `stageZ`, `stageFCirc`, `stageRCirc`,
  `stageExits`, `stageEmitsF`, `stageEmitsR`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section ListAndAssignHelpers

/-- Deciding equality on `ℚ × ℚ` is computable. -/
lemma computable_ratEqBool : Computable (fun p : ℚ × ℚ ↦ decide (p.1 = p.2)) := by
  have heqN := Primrec.eq.decide.to_comp.comp
    (computable_rat_num.comp Computable.fst) (computable_rat_num.comp Computable.snd)
  have heqD := Primrec.eq.decide.to_comp.comp
    (computable_rat_den.comp Computable.fst) (computable_rat_den.comp Computable.snd)
  refine (Primrec.and.to_comp.comp heqN heqD).of_eq fun ⟨a, b⟩ ↦ ?_
  rw [Bool.and_eq_decide, decide_eq_decide]
  exact ⟨fun ⟨h1, h2⟩ ↦ Rat.ext (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2),
    fun h ↦ ⟨decide_eq_true (congr_arg Rat.num h), decide_eq_true (congr_arg Rat.den h)⟩⟩

/-- Parametric `List.foldl` preserves computability. -/
lemma computable_list_foldl_param {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {e : α → σ} {op : α → σ → β → σ}
    (hf : Computable f) (he : Computable e)
    (hop : Computable (fun q : α × σ × β ↦ op q.1 q.2.1 q.2.2)) :
    Computable (fun a ↦ (f a).foldl (op a) (e a)) := by
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hop.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (he.comp Computable.fst)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (e a) (fun k ih ↦ Option.casesOn (f a)[k]? ih fun b ↦ op a ih b) k =
      ((f a).take k).foldl (op a) (e a) by simpa using this (f a).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (f a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

/-- Parametric `List.filter` is primitive recursive. -/
lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).filter (p a)) := by
  have hrel : PrimrecRel (fun (b : β) (a : α) ↦ p a b = true) :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  refine ((PrimrecRel.listFilter hrel).comp hf Primrec.id).of_eq fun a ↦ ?_
  exact List.filter_congr fun b _ ↦ by simp

/-- Parametric `List.flatMap` is computable. -/
lemma computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a ↦ (f a).flatMap (g a)) :=
  (Primrec.list_flatten.to_comp.comp (Computable.list_map hf hg)).of_eq fun _ ↦ rfl

/-- Parametric `List.any` is primitive recursive. -/
lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) := by
  have hop : Primrec₂ (fun (_ : α) (q : Bool × Bool) ↦ q.1 || q.2) :=
    Primrec₂.mk <| Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr (Primrec.list_map hf hp) (Primrec.const false) hop).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b bs ih => simp [List.any_cons, ih]

/-- Computing `stringAssign` is computable. -/
theorem computable_stringAssign : Computable stringAssign := by
  have hstep : Primrec₂ (fun (s : List Bool) (acc : ℕ × FiniteAssignment) ↦
      acc.2 ++ [(acc.1, s.getD acc.1 false)]) :=
    Primrec₂.mk <| Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.list_getD false).comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  have hrec := (Primrec.nat_rec (Primrec.const ([] : FiniteAssignment)) hstep).comp
    Primrec.id Primrec.list_length
  refine hrec.to_comp.of_eq fun s ↦ ?_
  dsimp only [id_eq]
  suffices h : ∀ k ≤ s.length,
      Nat.rec ([] : FiniteAssignment)
        (fun i acc ↦ acc ++ [(i, s.getD i false)]) k = (s.take k).mapIdx fun i b ↦ (i, b) by
    have h1 := h s.length le_rfl; rw [List.take_length] at h1; rw [h1]
    have hlen : (List.mapIdx (fun i b ↦ (i, b)) s).length = s.length := List.length_mapIdx
    refine List.ext_getElem (by rw [hlen, length_stringAssign]) fun i hi₁ hi₂ ↦ ?_
    have hi : i < s.length := by rwa [hlen] at hi₁
    have hpos_i : ((stringAssign s)[i]).1 = i := by
      have h' := congr_arg (fun l : List ℕ ↦ l[i]?) (assignPos_stringAssign s)
      rw [assignPos_def, List.getElem?_map, List.getElem?_eq_getElem hi₂,
        List.getElem?_range hi] at h'
      exact Option.some.inj h'
    have hpair : (stringAssign s)[i] = (i, (stringAssign s)[i].2) := Prod.ext hpos_i rfl
    have hval := (mem_stringAssign_iff.mp (hpair ▸ List.getElem_mem hi₂)).2
    rw [List.getElem_mapIdx]; exact Prod.ext (by simp [hpos_i]) (by simp [hval])
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < s.length := hk
    dsimp only
    rw [ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hlt, List.mapIdx_append,
      List.length_take, Nat.min_eq_left hlt.le, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- Boolean membership test for position `p` in `assignPos fa`. -/
def hasPos (fa : FiniteAssignment) (p : ℕ) : Bool := fa.any (fun pb ↦ decide (pb.1 = p))
lemma hasPos_def (fa : FiniteAssignment) (p : ℕ) :
    hasPos fa p = fa.any (fun pb ↦ decide (pb.1 = p)) := by rfl
@[simp, grind =] lemma hasPos_eq_true_iff {fa : FiniteAssignment} {p : ℕ} :
    hasPos fa p = true ↔ p ∈ assignPos fa := by simp [hasPos, assignPos_def]
@[simp, grind =] lemma hasPos_eq_false_iff {fa : FiniteAssignment} {p : ℕ} :
    hasPos fa p = false ↔ p ∉ assignPos fa := by rw [← Bool.not_eq_true, hasPos_eq_true_iff]

/-- Computing `hasPos` is primitive recursive. -/
theorem primrec₂_hasPos : Primrec₂ hasPos := Primrec₂.mk <| (primrec_list_any Primrec.fst
  (Primrec₂.mk <| Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.fst))).of_eq fun _ ↦ rfl

/-- Boolean check for finite-assignment equivalence `AssignEquiv a b`. -/
def assignEquivBool (a b : FiniteAssignment) : Bool :=
  assignRefinesBool a b && assignRefinesBool b a
lemma assignEquivBool_def (a b : FiniteAssignment) :
    assignEquivBool a b = (assignRefinesBool a b && assignRefinesBool b a) := by rfl
@[simp, grind =] lemma assignEquivBool_eq_true_iff {a b : FiniteAssignment} :
    assignEquivBool a b = true ↔ AssignEquiv a b := by
  simp only [assignEquivBool, Bool.and_eq_true, assignRefinesBool_eq_true_iff, assignEquiv_def]

/-- Computing `assignEquivBool` is primitive recursive. -/
theorem primrec₂_assignEquivBool : Primrec₂ assignEquivBool := Primrec₂.mk <| Primrec.and.comp
  primrec₂_assignRefinesBool (primrec₂_assignRefinesBool.comp Primrec.snd Primrec.fst)

/-- Extracts the bit assigned to position `p` by `fa` (defaulting to `false`). -/
def bitOfAssign (fa : FiniteAssignment) (p : ℕ) : Bool :=
  ((fa.find? (fun pb ↦ decide (pb.1 = p))).map Prod.snd).getD false

/-- Reconstructs the length-`g` binary string corresponding to a complete assignment on `[0, g)`. -/
def wordOfAssign (g : ℕ) (fa : FiniteAssignment) : List Bool :=
  (List.range g).map (bitOfAssign fa)
lemma wordOfAssign_def (g : ℕ) (fa : FiniteAssignment) :
    wordOfAssign g fa = (List.range g).map (bitOfAssign fa) := by rfl
@[simp, grind =] lemma length_wordOfAssign (g : ℕ) (fa : FiniteAssignment) :
    (wordOfAssign g fa).length = g := by simp [wordOfAssign]

/-- Computing `wordOfAssign` is primitive recursive. -/
theorem primrec₂_wordOfAssign : Primrec₂ wordOfAssign := by
  have hp : Primrec₂ (fun (q : (ℕ × FiniteAssignment) × ℕ) (pb : ℕ × Bool) ↦
      decide (pb.1 = q.2)) :=
    Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hfind := Primrec.list_find? (Primrec.snd.comp Primrec.fst) hp
  have hbit : Primrec₂ (fun (q : ℕ × FiniteAssignment) (p : ℕ) ↦ bitOfAssign q.2 p) :=
    Primrec₂.mk <| Primrec.option_getD.comp
      (Primrec.option_map hfind (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const false)
  exact Primrec₂.mk <| (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit).of_eq
    fun _ ↦ rfl

/-- If `fa` has duplicate-free positions covering `[0, g)` with all positions `< g`, then
`AssignEquiv fa (stringAssign (wordOfAssign g fa))`. -/
lemma assignEquiv_wordOfAssign {g : ℕ} {fa : FiniteAssignment}
    (hnodup : (assignPos fa).Nodup) (hbound : ∀ pb ∈ fa, pb.1 < g)
    (hcover : ∀ p < g, p ∈ assignPos fa) :
    AssignEquiv fa (stringAssign (wordOfAssign g fa)) := by
  have hself := isSelfConsistent_iff.mp (isSelfConsistent_of_nodup_assignPos hnodup)
  have hbit : ∀ p v, (p, v) ∈ fa → bitOfAssign fa p = v := by
    intro p v hpv
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun pb : ℕ × Bool ↦ decide (pb.1 = p))).mpr
        ⟨(p, v), hpv, decide_eq_true rfl⟩)
    have hq_snd := hself q (List.mem_of_find?_eq_some hq) (p, v) hpv
      (decide_eq_true_eq.mp (List.find?_some (p := fun pb : ℕ × Bool ↦ decide (pb.1 = p)) hq))
    simp [bitOfAssign, hq, hq_snd]
  rw [assignEquiv_iff]; rintro ⟨p, v⟩; rw [mem_stringAssign_iff]; constructor
  · intro hpv
    refine ⟨by simp [hbound (p, v) hpv], ?_⟩
    simp only [wordOfAssign, List.getElem_map, List.getElem_range]; exact hbit p v hpv
  · rintro ⟨hpg, hv⟩; rw [length_wordOfAssign] at hpg
    simp only [wordOfAssign, List.getElem_map, List.getElem_range] at hv
    obtain ⟨w, hpw⟩ := mem_assignPos_iff.mp (hcover p hpg)
    exact ((hbit p w hpw).symm.trans hv) ▸ hpw

/-- If `fa` refines `stringAssign c` and has duplicate-free positions `< g` with `c.length ≤ g`,
then `c` is a prefix of `wordOfAssign g fa`. -/
lemma isPrefix_wordOfAssign {g : ℕ} {fa : FiniteAssignment} {c : List Bool}
    (hnodup : (assignPos fa).Nodup) (href : AssignRefines fa (stringAssign c))
    (hcg : c.length ≤ g) : c <+: wordOfAssign g fa := by
  have hself := isSelfConsistent_iff.mp (isSelfConsistent_of_nodup_assignPos hnodup)
  rw [List.prefix_iff_getElem]; refine ⟨by simp [hcg], fun i hic ↦ ?_⟩
  have hic_mem := assignRefines_iff.mp href (i, c[i]) (mem_stringAssign_iff.mpr ⟨hic, rfl⟩)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun pb : ℕ × Bool ↦ decide (pb.1 = i))).mpr
      ⟨(i, c[i]), hic_mem, decide_eq_true rfl⟩)
  have hq_snd := hself q (List.mem_of_find?_eq_some hq) (i, c[i]) hic_mem
    (decide_eq_true_eq.mp (List.find?_some (p := fun pb : ℕ × Bool ↦ decide (pb.1 = i)) hq))
  simp [wordOfAssign, bitOfAssign, hq, hq_snd]

end ListAndAssignHelpers

section StageDefs

/-- A leaf in a stage strategy tree: `(relativeWord, fullAssignment, dotNuCapital)`. -/
abbrev StageLeaf := List Bool × FiniteAssignment × ℚ
/-- A single bet emitted during a stage iteration: `(relWord, scannedPos, dotNu0, dotNu1)`. -/
abbrev BetEmit := List Bool × ℕ × ℚ × ℚ
/-- A pair exiting a stage iteration: `(relWordF, relWordR, exitWordC', dotMuF, dotMuR)`. -/
abbrev StageExit := List Bool × List Bool × List Bool × ℚ × ℚ
/-- Current active leaf pair `(FMinus, RMinus)` of a stage before iteration `n`. -/
abbrev StageState := List StageLeaf × List StageLeaf
/-- Result of one stage iteration: `(nextFMinus, nextRMinus, emitsF, emitsR, exits)`. -/
abbrev StageIterResult :=
  List StageLeaf × List StageLeaf × List BetEmit × List BetEmit × List StageExit

/-- Even-splitting capital component `dotEta_F = capF / 2` (`L431`). -/
def stageEtaF (capF : ℚ) : ℚ := capF / 2
/-- Active capital component `dotNu_F = capF / 2` (`L431`). -/
def stageNuF (capF : ℚ) : ℚ := capF / 2
/-- Even-splitting capital component `dotEta_R = capR / 2` (`L432`). -/
def stageEtaR (capR : ℚ) : ℚ := capR / 2
/-- Active capital component `dotNu_R = capR / 2` (`L432`). -/
def stageNuR (capR : ℚ) : ℚ := capR / 2
/-- Stage target capital threshold `T = (3 / 2) * capR` (`L426`). -/
def stageThresh (capR : ℚ) : ℚ := (3 / 2 : ℚ) * capR
/-- Stage supermartingale threshold `H = 2 * T * 2^|s| / nuF` (`L440`). -/
def stageHeight (c : List Bool) (capF capR : ℚ) : ℚ :=
  2 * stageThresh capR * (2 : ℚ) ^ (stageAnchor c).length / stageNuF capF
/-- The `n`-th string enumerated into `M` for stage `(c, capF, capR)` (`L439-450`). -/
def stageWord (c : List Bool) (capF capR : ℚ) (n : ℕ) : List Bool :=
  stageMStr (stageAnchor c) (stageHeight c capF capR) n

lemma stageEtaF_def (capF : ℚ) : stageEtaF capF = capF / 2 := by rfl
lemma stageNuF_def (capF : ℚ) : stageNuF capF = capF / 2 := by rfl
lemma stageEtaR_def (capR : ℚ) : stageEtaR capR = capR / 2 := by rfl
lemma stageNuR_def (capR : ℚ) : stageNuR capR = capR / 2 := by rfl
lemma stageThresh_def (capR : ℚ) : stageThresh capR = (3 / 2 : ℚ) * capR := by rfl
lemma stageHeight_def (c : List Bool) (capF capR : ℚ) :
    stageHeight c capF capR =
      2 * stageThresh capR * (2 : ℚ) ^ (stageAnchor c).length / stageNuF capF := by rfl
lemma stageWord_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageWord c capF capR n = stageMStr (stageAnchor c) (stageHeight c capF capR) n := by rfl

/-- Computing `stageHeight` is computable. -/
theorem computable_stageHeight :
    Computable (fun p : List Bool × ℚ × ℚ ↦ stageHeight p.1 p.2.1 p.2.2) := by
  have hs : Computable (fun p : List Bool × ℚ × ℚ ↦ stageAnchor p.1) :=
    computable_stageAnchor.comp Computable.fst
  have hp2 : Computable (fun p : List Bool × ℚ × ℚ ↦ p.2) := Computable.snd
  have hpow := computable_rat_pow.comp (Computable.const (2 : ℚ))
    (Primrec.list_length.to_comp.comp hs)
  have hT := computable_rat_mul.comp (Computable.const (3 / 2 : ℚ)) (Computable.snd.comp hp2)
  have hnu := computable_rat_div.comp (Computable.fst.comp hp2) (Computable.const (2 : ℚ))
  exact (computable_rat_div.comp
    (computable_rat_mul.comp (computable_rat_mul.comp (Computable.const (2 : ℚ)) hT) hpow)
    hnu).of_eq fun _ ↦ rfl

/-- Computing `stageWord` is computable. -/
theorem computable_stageWord :
    Computable (fun p : (List Bool × ℚ × ℚ) × ℕ ↦ stageWord p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  (computable_stageMStr.comp
    (((computable_stageAnchor.comp (Computable.fst.comp Computable.fst)).pair
      (computable_stageHeight.comp Computable.fst)).pair Computable.snd)).of_eq fun _ ↦ rfl

/-- When `0 < capF` and `capF ≤ capR`, `(2 : ℚ) ^ |s| < stageHeight c capF capR`. -/
lemma two_pow_length_stageAnchor_lt_stageHeight (c : List Bool) {capF capR : ℚ}
    (hF : 0 < capF) (hFR : capF ≤ capR) :
    (2 : ℚ) ^ (stageAnchor c).length < stageHeight c capF capR := by
  rw [stageHeight, stageThresh, stageNuF]
  have hpow : (0 : ℚ) < (2 : ℚ) ^ (stageAnchor c).length := by positivity
  have hcalc : 2 * ((3 / 2 : ℚ) * capR) * (2 : ℚ) ^ (stageAnchor c).length / (capF / 2) =
      6 * (capR / capF) * (2 : ℚ) ^ (stageAnchor c).length := by field_simp [hF.ne']; ring
  rw [hcalc]; have hratio : (1 : ℚ) ≤ capR / capF := (one_le_div hF).mpr hFR; nlinarith

/-- List of all `2 ^ |rem|` bit assignments on the remaining positions `rem : List ℕ`. -/
def allBitAssignments (rem : List ℕ) : List FiniteAssignment :=
  rem.foldr (fun p acc ↦
    acc.map (fun suf ↦ (p, false) :: suf) ++ acc.map (fun suf ↦ (p, true) :: suf)) [[]]
@[simp] lemma allBitAssignments_nil : allBitAssignments [] = [[]] := by rfl
@[simp] lemma allBitAssignments_cons (p : ℕ) (rest : List ℕ) :
    allBitAssignments (p :: rest) =
      (allBitAssignments rest).map (fun suf ↦ (p, false) :: suf) ++
        (allBitAssignments rest).map (fun suf ↦ (p, true) :: suf) := by rfl

/-- Computing `allBitAssignments` is primitive recursive. -/
theorem primrec_allBitAssignments : Primrec allBitAssignments := by
  have hmapF : Primrec₂ (fun (q : List ℕ × (ℕ × List FiniteAssignment)) (suf : FiniteAssignment) ↦
      (q.2.1, false) :: suf) := Primrec₂.mk <| Primrec.list_cons.comp
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.const false)) Primrec.snd
  have hmapT : Primrec₂ (fun (q : List ℕ × (ℕ × List FiniteAssignment)) (suf : FiniteAssignment) ↦
      (q.2.1, true) :: suf) := Primrec₂.mk <| Primrec.list_cons.comp
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.const true)) Primrec.snd
  have hop : Primrec₂ (fun (_ : List ℕ) (q : ℕ × List FiniteAssignment) ↦
      q.2.map (fun suf ↦ (q.1, false) :: suf) ++ q.2.map (fun suf ↦ (q.1, true) :: suf)) :=
    Primrec₂.mk <| Primrec.list_append.comp (Primrec.list_map (Primrec.snd.comp Primrec.snd) hmapF)
      (Primrec.list_map (Primrec.snd.comp Primrec.snd) hmapT)
  exact (Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List FiniteAssignment)) hop).of_eq
    fun _ ↦ rfl

/-- Number of completions of `fa` along `rem` that refine at least one `z ∈ Z`. -/
def countZCompletions (Z : List FiniteAssignment) (fa : FiniteAssignment) (rem : List ℕ) : ℕ :=
  ((allBitAssignments rem).filter (fun suf ↦
    Z.any (fun z ↦ assignRefinesBool (fa ++ suf) z))).length
@[simp] lemma countZCompletions_nil (Z : List FiniteAssignment) (fa : FiniteAssignment) :
    countZCompletions Z fa [] = if Z.any (fun z ↦ assignRefinesBool fa z) then 1 else 0 := by
  simp only [countZCompletions, allBitAssignments_nil, List.filter_cons, List.append_nil,
    List.filter_nil]
  cases Z.any (fun z ↦ assignRefinesBool fa z) <;> rfl
lemma countZCompletions_cons (Z : List FiniteAssignment) (fa : FiniteAssignment)
    (p : ℕ) (rest : List ℕ) :
    countZCompletions Z fa (p :: rest) =
      countZCompletions Z (fa ++ [(p, false)]) rest +
        countZCompletions Z (fa ++ [(p, true)]) rest := by
  simp only [countZCompletions, allBitAssignments_cons, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  congr 1 <;> congr 1 <;> refine List.filter_congr fun suf _ ↦ ?_ <;> simp [List.append_assoc]

/-- Computing `countZCompletions` is primitive recursive. -/
theorem primrec_countZCompletions :
    Primrec (fun q : List FiniteAssignment × FiniteAssignment × List ℕ ↦
      countZCompletions q.1 q.2.1 q.2.2) := by
  let Q := List FiniteAssignment × FiniteAssignment × List ℕ
  have hall : Primrec (fun q : Q ↦ allBitAssignments q.2.2) :=
    primrec_allBitAssignments.comp (Primrec.snd.comp Primrec.snd)
  have hpred : Primrec₂ (fun (q : Q) (suf : FiniteAssignment) ↦
      q.1.any (fun z ↦ assignRefinesBool (q.2.1 ++ suf) z)) :=
    Primrec₂.mk <| primrec_list_any (Primrec.fst.comp Primrec.fst)
      (Primrec₂.mk <| primrec₂_assignRefinesBool.comp
        (Primrec.list_append.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
  exact (Primrec.list_length.comp (primrec_list_filter hall hpred)).of_eq fun _ ↦ rfl

/-- Rational conditional measure `λ(Z̃ | fã)` on `[0, g)` (`L499`, `L544`). -/
def condMeasZ (Z : List FiniteAssignment) (fa : FiniteAssignment) (g : ℕ) : ℚ :=
  let rem := (List.range g).filter (fun p ↦ !hasPos fa p)
  (countZCompletions Z fa rem : ℚ) / (2 : ℚ) ^ rem.length
lemma condMeasZ_def (Z : List FiniteAssignment) (fa : FiniteAssignment) (g : ℕ) :
    condMeasZ Z fa g =
      let rem := (List.range g).filter (fun p ↦ !hasPos fa p)
      (countZCompletions Z fa rem : ℚ) / (2 : ℚ) ^ rem.length := by rfl

private def phaseFStep (dν : ℚ)
    (st : List Bool × FiniteAssignment × List StageLeaf × List BetEmit) (pv : ℕ × Bool) :
    List Bool × FiniteAssignment × List StageLeaf × List BetEmit :=
  (st.1 ++ [pv.2], st.2.1 ++ [pv],
    st.2.2.1 ++ [(st.1 ++ [!pv.2], st.2.1 ++ [(pv.1, !pv.2)], dν)],
    st.2.2.2 ++ [(st.1, pv.1, dν, dν)])

/-- Phase F branching along missing pairs `pairs : List (ℕ × Bool)` (`L460-467`). -/
def phaseFBranch (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pairs : List (ℕ × Bool)) : List StageLeaf × List StageLeaf × List BetEmit :=
  let res := pairs.foldl (phaseFStep dν) (u, fa, [], [])
  (res.2.2.1, [(res.1, res.2.1, dν)], res.2.2.2)

private lemma phaseFBranch_foldl_shift (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pr : List StageLeaf) (em : List BetEmit) (pairs : List (ℕ × Bool)) :
    let res := pairs.foldl (phaseFStep dν) (u, fa, pr, em)
    let res0 := pairs.foldl (phaseFStep dν) (u, fa, [], [])
    res = (res0.1, res0.2.1, pr ++ res0.2.2.1, em ++ res0.2.2.2) := by
  induction pairs generalizing u fa pr em with
  | nil => simp
  | cons pv rest ih =>
    simp only [List.foldl_cons, phaseFStep, List.nil_append]
    have h1 := ih (u ++ [pv.2]) (fa ++ [pv])
      (pr ++ [(u ++ [!pv.2], fa ++ [(pv.1, !pv.2)], dν)]) (em ++ [(u, pv.1, dν, dν)])
    have h2 := ih (u ++ [pv.2]) (fa ++ [pv])
      ([(u ++ [!pv.2], fa ++ [(pv.1, !pv.2)], dν)]) ([(u, pv.1, dν, dν)])
    dsimp only at h1 h2; rw [h1, h2]; simp [List.append_assoc]

@[simp] lemma phaseFBranch_nil (u : List Bool) (fa : FiniteAssignment) (dν : ℚ) :
    phaseFBranch u fa dν [] = ([], [(u, fa, dν)], []) := by rfl

@[simp] lemma phaseFBranch_cons (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (p : ℕ) (v : Bool) (rest : List (ℕ × Bool)) :
    phaseFBranch u fa dν ((p, v) :: rest) =
      let r := phaseFBranch (u ++ [v]) (fa ++ [(p, v)]) dν rest
      ((u ++ [!v], fa ++ [(p, !v)], dν) :: r.1, r.2.1, (u, p, dν, dν) :: r.2.2) := by
  unfold phaseFBranch
  simp only [List.foldl_cons, phaseFStep, List.nil_append]
  have h := phaseFBranch_foldl_shift (u ++ [v]) (fa ++ [(p, v)]) dν
    [(u ++ [!v], fa ++ [(p, !v)], dν)] [(u, p, dν, dν)] rest
  dsimp only at h ⊢; rw [h]; simp

private lemma primrec₂_phaseFStep :
    Primrec₂ (fun (dν : ℚ)
      (x : (List Bool × FiniteAssignment × List StageLeaf × List BetEmit) × (ℕ × Bool)) ↦
      phaseFStep dν x.1 x.2) := by
  let St := List Bool × FiniteAssignment × List StageLeaf × List BetEmit
  let Arg := ℚ × St × (ℕ × Bool)
  have hd : Primrec (fun y : Arg ↦ y.1) := Primrec.fst
  have hst : Primrec (fun y : Arg ↦ y.2.1) := Primrec.fst.comp Primrec.snd
  have hpv : Primrec (fun y : Arg ↦ y.2.2) := Primrec.snd.comp Primrec.snd
  have hu : Primrec (fun y : Arg ↦ y.2.1.1) := Primrec.fst.comp hst
  have hfa : Primrec (fun y : Arg ↦ y.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hst)
  have hpr : Primrec (fun y : Arg ↦ y.2.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hem : Primrec (fun y : Arg ↦ y.2.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hp : Primrec (fun y : Arg ↦ y.2.2.1) := Primrec.fst.comp hpv
  have hv : Primrec (fun y : Arg ↦ y.2.2.2) := Primrec.snd.comp hpv
  have hnv : Primrec (fun y : Arg ↦ !y.2.2.2) := Primrec.not.comp hv
  have h1 := Primrec.list_concat.comp hu hv
  have h2 := Primrec.list_concat.comp hfa hpv
  have h3 := Primrec.list_concat.comp hpr
    ((Primrec.list_concat.comp hu hnv).pair ((Primrec.list_concat.comp hfa (hp.pair hnv)).pair hd))
  have h4 := Primrec.list_concat.comp hem (hu.pair (hp.pair (hd.pair hd)))
  exact Primrec₂.mk <| (h1.pair (h2.pair (h3.pair h4))).of_eq fun _ ↦ rfl

/-- Computing `phaseFBranch` is primitive recursive. -/
theorem primrec_phaseFBranch :
    Primrec (fun q : StageLeaf × List (ℕ × Bool) ↦ phaseFBranch q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let St := List Bool × FiniteAssignment × List StageLeaf × List BetEmit
  let Arg := StageLeaf × List (ℕ × Bool)
  have hinit : Primrec (fun q : Arg ↦
      (q.1.1, q.1.2.1, ([] : List StageLeaf), ([] : List BetEmit))) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.const ([] : List StageLeaf)).pair (Primrec.const ([] : List BetEmit))))
  have hop : Primrec₂ (fun (q : Arg) (x : St × (ℕ × Bool)) ↦ phaseFStep q.1.2.2 x.1 x.2) :=
    Primrec₂.mk <| primrec₂_phaseFStep.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  have hfold := Primrec.list_foldl Primrec.snd hinit hop
  have hd : Primrec (fun q : Arg ↦ q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hfold))).pair
    ((Primrec.list_cons.comp
      ((Primrec.fst.comp hfold).pair ((Primrec.fst.comp (Primrec.snd.comp hfold)).pair hd))
      (Primrec.const ([] : List StageLeaf))).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold))))).of_eq fun _ ↦ rfl

/-- Phase R high-position branching along missing pairs `> encPos s` (`L470-473`). -/
def phaseRHighBranch (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pairs : List (ℕ × Bool)) : List StageLeaf × StageLeaf × List BetEmit :=
  let r := phaseFBranch u fa dν pairs
  (r.1, r.2.1.headD (u, fa, dν), r.2.2)

@[simp] lemma phaseRHighBranch_nil (u : List Bool) (fa : FiniteAssignment) (dν : ℚ) :
    phaseRHighBranch u fa dν [] = ([], (u, fa, dν), []) := by rfl

private lemma phaseFBranch_snd_nonempty (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pairs : List (ℕ × Bool)) : ∃ a, (phaseFBranch u fa dν pairs).2.1 = [a] := ⟨_, rfl⟩

@[simp] lemma phaseRHighBranch_cons (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (p : ℕ) (v : Bool) (rest : List (ℕ × Bool)) :
    phaseRHighBranch u fa dν ((p, v) :: rest) =
      let r := phaseRHighBranch (u ++ [v]) (fa ++ [(p, v)]) dν rest
      ((u ++ [!v], fa ++ [(p, !v)], dν) :: r.1, r.2.1, (u, p, dν, dν) :: r.2.2) := by
  simp only [phaseRHighBranch, phaseFBranch_cons]
  obtain ⟨a, ha⟩ := phaseFBranch_snd_nonempty (u ++ [v]) (fa ++ [(p, v)]) dν rest
  simp [ha]

/-- Computing `phaseRHighBranch` is primitive recursive. -/
theorem primrec_phaseRHighBranch :
    Primrec (fun q : StageLeaf × List (ℕ × Bool) ↦
      phaseRHighBranch q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hhead : Primrec (fun p : List StageLeaf × StageLeaf ↦ p.1.headD p.2) :=
    (Primrec.list_casesOn Primrec.fst Primrec.snd (Primrec.fst.comp Primrec.snd).to₂).of_eq
      fun ⟨l, d⟩ ↦ by cases l <;> rfl
  exact ((Primrec.fst.comp primrec_phaseFBranch).pair
    ((hhead.comp ((Primrec.fst.comp (Primrec.snd.comp primrec_phaseFBranch)).pair
      Primrec.fst)).pair
      (Primrec.snd.comp (Primrec.snd.comp primrec_phaseFBranch)))).of_eq fun _ ↦ rfl

private def listTailsWithHead (L : List ℕ) : List (ℕ × List ℕ) :=
  L.foldr (fun p acc ↦ (p, acc.map Prod.fst) :: acc) []
private lemma listTailsWithHead_nil : listTailsWithHead [] = [] := rfl
private lemma listTailsWithHead_map_fst (L : List ℕ) : (listTailsWithHead L).map Prod.fst = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change ((x, (listTailsWithHead xs).map Prod.fst) :: listTailsWithHead xs).map Prod.fst =
      x :: xs
    simp [ih]
private lemma listTailsWithHead_cons (p : ℕ) (rest : List ℕ) :
    listTailsWithHead (p :: rest) = (p, rest) :: listTailsWithHead rest := by
  change (p, (listTailsWithHead rest).map Prod.fst) :: listTailsWithHead rest =
    (p, rest) :: listTailsWithHead rest
  rw [listTailsWithHead_map_fst]
private lemma primrec_listTailsWithHead : Primrec listTailsWithHead := by
  have hop : Primrec₂ (fun (_ : List ℕ) (q : ℕ × List (ℕ × List ℕ)) ↦
      (q.1, q.2.map Prod.fst) :: q.2) :=
    Primrec₂.mk <| Primrec.list_cons.comp
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_map (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd).to₂))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const ([] : List (ℕ × List ℕ))) hop).of_eq
    fun _ ↦ rfl

private def phaseCEvenStep (st : List StageLeaf × List BetEmit) (p : ℕ) :
    List StageLeaf × List BetEmit :=
  let nextLeaves := st.1.flatMap fun leaf ↦
    [(leaf.1 ++ [false], leaf.2.1 ++ [(p, false)], leaf.2.2),
     (leaf.1 ++ [true], leaf.2.1 ++ [(p, true)], leaf.2.2)]
  let newBets := st.1.map fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)
  (nextLeaves, st.2 ++ newBets)

/-- Phase C even-splitting completion along missing positions `rem` (`L488-491`). -/
def phaseCBranchEven (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (rem : List ℕ) : List StageLeaf × List BetEmit :=
  rem.foldl phaseCEvenStep ([(u, fa, dν)], [])

private lemma phaseCBranchEven_foldl_step (leaves : List StageLeaf) (emits : List BetEmit)
    (rem : List ℕ) :
    (rem.foldl phaseCEvenStep (leaves, emits)).1 =
      leaves.flatMap (fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 rem).1) ∧
    (rem.foldl phaseCEvenStep (leaves, emits)).2.Perm
      (emits ++ leaves.flatMap (fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 rem).2)) := by
  induction rem generalizing leaves emits with
  | nil =>
    have hnil : leaves.flatMap (fun _ : StageLeaf ↦ ([] : List BetEmit)) = [] := by
      induction leaves <;> simp
    simp [phaseCBranchEven, hnil]
  | cons p rest ih =>
    have hflat : ∀ (L : List StageLeaf),
        ((phaseCEvenStep (L, emits) p).1.flatMap
          fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 rest).1) =
        L.flatMap (fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 (p :: rest)).1) := by
      intro L
      induction L with
      | nil => simp [phaseCEvenStep]
      | cons l ls ihL =>
        have hs1 := (ih [(l.1 ++ [false], l.2.1 ++ [(p, false)], l.2.2),
            (l.1 ++ [true], l.2.1 ++ [(p, true)], l.2.2)] [(l.1, p, l.2.2, l.2.2)]).1
        have hs1' : (phaseCBranchEven l.1 l.2.1 l.2.2 (p :: rest)).1 =
            (phaseCBranchEven (l.1 ++ [false]) (l.2.1 ++ [(p, false)]) l.2.2 rest).1 ++
              (phaseCBranchEven (l.1 ++ [true]) (l.2.1 ++ [(p, true)]) l.2.2 rest).1 := by
          simpa [phaseCBranchEven, List.foldl_cons, phaseCEvenStep] using hs1
        rw [List.flatMap_cons, hs1', ← ihL]
        simp [phaseCEvenStep]
    have hbets : ∀ (L : List StageLeaf),
        ((L.map fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)) ++
          ((phaseCEvenStep (L, emits) p).1.flatMap
            fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 rest).2)).Perm
        (L.flatMap (fun l ↦ (phaseCBranchEven l.1 l.2.1 l.2.2 (p :: rest)).2)) := by
      intro L
      induction L with
      | nil => simp [phaseCEvenStep]
      | cons l ls ihL =>
        have hs2 := (ih [(l.1 ++ [false], l.2.1 ++ [(p, false)], l.2.2),
            (l.1 ++ [true], l.2.1 ++ [(p, true)], l.2.2)] [(l.1, p, l.2.2, l.2.2)]).2
        have hs2' : (phaseCBranchEven l.1 l.2.1 l.2.2 (p :: rest)).2.Perm
            ((l.1, p, l.2.2, l.2.2) ::
              ((phaseCBranchEven (l.1 ++ [false]) (l.2.1 ++ [(p, false)]) l.2.2 rest).2 ++
                (phaseCBranchEven (l.1 ++ [true]) (l.2.1 ++ [(p, true)]) l.2.2 rest).2)) := by
          simpa [phaseCBranchEven, List.foldl_cons, phaseCEvenStep] using hs2
        have hstep : (List.map (fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)) (l :: ls) ++
            (phaseCEvenStep (l :: ls, emits) p).1.flatMap
              (fun x ↦ (phaseCBranchEven x.1 x.2.1 x.2.2 rest).2)).Perm
            ((l.1, p, l.2.2, l.2.2) ::
              ((phaseCBranchEven (l.1 ++ [false]) (l.2.1 ++ [(p, false)]) l.2.2 rest).2 ++
                (phaseCBranchEven (l.1 ++ [true]) (l.2.1 ++ [(p, true)]) l.2.2 rest).2) ++
              (ls.map (fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)) ++
                (phaseCEvenStep (ls, emits) p).1.flatMap
                  (fun x ↦ (phaseCBranchEven x.1 x.2.1 x.2.2 rest).2))) := by
          simp only [phaseCEvenStep, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
            List.map_cons, List.cons_append]
          refine List.Perm.cons _ ?_
          set M := List.map (fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)) ls
          set A := (phaseCBranchEven (l.1 ++ [false]) (l.2.1 ++ [(p, false)]) l.2.2 rest).2
          set B := (phaseCBranchEven (l.1 ++ [true]) (l.2.1 ++ [(p, true)]) l.2.2 rest).2
          set T := List.flatMap (fun x ↦ (phaseCBranchEven x.1 x.2.1 x.2.2 rest).2)
            (List.flatMap (fun leaf ↦
              [(leaf.1 ++ [false], leaf.2.1 ++ [(p, false)], leaf.2.2),
               (leaf.1 ++ [true], leaf.2.1 ++ [(p, true)], leaf.2.2)]) ls)
          have h1 : (M ++ (A ++ (B ++ ([] ++ T)))).Perm (M ++ ((A ++ B) ++ T)) := by
            simp [List.append_assoc]
          have h2 : (M ++ ((A ++ B) ++ T)).Perm ((A ++ B) ++ (M ++ T)) :=
            List.perm_append_comm_assoc M (A ++ B) T
          have h3 : ((A ++ B) ++ (M ++ T)).Perm ((A ++ B) ++ (M ++ ([] ++ T))) := by
            simp
          exact h1.trans (h2.trans h3)
        have hrhs : ((l.1, p, l.2.2, l.2.2) ::
              ((phaseCBranchEven (l.1 ++ [false]) (l.2.1 ++ [(p, false)]) l.2.2 rest).2 ++
                (phaseCBranchEven (l.1 ++ [true]) (l.2.1 ++ [(p, true)]) l.2.2 rest).2) ++
              (ls.map (fun leaf ↦ (leaf.1, p, leaf.2.2, leaf.2.2)) ++
                (phaseCEvenStep (ls, emits) p).1.flatMap
                  (fun x ↦ (phaseCBranchEven x.1 x.2.1 x.2.2 rest).2))).Perm
            ((phaseCBranchEven l.1 l.2.1 l.2.2 (p :: rest)).2 ++
              ls.flatMap (fun x ↦ (phaseCBranchEven x.1 x.2.1 x.2.2 (p :: rest)).2)) :=
          hs2'.symm.append ihL
        exact hstep.trans (by simpa [List.flatMap_cons] using hrhs)
    rw [List.foldl_cons]
    have ih' := ih (phaseCEvenStep (leaves, emits) p).1 (phaseCEvenStep (leaves, emits) p).2
    refine ⟨ih'.1.trans (hflat leaves), ?_⟩
    have hp := ih'.2
    simp only [phaseCEvenStep] at hp ⊢
    rw [List.append_assoc] at hp
    exact hp.trans (List.Perm.append_left emits (by simpa [phaseCEvenStep] using hbets leaves))

@[simp] lemma phaseCBranchEven_nil (u : List Bool) (fa : FiniteAssignment) (dν : ℚ) :
    phaseCBranchEven u fa dν [] = ([(u, fa, dν)], []) := by rfl

@[simp] lemma phaseCBranchEven_cons_fst (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (p : ℕ) (rest : List ℕ) :
    (phaseCBranchEven u fa dν (p :: rest)).1 =
      (phaseCBranchEven (u ++ [false]) (fa ++ [(p, false)]) dν rest).1 ++
        (phaseCBranchEven (u ++ [true]) (fa ++ [(p, true)]) dν rest).1 := by
  have hs := (phaseCBranchEven_foldl_step
    [(u ++ [false], fa ++ [(p, false)], dν), (u ++ [true], fa ++ [(p, true)], dν)]
    [(u, p, dν, dν)] rest).1
  simpa [phaseCBranchEven, List.foldl_cons, phaseCEvenStep] using hs

lemma phaseCBranchEven_cons_perm (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (p : ℕ) (rest : List ℕ) :
    (phaseCBranchEven u fa dν (p :: rest)).2.Perm ((u, p, dν, dν) ::
      ((phaseCBranchEven (u ++ [false]) (fa ++ [(p, false)]) dν rest).2 ++
        (phaseCBranchEven (u ++ [true]) (fa ++ [(p, true)]) dν rest).2)) := by
  have hs := (phaseCBranchEven_foldl_step
    [(u ++ [false], fa ++ [(p, false)], dν), (u ++ [true], fa ++ [(p, true)], dν)]
    [(u, p, dν, dν)] rest).2
  simpa [phaseCBranchEven, List.foldl_cons, phaseCEvenStep] using hs

private lemma primrec₂_phaseCEvenStep : Primrec₂ phaseCEvenStep := by
  let St := List StageLeaf × List BetEmit
  let Arg := (St × ℕ) × StageLeaf
  have hp : Primrec (fun q : Arg ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hu : Primrec (fun q : Arg ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hfa : Primrec (fun q : Arg ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec (fun q : Arg ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have l0 := (Primrec.list_concat.comp hu (Primrec.const false)).pair
    ((Primrec.list_concat.comp hfa (hp.pair (Primrec.const false))).pair hd)
  have l1 := (Primrec.list_concat.comp hu (Primrec.const true)).pair
    ((Primrec.list_concat.comp hfa (hp.pair (Primrec.const true))).pair hd)
  have hleafStep : Primrec₂ (fun (q : St × ℕ) (leaf : StageLeaf) ↦
      [(leaf.1 ++ [false], leaf.2.1 ++ [(q.2, false)], leaf.2.2),
       (leaf.1 ++ [true], leaf.2.1 ++ [(q.2, true)], leaf.2.2)]) :=
    Primrec₂.mk <| Primrec.list_cons.comp l0 (Primrec.list_cons.comp l1 (Primrec.const []))
  have hbetStep : Primrec₂ (fun (q : St × ℕ) (leaf : StageLeaf) ↦
      (leaf.1, q.2, leaf.2.2, leaf.2.2)) :=
    Primrec₂.mk <| hu.pair (hp.pair (hd.pair hd))
  have hnext := Primrec.list_flatMap (Primrec.fst.comp Primrec.fst) hleafStep
  have hbet := Primrec.list_map (Primrec.fst.comp Primrec.fst) hbetStep
  exact Primrec₂.mk <|
    (hnext.pair (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) hbet)).of_eq fun _ ↦ rfl

/-- Computing `phaseCBranchEven` is primitive recursive. -/
theorem primrec_phaseCBranchEven :
    Primrec (fun q : StageLeaf × List ℕ ↦ phaseCBranchEven q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hinit : Primrec (fun q : StageLeaf × List ℕ ↦ ([q.1], ([] : List BetEmit))) :=
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])).pair (Primrec.const [])
  have hop : Primrec₂ (fun (_ : StageLeaf × List ℕ) (x : (List StageLeaf × List BetEmit) × ℕ) ↦
      phaseCEvenStep x.1 x.2) :=
    Primrec₂.mk <| primrec₂_phaseCEvenStep.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldl Primrec.snd hinit hop).of_eq fun _ ↦ rfl

private def ratBranchWeights (d : ℚ) (c0 c1 : ℕ) : ℚ × ℚ :=
  let cnt := c0 + c1
  bif decide (cnt = 0) then (d, d)
  else (d * (2 * (c0 : ℚ)) / (cnt : ℚ), d * (2 * (c1 : ℚ)) / (cnt : ℚ))

private lemma computable_ratBranchWeights :
    Computable (fun q : ℚ × ℕ × ℕ ↦ ratBranchWeights q.1 q.2.1 q.2.2) := by
  have hd : Computable (fun q : ℚ × ℕ × ℕ ↦ q.1) := Computable.fst
  have hc0 : Computable (fun q : ℚ × ℕ × ℕ ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hc1 : Computable (fun q : ℚ × ℕ × ℕ ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hcnt := Primrec.nat_add.to_comp.comp hc0 hc1
  have hcnt0 := Primrec.eq.decide.to_comp.comp hcnt (Computable.const 0)
  have hqcnt := computable_rat_ofNat.comp hcnt
  have hqc0 := computable_rat_ofNat.comp hc0
  have hqc1 := computable_rat_ofNat.comp hc1
  have hd0 := computable_rat_div.comp
    (computable_rat_mul.comp hd (computable_rat_mul.comp (Computable.const (2 : ℚ)) hqc0)) hqcnt
  have hd1 := computable_rat_div.comp
    (computable_rat_mul.comp hd (computable_rat_mul.comp (Computable.const (2 : ℚ)) hqc1)) hqcnt
  exact (Computable.cond hcnt0 (hd.pair hd) (hd0.pair hd1)).of_eq fun _ ↦ rfl

private def phaseCLeafStep (Z : List FiniteAssignment) (p : ℕ) (rest : List ℕ)
    (leaf : StageLeaf) : List StageLeaf × BetEmit :=
  let fa0 := leaf.2.1 ++ [(p, false)]
  let fa1 := leaf.2.1 ++ [(p, true)]
  let c0 := countZCompletions Z fa0 rest
  let c1 := countZCompletions Z fa1 rest
  let ds := ratBranchWeights leaf.2.2 c0 c1
  ([(leaf.1 ++ [false], fa0, ds.1), (leaf.1 ++ [true], fa1, ds.2)], (leaf.1, p, ds.1, ds.2))

private lemma computable₂_phaseCLeafStep :
    Computable₂ (fun (q : List FiniteAssignment × ℕ × List ℕ) (leaf : StageLeaf) ↦
      phaseCLeafStep q.1 q.2.1 q.2.2 leaf) := by
  let Q := List FiniteAssignment × ℕ × List ℕ
  let Arg := Q × StageLeaf
  refine Computable₂.mk ?_
  have hZ : Computable (fun x : Arg ↦ x.1.1) := Computable.fst.comp Computable.fst
  have hp : Computable (fun x : Arg ↦ x.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hrest : Computable (fun x : Arg ↦ x.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hu : Computable (fun x : Arg ↦ x.2.1) := Computable.fst.comp Computable.snd
  have hfa : Computable (fun x : Arg ↦ x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable (fun x : Arg ↦ x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hfa0 := Computable.list_concat.comp hfa (hp.pair (Computable.const false))
  have hfa1 := Computable.list_concat.comp hfa (hp.pair (Computable.const true))
  have hc0 := primrec_countZCompletions.to_comp.comp (hZ.pair (hfa0.pair hrest))
  have hc1 := primrec_countZCompletions.to_comp.comp (hZ.pair (hfa1.pair hrest))
  have hds := computable_ratBranchWeights.comp (hd.pair (hc0.pair hc1))
  have hd0 := Computable.fst.comp hds
  have hd1 := Computable.snd.comp hds
  have hl0 := (Computable.list_concat.comp hu (Computable.const false)).pair (hfa0.pair hd0)
  have hl1 := (Computable.list_concat.comp hu (Computable.const true)).pair (hfa1.pair hd1)
  have hbet := hu.pair (hp.pair (hd0.pair hd1))
  exact ((Computable.list_cons.comp hl0 (Computable.list_cons.comp hl1 (Computable.const []))).pair
    hbet).of_eq fun _ ↦ rfl

private def phaseCBranchFStep (Z : List FiniteAssignment)
    (st : List StageLeaf × List BetEmit) (pr : ℕ × List ℕ) : List StageLeaf × List BetEmit :=
  let mapped := st.1.map (phaseCLeafStep Z pr.1 pr.2)
  (mapped.flatMap Prod.fst, st.2 ++ mapped.map Prod.snd)

/-- Phase C `Z`-conditioned completion along missing positions `rem` (`L492-502`). -/
def phaseCBranchF (Z : List FiniteAssignment) (u : List Bool) (fa : FiniteAssignment)
    (dν : ℚ) (rem : List ℕ) : List StageLeaf × List BetEmit :=
  (listTailsWithHead rem).foldl (phaseCBranchFStep Z) ([(u, fa, dν)], [])

private lemma phaseCBranchF_foldl_step (Z : List FiniteAssignment)
    (leaves : List StageLeaf) (emits : List BetEmit) (rem : List ℕ) :
    ((listTailsWithHead rem).foldl (phaseCBranchFStep Z) (leaves, emits)).1 =
      leaves.flatMap (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rem).1) ∧
    ((listTailsWithHead rem).foldl (phaseCBranchFStep Z) (leaves, emits)).2.Perm
      (emits ++ leaves.flatMap (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rem).2)) := by
  induction rem generalizing leaves emits with
  | nil =>
    have hnil : leaves.flatMap (fun _ : StageLeaf ↦ ([] : List BetEmit)) = [] := by
      induction leaves <;> simp
    simp [phaseCBranchF, listTailsWithHead_nil, hnil]
  | cons p rest ih =>
    have hflat : ∀ (L : List StageLeaf),
        ((phaseCBranchFStep Z (L, emits) (p, rest)).1.flatMap
          fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).1) =
        L.flatMap (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 (p :: rest)).1) := by
      intro L
      induction L with
      | nil => simp [phaseCBranchFStep]
      | cons l ls ihL =>
        have hs1 := (ih (phaseCLeafStep Z p rest l).1 [(phaseCLeafStep Z p rest l).2]).1
        have hs1' : (phaseCBranchF Z l.1 l.2.1 l.2.2 (p :: rest)).1 =
            ((phaseCLeafStep Z p rest l).1.flatMap
              fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).1) := by
          simpa [phaseCBranchF, listTailsWithHead_cons, List.foldl_cons, phaseCBranchFStep]
            using hs1
        rw [List.flatMap_cons, hs1', ← ihL]
        simp [phaseCBranchFStep, List.flatMap_append]
    have hbets : ∀ (L : List StageLeaf),
        ((L.map (fun l ↦ (phaseCLeafStep Z p rest l).2)) ++
          ((phaseCBranchFStep Z (L, emits) (p, rest)).1.flatMap
            fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).2)).Perm
        (L.flatMap (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 (p :: rest)).2)) := by
      intro L
      induction L with
      | nil => simp [phaseCBranchFStep]
      | cons l ls ihL =>
        have hs2 := (ih (phaseCLeafStep Z p rest l).1 [(phaseCLeafStep Z p rest l).2]).2
        have hs2' : (phaseCBranchF Z l.1 l.2.1 l.2.2 (p :: rest)).2.Perm
            ((phaseCLeafStep Z p rest l).2 ::
              ((phaseCLeafStep Z p rest l).1.flatMap
                fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2)) := by
          simpa [phaseCBranchF, listTailsWithHead_cons, List.foldl_cons, phaseCBranchFStep]
            using hs2
        have hstep : (List.map (fun l ↦ (phaseCLeafStep Z p rest l).2) (l :: ls) ++
            (phaseCBranchFStep Z (l :: ls, emits) (p, rest)).1.flatMap
              (fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2)).Perm
            ((phaseCLeafStep Z p rest l).2 ::
              ((phaseCLeafStep Z p rest l).1.flatMap
                fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2) ++
              (ls.map (fun l ↦ (phaseCLeafStep Z p rest l).2) ++
                (phaseCBranchFStep Z (ls, emits) (p, rest)).1.flatMap
                  (fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2))) := by
          simp only [phaseCBranchFStep, List.map_cons, List.flatMap_cons, List.flatMap_append,
            List.cons_append]
          refine List.Perm.cons _ ?_
          exact List.perm_append_comm_assoc _ _ _
        have hrhs : ((phaseCLeafStep Z p rest l).2 ::
              ((phaseCLeafStep Z p rest l).1.flatMap
                fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2) ++
              (ls.map (fun l ↦ (phaseCLeafStep Z p rest l).2) ++
                (phaseCBranchFStep Z (ls, emits) (p, rest)).1.flatMap
                  (fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 rest).2))).Perm
            ((phaseCBranchF Z l.1 l.2.1 l.2.2 (p :: rest)).2 ++
              ls.flatMap (fun x ↦ (phaseCBranchF Z x.1 x.2.1 x.2.2 (p :: rest)).2)) :=
          hs2'.symm.append ihL
        exact hstep.trans (by simpa [List.flatMap_cons] using hrhs)
    rw [listTailsWithHead_cons, List.foldl_cons]
    have ih' := ih (phaseCBranchFStep Z (leaves, emits) (p, rest)).1
      (phaseCBranchFStep Z (leaves, emits) (p, rest)).2
    refine ⟨ih'.1.trans (hflat leaves), ?_⟩
    have heq2 : (phaseCBranchFStep Z (leaves, emits) (p, rest)).2 =
        emits ++ leaves.map (fun l ↦ (phaseCLeafStep Z p rest l).2) := by
      simp [phaseCBranchFStep, List.map_map, Function.comp_def]
    have hp : ((listTailsWithHead rest).foldl (phaseCBranchFStep Z)
        (phaseCBranchFStep Z (leaves, emits) (p, rest))).2.Perm
        (emits ++ (leaves.map (fun l ↦ (phaseCLeafStep Z p rest l).2) ++
          (phaseCBranchFStep Z (leaves, emits) (p, rest)).1.flatMap
            (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).2))) := by
      have h0 := ih'.2
      have h1 : (phaseCBranchFStep Z (leaves, emits) (p, rest)).2 ++
          (phaseCBranchFStep Z (leaves, emits) (p, rest)).1.flatMap
            (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).2) =
          emits ++ (leaves.map (fun l ↦ (phaseCLeafStep Z p rest l).2) ++
            (phaseCBranchFStep Z (leaves, emits) (p, rest)).1.flatMap
              (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).2)) := by
        rw [heq2, List.append_assoc]
      exact h1 ▸ h0
    exact hp.trans (List.Perm.append_left emits (hbets leaves))

@[simp] lemma phaseCBranchF_nil (Z : List FiniteAssignment) (u : List Bool) (fa : FiniteAssignment)
    (dν : ℚ) : phaseCBranchF Z u fa dν [] = ([(u, fa, dν)], []) := by rfl

lemma phaseCBranchF_cons_fst (Z : List FiniteAssignment) (u : List Bool) (fa : FiniteAssignment)
    (dν : ℚ) (p : ℕ) (rest : List ℕ) :
    (phaseCBranchF Z u fa dν (p :: rest)).1 =
      let fa0 := fa ++ [(p, false)]
      let fa1 := fa ++ [(p, true)]
      let c0 := countZCompletions Z fa0 rest
      let c1 := countZCompletions Z fa1 rest
      let cnt := c0 + c1
      let d0 := if cnt = 0 then dν else dν * (2 * (c0 : ℚ)) / (cnt : ℚ)
      let d1 := if cnt = 0 then dν else dν * (2 * (c1 : ℚ)) / (cnt : ℚ)
      (phaseCBranchF Z (u ++ [false]) fa0 d0 rest).1 ++
        (phaseCBranchF Z (u ++ [true]) fa1 d1 rest).1 := by
  have hs := (phaseCBranchF_foldl_step Z (phaseCLeafStep Z p rest (u, fa, dν)).1
    [(phaseCLeafStep Z p rest (u, fa, dν)).2] rest).1
  have hs' : (phaseCBranchF Z u fa dν (p :: rest)).1 =
      (phaseCLeafStep Z p rest (u, fa, dν)).1.flatMap
        (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).1) := by
    rw [phaseCBranchF, listTailsWithHead_cons, List.foldl_cons]
    have hstep : phaseCBranchFStep Z ([(u, fa, dν)], []) (p, rest) =
        ((phaseCLeafStep Z p rest (u, fa, dν)).1, [(phaseCLeafStep Z p rest (u, fa, dν)).2]) := by
      simp [phaseCBranchFStep]
    rw [hstep, hs]
  rw [hs']
  simp only [phaseCLeafStep, ratBranchWeights, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Bool.cond_decide]
  split_ifs <;> rfl

lemma phaseCBranchF_cons_perm (Z : List FiniteAssignment) (u : List Bool) (fa : FiniteAssignment)
    (dν : ℚ) (p : ℕ) (rest : List ℕ) :
    (phaseCBranchF Z u fa dν (p :: rest)).2.Perm (
      let fa0 := fa ++ [(p, false)]
      let fa1 := fa ++ [(p, true)]
      let c0 := countZCompletions Z fa0 rest
      let c1 := countZCompletions Z fa1 rest
      let cnt := c0 + c1
      let d0 := if cnt = 0 then dν else dν * (2 * (c0 : ℚ)) / (cnt : ℚ)
      let d1 := if cnt = 0 then dν else dν * (2 * (c1 : ℚ)) / (cnt : ℚ)
      (u, p, d0, d1) ::
        ((phaseCBranchF Z (u ++ [false]) fa0 d0 rest).2 ++
          (phaseCBranchF Z (u ++ [true]) fa1 d1 rest).2)) := by
  have hs := (phaseCBranchF_foldl_step Z (phaseCLeafStep Z p rest (u, fa, dν)).1
    [(phaseCLeafStep Z p rest (u, fa, dν)).2] rest).2
  have hs' : (phaseCBranchF Z u fa dν (p :: rest)).2.Perm
      ((phaseCLeafStep Z p rest (u, fa, dν)).2 ::
        (phaseCLeafStep Z p rest (u, fa, dν)).1.flatMap
          (fun l ↦ (phaseCBranchF Z l.1 l.2.1 l.2.2 rest).2)) := by
    rw [phaseCBranchF, listTailsWithHead_cons, List.foldl_cons]
    have hstep : phaseCBranchFStep Z ([(u, fa, dν)], []) (p, rest) =
        ((phaseCLeafStep Z p rest (u, fa, dν)).1, [(phaseCLeafStep Z p rest (u, fa, dν)).2]) := by
      simp [phaseCBranchFStep]
    rw [hstep]; simpa using hs
  simp only [phaseCLeafStep, ratBranchWeights, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Bool.cond_decide] at hs'
  by_cases hcnt :
      countZCompletions Z (fa ++ [(p, false)]) rest +
        countZCompletions Z (fa ++ [(p, true)]) rest = 0
  · simp only [hcnt, ↓reduceIte] at hs' ⊢; exact hs'
  · simp only [hcnt, ↓reduceIte] at hs' ⊢; exact hs'

private lemma computable_phaseCBranchFStep :
    Computable (fun x : List FiniteAssignment × (List StageLeaf × List BetEmit) ×
      (ℕ × List ℕ) ↦ phaseCBranchFStep x.1 x.2.1 x.2.2) := by
  let X := List FiniteAssignment × (List StageLeaf × List BetEmit) × (ℕ × List ℕ)
  let Y := List (List StageLeaf × BetEmit)
  have hleaves : Computable (fun x : X ↦ x.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hemits : Computable (fun x : X ↦ x.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hstepLeaf : Computable₂ (fun (x : X) (leaf : StageLeaf) ↦
      phaseCLeafStep x.1 x.2.2.1 x.2.2.2 leaf) := Computable₂.mk <|
    (computable₂_phaseCLeafStep.comp
      ((Computable.fst.pair (Computable.snd.comp Computable.snd)).comp Computable.fst)
      Computable.snd).of_eq fun _ ↦ rfl
  have hmap := Computable.list_map hleaves hstepLeaf
  have hflat : Computable (fun y : Y ↦ y.flatMap Prod.fst) :=
    Primrec.list_flatten.to_comp.comp
      ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp)
  have hsnd : Computable (fun y : Y ↦ y.map Prod.snd) :=
    (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp
  exact ((hflat.comp hmap).pair (Computable.list_append.comp hemits (hsnd.comp hmap))).of_eq
    fun x ↦ by simp only [phaseCBranchFStep, List.flatMap_def]

private def phaseCFStepWrap (q : (List FiniteAssignment × StageLeaf) × List (ℕ × List ℕ))
    (st : List StageLeaf × List BetEmit) (pr : ℕ × List ℕ) : List StageLeaf × List BetEmit :=
  phaseCBranchFStep q.1.1 st pr

private lemma computable_phaseCBranchF_aux :
    Computable (fun q : (List FiniteAssignment × StageLeaf) × List (ℕ × List ℕ) ↦
      q.2.foldl (phaseCBranchFStep q.1.1) ([q.1.2], [])) := by
  let A := (List FiniteAssignment × StageLeaf) × List (ℕ × List ℕ)
  let S := List StageLeaf × List BetEmit
  let B := ℕ × List ℕ
  have he : Computable (fun q : A ↦ ([q.1.2], ([] : List BetEmit))) :=
    (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
      (Computable.const ([] : List StageLeaf))).pair (Computable.const ([] : List BetEmit))
  have hop : Computable (fun p : A × S × B ↦ phaseCFStepWrap p.1 p.2.1 p.2.2) :=
    (computable_phaseCBranchFStep.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ rfl
  exact (computable_list_foldl_param Computable.snd he hop).of_eq fun _ ↦ rfl

/-- Computing `phaseCBranchF` is computable. -/
theorem computable_phaseCBranchF :
    Computable (fun q : List FiniteAssignment × StageLeaf × List ℕ ↦
      phaseCBranchF q.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2) :=
  (computable_phaseCBranchF_aux.comp
    ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (primrec_listTailsWithHead.to_comp.comp
        (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ rfl

end StageDefs

section StageStepAndRun

/-- Per-leaf Phase F transition for `f⁻ ∈ F⁻_n` (`L460-467`). -/
def phaseFOnLeaf (e_n : FiniteAssignment) (sLen : ℕ) (fMinus : StageLeaf) :
    List StageLeaf × List StageLeaf × List BetEmit :=
  bif assignConsistentBool fMinus.2.1 e_n then
    let missing := (e_n.drop sLen).filter (fun pb ↦ !hasPos fMinus.2.1 pb.1)
    phaseFBranch fMinus.1 fMinus.2.1 fMinus.2.2 missing
  else
    ([fMinus], [], [])

private def phaseRLowStep (pAnc : ℕ) (vAnc : Bool)
    (r : List StageLeaf × StageLeaf × List BetEmit) :
    List StageLeaf × List StageLeaf × List BetEmit :=
  let u1 := r.2.1.1
  let fa1 := r.2.1.2.1
  let d1 := r.2.1.2.2
  bif hasPos fa1 pAnc then
    (r.1, [(u1, fa1, d1)], r.2.2)
  else
    let bet : BetEmit := bif vAnc then (u1, pAnc, 0, 2 * d1) else (u1, pAnc, 2 * d1, 0)
    let zLeaf : StageLeaf := (u1 ++ [!vAnc], fa1 ++ [(pAnc, !vAnc)], 0)
    let plusLeaf : StageLeaf := (u1 ++ [vAnc], fa1 ++ [(pAnc, vAnc)], 2 * d1)
    (r.1 ++ [zLeaf], [plusLeaf], r.2.2 ++ [bet])

/-- Per-leaf Phase R transition for `r⁻ ∈ R⁻_n` (`L469-478`). -/
def phaseROnLeaf (e_n : FiniteAssignment) (sLen pAnc : ℕ) (vAnc : Bool)
    (rMinus : StageLeaf) : List StageLeaf × List StageLeaf × List BetEmit :=
  bif assignConsistentBool rMinus.2.1 e_n then
    let missing := (e_n.drop (sLen + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1)
    phaseRLowStep pAnc vAnc (phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing)
  else
    ([rMinus], [], [])

/-- Per-leaf Phase C transition for `r⁺ ∈ R⁺_n` (`L488-491`). -/
def phaseCOnRLeaf (g : ℕ) (rPlus : StageLeaf) : List StageLeaf × List BetEmit :=
  let missing := (List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p)
  phaseCBranchEven rPlus.1 rPlus.2.1 rPlus.2.2 missing

/-- Per-leaf Phase C transition for `f⁺ ∈ F⁺_n` (`L492-502`). -/
def phaseCOnFLeaf (g : ℕ) (Z : List FiniteAssignment) (fPlus : StageLeaf) :
    List StageLeaf × List BetEmit :=
  let missing := (List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)
  phaseCBranchF Z fPlus.1 fPlus.2.1 fPlus.2.2 missing

/-- Maximum position index plus one across a list of stage leaves, bounded below by `cLen`. -/
def stageGridBound (leaves : List StageLeaf) (cLen : ℕ) : ℕ :=
  leaves.foldl (fun acc leaf ↦ max acc (assignMaxPosSucc leaf.2.1)) cLen

/-- Pairs exiting leaves `fCircs` and `rCircs` with equivalent assignments into `StageExit`s. -/
def stageMakeExits (g : ℕ) (etaF etaR : ℚ) (fCircs rCircs : List StageLeaf) :
    List StageExit :=
  fCircs.flatMap fun fCirc ↦
    Option.casesOn (rCircs.find? (fun rCirc ↦ assignEquivBool fCirc.2.1 rCirc.2.1)) []
      fun rCirc ↦
        [(fCirc.1, rCirc.1, wordOfAssign g fCirc.2.1, etaF + fCirc.2.2, etaR + rCirc.2.2)]

/-- Phase F batch transition on `F⁻_n`. -/
def stagePhaseF (e_n : FiniteAssignment) (sLen : ℕ) (fMinus : List StageLeaf) :
    List StageLeaf × List StageLeaf × List BetEmit :=
  let fRes := fMinus.map (phaseFOnLeaf e_n sLen)
  (fRes.flatMap Prod.fst, fRes.flatMap (fun r ↦ r.2.1), fRes.flatMap (fun r ↦ r.2.2))

/-- Phase R batch transition on `R⁻_n`. -/
def stagePhaseR (e_n : FiniteAssignment) (sLen pAnc : ℕ) (vAnc : Bool)
    (rMinus : List StageLeaf) : List StageLeaf × List StageLeaf × List BetEmit :=
  let rRes := rMinus.map (phaseROnLeaf e_n sLen pAnc vAnc)
  (rRes.flatMap Prod.fst, rRes.flatMap (fun r ↦ r.2.1), rRes.flatMap (fun r ↦ r.2.2))

/-- Phase C batch transition producing `(emitsF2, emitsR2, exits)`. -/
def stagePhaseC (g : ℕ) (etaF etaR : ℚ) (Z : List FiniteAssignment)
    (fPluses rPluses : List StageLeaf) : List BetEmit × List BetEmit × List StageExit :=
  let rCRes := rPluses.map (phaseCOnRLeaf g)
  let rCircs := rCRes.flatMap Prod.fst
  let rEmits2 := rCRes.flatMap Prod.snd
  let fCRes := fPluses.map (phaseCOnFLeaf g Z)
  let fCircs := fCRes.flatMap Prod.fst
  let fEmits2 := fCRes.flatMap Prod.snd
  (fEmits2, rEmits2, stageMakeExits g etaF etaR fCircs rCircs)

/-- Single-iteration stage transition given the enumerated word `s_n : List Bool`. -/
def stageStepWithWord (c : List Bool) (capF capR : ℚ) (s_n : List Bool)
    (st : StageState) : StageIterResult :=
  let s := stageAnchor c
  let sLen := s.length
  let e_n := encAssign s_n
  let fP := stagePhaseF e_n sLen st.1
  let rP := stagePhaseR e_n sLen (encPos s) (s_n.getD sLen false) st.2
  let g := stageGridBound (fP.1 ++ fP.2.1 ++ rP.1 ++ rP.2.1) c.length
  let Z := (st.2.filter (fun r ↦ decide (r.2.2 = 0))).map (fun r ↦ r.2.1)
  let cP := stagePhaseC g (stageEtaF capF) (stageEtaR capR) Z fP.2.1 rP.2.1
  (fP.1, rP.1, fP.2.2 ++ cP.1, rP.2.2 ++ cP.2.1, cP.2.2)

/-- Iteration `n` transition of stage `(c, capF, capR)` from state `st` (`L450-520`). -/
def stageStep (c : List Bool) (capF capR : ℚ) (n : ℕ) (st : StageState) : StageIterResult :=
  stageStepWithWord c capF capR (stageWord c capF capR n) st

/-- Stage leaf pair `(F⁻_n, R⁻_n)` before iteration `n` (`L517-520`). -/
def stageRun (c : List Bool) (capF capR : ℚ) : ℕ → StageState
  | 0 => ([([], stringAssign c, stageNuF capF)], [([], stringAssign c, stageNuR capR)])
  | n + 1 =>
    let res := stageStep c capF capR n (stageRun c capF capR n)
    (res.1, res.2.1)

/-- `F⁻_n` before iteration `n`. -/
def stageFMinus (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  (stageRun c capF capR n).1

/-- `R⁻_n` before iteration `n`. -/
def stageRMinus (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  (stageRun c capF capR n).2

/-- `F'_n` after Phase F of iteration `n`. -/
def stageFPrime (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  (stagePhaseF (encAssign (stageWord c capF capR n)) (stageAnchor c).length
    (stageFMinus c capF capR n)).1

/-- `F⁺_n` after Phase F of iteration `n`. -/
def stageFPlus (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  (stagePhaseF (encAssign (stageWord c capF capR n)) (stageAnchor c).length
    (stageFMinus c capF capR n)).2.1

/-- `R'_n` after Phase R of iteration `n`. -/
def stageRPrime (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  (stagePhaseR (encAssign s_n) s.length (encPos s) (s_n.getD s.length false)
    (stageRMinus c capF capR n)).1

/-- `R⁺_n` after Phase R of iteration `n`. -/
def stageRPlus (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  (stagePhaseR (encAssign s_n) s.length (encPos s) (s_n.getD s.length false)
    (stageRMinus c capF capR n)).2.1

/-- Grid bound `g_n` in Phase C of iteration `n` (`L487`). -/
def stageGrid (c : List Bool) (capF capR : ℚ) (n : ℕ) : ℕ :=
  stageGridBound
    (stageFPrime c capF capR n ++ stageFPlus c capF capR n ++
      stageRPrime c capF capR n ++ stageRPlus c capF capR n)
    c.length

/-- Zero-`dotNu` subset `Z_n ⊆ R⁻_n` in iteration `n` (`L482`). -/
def stageZ (c : List Bool) (capF capR : ℚ) (n : ℕ) : List FiniteAssignment :=
  ((stageRMinus c capF capR n).filter (fun r ↦ decide (r.2.2 = 0))).map (fun r ↦ r.2.1)

/-- `F^\circ_n` after Phase C of iteration `n` (`L504`). -/
def stageFCirc (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  let g := stageGrid c capF capR n
  let Z := stageZ c capF capR n
  ((stageFPlus c capF capR n).map (phaseCOnFLeaf g Z)).flatMap Prod.fst

/-- `R^\circ_n` after Phase C of iteration `n` (`L504`). -/
def stageRCirc (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageLeaf :=
  let g := stageGrid c capF capR n
  ((stageRPlus c capF capR n).map (phaseCOnRLeaf g)).flatMap Prod.fst

/-- Exiting pairs `C_n` produced by iteration `n` (`L752-756`). -/
def stageExits (c : List Bool) (capF capR : ℚ) (n : ℕ) : List StageExit :=
  (stageStep c capF capR n (stageRun c capF capR n)).2.2.2.2

/-- Interior bets emitted for strategy `F` in iteration `n`. -/
def stageEmitsF (c : List Bool) (capF capR : ℚ) (n : ℕ) : List BetEmit :=
  (stageStep c capF capR n (stageRun c capF capR n)).2.2.1

/-- Interior bets emitted for strategy `R` in iteration `n`. -/
def stageEmitsR (c : List Bool) (capF capR : ℚ) (n : ℕ) : List BetEmit :=
  (stageStep c capF capR n (stageRun c capF capR n)).2.2.2.1

lemma phaseFOnLeaf_of_consistent {e_n : FiniteAssignment} {sLen : ℕ} {fMinus : StageLeaf}
    (hc : AssignConsistent fMinus.2.1 e_n) :
    phaseFOnLeaf e_n sLen fMinus =
      phaseFBranch fMinus.1 fMinus.2.1 fMinus.2.2
        ((e_n.drop sLen).filter (fun pb ↦ !hasPos fMinus.2.1 pb.1)) := by
  simp [phaseFOnLeaf, assignConsistentBool_eq_true_iff.mpr hc]

lemma phaseFOnLeaf_of_not_consistent {e_n : FiniteAssignment} {sLen : ℕ} {fMinus : StageLeaf}
    (hc : ¬ AssignConsistent fMinus.2.1 e_n) :
    phaseFOnLeaf e_n sLen fMinus = ([fMinus], [], []) := by
  have hf : assignConsistentBool fMinus.2.1 e_n = false :=
    Bool.eq_false_iff.mpr (mt assignConsistentBool_eq_true_iff.mp hc)
  simp [phaseFOnLeaf, hf]

lemma phaseROnLeaf_of_consistent {e_n : FiniteAssignment} {sLen pAnc : ℕ} {vAnc : Bool}
    {rMinus : StageLeaf} (hc : AssignConsistent rMinus.2.1 e_n) :
    phaseROnLeaf e_n sLen pAnc vAnc rMinus =
      let missing := (e_n.drop (sLen + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1)
      let r := phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing
      let u1 := r.2.1.1; let fa1 := r.2.1.2.1; let d1 := r.2.1.2.2
      if pAnc ∈ assignPos fa1 then (r.1, [(u1, fa1, d1)], r.2.2)
      else
        let bet : BetEmit := if vAnc then (u1, pAnc, 0, 2 * d1) else (u1, pAnc, 2 * d1, 0)
        (r.1 ++ [(u1 ++ [!vAnc], fa1 ++ [(pAnc, !vAnc)], 0)],
          [(u1 ++ [vAnc], fa1 ++ [(pAnc, vAnc)], 2 * d1)], r.2.2 ++ [bet]) := by
  simp only [phaseROnLeaf, assignConsistentBool_eq_true_iff.mpr hc, Bool.cond_true,
    phaseRLowStep]
  by_cases hp : pAnc ∈ assignPos (phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2
      ((e_n.drop (sLen + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1))).2.1.2.1
  · simp [hasPos_eq_true_iff.mpr hp, hp]
  · have hpf : hasPos (phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2
        ((e_n.drop (sLen + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1))).2.1.2.1 pAnc =
        false := hasPos_eq_false_iff.mpr hp
    simp only [hpf, Bool.cond_false, hp, ↓reduceIte]
    cases vAnc <;> rfl

lemma phaseROnLeaf_of_not_consistent {e_n : FiniteAssignment} {sLen pAnc : ℕ} {vAnc : Bool}
    {rMinus : StageLeaf} (hc : ¬ AssignConsistent rMinus.2.1 e_n) :
    phaseROnLeaf e_n sLen pAnc vAnc rMinus = ([rMinus], [], []) := by
  have hf : assignConsistentBool rMinus.2.1 e_n = false :=
    Bool.eq_false_iff.mpr (mt assignConsistentBool_eq_true_iff.mp hc)
  simp [phaseROnLeaf, hf]

lemma phaseCOnRLeaf_def (g : ℕ) (rPlus : StageLeaf) :
    phaseCOnRLeaf g rPlus =
      phaseCBranchEven rPlus.1 rPlus.2.1 rPlus.2.2
        ((List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p)) := by rfl

lemma phaseCOnFLeaf_def (g : ℕ) (Z : List FiniteAssignment) (fPlus : StageLeaf) :
    phaseCOnFLeaf g Z fPlus =
      phaseCBranchF Z fPlus.1 fPlus.2.1 fPlus.2.2
        ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)) := by rfl

lemma stageGridBound_def (leaves : List StageLeaf) (cLen : ℕ) :
    stageGridBound leaves cLen =
      leaves.foldl (fun acc leaf ↦ max acc (assignMaxPosSucc leaf.2.1)) cLen := by rfl

lemma stageMakeExits_def (g : ℕ) (etaF etaR : ℚ) (fCircs rCircs : List StageLeaf) :
    stageMakeExits g etaF etaR fCircs rCircs =
      fCircs.flatMap (fun fCirc ↦
        Option.casesOn (rCircs.find? (fun rCirc ↦ assignEquivBool fCirc.2.1 rCirc.2.1)) []
          fun rCirc ↦ [(fCirc.1, rCirc.1, wordOfAssign g fCirc.2.1,
            etaF + fCirc.2.2, etaR + rCirc.2.2)]) := by rfl

lemma stagePhaseF_def (e_n : FiniteAssignment) (sLen : ℕ) (fMinus : List StageLeaf) :
    stagePhaseF e_n sLen fMinus =
      let fRes := fMinus.map (phaseFOnLeaf e_n sLen)
      (fRes.flatMap Prod.fst, fRes.flatMap (fun r ↦ r.2.1), fRes.flatMap (fun r ↦ r.2.2)) := by
  rfl

lemma stagePhaseR_def (e_n : FiniteAssignment) (sLen pAnc : ℕ) (vAnc : Bool)
    (rMinus : List StageLeaf) :
    stagePhaseR e_n sLen pAnc vAnc rMinus =
      let rRes := rMinus.map (phaseROnLeaf e_n sLen pAnc vAnc)
      (rRes.flatMap Prod.fst, rRes.flatMap (fun r ↦ r.2.1), rRes.flatMap (fun r ↦ r.2.2)) := by
  rfl

lemma stagePhaseC_def (g : ℕ) (etaF etaR : ℚ) (Z : List FiniteAssignment)
    (fPluses rPluses : List StageLeaf) :
    stagePhaseC g etaF etaR Z fPluses rPluses =
      let rCRes := rPluses.map (phaseCOnRLeaf g)
      let fCRes := fPluses.map (phaseCOnFLeaf g Z)
      (fCRes.flatMap Prod.snd, rCRes.flatMap Prod.snd,
        stageMakeExits g etaF etaR (fCRes.flatMap Prod.fst) (rCRes.flatMap Prod.fst)) := by
  rfl

lemma stageStepWithWord_def (c : List Bool) (capF capR : ℚ) (s_n : List Bool) (st : StageState) :
    stageStepWithWord c capF capR s_n st =
      let s := stageAnchor c
      let fP := stagePhaseF (encAssign s_n) s.length st.1
      let rP := stagePhaseR (encAssign s_n) s.length (encPos s) (s_n.getD s.length false) st.2
      let g := stageGridBound (fP.1 ++ fP.2.1 ++ rP.1 ++ rP.2.1) c.length
      let Z := (st.2.filter (fun r ↦ decide (r.2.2 = 0))).map (fun r ↦ r.2.1)
      let cP := stagePhaseC g (stageEtaF capF) (stageEtaR capR) Z fP.2.1 rP.2.1
      (fP.1, rP.1, fP.2.2 ++ cP.1, rP.2.2 ++ cP.2.1, cP.2.2) := by rfl

lemma stageStep_def (c : List Bool) (capF capR : ℚ) (n : ℕ) (st : StageState) :
    stageStep c capF capR n st = stageStepWithWord c capF capR (stageWord c capF capR n) st := by
  rfl

lemma stageRun_zero (c : List Bool) (capF capR : ℚ) :
    stageRun c capF capR 0 =
      ([([], stringAssign c, stageNuF capF)], [([], stringAssign c, stageNuR capR)]) := by rfl

lemma stageRun_succ (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRun c capF capR (n + 1) =
      let res := stageStep c capF capR n (stageRun c capF capR n)
      (res.1, res.2.1) := by rfl

lemma stageFMinus_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageFMinus c capF capR n = (stageRun c capF capR n).1 := by rfl
lemma stageRMinus_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRMinus c capF capR n = (stageRun c capF capR n).2 := by rfl
lemma stageFPrime_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageFPrime c capF capR n =
      (stagePhaseF (encAssign (stageWord c capF capR n)) (stageAnchor c).length
        (stageFMinus c capF capR n)).1 := by rfl
lemma stageFPlus_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageFPlus c capF capR n =
      (stagePhaseF (encAssign (stageWord c capF capR n)) (stageAnchor c).length
        (stageFMinus c capF capR n)).2.1 := by rfl
lemma stageRPrime_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRPrime c capF capR n =
      let s := stageAnchor c
      let s_n := stageWord c capF capR n
      (stagePhaseR (encAssign s_n) s.length (encPos s) (s_n.getD s.length false)
        (stageRMinus c capF capR n)).1 := by rfl
lemma stageRPlus_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRPlus c capF capR n =
      let s := stageAnchor c
      let s_n := stageWord c capF capR n
      (stagePhaseR (encAssign s_n) s.length (encPos s) (s_n.getD s.length false)
        (stageRMinus c capF capR n)).2.1 := by rfl
lemma stageGrid_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageGrid c capF capR n =
      stageGridBound
        (stageFPrime c capF capR n ++ stageFPlus c capF capR n ++
          stageRPrime c capF capR n ++ stageRPlus c capF capR n) c.length := by rfl
lemma stageZ_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageZ c capF capR n =
      ((stageRMinus c capF capR n).filter (fun r ↦ decide (r.2.2 = 0))).map (fun r ↦ r.2.1) := by
  rfl
lemma stageFCirc_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageFCirc c capF capR n =
      ((stageFPlus c capF capR n).map
        (phaseCOnFLeaf (stageGrid c capF capR n) (stageZ c capF capR n))).flatMap Prod.fst := by
  rfl
lemma stageRCirc_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRCirc c capF capR n =
      ((stageRPlus c capF capR n).map
        (phaseCOnRLeaf (stageGrid c capF capR n))).flatMap Prod.fst := by rfl
lemma stageExits_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageExits c capF capR n = (stageStep c capF capR n (stageRun c capF capR n)).2.2.2.2 := by
  rfl
lemma stageEmitsF_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageEmitsF c capF capR n = (stageStep c capF capR n (stageRun c capF capR n)).2.2.1 := by
  rfl
lemma stageEmitsR_def (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageEmitsR c capF capR n = (stageStep c capF capR n (stageRun c capF capR n)).2.2.2.1 := by
  rfl

@[simp]
lemma stageFMinus_zero (c : List Bool) (capF capR : ℚ) :
    stageFMinus c capF capR 0 = [([], stringAssign c, stageNuF capF)] := by
  simp [stageFMinus_def, stageRun_zero]
@[simp]
lemma stageRMinus_zero (c : List Bool) (capF capR : ℚ) :
    stageRMinus c capF capR 0 = [([], stringAssign c, stageNuR capR)] := by
  simp [stageRMinus_def, stageRun_zero]
@[simp]
lemma stageFMinus_succ (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageFMinus c capF capR (n + 1) = stageFPrime c capF capR n := by
  simp [stageFMinus_def, stageRun_succ, stageStep_def, stageStepWithWord_def, stageFPrime_def]
@[simp]
lemma stageRMinus_succ (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageRMinus c capF capR (n + 1) = stageRPrime c capF capR n := by
  simp [stageRMinus_def, stageRun_succ, stageStep_def, stageStepWithWord_def, stageRPrime_def]

/-- Computing `phaseFOnLeaf` is primitive recursive. -/
theorem primrec_phaseFOnLeaf :
    Primrec (fun q : (FiniteAssignment × ℕ) × StageLeaf ↦ phaseFOnLeaf q.1.1 q.1.2 q.2) := by
  let Arg := (FiniteAssignment × ℕ) × StageLeaf
  have he : Primrec (fun q : Arg ↦ q.1.1) := Primrec.fst.comp Primrec.fst
  have hf : Primrec (fun q : Arg ↦ q.2) := Primrec.snd
  have hfa : Primrec (fun q : Arg ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hf)
  have hpred : Primrec₂ (fun (q : Arg) (pb : ℕ × Bool) ↦ !hasPos q.2.2.1 pb.1) :=
    Primrec₂.mk <| Primrec.not.comp
      (primrec₂_hasPos.comp (hfa.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have hbr := primrec_phaseFBranch.comp
    (hf.pair (primrec_list_filter (Primrec.list_drop.comp (Primrec.snd.comp Primrec.fst) he) hpred))
  have helse : Primrec (fun q : Arg ↦ ([q.2], ([] : List StageLeaf), ([] : List BetEmit))) :=
    (Primrec.list_cons.comp hf (Primrec.const ([] : List StageLeaf))).pair
      ((Primrec.const ([] : List StageLeaf)).pair (Primrec.const ([] : List BetEmit)))
  exact (Primrec.cond (primrec₂_assignConsistentBool.comp hfa he) hbr helse).of_eq fun _ ↦ rfl

private lemma computable_phaseRLowStep :
    Computable (fun q : (ℕ × Bool) × (List StageLeaf × StageLeaf × List BetEmit) ↦
      phaseRLowStep q.1.1 q.1.2 q.2) := by
  let Arg := (ℕ × Bool) × (List StageLeaf × StageLeaf × List BetEmit)
  have hpAnc : Computable (fun q : Arg ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hvAnc : Computable (fun q : Arg ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hr1 : Computable (fun q : Arg ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hr2 : Computable (fun q : Arg ↦ q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hem : Computable (fun q : Arg ↦ q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hu1 := Computable.fst.comp hr2
  have hfa1 := Computable.fst.comp (Computable.snd.comp hr2)
  have hd1 := Computable.snd.comp (Computable.snd.comp hr2)
  have hthen := hr1.pair ((Computable.list_cons.comp hr2 (Computable.const [])).pair hem)
  have h2d1 := computable_rat_mul.comp (Computable.const (2 : ℚ)) hd1
  have hnv := Primrec.not.to_comp.comp hvAnc
  have hbet := Computable.cond hvAnc
    (hu1.pair (hpAnc.pair ((Computable.const (0 : ℚ)).pair h2d1)))
    (hu1.pair (hpAnc.pair (h2d1.pair (Computable.const (0 : ℚ)))))
  have hz := (Computable.list_concat.comp hu1 hnv).pair
    ((Computable.list_concat.comp hfa1 (hpAnc.pair hnv)).pair (Computable.const (0 : ℚ)))
  have hp := (Computable.list_concat.comp hu1 hvAnc).pair
    ((Computable.list_concat.comp hfa1 (hpAnc.pair hvAnc)).pair h2d1)
  have helse := (Computable.list_concat.comp hr1 hz).pair
    ((Computable.list_cons.comp hp (Computable.const [])).pair
      (Computable.list_concat.comp hem hbet))
  exact (Computable.cond (primrec₂_hasPos.to_comp.comp hfa1 hpAnc) hthen helse).of_eq fun _ ↦ rfl

/-- Computing `phaseROnLeaf` is computable. -/
theorem computable_phaseROnLeaf :
    Computable (fun q : (FiniteAssignment × ℕ × ℕ × Bool) × StageLeaf ↦
      phaseROnLeaf q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Arg := (FiniteAssignment × ℕ × ℕ × Bool) × StageLeaf
  have he : Primrec (fun q : Arg ↦ q.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : Arg ↦ q.2) := Primrec.snd
  have hfa : Primrec (fun q : Arg ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hr)
  have hdrop := Primrec.list_drop.comp
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) he
  have hpred : Primrec₂ (fun (q : Arg) (pb : ℕ × Bool) ↦ !hasPos q.2.2.1 pb.1) :=
    Primrec₂.mk <| Primrec.not.comp
      (primrec₂_hasPos.comp (hfa.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have hbr := (primrec_phaseRHighBranch.comp (hr.pair (primrec_list_filter hdrop hpred))).to_comp
  have hlow := computable_phaseRLowStep.comp
    ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair hbr)
  have helse : Computable (fun q : Arg ↦ ([q.2], ([] : List StageLeaf), ([] : List BetEmit))) :=
    ((Primrec.list_cons.comp hr (Primrec.const [])).pair
      ((Primrec.const []).pair (Primrec.const []))).to_comp
  exact (Computable.cond (primrec₂_assignConsistentBool.comp hfa he).to_comp hlow helse).of_eq
    fun _ ↦ rfl

/-- Computing `phaseCOnRLeaf` is primitive recursive. -/
theorem primrec_phaseCOnRLeaf :
    Primrec (fun q : ℕ × StageLeaf ↦ phaseCOnRLeaf q.1 q.2) := by
  have hpred : Primrec₂ (fun (q : ℕ × StageLeaf) (p : ℕ) ↦ !hasPos q.2.2.1 p) :=
    Primrec₂.mk <| Primrec.not.comp (primrec₂_hasPos.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
  exact (primrec_phaseCBranchEven.comp
    (Primrec.snd.pair (primrec_list_filter (Primrec.list_range.comp Primrec.fst) hpred))).of_eq
    fun _ ↦ rfl

/-- Computing `phaseCOnFLeaf` is computable. -/
theorem computable_phaseCOnFLeaf :
    Computable (fun q : (ℕ × List FiniteAssignment) × StageLeaf ↦
      phaseCOnFLeaf q.1.1 q.1.2 q.2) := by
  let Arg := (ℕ × List FiniteAssignment) × StageLeaf
  have hpred : Primrec₂ (fun (q : Arg) (p : ℕ) ↦ !hasPos q.2.2.1 p) :=
    Primrec₂.mk <| Primrec.not.comp (primrec₂_hasPos.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
  have hmiss := (primrec_list_filter (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    hpred).to_comp
  exact (computable_phaseCBranchF.comp
    ((Computable.snd.comp Computable.fst).pair (Computable.snd.pair hmiss))).of_eq fun _ ↦ rfl

end StageStepAndRun

end Papers.arxiv_2610_13585
