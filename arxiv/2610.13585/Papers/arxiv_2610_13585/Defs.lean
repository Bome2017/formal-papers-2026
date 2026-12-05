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

public import PaperLib.Computability.AlgorithmicRandomness.CylinderMartingale
public import PaperLib.Computability.AlgorithmicRandomness.KolmogorovLoveland

import TauCeti.Computability.RE

/-!
# Core Definitions for Algorithmic Randomness Encodings (`arXiv:2610.13585v1`)

This module formalizes the foundational definitions from Section 2 (`Notation and definitions`) of
Tomislav Petrović, *"How far is Kolmogorov-Loveland randomness from Martin-Löf randomness?"*
(`arXiv:2610.13585v1`), connecting them directly to the canonical Cantor-space, fair-coin measure,
left-c.e. martingale, and Kolmogorov–Loveland betting strategy frameworks in `TauCeti` and
`PaperLib`:

- Lower semicomputable functions (`IsLowerSemicomputable`) and bridge to `Computability.IsLeftCE`.
- Finite assignments (`FiniteAssignment`), consistent Cantor cylinders (`assignCyl`) with exact
  measure formula when positions are duplicate-free, consistency, equivalence, refinement, string
  equivalence (`AssignEquivString`), and computable conversion to clopen cylinder lists
  (`assignToWords`).
- Encodings (`Encoding`, `IsComputableEncoding`) from binary strings to clopen sets of binary
  sequences preserving uniform Lebesgue measure and disjointness, together with `Encoding.seqImage`.
- Scan rules (`IsScanRule`, `totalScanAssignment`), total computable nonmonotonic betting strategies
  (`TotalBettingStrategy`, `IsTotalComputableStrategy`), and an explicit faithfulness bridge to
  `Computability.KLBettingStrategy` and `Computability.IsKolmogorovLovelandRandom`.

## Main declarations

- `IsLowerSemicomputable`, `IsLowerSemicomputable.isLeftCE`.
- `FiniteAssignment`, `assignPos`, `assignCyl`, `IsSelfConsistent`, `AssignConsistent`,
  `AssignRefines`, `AssignEquiv`, `stringAssign`, `AssignEquivString`, `assignToWords`.
- `clopenSet`, `Encoding`, `IsComputableEncoding`, `Encoding.set`, `Encoding.seqImage`.
- `IsScanRule`, `totalScanAssignment`, `TotalBettingStrategy`, `IsTotalComputableStrategy`,
  `TotalBettingStrategy.toKLBettingStrategy`,
  `TotalBettingStrategy.WinsOn.not_isKolmogorovLovelandRandom`.

## Source correspondence

Corresponds to `KLR=_EMLR.tex` Section 2 (`L69-186`):
- Lower semicomputability (`L109-112`): `IsLowerSemicomputable`.
- Finite assignments (`L91-107`): `FiniteAssignment`, `assignPos`, `assignCyl`,
  `IsSelfConsistent`, `AssignConsistent`, `AssignRefines`, `AssignEquiv`, `stringAssign`,
  `AssignEquivString`, `assignToWords`.
- Scan rules & betting strategies (`L134-166`, `L172-174`): `IsScanRule`, `totalScanAssignment`,
  `TotalBettingStrategy`, `IsTotalComputableStrategy`, `TotalBettingStrategy.toKLBettingStrategy`.
- Encodings (`L183-186`): `clopenSet`, `Encoding`, `IsComputableEncoding`, `Encoding.set`,
  `Encoding.seqImage`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal Topology

section LowerSemicomputable

/-- A real-valued function `φ : α → ℝ` on a `Primcodable` domain is lower semicomputable if
there exists a computable function `f : α → ℕ → ℚ` nondecreasing in its second argument with
`φ x = lim_{n → ∞} f x n` for every `x`. -/
def IsLowerSemicomputable {α : Type*} [Primcodable α] (φ : α → ℝ) : Prop :=
  ∃ f : α → ℕ → ℚ, Computable₂ f ∧ (∀ x n, f x n ≤ f x (n + 1)) ∧
    ∀ x, Filter.Tendsto (fun n ↦ (f x n : ℝ)) Filter.atTop (𝓝 (φ x))

/-- Definitional unfolding of `IsLowerSemicomputable`. -/
lemma isLowerSemicomputable_def {α : Type*} [Primcodable α] (φ : α → ℝ) :
    IsLowerSemicomputable φ =
      (∃ f : α → ℕ → ℚ, Computable₂ f ∧ (∀ x n, f x n ≤ f x (n + 1)) ∧
        ∀ x, Filter.Tendsto (fun n ↦ (f x n : ℝ)) Filter.atTop (𝓝 (φ x))) := by rfl

/-- Logical characterization of `IsLowerSemicomputable`. -/
@[simp, grind =]
lemma isLowerSemicomputable_iff {α : Type*} [Primcodable α] {φ : α → ℝ} :
    IsLowerSemicomputable φ ↔
      ∃ f : α → ℕ → ℚ, Computable₂ f ∧ (∀ x n, f x n ≤ f x (n + 1)) ∧
        ∀ x, Filter.Tendsto (fun n ↦ (f x n : ℝ)) Filter.atTop (𝓝 (φ x)) := by rfl

/-- Every lower semicomputable function `φ : α → ℝ` is left-c.e. (`Computability.IsLeftCE`). -/
theorem IsLowerSemicomputable.isLeftCE {α : Type*} [Primcodable α] {φ : α → ℝ}
    (hφ : IsLowerSemicomputable φ) : IsLeftCE φ := by
  obtain ⟨f, hf, hmono, htend⟩ := hφ
  exact isLeftCE_of_tendsto_computable_rat (fun n x ↦ f x n)
    (Computable₂.mk <| hf.comp Computable.snd Computable.fst)
    (fun x ↦ monotone_nat_of_le_succ (hmono x)) htend

end LowerSemicomputable

section FiniteAssignments

/-- A finite assignment is a finite sequence of `(position, bit)` pairs `List (ℕ × Bool)`. -/
abbrev FiniteAssignment := List (ℕ × Bool)

/-- The list of positions assigned by a finite assignment `a`. -/
def assignPos (a : FiniteAssignment) : List ℕ := a.map Prod.fst

/-- Definitional unfolding of `assignPos`. -/
lemma assignPos_def (a : FiniteAssignment) : assignPos a = a.map Prod.fst := by rfl

/-- Membership in `assignPos a`. -/
@[simp, grind =]
lemma mem_assignPos_iff {a : FiniteAssignment} {p : ℕ} :
    p ∈ assignPos a ↔ ∃ v : Bool, (p, v) ∈ a := by
  simp [assignPos, Prod.exists]

/-- Computing `assignPos` is primitive recursive. -/
theorem primrec_assignPos : Primrec assignPos :=
  Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂

/-- The clopen cylinder set `tilde{a}` of binary sequences `α : ℕ → Bool` consistent with all pairs
`(p, v)` in `a`. -/
def assignCyl (a : FiniteAssignment) : Set (ℕ → Bool) :=
  {α : ℕ → Bool | ∀ pb ∈ a, α pb.1 = pb.2}

/-- Definitional unfolding of `assignCyl`. -/
lemma assignCyl_def (a : FiniteAssignment) :
    assignCyl a = {α : ℕ → Bool | ∀ pb ∈ a, α pb.1 = pb.2} := by rfl

/-- Membership characterization for `assignCyl a`. -/
@[simp, grind =]
lemma mem_assignCyl_iff {a : FiniteAssignment} {α : ℕ → Bool} :
    α ∈ assignCyl a ↔ ∀ pb ∈ a, α pb.1 = pb.2 := by rfl

/-- The empty finite assignment determines all of Cantor space. -/
@[simp, grind =]
lemma assignCyl_nil : assignCyl [] = Set.univ := by ext; simp

/-- Concatenating two finite assignments intersects their cylinders. -/
@[simp, grind =]
lemma assignCyl_append (a b : FiniteAssignment) :
    assignCyl (a ++ b) = assignCyl a ∩ assignCyl b := by
  ext α; simp only [mem_assignCyl_iff, Set.mem_inter_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun pb hp ↦ h pb (Or.inl hp), fun pb hp ↦ h pb (Or.inr hp)⟩,
    fun ⟨ha, hb⟩ pb hp ↦ hp.elim (ha pb) (hb pb)⟩

/-- A finite assignment is self-consistent if it assigns at most one bit to every position. -/
def IsSelfConsistent (a : FiniteAssignment) : Prop :=
  ∀ pb₁ ∈ a, ∀ pb₂ ∈ a, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2

/-- Definitional unfolding of `IsSelfConsistent`. -/
lemma isSelfConsistent_def (a : FiniteAssignment) :
    IsSelfConsistent a = ∀ pb₁ ∈ a, ∀ pb₂ ∈ a, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2 := by rfl

/-- Logical characterization of `IsSelfConsistent`. -/
@[simp, grind =]
lemma isSelfConsistent_iff {a : FiniteAssignment} :
    IsSelfConsistent a ↔ ∀ pb₁ ∈ a, ∀ pb₂ ∈ a, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2 := by rfl

/-- Any finite assignment with duplicate-free positions is self-consistent. -/
lemma isSelfConsistent_of_nodup_assignPos {a : FiniteAssignment} (hn : (assignPos a).Nodup) :
    IsSelfConsistent a := by
  intro pb₁ h₁ pb₂ h₂ hfst
  induction a with
  | nil => simp at h₁
  | cons hd tl ih =>
    simp only [assignPos, List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hn.1 ⟨pb₂, h₂', hfst.symm⟩)
    · exact False.elim (hn.1 ⟨pb₁, h₁', hfst⟩)
    · exact ih hn.2 h₁' h₂'

/-- Two finite assignments are consistent if they agree on every shared position. -/
def AssignConsistent (a b : FiniteAssignment) : Prop :=
  ∀ pb₁ ∈ a, ∀ pb₂ ∈ b, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2

/-- Definitional unfolding of `AssignConsistent`. -/
lemma assignConsistent_def (a b : FiniteAssignment) :
    AssignConsistent a b = ∀ pb₁ ∈ a, ∀ pb₂ ∈ b, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2 := by rfl

/-- Logical characterization of `AssignConsistent`. -/
@[simp, grind =]
lemma assignConsistent_iff {a b : FiniteAssignment} :
    AssignConsistent a b ↔ ∀ pb₁ ∈ a, ∀ pb₂ ∈ b, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2 := by rfl

/-- Symmetry of `AssignConsistent`. -/
lemma AssignConsistent.symm {a b : FiniteAssignment} (h : AssignConsistent a b) :
    AssignConsistent b a :=
  fun pb₁ h₁ pb₂ h₂ hfst ↦ (h pb₂ h₂ pb₁ h₁ hfst.symm).symm

/-- Decidable Boolean check for `AssignConsistent`. -/
def assignConsistentBool (a b : FiniteAssignment) : Bool :=
  a.all fun pb₁ ↦ b.all fun pb₂ ↦ !(decide (pb₁.1 = pb₂.1)) || decide (pb₁.2 = pb₂.2)

/-- `assignConsistentBool a b = true` iff `AssignConsistent a b`. -/
@[simp, grind =]
lemma assignConsistentBool_eq_true_iff {a b : FiniteAssignment} :
    assignConsistentBool a b = true ↔ AssignConsistent a b := by
  simp only [assignConsistentBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, assignConsistent_iff]
  constructor
  · intro h pb₁ h₁ pb₂ h₂ hfst
    rcases h pb₁ h₁ pb₂ h₂ with hne | heq
    · exact False.elim (hne hfst)
    · exact heq
  · intro h pb₁ h₁ pb₂ h₂
    by_cases hfst : pb₁.1 = pb₂.1
    · exact Or.inr (h pb₁ h₁ pb₂ h₂ hfst)
    · exact Or.inl hfst

/-- Computing `assignConsistentBool` is primitive recursive. -/
theorem primrec₂_assignConsistentBool : Primrec₂ assignConsistentBool := by
  have h1 : PrimrecRel (fun (pb₂ pb₁ : ℕ × Bool) ↦ pb₁.1 = pb₂.1) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h2 : PrimrecRel (fun (pb₂ pb₁ : ℕ × Bool) ↦ pb₁.2 = pb₂.2) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hrel : PrimrecRel (fun (pb₂ pb₁ : ℕ × Bool) ↦ ¬ (pb₁.1 = pb₂.1 ∧ ¬ pb₁.2 = pb₂.2)) :=
    (h1.and h2.not).not
  have hinner : PrimrecRel (fun (pb₁ : ℕ × Bool) (b : FiniteAssignment) ↦
      ∀ pb₂ ∈ b, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2) :=
    ((PrimrecRel.forall_mem_list hrel).comp Primrec.snd Primrec.fst).of_eq fun _ ↦ by
      simp only [not_and, not_not]
  have houter : PrimrecRel (fun (a b : FiniteAssignment) ↦
      ∀ pb₁ ∈ a, ∀ pb₂ ∈ b, pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2) :=
    PrimrecRel.forall_mem_list hinner
  exact houter.decide.to₂.of_eq fun a b ↦ Bool.eq_iff_iff.mpr <|
    decide_eq_true_iff.trans assignConsistentBool_eq_true_iff.symm

/-- Finite assignment `f` refines `a` if every `(p, v) ∈ a` also belongs to `f`. -/
def AssignRefines (f a : FiniteAssignment) : Prop := ∀ pb ∈ a, pb ∈ f

/-- Definitional unfolding of `AssignRefines`. -/
lemma assignRefines_def (f a : FiniteAssignment) :
    AssignRefines f a = ∀ pb ∈ a, pb ∈ f := by rfl

/-- Logical characterization of `AssignRefines`. -/
@[simp, grind =]
lemma assignRefines_iff {f a : FiniteAssignment} :
    AssignRefines f a ↔ ∀ pb ∈ a, pb ∈ f := by rfl

/-- If `f` refines `a`, then `assignCyl f ⊆ assignCyl a`. -/
lemma AssignRefines.assignCyl_subset {f a : FiniteAssignment} (h : AssignRefines f a) :
    assignCyl f ⊆ assignCyl a :=
  fun _ hα pb hpb ↦ hα pb (h pb hpb)

/-- Transitivity of `AssignRefines`. -/
lemma AssignRefines.trans {f g a : FiniteAssignment}
    (h₁ : AssignRefines f g) (h₂ : AssignRefines g a) : AssignRefines f a :=
  fun pb hpb ↦ h₁ pb (h₂ pb hpb)

/-- Decidable Boolean check for `AssignRefines`. -/
def assignRefinesBool (f a : FiniteAssignment) : Bool :=
  a.all fun pb ↦ decide (pb ∈ f)

/-- `assignRefinesBool f a = true` iff `AssignRefines f a`. -/
@[simp, grind =]
lemma assignRefinesBool_eq_true_iff {f a : FiniteAssignment} :
    assignRefinesBool f a = true ↔ AssignRefines f a := by
  simp [assignRefinesBool, assignRefines_iff]

/-- Computing `assignRefinesBool` is primitive recursive. -/
theorem primrec₂_assignRefinesBool : Primrec₂ assignRefinesBool := by
  have hrel : PrimrecRel (fun (pb : ℕ × Bool) (f : FiniteAssignment) ↦ pb ∈ f) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.snd Primrec.fst).of_eq fun _ ↦ by
      simp only [exists_eq_right]
  have hpred : PrimrecRel (fun (f a : FiniteAssignment) ↦ ∀ pb ∈ a, pb ∈ f) :=
    (PrimrecRel.forall_mem_list hrel).comp Primrec.snd Primrec.fst
  exact hpred.decide.to₂.of_eq fun f a ↦ Bool.eq_iff_iff.mpr <|
    decide_eq_true_iff.trans assignRefinesBool_eq_true_iff.symm

/-- Two finite assignments are equivalent if they contain the exact same `(position, bit)` pairs. -/
def AssignEquiv (f a : FiniteAssignment) : Prop :=
  AssignRefines f a ∧ AssignRefines a f

/-- Definitional unfolding of `AssignEquiv`. -/
lemma assignEquiv_def (f a : FiniteAssignment) :
    AssignEquiv f a = (AssignRefines f a ∧ AssignRefines a f) := by rfl

/-- Logical characterization of `AssignEquiv`. -/
@[simp, grind =]
lemma assignEquiv_iff {f a : FiniteAssignment} :
    AssignEquiv f a ↔ ∀ pb : ℕ × Bool, pb ∈ f ↔ pb ∈ a :=
  ⟨fun ⟨hfa, haf⟩ pb ↦ ⟨fun h ↦ haf pb h, fun h ↦ hfa pb h⟩,
    fun h ↦ ⟨fun pb hb ↦ (h pb).mpr hb, fun pb hb ↦ (h pb).mp hb⟩⟩

/-- Equivalent finite assignments generate identical cylinders. -/
lemma AssignEquiv.assignCyl_eq {f a : FiniteAssignment} (h : AssignEquiv f a) :
    assignCyl f = assignCyl a :=
  Set.Subset.antisymm h.1.assignCyl_subset h.2.assignCyl_subset

/-- If `f` and `a` are self-consistent and `AssignConsistent f a`, then
`assignCyl f ∩ assignCyl a` is nonempty (witnessed by setting `f` then `a`, `false` elsewhere). -/
lemma AssignConsistent.nonempty_inter {f a : FiniteAssignment}
    (hf : IsSelfConsistent f) (ha : IsSelfConsistent a) (hfa : AssignConsistent f a) :
    (assignCyl f ∩ assignCyl a).Nonempty := by
  classical
  let α : ℕ → Bool := fun p ↦
    if h : ∃ v, (p, v) ∈ f then h.choose
    else if g : ∃ v, (p, v) ∈ a then g.choose
    else false
  refine ⟨α, ?_, ?_⟩
  · intro pb hpb
    have hex : ∃ v, (pb.1, v) ∈ f := ⟨pb.2, hpb⟩
    simp only [α, hex, ↓reduceDIte]
    exact hf (pb.1, hex.choose) hex.choose_spec pb hpb rfl
  · intro pb hpb
    have hex : ∃ v, (pb.1, v) ∈ a := ⟨pb.2, hpb⟩
    dsimp only [α]
    split_ifs with hfex
    · exact hfa (pb.1, hfex.choose) hfex.choose_spec pb hpb rfl
    · exact ha (pb.1, hex.choose) hex.choose_spec pb hpb rfl

/-- If two self-consistent assignments `f, a` are inconsistent, their cylinders are disjoint. -/
lemma disjoint_assignCyl_of_not_assignConsistent {f a : FiniteAssignment}
    (hnot : ¬ AssignConsistent f a) : Disjoint (assignCyl f) (assignCyl a) := by
  rw [Set.disjoint_left]
  intro α hαf hαa
  simp only [AssignConsistent, not_forall] at hnot
  obtain ⟨pb₁, h₁, pb₂, h₂, hfst, hne⟩ := hnot
  have e₁ := hαf pb₁ h₁
  have e₂ := hαa pb₂ h₂
  rw [hfst] at e₁
  exact hne (e₁.symm.trans e₂)

/-- The canonical finite assignment `[(0, s[0]), ..., (|s|-1, s[|s|-1])]` for a word `s`. -/
def stringAssign (s : List Bool) : FiniteAssignment :=
  List.ofFn fun i : Fin s.length ↦ ((i : ℕ), s[i])

/-- Length of `stringAssign s`. -/
@[simp, grind =]
lemma length_stringAssign (s : List Bool) : (stringAssign s).length = s.length := by
  simp [stringAssign]

/-- Membership in `stringAssign s`. -/
@[simp, grind =]
lemma mem_stringAssign_iff {s : List Bool} {p : ℕ} {v : Bool} :
    (p, v) ∈ stringAssign s ↔ ∃ h : p < s.length, s[p] = v := by
  simp only [stringAssign, List.mem_ofFn, Fin.exists_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨p, h, rfl⟩

/-- `assignPos (stringAssign s)` equals `List.range s.length`. -/
lemma assignPos_stringAssign (s : List Bool) :
    assignPos (stringAssign s) = List.range s.length := by
  apply List.ext_getElem
  · simp [assignPos]
  · intro i hi₁ hi₂
    simp [assignPos, stringAssign]

/-- `stringAssign s` has duplicate-free positions and is self-consistent. -/
lemma nodup_assignPos_stringAssign (s : List Bool) : (assignPos (stringAssign s)).Nodup := by
  rw [assignPos_stringAssign]; exact List.nodup_range

/-- `assignCyl (stringAssign s)` equals `PiNat.wordCylinder s`. -/
@[simp, grind =]
lemma assignCyl_stringAssign (s : List Bool) :
    assignCyl (stringAssign s) = PiNat.wordCylinder s := by
  ext α
  simp only [mem_assignCyl_iff, PiNat.mem_wordCylinder_iff, Prod.forall, mem_stringAssign_iff]
  exact ⟨fun h i hi ↦ h i (s[i]) ⟨hi, rfl⟩, fun h p v ⟨hp, hv⟩ ↦ hv ▸ h p hp⟩

/-- Finite assignment `f` is equivalent to string `s` (`L99`) if `f` and `stringAssign s`
are equivalent finite assignments. -/
def AssignEquivString (f : FiniteAssignment) (s : List Bool) : Prop :=
  AssignEquiv f (stringAssign s)

/-- Definitional unfolding of `AssignEquivString`. -/
lemma assignEquivString_def (f : FiniteAssignment) (s : List Bool) :
    AssignEquivString f s = AssignEquiv f (stringAssign s) := by rfl

/-- If `AssignEquivString f s`, then `assignCyl f = PiNat.wordCylinder s`. -/
lemma AssignEquivString.assignCyl_eq {f : FiniteAssignment} {s : List Bool}
    (h : AssignEquivString f s) : assignCyl f = PiNat.wordCylinder s :=
  (AssignEquiv.assignCyl_eq h).trans (assignCyl_stringAssign s)

/-- Maximum position index plus one occurring in a finite assignment (or `0` if empty). -/
def assignMaxPosSucc (a : FiniteAssignment) : ℕ :=
  a.foldr (fun pb acc ↦ max (pb.1 + 1) acc) 0

/-- Every position in `a` is strictly below `assignMaxPosSucc a`. -/
lemma lt_assignMaxPosSucc {a : FiniteAssignment} {pb : ℕ × Bool} (h : pb ∈ a) :
    pb.1 < assignMaxPosSucc a := by
  induction a with
  | nil => simp at h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih htl) (le_max_right _ _)

/-- Computing `assignMaxPosSucc` is primitive recursive. -/
theorem primrec_assignMaxPosSucc : Primrec assignMaxPosSucc :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- List of all binary strings of length `assignMaxPosSucc a` consistent with finite assignment
`a`. -/
def assignToWords (a : FiniteAssignment) : List (List Bool) :=
  (wordsOfLength (assignMaxPosSucc a)).filter (fun w ↦ a.all fun pb ↦ w[pb.1]? == some pb.2)

/-- Membership characterization for `assignToWords a`. -/
@[simp, grind =]
lemma mem_assignToWords_iff {a : FiniteAssignment} {w : List Bool} :
    w ∈ assignToWords a ↔ w.length = assignMaxPosSucc a ∧ ∀ pb ∈ a, w[pb.1]? = some pb.2 := by
  simp [assignToWords, mem_wordsOfLength]

/-- Computing `assignToWords` is primitive recursive. -/
theorem primrec_assignToWords : Primrec assignToWords := by
  have hmem : PrimrecRel (fun (pb : ℕ × Bool) (w : List Bool) ↦ w[pb.1]? = some pb.2) :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
  have hpred : PrimrecRel (fun (w : List Bool) (a : FiniteAssignment) ↦
      ∀ pb ∈ a, w[pb.1]? = some pb.2) :=
    (PrimrecRel.forall_mem_list hmem).comp Primrec.snd Primrec.fst
  refine (hpred.listFilter.comp (primrec_wordsOfLength.comp primrec_assignMaxPosSucc)
    Primrec.id).of_eq fun a ↦ ?_
  refine List.filter_congr fun w _ ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [id_eq, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- `assignCyl a` equals the finite union of `PiNat.wordCylinder w` over `w ∈ assignToWords a`. -/
lemma biUnion_assignToWords_wordCylinder (a : FiniteAssignment) :
    (⋃ w ∈ assignToWords a, PiNat.wordCylinder w) = assignCyl a := by
  ext α
  simp only [Set.mem_iUnion, exists_prop, mem_assignToWords_iff, mem_assignCyl_iff]
  constructor
  · rintro ⟨w, ⟨_, hw⟩, hαw⟩ pb hpb
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (hw pb hpb)
    rw [PiNat.mem_wordCylinder_iff.mp hαw pb.1 hlt, hget]
  · intro hα
    refine ⟨prefixWord α (assignMaxPosSucc a), ⟨length_prefixWord _ _, fun pb hpb ↦ ?_⟩,
      prefixWord_self_mem_wordCylinder _ _⟩
    have hlt : pb.1 < (prefixWord α (assignMaxPosSucc a)).length := by
      rw [length_prefixWord]; exact lt_assignMaxPosSucc hpb
    rw [List.getElem?_eq_getElem hlt, getElem_prefixWord, hα pb hpb]

/-- Exact fair-coin measure of `assignCyl a` when `a` has duplicate-free positions. -/
theorem fairCoinMeasure_assignCyl {a : FiniteAssignment} (hn : (assignPos a).Nodup) :
    fairCoinMeasure (assignCyl a) = (2 : ℝ≥0∞)⁻¹ ^ a.length := by
  have hsnd := isSelfConsistent_of_nodup_assignPos hn
  let I : Finset ℕ := (assignPos a).toFinset
  let t : ℕ → Set Bool := fun i ↦ {b : Bool | ∀ pb ∈ a, pb.1 = i → b = pb.2}
  have hpi : assignCyl a = Set.pi (I : Set ℕ) t := by
    ext X; simp only [assignCyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, I, assignPos, t,
      List.mem_toFinset, List.mem_map]
    exact ⟨fun hX i _ pb hpb hfst ↦ hfst ▸ hX pb hpb,
      fun hX pb hpb ↦ hX pb.1 ⟨pb, hpb, rfl⟩ pb hpb rfl⟩
  rw [fairCoinMeasure_def, hpi, MeasureTheory.Measure.infinitePi_pi _
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : (∏ i ∈ I, fairCoinBitMeasure (t i)) = ∏ _i ∈ I, (2 : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have hti : t pb.1 = {pb.2} := by
      ext b; simp only [t, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hb ↦ hb pb hpb rfl,
        fun hb pb' hpb' hfst ↦ hb.trans (hsnd pb hpb pb' hpb' hfst.symm)⟩
    rw [hti, fairCoinBitMeasure_singleton]
  rw [hprod, Finset.prod_const, List.toFinset_card_of_nodup hn, assignPos, List.length_map]

/-- Every `assignCyl a` is clopen in Cantor space `ℕ → Bool`. -/
lemma isClopen_assignCyl (a : FiniteAssignment) : IsClopen (assignCyl a) := by
  rw [← biUnion_assignToWords_wordCylinder a]
  exact (List.finite_toSet _).isClopen_biUnion
    fun (w : List Bool) _ ↦ PiNat.isClopen_wordCylinder w

/-- Every `assignCyl a` is open in Cantor space `ℕ → Bool`. -/
lemma isOpen_assignCyl (a : FiniteAssignment) : IsOpen (assignCyl a) :=
  (isClopen_assignCyl a).isOpen

/-- Every `assignCyl a` is measurable in Cantor space `ℕ → Bool`. -/
lemma measurableSet_assignCyl (a : FiniteAssignment) : MeasurableSet (assignCyl a) := by
  rw [← biUnion_assignToWords_wordCylinder a]
  exact MeasurableSet.biUnion (List.finite_toSet _).countable
    fun (w : List Bool) _ ↦ PiNat.measurableSet_wordCylinder w

end FiniteAssignments

section Encodings

/-- Clopen subset of Cantor space represented by a finite list of basic cylinder prefixes. -/
def clopenSet (L : List (List Bool)) : Set (ℕ → Bool) :=
  ⋃ σ ∈ L, PiNat.wordCylinder σ

/-- Definitional unfolding of `clopenSet`. -/
lemma clopenSet_def (L : List (List Bool)) :
    clopenSet L = ⋃ σ ∈ L, PiNat.wordCylinder σ := by rfl

/-- Membership characterization for `clopenSet L`. -/
@[simp, grind =]
lemma mem_clopenSet_iff {L : List (List Bool)} {α : ℕ → Bool} :
    α ∈ clopenSet L ↔ ∃ σ ∈ L, α ∈ PiNat.wordCylinder σ := by
  simp [clopenSet]

/-- Every `clopenSet L` is clopen in `ℕ → Bool`. -/
lemma isClopen_clopenSet (L : List (List Bool)) : IsClopen (clopenSet L) := by
  rw [clopenSet_def]
  exact (List.finite_toSet L).isClopen_biUnion fun (w : List Bool) _ ↦ PiNat.isClopen_wordCylinder w

/-- Every `clopenSet L` is measurable in `ℕ → Bool`. -/
lemma measurableSet_clopenSet (L : List (List Bool)) : MeasurableSet (clopenSet L) :=
  (isClopen_clopenSet L).isOpen.measurableSet

/-- An encoding maps binary strings `List Bool` to clopen sets of sequences (`clopenSet (gen a)`),
preserving uniform Lebesgue measure and the sibling disjoint-splitting relation `E(a) = E(a0) ⊔
E(a1)` (`L183-186`). -/
@[ext]
structure Encoding where
  /-- Generator list producing the clopen union of basic cylinders for each binary string `a`. -/
  gen : List Bool → List (List Bool)
  /-- Measure preservation: `λ(E(ã)) = 2^{-|a|} = λ(ã)`. -/
  measure_eq : ∀ a : List Bool, fairCoinMeasure (clopenSet (gen a)) = (2 : ℝ≥0∞)⁻¹ ^ a.length
  /-- Sibling union preservation: `E(ã) = E(a0̃) ∪ E(a1̃)`. -/
  eq_union_children :
    ∀ a : List Bool, clopenSet (gen a) = clopenSet (gen (a ++ [false])) ∪
      clopenSet (gen (a ++ [true]))
  /-- Sibling disjointness preservation: `E(a0̃)` and `E(a1̃)` are disjoint. -/
  disjoint_children :
    ∀ a : List Bool, Disjoint (clopenSet (gen (a ++ [false]))) (clopenSet (gen (a ++ [true])))

/-- The clopen image `E(ã)` of a binary string `a` under encoding `E`. -/
def Encoding.set (E : Encoding) (a : List Bool) : Set (ℕ → Bool) :=
  clopenSet (E.gen a)

/-- Definitional unfolding of `Encoding.set`. -/
lemma Encoding.set_def (E : Encoding) (a : List Bool) : E.set a = clopenSet (E.gen a) := by rfl

/-- The closed image `E(α) = ⋂ n, E(α[0:n]̃)` of an infinite sequence `α : ℕ → Bool` under `E`. -/
def Encoding.seqImage (E : Encoding) (α : ℕ → Bool) : Set (ℕ → Bool) :=
  ⋂ n : ℕ, E.set (prefixWord α n)

/-- Definitional unfolding of `Encoding.seqImage`. -/
lemma Encoding.seqImage_def (E : Encoding) (α : ℕ → Bool) :
    E.seqImage α = ⋂ n : ℕ, E.set (prefixWord α n) := by rfl

/-- Logical characterization of `β ∈ E.seqImage α`. -/
@[simp, grind =]
lemma Encoding.mem_seqImage_iff {E : Encoding} {α β : ℕ → Bool} :
    β ∈ E.seqImage α ↔ ∀ n : ℕ, β ∈ E.set (prefixWord α n) :=
  Set.mem_iInter

/-- An encoding `E` is computable if `E.gen : List Bool → List (List Bool)` is computable. -/
def IsComputableEncoding (E : Encoding) : Prop := Computable E.gen

/-- Definitional unfolding of `IsComputableEncoding`. -/
lemma isComputableEncoding_def (E : Encoding) :
    IsComputableEncoding E = Computable E.gen := by rfl

/-- Monotonicity of `E.set` under string prefix: `a <+: b → E.set b ⊆ E.set a`. -/
theorem Encoding.set_subset_of_isPrefix (E : Encoding) {a b : List Bool} (h : a <+: b) :
    E.set b ⊆ E.set a := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton u v ih =>
    rw [← List.append_assoc]
    refine Set.Subset.trans ?_ ih
    have hu := E.eq_union_children (a ++ u)
    change E.set (a ++ u) = E.set (a ++ u ++ [false]) ∪ E.set (a ++ u ++ [true]) at hu
    rw [hu]; cases v
    · exact Set.subset_union_left
    · exact Set.subset_union_right

/-- Disjoint binary strings map to disjoint clopen sets under any encoding `E`. -/
theorem Encoding.disjoint_of_disjoint_wordCylinder (E : Encoding) {a b : List Bool}
    (h : Disjoint (PiNat.wordCylinder a) (PiNat.wordCylinder b)) :
    Disjoint (E.set a) (E.set b) := by
  have hex : ∀ x y : List Bool, Disjoint (PiNat.wordCylinder x) (PiNat.wordCylinder y) →
      ∃ p v, p ++ [v] <+: x ∧ p ++ [!v] <+: y := by
    intro x
    induction x with
    | nil =>
      intro y hdisj
      exact False.elim ((PiNat.disjoint_wordCylinder_iff.mp hdisj) (Or.inl List.nil_prefix))
    | cons x₀ xs ih =>
      intro y hdisj
      have hnp := PiNat.disjoint_wordCylinder_iff.mp hdisj
      cases y with
      | nil => exact False.elim (hnp (Or.inr List.nil_prefix))
      | cons y₀ ys =>
        by_cases hxy : x₀ = y₀
        · subst hxy
          have hdisj' : Disjoint (PiNat.wordCylinder xs) (PiNat.wordCylinder ys) := by
            rw [PiNat.disjoint_wordCylinder_iff]
            intro hpref
            exact hnp (hpref.elim (fun h1 ↦ Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩))
              (fun h2 ↦ Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)))
          obtain ⟨p, v, h1, h2⟩ := ih ys hdisj'
          exact ⟨x₀ :: p, v, List.cons_prefix_cons.mpr ⟨rfl, h1⟩,
            List.cons_prefix_cons.mpr ⟨rfl, h2⟩⟩
        · have hy : y₀ = !x₀ := by cases x₀ <;> cases y₀ <;> simp_all
          subst hy
          exact ⟨[], x₀, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
  obtain ⟨p, v, hpv, hpnv⟩ := hex a b h
  refine Disjoint.mono (E.set_subset_of_isPrefix hpv) (E.set_subset_of_isPrefix hpnv) ?_
  cases v
  · exact E.disjoint_children p
  · exact (E.disjoint_children p).symm

/-- Two equal-length strings whose `Encoding.set` images intersect must be equal. -/
theorem Encoding.eq_of_nonempty_inter (E : Encoding) {a b : List Bool} (hlen : a.length = b.length)
    (hne : (E.set a ∩ E.set b).Nonempty) : a = b := by
  by_contra hne_ab
  have hdisj_wc : Disjoint (PiNat.wordCylinder a) (PiNat.wordCylinder b) := by
    rw [PiNat.disjoint_wordCylinder_iff]
    rintro (hab | hba)
    · exact hne_ab (hab.eq_of_length_le hlen.ge)
    · exact hne_ab (hba.eq_of_length_le hlen.le).symm
  exact hne.ne_empty ((E.disjoint_of_disjoint_wordCylinder hdisj_wc).inter_eq)

/-- Every `clopenSet L` with fair-coin measure `1` equals `Set.univ`. -/
lemma clopenSet_eq_univ_of_fairCoinMeasure_eq_one {L : List (List Bool)}
    (hm : fairCoinMeasure (clopenSet L) = 1) : clopenSet L = Set.univ := by
  ext α; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  by_contra hnot
  let N := maxLenList L
  let w := prefixWord α N
  have hdisj : Disjoint (PiNat.wordCylinder w) (clopenSet L) := by
    rw [Set.disjoint_left]
    intro β hβw hβL
    rcases mem_clopenSet_iff.mp hβL with ⟨σ, hσ, hβσ⟩
    have hbw : prefixWord β N = w := by
      simpa [w, length_prefixWord] using mem_wordCylinder_iff_prefixWord.mp hβw
    have hpref : σ <+: w :=
      hbw ▸ (mem_wordCylinder_iff_isPrefix (length_le_maxLenList hσ)).mp hβσ
    exact hnot (mem_clopenSet_iff.mpr ⟨σ, hσ, hpref.wordCylinder_subset
      (prefixWord_self_mem_wordCylinder α N)⟩)
  have hle : fairCoinMeasure (PiNat.wordCylinder w ∪ clopenSet L) ≤ 1 :=
    MeasureTheory.measure_mono (Set.subset_univ _) |>.trans_eq fairCoinMeasure_univ
  rw [MeasureTheory.measure_union hdisj (measurableSet_clopenSet L), hm,
    fairCoinMeasure_wordCylinder] at hle
  have hne : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hlt : 1 < (2 : ℝ≥0∞)⁻¹ ^ w.length + 1 := by
    rw [add_comm]; exact ENNReal.lt_add_right ENNReal.one_ne_top hne
  exact hlt.not_ge hle

/-- Every encoding maps the empty string `[]` to `Set.univ`. -/
@[simp]
theorem Encoding.set_nil_eq_univ (E : Encoding) : E.set [] = Set.univ :=
  clopenSet_eq_univ_of_fairCoinMeasure_eq_one (by simpa [Encoding.set] using E.measure_eq [])

end Encodings

section BettingStrategies

/-- A scan rule `π : List Bool →. ℕ` is prefix-closed on its domain and never queries the same
position twice along any branch (`L134-144`). -/
def IsScanRule (π : List Bool →. ℕ) : Prop :=
  ∀ a : List Bool, (π a).Dom →
    (∀ b : List Bool, b <+: a → (π b).Dom) ∧
      ∀ b : List Bool, ∀ p q : ℕ, b <+: a → b ≠ a → p ∈ π b → q ∈ π a → p ≠ q

/-- Total scan rule condition for a total function `π : List Bool → ℕ`. -/
def IsTotalScanRule (π : List Bool → ℕ) : Prop :=
  ∀ a b : List Bool, b <+: a → b ≠ a → π b ≠ π a

/-- Total scan-rule specialization gives `IsScanRule (fun a ↦ Part.some (π a))`. -/
lemma IsTotalScanRule.isScanRule {π : List Bool → ℕ} (hπ : IsTotalScanRule π) :
    IsScanRule (fun a ↦ Part.some (π a)) := by
  intro a _
  refine ⟨fun _ _ ↦ trivial, fun b p q hba hne hp hq ↦ ?_⟩
  rw [Part.mem_some_iff] at hp hq; subst hp hq
  exact hπ a b hba hne

/-- The finite assignment `fa_π(s)` produced by a total scan rule `π` on string `s` (`L142`). -/
def totalScanAssign (π : List Bool → ℕ) (s : List Bool) : FiniteAssignment :=
  List.ofFn fun i : Fin s.length ↦ (π (s.take i), s[i])

/-- Length of `totalScanAssign π s`. -/
@[simp, grind =]
lemma length_totalScanAssign (π : List Bool → ℕ) (s : List Bool) :
    (totalScanAssign π s).length = s.length := by
  simp [totalScanAssign]

/-- Base case `totalScanAssign π [] = []`. -/
@[simp, grind =]
lemma totalScanAssign_nil (π : List Bool → ℕ) : totalScanAssign π [] = [] := by rfl

/-- Appending one bit `b` to `s` appends `(π s, b)` to `totalScanAssign π s`. -/
@[simp, grind =]
lemma totalScanAssign_append_singleton (π : List Bool → ℕ) (s : List Bool) (b : Bool) :
    totalScanAssign π (s ++ [b]) = totalScanAssign π s ++ [(π s, b)] := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [totalScanAssign]
    rw [List.getElem_ofFn]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [totalScanAssign] using h₁) with hlt | heq
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      simp [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    · subst heq
      rw [List.getElem_append_right (by simp)]
      simp [List.take_append_of_le_length le_rfl]

/-- `assignPos (totalScanAssign π s)` has no duplicate positions when `IsTotalScanRule π`. -/
lemma IsTotalScanRule.nodup_assignPos_totalScanAssign {π : List Bool → ℕ}
    (hπ : IsTotalScanRule π) (s : List Bool) : (assignPos (totalScanAssign π s)).Nodup := by
  induction s using List.reverseRecOn with
  | nil => simp [assignPos]
  | append_singleton s b ih =>
    rw [totalScanAssign_append_singleton, assignPos, List.map_append, List.map_singleton,
      List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun p hp q hq heq ↦ ?_⟩
    rw [List.mem_singleton] at hq
    simp only [List.mem_map, totalScanAssign, List.mem_ofFn, Fin.exists_iff] at hp
    obtain ⟨pb, ⟨i, hi, heq'⟩, hpb⟩ := hp
    have htake : s.take i <+: s := List.take_prefix i s
    have hne : s.take i ≠ s := fun heq'' ↦ by
      have hlen := congr_arg List.length heq''
      rw [List.length_take, Nat.min_eq_left hi.le] at hlen; omega
    have hpos : π (s.take i) = π s := ((congr_arg Prod.fst heq').trans hpb).trans (heq.trans hq)
    exact hπ s (s.take i) htake hne hpos

/-- Computability of `totalScanAssign π` when `π : List Bool → ℕ` is computable. -/
theorem computable_totalScanAssign {π : List Bool → ℕ} (hπ : Computable π) :
    Computable (totalScanAssign π) := by
  have htake : Computable (fun q : List Bool × (ℕ × FiniteAssignment) ↦
      q.1.take q.2.1) :=
    Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd) Computable.fst
  have hget : Computable (fun q : List Bool × (ℕ × FiniteAssignment) ↦
      q.1.getD q.2.1 false) :=
    (Primrec.list_getD false).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ (fun (s : List Bool) (acc : ℕ × FiniteAssignment) ↦
      acc.2 ++ [(π (s.take acc.1), s.getD acc.1 false)]) :=
    Computable₂.mk <| Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      ((hπ.comp htake).pair hget)
  refine (Computable.nat_rec (Computable.list_length)
    (Computable.const ([] : FiniteAssignment)) hstep).of_eq fun s ↦ ?_
  suffices ∀ k : ℕ, k ≤ s.length →
      Nat.rec ([] : FiniteAssignment)
        (fun i acc ↦ acc ++ [(π (s.take i), s.getD i false)]) k = totalScanAssign π (s.take k) by
    simpa using this s.length le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < s.length := hk
    have heq : s.take (k + 1) = s.take k ++ [s[k]] := List.take_succ_eq_append_getElem hlt
    dsimp only; rw [ih (Nat.le_of_succ_le hk), heq, totalScanAssign_append_singleton,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- A total nonmonotonic betting strategy `A = (π, μ)` over rational probability measures
(`L146-166`). -/
@[ext]
structure TotalBettingStrategy where
  /-- Total scan rule choosing the next bit index to inspect from history string `s`. -/
  scan : List Bool → ℕ
  /-- Total rational probability measure on the queried outcome tree. -/
  meas : List Bool → ℚ
  /-- Read-once property along every branch. -/
  isTotalScanRule : IsTotalScanRule scan
  /-- Unit root mass `μ(ε) = 1`. -/
  meas_nil : meas [] = 1
  /-- Nonnegativity `0 ≤ μ(s)`. -/
  meas_nonneg : ∀ s : List Bool, 0 ≤ meas s
  /-- Sibling conservation `μ(a) = μ(a0) + μ(a1)`. -/
  meas_add : ∀ a : List Bool, meas a = meas (a ++ [false]) + meas (a ++ [true])

/-- Capital `dot{μ}(s) = 2^{|s|} μ(s)` of a `TotalBettingStrategy` after `|s|` bets (`L158`). -/
def TotalBettingStrategy.capital (A : TotalBettingStrategy) (s : List Bool) : ℚ :=
  (2 : ℚ) ^ s.length * A.meas s

/-- Definitional unfolding of `TotalBettingStrategy.capital`. -/
lemma TotalBettingStrategy.capital_def (A : TotalBettingStrategy) (s : List Bool) :
    A.capital s = (2 : ℚ) ^ s.length * A.meas s := by rfl

/-- Total computability predicate on `TotalBettingStrategy` (`L151`). -/
def IsTotalComputableStrategy (A : TotalBettingStrategy) : Prop :=
  Computable A.scan ∧ Computable A.meas

/-- Definitional unfolding of `IsTotalComputableStrategy`. -/
lemma isTotalComputableStrategy_def (A : TotalBettingStrategy) :
    IsTotalComputableStrategy A = (Computable A.scan ∧ Computable A.meas) := by rfl

/-- A `TotalBettingStrategy` wins on `α : ℕ → Bool` (`L155-160`) if there is an outcome path
`σ : ℕ → Bool` matching `α` on every scanned finite assignment along which `capital` is
unbounded. -/
def TotalBettingStrategy.WinsOn (A : TotalBettingStrategy) (α : ℕ → Bool) : Prop :=
  ∃ σ : ℕ → Bool,
    (∀ n : ℕ, α ∈ assignCyl (totalScanAssign A.scan (prefixWord σ n))) ∧
      ∀ B : ℚ, ∃ n : ℕ, B ≤ A.capital (prefixWord σ n)

/-- Definitional unfolding of `TotalBettingStrategy.WinsOn`. -/
lemma TotalBettingStrategy.winsOn_def (A : TotalBettingStrategy) (α : ℕ → Bool) :
    A.WinsOn α =
      (∃ σ : ℕ → Bool,
        (∀ n : ℕ, α ∈ assignCyl (totalScanAssign A.scan (prefixWord σ n))) ∧
          ∀ B : ℚ, ∃ n : ℕ, B ≤ A.capital (prefixWord σ n)) := by rfl

/-- Canonical outcome path of a total scan rule `π` against sequence `α : ℕ → Bool`. -/
def outcomeString (π : List Bool → ℕ) (α : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => let s := outcomeString π α n; s ++ [α (π s)]

/-- Base case `outcomeString π α 0 = []`. -/
@[simp, grind =]
lemma outcomeString_zero (π : List Bool → ℕ) (α : ℕ → Bool) :
    outcomeString π α 0 = [] := by rfl

/-- Step equation for `outcomeString`. -/
@[simp, grind =]
lemma outcomeString_succ (π : List Bool → ℕ) (α : ℕ → Bool) (n : ℕ) :
    outcomeString π α (n + 1) = outcomeString π α n ++ [α (π (outcomeString π α n))] := by rfl

/-- Length of `outcomeString π α n` is `n`. -/
@[simp, grind =]
lemma length_outcomeString (π : List Bool → ℕ) (α : ℕ → Bool) (n : ℕ) :
    (outcomeString π α n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [outcomeString, ih]

/-- Every `α` lies in `assignCyl (totalScanAssign π (outcomeString π α n))`. -/
lemma mem_assignCyl_totalScanAssign_outcomeString (π : List Bool → ℕ) (α : ℕ → Bool) (n : ℕ) :
    α ∈ assignCyl (totalScanAssign π (outcomeString π α n)) := by
  induction n with
  | zero => simp [outcomeString]
  | succ n ih =>
    simp only [outcomeString, totalScanAssign_append_singleton, assignCyl_append,
      Set.mem_inter_iff, mem_assignCyl_iff, List.mem_singleton]
    refine ⟨ih, fun pb hpb ↦ by subst hpb; rfl⟩

/-- Uniqueness of compatible outcome strings for a given `π` and `α`. -/
lemma eq_outcomeString_of_mem_assignCyl {π : List Bool → ℕ} {α : ℕ → Bool} {s : List Bool}
    (hs : α ∈ assignCyl (totalScanAssign π s)) :
    s = outcomeString π α s.length := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih =>
    rw [totalScanAssign_append_singleton, assignCyl_append, Set.mem_inter_iff] at hs
    have hlast : α (π s) = b := hs.2 (π s, b) (List.mem_singleton_self _)
    simp only [List.length_append, List.length_singleton, outcomeString]
    rw [← ih hs.1, hlast]

/-- Simplified `WinsOn` characterization using `outcomeString`. -/
theorem TotalBettingStrategy.winsOn_iff_outcomeString {A : TotalBettingStrategy} {α : ℕ → Bool} :
    A.WinsOn α ↔ ∀ B : ℚ, ∃ n : ℕ, B ≤ A.capital (outcomeString A.scan α n) := by
  rw [winsOn_def]
  refine ⟨fun ⟨σ, hcyl, hunb⟩ B ↦ ?_, fun hunb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hunb B
    have heq := eq_outcomeString_of_mem_assignCyl (hcyl n)
    rw [length_prefixWord] at heq
    exact ⟨n, heq ▸ hn⟩
  · let σ : ℕ → Bool := fun n ↦ α (A.scan (outcomeString A.scan α n))
    have hpref : ∀ n : ℕ, prefixWord σ n = outcomeString A.scan α n := fun n ↦ by
      induction n with
      | zero => rw [prefixWord_zero, outcomeString_zero]
      | succ n ih => rw [prefixWord_succ, outcomeString_succ, ih]
    exact ⟨σ, fun n ↦ hpref n ▸ mem_assignCyl_totalScanAssign_outcomeString A.scan α n,
      fun B ↦ let ⟨n, hn⟩ := hunb B; ⟨n, (hpref n).symm ▸ hn⟩⟩

private def klMatchHistory (π : List Bool → ℕ) (h : FiniteAssignment) : Option (List Bool) :=
  let s := h.map Prod.snd
  if h = totalScanAssign π s then some s else none

private lemma computable_klMatchHistory {π : List Bool → ℕ} (hπ : Computable π) :
    Computable (klMatchHistory π) := by
  have hs : Computable (fun h : FiniteAssignment ↦ h.map Prod.snd) :=
    (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp
  have hcond : Computable (fun h : FiniteAssignment ↦
      decide (h = totalScanAssign π (h.map Prod.snd))) :=
    Primrec.eq.decide.to_comp.comp Computable.id ((computable_totalScanAssign hπ).comp hs)
  refine (Computable.cond hcond (Computable.option_some.comp hs)
    (Computable.const (none : Option (List Bool)))).of_eq fun h ↦ ?_
  dsimp only [klMatchHistory]
  split_ifs with heq
  · simp only [decide_eq_true heq, Bool.cond_true]
  · simp only [decide_eq_false heq, Bool.cond_false]

private lemma klMatchHistory_totalScanAssign (π : List Bool → ℕ) (s : List Bool) :
    klMatchHistory π (totalScanAssign π s) = some s := by
  have hs : (totalScanAssign π s).map Prod.snd = s := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp [totalScanAssign]
  rw [klMatchHistory, hs]
  split_ifs with heq
  · rfl
  · exact absurd rfl heq

private def klBetBit (μ : List Bool → ℚ) (s : List Bool) : Bool :=
  let m := μ s
  let m0 := μ (s ++ [false])
  let m1 := μ (s ++ [true])
  if m = 0 then false else if m1 ≤ m0 then false else true

private def klBetFrac (μ : List Bool → ℚ) (s : List Bool) : ℚ :=
  let m := μ s
  let m0 := μ (s ++ [false])
  let m1 := μ (s ++ [true])
  if m = 0 then 0 else if m1 ≤ m0 then (m0 - m1) / m else (m1 - m0) / m

private lemma computable_klBetBit {μ : List Bool → ℚ} (hμ : Computable μ) :
    Computable (klBetBit μ) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hle_iff : ∀ a b : ℚ, fle (a, b) = true ↔ a ≤ b := fun a b ↦
    Eq.to_iff (congr_fun heq (a, b)).symm
  have hm0 : Computable (fun s : List Bool ↦ μ (s ++ [false])) :=
    hμ.comp (Computable.list_concat.comp Computable.id (Computable.const false))
  have hm1 : Computable (fun s : List Bool ↦ μ (s ++ [true])) :=
    hμ.comp (Computable.list_concat.comp Computable.id (Computable.const true))
  have hz1 : Computable (fun s : List Bool ↦ fle (μ s, 0)) :=
    hfle.comp (hμ.pair (Computable.const (0 : ℚ)))
  have hz2 : Computable (fun s : List Bool ↦ fle (0, μ s)) :=
    hfle.comp ((Computable.const (0 : ℚ)).pair hμ)
  have hm_eq0 : Computable (fun s : List Bool ↦ fle (μ s, 0) && fle (0, μ s)) :=
    Primrec.and.to_comp.comp hz1 hz2
  have hle : Computable (fun s : List Bool ↦ fle (μ (s ++ [true]), μ (s ++ [false]))) :=
    hfle.comp (hm1.pair hm0)
  refine (Computable.cond hm_eq0 (Computable.const false)
    (Computable.cond hle (Computable.const false) (Computable.const true))).of_eq fun s ↦ ?_
  have h0 : fle (μ s, 0) = true ∧ fle (0, μ s) = true ↔ μ s = 0 := by
    rw [hle_iff, hle_iff, le_antisymm_iff]
  by_cases hm : μ s = 0
  · obtain ⟨hf1, hf2⟩ := h0.mpr hm
    rw [hf1, hf2]; simp [klBetBit, hm]
  · have hfalse : (fle (μ s, 0) && fle (0, μ s)) = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        simp only [Bool.and_eq_true] at h
        exact hm (h0.mp h)
    by_cases hl : μ (s ++ [true]) ≤ μ (s ++ [false])
    · rw [hfalse, (hle_iff _ _).mpr hl]; simp [klBetBit, hm, hl]
    · have hfl : fle (μ (s ++ [true]), μ (s ++ [false])) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hl ((hle_iff _ _).mp h)
      rw [hfalse, hfl]; simp [klBetBit, hm, hl]

private lemma computable_klBetFrac {μ : List Bool → ℚ} (hμ : Computable μ) :
    Computable (klBetFrac μ) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hle_iff : ∀ a b : ℚ, fle (a, b) = true ↔ a ≤ b := fun a b ↦
    Eq.to_iff (congr_fun heq (a, b)).symm
  have hm0 : Computable (fun s : List Bool ↦ μ (s ++ [false])) :=
    hμ.comp (Computable.list_concat.comp Computable.id (Computable.const false))
  have hm1 : Computable (fun s : List Bool ↦ μ (s ++ [true])) :=
    hμ.comp (Computable.list_concat.comp Computable.id (Computable.const true))
  have hz1 : Computable (fun s : List Bool ↦ fle (μ s, 0)) :=
    hfle.comp (hμ.pair (Computable.const (0 : ℚ)))
  have hz2 : Computable (fun s : List Bool ↦ fle (0, μ s)) :=
    hfle.comp ((Computable.const (0 : ℚ)).pair hμ)
  have hm_eq0 : Computable (fun s : List Bool ↦ fle (μ s, 0) && fle (0, μ s)) :=
    Primrec.and.to_comp.comp hz1 hz2
  have hle : Computable (fun s : List Bool ↦ fle (μ (s ++ [true]), μ (s ++ [false]))) :=
    hfle.comp (hm1.pair hm0)
  have h01 : Computable (fun s : List Bool ↦ (μ (s ++ [false]) - μ (s ++ [true])) / μ s) :=
    computable_rat_div.comp (computable_rat_sub.comp hm0 hm1) hμ
  have h10 : Computable (fun s : List Bool ↦ (μ (s ++ [true]) - μ (s ++ [false])) / μ s) :=
    computable_rat_div.comp (computable_rat_sub.comp hm1 hm0) hμ
  refine (Computable.cond hm_eq0 (Computable.const (0 : ℚ))
    (Computable.cond hle h01 h10)).of_eq fun s ↦ ?_
  have h0 : fle (μ s, 0) = true ∧ fle (0, μ s) = true ↔ μ s = 0 := by
    rw [hle_iff, hle_iff, le_antisymm_iff]
  by_cases hm : μ s = 0
  · obtain ⟨hf1, hf2⟩ := h0.mpr hm
    rw [hf1, hf2]; simp [klBetFrac, hm]
  · have hfalse : (fle (μ s, 0) && fle (0, μ s)) = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        simp only [Bool.and_eq_true] at h
        exact hm (h0.mp h)
    by_cases hl : μ (s ++ [true]) ≤ μ (s ++ [false])
    · rw [hfalse, (hle_iff _ _).mpr hl]; simp [klBetFrac, hm, hl]
    · have hfl : fle (μ (s ++ [true]), μ (s ++ [false])) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hl ((hle_iff _ _).mp h)
      rw [hfalse, hfl]; simp [klBetFrac, hm, hl]

/-- Converts a computable `TotalBettingStrategy` into a `Computability.KLBettingStrategy` from
`PaperLib.Computability.AlgorithmicRandomness.KolmogorovLoveland`. -/
noncomputable def TotalBettingStrategy.toKLBettingStrategy (A : TotalBettingStrategy)
    (hA : IsTotalComputableStrategy A) : KLBettingStrategy where
  nextPos h := (klMatchHistory A.scan h).map A.scan
  betBit h := (klMatchHistory A.scan h).map (klBetBit A.meas)
  betFrac h := (klMatchHistory A.scan h).map (klBetFrac A.meas)
  partrec_nextPos := (Computable.option_map (computable_klMatchHistory hA.1)
    (hA.1.comp Computable.snd).to₂).ofOption
  partrec_betBit := (Computable.option_map (computable_klMatchHistory hA.1)
    ((computable_klBetBit hA.2).comp Computable.snd).to₂).ofOption
  partrec_betFrac := (Computable.option_map (computable_klMatchHistory hA.1)
    ((computable_klBetFrac hA.2).comp Computable.snd).to₂).ofOption
  notMem_nextPos h p hp hmem := by
    simp only [Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    dsimp only [klMatchHistory] at hs
    split_ifs at hs with heq
    · obtain rfl := Option.some.inj hs
      have hmem' : A.scan (h.map Prod.snd) ∈
          assignPos (totalScanAssign A.scan (h.map Prod.snd)) := by
        simpa only [assignPos] using (show A.scan (h.map Prod.snd) ∈
          (totalScanAssign A.scan (h.map Prod.snd)).map Prod.fst from by rwa [← heq])
      have hnodup := A.isTotalScanRule.nodup_assignPos_totalScanAssign (h.map Prod.snd ++ [false])
      rw [totalScanAssign_append_singleton, assignPos, List.map_append, List.map_singleton,
        List.nodup_append] at hnodup
      exact hnodup.2.2 _ hmem' _ (List.mem_singleton_self _) rfl
  betFrac_mem_Icc h q hq := by
    simp only [Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff] at hq
    obtain ⟨s, -, rfl⟩ := hq
    dsimp only [klBetFrac]
    have hnn0 := A.meas_nonneg (s ++ [false])
    have hnn1 := A.meas_nonneg (s ++ [true])
    have madd := A.meas_add s
    split_ifs with hm0 hle
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨div_nonneg (sub_nonneg.mpr hle) (A.meas_nonneg s), ?_⟩
      rw [div_le_one (lt_of_le_of_ne (A.meas_nonneg s) (Ne.symm hm0)), madd]
      linarith
    · refine ⟨div_nonneg (sub_nonneg.mpr (not_le.mp hle).le) (A.meas_nonneg s), ?_⟩
      rw [div_le_one (lt_of_le_of_ne (A.meas_nonneg s) (Ne.symm hm0)), madd]
      linarith

private lemma klStep_eq (A : TotalBettingStrategy) (s : List Bool) (b : Bool) :
    A.capital (s ++ [b]) =
      if b = klBetBit A.meas s then (1 + klBetFrac A.meas s) * A.capital s
      else (1 - klBetFrac A.meas s) * A.capital s := by
  have hmadd := A.meas_add s
  rw [TotalBettingStrategy.capital_def, TotalBettingStrategy.capital_def, List.length_append,
    List.length_singleton, pow_succ']
  dsimp only [klBetBit, klBetFrac]
  by_cases hm0 : A.meas s = 0
  · have hz0 : A.meas (s ++ [false]) = 0 := by
      linarith [A.meas_nonneg (s ++ [false]), A.meas_nonneg (s ++ [true])]
    have hz1 : A.meas (s ++ [true]) = 0 := by
      linarith [A.meas_nonneg (s ++ [false]), A.meas_nonneg (s ++ [true])]
    simp only [hm0, ↓reduceIte, mul_zero]
    cases b <;> simp [hz0, hz1]
  · simp only [hm0, ↓reduceIte]
    by_cases hle : A.meas (s ++ [true]) ≤ A.meas (s ++ [false])
    · cases b <;> simp [hle] <;> field_simp [hm0] <;> linarith
    · cases b <;> simp [hle] <;> field_simp [hm0] <;> linarith

/-- Step-`k` execution state of `A.toKLBettingStrategy hA` on `α` agrees exactly with
`(totalScanAssign A.scan (outcomeString A.scan α k), A.capital (outcomeString A.scan α k))`. -/
theorem TotalBettingStrategy.toKLBettingStrategy_state (A : TotalBettingStrategy)
    (hA : IsTotalComputableStrategy A) (α : ℕ → Bool) (k : ℕ) :
    (totalScanAssign A.scan (outcomeString A.scan α k),
      A.capital (outcomeString A.scan α k)) ∈ (A.toKLBettingStrategy hA).state α k := by
  induction k with
  | zero => simp [TotalBettingStrategy.capital, outcomeString, A.meas_nil]
  | succ k ih =>
    let s := outcomeString A.scan α k
    have hmatch : klMatchHistory A.scan (totalScanAssign A.scan s) = some s :=
      klMatchHistory_totalScanAssign A.scan s
    refine KLBettingStrategy.mem_state_succ_iff.mpr ⟨totalScanAssign A.scan s, A.capital s,
      A.scan s, klBetBit A.meas s, klBetFrac A.meas s, ih,
      by simp [toKLBettingStrategy, hmatch], by simp [toKLBettingStrategy, hmatch],
      by simp [toKLBettingStrategy, hmatch], ?_, ?_⟩
    · simp only [outcomeString_succ, totalScanAssign_append_singleton, s]
    · rw [outcomeString_succ]
      simpa only [s] using klStep_eq A s (α (A.scan s))

/-- If a total computable betting strategy `A` wins on `α`, then `α` is not Kolmogorov–Loveland
random (`¬ Computability.IsKolmogorovLovelandRandom α`). -/
theorem TotalBettingStrategy.WinsOn.not_isKolmogorovLovelandRandom {A : TotalBettingStrategy}
    (hA : IsTotalComputableStrategy A) {α : ℕ → Bool} (hw : A.WinsOn α) :
    ¬ IsKolmogorovLovelandRandom α := by
  rw [not_isKolmogorovLovelandRandom_iff]
  refine ⟨A.toKLBettingStrategy hA, KLBettingStrategy.succeedsOn_iff.mpr fun B ↦ ?_⟩
  obtain ⟨n, hn⟩ := TotalBettingStrategy.winsOn_iff_outcomeString.mp hw B
  exact ⟨n, _, _, A.toKLBettingStrategy_state hA α n, hn⟩

end BettingStrategies

end Papers.arxiv_2610_13585
