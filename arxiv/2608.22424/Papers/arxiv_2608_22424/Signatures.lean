module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2608_22424.Defs

import Mathlib.Tactic.Ring

/-!
# Concrete Algebraic Signatures, Freezification Tables, and Syntactic Preorder Examples

This module defines the concrete first-order algebraic languages studied in Patrick Cégielski and
Irène Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`,
proves every entry of Figure `\label{fig-freez}` characterizing $\mathrm{Frz}(\mathcal{A})$ and
$\mathrm{Frz}^*(\mathcal{A})$ over `ℕ`, `ℕ+`, and `List α`, and formalizes Example 2.9 on the
syntactic preorder of `{9}` in $\langle \mathbb{N}; \mathrm{Suc} \rangle$.

## Main declarations

- `Papers.arxiv_2608_22424.succLanguage`, `Papers.arxiv_2608_22424.appendLanguage`,
  `Papers.arxiv_2608_22424.addLanguage`, `Papers.arxiv_2608_22424.mulLanguage`,
  `Papers.arxiv_2608_22424.addMulLanguage`, `Papers.arxiv_2608_22424.addGroupLanguage`:
  algebraic languages $\langle A; \mathrm{Suc} \rangle$, $\langle \Sigma^*; \cdot \rangle$,
  $\langle A; + \rangle$, $\langle A; \times \rangle$, $\langle A; +, \times \rangle$, and
  $\langle A; +, -, 0 \rangle$ with canonical `FirstOrder.Language.Structure` instances.
- `Papers.arxiv_2608_22424.algFreezeSet_succLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeClosure_succLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeSet_addLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeClosure_addLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeSet_mulLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeClosure_mulLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeClosure_mulLanguage_pnat`,
  `Papers.arxiv_2608_22424.algFreezeSet_addMulLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeClosure_addMulLanguage_nat`,
  `Papers.arxiv_2608_22424.algFreezeSet_appendLanguage_list`,
  `Papers.arxiv_2608_22424.algFreezeClosure_appendLanguage_list`.
- `Papers.arxiv_2608_22424.syntacticPreorder_succLanguage_singleton_nine_iff`,
  `Papers.arxiv_2608_22424.not_syntacticPreorder_succLanguage_nine_zero_ten`,
  `Papers.arxiv_2608_22424.leftSection_syntacticPreorder_succLanguage_nine`,
  `Papers.arxiv_2608_22424.rightSection_syntacticPreorder_succLanguage_nine`.

## Source correspondence

- Figure `\label{fig-freez}` (`FuturTCSrevArxiv.tex`, lines 433–454):
  `algFreezeSet_succLanguage_nat`, `algFreezeClosure_succLanguage_nat`,
  `algFreezeSet_addLanguage_nat`, `algFreezeClosure_addLanguage_nat`,
  `algFreezeSet_mulLanguage_nat`, `algFreezeClosure_mulLanguage_nat`,
  `algFreezeSet_addMulLanguage_nat`, `algFreezeClosure_addMulLanguage_nat`,
  `algFreezeSet_appendLanguage_list`, `algFreezeClosure_appendLanguage_list`.
- Example 2.9 in Section 2.3 (`FuturTCSrevArxiv.tex`, lines 560–564):
  `syntacticPreorder_succLanguage_singleton_nine_iff`,
  `not_syntacticPreorder_succLanguage_nine_zero_ten`,
  `leftSection_syntacticPreorder_succLanguage_nine`,
  `rightSection_syntacticPreorder_succLanguage_nine`.
- Lemma `\label{NX}` item 1 (`FuturTCSrevArxiv.tex`, line 2014):
  `algFreezeClosure_mulLanguage_pnat`.

## Formalization Notes

- In Example 2.9 of Section 2.3 (`FuturTCSrevArxiv.tex`, lines 560–564,
  `arXiv:2608.22424v1`), for $\mathcal{N} = \langle \mathbb{N}; \mathrm{Suc} \rangle$ and
  $L = \{9\}$, the left section $M_k = \{n \mid n \le_L k\}$ does not equal $\mathbb{N}$ when
  $k \ge 10$: taking $\gamma(x) = x + 9 \in \mathrm{Frz}^*(\mathcal{N})$ gives $\gamma(0) = 9 \in L$
  and $\gamma(10) = 19 \notin L$, so $0 \not\le_L 10$
  (`not_syntacticPreorder_succLanguage_nine_zero_ten`). In fact
  $x \le_{\{9\}} y \iff (10 \le x \lor x = y)$, so $M_k = \{n \mid 10 \le n\}$ for $k \ge 10$ and
  $\{k\} \cup \{n \mid 10 \le n\}$ for $k \le 9$
  (`leftSection_syntacticPreorder_succLanguage_nine`), whereas the right section
  $\{n \mid k \le_L n\}$ equals $\mathbb{N}$ for $k \ge 10$ and $\{k\}$ for $k \le 9$
  (`rightSection_syntacticPreorder_succLanguage_nine`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Concrete algebraic languages -/

section ConcreteLanguages

/-- Function symbols of `succLanguage` (a single unary operation `op`). -/
inductive SuccFunc : ℕ → Type
  /-- The unary successor symbol. -/
  | op : SuccFunc 1

/-- Algebraic language $\langle A; \mathrm{Suc} \rangle$ with one unary operation. -/
@[expose] def succLanguage : Language.{0, 0} :=
  { Functions := SuccFunc, Relations := fun _ ↦ Empty }

/-- `succLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicSuccLanguage : succLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `succLanguage`-structure on `ℕ` interpreting `op` as `Nat.succ`. -/
instance instSuccLanguageStructureNat : succLanguage.Structure ℕ where
  funMap
    | .op, x => Nat.succ (x 0)
  RelMap r := r.elim

@[simp]
theorem succLanguage_funMap_op (x : Fin 1 → ℕ) :
    Structure.funMap (L := succLanguage) SuccFunc.op x = (x 0).succ := rfl

/-- Function symbols of `appendLanguage` (a single binary concatenation operation `op`). -/
inductive AppendFunc : ℕ → Type
  /-- The binary word-concatenation symbol. -/
  | op : AppendFunc 2

/-- Algebraic language $\langle \Sigma^*; \cdot \rangle$ with one binary concatenation operation. -/
@[expose] def appendLanguage : Language.{0, 0} :=
  { Functions := AppendFunc, Relations := fun _ ↦ Empty }

/-- `appendLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicAppendLanguage : appendLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `appendLanguage`-structure on `List α` interpreting `op` as `List.append`. -/
instance instAppendLanguageStructureList (α : Type*) : appendLanguage.Structure (List α) where
  funMap
    | .op, x => x 0 ++ x 1
  RelMap r := r.elim

@[simp]
theorem appendLanguage_funMap_op {α : Type*} (x : Fin 2 → List α) :
    Structure.funMap (L := appendLanguage) AppendFunc.op x = x 0 ++ x 1 := rfl

/-- Function symbols of `addLanguage` (a single binary operation `add`). -/
inductive AddOpFunc : ℕ → Type
  /-- The binary addition symbol `+`. -/
  | add : AddOpFunc 2

/-- Algebraic language $\langle A; + \rangle$ with a single binary addition operation. -/
@[expose] def addLanguage : Language.{0, 0} :=
  { Functions := AddOpFunc, Relations := fun _ ↦ Empty }

/-- `addLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicAddLanguage : addLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `addLanguage`-structure on any type with `[Add A]`. -/
instance instAddLanguageStructure (A : Type*) [Add A] : addLanguage.Structure A where
  funMap
    | .add, x => x 0 + x 1
  RelMap r := r.elim

@[simp]
theorem addLanguage_funMap_add {A : Type*} [Add A] (x : Fin 2 → A) :
    Structure.funMap (L := addLanguage) AddOpFunc.add x = x 0 + x 1 := rfl

/-- Function symbols of `mulLanguage` (a single binary operation `mul`). -/
inductive MulOpFunc : ℕ → Type
  /-- The binary multiplication symbol `*`. -/
  | mul : MulOpFunc 2

/-- Algebraic language $\langle A; \times \rangle$ with a single binary multiplication operation. -/
@[expose] def mulLanguage : Language.{0, 0} :=
  { Functions := MulOpFunc, Relations := fun _ ↦ Empty }

/-- `mulLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicMulLanguage : mulLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `mulLanguage`-structure on any type with `[Mul A]`. -/
instance instMulLanguageStructure (A : Type*) [Mul A] : mulLanguage.Structure A where
  funMap
    | .mul, x => x 0 * x 1
  RelMap r := r.elim

@[simp]
theorem mulLanguage_funMap_mul {A : Type*} [Mul A] (x : Fin 2 → A) :
    Structure.funMap (L := mulLanguage) MulOpFunc.mul x = x 0 * x 1 := rfl

/-- Function symbols of `addMulLanguage` (two binary operations `add` and `mul`). -/
inductive AddMulFunc : ℕ → Type
  /-- The binary addition symbol `+`. -/
  | add : AddMulFunc 2
  /-- The binary multiplication symbol `*`. -/
  | mul : AddMulFunc 2

/-- Algebraic language $\langle A; +, \times \rangle$ with two binary operations. -/
@[expose] def addMulLanguage : Language.{0, 0} :=
  { Functions := AddMulFunc, Relations := fun _ ↦ Empty }

/-- `addMulLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicAddMulLanguage : addMulLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `addMulLanguage`-structure on any type with `[Add A] [Mul A]`. -/
instance instAddMulLanguageStructure (A : Type*) [Add A] [Mul A] : addMulLanguage.Structure A where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap r := r.elim

@[simp]
theorem addMulLanguage_funMap_add {A : Type*} [Add A] [Mul A] (x : Fin 2 → A) :
    Structure.funMap (L := addMulLanguage) AddMulFunc.add x = x 0 + x 1 := rfl

@[simp]
theorem addMulLanguage_funMap_mul {A : Type*} [Add A] [Mul A] (x : Fin 2 → A) :
    Structure.funMap (L := addMulLanguage) AddMulFunc.mul x = x 0 * x 1 := rfl

/-- Function symbols of `addGroupLanguage` (`0`, unary `-`, and binary `+`). -/
inductive AddGroupFunc : ℕ → Type
  /-- The nullary identity symbol `0`. -/
  | zero : AddGroupFunc 0
  /-- The unary negation symbol `-`. -/
  | neg : AddGroupFunc 1
  /-- The binary addition symbol `+`. -/
  | add : AddGroupFunc 2

/-- Algebraic language $\langle A; +, -, 0 \rangle$ of additive groups. -/
@[expose] def addGroupLanguage : Language.{0, 0} :=
  { Functions := AddGroupFunc, Relations := fun _ ↦ Empty }

/-- `addGroupLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicAddGroupLanguage : addGroupLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `addGroupLanguage`-structure on any type with `[Zero A] [Neg A] [Add A]`. -/
instance instAddGroupLanguageStructure (A : Type*) [Zero A] [Neg A] [Add A] :
    addGroupLanguage.Structure A where
  funMap
    | .zero, _ => 0
    | .neg, x => -(x 0)
    | .add, x => x 0 + x 1
  RelMap r := r.elim

@[simp]
theorem addGroupLanguage_funMap_zero {A : Type*} [Zero A] [Neg A] [Add A] (x : Fin 0 → A) :
    Structure.funMap (L := addGroupLanguage) AddGroupFunc.zero x = 0 := rfl

@[simp]
theorem addGroupLanguage_funMap_neg {A : Type*} [Zero A] [Neg A] [Add A] (x : Fin 1 → A) :
    Structure.funMap (L := addGroupLanguage) AddGroupFunc.neg x = -(x 0) := rfl

@[simp]
theorem addGroupLanguage_funMap_add {A : Type*} [Zero A] [Neg A] [Add A] (x : Fin 2 → A) :
    Structure.funMap (L := addGroupLanguage) AddGroupFunc.add x = x 0 + x 1 := rfl

end ConcreteLanguages

/-! ### Freezification tables on `ℕ`, `ℕ+`, and `List α` -/

section FreezificationTables

/-- On $\langle \mathbb{N}; \mathrm{Suc} \rangle$, the 1-freezifications reduce to `x ↦ x + 1`. -/
theorem algFreezeSet_succLanguage_nat :
    algFreezeSet succLanguage ℕ = { fun x : ℕ ↦ x + 1 } := by
  ext g
  simp only [mem_algFreezeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, f, i, c, rfl⟩
    cases f
    fin_cases i
    funext x
    simp
  · rintro rfl
    refine ⟨1, SuccFunc.op, 0, fun _ ↦ 0, ?_⟩
    funext x
    simp

/-- On $\langle \mathbb{N}; \mathrm{Suc} \rangle$, the composition closure $\mathrm{Frz}^*$ consists
of all translations `x ↦ x + n`. -/
theorem algFreezeClosure_succLanguage_nat :
    algFreezeClosure succLanguage ℕ = { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ x + n } := by
  ext γ
  simp only [mem_algFreezeClosure_iff, Set.mem_ofPred_eq]
  constructor
  · intro hγ
    induction hγ with
    | id => exact ⟨0, by funext x; simp⟩
    | of_mem hg =>
      rw [algFreezeSet_succLanguage_nat, Set.mem_singleton_iff] at hg
      exact ⟨1, hg⟩
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, rfl⟩
      rcases ih₂ with ⟨n₂, rfl⟩
      exact ⟨n₂ + n₁, by funext x; simp [Nat.add_assoc]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero =>
      have hid : (fun x : ℕ ↦ x + 0) = id := by funext x; simp
      rw [hid]
      exact FreezeClosure.id
    | succ n ih =>
      have hcomp : (fun x : ℕ ↦ x + (n + 1)) = (fun y ↦ y + 1) ∘ (fun x ↦ x + n) := by
        funext x; simp [Nat.add_assoc]
      rw [hcomp]
      refine FreezeClosure.comp (FreezeClosure.of_mem ?_) ih
      rw [algFreezeSet_succLanguage_nat]
      rfl

/-- On $\langle \mathbb{N}; + \rangle$, the 1-freezifications are the translations `x ↦ x + n`. -/
theorem algFreezeSet_addLanguage_nat :
    algFreezeSet addLanguage ℕ = { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ x + n } := by
  ext g
  simp only [mem_algFreezeSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, f, i, c, rfl⟩
    cases f
    fin_cases i
    · exact ⟨c 1, by funext x; simp⟩
    · exact ⟨c 0, by funext x; simp [Nat.add_comm]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨2, AddOpFunc.add, 0, fun _ ↦ n, ?_⟩
    funext x; simp

/-- On $\langle \mathbb{N}; + \rangle$, the composition closure $\mathrm{Frz}^*$ consists of all
translations `x ↦ x + n`. -/
theorem algFreezeClosure_addLanguage_nat :
    algFreezeClosure addLanguage ℕ = { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ x + n } := by
  ext γ
  constructor
  · intro hγ
    rw [mem_algFreezeClosure_iff] at hγ
    induction hγ with
    | id => exact ⟨0, by funext x; simp⟩
    | of_mem hg => simpa [algFreezeSet_addLanguage_nat] using hg
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, rfl⟩
      rcases ih₂ with ⟨n₂, rfl⟩
      exact ⟨n₂ + n₁, by funext x; simp [Nat.add_assoc]⟩
  · intro hγ
    apply subset_algFreezeClosure
    rwa [algFreezeSet_addLanguage_nat]

/-- On $\langle \mathbb{N}; \times \rangle$, the 1-freezifications are the homotheties
`x ↦ n * x`. -/
theorem algFreezeSet_mulLanguage_nat :
    algFreezeSet mulLanguage ℕ = { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ n * x } := by
  ext g
  simp only [mem_algFreezeSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, f, i, c, rfl⟩
    cases f
    fin_cases i
    · exact ⟨c 1, by funext x; simp [Nat.mul_comm]⟩
    · exact ⟨c 0, by funext x; simp⟩
  · rintro ⟨n, rfl⟩
    refine ⟨2, MulOpFunc.mul, 1, fun _ ↦ n, ?_⟩
    funext x; simp

/-- On $\langle \mathbb{N}; \times \rangle$, $\mathrm{Frz}^*$ coincides with $\mathrm{Frz}$ and
equals the set of homotheties `x ↦ n * x`. -/
theorem algFreezeClosure_mulLanguage_nat :
    algFreezeClosure mulLanguage ℕ = { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ n * x } := by
  ext γ
  constructor
  · intro hγ
    rw [mem_algFreezeClosure_iff] at hγ
    induction hγ with
    | id => exact ⟨1, by funext x; simp⟩
    | of_mem hg => simpa [algFreezeSet_mulLanguage_nat] using hg
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, rfl⟩
      rcases ih₂ with ⟨n₂, rfl⟩
      exact ⟨n₁ * n₂, by funext x; simp [Nat.mul_assoc]⟩
  · intro hγ
    apply subset_algFreezeClosure
    rwa [algFreezeSet_mulLanguage_nat]

/-- On $\langle \mathbb{N} \setminus \{0\}; \times \rangle$ (`ℕ+`), $\mathrm{Frz}^*$ equals the set
of positive homotheties `x ↦ a * x` (`a : ℕ+`). -/
theorem algFreezeClosure_mulLanguage_pnat :
    algFreezeClosure mulLanguage ℕ+ = { γ : ℕ+ → ℕ+ | ∃ a : ℕ+, γ = fun x ↦ a * x } := by
  have hfrz : algFreezeSet mulLanguage ℕ+ = { γ : ℕ+ → ℕ+ | ∃ a : ℕ+, γ = fun x ↦ a * x } := by
    ext g
    simp only [mem_algFreezeSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, f, i, c, rfl⟩
      cases f
      fin_cases i
      · exact ⟨c 1, by funext x; simp [mul_comm]⟩
      · exact ⟨c 0, by funext x; simp⟩
    · rintro ⟨a, rfl⟩
      refine ⟨2, MulOpFunc.mul, 1, fun _ ↦ a, ?_⟩
      funext x; simp
  ext γ
  constructor
  · intro hγ
    rw [mem_algFreezeClosure_iff] at hγ
    induction hγ with
    | id => exact ⟨1, by funext x; simp⟩
    | of_mem hg => rwa [← hfrz]
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, rfl⟩
      rcases ih₂ with ⟨a₂, rfl⟩
      exact ⟨a₁ * a₂, by funext x; simp [mul_assoc]⟩
  · intro hγ
    apply subset_algFreezeClosure
    rwa [hfrz]

/-- On $\langle \mathbb{N}; +, \times \rangle$, the 1-freezifications are the translations and
homotheties. -/
theorem algFreezeSet_addMulLanguage_nat :
    algFreezeSet addMulLanguage ℕ =
      { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ x + n } ∪
        { γ : ℕ → ℕ | ∃ n : ℕ, γ = fun x ↦ n * x } := by
  ext g
  simp only [mem_algFreezeSet_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, f, i, c, rfl⟩
    cases f with
    | add =>
      fin_cases i
      · exact Or.inl ⟨c 1, by funext x; simp⟩
      · exact Or.inl ⟨c 0, by funext x; simp [Nat.add_comm]⟩
    | mul =>
      fin_cases i
      · exact Or.inr ⟨c 1, by funext x; simp [Nat.mul_comm]⟩
      · exact Or.inr ⟨c 0, by funext x; simp⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨2, AddMulFunc.add, 0, fun _ ↦ n, by funext x; simp⟩
    · exact ⟨2, AddMulFunc.mul, 1, fun _ ↦ n, by funext x; simp⟩

/-- On $\langle \mathbb{N}; +, \times \rangle$, $\mathrm{Frz}^*$ consists of all affine maps
`x ↦ n * x + p` (`n p : ℕ`). -/
theorem algFreezeClosure_addMulLanguage_nat :
    algFreezeClosure addMulLanguage ℕ =
      { γ : ℕ → ℕ | ∃ n p : ℕ, γ = fun x ↦ n * x + p } := by
  ext γ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hγ
    rw [mem_algFreezeClosure_iff] at hγ
    induction hγ with
    | id => exact ⟨1, 0, by funext x; simp⟩
    | of_mem hg =>
      rw [algFreezeSet_addMulLanguage_nat] at hg
      rcases hg with ⟨p, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨1, p, by funext x; simp⟩
      · exact ⟨n, 0, by funext x; simp⟩
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, p₁, rfl⟩
      rcases ih₂ with ⟨n₂, p₂, rfl⟩
      exact ⟨n₁ * n₂, n₁ * p₂ + p₁, by funext x; simp only [Function.comp_apply]; ring⟩
  · rintro ⟨n, p, rfl⟩
    have hcomp : (fun x : ℕ ↦ n * x + p) = (fun y ↦ y + p) ∘ (fun x ↦ n * x) := rfl
    rw [hcomp]
    apply comp_mem_algFreezeClosure
    · apply subset_algFreezeClosure
      rw [algFreezeSet_addMulLanguage_nat]
      exact Or.inl ⟨p, rfl⟩
    · apply subset_algFreezeClosure
      rw [algFreezeSet_addMulLanguage_nat]
      exact Or.inr ⟨n, rfl⟩

/-- On $\langle \Sigma^*; \cdot \rangle$ (`List α`), the 1-freezifications are the left and right
concatenations `x ↦ u ++ x` and `x ↦ x ++ v`. -/
theorem algFreezeSet_appendLanguage_list {α : Type*} :
    algFreezeSet appendLanguage (List α) =
      { γ : List α → List α | ∃ u : List α, γ = fun x ↦ u ++ x } ∪
        { γ : List α → List α | ∃ v : List α, γ = fun x ↦ x ++ v } := by
  ext g
  simp only [mem_algFreezeSet_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, f, i, c, rfl⟩
    cases f
    fin_cases i
    · exact Or.inr ⟨c 1, by funext x; simp⟩
    · exact Or.inl ⟨c 0, by funext x; simp⟩
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨2, AppendFunc.op, 1, fun _ ↦ u, by funext x; simp⟩
    · exact ⟨2, AppendFunc.op, 0, fun _ ↦ v, by funext x; simp⟩

/-- On $\langle \Sigma^*; \cdot \rangle$ (`List α`), $\mathrm{Frz}^*$ consists of all two-sided
concatenations `x ↦ u ++ x ++ v`. -/
theorem algFreezeClosure_appendLanguage_list {α : Type*} :
    algFreezeClosure appendLanguage (List α) =
      { γ : List α → List α | ∃ u v : List α, γ = fun x ↦ u ++ x ++ v } := by
  ext γ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hγ
    rw [mem_algFreezeClosure_iff] at hγ
    induction hγ with
    | id => exact ⟨[], [], by funext x; simp⟩
    | of_mem hg =>
      rw [algFreezeSet_appendLanguage_list] at hg
      rcases hg with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · exact ⟨u, [], by funext x; simp⟩
      · exact ⟨[], v, by funext x; simp⟩
    | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨u₁, v₁, rfl⟩
      rcases ih₂ with ⟨u₂, v₂, rfl⟩
      exact ⟨u₁ ++ u₂, v₂ ++ v₁, by funext x; simp [List.append_assoc]⟩
  · rintro ⟨u, v, rfl⟩
    have hcomp : (fun x : List α ↦ u ++ x ++ v) = (fun y ↦ y ++ v) ∘ (fun x ↦ u ++ x) := rfl
    rw [hcomp]
    apply comp_mem_algFreezeClosure
    · apply subset_algFreezeClosure
      rw [algFreezeSet_appendLanguage_list]
      exact Or.inr ⟨v, rfl⟩
    · apply subset_algFreezeClosure
      rw [algFreezeSet_appendLanguage_list]
      exact Or.inl ⟨u, rfl⟩

end FreezificationTables

/-! ### Syntactic preorder of `{9}` in $\langle \mathbb{N}; \mathrm{Suc} \rangle$ -/

section ExampleNine

/-- Exact characterization of the syntactic preorder of `{9}` on
$\langle \mathbb{N}; \mathrm{Suc} \rangle$: `x ≤_{9} y` holds iff `10 ≤ x` or `x = y`. -/
theorem syntacticPreorder_succLanguage_singleton_nine_iff (x y : ℕ) :
    syntacticPreorder succLanguage ({9} : Set ℕ) x y ↔ 10 ≤ x ∨ x = y := by
  rw [syntacticPreorder_iff, algFreezeClosure_succLanguage_nat]
  constructor
  · intro h
    by_cases hx : 10 ≤ x
    · exact Or.inl hx
    · right
      have h9 : x + (9 - x) = 9 := by omega
      have hy : y + (9 - x) = 9 :=
        h (fun z ↦ z + (9 - x)) ⟨9 - x, rfl⟩ (Set.mem_singleton_iff.mpr h9)
      omega
  · rintro (hx | rfl) γ ⟨n, rfl⟩ hgx
    · dsimp only at hgx
      rw [Set.mem_singleton_iff] at hgx
      omega
    · exact hgx

/-- Disproof of the literal left-section claim `M_{10} = ℕ` in Section 2.3:
`0 ≤_{9} 10` does not hold in $\langle \mathbb{N}; \mathrm{Suc} \rangle$. -/
theorem not_syntacticPreorder_succLanguage_nine_zero_ten :
    ¬ syntacticPreorder succLanguage ({9} : Set ℕ) 0 10 := by
  rw [syntacticPreorder_succLanguage_singleton_nine_iff]
  omega

/-- Exact value of the left section `M_k = {n | n ≤_{9} k}` in
$\langle \mathbb{N}; \mathrm{Suc} \rangle$. -/
theorem leftSection_syntacticPreorder_succLanguage_nine (k : ℕ) :
    { n : ℕ | syntacticPreorder succLanguage ({9} : Set ℕ) n k } =
      if 10 ≤ k then { n : ℕ | 10 ≤ n } else {k} ∪ { n : ℕ | 10 ≤ n } := by
  ext n
  simp only [Set.mem_ofPred_eq, syntacticPreorder_succLanguage_singleton_nine_iff]
  split_ifs with hk <;> simp <;> omega

/-- Exact value of the right section `{n | k ≤_{9} n}` in
$\langle \mathbb{N}; \mathrm{Suc} \rangle$, matching the piecewise formula in Section 2.3. -/
theorem rightSection_syntacticPreorder_succLanguage_nine (k : ℕ) :
    { n : ℕ | syntacticPreorder succLanguage ({9} : Set ℕ) k n } =
      if 10 ≤ k then Set.univ else {k} := by
  ext n
  simp only [Set.mem_ofPred_eq, syntacticPreorder_succLanguage_singleton_nine_iff]
  split_ifs with hk <;> simp [hk]
  omega

end ExampleNine

end Papers.arxiv_2608_22424
