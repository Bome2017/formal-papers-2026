module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Fervari, Santiago Figueira, Gabriel
   Goren-Roig, and Leonardo Torres, "Basic Model Theory for Path Predicate Modal Logic",
   arXiv:2607.20183 (v1), https://arxiv.org/abs/2607.20183 (published in EPTCS 449, 2026,
   pp. 89-105, doi:10.4204/EPTCS.449.6). Original paper copyright (c) 2026 Raul Fervari, Santiago
   Figueira, Gabriel Goren-Roig, and Leonardo Torres, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics

/-!
# Path Predicate Modal Logic: Foundations, Standard Translation, and Bisimulation

Syntax, valuation semantics, modal debt, debt normalization, standard translation into first-order
logic, and bisimulation invariance for Path Predicate Modal Logic ($\mathsf{PPML}$). Every
signature $\sigma$ with distinguished binary accessibility relation $E$ embeds canonically as a
relational `FirstOrder.Language` (`PPML.Signature.toLanguage`), so $\sigma$-structures are directly
Mathlib `FirstOrder.Language.Structure` instances. Because the standard translation maps atomic
relations of arity exceeding the context length to $\bot$, adequacy of the standard translation
(`PPML.Formula.satisfies_iff_realize_standardTranslation`) holds unconditionally for every formula
$\varphi$ and valuation $s$ of matching length $|s| = |\overline{x}| \ge 1$, generalizing the
$\mathrm{debt}(\varphi) + 1 \le |\overline{x}|$ condition stated in Proposition 5.

## Main declarations

- `PPML.Signature`, `PPML.Signature.toLanguage`, `PPML.Signature.instIsRelationalToLanguage`,
  `PPML.Signature.instCountableSymbolsToLanguage`, `PPML.Signature.edgeRel`,
  `PPML.Signature.nonModalRel`, `PPML.Edge`, `PPML.RelInterp`, `PPML.mkStructure`.
- `PPML.Valuation`, `PPML.valLen`, `PPML.valLast`, `PPML.valSnoc`, `PPML.valSingleton`,
  `PPML.valOfListSnoc`, `PPML.valLastK`, `PPML.valToTuple`, `PPML.valLastTuple`,
  `PPML.valOfTuple`, `PPML.valMap`.
- `PPML.Formula`, `PPML.Formula.bot`, `PPML.Formula.or`, `PPML.Formula.imp`, `PPML.Formula.iff`,
  `PPML.Formula.box`, `PPML.Formula.conjList`, `PPML.Formula.Satisfies`,
  `PPML.Formula.extension`, `PPML.Formula.IsSatisfiable`, `PPML.Equiv`.
- `PPML.exampleSignature`, `PPML.exampleFormula`, `PPML.exampleModel`,
  `PPML.exampleModel_satisfies_zero`, `PPML.exampleModel_not_satisfies_two`.
- `PPML.Formula.debt`, `PPML.Formula.normalize`, `PPML.EquivAt`, `PPML.Formula.debt_normalize_le`,
  `PPML.Formula.satisfies_normalize_iff`, `PPML.Formula.exists_debt_le_satisfies_iff`,
  `PPML.equiv_iff_equivAt`.
- `PPML.Formula.standardTranslation`, `PPML.Formula.satisfies_iff_realize_standardTranslation`,
  `PPML.Formula.satisfies_iff_realize_standardTranslation_val`.
- `PPML.IsBisimulation`, `PPML.Bisimilar`, `PPML.IsBisimulation.satisfies_iff`,
  `PPML.Bisimilar.equiv`.

## Source correspondence

- Source paper: `arXiv:2607.20183v1` (`content.tex`, Section 2).
- Preliminaries, syntax, and semantics (`content.tex:146-195`): `PPML.Signature`,
  `PPML.Signature.toLanguage`, `PPML.Valuation`, `PPML.Formula`, `PPML.Formula.Satisfies`,
  `PPML.Formula.extension`, `PPML.Formula.IsSatisfiable`, `PPML.Equiv`.
- Example 1 (`content.tex:196-219`): `PPML.exampleSignature`,
  `PPML.exampleFormula`, `PPML.exampleModel`, `PPML.exampleModel_satisfies_zero`,
  `PPML.exampleModel_not_satisfies_two`.
- Definition 2 (`content.tex:229-255`): `PPML.Formula.debt`.
- Debt normalization (`content.tex:265-287`) and Lemma 3 (`content.tex:288-301`):
  `PPML.Formula.normalize`, `PPML.EquivAt`, `PPML.Formula.debt_normalize_le`,
  `PPML.Formula.satisfies_normalize_iff`, `PPML.Formula.exists_debt_le_satisfies_iff`,
  `PPML.equiv_iff_equivAt`.
- Definition 4 (`content.tex:346-362`): `PPML.Formula.standardTranslation`.
- Proposition 5 (`content.tex:369-378`):
  `PPML.Formula.satisfies_iff_realize_standardTranslation`,
  `PPML.Formula.satisfies_iff_realize_standardTranslation_val`.
- Definition 6 (`content.tex:454-467`):
  `PPML.IsBisimulation`, `PPML.Bisimilar`.
- Theorem 7 (`content.tex:476-483`):
  `PPML.IsBisimulation.satisfies_iff`, `PPML.Bisimilar.equiv`.
-/

@[expose] public section

universe u w w₁ w₂ w₃

namespace Papers.arxiv_2607_20183

namespace PPML

open FirstOrder

/-! ### Relational Signatures and First-Order Structures -/

/-- A relational first-order signature for $\mathsf{PPML}$ consisting of non-modal relation symbols
$\bar{\sigma} = \sigma \setminus \{E\}$ and a positive arity assignment. -/
structure Signature : Type (u + 1) where
  /-- The type $\bar{\sigma} = \sigma \setminus \{E\}$ of non-modal relation symbols. -/
  NonModal : Type u
  /-- The arity assigned to each non-modal relation symbol. -/
  arity : NonModal → ℕ
  /-- Every non-modal relation symbol has positive arity. -/
  arity_pos : ∀ R, 0 < arity R

namespace Signature

/-- Every non-modal relation symbol has nonzero arity. -/
theorem arity_ne_zero (σ : Signature.{u}) (R : σ.NonModal) : σ.arity R ≠ 0 :=
  Nat.ne_of_gt (σ.arity_pos R)
/-- Every non-modal relation symbol has arity at least $1$. -/
theorem one_le_arity (σ : Signature.{u}) (R : σ.NonModal) : 1 ≤ σ.arity R := σ.arity_pos R

/-- The canonical relational `FirstOrder.Language` associated to `σ`, with distinguished binary
relation `E` and each non-modal symbol `R` at arity `σ.arity R`. -/
def toLanguage (σ : Signature.{u}) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations n := ULift.{u} (PLift (n = 2)) ⊕ {R : σ.NonModal // σ.arity R = n}

lemma toLanguage_functions (σ : Signature.{u}) (n : ℕ) : σ.toLanguage.Functions n = PEmpty := rfl
lemma toLanguage_relations (σ : Signature.{u}) (n : ℕ) :
    σ.toLanguage.Relations n =
      (ULift.{u} (PLift (n = 2)) ⊕ {R : σ.NonModal // σ.arity R = n}) := rfl

/-- The first-order language of any $\mathsf{PPML}$ signature is purely relational. -/
instance instIsRelationalToLanguage (σ : Signature.{u}) : σ.toLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- If `σ.NonModal` is countable, `σ.toLanguage` has countably many symbols. -/
instance instCountableSymbolsToLanguage (σ : Signature.{u}) [Countable σ.NonModal] :
    Countable σ.toLanguage.Symbols := by
  change Countable
    ((Σ _ : ℕ, PEmpty) ⊕ (Σ n : ℕ, ULift.{u} (PLift (n = 2)) ⊕ {R : σ.NonModal // σ.arity R = n}))
  infer_instance

/-- The distinguished binary accessibility relation symbol $E$ in `σ.toLanguage`. -/
def edgeRel (σ : Signature.{u}) : σ.toLanguage.Relations 2 := Sum.inl ⟨⟨rfl⟩⟩
lemma edgeRel_def (σ : Signature.{u}) :
    σ.edgeRel = (Sum.inl ⟨⟨rfl⟩⟩ : σ.toLanguage.Relations 2) := rfl
/-- The non-modal relation symbol $R \in \bar{\sigma}$ embedded into `σ.toLanguage`. -/
def nonModalRel (σ : Signature.{u}) (R : σ.NonModal) : σ.toLanguage.Relations (σ.arity R) :=
  Sum.inr ⟨R, rfl⟩
lemma nonModalRel_def (σ : Signature.{u}) (R : σ.NonModal) :
    σ.nonModalRel R = (Sum.inr ⟨R, rfl⟩ : σ.toLanguage.Relations (σ.arity R)) := rfl

end Signature

/-- The accessibility relation $a \prec b$ (interpretation of $E$) in a $\sigma$-structure $A$. -/
def Edge (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A] (a b : A) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := σ.toLanguage) σ.edgeRel ![a, b]
lemma edge_def (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A] (a b : A) :
    Edge σ a b = FirstOrder.Language.Structure.RelMap (L := σ.toLanguage) σ.edgeRel ![a, b] := rfl
/-- The interpretation $R^A$ of $R \in \bar{\sigma}$ in a $\sigma$-structure $A$. -/
def RelInterp (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (R : σ.NonModal) (t : Fin (σ.arity R) → A) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := σ.toLanguage) (σ.nonModalRel R) t
lemma relInterp_def (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (R : σ.NonModal) (t : Fin (σ.arity R) → A) :
    RelInterp σ R t =
      FirstOrder.Language.Structure.RelMap (L := σ.toLanguage) (σ.nonModalRel R) t := rfl

/-- Construct a `σ.toLanguage.Structure A` from an accessibility relation `E` on `A` and
interpretations `I` for all non-modal relation symbols in `σ.NonModal`. -/
@[instance_reducible]
def mkStructure (σ : Signature.{u}) {A : Type w}
    (E : A → A → Prop) (I : ∀ R : σ.NonModal, (Fin (σ.arity R) → A) → Prop) :
    σ.toLanguage.Structure A where
  funMap := fun f ↦ PEmpty.elim f
  RelMap := fun r t ↦ match r with
    | Sum.inl ⟨⟨h⟩⟩ => E (t (Fin.cast h.symm 0)) (t (Fin.cast h.symm 1))
    | Sum.inr ⟨R, h⟩ => I R (t ∘ Fin.cast h)

@[simp] theorem edge_mkStructure (σ : Signature.{u}) {A : Type w}
    (E : A → A → Prop) (I : ∀ R : σ.NonModal, (Fin (σ.arity R) → A) → Prop) (a b : A) :
    @Edge σ A (mkStructure σ E I) a b ↔ E a b := Iff.rfl
@[simp] theorem relInterp_mkStructure (σ : Signature.{u}) {A : Type w}
    (E : A → A → Prop) (I : ∀ R : σ.NonModal, (Fin (σ.arity R) → A) → Prop)
    (R : σ.NonModal) (t : Fin (σ.arity R) → A) :
    @RelInterp σ A (mkStructure σ E I) R t ↔ I R t := Iff.rfl

/-! ### Valuations ($A^+$) -/

/-- A valuation over a domain $A$ is a nonempty finite sequence $s \in A^+$. -/
abbrev Valuation (A : Type w) := {s : List A // s ≠ []}

section Valuations

variable {A : Type w₁} {B : Type w₂} {C : Type w₃}

/-- The length $|s|$ of a valuation $s \in A^+$. -/
def valLen (s : Valuation A) : ℕ := s.1.length
lemma valLen_def (s : Valuation A) : valLen s = s.1.length := rfl
/-- Every valuation has positive length. -/
theorem valLen_pos (s : Valuation A) : 0 < valLen s := List.length_pos_of_ne_nil s.2
/-- Every valuation has length at least $1$. -/
theorem one_le_valLen (s : Valuation A) : 1 ≤ valLen s := valLen_pos s
/-- Every valuation has length $n + 1$ for some $n : \mathbb{N}$. -/
theorem exists_length_eq_succ (s : Valuation A) : ∃ n : ℕ, s.1.length = n + 1 :=
  ⟨s.1.length - 1, by have := valLen_pos s; rw [valLen_def] at this; omega⟩
/-- The last element $\mathrm{last}(s)$ of a valuation $s \in A^+$. -/
def valLast (s : Valuation A) : A := s.1.getLast s.2
lemma valLast_def (s : Valuation A) : valLast s = s.1.getLast s.2 := rfl
/-- Append a single element $a \in A$ to the end of a valuation $s \in A^+$, forming $sa$. -/
def valSnoc (s : Valuation A) (a : A) : Valuation A :=
  ⟨s.1 ++ [a], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])⟩
lemma valSnoc_def (s : Valuation A) (a : A) :
    valSnoc s a = ⟨s.1 ++ [a], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])⟩ := rfl
/-- The singleton valuation $a \in A^+$ of length $1$. -/
def valSingleton (a : A) : Valuation A := ⟨[a], List.cons_ne_nil a []⟩
lemma valSingleton_def (a : A) : valSingleton a = ⟨[a], List.cons_ne_nil a []⟩ := rfl
/-- Form a valuation $u a \in A^+$ by appending a final element $a$ to a possibly empty list $u$. -/
def valOfListSnoc (u : List A) (a : A) : Valuation A :=
  ⟨u ++ [a], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])⟩
lemma valOfListSnoc_def (u : List A) (a : A) :
    valOfListSnoc u a =
      ⟨u ++ [a], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])⟩ := rfl
/-- The suffix $\mathrm{last}_k(s)$ of length $k$ of $s$ when $0 < k \le |s|$, and $s$ otherwise. -/
def valLastK (k : ℕ) (s : Valuation A) : Valuation A :=
  if h : 0 < k ∧ k ≤ s.1.length then
    ⟨s.1.drop (s.1.length - k), fun hnil ↦ by
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hlen; omega⟩
  else s
lemma valLastK_def (k : ℕ) (s : Valuation A) :
    valLastK k s =
      if h : 0 < k ∧ k ≤ s.1.length then
        ⟨s.1.drop (s.1.length - k), fun hnil ↦ by
          have hlen := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at hlen; omega⟩
      else s := rfl
/-- View a valuation $s \in A^+$ as a tuple `Fin s.1.length → A`. -/
def valToTuple (s : Valuation A) : Fin s.1.length → A := fun i ↦ s.1.get i
lemma valToTuple_def (s : Valuation A) : valToTuple s = fun i ↦ s.1.get i := rfl
/-- Extract the last $k$ elements of a valuation $s$ as a tuple `Fin k → A` given $k \le |s|$. -/
def valLastTuple (s : Valuation A) (k : ℕ) (hk : k ≤ s.1.length) : Fin k → A :=
  fun i ↦ s.1.get ⟨s.1.length - k + i.1, by omega⟩
lemma valLastTuple_def (s : Valuation A) (k : ℕ) (hk : k ≤ s.1.length) :
    valLastTuple s k hk = fun i ↦ s.1.get ⟨s.1.length - k + i.1, by omega⟩ := rfl
/-- Convert a nonempty tuple `v : Fin (n + 1) → A` into a valuation of length $n + 1$. -/
def valOfTuple {n : ℕ} (v : Fin (n + 1) → A) : Valuation A := ⟨List.ofFn v, by simp⟩
lemma valOfTuple_def {n : ℕ} (v : Fin (n + 1) → A) : valOfTuple v = ⟨List.ofFn v, by simp⟩ := rfl
/-- Map a function `f : A → B` elementwise over a valuation $s \in A^+$. -/
def valMap (f : A → B) (s : Valuation A) : Valuation B := ⟨s.1.map f, by simp [s.2]⟩
lemma valMap_def (f : A → B) (s : Valuation A) : valMap f s = ⟨s.1.map f, by simp [s.2]⟩ := rfl

@[simp, grind =] theorem coe_valSnoc (s : Valuation A) (a : A) : (valSnoc s a).1 = s.1 ++ [a] := rfl
@[simp, grind =] theorem coe_valSingleton (a : A) : (valSingleton a).1 = [a] := rfl
@[simp, grind =] theorem coe_valOfListSnoc (u : List A) (a : A) :
    (valOfListSnoc u a).1 = u ++ [a] := rfl
@[simp, grind =] theorem coe_valOfTuple {n : ℕ} (v : Fin (n + 1) → A) :
    (valOfTuple v).1 = List.ofFn v := rfl
@[simp, grind =] theorem coe_valMap (f : A → B) (s : Valuation A) :
    (valMap f s).1 = s.1.map f := rfl
@[simp, grind =] theorem valLen_valSnoc (s : Valuation A) (a : A) :
    valLen (valSnoc s a) = valLen s + 1 := by simp [valLen]
@[simp, grind =] theorem valLen_valSingleton (a : A) : valLen (valSingleton a) = 1 := rfl
@[simp, grind =] theorem valLen_valOfListSnoc (u : List A) (a : A) :
    valLen (valOfListSnoc u a) = u.length + 1 := by simp [valLen]
@[simp, grind =] theorem valLen_valOfTuple {n : ℕ} (v : Fin (n + 1) → A) :
    valLen (valOfTuple v) = n + 1 := by simp [valLen]
@[simp, grind =] theorem valLen_valMap (f : A → B) (s : Valuation A) :
    valLen (valMap f s) = valLen s := by simp [valLen]

theorem valLen_valLastK_of_pos_of_le {k : ℕ} {s : Valuation A} (hk0 : 0 < k)
    (hk : k ≤ s.1.length) : valLen (valLastK k s) = k := by
  simp only [valLen, valLastK, hk0, hk, and_self, ↓reduceDIte, List.length_drop]; omega
@[simp] theorem valLastK_zero (s : Valuation A) : valLastK 0 s = s := by simp [valLastK]
theorem valLastK_of_gt {k : ℕ} {s : Valuation A} (hk : s.1.length < k) : valLastK k s = s := by
  have hnot : ¬ (0 < k ∧ k ≤ s.1.length) := by omega
  simp [valLastK, hnot]

@[simp, grind =] theorem valLast_valSnoc (s : Valuation A) (a : A) :
    valLast (valSnoc s a) = a := by simp [valLast, valSnoc]
@[simp, grind =] theorem valLast_valSingleton (a : A) : valLast (valSingleton a) = a := rfl
@[simp, grind =] theorem valLast_valOfListSnoc (u : List A) (a : A) :
    valLast (valOfListSnoc u a) = a := by simp [valLast, valOfListSnoc]
@[simp, grind =] theorem valLast_valOfTuple {n : ℕ} (v : Fin (n + 1) → A) :
    valLast (valOfTuple v) = v (Fin.last n) := by
  simp only [valLast, valOfTuple, List.getLast_eq_getElem, List.length_ofFn, Nat.add_sub_cancel,
    List.getElem_ofFn]; rfl
@[simp, grind =] theorem valLast_valMap (f : A → B) (s : Valuation A) :
    valLast (valMap f s) = f (valLast s) := by simp [valLast, valMap, List.getLast_map]
@[simp] theorem valLast_valLastK (k : ℕ) (s : Valuation A) :
    valLast (valLastK k s) = valLast s := by
  unfold valLastK; split_ifs with h
  · simp only [valLast]; exact List.getLast_drop _
  · rfl

@[simp] theorem valOfListSnoc_nil (a : A) : valOfListSnoc [] a = valSingleton a := rfl
@[simp] theorem valSnoc_inj {s t : Valuation A} {a b : A} :
    valSnoc s a = valSnoc t b ↔ s = t ∧ a = b := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have ⟨hs, hab⟩ := List.append_inj' (congrArg Subtype.val h) rfl
  exact ⟨Subtype.ext hs, List.cons.inj hab |>.1⟩
/-- Appending an element to a fixed valuation is injective. -/
theorem valSnoc_injective (s : Valuation A) : Function.Injective (valSnoc s) :=
  fun _ _ h ↦ (valSnoc_inj.mp h).2

@[simp, grind =] theorem valMap_valSnoc (f : A → B) (s : Valuation A) (a : A) :
    valMap f (valSnoc s a) = valSnoc (valMap f s) (f a) := Subtype.ext (by simp [valMap, valSnoc])
@[simp, grind =] theorem valMap_valSingleton (f : A → B) (a : A) :
    valMap f (valSingleton a) = valSingleton (f a) := rfl
@[simp] theorem valMap_valOfTuple {n : ℕ} (f : A → B) (v : Fin (n + 1) → A) :
    valMap f (valOfTuple v) = valOfTuple (f ∘ v) :=
  Subtype.ext (by simp only [valMap, valOfTuple, List.map_ofFn])
@[simp] theorem valMap_id (s : Valuation A) : valMap id s = s := Subtype.ext (by simp [valMap])
theorem valMap_comp (g : B → C) (f : A → B) (s : Valuation A) :
    valMap g (valMap f s) = valMap (g ∘ f) s := Subtype.ext (by simp [valMap])

@[simp] theorem valToTuple_valOfTuple {n : ℕ} (v : Fin (n + 1) → A)
    (h : n + 1 = (valOfTuple v).1.length := List.length_ofFn.symm) :
    valToTuple (valOfTuple v) ∘ Fin.cast h = v := by
  funext i; simp only [Function.comp_apply, valToTuple, valOfTuple, List.get_eq_getElem,
    List.getElem_ofFn]; congr 1
@[simp] theorem valOfTuple_valToTuple {n : ℕ} (s : Valuation A) (hs : s.1.length = n + 1) :
    valOfTuple (valToTuple s ∘ Fin.cast hs.symm) = s := by
  apply Subtype.ext; refine List.ext_getElem (by simp [hs]) fun i _ _ ↦ ?_
  simp only [valOfTuple, valToTuple, List.getElem_ofFn, Function.comp_apply,
    List.get_eq_getElem, Fin.val_cast]

theorem valLastTuple_eq_of_valToTuple (s : Valuation A) (k : ℕ) (hk : k ≤ s.1.length) (i : Fin k) :
    valLastTuple s k hk i = valToTuple s ⟨s.1.length - k + i.1, by omega⟩ := rfl
/-- The final coordinate of `valLastTuple s k hk` (for `0 < k`) equals `valLast s`. -/
theorem valLastTuple_last (s : Valuation A) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ s.1.length) :
    valLastTuple s k hk ⟨k - 1, by omega⟩ = valLast s := by
  simp only [valLastTuple, valLast, List.get_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
@[simp] theorem valLastTuple_valMap (f : A → B) (s : Valuation A) (k : ℕ)
    (hk : k ≤ (valMap f s).1.length) :
    valLastTuple (valMap f s) k hk = f ∘ valLastTuple s k (by simpa using hk) := by
  funext i; simp [valLastTuple, valMap]
@[simp] theorem valLastTuple_valOfTuple {n : ℕ} (v : Fin (n + 1) → A) (k : ℕ)
    (hk : k ≤ (valOfTuple v).1.length) (i : Fin k) :
    valLastTuple (valOfTuple v) k hk i =
      v ⟨n + 1 - k + i.1, by
        have hlen : (valOfTuple v).1.length = n + 1 := List.length_ofFn; omega⟩ := by
  simp only [valLastTuple, valOfTuple, List.get_eq_getElem, List.getElem_ofFn]; congr 1; simp

@[simp] theorem valSnoc_valOfTuple_eq_valOfTuple_finSnoc {n : ℕ} (v : Fin (n + 1) → A) (a : A) :
    valSnoc (valOfTuple v) a = valOfTuple (Fin.snoc v a) := by
  apply Subtype.ext; refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [valSnoc, valOfTuple, List.getElem_ofFn]
  by_cases h : i < n + 1
  · rw [List.getElem_append_left (by simpa using h)]; simp only [List.getElem_ofFn]
    have hcast : (⟨i, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨i, h⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · have hi_eq : i = n + 1 := by
      have hlen : (valOfTuple (Fin.snoc v a)).1.length = n + 2 := List.length_ofFn; omega
    subst hi_eq; rw [List.getElem_append_right (by simp)]
    have hlast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [hlast, Fin.snoc_last]; simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]

/-- Appending `a` to a valuation `s` of length `n + 1` corresponds to `Fin.snoc` on its tuple. -/
theorem valSnoc_eq_valOfTuple_finSnoc {n : ℕ} (s : Valuation A) (hs : s.1.length = n + 1) (a : A) :
    valSnoc s a = valOfTuple (Fin.snoc (valToTuple s ∘ Fin.cast hs.symm) a) := by
  rw [← valSnoc_valOfTuple_eq_valOfTuple_finSnoc, valOfTuple_valToTuple s hs]

end Valuations

/-! ### Syntax and Valuation Semantics of $\mathsf{PPML}$ -/

/-- Formulas of Path Predicate Modal Logic ($\mathsf{PPML}$) over a signature $\sigma$. -/
inductive Formula (σ : Signature.{u}) : Type u
  /-- The truth constant $\top$. -/
  | top : Formula σ
  /-- An atomic formula $R \in \bar{\sigma}$ (excluding the distinguished edge relation $E$). -/
  | rel (R : σ.NonModal) : Formula σ
  /-- Negation $\neg \varphi$. -/
  | neg (φ : Formula σ) : Formula σ
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula σ) : Formula σ
  /-- Path-extending diamond modality $\Diamond \varphi$. -/
  | dia (φ : Formula σ) : Formula σ

namespace Formula

section Connectives

variable {σ : Signature.{u}}

/-- The falsity constant $\bot := \neg \top$. -/
def bot : Formula σ := .neg .top
lemma bot_def : (bot : Formula σ) = .neg .top := rfl
/-- Disjunction $\varphi \lor \psi := \neg (\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Formula σ) : Formula σ := .neg (.and (.neg φ) (.neg ψ))
lemma or_def (φ ψ : Formula σ) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl
/-- Implication $\varphi \to \psi := (\neg \varphi) \lor \psi$. -/
def imp (φ ψ : Formula σ) : Formula σ := Formula.or (.neg φ) ψ
lemma imp_def (φ ψ : Formula σ) : φ.imp ψ = Formula.or (.neg φ) ψ := rfl
/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : Formula σ) : Formula σ := .and (φ.imp ψ) (ψ.imp φ)
lemma iff_def (φ ψ : Formula σ) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := rfl
/-- Universal box modality $\Box \varphi := \neg \Diamond \neg \varphi$. -/
def box (φ : Formula σ) : Formula σ := .neg (.dia (.neg φ))
lemma box_def (φ : Formula σ) : φ.box = .neg (.dia (.neg φ)) := rfl

/-- Finite conjunction of a list of $\mathsf{PPML}$ formulas. -/
def conjList : List (Formula σ) → Formula σ
  | [] => .top
  | φ :: l => .and φ (conjList l)
@[simp] theorem conjList_nil : (conjList [] : Formula σ) = .top := rfl
@[simp] theorem conjList_cons (φ : Formula σ) (l : List (Formula σ)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

end Connectives

section Semantics

variable {σ : Signature.{u}} {A : Type w} [σ.toLanguage.Structure A]

/-- Valuation satisfaction relation $A, s \models \varphi$ for $\mathsf{PPML}$. -/
def Satisfies (s : Valuation A) : Formula σ → Prop
  | .top => True
  | .rel R => ∃ h : σ.arity R ≤ s.1.length, RelInterp σ R (valLastTuple s (σ.arity R) h)
  | .neg φ => ¬ Satisfies s φ
  | .and φ ψ => Satisfies s φ ∧ Satisfies s ψ
  | .dia φ => ∃ a : A, Edge σ (valLast s) a ∧ Satisfies (valSnoc s a) φ

@[simp, grind =] theorem satisfies_top (s : Valuation A) :
    (Formula.top : Formula σ).Satisfies s ↔ True := Iff.rfl
@[simp, grind =] theorem satisfies_bot (s : Valuation A) :
    (Formula.bot : Formula σ).Satisfies s ↔ False := by simp [bot, Satisfies]
@[simp, grind =] theorem satisfies_rel (R : σ.NonModal) (s : Valuation A) :
    (Formula.rel R).Satisfies s ↔
      ∃ h : σ.arity R ≤ s.1.length, RelInterp σ R (valLastTuple s (σ.arity R) h) := Iff.rfl
@[simp, grind =] theorem satisfies_neg (φ : Formula σ) (s : Valuation A) :
    (Formula.neg φ).Satisfies s ↔ ¬ φ.Satisfies s := Iff.rfl
@[simp, grind =] theorem satisfies_and (φ ψ : Formula σ) (s : Valuation A) :
    (Formula.and φ ψ).Satisfies s ↔ φ.Satisfies s ∧ ψ.Satisfies s := Iff.rfl
@[simp, grind =] theorem satisfies_or (φ ψ : Formula σ) (s : Valuation A) :
    (φ.or ψ).Satisfies s ↔ φ.Satisfies s ∨ ψ.Satisfies s := by
  simp only [or, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_imp (φ ψ : Formula σ) (s : Valuation A) :
    (φ.imp ψ).Satisfies s ↔ (φ.Satisfies s → ψ.Satisfies s) := by
  simp only [imp, satisfies_or, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_iff (φ ψ : Formula σ) (s : Valuation A) :
    (φ.iff ψ).Satisfies s ↔ (φ.Satisfies s ↔ ψ.Satisfies s) := by
  simp only [iff, satisfies_and, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_dia (φ : Formula σ) (s : Valuation A) :
    (Formula.dia φ).Satisfies s ↔
      ∃ a : A, Edge σ (valLast s) a ∧ φ.Satisfies (valSnoc s a) := Iff.rfl
@[simp, grind =] theorem satisfies_box (φ : Formula σ) (s : Valuation A) :
    φ.box.Satisfies s ↔ ∀ a : A, Edge σ (valLast s) a → φ.Satisfies (valSnoc s a) := by simp [box]
@[simp, grind =] theorem satisfies_conjList (l : List (Formula σ)) (s : Valuation A) :
    (conjList l).Satisfies s ↔ ∀ φ ∈ l, φ.Satisfies s := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

variable (A) in
/-- The extension $\llbracket \varphi \rrbracket^A = \{s \in A^+ \mid A, s \models \varphi\}$. -/
def extension (φ : Formula σ) : Set (Valuation A) := {s | φ.Satisfies s}
variable (A) in
lemma extension_def (φ : Formula σ) : φ.extension A = {s | φ.Satisfies s} := rfl

@[simp, grind =] theorem mem_extension_iff (φ : Formula σ) (s : Valuation A) :
    s ∈ φ.extension A ↔ φ.Satisfies s := Iff.rfl
@[simp] theorem extension_top : (Formula.top : Formula σ).extension A = Set.univ := by ext s; simp
@[simp] theorem extension_bot : (Formula.bot : Formula σ).extension A = ∅ := by ext s; simp
@[simp] theorem extension_neg (φ : Formula σ) :
    (Formula.neg φ).extension A = (φ.extension A)ᶜ := by ext s; simp
@[simp] theorem extension_and (φ ψ : Formula σ) :
    (Formula.and φ ψ).extension A = φ.extension A ∩ ψ.extension A := by ext s; simp
@[simp] theorem extension_or (φ ψ : Formula σ) :
    (φ.or ψ).extension A = φ.extension A ∪ ψ.extension A := by ext s; simp
@[simp] theorem extension_conjList (l : List (Formula σ)) :
    (conjList l).extension A = ⋂ φ ∈ l, φ.extension A := by ext s; simp

end Semantics

/-- A $\mathsf{PPML}$-formula $\varphi$ is satisfiable (in universe $w$) if there exists a
nonempty $\sigma$-structure $A$ in `Type w` whose extension of $\varphi$ is nonempty. -/
def IsSatisfiable {σ : Signature.{u}} (φ : Formula σ) : Prop :=
  ∃ (A : Type w) (_ : Nonempty A) (_ : σ.toLanguage.Structure A), (φ.extension A).Nonempty
lemma isSatisfiable_def {σ : Signature.{u}} (φ : Formula σ) :
    φ.IsSatisfiable.{u, w} =
      ∃ (A : Type w) (_ : Nonempty A) (_ : σ.toLanguage.Structure A), (φ.extension A).Nonempty :=
  rfl
theorem isSatisfiable_iff {σ : Signature.{u}} (φ : Formula σ) :
    φ.IsSatisfiable.{u, w} ↔
      ∃ (A : Type w) (_ : Nonempty A) (_ : σ.toLanguage.Structure A) (s : Valuation A),
        φ.Satisfies s := by simp only [IsSatisfiable, Set.Nonempty, mem_extension_iff]
/-- The truth constant $\top$ is satisfiable in every universe. -/
theorem isSatisfiable_top {σ : Signature.{u}} : (Formula.top : Formula σ).IsSatisfiable.{u, w} :=
  ⟨ULift.{w} Unit, ⟨⟨()⟩⟩, mkStructure σ (fun _ _ ↦ False) (fun _ _ ↦ False),
    ⟨valSingleton ⟨()⟩, trivial⟩⟩
/-- The falsity constant $\bot$ is unsatisfiable in every universe. -/
theorem not_isSatisfiable_bot {σ : Signature.{u}} :
    ¬ (Formula.bot : Formula σ).IsSatisfiable.{u, w} := by
  rintro ⟨A, _, _, s, hs⟩; exact (satisfies_bot s).mp hs

end Formula

/-! ### $\mathsf{PPML}$-Equivalence -/

/-- Two valuations $s \in A^+$ and $t \in B^+$ are $\mathsf{PPML}$-equivalent when they have
equal length and satisfy the same formulas. -/
def Equiv (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) : Prop :=
  s.1.length = t.1.length ∧ ∀ φ : Formula σ, φ.Satisfies s ↔ φ.Satisfies t
lemma equiv_def (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    Equiv σ s t =
      (s.1.length = t.1.length ∧ ∀ φ : Formula σ, φ.Satisfies s ↔ φ.Satisfies t) := rfl

namespace Equiv

variable {σ : Signature.{u}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
variable [σ.toLanguage.Structure A] [σ.toLanguage.Structure B] [σ.toLanguage.Structure C]

/-- Equivalent valuations have equal length. -/
theorem length_eq {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) :
    s.1.length = t.1.length := h.1
/-- Equivalent valuations satisfy the same formulas. -/
theorem satisfies_iff {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) (φ : Formula σ) :
    φ.Satisfies s ↔ φ.Satisfies t := h.2 φ
/-- Reflexivity of $\mathsf{PPML}$-equivalence. -/
theorem refl (s : Valuation A) : Equiv σ s s := ⟨rfl, fun _ ↦ Iff.rfl⟩
/-- Symmetry of $\mathsf{PPML}$-equivalence. -/
theorem symm {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) : Equiv σ t s :=
  ⟨h.1.symm, fun φ ↦ (h.2 φ).symm⟩
/-- Transitivity of $\mathsf{PPML}$-equivalence. -/
theorem trans {s : Valuation A} {t : Valuation B} {u : Valuation C}
    (h₁ : Equiv σ s t) (h₂ : Equiv σ t u) : Equiv σ s u :=
  ⟨h₁.1.trans h₂.1, fun φ ↦ (h₁.2 φ).trans (h₂.2 φ)⟩

end Equiv

/-! ### Concrete 4-Element Example -/

/-- The binary signature $\sigma = \{E, B\}$ with one non-modal binary relation symbol $B$. -/
def exampleSignature : Signature.{0} where
  NonModal := Unit
  arity := fun _ ↦ 2
  arity_pos := fun _ ↦ by decide

/-- The formula $\Diamond (B \land \Diamond B)$ over `PPML.exampleSignature`. -/
def exampleFormula : Formula exampleSignature := .dia (.and (.rel ()) (.dia (.rel ())))

/-- Concrete 4-element structure on `Fin 4` with $E = \{(0,1),(1,2),(1,3),(0,3)\}$ and
$B = \{(0,1),(1,3)\}$. -/
@[instance_reducible]
def exampleModel : exampleSignature.toLanguage.Structure (Fin 4) :=
  mkStructure exampleSignature
    (fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 3))
    (fun _ (t : Fin 2 → Fin 4) ↦ (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 3))

/-- In `PPML.exampleModel`, `valSingleton 0` satisfies $\Diamond (B \land \Diamond B)$. -/
theorem exampleModel_satisfies_zero :
    @Formula.Satisfies exampleSignature (Fin 4) exampleModel (valSingleton 0) exampleFormula := by
  let := exampleModel
  simp only [exampleFormula, Formula.satisfies_dia, Formula.satisfies_and]
  refine ⟨1, ?_, ?_, ⟨3, ?_, ?_⟩⟩
  · change (0 : Fin 4) = 0 ∧ (1 : Fin 4) = 1 ∨ _; exact Or.inl ⟨rfl, rfl⟩
  · refine ⟨by decide, ?_⟩; change ((0 : Fin 4) = 0 ∧ (1 : Fin 4) = 1) ∨ _; exact Or.inl ⟨rfl, rfl⟩
  · change (1 : Fin 4) = 0 ∧ (3 : Fin 4) = 1 ∨ (1 : Fin 4) = 1 ∧ (3 : Fin 4) = 2 ∨
      (1 : Fin 4) = 1 ∧ (3 : Fin 4) = 3 ∨ _
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · refine ⟨by decide, ?_⟩
    change ((1 : Fin 4) = 0 ∧ (3 : Fin 4) = 1) ∨ ((1 : Fin 4) = 1 ∧ (3 : Fin 4) = 3)
    exact Or.inr ⟨rfl, rfl⟩

/-- In `PPML.exampleModel`, `valSingleton 2` does not satisfy $\Diamond (B \land \Diamond B)$. -/
theorem exampleModel_not_satisfies_two :
    ¬ @Formula.Satisfies exampleSignature (Fin 4) exampleModel (valSingleton 2) exampleFormula := by
  let := exampleModel
  simp only [exampleFormula, Formula.satisfies_dia]
  rintro ⟨a, ha, -⟩
  change ((2 : Fin 4) = 0 ∧ a = 1) ∨ ((2 : Fin 4) = 1 ∧ a = 2) ∨
    ((2 : Fin 4) = 1 ∧ a = 3) ∨ ((2 : Fin 4) = 0 ∧ a = 3) at ha; omega

/-- The formula $\Diamond (B \land \Diamond B)$ over `PPML.exampleSignature` is satisfiable. -/
theorem exampleFormula_isSatisfiable : exampleFormula.IsSatisfiable.{0, 0} :=
  ⟨Fin 4, ⟨0⟩, exampleModel, ⟨valSingleton 0, exampleModel_satisfies_zero⟩⟩

/-! ### Modal Debt and Debt Normalization -/

namespace Formula

section DebtAndNormalize

variable {σ : Signature.{u}}

/-- The modal debt $\mathrm{debt}(\varphi)$ of a $\mathsf{PPML}$-formula $\varphi$. -/
def debt : Formula σ → ℕ
  | .top => 0
  | .rel R => σ.arity R - 1
  | .neg φ => φ.debt
  | .and φ ψ => max φ.debt ψ.debt
  | .dia φ => φ.debt - 1

@[simp, grind =] theorem debt_top : (Formula.top : Formula σ).debt = 0 := rfl
@[simp, grind =] theorem debt_rel (R : σ.NonModal) : (Formula.rel R).debt = σ.arity R - 1 := rfl
@[simp, grind =] theorem debt_neg (φ : Formula σ) : (Formula.neg φ).debt = φ.debt := rfl
@[simp, grind =] theorem debt_and (φ ψ : Formula σ) :
    (Formula.and φ ψ).debt = max φ.debt ψ.debt := rfl
@[simp, grind =] theorem debt_dia (φ : Formula σ) : (Formula.dia φ).debt = φ.debt - 1 := rfl
@[simp, grind =] theorem debt_bot : (Formula.bot : Formula σ).debt = 0 := rfl
@[simp, grind =] theorem debt_or (φ ψ : Formula σ) : (φ.or ψ).debt = max φ.debt ψ.debt := rfl
@[simp, grind =] theorem debt_imp (φ ψ : Formula σ) : (φ.imp ψ).debt = max φ.debt ψ.debt := rfl
@[simp, grind =] theorem debt_iff (φ ψ : Formula σ) : (φ.iff ψ).debt = max φ.debt ψ.debt := by
  simp only [iff, debt_and, debt_imp]; omega
@[simp, grind =] theorem debt_box (φ : Formula σ) : φ.box.debt = φ.debt - 1 := rfl

/-- If every formula in a list has modal debt at most $n$, so does its conjunction. -/
theorem debt_conjList_le {l : List (Formula σ)} {n : ℕ} (h : ∀ φ ∈ l, φ.debt ≤ n) :
    (conjList l).debt ≤ n := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [conjList_cons, debt_and, max_le_iff]
    exact ⟨h φ (by simp), ih fun ψ hψ ↦ h ψ (by simp [hψ])⟩

/-- The level-$n$ debt normalization $N_n(\varphi)$ of a $\mathsf{PPML}$-formula $\varphi$. -/
def normalize (n : ℕ) : Formula σ → Formula σ
  | .top => .top
  | .rel R => if σ.arity R ≤ n then .rel R else .bot
  | .neg φ => .neg (normalize n φ)
  | .and φ ψ => .and (normalize n φ) (normalize n ψ)
  | .dia φ => .dia (normalize (n + 1) φ)

@[simp, grind =] theorem normalize_top (n : ℕ) : (Formula.top : Formula σ).normalize n = .top := rfl
@[simp, grind =] theorem normalize_bot (n : ℕ) : (Formula.bot : Formula σ).normalize n = .bot := rfl
@[simp, grind =] theorem normalize_rel (R : σ.NonModal) (n : ℕ) :
    (Formula.rel R).normalize n = if σ.arity R ≤ n then .rel R else .bot := rfl
@[simp, grind =] theorem normalize_neg (φ : Formula σ) (n : ℕ) :
    (Formula.neg φ).normalize n = .neg (φ.normalize n) := rfl
@[simp, grind =] theorem normalize_and (φ ψ : Formula σ) (n : ℕ) :
    (Formula.and φ ψ).normalize n = .and (φ.normalize n) (ψ.normalize n) := rfl
@[simp, grind =] theorem normalize_dia (φ : Formula σ) (n : ℕ) :
    (Formula.dia φ).normalize n = .dia (φ.normalize (n + 1)) := rfl

/-- For every $n \ge 1$, $\mathrm{debt}(N_n(\varphi)) + 1 \le n$. -/
theorem debt_normalize_add_one_le (φ : Formula σ) {n : ℕ} (hn : 1 ≤ n) :
    (φ.normalize n).debt + 1 ≤ n := by
  induction φ generalizing n with
  | top => simpa using hn
  | rel R =>
    simp only [normalize_rel]; split_ifs with h
    · have hpos := σ.arity_pos R; simp only [debt_rel]; omega
    · simpa using hn
  | neg φ ih => simpa using ih hn
  | and φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ hn; have h₂ := ih₂ hn; simp only [normalize_and, debt_and]; omega
  | dia φ ih =>
    have h := ih (n := n + 1) (by omega); simp only [normalize_dia, debt_dia]; omega

/-- For every $n \ge 1$, the normalization $N_n(\varphi)$ has modal debt at most $n - 1$. -/
theorem debt_normalize_le (φ : Formula σ) {n : ℕ} (hn : 1 ≤ n) :
    (φ.normalize n).debt ≤ n - 1 := by have := φ.debt_normalize_add_one_le hn; omega

/-- On valuations of length $n$, $N_n(\varphi)$ is semantically equivalent to $\varphi$. -/
theorem satisfies_normalize_iff {A : Type w} [σ.toLanguage.Structure A]
    (φ : Formula σ) {n : ℕ} (s : Valuation A) (hs : s.1.length = n) :
    (φ.normalize n).Satisfies s ↔ φ.Satisfies s := by
  induction φ generalizing n s with
  | top => rfl
  | rel R =>
    simp only [normalize_rel]; split_ifs with h
    · rfl
    · simp only [satisfies_bot, satisfies_rel, false_iff, not_exists]; intro hle; omega
  | neg φ ih => exact not_congr (ih s hs)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ s hs) (ih₂ s hs)
  | dia φ ih =>
    simp only [normalize_dia, satisfies_dia]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ ih (valSnoc s a) (by simp [hs])

/-- Debt-normalization lemma (existence part): for any formula $\varphi$ and $n \ge 1$, there
exists $\psi$ with $\mathrm{debt}(\psi) \le n - 1$ agreeing with $\varphi$ at length $n$. -/
theorem exists_debt_le_satisfies_iff (φ : Formula σ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ψ : Formula σ, ψ.debt ≤ n - 1 ∧
      ∀ {A : Type w} [σ.toLanguage.Structure A] (s : Valuation A),
        s.1.length = n → (φ.Satisfies s ↔ ψ.Satisfies s) :=
  ⟨φ.normalize n, φ.debt_normalize_le hn, fun s hs ↦ (φ.satisfies_normalize_iff s hs).symm⟩

end DebtAndNormalize

end Formula

/-- Bounded-debt $\mathsf{PPML}$-equivalence $s \equiv_n t$: equal-length valuations agreeing on
all formulas $\varphi$ with $\mathrm{debt}(\varphi) + 1 \le n$. -/
def EquivAt (σ : Signature.{u}) (n : ℕ) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) : Prop :=
  s.1.length = t.1.length ∧
    ∀ φ : Formula σ, φ.debt + 1 ≤ n → (φ.Satisfies s ↔ φ.Satisfies t)
lemma equivAt_def (σ : Signature.{u}) (n : ℕ) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    EquivAt σ n s t =
      (s.1.length = t.1.length ∧
        ∀ φ : Formula σ, φ.debt + 1 ≤ n → (φ.Satisfies s ↔ φ.Satisfies t)) := rfl
theorem equivAt_iff_le_sub (σ : Signature.{u}) {n : ℕ} (hn : 1 ≤ n)
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    EquivAt σ n s t ↔
      s.1.length = t.1.length ∧
        ∀ φ : Formula σ, φ.debt ≤ n - 1 → (φ.Satisfies s ↔ φ.Satisfies t) :=
  and_congr_right fun _ ↦ forall_congr' fun φ ↦ by
    have hiff : φ.debt + 1 ≤ n ↔ φ.debt ≤ n - 1 := by omega
    rw [hiff]

namespace EquivAt

variable {σ : Signature.{u}} {n : ℕ} {A : Type w₁} {B : Type w₂} {C : Type w₃}
variable [σ.toLanguage.Structure A] [σ.toLanguage.Structure B] [σ.toLanguage.Structure C]

/-- Level-$n$ equivalent valuations have equal length. -/
theorem length_eq {s : Valuation A} {t : Valuation B} (h : EquivAt σ n s t) :
    s.1.length = t.1.length := h.1
/-- Level-$n$ equivalent valuations agree on formulas with $\mathrm{debt}(\varphi) + 1 \le n$. -/
theorem satisfies_iff {s : Valuation A} {t : Valuation B} (h : EquivAt σ n s t)
    {φ : Formula σ} (hφ : φ.debt + 1 ≤ n) : φ.Satisfies s ↔ φ.Satisfies t := h.2 φ hφ
/-- Reflexivity of bounded-debt equivalence. -/
theorem refl (s : Valuation A) : EquivAt σ n s s := ⟨rfl, fun _ _ ↦ Iff.rfl⟩
/-- Symmetry of bounded-debt equivalence. -/
theorem symm {s : Valuation A} {t : Valuation B} (h : EquivAt σ n s t) : EquivAt σ n t s :=
  ⟨h.1.symm, fun φ hφ ↦ (h.2 φ hφ).symm⟩
/-- Transitivity of bounded-debt equivalence. -/
theorem trans {s : Valuation A} {t : Valuation B} {u : Valuation C}
    (h₁ : EquivAt σ n s t) (h₂ : EquivAt σ n t u) : EquivAt σ n s u :=
  ⟨h₁.1.trans h₂.1, fun φ hφ ↦ (h₁.2 φ hφ).trans (h₂.2 φ hφ)⟩

end EquivAt

/-- Full $\mathsf{PPML}$-equivalence implies level-$n$ equivalence for every $n$. -/
theorem Equiv.equivAt {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) (n : ℕ) : EquivAt σ n s t :=
  ⟨h.1, fun φ _ ↦ h.2 φ⟩

/-- Debt-normalization lemma (equivalence part): for valuations $s \in A^+$ and $t \in B^+$ of
length $n$, $s \equiv t$ holds if and only if $s \equiv_n t$ holds. -/
theorem equiv_iff_equivAt (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    {n : ℕ} {s : Valuation A} {t : Valuation B}
    (hs : s.1.length = n) (ht : t.1.length = n) :
    Equiv σ s t ↔ EquivAt σ n s t := by
  refine ⟨fun h ↦ h.equivAt n, fun h ↦ ⟨h.1, fun φ ↦ ?_⟩⟩
  have hn : 1 ≤ n := hs ▸ one_le_valLen s
  exact (φ.satisfies_normalize_iff s hs).symm.trans
    ((h.2 (φ.normalize n) (φ.debt_normalize_add_one_le hn)).trans (φ.satisfies_normalize_iff t ht))

/-! ### Standard Translation into First-Order Logic -/

namespace Formula

section StandardTranslation

variable {σ : Signature.{u}}

/-- The standard translation $\mathrm{ST}_{x_1\dots x_{n+1}}(\varphi)$ of $\varphi$ into a
first-order formula over `σ.toLanguage` with $n + 1$ free variables. -/
def standardTranslation : (n : ℕ) → Formula σ → σ.toLanguage.Formula (Fin (n + 1))
  | _, .top => ⊤
  | n, .rel R =>
    if h : σ.arity R ≤ n + 1 then
      (σ.nonModalRel R).formula
        (fun i : Fin (σ.arity R) ↦ .var ⟨n + 1 - σ.arity R + i.1, by omega⟩)
    else ⊥
  | n, .neg φ => (standardTranslation n φ).not
  | n, .and φ ψ => standardTranslation n φ ⊓ standardTranslation n ψ
  | n, .dia φ =>
    (σ.edgeRel.boundedFormula₂ (.var (Sum.inl (Fin.last n))) (.var (Sum.inr (0 : Fin 1))) ⊓
      FirstOrder.Language.BoundedFormula.relabel
        (Fin.lastCases (Sum.inr (0 : Fin 1)) Sum.inl) (standardTranslation (n + 1) φ)).ex

@[simp] theorem standardTranslation_top (n : ℕ) :
    (Formula.top : Formula σ).standardTranslation n = ⊤ := rfl
@[simp] theorem standardTranslation_bot (n : ℕ) :
    (Formula.bot : Formula σ).standardTranslation n =
      (⊤ : σ.toLanguage.Formula (Fin (n + 1))).not := rfl
@[simp] theorem standardTranslation_rel (R : σ.NonModal) (n : ℕ) :
    (Formula.rel R).standardTranslation n =
      if h : σ.arity R ≤ n + 1 then
        (σ.nonModalRel R).formula
          (fun i : Fin (σ.arity R) ↦ .var ⟨n + 1 - σ.arity R + i.1, by omega⟩)
      else ⊥ := rfl
@[simp] theorem standardTranslation_neg (φ : Formula σ) (n : ℕ) :
    (Formula.neg φ).standardTranslation n = (φ.standardTranslation n).not := rfl
@[simp] theorem standardTranslation_and (φ ψ : Formula σ) (n : ℕ) :
    (Formula.and φ ψ).standardTranslation n =
      φ.standardTranslation n ⊓ ψ.standardTranslation n := rfl
@[simp] theorem standardTranslation_dia (φ : Formula σ) (n : ℕ) :
    (Formula.dia φ).standardTranslation n =
      (σ.edgeRel.boundedFormula₂ (.var (Sum.inl (Fin.last n))) (.var (Sum.inr (0 : Fin 1))) ⊓
        FirstOrder.Language.BoundedFormula.relabel
          (Fin.lastCases (Sum.inr (0 : Fin 1)) Sum.inl) (φ.standardTranslation (n + 1))).ex :=
  rfl

variable {A : Type w} [σ.toLanguage.Structure A]

@[simp] theorem realize_standardTranslation_conjList {n : ℕ} (l : List (Formula σ))
    (v : Fin (n + 1) → A) :
    ((conjList l).standardTranslation n).Realize v ↔
      ∀ φ ∈ l, (φ.standardTranslation n).Realize v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private lemma realize_standardTranslation_dia {n : ℕ} (φ : Formula σ) (v : Fin (n + 1) → A) :
    ((Formula.dia φ).standardTranslation n).Realize v ↔
      ∃ a : A, Edge σ (v (Fin.last n)) a ∧
        (φ.standardTranslation (n + 1)).Realize (Fin.snoc v a) := by
  simp only [standardTranslation_dia, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_rel₂,
    FirstOrder.Language.BoundedFormula.realize_relabel, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  refine exists_congr fun a ↦ and_congr (by simp [Edge, Fin.snoc]) ?_
  rw [iff_iff_eq]; congr 1
  · funext i; exact Fin.lastCases (by simp [Fin.snoc]) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  · funext i; exact i.elim0

/-- Adequacy of the standard translation: satisfaction of $\varphi$ at `valOfTuple v` coincides
with first-order realization of `φ.standardTranslation n` at $v$. -/
theorem satisfies_iff_realize_standardTranslation {n : ℕ} (φ : Formula σ) (v : Fin (n + 1) → A) :
    φ.Satisfies (valOfTuple v) ↔ (φ.standardTranslation n).Realize v := by
  induction φ generalizing n with
  | top => simp
  | rel R =>
    simp only [satisfies_rel, standardTranslation_rel]
    have hlen : (valOfTuple v).1.length = n + 1 := List.length_ofFn
    split_ifs with h
    · simp only [FirstOrder.Language.Formula.realize_rel, FirstOrder.Language.Term.realize_var]
      have htuple : ∀ h' : σ.arity R ≤ (valOfTuple v).1.length,
          valLastTuple (valOfTuple v) (σ.arity R) h' =
            fun i : Fin (σ.arity R) ↦ v ⟨n + 1 - σ.arity R + i.1, by omega⟩ :=
        fun h' ↦ funext fun i ↦ valLastTuple_valOfTuple v (σ.arity R) h' i
      exact ⟨fun ⟨h', hrel⟩ ↦ by rwa [RelInterp, htuple h'] at hrel,
        fun hrel ↦ ⟨by omega, by rwa [RelInterp, htuple]⟩⟩
    · simp only [FirstOrder.Language.Formula.realize_bot, iff_false, not_exists]; intro hle; omega
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia φ ih =>
    rw [satisfies_dia, realize_standardTranslation_dia]
    exact exists_congr fun a ↦ by
      rw [valLast_valOfTuple, valSnoc_valOfTuple_eq_valOfTuple_finSnoc, ih]

/-- Adequacy of the standard translation for a valuation $s \in A^+$ of length $n + 1$. -/
theorem satisfies_iff_realize_standardTranslation_val {n : ℕ} (φ : Formula σ) (s : Valuation A)
    (hs : s.1.length = n + 1) :
    φ.Satisfies s ↔ (φ.standardTranslation n).Realize (valToTuple s ∘ Fin.cast hs.symm) := by
  simpa [valOfTuple_valToTuple s hs] using
    φ.satisfies_iff_realize_standardTranslation (valToTuple s ∘ Fin.cast hs.symm)

/-- Standard translations of $\varphi$ and $N_{n+1}(\varphi)$ agree on all $(n + 1)$-tuples. -/
theorem realize_standardTranslation_normalize_iff {n : ℕ} (φ : Formula σ) (v : Fin (n + 1) → A) :
    ((φ.normalize (n + 1)).standardTranslation n).Realize v ↔
      (φ.standardTranslation n).Realize v := by
  rw [← satisfies_iff_realize_standardTranslation, ← satisfies_iff_realize_standardTranslation]
  exact φ.satisfies_normalize_iff (valOfTuple v) List.length_ofFn

end StandardTranslation

end Formula

/-! ### Bisimulation and Bisimulation Invariance -/

/-- A relation $Z \subseteq A^+ \times B^+$ is a $\mathsf{PPML}$-bisimulation between
$\sigma$-structures $A$ and $B$ if it is nonempty, relates only valuations of equal length,
preserves all non-modal atomic formulas (`pred`), and satisfies `zig` and `zag`. -/
structure IsBisimulation (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (Z : Set (Valuation A × Valuation B)) : Prop where
  /-- The relation $Z$ is nonempty. -/
  nonempty : Z.Nonempty
  /-- Related valuations have equal length. -/
  length_eq : ∀ {s t}, (s, t) ∈ Z → s.1.length = t.1.length
  /-- Related valuations satisfy the same non-modal atomic formulas (`pred`). -/
  pred : ∀ {s t}, (s, t) ∈ Z → ∀ R : σ.NonModal,
    (Formula.rel R).Satisfies s ↔ (Formula.rel R).Satisfies t
  /-- Forward accessibility condition (`zig`). -/
  zig : ∀ {s t}, (s, t) ∈ Z → ∀ a : A, Edge σ (valLast s) a →
    ∃ b : B, Edge σ (valLast t) b ∧ (valSnoc s a, valSnoc t b) ∈ Z
  /-- Backward accessibility condition (`zag`). -/
  zag : ∀ {s t}, (s, t) ∈ Z → ∀ b : B, Edge σ (valLast t) b →
    ∃ a : A, Edge σ (valLast s) a ∧ (valSnoc s a, valSnoc t b) ∈ Z

/-- Two valuations $s \in A^+$ and $t \in B^+$ are $\mathsf{PPML}$-bisimilar when there exists a
$\mathsf{PPML}$-bisimulation relating them. -/
def Bisimilar (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) : Prop :=
  ∃ Z : Set (Valuation A × Valuation B), IsBisimulation σ Z ∧ (s, t) ∈ Z
lemma bisimilar_def (σ : Signature.{u}) {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    Bisimilar σ s t =
      ∃ Z : Set (Valuation A × Valuation B), IsBisimulation σ Z ∧ (s, t) ∈ Z := rfl

namespace IsBisimulation

variable {σ : Signature.{u}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
variable [σ.toLanguage.Structure A] [σ.toLanguage.Structure B] [σ.toLanguage.Structure C]

/-- The diagonal relation on valuations of a nonempty $\sigma$-structure is a bisimulation. -/
theorem id [Nonempty A] :
    IsBisimulation σ {p : Valuation A × Valuation A | p.1 = p.2} where
  nonempty := Nonempty.elim ‹Nonempty A› fun a ↦ ⟨(valSingleton a, valSingleton a), rfl⟩
  length_eq := fun {s t} h ↦ by cases (show s = t from h); rfl
  pred := fun {s t} h _ ↦ by cases (show s = t from h); exact Iff.rfl
  zig := fun {s t} h a ha ↦ by cases (show s = t from h); exact ⟨a, ha, rfl⟩
  zag := fun {s t} h b hb ↦ by cases (show s = t from h); exact ⟨b, hb, rfl⟩

/-- The converse of a $\mathsf{PPML}$-bisimulation is a $\mathsf{PPML}$-bisimulation. -/
theorem inv {Z : Set (Valuation A × Valuation B)} (hZ : IsBisimulation σ Z) :
    IsBisimulation σ {p : Valuation B × Valuation A | (p.2, p.1) ∈ Z} where
  nonempty := by rcases hZ.nonempty with ⟨⟨s, t⟩, hst⟩; exact ⟨(t, s), hst⟩
  length_eq := fun hst ↦ (hZ.length_eq hst).symm
  pred := fun hst R ↦ (hZ.pred hst R).symm
  zig := fun hst b hb ↦ hZ.zag hst b hb
  zag := fun hst a ha ↦ hZ.zig hst a ha

/-- Relational composition of two $\mathsf{PPML}$-bisimulations when nonempty. -/
theorem comp {Z₁ : Set (Valuation A × Valuation B)} {Z₂ : Set (Valuation B × Valuation C)}
    (hZ₁ : IsBisimulation σ Z₁) (hZ₂ : IsBisimulation σ Z₂)
    (hne : ({p : Valuation A × Valuation C | ∃ t, (p.1, t) ∈ Z₁ ∧ (t, p.2) ∈ Z₂}).Nonempty) :
    IsBisimulation σ
      {p : Valuation A × Valuation C | ∃ t, (p.1, t) ∈ Z₁ ∧ (t, p.2) ∈ Z₂} where
  nonempty := hne
  length_eq := by rintro s u ⟨t, hst, htu⟩; exact (hZ₁.length_eq hst).trans (hZ₂.length_eq htu)
  pred := by rintro s u ⟨t, hst, htu⟩ R; exact (hZ₁.pred hst R).trans (hZ₂.pred htu R)
  zig := by
    rintro s u ⟨t, hst, htu⟩ a ha
    obtain ⟨b, hb, hab⟩ := hZ₁.zig hst a ha; obtain ⟨c, hc, hbc⟩ := hZ₂.zig htu b hb
    exact ⟨c, hc, ⟨valSnoc t b, hab, hbc⟩⟩
  zag := by
    rintro s u ⟨t, hst, htu⟩ c hc
    obtain ⟨b, hb, hbc⟩ := hZ₂.zag htu c hc; obtain ⟨a, ha, hab⟩ := hZ₁.zag hst b hb
    exact ⟨a, ha, ⟨valSnoc t b, hab, hbc⟩⟩

/-- Bisimulation invariance of truth for $\mathsf{PPML}$. -/
theorem satisfies_iff {Z : Set (Valuation A × Valuation B)} (hZ : IsBisimulation σ Z)
    {s : Valuation A} {t : Valuation B} (hst : (s, t) ∈ Z) (φ : Formula σ) :
    φ.Satisfies s ↔ φ.Satisfies t := by
  induction φ generalizing s t with
  | top => exact Iff.rfl
  | rel R => exact hZ.pred hst R
  | neg φ ih => exact not_congr (ih hst)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hst) (ih₂ hst)
  | dia φ ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hφ⟩; obtain ⟨b, hb, hab⟩ := hZ.zig hst a ha; exact ⟨b, hb, (ih hab).mp hφ⟩
    · rintro ⟨b, hb, hφ⟩; obtain ⟨a, ha, hab⟩ := hZ.zag hst b hb; exact ⟨a, ha, (ih hab).mpr hφ⟩

end IsBisimulation

namespace Bisimilar

variable {σ : Signature.{u}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
variable [σ.toLanguage.Structure A] [σ.toLanguage.Structure B] [σ.toLanguage.Structure C]

/-- Bisimilar valuations have equal length. -/
theorem length_eq {s : Valuation A} {t : Valuation B} (h : Bisimilar σ s t) :
    s.1.length = t.1.length := by rcases h with ⟨Z, hZ, hst⟩; exact hZ.length_eq hst
/-- Reflexivity of $\mathsf{PPML}$-bisimilarity. -/
theorem refl (s : Valuation A) : Bisimilar σ s s :=
  have : Nonempty A := ⟨valLast s⟩
  ⟨_, IsBisimulation.id, rfl⟩
/-- Symmetry of $\mathsf{PPML}$-bisimilarity. -/
theorem symm {s : Valuation A} {t : Valuation B} (h : Bisimilar σ s t) : Bisimilar σ t s := by
  rcases h with ⟨Z, hZ, hst⟩; exact ⟨_, hZ.inv, hst⟩
/-- Transitivity of $\mathsf{PPML}$-bisimilarity. -/
theorem trans {s : Valuation A} {t : Valuation B} {u : Valuation C}
    (h₁ : Bisimilar σ s t) (h₂ : Bisimilar σ t u) : Bisimilar σ s u := by
  rcases h₁ with ⟨Z₁, hZ₁, hst⟩; rcases h₂ with ⟨Z₂, hZ₂, htu⟩
  exact ⟨_, hZ₁.comp hZ₂ ⟨(s, u), t, hst, htu⟩, ⟨t, hst, htu⟩⟩
/-- Bisimulation invariance: bisimilar valuations are $\mathsf{PPML}$-equivalent. -/
theorem equiv {s : Valuation A} {t : Valuation B} (h : Bisimilar σ s t) : Equiv σ s t := by
  rcases h with ⟨Z, hZ, hst⟩; exact ⟨hZ.length_eq hst, fun φ ↦ hZ.satisfies_iff hst φ⟩

end Bisimilar

/-- Positive bisimilarity witness on `PPML.exampleModel` at `valSingleton 0`. -/
theorem exampleModel_bisimilar_self :
    @Bisimilar exampleSignature (Fin 4) (Fin 4) exampleModel exampleModel
      (valSingleton 0) (valSingleton 0) :=
  let := exampleModel; Bisimilar.refl (valSingleton 0)
/-- Non-diagonal bisimilarity witness on `PPML.exampleModel`: `2` and `3` are bisimilar. -/
theorem exampleModel_bisimilar_two_three :
    @Bisimilar exampleSignature (Fin 4) (Fin 4) exampleModel exampleModel
      (valSingleton 2) (valSingleton 3) := by
  let := exampleModel
  refine ⟨{(valSingleton 2, valSingleton 3)}, ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩; rfl
  · rintro _ _ ⟨rfl, rfl⟩ ⟨⟩
    exact ⟨fun ⟨h, _⟩ ↦ absurd h (by decide), fun ⟨h, _⟩ ↦ absurd h (by decide)⟩
  · rintro _ _ ⟨rfl, rfl⟩ a ha
    change ((2 : Fin 4) = 0 ∧ a = 1) ∨ ((2 : Fin 4) = 1 ∧ a = 2) ∨
      ((2 : Fin 4) = 1 ∧ a = 3) ∨ ((2 : Fin 4) = 0 ∧ a = 3) at ha; omega
  · rintro _ _ ⟨rfl, rfl⟩ b hb
    change ((3 : Fin 4) = 0 ∧ b = 1) ∨ ((3 : Fin 4) = 1 ∧ b = 2) ∨
      ((3 : Fin 4) = 1 ∧ b = 3) ∨ ((3 : Fin 4) = 0 ∧ b = 3) at hb; omega
/-- Negative bisimilarity witness on `PPML.exampleModel`: `0` and `2` are not bisimilar. -/
theorem exampleModel_not_bisimilar_zero_two :
    ¬ @Bisimilar exampleSignature (Fin 4) (Fin 4) exampleModel exampleModel
      (valSingleton 0) (valSingleton 2) := by
  let := exampleModel; intro h
  exact exampleModel_not_satisfies_two
    ((h.equiv.satisfies_iff exampleFormula).mp exampleModel_satisfies_zero)

end PPML

end Papers.arxiv_2607_20183
end
