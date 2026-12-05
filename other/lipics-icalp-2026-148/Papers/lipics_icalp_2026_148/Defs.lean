module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Discrepancy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Alternation Depth of Threshold Decision Lists

This module formalizes Section 2 of *Alternation Depth of Threshold Decision Lists*
(`lipics-icalp-2026-148`):

* Combinatorial rectangles, monochromatic rectangles, and the query class `Rect`
  (Definitions 1–4);
* Linear threshold functions (`IsLTF`), bounded-weight linear threshold functions
  (`IsBoundedLTF`), exact linear threshold functions (`IsELTF`), and single-bit queries
  (`IsSingleBit`) (Definitions 6–8);
* `S`-decision lists (`DecisionList`), query coverage (`CoversAt`), trailing-query reduction
  (Remark 9), and alternation depth (`altDepth`) with layer decomposition (Definition 14);
* Blocky systems of rectangles and blocky matrices (Definitions 11–12), together with
  Lemma 13 (`isBlockyMatrix_of_isELTF₂`);
* `P^NP` communication protocols (`PNPProtocol`, Definition 16);
* Benchmark Boolean functions: `OMB`, `EMB`, `EQ`, `NEQ`, `DISJ`, `INT`, `XOR`, `GT`, `IP`,
  `AND`, `OR`, `blockEq`, `layeredNeq`, and `layeredInt` (Definitions 17, 18, 33, 43), and
  Remark 15 (`andFn`/`orFn` in depth-1 decision lists and DNF simulation in `LDL̂₁`).
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### 1. Sign function and threshold function classes (Definitions 6–7) -/

/-- Sign function `sgn : ℝ → Bool` mapping `t > 0` to `true` and `t ≤ 0` to `false`
(Section 2.2). -/
@[expose] noncomputable def sgn (t : ℝ) : Bool :=
  by classical exact decide (0 < t)

/-- Integer sign function `t > 0`, agreeing with `sgn` on integers. -/
@[expose] def sgnInt (t : ℤ) : Bool :=
  decide (0 < t)

theorem sgnInt_def (t : ℤ) : sgnInt t = decide (0 < t) := rfl

theorem sgn_intCast (t : ℤ) : sgn (t : ℝ) = sgnInt t := by
  unfold sgn sgnInt
  simp

/-- Integer indicator of a Boolean value (`1` for `true`, `0` for `false`). -/
@[expose] def bitInt (b : Bool) : ℤ :=
  (b.toNat : ℤ)

@[simp] theorem bitInt_false : bitInt false = 0 := rfl
@[simp] theorem bitInt_true : bitInt true = 1 := rfl
theorem bitInt_eq_ite (b : Bool) : bitInt b = if b then 1 else 0 := by cases b <;> rfl

theorem bitInt_nonneg (b : Bool) : 0 ≤ bitInt b := by cases b <;> decide
theorem bitInt_le_one (b : Bool) : bitInt b ≤ 1 := by cases b <;> decide

/-- A Boolean function on `ι → Bool` is a linear threshold function (`LTF`, Definition 6)
if `f x = sgnInt (w₀ + ∑ i, w i * x i)` for integer weights `w₀, w`. -/
@[expose] def IsLTF {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (w : ι → ℤ), ∀ x, f x = sgnInt (w₀ + ∑ i, w i * bitInt (x i))

/-- A Boolean function on `ι → Bool` is a bounded-weight linear threshold function with weight
bound `W` (`LTF̂`, Definition 6) if it is represented by integer weights with `|w₀| ≤ W` and
`|w i| ≤ W` for all `i`. -/
@[expose] def IsBoundedLTF {ι : Type*} [Fintype ι] (W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (w : ι → ℤ),
    |w₀| ≤ W ∧ (∀ i, |w i| ≤ W) ∧ ∀ x, f x = sgnInt (w₀ + ∑ i, w i * bitInt (x i))

theorem IsBoundedLTF.isLTF {ι : Type*} [Fintype ι] {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsBoundedLTF W f) : IsLTF f :=
  let ⟨w₀, w, _, _, h⟩ := hf
  ⟨w₀, w, h⟩

theorem IsBoundedLTF.mono {ι : Type*} [Fintype ι] {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂)
    {f : (ι → Bool) → Bool} (hf : IsBoundedLTF W₁ f) : IsBoundedLTF W₂ f := by
  obtain ⟨w₀, w, h0, hw, heq⟩ := hf
  exact ⟨w₀, w, h0.trans (by exact_mod_cast hW), fun i => (hw i).trans (by exact_mod_cast hW), heq⟩

/-- A Boolean function on `ι → Bool` is an exact linear threshold function (`ELTF`, Definition 7)
if `f x = true ↔ w₀ + ∑ i, w i * x i = 0` for integer weights `w₀, w`. -/
@[expose] def IsELTF {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (w : ι → ℤ), ∀ x, f x = decide (w₀ + ∑ i, w i * bitInt (x i) = 0)

/-- A Boolean function on `ι → Bool` queries a single bit (`DL` query class, Definition 8). -/
@[expose] def IsSingleBit {ι : Type*} (f : (ι → Bool) → Bool) : Prop :=
  ∃ i : ι, f = fun x => x i

/-- Two-party linear threshold function on `(ι₁ → Bool) × (ι₂ → Bool)`. -/
@[expose] def IsLTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → Bool) × (ι₂ → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (u : ι₁ → ℤ) (v : ι₂ → ℤ),
    ∀ p, f p = sgnInt (w₀ + (∑ i, u i * bitInt (p.1 i)) + ∑ j, v j * bitInt (p.2 j))

/-- Two-party bounded-weight linear threshold function with weight bound `W`. -/
@[expose] def IsBoundedLTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (W : ℕ)
    (f : (ι₁ → Bool) × (ι₂ → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (u : ι₁ → ℤ) (v : ι₂ → ℤ),
    |w₀| ≤ W ∧ (∀ i, |u i| ≤ W) ∧ (∀ j, |v j| ≤ W) ∧
    ∀ p, f p = sgnInt (w₀ + (∑ i, u i * bitInt (p.1 i)) + ∑ j, v j * bitInt (p.2 j))

/-- Two-party exact linear threshold function on `(ι₁ → Bool) × (ι₂ → Bool)`. -/
@[expose] def IsELTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → Bool) × (ι₂ → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℤ) (u : ι₁ → ℤ) (v : ι₂ → ℤ),
    ∀ p, f p = decide (w₀ + (∑ i, u i * bitInt (p.1 i)) + ∑ j, v j * bitInt (p.2 j) = 0)

theorem IsBoundedLTF₂.isLTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {W : ℕ}
    {f : (ι₁ → Bool) × (ι₂ → Bool) → Bool} (hf : IsBoundedLTF₂ W f) : IsLTF₂ f :=
  let ⟨w₀, u, v, _, _, _, h⟩ := hf
  ⟨w₀, u, v, h⟩

/-- Equivalence between `IsLTF₂` on pairs and `IsLTF` on the disjoint sum index type. -/
theorem isLTF₂_iff_isLTF_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → Bool) × (ι₂ → Bool) → Bool) :
    IsLTF₂ f ↔ IsLTF (fun z : ι₁ ⊕ ι₂ → Bool => f (z ∘ Sum.inl, z ∘ Sum.inr)) := by
  constructor
  · rintro ⟨w₀, u, v, hf⟩
    refine ⟨w₀, Sum.elim u v, fun z => ?_⟩
    dsimp only
    rw [hf, Fintype.sum_sum_type, add_assoc]
    rfl
  · rintro ⟨w₀, w, hf⟩
    refine ⟨w₀, fun i => w (.inl i), fun j => w (.inr j), fun ⟨x, y⟩ => ?_⟩
    have h := hf (Sum.elim x y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
    have hx : Sum.elim x y ∘ Sum.inl = x := funext fun _ => rfl
    have hy : Sum.elim x y ∘ Sum.inr = y := funext fun _ => rfl
    rw [hx, hy, ← add_assoc] at h
    exact h

/-- Equivalence between `IsELTF₂` on pairs and `IsELTF` on the disjoint sum index type. -/
theorem isELTF₂_iff_isELTF_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → Bool) × (ι₂ → Bool) → Bool) :
    IsELTF₂ f ↔ IsELTF (fun z : ι₁ ⊕ ι₂ → Bool => f (z ∘ Sum.inl, z ∘ Sum.inr)) := by
  constructor
  · rintro ⟨w₀, u, v, hf⟩
    refine ⟨w₀, Sum.elim u v, fun z => ?_⟩
    dsimp only
    rw [hf, Fintype.sum_sum_type, add_assoc]
    rfl
  · rintro ⟨w₀, w, hf⟩
    refine ⟨w₀, fun i => w (.inl i), fun j => w (.inr j), fun ⟨x, y⟩ => ?_⟩
    have h := hf (Sum.elim x y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
    have hx : Sum.elim x y ∘ Sum.inl = x := funext fun _ => rfl
    have hy : Sum.elim x y ∘ Sum.inr = y := funext fun _ => rfl
    rw [hx, hy, ← add_assoc] at h
    exact h

/-- Closure of `IsLTF` under Boolean negation. -/
theorem IsLTF.not {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} (hf : IsLTF f) :
    IsLTF (fun x => !(f x)) := by
  obtain ⟨w₀, w, hf⟩ := hf
  refine ⟨1 - w₀, fun i => -w i, fun x => ?_⟩
  dsimp only
  rw [hf x]
  simp only [sgnInt, neg_mul, sum_neg_distrib]
  by_cases h : 0 < w₀ + ∑ i, w i * bitInt (x i)
  · simp [h, show ¬ (0 < 1 - w₀ + -∑ i, w i * bitInt (x i)) by omega]
  · simp [h, show 0 < 1 - w₀ + -∑ i, w i * bitInt (x i) by omega]

/-- Closure of `IsBoundedLTF` under Boolean negation (weight bound increases by at most `1`). -/
theorem IsBoundedLTF.not {ι : Type*} [Fintype ι] {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsBoundedLTF W f) : IsBoundedLTF (W + 1) (fun x => !(f x)) := by
  obtain ⟨w₀, w, h0, hw, hf⟩ := hf
  refine ⟨1 - w₀, fun i => -w i, ?_, ?_, fun x => ?_⟩
  · have h1 : |1 - w₀| ≤ |(1 : ℤ)| + |w₀| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℤ) (-w₀)
    have : |(1 : ℤ)| = 1 := by decide
    push_cast
    linarith
  · intro i
    rw [abs_neg]
    push_cast
    linarith [hw i]
  · dsimp only
    rw [hf x]
    simp only [sgnInt, neg_mul, sum_neg_distrib]
    by_cases h : 0 < w₀ + ∑ i, w i * bitInt (x i)
    · simp [h, show ¬ (0 < 1 - w₀ + -∑ i, w i * bitInt (x i)) by omega]
    · simp [h, show 0 < 1 - w₀ + -∑ i, w i * bitInt (x i) by omega]

/-- Closure of `IsLTF₂` under Boolean negation. -/
theorem IsLTF₂.not {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : (ι₁ → Bool) × (ι₂ → Bool) → Bool} (hf : IsLTF₂ f) :
    IsLTF₂ (fun p => !(f p)) :=
  (isLTF₂_iff_isLTF_sum _).mpr ((isLTF₂_iff_isLTF_sum f).mp hf).not

/-- Closure of `IsBoundedLTF₂` under Boolean negation (weight bound increases by at most `1`). -/
theorem IsBoundedLTF₂.not {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {W : ℕ}
    {f : (ι₁ → Bool) × (ι₂ → Bool) → Bool} (hf : IsBoundedLTF₂ W f) :
    IsBoundedLTF₂ (W + 1) (fun p => !(f p)) := by
  obtain ⟨w₀, u, v, h0, hu, hv, hf⟩ := hf
  refine ⟨1 - w₀, fun i => -u i, fun j => -v j, ?_, ?_, ?_, fun p => ?_⟩
  · have h1 : |1 - w₀| ≤ |(1 : ℤ)| + |w₀| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℤ) (-w₀)
    have : |(1 : ℤ)| = 1 := by decide
    push_cast
    linarith
  · intro i; rw [abs_neg]; push_cast; linarith [hu i]
  · intro j; rw [abs_neg]; push_cast; linarith [hv j]
  · dsimp only
    rw [hf p]
    simp only [sgnInt, neg_mul, sum_neg_distrib]
    by_cases h : 0 < w₀ + (∑ i, u i * bitInt (p.1 i)) + ∑ j, v j * bitInt (p.2 j)
    · simp [h, show ¬ (0 < 1 - w₀ + (-∑ i, u i * bitInt (p.1 i)) +
        -∑ j, v j * bitInt (p.2 j)) by omega]
    · simp [h, show 0 < 1 - w₀ + (-∑ i, u i * bitInt (p.1 i)) +
        -∑ j, v j * bitInt (p.2 j) by omega]

/-! ### 2. Combinatorial rectangles, `Rect`, and blocky matrices (Defs 2–4, 11–12; Lemma 13) -/

/-- A combinatorial rectangle `A × B` is `b`-monochromatic for `f` (Definition 3). -/
@[expose] def IsMonochromaticRect {X Y : Type*} (f : X × Y → Bool) (b : Bool)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, f (x, y) = b

/-- The query class `Rect` of indicator functions of combinatorial rectangles (Definition 4). -/
@[expose] def IsRect {X Y : Type*} (f : X × Y → Bool) : Prop :=
  ∃ (A : Set X) (B : Set Y), ∀ p : X × Y, f p = true ↔ p.1 ∈ A ∧ p.2 ∈ B

/-- A finite blocky system of rectangles (Definition 11): a finite family of rectangles
`A i × B i` whose row sets `A i` are pairwise disjoint and whose column sets `B i` are
pairwise disjoint. -/
@[expose] def IsBlockyFamily {X Y ι : Type*} (A : ι → Set X) (B : ι → Set Y) : Prop :=
  Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Pairwise (fun i j => Disjoint (B i) (B j))

/-- A Boolean matrix `f : X × Y → Bool` is a blocky matrix (Definition 12) if its `true` entries
form a finite blocky system of rectangles. -/
@[expose] def IsBlockyMatrix {X Y : Type*} (f : X × Y → Bool) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Set X) (B : Fin m → Set Y),
    IsBlockyFamily A B ∧ ∀ p : X × Y, f p = true ↔ ∃ i : Fin m, p.1 ∈ A i ∧ p.2 ∈ B i

/-- **Lemma 13**: If `f : (ι₁ → Bool) × (ι₂ → Bool) → Bool` is an exact linear threshold function
(`IsELTF₂`), then its communication matrix is blocky. -/
theorem isBlockyMatrix_of_isELTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : (ι₁ → Bool) × (ι₂ → Bool) → Bool} (hf : IsELTF₂ f) : IsBlockyMatrix f := by
  classical
  obtain ⟨w₀, u, v, hf⟩ := hf
  let g : (ι₁ → Bool) → ℤ := fun x => ∑ i, u i * bitInt (x i)
  let h : (ι₂ → Bool) → ℤ := fun y => -w₀ - ∑ j, v j * bitInt (y j)
  let vals : Finset ℤ := Finset.univ.image g
  let e : Fin vals.card ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
  refine ⟨vals.card, fun k => {x | g x = (e k).1}, fun k => {y | h y = (e k).1}, ⟨?_, ?_⟩, ?_⟩
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (e.injective (Subtype.ext (hx₁.symm.trans hx₂)))
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne (e.injective (Subtype.ext (hy₁.symm.trans hy₂)))
  · intro ⟨x, y⟩
    rw [hf, decide_eq_true_eq]
    constructor
    · intro hsum
      have hmem : g x ∈ vals := Finset.mem_image_of_mem g (Finset.mem_univ x)
      refine ⟨e.symm ⟨g x, hmem⟩, ?_, ?_⟩
      · simp [Equiv.apply_symm_apply]
      · simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply, g, h]
        linarith
    · rintro ⟨k, hx, hy⟩
      simp only [Set.mem_ofPred_eq, g, h] at hx hy
      linarith

/-! ### 3. Decision lists and alternation depth (Definitions 8, 14; Remark 9) -/

/-- A single query entry `(q, a, b)` in a decision list (Definition 8): if `q x = a`, output `b`
and stop. -/
structure DecisionListEntry (α : Type*) where
  /-- The query function `q_i`. -/
  query : α → Bool
  /-- The trigger bit `a_i`. -/
  trigger : Bool
  /-- The output bit `b_i`. -/
  output : Bool

/-- A decision list `(q₁, a₁, b₁), …, (q_s, a_s, b_s), b_{s+1}` over input type `α`
(Definition 8). -/
structure DecisionList (α : Type*) where
  /-- The sequence of query entries. -/
  entries : List (DecisionListEntry α)
  /-- The default output bit `b_{s+1}`. -/
  default : Bool

namespace DecisionList

/-- Evaluate a list of entries with a given default output on input `x`. -/
@[expose] def evalList {α : Type*} : List (DecisionListEntry α) → Bool → α → Bool
  | [], d, _ => d
  | e :: es, d, x => if e.query x = e.trigger then e.output else evalList es d x

theorem evalList_nil {α : Type*} (d : Bool) (x : α) :
    evalList ([] : List (DecisionListEntry α)) d x = d := rfl

theorem evalList_cons {α : Type*} (e : DecisionListEntry α)
    (es : List (DecisionListEntry α)) (d : Bool) (x : α) :
    evalList (e :: es) d x = if e.query x = e.trigger then e.output else evalList es d x := rfl

/-- Evaluate a decision list on input `x` (Definition 8). -/
@[expose] def eval {α : Type*} (L : DecisionList α) (x : α) : Bool :=
  evalList L.entries L.default x

theorem eval_eq_evalList {α : Type*} (L : DecisionList α) (x : α) :
    L.eval x = evalList L.entries L.default x := rfl

/-- Size (number of queries) of a decision list (Definition 8). -/
@[expose] def size {α : Type*} (L : DecisionList α) : ℕ :=
  L.entries.length

theorem size_eq_length {α : Type*} (L : DecisionList α) :
    L.size = L.entries.length := rfl

/-- All query functions in `L` satisfy the class predicate `S`. -/
@[expose] def UsesClass {α : Type*} (L : DecisionList α) (S : (α → Bool) → Prop) : Prop :=
  ∀ e ∈ L.entries, S e.query

/-- The decision list `L` computes the Boolean function `f`. -/
@[expose] def Computes {α : Type*} (L : DecisionList α) (f : α → Bool) : Prop :=
  ∀ x, L.eval x = f x

/-- All queries in `L` trigger on `true` (`a_i = 1`, Lemmas 10 and 21). -/
@[expose] def AllTriggersTrue {α : Type*} (L : DecisionList α) : Prop :=
  ∀ e ∈ L.entries, e.trigger = true

/-- Count adjacent alternations `|{i : b_i ≠ b_{i-1}}|` in a list of bits. -/
@[expose] def countAlternations : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b₁ :: b₂ :: bs => (if b₁ ≠ b₂ then 1 else 0) + countAlternations (b₂ :: bs)

theorem countAlternations_nil : countAlternations [] = 0 := rfl
theorem countAlternations_singleton (b : Bool) : countAlternations [b] = 0 := rfl
theorem countAlternations_cons_cons (b₁ b₂ : Bool) (bs : List Bool) :
    countAlternations (b₁ :: b₂ :: bs) =
      (if b₁ ≠ b₂ then 1 else 0) + countAlternations (b₂ :: bs) := rfl

/-- The sequence of output bits `[b₁, …, b_s, b_{s+1}]` of a decision list. -/
@[expose] def outputs {α : Type*} (L : DecisionList α) : List Bool :=
  L.entries.map (·.output) ++ [L.default]

theorem outputs_eq {α : Type*} (L : DecisionList α) :
    L.outputs = L.entries.map (·.output) ++ [L.default] := rfl

/-- The alternation depth `|{i : b_i ≠ b_{i-1}}|` of a decision list (Definition 14). -/
@[expose] def altDepth {α : Type*} (L : DecisionList α) : ℕ :=
  countAlternations L.outputs

theorem altDepth_eq {α : Type*} (L : DecisionList α) :
    L.altDepth = countAlternations L.outputs := rfl

/-- The first output bit `b₁` (or `default` if the list is empty). -/
@[expose] def firstOutput {α : Type*} (L : DecisionList α) : Bool :=
  match L.entries with
  | [] => L.default
  | e :: _ => e.output

theorem firstOutput_nil {α : Type*} (d : Bool) :
    (⟨[], d⟩ : DecisionList α).firstOutput = d := rfl

theorem firstOutput_cons {α : Type*} (e : DecisionListEntry α)
    (es : List (DecisionListEntry α)) (d : Bool) :
    (⟨e :: es, d⟩ : DecisionList α).firstOutput = e.output := rfl

theorem firstOutput_eq_head {α : Type*} (L : DecisionList α) :
    L.firstOutput = match L.entries with | [] => L.default | e :: _ => e.output := rfl

theorem evalList_append {α : Type*} (es₁ es₂ : List (DecisionListEntry α)) (d : Bool) (x : α) :
    evalList (es₁ ++ es₂) d x = evalList es₁ (evalList es₂ d x) x := by
  induction es₁ with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, evalList]
    split_ifs <;> simp [ih]

theorem evalList_eq_default_of_not_firesAny {α : Type*} {es : List (DecisionListEntry α)}
    {d : Bool} {x : α} (h : ∀ e ∈ es, e.query x ≠ e.trigger) :
    evalList es d x = d := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalList]
    have h1 : e.query x ≠ e.trigger := h e List.mem_cons_self
    simp only [h1, ↓reduceIte]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem evalList_eq_of_const_output {α : Type*} {es : List (DecisionListEntry α)} {b d : Bool}
    {x : α} (hout : ∀ e ∈ es, e.output = b) (hfire : ∃ e ∈ es, e.query x = e.trigger) :
    evalList es d x = b := by
  induction es with
  | nil => obtain ⟨_, h, _⟩ := hfire; cases h
  | cons e es ih =>
    simp only [evalList]
    by_cases h1 : e.query x = e.trigger
    · simp [h1, hout e List.mem_cons_self]
    · simp only [h1, ↓reduceIte]
      obtain ⟨e', he', hf'⟩ := hfire
      rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hf' h1
      · exact ih (fun e'' he'' => hout e'' (List.mem_cons_of_mem e he'')) ⟨e', he', hf'⟩

theorem evalList_eq_default_of_all_output_eq {α : Type*} {es : List (DecisionListEntry α)}
    {d : Bool} (hout : ∀ e ∈ es, e.output = d) (x : α) :
    evalList es d x = d := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalList]
    by_cases h : e.query x = e.trigger
    · simp [h, hout e List.mem_cons_self]
    · simp [h, ih (fun e' he' => hout e' (List.mem_cons_of_mem e he'))]

/-- Query at index `i` covers input `x` (Definition 8): `i` is the least index with
`q_i(x) = a_i`. -/
@[expose] def CoversAt {α : Type*} (L : DecisionList α) (i : Fin L.entries.length) (x : α) :
    Prop :=
  (L.entries.get i).query x = (L.entries.get i).trigger ∧
  ∀ j : Fin L.entries.length, j.1 < i.1 → (L.entries.get j).query x ≠ (L.entries.get j).trigger

theorem eval_eq_output_of_coversAt {α : Type*} {L : DecisionList α} {i : Fin L.entries.length}
    {x : α} (h : L.CoversAt i x) : L.eval x = (L.entries.get i).output := by
  cases L with
  | mk entries d =>
    rw [eval_eq_evalList]
    induction entries with
    | nil => exact Fin.elim0 i
    | cons e es ih =>
      rcases i with ⟨i, hi⟩
      cases i with
      | zero =>
        simp only [CoversAt, List.get_eq_getElem, List.getElem_cons_zero] at h
        simp [evalList, h.1]
      | succ i =>
        have h0 : e.query x ≠ e.trigger :=
          h.2 ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ i)
        simp only [evalList, h0, ↓reduceIte]
        apply ih (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
        refine ⟨h.1, fun j hj => ?_⟩
        exact h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hj)

theorem exists_coversAt_or_default {α : Type*} (L : DecisionList α) (x : α) :
    (∃ i : Fin L.entries.length, L.CoversAt i x) ∨
    ((∀ e ∈ L.entries, e.query x ≠ e.trigger) ∧ L.eval x = L.default) := by
  cases L with
  | mk entries d =>
    induction entries with
    | nil => exact Or.inr ⟨by simp, rfl⟩
    | cons e es ih =>
      by_cases h0 : e.query x = e.trigger
      · refine Or.inl ⟨⟨0, Nat.zero_lt_succ _⟩, h0, fun j hj => ?_⟩
        exact absurd hj (Nat.not_lt_zero _)
      · rcases ih with ⟨i, hi⟩ | ⟨hnone, heval⟩
        · refine Or.inl ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hi.1, fun j hj => ?_⟩
          rcases j with ⟨j, hjlt⟩
          cases j with
          | zero => exact h0
          | succ j => exact hi.2 ⟨j, Nat.lt_of_succ_lt_succ hjlt⟩ (Nat.lt_of_succ_lt_succ hj)
        · refine Or.inr ⟨?_, ?_⟩
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | he'
            · exact h0
            · exact hnone e' he'
          · simpa [eval, evalList, h0] using heval

theorem countAlternations_append_cons (l₁ : List Bool) (b : Bool) (l₂ : List Bool) :
    countAlternations (l₁ ++ b :: l₂) =
      countAlternations (l₁ ++ [b]) + countAlternations (b :: l₂) := by
  induction l₁ with
  | nil => simp [countAlternations]
  | cons a t ih =>
    cases t with
    | nil => simp [countAlternations]
    | cons c cs =>
      simp only [List.cons_append, countAlternations] at ih ⊢
      omega

theorem countAlternations_replicate_cons (n : ℕ) (b c : Bool) (l : List Bool) :
    countAlternations (List.replicate (n + 1) b ++ c :: l) =
      (if b ≠ c then 1 else 0) + countAlternations (c :: l) := by
  induction n with
  | zero => simp [countAlternations]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, countAlternations, ne_eq, not_true_eq_false,
      ↓reduceIte, zero_add] at ih ⊢
    exact ih

theorem countAlternations_replicate (n : ℕ) (b : Bool) :
    countAlternations (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ, countAlternations, ne_eq, not_true_eq_false, ↓reduceIte,
        zero_add] at ih ⊢
      exact ih

theorem countAlternations_le_length_sub_one (l : List Bool) :
    countAlternations l ≤ l.length - 1 := by
  induction l with
  | nil => simp [countAlternations]
  | cons a t ih =>
    cases t with
    | nil => simp [countAlternations]
    | cons b bs =>
      simp only [countAlternations, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem altDepth_le_size {α : Type*} (L : DecisionList α) : L.altDepth ≤ L.size := by
  have h := countAlternations_le_length_sub_one L.outputs
  simpa [altDepth, outputs, size] using h

theorem countAlternations_map_not (l : List Bool) :
    countAlternations (l.map (!·)) = countAlternations l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, countAlternations] at ih ⊢
      simp [ih]

/-- Flip all output bits of a decision list to compute `!f`. -/
@[expose] def negateOutputs {α : Type*} (L : DecisionList α) : DecisionList α :=
  ⟨L.entries.map fun e => ⟨e.query, e.trigger, !e.output⟩, !L.default⟩

@[simp] theorem negateOutputs_entries {α : Type*} (L : DecisionList α) :
    L.negateOutputs.entries = L.entries.map (fun e => ⟨e.query, e.trigger, !e.output⟩) := rfl

@[simp] theorem negateOutputs_default {α : Type*} (L : DecisionList α) :
    L.negateOutputs.default = !L.default := rfl

theorem negateOutputs_eval {α : Type*} (L : DecisionList α) (x : α) :
    L.negateOutputs.eval x = !(L.eval x) := by
  cases L with
  | mk es d =>
    unfold negateOutputs eval
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, evalList]
      split_ifs <;> simp [ih]

theorem negateOutputs_size {α : Type*} (L : DecisionList α) :
    L.negateOutputs.size = L.size := by
  simp [negateOutputs, size]

theorem negateOutputs_altDepth {α : Type*} (L : DecisionList α) :
    L.negateOutputs.altDepth = L.altDepth := by
  have h : L.negateOutputs.outputs = L.outputs.map (!·) := by
    simp [negateOutputs, outputs, List.map_append, List.map_map, Function.comp_def]
  rw [altDepth, h, countAlternations_map_not, altDepth]

theorem negateOutputs_usesClass {α : Type*} {L : DecisionList α} {S : (α → Bool) → Prop}
    (h : L.UsesClass S) : L.negateOutputs.UsesClass S := by
  intro e he
  simp only [negateOutputs, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact h e' he'

theorem negateOutputs_firstOutput {α : Type*} (L : DecisionList α) :
    L.negateOutputs.firstOutput = !L.firstOutput := by
  cases h : L.entries <;> simp [negateOutputs, firstOutput, h]

/-- Drop trailing entries whose output equals `d` (Remark 9). -/
@[expose] def trimTrailing {α : Type*} (d : Bool) (es : List (DecisionListEntry α)) :
    List (DecisionListEntry α) :=
  (es.reverse.dropWhile (fun e => decide (e.output = d))).reverse

/-- Trimmed decision list with `b_s ≠ b_{s+1}` whenever non-empty (Remark 9). -/
@[expose] def trim {α : Type*} (L : DecisionList α) : DecisionList α :=
  ⟨trimTrailing L.default L.entries, L.default⟩

private theorem mem_takeWhile_of_mem {α : Type*} (p : α → Bool) {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx

theorem trimTrailing_split {α : Type*} (d : Bool) (es : List (DecisionListEntry α)) :
    ∃ suf, trimTrailing d es ++ suf = es ∧ ∀ e ∈ suf, e.output = d := by
  refine ⟨(es.reverse.takeWhile (fun e => decide (e.output = d))).reverse, ?_, ?_⟩
  · unfold trimTrailing
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro e he
    rw [List.mem_reverse] at he
    have := mem_takeWhile_of_mem (fun e : DecisionListEntry α => decide (e.output = d)) he
    simpa using this

/-- **Remark 9**: Trimming trailing entries with output equal to `default` preserves semantics. -/
theorem trim_eval {α : Type*} (L : DecisionList α) (x : α) :
    L.trim.eval x = L.eval x := by
  obtain ⟨suf, hsplit, hsuf⟩ := trimTrailing_split L.default L.entries
  unfold eval trim
  conv_rhs => rw [← hsplit, evalList_append]
  rw [evalList_eq_default_of_all_output_eq hsuf]

theorem trim_size_le {α : Type*} (L : DecisionList α) : L.trim.size ≤ L.size := by
  obtain ⟨suf, hsplit, _⟩ := trimTrailing_split L.default L.entries
  have : L.trim.size + suf.length = L.size := by
    simpa [trim, size] using congrArg List.length hsplit
  omega

theorem trim_usesClass {α : Type*} {L : DecisionList α} {S : (α → Bool) → Prop}
    (h : L.UsesClass S) : L.trim.UsesClass S := by
  obtain ⟨suf, hsplit, _⟩ := trimTrailing_split L.default L.entries
  intro e he
  apply h e
  rw [← hsplit]
  exact List.mem_append_left _ he

theorem trim_allTriggersTrue {α : Type*} {L : DecisionList α} (h : L.AllTriggersTrue) :
    L.trim.AllTriggersTrue := by
  obtain ⟨suf, hsplit, _⟩ := trimTrailing_split L.default L.entries
  intro e he
  apply h e
  rw [← hsplit]
  exact List.mem_append_left _ he

theorem trim_altDepth {α : Type*} (L : DecisionList α) : L.trim.altDepth = L.altDepth := by
  obtain ⟨suf, hsplit, hsuf⟩ := trimTrailing_split L.default L.entries
  have hmap : suf.map (·.output) = List.replicate suf.length L.default := by
    apply List.eq_replicate_iff.mpr
    refine ⟨List.length_map .., ?_⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨e, he, rfl⟩ := hb
    exact hsuf e he
  unfold altDepth outputs trim
  dsimp only
  conv_rhs => rw [← hsplit, List.map_append, List.append_assoc, hmap]
  cases h : (trimTrailing L.default L.entries).map (·.output) with
  | nil =>
    simp only [List.nil_append]
    have hrep : List.replicate suf.length L.default ++ [L.default] =
        List.replicate (suf.length + 1) L.default := by
      rw [List.replicate_succ']
    rw [hrep, countAlternations_replicate, countAlternations]
  | cons a t =>
    have hrep : List.replicate suf.length L.default ++ [L.default] =
        L.default :: List.replicate suf.length L.default := by
      rw [← List.replicate_succ', List.replicate_succ]
    have h2 : countAlternations (L.default :: List.replicate suf.length L.default) = 0 := by
      rw [← List.replicate_succ, countAlternations_replicate]
    rw [hrep]
    conv_rhs => rw [countAlternations_append_cons, h2, add_zero]

theorem trim_last_output_ne_default {α : Type*} (L : DecisionList α)
    (hne : L.trim.entries ≠ []) :
    (L.trim.entries.getLast hne).output ≠ L.trim.default := by
  set rw_list := L.entries.reverse.dropWhile (fun e => decide (e.output = L.default)) with hrw
  have htr : L.trim.entries = rw_list.reverse := rfl
  have hrwne : rw_list ≠ [] := by
    intro h
    apply hne
    rw [htr, h]
    rfl
  cases h : rw_list with
  | nil => exact absurd h hrwne
  | cons e es =>
    have hhead : decide (e.output = L.default) = false := by
      have hne' : L.entries.reverse.dropWhile
          (fun e => decide (e.output = L.default)) ≠ [] := by
        rw [← hrw]; exact hrwne
      have hhd := List.head_dropWhile_not (p := fun e : DecisionListEntry α =>
        decide (e.output = L.default)) (l := L.entries.reverse) hne'
      simp only [← hrw, h, List.head_cons] at hhd
      exact hhd
    have hlast : L.trim.entries.getLast hne = e := by
      have h1 : L.trim.entries = (e :: es).reverse := by rw [htr, h]
      simp [h1]
    rw [hlast]
    change e.output ≠ L.default
    simpa using hhead

theorem trim_firstOutput_of_pos {α : Type*} {L : DecisionList α} (hpos : 0 < L.altDepth) :
    L.trim.entries ≠ [] ∧ L.trim.firstOutput = L.firstOutput := by
  obtain ⟨suf, hsplit, _⟩ := trimTrailing_split L.default L.entries
  cases htr : trimTrailing L.default L.entries with
  | nil =>
    have hdepth0 : L.altDepth = 0 := by
      rw [← trim_altDepth]
      simp [trim, altDepth, outputs, htr, countAlternations]
    omega
  | cons e es =>
    refine ⟨by simp [trim, htr], ?_⟩
    have hL : L.entries = e :: (es ++ suf) := by
      rw [← hsplit, htr, List.cons_append]
    dsimp only [trim, firstOutput]
    rw [htr, hL]

/-! ### 4. Layer decomposition of a decision list (Section 2.2) -/

/-- Partition a list of entries into maximal contiguous layers of equal `output`. -/
@[expose] def groupLayers {α : Type*} : List (DecisionListEntry α) →
    List (Bool × List (DecisionListEntry α))
  | [] => []
  | e :: es =>
    match groupLayers es with
    | [] => [(e.output, [e])]
    | (b, l) :: rest =>
      if e.output = b then (b, e :: l) :: rest
      else (e.output, [e]) :: (b, l) :: rest

theorem groupLayers_flatten {α : Type*} (es : List (DecisionListEntry α)) :
    ((groupLayers es).map Prod.snd).flatten = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [groupLayers]
    cases hg : groupLayers es with
    | nil =>
      rw [hg] at ih
      simp only [List.map_nil, List.flatten_nil] at ih
      simp [← ih]
    | cons p rest =>
      rcases p with ⟨b, l⟩
      rw [hg] at ih
      dsimp only
      split_ifs <;> simpa [List.map_cons, List.flatten_cons] using ih

theorem groupLayers_mem_nonempty {α : Type*} (es : List (DecisionListEntry α))
    {b : Bool} {l : List (DecisionListEntry α)} (h : (b, l) ∈ groupLayers es) :
    l ≠ [] ∧ ∀ e ∈ l, e.output = b := by
  induction es generalizing b l with
  | nil => simp [groupLayers] at h
  | cons e es ih =>
    simp only [groupLayers] at h
    cases hg : groupLayers es with
    | nil =>
      rw [hg] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp⟩
    | cons p rest =>
      rcases p with ⟨b', l'⟩
      rw [hg] at h
      dsimp only at h
      split_ifs at h with heq
      · rcases List.mem_cons.mp h with h1 | h2
        · simp only [Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hall := (ih (b := b) (l := l') (by rw [hg]; exact List.mem_cons_self)).2
          refine ⟨by simp, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact heq
          · exact hall e' he'
        · exact ih (by rw [hg]; exact List.mem_cons_of_mem _ h2)
      · rcases List.mem_cons.mp h with h1 | h2
        · simp only [Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨by simp, by simp⟩
        · exact ih (by rw [hg]; exact h2)

theorem groupLayers_alternating {α : Type*} (es : List (DecisionListEntry α)) :
    ∀ (i : ℕ) (hi : i + 1 < (groupLayers es).length),
      (groupLayers es)[i].1 ≠ (groupLayers es)[i + 1].1 := by
  induction es with
  | nil => intro i hi; simp [groupLayers] at hi
  | cons e es ih =>
    intro i hi
    let stepFn (gl : List (Bool × List (DecisionListEntry α))) :
        List (Bool × List (DecisionListEntry α)) :=
      match gl with
      | [] => [(e.output, [e])]
      | (b, l) :: rest =>
        if e.output = b then (b, e :: l) :: rest else (e.output, [e]) :: (b, l) :: rest
    have step : ∀ gl,
        (∀ j (hj : j + 1 < gl.length), gl[j].1 ≠ gl[j + 1].1) →
        ∀ (k : ℕ) (hk : k + 1 < (stepFn gl).length),
        (stepFn gl)[k].1 ≠ (stepFn gl)[k + 1].1 := by
      intro gl hgl k hk
      cases gl with
      | nil => simp [stepFn] at hk
      | cons p rest =>
        rcases p with ⟨b', l'⟩
        dsimp only [stepFn] at hk ⊢
        by_cases heq : e.output = b'
        · simp only [heq, ↓reduceIte] at hk ⊢
          have hk' : k + 1 < ((b', l') :: rest).length := by simpa using hk
          cases k with
          | zero => exact hgl 0 hk'
          | succ k => exact hgl (k + 1) hk'
        · simp only [heq, ↓reduceIte] at hk ⊢
          cases k with
          | zero => exact heq
          | succ k =>
            have hk' : k + 1 < ((b', l') :: rest).length := by
              simp only [List.length_cons] at hk ⊢; omega
            exact hgl k hk'
    exact step (groupLayers es) ih i hi

theorem groupLayers_sum_length {α : Type*} (es : List (DecisionListEntry α)) :
    ((groupLayers es).map (fun p => p.2.length)).sum = es.length := by
  have h := congrArg List.length (groupLayers_flatten es)
  rw [List.length_flatten, List.map_map] at h
  exact h

theorem groupLayers_length_eq_countAlternations {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (hlast : ∀ hne : es ≠ [], (es.getLast hne).output ≠ d) :
    (groupLayers es).length = countAlternations (es.map (·.output) ++ [d]) := by
  induction es with
  | nil => simp [groupLayers, countAlternations]
  | cons e es ih =>
    cases es with
    | nil =>
      have hne : e.output ≠ d := hlast (by simp)
      simp [groupLayers, countAlternations, hne]
    | cons e₂ es' =>
      have hlast' : ∀ hne : (e₂ :: es') ≠ [], ((e₂ :: es').getLast hne).output ≠ d :=
        fun _ => hlast (by simp)
      have ih' := ih hlast'
      cases hg : groupLayers (e₂ :: es') with
      | nil =>
        have hf := groupLayers_flatten (e₂ :: es')
        rw [hg] at hf
        simp at hf
      | cons p rest =>
        rcases p with ⟨b', l'⟩
        have hb' : b' = e₂.output := by
          have hf := groupLayers_flatten (e₂ :: es')
          rw [hg] at hf
          simp only [List.map_cons, List.flatten_cons] at hf
          have hmem := groupLayers_mem_nonempty (e₂ :: es') (b := b') (l := l')
            (by rw [hg]; exact List.mem_cons_self)
          cases hl : l' with
          | nil => exact absurd hl hmem.1
          | cons x xs =>
            rw [hl, List.cons_append] at hf
            have hx : x = e₂ := (List.cons.inj hf).1
            rw [← hx]
            exact (hmem.2 x (by rw [hl]; exact List.mem_cons_self)).symm
        rw [hg] at ih'
        have hstep : groupLayers (e :: e₂ :: es') =
            if e.output = b' then (b', e :: l') :: rest
            else (e.output, [e]) :: (b', l') :: rest := by
          change (match groupLayers (e₂ :: es') with
            | [] => [(e.output, [e])]
            | (b, l) :: rest =>
              if e.output = b then (b, e :: l) :: rest else (e.output, [e]) :: (b, l) :: rest) = _
          rw [hg]
        rw [hstep]
        simp only [List.map_cons, List.cons_append, countAlternations] at ih' ⊢
        by_cases h1 : e.output = b'
        · simp only [h1, hb', ↓reduceIte, ne_eq, not_true_eq_false, zero_add, List.length_cons]
          simpa using ih'
        · have h2 : e.output ≠ e₂.output := fun heq => h1 (heq.trans hb'.symm)
          simp only [h1, ↓reduceIte, h2, ne_eq, not_false_eq_true, List.length_cons]
          simp only [List.length_cons] at ih'
          omega

theorem groupLayers_head_fst {α : Type*} {es : List (DecisionListEntry α)}
    (hne : es ≠ []) :
    ∃ (hgl : groupLayers es ≠ []), ((groupLayers es).head hgl).1 = (es.head hne).output := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    cases hg : groupLayers es with
    | nil =>
      refine ⟨by simp [groupLayers, hg], ?_⟩
      simp [groupLayers, hg]
    | cons p rest =>
      rcases p with ⟨b, l⟩
      by_cases heq : e.output = b
      · refine ⟨by simp [groupLayers, hg, heq], ?_⟩
        simp [groupLayers, hg, heq]
      · refine ⟨by simp [groupLayers, hg, heq], ?_⟩
        simp [groupLayers, hg, heq]

/-- The layers of a trimmed decision list: exactly `L.altDepth` non-empty layers with
strictly alternating outputs. -/
@[expose] def layers {α : Type*} (L : DecisionList α) :
    List (Bool × List (DecisionListEntry α)) :=
  groupLayers L.trim.entries

theorem layers_length {α : Type*} (L : DecisionList α) :
    L.layers.length = L.altDepth := by
  rw [← trim_altDepth, layers, altDepth, outputs]
  exact groupLayers_length_eq_countAlternations L.trim.entries L.trim.default
    (fun hne => trim_last_output_ne_default L hne)

theorem layers_sum_length_le {α : Type*} (L : DecisionList α) :
    (L.layers.map (fun p => p.2.length)).sum ≤ L.size := by
  rw [layers, groupLayers_sum_length]
  exact trim_size_le L

theorem layers_mem_nonempty {α : Type*} {L : DecisionList α}
    {b : Bool} {l : List (DecisionListEntry α)} (h : (b, l) ∈ L.layers) :
    l ≠ [] ∧ ∀ e ∈ l, e.output = b :=
  groupLayers_mem_nonempty L.trim.entries h

theorem layers_mem_usesClass {α : Type*} {L : DecisionList α} {S : (α → Bool) → Prop}
    (hS : L.UsesClass S) {b : Bool} {l : List (DecisionListEntry α)}
    (hl : (b, l) ∈ L.layers) : ∀ e ∈ l, S e.query := by
  intro e he
  apply trim_usesClass hS
  rw [← groupLayers_flatten L.trim.entries]
  exact List.mem_flatten.mpr ⟨l, List.mem_map.mpr ⟨(b, l), hl, rfl⟩, he⟩

theorem layers_mem_allTriggersTrue {α : Type*} {L : DecisionList α}
    (hT : L.AllTriggersTrue) {b : Bool} {l : List (DecisionListEntry α)}
    (hl : (b, l) ∈ L.layers) : ∀ e ∈ l, e.trigger = true := by
  intro e he
  apply trim_allTriggersTrue hT
  rw [← groupLayers_flatten L.trim.entries]
  exact List.mem_flatten.mpr ⟨l, List.mem_map.mpr ⟨(b, l), hl, rfl⟩, he⟩

/-- Output bit of the `i`-th layer (0-indexed) of a decision list whose first output is `b₀`
and whose layers strictly alternate: `b₀` for even `i`, `!b₀` for odd `i`. -/
theorem layers_get_fst {α : Type*} (L : DecisionList α) (i : Fin L.layers.length) :
    (L.layers.get i).1 = (if i.1 % 2 = 0 then L.firstOutput else !L.firstOutput) := by
  have hpos : 0 < L.altDepth := by
    rw [← layers_length]
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have ⟨hne, hfirst⟩ := trim_firstOutput_of_pos hpos
  have halt := groupLayers_alternating L.trim.entries
  have ⟨hgl, hhead⟩ := groupLayers_head_fst hne
  rcases i with ⟨i, hi⟩
  induction i with
  | zero =>
    have h0 : (L.layers.get ⟨0, hi⟩).1 = ((groupLayers L.trim.entries).head hgl).1 := by
      simp [layers, List.head_eq_getElem_zero]
    rw [h0, hhead]
    have hhead_eq : ∀ (M : DecisionList α) (hM : M.entries ≠ []),
        (M.entries.head hM).output = M.firstOutput := by
      intro M hM
      cases M with
      | mk es d =>
        cases es with
        | nil => exact absurd rfl hM
        | cons e es => rfl
    rw [hhead_eq L.trim hne, hfirst]
    simp
  | succ i ih =>
    have hprev := ih (Nat.lt_of_succ_lt hi)
    have hadj : L.layers[i].1 ≠ L.layers[i + 1].1 := halt i hi
    simp only [List.get_eq_getElem] at hprev ⊢
    cases hb0 : L.firstOutput <;> cases hcur : L.layers[i + 1].1 <;>
      by_cases hpar : i % 2 = 0 <;> simp_all <;> omega

/-- Default output of `L` is opposite to the last layer's output when `0 < L.altDepth`. -/
theorem default_eq_of_altDepth_pos {α : Type*} {L : DecisionList α} (hpos : 0 < L.altDepth) :
    L.default = (if L.altDepth % 2 = 0 then L.firstOutput else !L.firstOutput) := by
  have hlen : L.layers.length = L.altDepth := layers_length L
  have hne : L.trim.entries ≠ [] := (trim_firstOutput_of_pos hpos).1
  have hlast_ne : (L.trim.entries.getLast hne).output ≠ L.trim.default :=
    trim_last_output_ne_default L hne
  have hlast_idx : L.altDepth - 1 < L.layers.length := by omega
  have hlast_layer := layers_get_fst L ⟨L.altDepth - 1, hlast_idx⟩
  have hgl_ne : L.layers ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hlast_out : (L.layers.get ⟨L.altDepth - 1, hlast_idx⟩).1 =
      (L.trim.entries.getLast hne).output := by
    have hmem : L.layers.get ⟨L.altDepth - 1, hlast_idx⟩ ∈ L.layers := List.get_mem ..
    rcases hpair : L.layers.get ⟨L.altDepth - 1, hlast_idx⟩ with ⟨b, l⟩
    rw [hpair] at hmem
    have ⟨hlne, hall⟩ := layers_mem_nonempty hmem
    have hflat : (L.layers.map Prod.snd).flatten = L.trim.entries :=
      groupLayers_flatten L.trim.entries
    have hlast_eq : L.trim.entries.getLast hne = l.getLast hlne := by
      have hgl_last : L.layers.getLast hgl_ne = (b, l) := by
        rw [← hpair]
        simp [List.getLast_eq_getElem, hlen]
      have hgl_eq : L.layers = L.layers.dropLast ++ [(b, l)] := by
        have hdrop := List.dropLast_append_getLast hgl_ne
        rw [hgl_last] at hdrop
        exact hdrop.symm
      have hflat' : L.trim.entries = (L.layers.dropLast.map Prod.snd).flatten ++ l := by
        rw [← hflat, hgl_eq, List.map_append, List.flatten_append]
        simp
      have hne' : (L.layers.dropLast.map Prod.snd).flatten ++ l ≠ [] := by
        rw [← hflat']; exact hne
      calc L.trim.entries.getLast hne
          = ((L.layers.dropLast.map Prod.snd).flatten ++ l).getLast hne' := by
            congr 1
        _ = l.getLast hlne := List.getLast_append_of_ne_nil _ hlne
    rw [hlast_eq]
    exact (hall _ (List.getLast_mem hlne)).symm
  rw [hlast_out] at hlast_layer
  have hd : L.trim.default = L.default := rfl
  rw [hd] at hlast_ne
  cases hdef : L.default <;> cases hf : L.firstOutput <;>
    by_cases hpar : L.altDepth % 2 = 0 <;> simp_all <;> omega

end DecisionList

/-! ### 5. `P^NP` communication protocols (Definition 16) -/

/-- A `P^NP` communication protocol tree over inputs `X × Y` (Definition 16). -/
inductive PNPProtocol (X Y : Type*) : Type _
  | leaf (out : Bool) : PNPProtocol X Y
  | alice (g : X → Bool) (lo hi : PNPProtocol X Y) : PNPProtocol X Y
  | bob (g : Y → Bool) (lo hi : PNPProtocol X Y) : PNPProtocol X Y
  | oracle (k : ℕ) (rectA : BitString k → Set X) (rectB : BitString k → Set Y)
      (lo hi : PNPProtocol X Y) : PNPProtocol X Y

namespace PNPProtocol

/-- Evaluate a `P^NP` protocol on `(x, y)` (Definition 16). -/
@[expose] noncomputable def eval {X Y : Type*} : PNPProtocol X Y → X × Y → Bool
  | .leaf out, _ => out
  | .alice g lo hi, p => if g p.1 then hi.eval p else lo.eval p
  | .bob g lo hi, p => if g p.2 then hi.eval p else lo.eval p
  | .oracle _ rectA rectB lo hi, p =>
      by classical exact if ∃ w, p.1 ∈ rectA w ∧ p.2 ∈ rectB w then hi.eval p else lo.eval p

@[simp] theorem eval_leaf {X Y : Type*} (out : Bool) (p : X × Y) :
    (PNPProtocol.leaf out : PNPProtocol X Y).eval p = out := rfl

@[simp] theorem eval_alice {X Y : Type*} (g : X → Bool) (lo hi : PNPProtocol X Y) (p : X × Y) :
    (PNPProtocol.alice g lo hi).eval p = if g p.1 then hi.eval p else lo.eval p := rfl

@[simp] theorem eval_bob {X Y : Type*} (g : Y → Bool) (lo hi : PNPProtocol X Y) (p : X × Y) :
    (PNPProtocol.bob g lo hi).eval p = if g p.2 then hi.eval p else lo.eval p := rfl

@[simp] theorem eval_oracle {X Y : Type*} (k : ℕ) (rectA : BitString k → Set X)
    (rectB : BitString k → Set Y) (lo hi : PNPProtocol X Y) (p : X × Y) :
    (PNPProtocol.oracle k rectA rectB lo hi).eval p =
      by classical exact if ∃ w, p.1 ∈ rectA w ∧ p.2 ∈ rectB w then hi.eval p else lo.eval p := rfl

/-- Tree depth of a `P^NP` protocol (Definition 16). -/
@[expose] def depth {X Y : Type*} : PNPProtocol X Y → ℕ
  | .leaf _ => 0
  | .alice _ lo hi => 1 + max lo.depth hi.depth
  | .bob _ lo hi => 1 + max lo.depth hi.depth
  | .oracle _ _ _ lo hi => 1 + max lo.depth hi.depth

@[simp] theorem depth_leaf {X Y : Type*} (out : Bool) :
    (PNPProtocol.leaf out : PNPProtocol X Y).depth = 0 := rfl

@[simp] theorem depth_alice {X Y : Type*} (g : X → Bool) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.alice g lo hi).depth = 1 + max lo.depth hi.depth := rfl

@[simp] theorem depth_bob {X Y : Type*} (g : Y → Bool) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.bob g lo hi).depth = 1 + max lo.depth hi.depth := rfl

@[simp] theorem depth_oracle {X Y : Type*} (k : ℕ) (rectA : BitString k → Set X)
    (rectB : BitString k → Set Y) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.oracle k rectA rectB lo hi).depth = 1 + max lo.depth hi.depth := rfl

/-- Complexity of a `P^NP` protocol: maximum over root-to-leaf paths of
`path_length + ∑_{oracle v} k_v` (Definition 16). -/
@[expose] def complexity {X Y : Type*} : PNPProtocol X Y → ℕ
  | .leaf _ => 0
  | .alice _ lo hi => 1 + max lo.complexity hi.complexity
  | .bob _ lo hi => 1 + max lo.complexity hi.complexity
  | .oracle k _ _ lo hi => 1 + k + max lo.complexity hi.complexity

@[simp] theorem complexity_leaf {X Y : Type*} (out : Bool) :
    (PNPProtocol.leaf out : PNPProtocol X Y).complexity = 0 := rfl

@[simp] theorem complexity_alice {X Y : Type*} (g : X → Bool) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.alice g lo hi).complexity = 1 + max lo.complexity hi.complexity := rfl

@[simp] theorem complexity_bob {X Y : Type*} (g : Y → Bool) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.bob g lo hi).complexity = 1 + max lo.complexity hi.complexity := rfl

@[simp] theorem complexity_oracle {X Y : Type*} (k : ℕ) (rectA : BitString k → Set X)
    (rectB : BitString k → Set Y) (lo hi : PNPProtocol X Y) :
    (PNPProtocol.oracle k rectA rectB lo hi).complexity =
      1 + k + max lo.complexity hi.complexity := rfl

end PNPProtocol

/-! ### 6. Benchmark Boolean functions (Definitions 17, 18, 33, 43; Remark 15) -/

/-- The Odd-Max-Bit function `OMB_n` (Definition 17): `1` iff the largest 1-indexed position
`i ∈ {1, …, n}` with `x_i = 1` is odd (and `0` on `0^n`). -/
@[expose] def ombFn {n : ℕ} (x : BitString n) : Bool :=
  match (List.finRange n).reverse.find? (fun i => x i) with
  | none => false
  | some i => decide ((i.1 + 1) % 2 = 1)

/-- The Even-Min-Bit function `EMB_n` (Definition 18): `1` iff the smallest 1-indexed position
`i ∈ {1, …, n}` with `x_i = 1` is even; on `0^n`, `0` if `n` is even and `1` if `n` is odd. -/
@[expose] def embFn {n : ℕ} (x : BitString n) : Bool :=
  match (List.finRange n).find? (fun i => x i) with
  | none => decide (n % 2 = 1)
  | some i => decide ((i.1 + 1) % 2 = 0)

theorem embFn_zero (x : BitString 0) : embFn x = false := by
  simp [embFn]

theorem embFn_succ {n : ℕ} (x : BitString (n + 1)) :
    embFn x = if x 0 then false else !(embFn (fun i : Fin n => x i.succ)) := by
  unfold embFn
  rw [List.finRange_succ, List.find?_cons]
  cases hx0 : x 0
  · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_map]
    have hcomp : ((fun i : Fin (n + 1) => x i) ∘ Fin.succ) = (fun i : Fin n => x i.succ) := rfl
    rw [hcomp]
    cases hfind : (List.finRange n).find? (fun i => x i.succ) with
    | none =>
      simp only [Option.map_none]
      by_cases h : n % 2 = 1
      · have h2 : (n + 1) % 2 ≠ 1 := by omega
        simp [h, h2]
      · have h2 : (n + 1) % 2 = 1 := by omega
        simp [h, h2]
    | some j =>
      simp only [Option.map_some, Fin.val_succ]
      by_cases h : (j.1 + 1) % 2 = 0
      · have h2 : (j.1 + 1 + 1) % 2 ≠ 0 := by omega
        simp [h, h2]
      · have h2 : (j.1 + 1 + 1) % 2 = 0 := by omega
        simp [h, h2]
  · simp

/-- Equality `EQ_n` (Definition 17), matching `Cslib.Communication.equality`. -/
@[expose] def eqFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  Cslib.Communication.equality p.1 p.2

theorem eqFn_eq {n : ℕ} (p : BitString n × BitString n) :
    eqFn p = decide (p.1 = p.2) := rfl

/-- Non-Equality `NEQ_n` (Definition 17). -/
@[expose] def neqFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  !(eqFn p)

theorem neqFn_eq {n : ℕ} (p : BitString n × BitString n) :
    neqFn p = !(eqFn p) := rfl

/-- Disjointness `DISJ_n` (Definition 17), matching `Cslib.Communication.disjointness`. -/
@[expose] def disjFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  Cslib.Communication.disjointness p.1 p.2

theorem disjFn_eq {n : ℕ} (p : BitString n × BitString n) :
    disjFn p = Cslib.Communication.disjointness p.1 p.2 := rfl

/-- Intersection `INT_n` (Definition 17). -/
@[expose] def intFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  !(disjFn p)

theorem intFn_eq {n : ℕ} (p : BitString n × BitString n) :
    intFn p = !(disjFn p) := rfl

/-- Parity `XOR_n` (Definition 17). -/
@[expose] def xorFn {n : ℕ} (x : BitString n) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin n => x i = true)).card % 2 = 1)

/-- Greater-Than `GT_n` (Definition 17): `1` iff `int(x) ≥ int(y)`, where
`int(x) = ∑ i, 2^i x_i = (BitString.equivFin n x).val`. -/
@[expose] def gtFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  decide ((BitString.equivFin n p.2 : ℕ) ≤ (BitString.equivFin n p.1 : ℕ))

theorem gtFn_eq {n : ℕ} (p : BitString n × BitString n) :
    gtFn p = decide ((BitString.equivFin n p.2 : ℕ) ≤ (BitString.equivFin n p.1 : ℕ)) := rfl

/-- Inner Product `IP_n` (Definition 17): `⟨x, y⟩ mod 2 = x ⬝ᵥ y`. -/
@[expose] def ipFn {n : ℕ} (p : BitString n × BitString n) : Bool :=
  p.1 ⬝ᵥ p.2

/-- Conjunction `AND_n` (Remark 15). -/
@[expose] def andFn {n : ℕ} (x : BitString n) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- Disjunction `OR_n` (Remark 15). -/
@[expose] def orFn {n : ℕ} (x : BitString n) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- Block-Equality `OR_m ∘ EQ_b` (Lemma 27): `1` iff there exists a block `i ∈ Fin m`
with `x i = y i`. -/
@[expose] def blockEqFn (m b : ℕ) (p : (Fin m → BitString b) × (Fin m → BitString b)) : Bool :=
  decide (∃ i : Fin m, p.1 i = p.2 i)

theorem blockEqFn_eq (m b : ℕ) (p : (Fin m → BitString b) × (Fin m → BitString b)) :
    blockEqFn m b p = decide (∃ i : Fin m, p.1 i = p.2 i) := rfl

/-- `k`-Layer Non-Equality `NEQ_{km}^{(k)} = EMB_k ∘ NEQ_m` (Definition 33). -/
@[expose] def layeredNeq (k m : ℕ)
    (p : (Fin k → BitString m) × (Fin k → BitString m)) : Bool :=
  embFn (fun i : Fin k => neqFn (p.1 i, p.2 i))

theorem layeredNeq_eq (k m : ℕ) (p : (Fin k → BitString m) × (Fin k → BitString m)) :
    layeredNeq k m p = embFn (fun i : Fin k => neqFn (p.1 i, p.2 i)) := rfl

/-- `k`-Layer Intersection `INT_{km}^{(k)} = EMB_k ∘ INT_m` (Definition 43). -/
@[expose] def layeredInt (k m : ℕ)
    (p : (Fin k → BitString m) × (Fin k → BitString m)) : Bool :=
  embFn (fun i : Fin k => intFn (p.1 i, p.2 i))

theorem layeredNeq_one (m : ℕ) (p : (Fin 1 → BitString m) × (Fin 1 → BitString m)) :
    layeredNeq 1 m p = eqFn (p.1 0, p.2 0) := by
  unfold layeredNeq
  rw [embFn_succ, embFn_zero]
  simp [neqFn]

theorem layeredInt_one (m : ℕ) (p : (Fin 1 → BitString m) × (Fin 1 → BitString m)) :
    layeredInt 1 m p = disjFn (p.1 0, p.2 0) := by
  unfold layeredInt
  rw [embFn_succ, embFn_zero]
  simp [intFn]

/-- Value of `layeredNeq k m` when the first `i` blocks match and block `i` differs. -/
theorem layeredNeq_eq_of_first_diff {k m : ℕ}
    {p : (Fin k → BitString m) × (Fin k → BitString m)} {i : Fin k}
    (hpre : ∀ j : Fin k, j.1 < i.1 → p.1 j = p.2 j) (hdiff : p.1 i ≠ p.2 i) :
    layeredNeq k m p = decide ((i.1 + 1) % 2 = 0) := by
  unfold layeredNeq embFn
  have hfind : (List.finRange k).find? (fun j => neqFn (p.1 j, p.2 j)) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [neqFn, eqFn, Cslib.Communication.equality, hdiff],
      i.1, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, neqFn, eqFn, Cslib.Communication.equality,
      Bool.not_not, decide_eq_true_eq]
    exact hpre ⟨j, lt_trans hj i.2⟩ hj
  rw [hfind]

/-- Value of `layeredNeq k m` when all `k` blocks match. -/
theorem layeredNeq_eq_of_all_eq {k m : ℕ}
    {p : (Fin k → BitString m) × (Fin k → BitString m)} (hall : ∀ j : Fin k, p.1 j = p.2 j) :
    layeredNeq k m p = decide (k % 2 = 1) := by
  unfold layeredNeq embFn
  have hfind : (List.finRange k).find? (fun j => neqFn (p.1 j, p.2 j)) = none := by
    rw [List.find?_eq_none]
    intro j _
    simp [neqFn, eqFn, Cslib.Communication.equality, hall j]
  rw [hfind]

/-- Value of `layeredInt k m` when the first `i` blocks are disjoint and block `i` intersects. -/
theorem layeredInt_eq_of_first_inter {k m : ℕ}
    {p : (Fin k → BitString m) × (Fin k → BitString m)} {i : Fin k}
    (hpre : ∀ j : Fin k, j.1 < i.1 → disjFn (p.1 j, p.2 j) = true)
    (hinter : disjFn (p.1 i, p.2 i) = false) :
    layeredInt k m p = decide ((i.1 + 1) % 2 = 0) := by
  unfold layeredInt embFn
  have hfind : (List.finRange k).find? (fun j => intFn (p.1 j, p.2 j)) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [intFn, hinter], i.1, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, intFn, Bool.not_not]
    exact hpre ⟨j, lt_trans hj i.2⟩ hj
  rw [hfind]

/-- Value of `layeredInt k m` when all `k` blocks are disjoint. -/
theorem layeredInt_eq_of_all_disj {k m : ℕ}
    {p : (Fin k → BitString m) × (Fin k → BitString m)}
    (hall : ∀ j : Fin k, disjFn (p.1 j, p.2 j) = true) :
    layeredInt k m p = decide (k % 2 = 1) := by
  unfold layeredInt embFn
  have hfind : (List.finRange k).find? (fun j => intFn (p.1 j, p.2 j)) = none := by
    rw [List.find?_eq_none]
    intro j _
    simp [intFn, hall j]
  rw [hfind]

/-! ### 7. Remark 15: `AND_n`, `OR_n`, and universal depth-1 bounded-weight LDL simulation -/

/-- **Remark 15 (part 1)**: `AND_n` is computed by a `DL` of alternation depth at most `1` and
size `n`. -/
theorem andFn_mem_dl_one (n : ℕ) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass IsSingleBit ∧ L.Computes andFn ∧ L.size = n ∧ L.altDepth ≤ 1 := by
  let L : DecisionList (BitString n) :=
    ⟨(List.finRange n).map fun i => ⟨fun x => x i, false, false⟩, true⟩
  refine ⟨L, ?_, ?_, by simp [L, DecisionList.size], ?_⟩
  · intro e he
    simp only [L, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    exact ⟨i, rfl⟩
  · intro x
    by_cases hall : ∀ i : Fin n, x i = true
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        simp only [L, List.mem_map] at he
        obtain ⟨i, _, rfl⟩ := he
        simp [hall i]
      rw [DecisionList.eval, DecisionList.evalList_eq_default_of_not_firesAny hnone]
      simp [L, andFn, hall]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hfire : ∃ e ∈ L.entries, e.query x = e.trigger :=
        ⟨⟨fun y => y i, false, false⟩,
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simpa using hi⟩
      rw [DecisionList.eval, DecisionList.evalList_eq_of_const_output (b := false) _ hfire]
      · simp [andFn, show ¬ ∀ j : Fin n, x j = true from fun h => hi (h i)]
      · intro e he
        simp only [L, List.mem_map] at he
        obtain ⟨_, _, rfl⟩ := he
        rfl
  · have hmap : L.entries.map (·.output) = List.replicate n false := by
      simp [L, List.map_map, Function.comp_def]
    unfold DecisionList.altDepth DecisionList.outputs
    rw [hmap]
    cases n with
    | zero => simp [L, DecisionList.countAlternations]
    | succ n =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations]

/-- **Remark 15 (part 2)**: `OR_n` is computed by a `DL` of alternation depth at most `1` and
size `n`. -/
theorem orFn_mem_dl_one (n : ℕ) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass IsSingleBit ∧ L.Computes orFn ∧ L.size = n ∧ L.altDepth ≤ 1 := by
  let L : DecisionList (BitString n) :=
    ⟨(List.finRange n).map fun i => ⟨fun x => x i, true, true⟩, false⟩
  refine ⟨L, ?_, ?_, by simp [L, DecisionList.size], ?_⟩
  · intro e he
    simp only [L, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    exact ⟨i, rfl⟩
  · intro x
    by_cases hex : ∃ i : Fin n, x i = true
    · obtain ⟨i, hi⟩ := hex
      have hfire : ∃ e ∈ L.entries, e.query x = e.trigger :=
        ⟨⟨fun y => y i, true, true⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩
      rw [DecisionList.eval, DecisionList.evalList_eq_of_const_output (b := true) _ hfire]
      · simp [orFn, show ∃ j : Fin n, x j = true from ⟨i, hi⟩]
      · intro e he
        simp only [L, List.mem_map] at he
        obtain ⟨_, _, rfl⟩ := he
        rfl
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        simp only [L, List.mem_map] at he
        obtain ⟨i, _, rfl⟩ := he
        exact fun h => hex ⟨i, h⟩
      rw [DecisionList.eval, DecisionList.evalList_eq_default_of_not_firesAny hnone]
      simp [L, orFn, hex]
  · have hmap : L.entries.map (·.output) = List.replicate n true := by
      simp [L, List.map_map, Function.comp_def]
    unfold DecisionList.altDepth DecisionList.outputs
    rw [hmap]
    cases n with
    | zero => simp [L, DecisionList.countAlternations]
    | succ n =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations]

/-- **Remark 15 (part 3)**: Every Boolean function `f : BitString n → Bool` is computable by a
depth-1 bounded-weight `LDL` of size at most `2 ^ n` (weight bound `n + 1`). -/
theorem any_boolFn_mem_boundedLDL_one {n : ℕ} (f : BitString n → Bool) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass (IsBoundedLTF (n + 1)) ∧ L.Computes f ∧ L.size ≤ 2 ^ n ∧ L.altDepth ≤ 1 := by
  classical
  let ones : Finset (BitString n) := Finset.univ.filter (fun a => f a = true)
  let indicator (a : BitString n) : BitString n → Bool := fun x => decide (x = a)
  have hind : ∀ a : BitString n, IsBoundedLTF (n + 1) (indicator a) := by
    intro a
    let c : ℕ := (Finset.univ.filter (fun i : Fin n => a i = true)).card
    refine ⟨1 - (c : ℤ), fun i => if a i then 1 else -1, ?_, ?_, fun x => ?_⟩
    · have hc : c ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
      rw [abs_le]
      omega
    · intro i
      dsimp only
      split_ifs <;> simp
    · simp only [indicator, sgnInt]
      have hsum : (∑ i : Fin n, (if a i = true then (1 : ℤ) else -1) * bitInt (x i)) =
          (c : ℤ) - ((Finset.univ.filter (fun i : Fin n => x i ≠ a i)).card : ℤ) := by
        have hpt : ∀ i : Fin n, (if a i = true then (1 : ℤ) else -1) * bitInt (x i) =
            bitInt (a i) - (if x i ≠ a i then (1 : ℤ) else 0) := by
          intro i
          cases h1 : a i <;> cases h2 : x i <;> decide
        simp_rw [hpt, Finset.sum_sub_distrib]
        congr 1
        · calc ∑ i : Fin n, bitInt (a i)
              = ∑ i : Fin n, if a i = true then (1 : ℤ) else 0 :=
                Finset.sum_congr rfl fun i _ => by cases a i <;> rfl
            _ = (c : ℤ) := by simp [c]
        · rw [Finset.sum_boole]
      rw [hsum]
      by_cases hxa : x = a
      · subst hxa
        simp
      · have hpos : 0 < (Finset.univ.filter (fun i : Fin n => x i ≠ a i)).card := by
          rw [Finset.card_pos]
          have : ∃ i, x i ≠ a i := by
            by_contra h
            push Not at h
            exact hxa (funext h)
          obtain ⟨i, hi⟩ := this
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        have hle : ¬ (0 < 1 - (c : ℤ) + ((c : ℤ) -
            ((Finset.univ.filter (fun i : Fin n => x i ≠ a i)).card : ℤ))) := by omega
        rw [decide_eq_false hxa, decide_eq_false hle]
  let L : DecisionList (BitString n) :=
    ⟨ones.toList.map fun a => ⟨indicator a, true, true⟩, false⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L, List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact hind a
  · intro x
    by_cases hx : f x = true
    · have hmem : x ∈ ones.toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have hfire : ∃ e ∈ L.entries, e.query x = e.trigger :=
        ⟨⟨indicator x, true, true⟩, List.mem_map.mpr ⟨x, hmem, rfl⟩, by simp [indicator]⟩
      rw [DecisionList.eval, DecisionList.evalList_eq_of_const_output (b := true) _ hfire, hx]
      intro e he
      simp only [L, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        simp only [L, List.mem_map] at he
        obtain ⟨a, ha, rfl⟩ := he
        have hfa : f a = true := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
        simp only [indicator, ne_eq, decide_eq_true_eq]
        intro hxa
        exact hx (hxa ▸ hfa)
      rw [DecisionList.eval, DecisionList.evalList_eq_default_of_not_firesAny hnone]
      simpa [L] using (Bool.eq_false_iff.mpr hx).symm
  · calc L.size = ones.card := by simp [L, DecisionList.size]
      _ ≤ Fintype.card (BitString n) := Finset.card_le_univ _
      _ = 2 ^ n := BitString.card
  · have hmap : L.entries.map (·.output) = List.replicate ones.toList.length true := by
      simp [L, List.map_map, Function.comp_def]
    unfold DecisionList.altDepth DecisionList.outputs
    rw [hmap]
    cases hlen : ones.toList.length with
    | zero => simp [L, DecisionList.countAlternations]
    | succ m =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations]

end Papers.lipics_icalp_2026_148
