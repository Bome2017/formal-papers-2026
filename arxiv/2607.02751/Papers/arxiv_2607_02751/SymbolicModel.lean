module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Effective Symbolic Computability Model and Effective Fields

This file establishes the computable combinators, total μ-search (`searchWitness`), and the
`EffectiveField` abstraction (built on `Mathlib.Computability.Partrec` and `Computable`)
underlying Section 10 (`prop:algstatus`, `prop:conditionaldec`) and Section 12 (`thm:qbardec`)
of Mark Giesbrecht's paper *"On Factoring Quantum-Plane Skew Polynomials over
$\mathbb{Q}(\omega)(t)$"* (`arXiv:2607.02751`).

## Main definitions

- `Papers.arxiv_2607_02751.searchWitness` and `searchWitnessOpt`: total computable μ-search
  returning a certified witness for any decidable computable predicate guaranteed to hold.
- `Papers.arxiv_2607_02751.EffectiveField`: effective computable presentation of a countable
  field `F` via a `Primcodable` code type and computable field operations and equality test.
- `Papers.arxiv_2607_02751.effectiveRat` and `effectiveFiniteField`: concrete effective
  presentations of `ℚ` and every finite field `F`.

## Main results

- `Papers.arxiv_2607_02751.computable_list_foldl`, `computable_list_foldr`,
  `computable_list_map`, `computable_list_all`, `computable_list_any`,
  `computable_list_findSome?`, `computable_list_filter`, `computable_list_take`,
  `list_getD_of_lt`, `list_getD_of_le`,
  `computable_list_drop`.
- `Papers.arxiv_2607_02751.searchWitness_spec` and `computable_searchWitness`.
-/

public section

namespace Papers.arxiv_2607_02751

section ComputableCombinators

/-! ### List Helpers and Computable Combinators -/

theorem list_getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem list_getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem computable_list_foldl {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  let step : α → ℕ × (σ × List β) → σ × List β := fun a p =>
    Option.casesOn p.2.2.head? p.2 fun b => (h a (p.2.1, b), p.2.2.tail)
  have hstep : Computable₂ step := by
    have hhead : Computable fun p : α × (ℕ × (σ × List β)) => p.2.2.2.head? :=
      Primrec.list_head?.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hnone : Computable fun p : α × (ℕ × (σ × List β)) => p.2.2 :=
      Computable.snd.comp Computable.snd
    have hsome : Computable₂ fun (p : α × (ℕ × (σ × List β))) (b : β) =>
        (h p.1 (p.2.2.1, b), p.2.2.2.tail) :=
      Computable.pair
        (hh.comp (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
            Computable.fst))) Computable.snd))
        (Primrec.list_tail.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
    exact Computable.option_casesOn hhead hnone hsome
  have hrec : Computable fun a =>
      (Nat.rec (motive := fun _ => σ × List β) (g a, f a)
        (fun y IH => step a (y, IH)) (f a).length).1 :=
    Computable.fst.comp <|
      Computable.nat_rec (Primrec.list_length.to_comp.comp hf) (Computable.pair hg hf) hstep
  refine hrec.of_eq fun a => ?_
  suffices ∀ (l : List β) (s : σ),
      (Nat.rec (motive := fun _ => σ × List β) (s, l)
        (fun y IH => step a (y, IH)) l.length) =
        (l.foldl (fun acc b => h a (acc, b)) s, []) by
    rw [this (f a) (g a)]
  intro l
  induction l with
  | nil => intro s; rfl
  | cons b t ih =>
    intro s
    have hrec_step : ∀ (n : ℕ) (st : σ × List β),
        Nat.rec (motive := fun _ => σ × List β) st (fun y IH => step a (y, IH)) (n + 1) =
          Nat.rec (motive := fun _ => σ × List β) (step a (0, st))
            (fun y IH => step a (y, IH)) n := by
      intro n
      induction n with
      | zero => intro st; rfl
      | succ k ihk =>
        intro st
        change step a (k + 1, Nat.rec st (fun y IH => step a (y, IH)) (k + 1)) =
          step a (k, Nat.rec (step a (0, st)) (fun y IH => step a (y, IH)) k)
        rw [ihk st]
    rw [List.length_cons, hrec_step t.length (s, b :: t)]
    exact ih (h a (s, b))

theorem computable_list_foldr {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b, s)) (g a) := by
  have h1 := computable_list_foldl (Primrec.list_reverse.to_comp.comp hf) hg
    (hh.comp Computable.fst (Computable.pair (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))).to₂
  exact h1.of_eq fun a => by simp [List.foldl_reverse]

theorem computable_list_map {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have h1 := computable_list_foldr hf (Computable.const ([] : List σ))
    (Primrec.list_cons.to_comp.comp
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  exact h1.of_eq fun a => by induction f a <;> simp [*]

theorem computable_list_all {α β : Type*}
    [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  have h1 := computable_list_foldr hf (Computable.const true)
    (Primrec.and.to_comp.comp
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  exact h1.of_eq fun a => by induction f a <;> simp [*]

theorem computable_list_any {α β : Type*}
    [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have h1 := computable_list_foldr hf (Computable.const false)
    (Primrec.or.to_comp.comp
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  exact h1.of_eq fun a => by induction f a <;> simp [*]

theorem computable_list_findSome? {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → Option σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).findSome? (g a) := by
  have h1 := computable_list_foldr hf (Computable.const (none : Option σ))
    (Primrec.option_orElse.to_comp.comp
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine h1.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b t ih =>
    change (g a b <|> List.foldr (fun b s => g a b <|> s) none t) =
      (b :: t).findSome? (g a)
    rw [ih, List.findSome?_cons]
    cases g a b <;> rfl

theorem computable_list_filter {α β : Type*}
    [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).filter (p a) := by
  have h1 := computable_list_foldr hf (Computable.const ([] : List β))
    (Computable.cond
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine h1.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b t ih =>
    change cond (p a b) (b :: List.foldr (fun b s => cond (p a b) (b :: s) s) [] t)
        (List.foldr (fun b s => cond (p a b) (b :: s) s) [] t) =
      (b :: t).filter (p a)
    rw [ih, List.filter_cons]
    cases p a b <;> rfl

theorem computable_list_take {α : Type*} [Primcodable α] :
    Computable₂ (fun (n : ℕ) (l : List α) => l.take n) := by
  have h1 : Computable fun p : ℕ × List α =>
      (List.range (min p.1 p.2.length)).foldr
        (fun i acc => Option.casesOn p.2[i]? acc (· :: acc)) ([] : List α) :=
    computable_list_foldr
      (Primrec.list_range.to_comp.comp
        (Primrec.nat_min.to_comp.comp Computable.fst
          (Primrec.list_length.to_comp.comp Computable.snd)))
      (Computable.const ([] : List α))
      (Computable.option_casesOn
        (Primrec.list_getElem?.to_comp.comp
          (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).to₂
  refine h1.of_eq fun ⟨n, l⟩ => ?_
  have hfold : ∀ (k : ℕ), k ≤ l.length →
      (List.range k).foldr (fun i acc => Option.casesOn l[i]? acc (· :: acc)) ([] : List α) =
        l.take k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hlt : k < l.length := hk
      have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      have hgen : ∀ (xs : List ℕ) (init : List α),
          xs.foldr (fun i acc => Option.casesOn l[i]? acc (· :: acc)) init =
            xs.foldr (fun i acc => Option.casesOn l[i]? acc (· :: acc)) [] ++ init := by
        intro xs init
        induction xs with
        | nil => simp
        | cons x xt ihx =>
          simp only [List.foldr_cons, ihx]
          cases l[x]? <;> simp
      rw [hget]
      change (List.range k).foldr (fun i acc => Option.casesOn l[i]? acc (· :: acc)) [l[k]] =
        l.take (k + 1)
      rw [hgen, ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hlt]
  have hmin := hfold (min n l.length) (Nat.min_le_right _ _)
  refine hmin.trans ?_
  rcases le_total n l.length with hle | hle
  · simp [min_eq_left hle]
  · simp [min_eq_right hle, List.take_of_length_le hle]

theorem computable_list_drop {α : Type*} [Primcodable α] :
    Computable₂ (fun (n : ℕ) (l : List α) => l.drop n) := by
  have hrec : Computable fun p : ℕ × List α =>
      Nat.rec (motive := fun _ => List α) p.2 (fun _ ih => ih.tail) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (Primrec.list_tail.to_comp.comp (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun ⟨n, l⟩ => ?_
  change Nat.rec (motive := fun _ => List α) l (fun _ r => r.tail) n = l.drop n
  have hshift : ∀ (k : ℕ) (m : List α),
      Nat.rec (motive := fun _ => List α) m (fun _ r => r.tail) (k + 1) =
        Nat.rec (motive := fun _ => List α) m.tail (fun _ r => r.tail) k := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ihk =>
      intro m
      change (Nat.rec (motive := fun _ => List α) m (fun _ r => r.tail) (k + 1)).tail =
        (Nat.rec (motive := fun _ => List α) m.tail (fun _ r => r.tail) k).tail
      rw [ihk m]
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [hshift n l, ih l.tail]
    cases l <;> simp

/-- Total computable μ-search: returns the smallest-encoded witness `b : β` satisfying
`check a b = true`, given `∀ a, ∃ b, check a b = true`. -/
noncomputable def searchWitness {α β : Type*} [Primcodable β]
    (check : α → β → Bool) (hdom : ∀ a, ∃ b, check a b = true) (a : α) : β :=
  (Nat.rfindOpt fun n => (Encodable.decode (α := β) n).bind fun b =>
      cond (check a b) (some b) none).get (by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, hb⟩ := hdom a
    exact ⟨Encodable.encode b, b, by simp [Encodable.encodek, hb]⟩)

theorem searchWitness_spec {α β : Type*} [Primcodable β]
    (check : α → β → Bool) (hdom : ∀ a, ∃ b, check a b = true) (a : α) :
    check a (searchWitness check hdom a) = true := by
  let F : ℕ → Option β := fun n =>
    (Encodable.decode (α := β) n).bind fun b => cond (check a b) (some b) none
  have hFdom : (Nat.rfindOpt F).Dom := by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, hb⟩ := hdom a
    exact ⟨Encodable.encode b, b, by simp [F, Encodable.encodek, hb]⟩
  have hmem : searchWitness check hdom a ∈ Nat.rfindOpt F := Part.get_mem hFdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def, Option.bind_eq_some_iff] at hn
  rcases hn with ⟨b, _, hb⟩
  cases hc : check a b
  · simp [hc] at hb
  · simp only [hc, Bool.cond_true, Option.some.injEq] at hb
    rwa [← hb]

theorem computable_searchWitness {α β : Type*} [Primcodable α] [Primcodable β]
    {check : α → β → Bool} {hdom : ∀ a, ∃ b, check a b = true}
    (hcheck : Computable₂ check) :
    Computable (searchWitness check hdom) := by
  let F : α → ℕ → Option β := fun a n =>
    (Encodable.decode (α := β) n).bind fun b => cond (check a b) (some b) none
  have hF : Computable₂ F :=
    Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond
        (hcheck.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp Computable.snd)
        (Computable.const none)).to₂
  refine (Partrec.rfindOpt hF).of_eq fun a => ?_
  have hFdom : (Nat.rfindOpt (F a)).Dom := by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, hb⟩ := hdom a
    exact ⟨Encodable.encode b, b, by simp [F, Encodable.encodek, hb]⟩
  exact Part.eq_some_iff.mpr (Part.get_mem hFdom)

/-- Total computable option-returning μ-search. -/
noncomputable def searchWitnessOpt {α β γ : Type*} [Primcodable β]
    (check : α → β → Option γ) (hdom : ∀ a, ∃ b c, check a b = some c) (a : α) : γ :=
  (Nat.rfindOpt fun n => (Encodable.decode (α := β) n).bind (check a)).get (by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, c, hbc⟩ := hdom a
    exact ⟨Encodable.encode b, c, by simp [Encodable.encodek, hbc]⟩)

theorem searchWitnessOpt_spec {α β γ : Type*} [Primcodable β]
    (check : α → β → Option γ) (hdom : ∀ a, ∃ b c, check a b = some c) (a : α) :
    ∃ b : β, check a b = some (searchWitnessOpt check hdom a) := by
  let F : ℕ → Option γ := fun n => (Encodable.decode (α := β) n).bind (check a)
  have hFdom : (Nat.rfindOpt F).Dom := by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, c, hbc⟩ := hdom a
    exact ⟨Encodable.encode b, c, by simp [F, Encodable.encodek, hbc]⟩
  have hmem : searchWitnessOpt check hdom a ∈ Nat.rfindOpt F := Part.get_mem hFdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def, Option.bind_eq_some_iff] at hn
  rcases hn with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

theorem computable_searchWitnessOpt {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {check : α → β → Option γ} {hdom : ∀ a, ∃ b c, check a b = some c}
    (hcheck : Computable₂ check) :
    Computable (searchWitnessOpt check hdom) := by
  let F : α → ℕ → Option γ := fun a n => (Encodable.decode (α := β) n).bind (check a)
  have hF : Computable₂ F :=
    Computable.option_bind (Computable.decode.comp Computable.snd)
      (hcheck.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  refine (Partrec.rfindOpt hF).of_eq fun a => ?_
  have hFdom : (Nat.rfindOpt (F a)).Dom := by
    rw [Nat.rfindOpt_dom]
    obtain ⟨b, c, hbc⟩ := hdom a
    exact ⟨Encodable.encode b, c, by simp [F, Encodable.encodek, hbc]⟩
  exact Part.eq_some_iff.mpr (Part.get_mem hFdom)

end ComputableCombinators

section EffectiveFieldSection

/-! ### Effective Presentations of Fields (`EffectiveField`) -/

/-- An effective (Turing-computable) presentation of a field `F`: elements are represented by codes
in a `Primcodable` type `Code`, with computable field operations and equality decision procedure
agreeing with the mathematical field structure via a surjective decoding map `val : Code → F`. -/
structure EffectiveField (F : Type*) [Field F] where
  /-- Representation code type for elements of `F`. -/
  Code : Type
  /-- Primcodable encoding of `Code`. -/
  prim : Primcodable Code
  /-- Surjective semantic decoding `Code → F`. -/
  val : Code → F
  /-- Code for `0 : F`. -/
  zero : Code
  /-- Code for `1 : F`. -/
  one : Code
  /-- Computable addition on codes. -/
  add : Code → Code → Code
  /-- Computable negation on codes. -/
  neg : Code → Code
  /-- Computable multiplication on codes. -/
  mul : Code → Code → Code
  /-- Computable field inversion on codes (sending `0 ↦ 0`). -/
  inv : Code → Code
  /-- Computable equality decision on codes. -/
  eqb : Code → Code → Bool
  val_zero : val zero = 0
  val_one : val one = 1
  val_add : ∀ x y, val (add x y) = val x + val y
  val_neg : ∀ x, val (neg x) = -val x
  val_mul : ∀ x y, val (mul x y) = val x * val y
  val_inv : ∀ x, val (inv x) = (val x)⁻¹
  eqb_iff : ∀ x y, eqb x y = true ↔ val x = val y
  surj : ∀ a : F, ∃ c : Code, val c = a
  comp_add : @Computable₂ Code Code Code prim prim prim add
  comp_neg : @Computable Code Code prim prim neg
  comp_mul : @Computable₂ Code Code Code prim prim prim mul
  comp_inv : @Computable Code Code prim prim inv
  comp_eqb : @Computable₂ Code Code Bool prim prim _ eqb

/-- Construct an `EffectiveField` from computable `add`, `neg`, `mul`, `eqb` and surjectivity,
computing field inverses via `searchWitness`. -/
noncomputable def EffectiveField.mkWithSearchInv {F : Type*} [Field F]
    (Code : Type) (prim : Primcodable Code) (val : Code → F)
    (zero one : Code) (add : Code → Code → Code) (neg : Code → Code)
    (mul : Code → Code → Code) (eqb : Code → Code → Bool)
    (val_zero : val zero = 0) (val_one : val one = 1)
    (val_add : ∀ x y, val (add x y) = val x + val y)
    (val_neg : ∀ x, val (neg x) = -val x)
    (val_mul : ∀ x y, val (mul x y) = val x * val y)
    (eqb_iff : ∀ x y, eqb x y = true ↔ val x = val y)
    (surj : ∀ a : F, ∃ c : Code, val c = a)
    (comp_add : @Computable₂ Code Code Code prim prim prim add)
    (comp_neg : @Computable Code Code prim prim neg)
    (comp_mul : @Computable₂ Code Code Code prim prim prim mul)
    (comp_eqb : @Computable₂ Code Code Bool prim prim _ eqb) : EffectiveField F := by
  let _ : Primcodable Code := prim
  let checkInv : Code → Code → Bool := fun x y =>
    cond (eqb x zero) (eqb y zero) (eqb (mul x y) one)
  have hdom : ∀ x : Code, ∃ y : Code, checkInv x y = true := fun x => by
    by_cases hx : eqb x zero = true
    · exact ⟨zero, by simp [checkInv, hx, (eqb_iff zero zero).mpr rfl]⟩
    · have hx0 : val x ≠ 0 := by
        intro h; exact hx ((eqb_iff x zero).mpr (by rw [h, val_zero]))
      obtain ⟨y, hy⟩ := surj (val x)⁻¹
      refine ⟨y, ?_⟩
      have hxf : eqb x zero = false := Bool.eq_false_iff.mpr hx
      simp only [checkInv, hxf, Bool.cond_false]
      rw [eqb_iff, val_mul, hy, mul_inv_cancel₀ hx0, val_one]
  let invFn : Code → Code := searchWitness checkInv hdom
  have hcheck : Computable₂ checkInv :=
    Computable.cond (comp_eqb.comp Computable.fst (Computable.const zero))
      (comp_eqb.comp Computable.snd (Computable.const zero))
      (comp_eqb.comp (comp_mul.comp Computable.fst Computable.snd) (Computable.const one))
  refine
    { Code := Code
      prim := prim
      val := val
      zero := zero
      one := one
      add := add
      neg := neg
      mul := mul
      inv := invFn
      eqb := eqb
      val_zero := val_zero
      val_one := val_one
      val_add := val_add
      val_neg := val_neg
      val_mul := val_mul
      val_inv := fun x => by
        have hsp : cond (eqb x zero) (eqb (invFn x) zero) (eqb (mul x (invFn x)) one) = true :=
          searchWitness_spec checkInv hdom x
        cases hx : eqb x zero
        · rw [hx, Bool.cond_false] at hsp
          have hmul : val x * val (invFn x) = 1 := by
            have := (eqb_iff _ _).mp hsp
            rwa [val_mul, val_one] at this
          exact eq_inv_of_mul_eq_one_right hmul
        · rw [hx, Bool.cond_true] at hsp
          have hx0 : val x = 0 := by have := (eqb_iff x zero).mp hx; rwa [val_zero] at this
          have hy0 : val (invFn x) = 0 := by
            have := (eqb_iff _ _).mp hsp; rwa [val_zero] at this
          rw [hx0, hy0, inv_zero]
      eqb_iff := eqb_iff
      surj := surj
      comp_add := comp_add
      comp_neg := comp_neg
      comp_mul := comp_mul
      comp_inv := computable_searchWitness hcheck
      comp_eqb := comp_eqb }

/-- Semantic code bridges for `EffectiveField.mkWithSearchInv`. -/
noncomputable def EffectiveField.mkWithSearchInv_toCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb} (c : Code) :
    (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).Code := c

/-- Inverse semantic code bridge for `EffectiveField.mkWithSearchInv`. -/
noncomputable def EffectiveField.mkWithSearchInv_ofCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb}
    (c : (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).Code) : Code := c

theorem EffectiveField.mkWithSearchInv_val_toCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb} (c : Code) :
    (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).val
      (EffectiveField.mkWithSearchInv_toCode c) = val c := by
  rw [EffectiveField.mkWithSearchInv_toCode]; rfl

theorem EffectiveField.mkWithSearchInv_val_ofCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb}
    (c : (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).Code) :
    val (EffectiveField.mkWithSearchInv_ofCode c) =
      (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
        val_zero val_one val_add val_neg val_mul eqb_iff surj
        comp_add comp_neg comp_mul comp_eqb).val c := by
  rw [EffectiveField.mkWithSearchInv_ofCode]; rfl

theorem EffectiveField.comp_mkWithSearchInv_toCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb} :
    @Computable Code (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).Code prim
      (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).prim
      EffectiveField.mkWithSearchInv_toCode :=
  @Computable.id Code prim

theorem EffectiveField.comp_mkWithSearchInv_ofCode {F : Type*} [Field F]
    {Code : Type} {prim : Primcodable Code} {val : Code → F}
    {zero one : Code} {add : Code → Code → Code} {neg : Code → Code}
    {mul : Code → Code → Code} {eqb : Code → Code → Bool}
    {val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb} :
    @Computable (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).Code Code
      (EffectiveField.mkWithSearchInv Code prim val zero one add neg mul eqb
      val_zero val_one val_add val_neg val_mul eqb_iff surj
      comp_add comp_neg comp_mul comp_eqb).prim prim
      EffectiveField.mkWithSearchInv_ofCode :=
  @Computable.id Code prim

/-- Transport an `EffectiveField` structure along a ring isomorphism `e : F ≃+* F'`. -/
def EffectiveField.ofRingEquiv {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') : EffectiveField F' where
  Code := E.Code
  prim := E.prim
  val := fun c => e (E.val c)
  zero := E.zero
  one := E.one
  add := E.add
  neg := E.neg
  mul := E.mul
  inv := E.inv
  eqb := E.eqb
  val_zero := by rw [E.val_zero, map_zero]
  val_one := by rw [E.val_one, map_one]
  val_add := fun x y => by rw [E.val_add, map_add]
  val_neg := fun x => by rw [E.val_neg, map_neg]
  val_mul := fun x y => by rw [E.val_mul, map_mul]
  val_inv := fun x => by rw [E.val_inv, map_inv₀]
  eqb_iff := fun x y => by rw [E.eqb_iff, e.injective.eq_iff]
  surj := fun a => by
    obtain ⟨c, hc⟩ := E.surj (e.symm a)
    exact ⟨c, by rw [hc, e.apply_symm_apply]⟩
  comp_add := E.comp_add
  comp_neg := E.comp_neg
  comp_mul := E.comp_mul
  comp_inv := E.comp_inv
  comp_eqb := E.comp_eqb

/-- Forward semantic code bridge for `EffectiveField.ofRingEquiv`. -/
noncomputable def EffectiveField.ofRingEquiv_toCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') (c : E.Code) : (E.ofRingEquiv e).Code := c

/-- Inverse semantic code bridge for `EffectiveField.ofRingEquiv`. -/
noncomputable def EffectiveField.ofRingEquiv_ofCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') (c : (E.ofRingEquiv e).Code) : E.Code := c

theorem EffectiveField.ofRingEquiv_val_toCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') (c : E.Code) :
    (E.ofRingEquiv e).val (E.ofRingEquiv_toCode e c) = e (E.val c) := by
  rw [EffectiveField.ofRingEquiv_toCode]; rfl

theorem EffectiveField.ofRingEquiv_val_ofCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') (c : (E.ofRingEquiv e).Code) :
    E.val (E.ofRingEquiv_ofCode e c) = e.symm ((E.ofRingEquiv e).val c) := by
  change E.val c = e.symm (e (E.val c))
  exact (e.symm_apply_apply _).symm

theorem EffectiveField.comp_ofRingEquiv_toCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') :
    @Computable E.Code (E.ofRingEquiv e).Code E.prim (E.ofRingEquiv e).prim
      (E.ofRingEquiv_toCode e) :=
  @Computable.id E.Code E.prim

theorem EffectiveField.comp_ofRingEquiv_ofCode {F F' : Type*} [Field F] [Field F']
    (E : EffectiveField F) (e : F ≃+* F') :
    @Computable (E.ofRingEquiv e).Code E.Code (E.ofRingEquiv e).prim E.prim
      (E.ofRingEquiv_ofCode e) :=
  @Computable.id E.Code E.prim

namespace EffectiveField

variable {F : Type*} [Field F] (E : EffectiveField F)

/-- Computable subtraction on `EffectiveField` codes. -/
def sub (x y : E.Code) : E.Code := E.add x (E.neg y)
/-- Computable division on `EffectiveField` codes. -/
def div (x y : E.Code) : E.Code := E.mul x (E.inv y)
/-- Computable zero test on `EffectiveField` codes. -/
def isZero (x : E.Code) : Bool := E.eqb x E.zero

/-- Computable natural-number power on `EffectiveField` codes. -/
def pow (x : E.Code) : ℕ → E.Code
  | 0 => E.one
  | n + 1 => E.mul (pow x n) x

/-- Computable list sum on `EffectiveField` codes. -/
def sumList (l : List E.Code) : E.Code := l.foldr E.add E.zero
/-- Computable list product on `EffectiveField` codes. -/
def prodList (l : List E.Code) : E.Code := l.foldr E.mul E.one

theorem val_sub (x y : E.Code) : E.val (E.sub x y) = E.val x - E.val y := by
  rw [sub, E.val_add, E.val_neg, sub_eq_add_neg]

theorem val_div (x y : E.Code) : E.val (E.div x y) = E.val x / E.val y := by
  rw [div, E.val_mul, E.val_inv, div_eq_mul_inv]

theorem isZero_iff (x : E.Code) : E.isZero x = true ↔ E.val x = 0 := by
  rw [isZero, E.eqb_iff, E.val_zero]

theorem val_pow (x : E.Code) (n : ℕ) : E.val (E.pow x n) = E.val x ^ n := by
  induction n with
  | zero => rw [pow, pow_zero, E.val_one]
  | succ n ih => rw [pow, E.val_mul, ih, pow_succ]

theorem val_sumList (l : List E.Code) : E.val (E.sumList l) = (l.map E.val).sum := by
  induction l with
  | nil => exact E.val_zero
  | cons a t ih =>
    rw [sumList, List.foldr_cons, E.val_add, ← sumList, ih, List.map_cons, List.sum_cons]

theorem val_prodList (l : List E.Code) : E.val (E.prodList l) = (l.map E.val).prod := by
  induction l with
  | nil => exact E.val_one
  | cons a t ih =>
    rw [prodList, List.foldr_cons, E.val_mul, ← prodList, ih, List.map_cons, List.prod_cons]

theorem comp_sub : @Computable₂ E.Code E.Code E.Code E.prim E.prim E.prim E.sub := by
  let _ : Primcodable E.Code := E.prim
  exact E.comp_add.comp Computable.fst (E.comp_neg.comp Computable.snd)

theorem comp_div : @Computable₂ E.Code E.Code E.Code E.prim E.prim E.prim E.div := by
  let _ : Primcodable E.Code := E.prim
  exact E.comp_mul.comp Computable.fst (E.comp_inv.comp Computable.snd)

theorem comp_isZero : @Computable E.Code Bool E.prim _ E.isZero := by
  let _ : Primcodable E.Code := E.prim
  exact E.comp_eqb.comp Computable.id (Computable.const E.zero)

theorem comp_pow : @Computable₂ E.Code ℕ E.Code E.prim _ E.prim E.pow := by
  let _ : Primcodable E.Code := E.prim
  have hrec : Computable fun p : E.Code × ℕ =>
      Nat.rec (motive := fun _ => E.Code) E.one (fun _ ih => E.mul ih p.1) p.2 :=
    Computable.nat_rec Computable.snd (Computable.const E.one)
      (E.comp_mul.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)).to₂
  refine hrec.of_eq fun ⟨x, n⟩ => ?_
  change Nat.rec (motive := fun _ => E.Code) E.one (fun _ ih => E.mul ih x) n = E.pow x n
  induction n with
  | zero => rfl
  | succ n ih =>
    change E.mul (Nat.rec (motive := fun _ => E.Code) E.one (fun _ ih => E.mul ih x) n) x =
      E.mul (E.pow x n) x
    rw [ih]

theorem comp_sumList : @Computable (List E.Code) E.Code
    (@Primcodable.list E.Code E.prim) E.prim E.sumList := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldr Computable.id (Computable.const E.zero)
    (E.comp_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

theorem comp_prodList : @Computable (List E.Code) E.Code
    (@Primcodable.list E.Code E.prim) E.prim E.prodList := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldr Computable.id (Computable.const E.one)
    (E.comp_mul.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

/-- Representative code for any element `a : F`. -/
noncomputable def rep (a : F) : E.Code := (E.surj a).choose

theorem val_rep (a : F) : E.val (E.rep a) = a := (E.surj a).choose_spec

end EffectiveField

/-! ### Concrete Effective Fields: `ℚ` and Finite Fields -/

/-- Symbolic rational number `(neg?, num, den - 1)` representing `± num / (den + 1) ∈ ℚ`. -/
abbrev SymRat : Type := Bool × ℕ × ℕ

/-- Decode a `SymRat` code into `ℚ`. -/
def symRatVal (r : SymRat) : ℚ :=
  (if r.1 then (-1 : ℚ) else 1) * ((r.2.1 : ℚ) / ((r.2.2 + 1 : ℕ) : ℚ))

theorem symRatVal_eq (s : Bool) (n d : ℕ) :
    symRatVal (s, n, d) = (if s then (-1 : ℚ) else 1) * ((n : ℚ) / ((d + 1 : ℕ) : ℚ)) := by rfl

/-- Negation on `SymRat` codes. -/
def symRatNeg (r : SymRat) : SymRat := (!r.1, r.2.1, r.2.2)

/-- Addition on `SymRat` codes. -/
def symRatAdd (a b : SymRat) : SymRat :=
  let na := a.2.1 * (b.2.2 + 1)
  let nb := b.2.1 * (a.2.2 + 1)
  let den := (a.2.2 + 1) * (b.2.2 + 1) - 1
  cond (a.1 == b.1) (a.1, na + nb, den)
    (if na ≤ nb then (b.1, nb - na, den) else (a.1, na - nb, den))

/-- Multiplication on `SymRat` codes. -/
def symRatMul (a b : SymRat) : SymRat :=
  (xor a.1 b.1, a.2.1 * b.2.1, (a.2.2 + 1) * (b.2.2 + 1) - 1)

/-- Multiplicative inversion on `SymRat` codes (sending `0 ↦ 0`). -/
def symRatInv (a : SymRat) : SymRat :=
  cond (a.2.1 == 0) (false, 0, 0) (a.1, a.2.2 + 1, a.2.1 - 1)

/-- Decidable semantic equality on `SymRat` codes. -/
def symRatEqb (a b : SymRat) : Bool :=
  let lhs := a.2.1 * (b.2.2 + 1)
  let rhs := b.2.1 * (a.2.2 + 1)
  (lhs == 0 && rhs == 0) || (a.1 == b.1 && lhs == rhs)

private theorem symRatVal_neg (r : SymRat) : symRatVal (symRatNeg r) = -symRatVal r := by
  rcases r with ⟨s, n, d⟩
  cases s <;> simp [symRatVal, symRatNeg]

private theorem symRatVal_add (a b : SymRat) :
    symRatVal (symRatAdd a b) = symRatVal a + symRatVal b := by
  rcases a with ⟨sa, na, da⟩
  rcases b with ⟨sb, nb, db⟩
  have hda : ((da + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hdb : ((db + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hden : ((da + 1) * (db + 1) - 1 + 1 : ℕ) = (da + 1) * (db + 1) := by
    have : 1 ≤ (da + 1) * (db + 1) := Nat.mul_pos (Nat.succ_pos da) (Nat.succ_pos db)
    omega
  cases sa <;> cases sb
  · simp only [symRatAdd, beq_self_eq_true, Bool.cond_true, symRatVal, Bool.false_eq_true,
      ↓reduceIte, one_mul, hden, Nat.cast_add, Nat.cast_mul]
    field_simp
  · by_cases hle : na * (db + 1) ≤ nb * (da + 1)
    · have hbe : (false == true) = false := rfl
      simp only [symRatAdd, hbe, Bool.cond_false, hle, ↓reduceIte, symRatVal, Bool.false_eq_true,
        one_mul, neg_mul, hden, Nat.cast_sub hle, Nat.cast_mul]
      field_simp
      ring
    · have hlt : nb * (da + 1) ≤ na * (db + 1) := Nat.le_of_not_ge hle
      have hbe : (false == true) = false := rfl
      simp only [symRatAdd, hbe, Bool.cond_false, hle, ↓reduceIte, symRatVal, Bool.false_eq_true,
        one_mul, neg_mul, hden, Nat.cast_sub hlt, Nat.cast_mul]
      field_simp
      ring
  · by_cases hle : na * (db + 1) ≤ nb * (da + 1)
    · have hbe : (true == false) = false := rfl
      simp only [symRatAdd, hbe, Bool.cond_false, hle, ↓reduceIte, symRatVal, Bool.false_eq_true,
        one_mul, neg_mul, hden, Nat.cast_sub hle, Nat.cast_mul]
      field_simp
      ring
    · have hlt : nb * (da + 1) ≤ na * (db + 1) := Nat.le_of_not_ge hle
      have hbe : (true == false) = false := rfl
      simp only [symRatAdd, hbe, Bool.cond_false, hle, ↓reduceIte, symRatVal, Bool.false_eq_true,
        one_mul, neg_mul, hden, Nat.cast_sub hlt, Nat.cast_mul]
      field_simp
      ring
  · simp only [symRatAdd, beq_self_eq_true, Bool.cond_true, symRatVal, ↓reduceIte,
      neg_mul, one_mul, hden, Nat.cast_add, Nat.cast_mul]
    field_simp
    ring

private theorem symRatVal_mul (a b : SymRat) :
    symRatVal (symRatMul a b) = symRatVal a * symRatVal b := by
  rcases a with ⟨sa, na, da⟩
  rcases b with ⟨sb, nb, db⟩
  have hden : ((da + 1) * (db + 1) - 1 + 1 : ℕ) = (da + 1) * (db + 1) := by
    have : 1 ≤ (da + 1) * (db + 1) := Nat.mul_pos (Nat.succ_pos da) (Nat.succ_pos db)
    omega
  cases sa <;> cases sb <;>
    simp only [symRatMul, symRatVal, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, hden, Nat.cast_mul] <;> ring

private theorem symRatVal_inv (a : SymRat) : symRatVal (symRatInv a) = (symRatVal a)⁻¹ := by
  rcases a with ⟨sa, na, da⟩
  by_cases h0 : na = 0
  · subst h0
    cases sa <;> simp [symRatInv, symRatVal]
  · have hsub : na - 1 + 1 = na := by omega
    have hbeq : (na == 0) = false := beq_false_of_ne h0
    cases sa <;> simp [symRatInv, hbeq, symRatVal, hsub]

private theorem symRatEqb_iff (a b : SymRat) :
    symRatEqb a b = true ↔ symRatVal a = symRatVal b := by
  rcases a with ⟨sa, na, da⟩
  rcases b with ⟨sb, nb, db⟩
  have hda : ((da + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hdb : ((db + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [symRatEqb, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  cases sa <;> cases sb <;> simp only [symRatVal, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_mul, Bool.true_eq_false, false_and, or_false, true_and]
  · constructor
    · rintro (⟨h1, h2⟩ | h)
      · have hna : na = 0 := (Nat.mul_eq_zero.mp h1).resolve_right (Nat.succ_ne_zero _)
        have hnb : nb = 0 := (Nat.mul_eq_zero.mp h2).resolve_right (Nat.succ_ne_zero _)
        simp [hna, hnb]
      · rw [div_eq_div_iff hda hdb]
        exact_mod_cast h
    · intro h
      right
      rw [div_eq_div_iff hda hdb] at h
      exact_mod_cast h
  · constructor
    · rintro ⟨h1, h2⟩
      have hna : na = 0 := (Nat.mul_eq_zero.mp h1).resolve_right (Nat.succ_ne_zero _)
      have hnb : nb = 0 := (Nat.mul_eq_zero.mp h2).resolve_right (Nat.succ_ne_zero _)
      simp [hna, hnb]
    · intro h
      have hnn1 : (0 : ℚ) ≤ (na : ℚ) / ((da + 1 : ℕ) : ℚ) := by positivity
      have hnn2 : (0 : ℚ) ≤ (nb : ℚ) / ((db + 1 : ℕ) : ℚ) := by positivity
      have hna0 : (na : ℚ) / ((da + 1 : ℕ) : ℚ) = 0 := by linarith
      have hnb0 : (nb : ℚ) / ((db + 1 : ℕ) : ℚ) = 0 := by linarith
      have ha0 : na = 0 := by
        have := (div_eq_zero_iff.mp hna0).resolve_right hda
        exact_mod_cast this
      have hb0 : nb = 0 := by
        have := (div_eq_zero_iff.mp hnb0).resolve_right hdb
        exact_mod_cast this
      simp [ha0, hb0]
  · constructor
    · rintro ⟨h1, h2⟩
      have hna : na = 0 := (Nat.mul_eq_zero.mp h1).resolve_right (Nat.succ_ne_zero _)
      have hnb : nb = 0 := (Nat.mul_eq_zero.mp h2).resolve_right (Nat.succ_ne_zero _)
      simp [hna, hnb]
    · intro h
      have hnn1 : (0 : ℚ) ≤ (na : ℚ) / ((da + 1 : ℕ) : ℚ) := by positivity
      have hnn2 : (0 : ℚ) ≤ (nb : ℚ) / ((db + 1 : ℕ) : ℚ) := by positivity
      have hna0 : (na : ℚ) / ((da + 1 : ℕ) : ℚ) = 0 := by linarith
      have hnb0 : (nb : ℚ) / ((db + 1 : ℕ) : ℚ) = 0 := by linarith
      have ha0 : na = 0 := by
        have := (div_eq_zero_iff.mp hna0).resolve_right hda
        exact_mod_cast this
      have hb0 : nb = 0 := by
        have := (div_eq_zero_iff.mp hnb0).resolve_right hdb
        exact_mod_cast this
      simp [ha0, hb0]
  · constructor
    · rintro (⟨h1, h2⟩ | h)
      · have hna : na = 0 := (Nat.mul_eq_zero.mp h1).resolve_right (Nat.succ_ne_zero _)
        have hnb : nb = 0 := (Nat.mul_eq_zero.mp h2).resolve_right (Nat.succ_ne_zero _)
        simp [hna, hnb]
      · congr 1
        rw [div_eq_div_iff hda hdb]
        exact_mod_cast h
    · intro h
      right
      have h' := neg_inj.mp h
      rw [div_eq_div_iff hda hdb] at h'
      exact_mod_cast h'

/-- Effective presentation of the rational field `ℚ`. -/
def effectiveRat : EffectiveField ℚ where
  Code := SymRat
  prim := inferInstance
  val := symRatVal
  zero := (false, 0, 0)
  one := (false, 1, 0)
  add := symRatAdd
  neg := symRatNeg
  mul := symRatMul
  inv := symRatInv
  eqb := symRatEqb
  val_zero := by simp [symRatVal]
  val_one := by simp [symRatVal]
  val_add := symRatVal_add
  val_neg := symRatVal_neg
  val_mul := symRatVal_mul
  val_inv := symRatVal_inv
  eqb_iff := symRatEqb_iff
  surj := fun q => by
    refine ⟨(decide (q.num < 0), q.num.natAbs, q.den - 1), ?_⟩
    have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
    have hnum : (if decide (q.num < 0) = true then (-1 : ℚ) else 1) * (q.num.natAbs : ℚ) =
        (q.num : ℚ) := by
      have hcast : (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) := rfl
      by_cases hneg : q.num < 0
      · simp only [decide_eq_true_eq, hneg, ↓reduceIte, neg_mul, one_mul]
        rw [hcast, Int.ofNat_natAbs_of_nonpos (le_of_lt hneg), Int.cast_neg, neg_neg]
      · simp only [decide_eq_true_eq, hneg, ↓reduceIte, one_mul]
        rw [hcast, Int.natAbs_of_nonneg (not_lt.mp hneg)]
    simp only [symRatVal, hden, ← mul_div_assoc, hnum]
    exact q.num_div_den
  comp_add := by
    have hna : Primrec fun p : SymRat × SymRat => p.1.2.1 * (p.2.2.2 + 1) :=
      Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hnb : Primrec fun p : SymRat × SymRat => p.2.2.1 * (p.1.2.2 + 1) :=
      Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hden : Primrec fun p : SymRat × SymRat => (p.1.2.2 + 1) * (p.2.2.2 + 1) - 1 :=
      Primrec.nat_sub.comp
        (Primrec.nat_mul.comp
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.const 1)
    exact (Primrec.cond
      (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_add.comp hna hnb) hden))
      (Primrec.ite (Primrec.nat_le.comp hna hnb)
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.pair (Primrec.nat_sub.comp hnb hna) hden))
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.nat_sub.comp hna hnb) hden)))).to_comp
  comp_neg :=
    (Primrec.pair (Primrec.not.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to_comp
  comp_mul := by
    have hxor : Primrec₂ xor := Primrec.dom_bool₂ xor
    exact (Primrec.pair (hxor.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.pair
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_sub.comp
          (Primrec.nat_mul.comp
            (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
          (Primrec.const 1)))).to_comp
  comp_inv :=
    (Primrec.cond
      (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const ((false, 0, 0) : SymRat))
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))))).to_comp
  comp_eqb := by
    have hlhs : Primrec fun p : SymRat × SymRat => p.1.2.1 * (p.2.2.2 + 1) :=
      Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hrhs : Primrec fun p : SymRat × SymRat => p.2.2.1 * (p.1.2.2 + 1) :=
      Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    exact (Primrec.or.comp
      (Primrec.and.comp (Primrec.beq.comp hlhs (Primrec.const 0))
        (Primrec.beq.comp hrhs (Primrec.const 0)))
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.beq.comp hlhs hrhs))).to_comp

/-- Effective presentation of any finite field `F` via `Fin (Fintype.card F)`. -/
noncomputable def effectiveFiniteField (F : Type*) [Field F] [Fintype F] : EffectiveField F := by
  classical
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  refine
    { Code := Fin (Fintype.card F)
      prim := inferInstance
      val := e.symm
      zero := e 0
      one := e 1
      add := fun x y => e (e.symm x + e.symm y)
      neg := fun x => e (-e.symm x)
      mul := fun x y => e (e.symm x * e.symm y)
      inv := fun x => e ((e.symm x)⁻¹)
      eqb := fun x y => decide (x = y)
      val_zero := e.symm_apply_apply 0
      val_one := e.symm_apply_apply 1
      val_add := fun x y => e.symm_apply_apply _
      val_neg := fun x => e.symm_apply_apply _
      val_mul := fun x y => e.symm_apply_apply _
      val_inv := fun x => e.symm_apply_apply _
      eqb_iff := fun x y => by simp [e.symm.injective.eq_iff]
      surj := fun a => ⟨e a, e.symm_apply_apply a⟩
      comp_add := (Primrec.dom_finite fun p : Fin _ × Fin _ => e (e.symm p.1 + e.symm p.2)).to_comp
      comp_neg := (Primrec.dom_finite fun x : Fin _ => e (-e.symm x)).to_comp
      comp_mul := (Primrec.dom_finite fun p : Fin _ × Fin _ => e (e.symm p.1 * e.symm p.2)).to_comp
      comp_inv := (Primrec.dom_finite fun x : Fin _ => e ((e.symm x)⁻¹)).to_comp
      comp_eqb := (Primrec.dom_finite fun p : Fin _ × Fin _ => decide (p.1 = p.2)).to_comp }

/-- Any function `f : F → F` on a finite field is computable on `(effectiveFiniteField F).Code`. -/
noncomputable def effectiveFiniteField_map (F : Type*) [Field F] [Fintype F] (f : F → F) :
    (effectiveFiniteField F).Code → (effectiveFiniteField F).Code := by
  classical
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  exact fun c => e (f (e.symm c))

theorem effectiveFiniteField_map_val (F : Type*) [Field F] [Fintype F] (f : F → F)
    (c : (effectiveFiniteField F).Code) :
    (effectiveFiniteField F).val (effectiveFiniteField_map F f c) =
      f ((effectiveFiniteField F).val c) := by
  classical
  exact (Fintype.equivFin F).symm_apply_apply _

theorem comp_effectiveFiniteField_map (F : Type*) [Field F] [Fintype F] (f : F → F) :
    @Computable (effectiveFiniteField F).Code (effectiveFiniteField F).Code
      (effectiveFiniteField F).prim (effectiveFiniteField F).prim
      (effectiveFiniteField_map F f) := by
  classical
  exact (@Primrec.dom_finite (Fin (Fintype.card F)) (Fin (Fintype.card F)) _ _ _
    (effectiveFiniteField_map F f)).to_comp

/-- Complete enumeration of all codes of a finite field `F`. -/
noncomputable def effectiveFiniteField_allCodes (F : Type*) [Field F] [Fintype F] :
    List (effectiveFiniteField F).Code :=
  List.finRange (Fintype.card F)

theorem effectiveFiniteField_allCodes_surj (F : Type*) [Field F] [Fintype F] (a : F) :
    ∃ c ∈ effectiveFiniteField_allCodes F, (effectiveFiniteField F).val c = a := by
  classical
  refine ⟨Fintype.equivFin F a, List.mem_finRange _, (Fintype.equivFin F).symm_apply_apply a⟩

/-- Semantic code bridge `SymRat → effectiveRat.Code`. -/
noncomputable def symRatToCode (r : SymRat) : effectiveRat.Code := r

/-- Semantic code bridge `effectiveRat.Code → SymRat`. -/
noncomputable def codeToSymRat (c : effectiveRat.Code) : SymRat := c

theorem val_symRatToCode (r : SymRat) : effectiveRat.val (symRatToCode r) = symRatVal r := by
  rw [symRatToCode]; rfl

theorem val_codeToSymRat (c : effectiveRat.Code) :
    symRatVal (codeToSymRat c) = effectiveRat.val c := by
  rw [codeToSymRat]; rfl

theorem comp_symRatToCode : @Computable SymRat effectiveRat.Code _ effectiveRat.prim
    symRatToCode := by
  exact @Computable.id SymRat _

theorem comp_codeToSymRat : @Computable effectiveRat.Code SymRat effectiveRat.prim _
    codeToSymRat := by
  exact @Computable.id SymRat _

end EffectiveFieldSection

end Papers.arxiv_2607_02751
