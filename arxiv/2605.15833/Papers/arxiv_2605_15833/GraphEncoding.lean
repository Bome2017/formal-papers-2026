module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Papers.arxiv_2605_15833.Defs

import Mathlib.Tactic.Ring

/-!
# Canonical Finite Graph and Temporal Walk Encodings for `Turing.FinTM2`

This module formalizes canonical finite-alphabet list encodings, injectivity theorems, fixed-width
unary array operations, and polynomial-time projections and builders for static graphs, temporal
graphs, and temporal walks used by the algorithmic results of Ivan Lahtin and Viktor Zamaraev,
*"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved
under standard Lean axioms.

## Main declarations

* `encodeOptionList`, `encodeOptionList_injective`, `computableInPolyTime_option_some`,
  `encodeProdList_injective`, and `unaryUnit_injective`: canonical `Option` and product list
  encoding combinators and injectivity theorems.
* `natCellEncode`, `natArrayRead`, and `natArrayWrite`: fixed-width unary array operations on
  `List Bool` with read-over-write laws and polynomial-time combinators.
* `FinStaticGraph`, `encodeFinStaticGraph`, `encodeFinStaticGraph_injective`, and
  `decodeBitMatrixGraph`: canonical finite static graph encoding and bit-matrix decoding.
* `FinTemporalGraph`, `encodeFinTemporalGraph`, `encodeFinTemporalGraph_injective`, and
  `temporalAdjBool`: canonical finite temporal graph encoding and polynomial-time projections and
  snapshot adjacency queries.
* `FinTemporalWalk`, `encodeFinTemporalWalk`, `encodeFinTemporalWalk_injective`, and
  `computableInPolyTime_mkFinTemporalWalk`: canonical finite temporal walk encoding and
  polynomial-time builder combinator.

## Source correspondence

* `main.tex`, Section 1.1 and Section 3 (`\label{sec:unknown-tree}`,
  lines 159–175 and 539–632): canonical `Turing.FinTM2` encodings of finite temporal graphs,
  spanning trees, and exploration schedules underlying `\label{th:k-def-exploration-alg}`, and
  `\label{lem:find-good-tree}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-! ### Option Encoding, Pair Injectivity, and Fixed-Width `flatMap` Indexing -/

/-- Canonical finite-alphabet list encoding of `Option β`, mapping `none` to `[Sum.inl false]` and
`some y` to `Sum.inl true :: (eb y).map Sum.inr`. -/
def encodeOptionList {β βΓ : Type} (eb : β → List βΓ) : Option β → List (Bool ⊕ βΓ)
  | none => [Sum.inl false]
  | some y => Sum.inl true :: (eb y).map Sum.inr

theorem encodeOptionList_def {β βΓ : Type} (eb : β → List βΓ) (o : Option β) :
    encodeOptionList eb o =
      match o with | none => [Sum.inl false] | some y => Sum.inl true :: (eb y).map Sum.inr := by
  cases o <;> rfl

@[simp] theorem encodeOptionList_none {β βΓ : Type} (eb : β → List βΓ) :
    encodeOptionList eb none = [Sum.inl false] := by rfl

@[simp] theorem encodeOptionList_some {β βΓ : Type} (eb : β → List βΓ) (y : β) :
    encodeOptionList eb (some y) = Sum.inl true :: (eb y).map Sum.inr := by rfl

/-- `encodeOptionList eb` is injective whenever `eb` is injective. -/
theorem encodeOptionList_injective {β βΓ : Type} {eb : β → List βΓ} (heb : Function.Injective eb) :
    Function.Injective (encodeOptionList eb) := by
  rintro (_ | y₁) (_ | y₂) h <;> simp only [encodeOptionList_none, encodeOptionList_some] at h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (heb ((List.map_injective_iff.mpr Sum.inr_injective) (List.cons.inj h).2))

/-- Wrapping a polynomial-time computable function in `some` is polynomial-time computable. -/
theorem computableInPolyTime_option_some {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (encodeOptionList eb) (fun x ↦ some (f x)) := by
  rcases computableInPolyTime_iff.mp
      ((computableInPolyTime_const ea encodeBool true).prodMk hf) with ⟨M⟩
  have hout : ∀ x, TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (ea x))
      (some (List.map M.outputAlphabet.invFun (encodeOptionList eb (some (f x)))))
      (M.time.eval (ea x).length) := fun x ↦ by
    simpa [encodeProdList_apply, encodeBool] using M.outputsFun x
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := hout }⟩

/-- Left-summand filter projection on `αΓ ⊕ βΓ`. -/
def projInl {αΓ βΓ : Type} : αΓ ⊕ βΓ → Option αΓ
  | Sum.inl a => some a
  | Sum.inr _ => none

/-- Right-summand filter projection on `αΓ ⊕ βΓ`. -/
def projInr {αΓ βΓ : Type} : αΓ ⊕ βΓ → Option βΓ
  | Sum.inl _ => none
  | Sum.inr b => some b

/-- Filtering `L₁.map Sum.inl ++ L₂.map Sum.inr` by `projInl` recovers `L₁`. -/
theorem filterMap_projInl_append {αΓ βΓ : Type} (L₁ : List αΓ) (L₂ : List βΓ) :
    (L₁.map Sum.inl ++ L₂.map Sum.inr).filterMap projInl = L₁ := by
  rw [List.filterMap_append]
  have h1 : (L₁.map (Sum.inl : αΓ → αΓ ⊕ βΓ)).filterMap projInl = L₁ := by
    induction L₁ with | nil => rfl | cons a _ ih => exact congrArg (a :: ·) ih
  have h2 : (L₂.map (Sum.inr : βΓ → αΓ ⊕ βΓ)).filterMap projInl = [] := by
    induction L₂ with | nil => rfl | cons _ _ ih => exact ih
  rw [h1, h2, List.append_nil]

/-- Filtering `L₁.map Sum.inl ++ L₂.map Sum.inr` by `projInr` recovers `L₂`. -/
theorem filterMap_projInr_append {αΓ βΓ : Type} (L₁ : List αΓ) (L₂ : List βΓ) :
    (L₁.map Sum.inl ++ L₂.map Sum.inr).filterMap projInr = L₂ := by
  rw [List.filterMap_append]
  have h1 : (L₁.map (Sum.inl : αΓ → αΓ ⊕ βΓ)).filterMap projInr = [] := by
    induction L₁ with | nil => rfl | cons _ _ ih => exact ih
  have h2 : (L₂.map (Sum.inr : βΓ → αΓ ⊕ βΓ)).filterMap projInr = L₂ := by
    induction L₂ with | nil => rfl | cons b _ ih => exact congrArg (b :: ·) ih
  rw [h1, h2, List.nil_append]

/-- `encodeProdList ea eb` is injective whenever `ea` and `eb` are injective. -/
theorem encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha := congrArg (List.filterMap projInl) h
  have hb := congrArg (List.filterMap projInr) h
  simp only [encodeProdList_apply, filterMap_projInl_append, filterMap_projInr_append] at ha hb
  exact Prod.ext (hea ha) (heb hb)

/-- `unaryUnit` is injective on `ℕ`. -/
theorem unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [length_unaryUnit] using congrArg List.length h

private lemma length_flatMap_of_eq {α β : Type*} (L : List α) (f : α → List β) (W : ℕ)
    (hf : ∀ x ∈ L, (f x).length = W) : (L.flatMap f).length = L.length * W := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x List.mem_cons_self, ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)), Nat.add_one_mul]
    omega

private lemma getD_flatMap_of_eq {α β : Type*} (L : List α) (f : α → List β) (W : ℕ)
    (hf : ∀ x ∈ L, (f x).length = W) {i : ℕ} (hi : i < L.length) {k : ℕ} (hk : k < W) (d : β) :
    (L.flatMap f).getD (i * W + k) d = (f L[i]).getD k d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hfx : (f x).length = W := hf x List.mem_cons_self
    cases i with
    | zero =>
      have hk' : k < (f x).length := by omega
      simp [List.getD, List.getElem?_append_left hk']
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hge : (f x).length ≤ (j + 1) * W + k := by rw [hfx, Nat.add_one_mul]; omega
      have hsub : (j + 1) * W + k - (f x).length = j * W + k := by rw [hfx, Nat.add_one_mul]; omega
      simp only [List.flatMap_cons, List.getD, List.getElem?_append_right hge, hsub,
        List.getElem_cons_succ]
      exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) hj

private lemma getD_flatMap_finRange {β : Type*} {m W : ℕ} (f : Fin m → List β)
    (hf : ∀ i : Fin m, (f i).length = W) (i : Fin m) {k : ℕ} (hk : k < W) (d : β) :
    ((List.finRange m).flatMap f).getD (i.1 * W + k) d = (f i).getD k d := by
  simpa using getD_flatMap_of_eq (List.finRange m) f W (fun x _ ↦ hf x)
    (i := i.1) (by simp) hk d

/-- Bounds, quotient, and remainder for row-major index `u.1 * n + v.1` on `Fin n`. -/
theorem fin_pair_idx_props {n : ℕ} (u v : Fin n) :
    u.1 * n + v.1 < n * n ∧ (u.1 * n + v.1) / n = u.1 ∧ (u.1 * n + v.1) % n = v.1 :=
  ⟨calc u.1 * n + v.1 < u.1 * n + n := by omega
      _ = (u.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n u.2,
   by rw [Nat.mul_comm u.1 n, Nat.mul_add_div u.pos, Nat.div_eq_of_lt v.2, Nat.add_zero],
   by rw [Nat.mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]⟩

/-- Row-major index `u.1 * n + v.1` is injective on `Fin n × Fin n`. -/
theorem fin_pair_idx_inj {n : ℕ} (a b c d : Fin n) :
    a.1 * n + b.1 = c.1 * n + d.1 ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hd := congrArg (· / n) h; have hm := congrArg (· % n) h
  rw [(fin_pair_idx_props a b).2.1, (fin_pair_idx_props c d).2.1] at hd
  rw [(fin_pair_idx_props a b).2.2, (fin_pair_idx_props c d).2.2] at hm
  exact ⟨Fin.ext hd, Fin.ext hm⟩

/-! ### Reusable Fixed-Width Unary `NatArray` Combinators -/

/-- Fixed-width unary cell encoding of `v` in width `W` (`true` on `0 .. min v W - 1`). -/
def natCellEncode (W v : ℕ) : List Bool := (List.range W).map (fun k ↦ decide (k < v))

theorem natCellEncode_def (W v : ℕ) :
    natCellEncode W v = (List.range W).map (fun k ↦ decide (k < v)) := by rfl

@[simp] theorem length_natCellEncode (W v : ℕ) : (natCellEncode W v).length = W := by
  simp [natCellEncode]

/-- `natCellEncode W v` equals `min v W` copies of `true` followed by `W - v` copies of `false`. -/
theorem natCellEncode_eq_replicate_append (W v : ℕ) :
    natCellEncode W v = List.replicate (min v W) true ++ List.replicate (W - v) false := by
  refine List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_
  simp only [natCellEncode, List.length_map, List.length_range] at hk₁
  simp only [natCellEncode, List.getElem_map, List.getElem_range]
  by_cases hkv : k < v
  · rw [List.getElem_append_left (by simp; omega)]; simp [hkv]
  · rw [List.getElem_append_right (by simp; omega)]; simp [hkv]

/-- Read cell `i` from a width-`W` unary Boolean array `arr`. -/
def natArrayRead (arr : List Bool) (W i : ℕ) : ℕ :=
  ((List.range W).filter (fun k ↦ arr.getD (i * W + k) false)).length

theorem natArrayRead_def (arr : List Bool) (W i : ℕ) :
    natArrayRead arr W i = ((List.range W).filter (fun k ↦ arr.getD (i * W + k) false)).length := by
  rfl

/-- Every cell read from a width-`W` unary array is at most `W`. -/
theorem natArrayRead_le (arr : List Bool) (W i : ℕ) : natArrayRead arr W i ≤ W :=
  (List.length_filter_le _ _).trans (by simp)

/-- Reading any index of `List.replicate n false` with default `false` yields `false`. -/
theorem getD_replicate_false (n pos : ℕ) :
    (List.replicate n false).getD pos false = false := by
  simp only [List.getD]; cases h : (List.replicate n false)[pos]? with
  | none => rfl | some b => exact (List.mem_replicate.mp (List.mem_of_getElem? h)).2
@[simp] theorem natArrayRead_replicate_false (n W i : ℕ) :
    natArrayRead (List.replicate n false) W i = 0 := by
  rw [natArrayRead_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k _; rw [getD_replicate_false]; decide
private lemma count_range_decide_lt (W v : ℕ) :
    ((List.range W).filter (fun k ↦ decide (k < v))).length = min v W := by
  induction W with | zero => simp | succ W ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : W < v <;> [ (simp [h]; omega); (simp [h]; omega) ]
/-- Overwrite cell `i` with `min v W` in an `M`-cell, width-`W` unary Boolean array `arr`. -/
def natArrayWrite (arr : List Bool) (M W i v : ℕ) : List Bool :=
  (List.range (M * W)).map (fun pos ↦
    if pos / W == i then decide (pos % W < v) else arr.getD pos false)
theorem natArrayWrite_def (arr : List Bool) (M W i v : ℕ) :
    natArrayWrite arr M W i v = (List.range (M * W)).map (fun pos ↦
      if pos / W == i then decide (pos % W < v) else arr.getD pos false) := by rfl
@[simp] theorem length_natArrayWrite (arr : List Bool) (M W i v : ℕ) :
    (natArrayWrite arr M W i v).length = M * W := by simp [natArrayWrite]

/-- Read-over-write law for fixed-width unary arrays at any valid cell index `j < M`. -/
@[simp] theorem natArrayRead_natArrayWrite (arr : List Bool) (M W i v j : ℕ) (hj : j < M) :
    natArrayRead (natArrayWrite arr M W i v) W j =
      if j = i then min v W else natArrayRead arr W j := by
  by_cases hW0 : W = 0
  · subst hW0; simp [natArrayRead]
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    have hcongr : ∀ k ∈ List.range W,
        (natArrayWrite arr M W i v).getD (j * W + k) false =
          (if j = i then decide (k < v) else arr.getD (j * W + k) false) := fun k hk ↦ by
      simp only [List.mem_range] at hk
      have hpos : j * W + k < M * W :=
        calc j * W + k < (j + 1) * W := by rw [Nat.add_one_mul]; omega
          _ ≤ M * W := Nat.mul_le_mul_right W hj
      have hdiv : (j * W + k) / W = j := by
        rw [Nat.mul_comm j W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (j * W + k) % W = k := by
        rw [Nat.mul_comm j W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [List.getD_eq_getElem _ _ (by simp [hpos])]
      simp only [natArrayWrite, List.getElem_map, List.getElem_range, hdiv, hmod]
      by_cases hji : j = i <;> simp [hji]
    rw [natArrayRead_def, List.filter_congr hcongr]
    by_cases hji : j = i <;> simp [hji, count_range_decide_lt, natArrayRead_def]

/-- Reading cell `i : Fin M` of a flatMap of fixed-width unary cells returns `min (f i) W`. -/
theorem natArrayRead_flatMap_natCellEncode {M W : ℕ} (f : Fin M → ℕ) (i : Fin M) :
    natArrayRead ((List.finRange M).flatMap fun k ↦ natCellEncode W (f k)) W i.1 = min (f i) W := by
  rw [natArrayRead_def]
  have hcongr : ∀ k ∈ List.range W,
      ((List.finRange M).flatMap fun r ↦ natCellEncode W (f r)).getD (i.1 * W + k) false =
        decide (k < f i) := fun k hk ↦ by
    simp only [List.mem_range] at hk
    rw [getD_flatMap_finRange _ (fun r ↦ length_natCellEncode W (f r)) i hk false,
      List.getD_eq_getElem _ _ (by simp [hk])]
    simp [natCellEncode]
  rw [List.filter_congr hcongr, count_range_decide_lt]

/-- Parameterized polynomial-time combinator for `natCellEncode`. -/
theorem computableInPolyTime_natCellEncode_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fW fv : α → ℕ} (hW : ComputableInPolyTime ea unaryUnit fW)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ natCellEncode (fW x) (fv x)) :=
  hW.build_bool_list ((psnd.prodMk (pfst.comp hv)).comp computableInPolyTime_lt_unary)

/-- Tuple polynomial-time computability of `natCellEncode`. -/
theorem computableInPolyTime_natCellEncode :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ natCellEncode p.1 p.2) :=
  computableInPolyTime_natCellEncode_of pfst psnd

/-- Parameterized polynomial-time combinator for `natArrayRead`. -/
theorem computableInPolyTime_natArrayRead_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {farr : α → List Bool} {fW fi : α → ℕ}
    (harr : ComputableInPolyTime ea (id : List Bool → List Bool) farr)
    (hW : ComputableInPolyTime ea unaryUnit fW) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ natArrayRead (farr x) (fW x) (fi x)) := by
  have hidx := ((((pfst.comp hi).prodMk (pfst.comp hW)).comp computableInPolyTime_mul_unary).prodMk
    psnd).comp computableInPolyTime_add_unary
  exact hW.count_lt (((pfst.comp harr).prodMk hidx).comp computableInPolyTime_list_getD)

/-- Tuple polynomial-time computability of `natArrayRead`. -/
theorem computableInPolyTime_natArrayRead :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      unaryUnit (fun p ↦ natArrayRead p.1.1 p.1.2 p.2) :=
  computableInPolyTime_natArrayRead_of (pfst.comp pfst) (pfst.comp psnd) psnd

/-- Parameterized polynomial-time combinator for `natArrayWrite`. -/
theorem computableInPolyTime_natArrayWrite_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {farr : α → List Bool} {fM fW fi fv : α → ℕ}
    (harr : ComputableInPolyTime ea (id : List Bool → List Bool) farr)
    (hM : ComputableInPolyTime ea unaryUnit fM) (hW : ComputableInPolyTime ea unaryUnit fW)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ natArrayWrite (farr x) (fM x) (fW x) (fi x) (fv x)) := by
  have hMW := (hM.prodMk hW).comp computableInPolyTime_mul_unary
  have hdiv := (psnd.prodMk (pfst.comp hW)).comp computableInPolyTime_div_unary
  have hmod := (psnd.prodMk (pfst.comp hW)).comp computableInPolyTime_mod_unary
  have hcond := (hdiv.prodMk (pfst.comp hi)).comp computableInPolyTime_eq_unary
  have hlt := (hmod.prodMk (pfst.comp hv)).comp computableInPolyTime_lt_unary
  have hold := ((pfst.comp harr).prodMk psnd).comp computableInPolyTime_list_getD
  refine (hMW.build_bool_list (ComputableInPolyTime.ite hcond hlt hold)).of_eq fun x ↦ ?_
  refine List.map_congr_left fun pos _ ↦ ?_
  by_cases h : pos / fW x = fi x <;> simp [h]

/-- Tuple polynomial-time computability of `natArrayWrite`. -/
theorem computableInPolyTime_natArrayWrite :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
        (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool)
      (fun p ↦ natArrayWrite p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
  computableInPolyTime_natArrayWrite_of (pfst.comp pfst) ((pfst.comp psnd).comp pfst)
    ((pfst.comp psnd).comp psnd) (psnd.comp pfst) (psnd.comp psnd)

/-! ### Canonical Finite Static Graph, Temporal Graph, and Temporal Walk Encodings -/

/-- Bundled finite static graph `(n, H)` on vertex set `Fin n`. -/
abbrev FinStaticGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Row-major `n × n` adjacency bit list of a finite static graph `H : FinStaticGraph`. -/
noncomputable def staticGraphBits (H : FinStaticGraph) : List Bool :=
  (List.finRange H.1).flatMap fun u ↦
    (List.finRange H.1).map fun v ↦ let _ := Classical.decRel H.2.Adj; decide (H.2.Adj u v)

theorem staticGraphBits_def (H : FinStaticGraph) : staticGraphBits H =
    (List.finRange H.1).flatMap fun u ↦
      (List.finRange H.1).map fun v ↦ let _ := Classical.decRel H.2.Adj; decide (H.2.Adj u v) := by
  rfl

@[simp] theorem length_staticGraphBits (H : FinStaticGraph) :
    (staticGraphBits H).length = H.1 * H.1 := by
  rw [staticGraphBits_def, length_flatMap_of_eq _ _ H.1] <;> simp

theorem getD_staticGraphBits (H : FinStaticGraph) (u v : Fin H.1) :
    (staticGraphBits H).getD (u.1 * H.1 + v.1) false =
      (let _ := Classical.decRel H.2.Adj; decide (H.2.Adj u v)) := by
  rw [staticGraphBits_def, getD_flatMap_finRange _ (fun _ ↦ by simp) u v.2 false,
    List.getD_eq_getElem _ _ (by simp [v.2])]
  simp

/-- Canonical finite-alphabet encoding of `H : FinStaticGraph`, pairing `unaryUnit H.1` with its
`H.1 × H.1` adjacency bit matrix. -/
noncomputable def encodeFinStaticGraph (H : FinStaticGraph) : List (Unit ⊕ Bool) :=
  encodeProdList unaryUnit (id : List Bool → List Bool)
    (H.1, (List.finRange H.1).flatMap fun u ↦
      (List.finRange H.1).map fun v ↦ let _ := Classical.decRel H.2.Adj; decide (H.2.Adj u v))

theorem encodeFinStaticGraph_def (H : FinStaticGraph) :
    encodeFinStaticGraph H =
      encodeProdList unaryUnit (id : List Bool → List Bool) (H.1, staticGraphBits H) := by rfl

/-- `encodeFinStaticGraph` is injective on `FinStaticGraph`. -/
theorem encodeFinStaticGraph_injective : Function.Injective encodeFinStaticGraph := by
  rintro ⟨n₁, G₁⟩ ⟨n₂, G₂⟩ h
  have hprod := encodeProdList_injective unaryUnit_injective Function.injective_id h
  have hn : n₁ = n₂ := congrArg Prod.fst hprod; subst hn
  have hbits : staticGraphBits ⟨n₁, G₁⟩ = staticGraphBits ⟨n₁, G₂⟩ := congrArg Prod.snd hprod
  congr 1; ext u v
  have huv := congrArg (fun L ↦ L.getD (u.1 * n₁ + v.1) false) hbits
  rw [getD_staticGraphBits, getD_staticGraphBits] at huv; dsimp only at huv
  let _ := Classical.decRel G₁.Adj; let _ := Classical.decRel G₂.Adj
  exact decide_eq_decide.mp huv

/-- Projecting vertex count `H.1` from `encodeFinStaticGraph` is computable in polynomial time. -/
theorem computableInPolyTime_staticNumVerts :
    ComputableInPolyTime encodeFinStaticGraph unaryUnit (fun H : FinStaticGraph ↦ H.1) :=
  (computableInPolyTime_filterMap (projInl : Unit ⊕ Bool → Option Unit)).reencode fun H ↦ by
    rw [encodeFinStaticGraph_def, encodeProdList_apply, filterMap_projInl_append]

/-- Projecting `staticGraphBits H` from `encodeFinStaticGraph` is computable in polynomial time. -/
theorem computableInPolyTime_staticGraphBits :
    ComputableInPolyTime encodeFinStaticGraph (id : List Bool → List Bool) staticGraphBits :=
  (computableInPolyTime_filterMap (projInr : Unit ⊕ Bool → Option Bool)).reencode fun H ↦ by
    rw [encodeFinStaticGraph_def, encodeProdList_apply, filterMap_projInr_append]

/-- Symmetrized, irreflexive decoding of any `bits : List Bool` as a `SimpleGraph (Fin n)`. -/
def decodeBitMatrixGraph (n : ℕ) (bits : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    (bits.getD (u.1 * n + v.1) false = true ∨ bits.getD (v.1 * n + u.1) false = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem decodeBitMatrixGraph_adj (n : ℕ) (bits : List Bool) (u v : Fin n) :
    (decodeBitMatrixGraph n bits).Adj u v ↔
      u ≠ v ∧ (bits.getD (u.1 * n + v.1) false = true ∨
        bits.getD (v.1 * n + u.1) false = true) := by rfl

/-- Decoding `staticGraphBits H` recovers `H.2`. -/
@[simp] theorem decodeBitMatrixGraph_staticGraphBits (H : FinStaticGraph) :
    decodeBitMatrixGraph H.1 (staticGraphBits H) = H.2 := by
  ext u v; rw [decodeBitMatrixGraph_adj, getD_staticGraphBits, getD_staticGraphBits]
  dsimp only; let _ := Classical.decRel H.2.Adj
  exact ⟨fun ⟨_, h⟩ ↦ h.elim of_decide_eq_true fun h' ↦ H.2.adj_symm (of_decide_eq_true h'),
    fun hadj ↦ ⟨hadj.ne, Or.inl (decide_eq_true hadj)⟩⟩

/-- Encoding `⟨n, decodeBitMatrixGraph n bits⟩` reproduces `encodeProdList unaryUnit id (n, bits)`
whenever `bits` has length `n * n`, false diagonal entries, and symmetric off-diagonal entries. -/
theorem encodeFinStaticGraph_decodeBitMatrixGraph (n : ℕ) (bits : List Bool)
    (hlen : bits.length = n * n)
    (hirrefl : ∀ u : Fin n, bits.getD (u.1 * n + u.1) false = false)
    (hsymm : ∀ u v : Fin n, bits.getD (u.1 * n + v.1) false = bits.getD (v.1 * n + u.1) false) :
    encodeFinStaticGraph ⟨n, decodeBitMatrixGraph n bits⟩ =
      encodeProdList unaryUnit (id : List Bool → List Bool) (n, bits) := by
  rw [encodeFinStaticGraph_def]
  suffices h : staticGraphBits ⟨n, decodeBitMatrixGraph n bits⟩ = bits by rw [h]
  refine List.ext_getElem (by rw [length_staticGraphBits, hlen]) fun pos hpos₁ hpos₂ ↦ ?_
  have hpos : pos < n * n := by omega
  have hn : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hpos
  let u : Fin n := ⟨pos / n, (Nat.div_lt_iff_lt_mul hn).mpr hpos⟩
  let v : Fin n := ⟨pos % n, Nat.mod_lt pos hn⟩
  have hpos_eq : u.1 * n + v.1 = pos := by
    dsimp [u, v]; rw [Nat.mul_comm (pos / n) n]; exact Nat.div_add_mod pos n
  rw [← List.getD_eq_getElem _ false hpos₁, ← List.getD_eq_getElem _ false hpos₂, ← hpos_eq,
    getD_staticGraphBits]
  dsimp only; let _ := Classical.decRel (decodeBitMatrixGraph n bits).Adj
  by_cases huv : u = v
  · rw [huv, hirrefl v]; exact decide_eq_false (by simp)
  · cases hb : bits.getD (u.1 * n + v.1) false
    · refine decide_eq_false ?_; rw [decodeBitMatrixGraph_adj, ← hsymm u v, hb]; simp
    · exact decide_eq_true ⟨huv, Or.inl hb⟩

/-- Bundled finite temporal graph `(n, G)` on vertex set `Fin n`. -/
abbrev FinTemporalGraph : Type := Σ n : ℕ, TemporalGraph (Fin n)

/-- Number of vertices `I.1` of a bundled finite temporal graph `I`. -/
def numVerts (I : FinTemporalGraph) : ℕ := I.1

theorem numVerts_def (I : FinTemporalGraph) : numVerts I = I.1 := by rfl

@[simp] theorem numVerts_mk (n : ℕ) (G : TemporalGraph (Fin n)) : numVerts ⟨n, G⟩ = n := by rfl

/-- Lifetime `I.2.lifetime` of a bundled finite temporal graph `I`. -/
def lifetime (I : FinTemporalGraph) : ℕ := I.2.lifetime

theorem lifetime_def (I : FinTemporalGraph) : lifetime I = I.2.lifetime := by rfl

@[simp] theorem lifetime_mk (n : ℕ) (G : TemporalGraph (Fin n)) : lifetime ⟨n, G⟩ = G.lifetime := by
  rfl

/-- Flattened `L × n × n` snapshot adjacency bit list of `I : FinTemporalGraph`. -/
noncomputable def snapBits (I : FinTemporalGraph) : List Bool :=
  (List.finRange I.2.lifetime).flatMap fun t ↦
    (List.finRange I.1).flatMap fun u ↦
      (List.finRange I.1).map fun v ↦
        let _ := Classical.decRel (I.2.snapshot t).Adj; decide ((I.2.snapshot t).Adj u v)

theorem snapBits_def (I : FinTemporalGraph) :
    snapBits I =
      (List.finRange I.2.lifetime).flatMap fun t ↦ staticGraphBits ⟨I.1, I.2.snapshot t⟩ := by rfl

@[simp] theorem length_snapBits (I : FinTemporalGraph) :
    (snapBits I).length = I.2.lifetime * (I.1 * I.1) := by
  rw [snapBits_def, length_flatMap_of_eq _ _ (I.1 * I.1)]
  · simp
  · intro t _; exact length_staticGraphBits ⟨I.1, I.2.snapshot t⟩

theorem getD_snapBits (I : FinTemporalGraph) (t : Fin I.2.lifetime) (u v : Fin I.1) :
    (snapBits I).getD (t.1 * (I.1 * I.1) + (u.1 * I.1 + v.1)) false =
      (let _ := Classical.decRel (I.2.snapshot t).Adj; decide ((I.2.snapshot t).Adj u v)) := by
  rw [snapBits_def,
    getD_flatMap_finRange (fun s ↦ staticGraphBits ⟨I.1, I.2.snapshot s⟩)
      (fun s ↦ length_staticGraphBits ⟨I.1, I.2.snapshot s⟩) t (fin_pair_idx_props u v).1 false]
  exact getD_staticGraphBits ⟨I.1, I.2.snapshot t⟩ u v

/-- Canonical finite-alphabet encoding of `I : FinTemporalGraph`. -/
noncomputable def encodeFinTemporalGraph (I : FinTemporalGraph) : List ((Unit ⊕ Unit) ⊕ Bool) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    ((I.1, I.2.lifetime), (List.finRange I.2.lifetime).flatMap fun t ↦
      (List.finRange I.1).flatMap fun u ↦
        (List.finRange I.1).map fun v ↦
          let _ := Classical.decRel (I.2.snapshot t).Adj; decide ((I.2.snapshot t).Adj u v))

theorem encodeFinTemporalGraph_def (I : FinTemporalGraph) :
    encodeFinTemporalGraph I =
      encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
        ((I.1, I.2.lifetime), snapBits I) := by rfl

/-- `encodeFinTemporalGraph` is injective on `FinTemporalGraph`. -/
theorem encodeFinTemporalGraph_injective : Function.Injective encodeFinTemporalGraph := by
  rintro ⟨n₁, G₁⟩ ⟨n₂, G₂⟩ h
  have hprod := encodeProdList_injective
    (encodeProdList_injective unaryUnit_injective unaryUnit_injective) Function.injective_id h
  have hn : n₁ = n₂ := congrArg (Prod.fst ∘ Prod.fst) hprod; subst hn
  have hL : G₁.lifetime = G₂.lifetime := congrArg (Prod.snd ∘ Prod.fst) hprod
  have hbits : snapBits ⟨n₁, G₁⟩ = snapBits ⟨n₁, G₂⟩ := congrArg Prod.snd hprod
  congr 1; rcases G₁ with ⟨L₁, snap₁⟩; rcases G₂ with ⟨L₂, snap₂⟩
  dsimp at hL; subst hL; congr; funext t; ext u v
  have htuv := congrArg (fun L ↦ L.getD (t.1 * (n₁ * n₁) + (u.1 * n₁ + v.1)) false) hbits
  rw [getD_snapBits, getD_snapBits] at htuv; dsimp only at htuv
  let _ := Classical.decRel (snap₁ t).Adj; let _ := Classical.decRel (snap₂ t).Adj
  exact decide_eq_decide.mp htuv

private def projTempN : (Unit ⊕ Unit) ⊕ Bool → Option Unit
  | Sum.inl (Sum.inl ()) => some ()
  | _ => none

private def projTempL : (Unit ⊕ Unit) ⊕ Bool → Option Unit
  | Sum.inl (Sum.inr ()) => some ()
  | _ => none

private lemma filterMap_projTempN (L₁ L₂ : List Unit) (L₃ : List Bool) :
    (((L₁.map Sum.inl ++ L₂.map Sum.inr).map Sum.inl) ++ L₃.map Sum.inr).filterMap projTempN =
      L₁ := by
  rw [List.map_append, List.filterMap_append, List.filterMap_append]
  have h1 : ((L₁.map (Sum.inl : Unit → Unit ⊕ Unit)).map
      (Sum.inl : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempN = L₁ := by
    induction L₁ with | nil => rfl | cons u us ih => rcases u with ⟨⟩; exact congrArg (() :: ·) ih
  have h2 : ((L₂.map (Sum.inr : Unit → Unit ⊕ Unit)).map
      (Sum.inl : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempN = [] := by
    induction L₂ with | nil => rfl | cons u us ih => rcases u with ⟨⟩; exact ih
  have h3 : (L₃.map (Sum.inr : Bool → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempN = [] := by
    induction L₃ with | nil => rfl | cons _ _ ih => exact ih
  rw [h1, h2, h3]; simp

private lemma filterMap_projTempL (L₁ L₂ : List Unit) (L₃ : List Bool) :
    (((L₁.map Sum.inl ++ L₂.map Sum.inr).map Sum.inl) ++ L₃.map Sum.inr).filterMap projTempL =
      L₂ := by
  rw [List.map_append, List.filterMap_append, List.filterMap_append]
  have h1 : ((L₁.map (Sum.inl : Unit → Unit ⊕ Unit)).map
      (Sum.inl : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempL = [] := by
    induction L₁ with | nil => rfl | cons u us ih => rcases u with ⟨⟩; exact ih
  have h2 : ((L₂.map (Sum.inr : Unit → Unit ⊕ Unit)).map
      (Sum.inl : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempL = L₂ := by
    induction L₂ with | nil => rfl | cons u us ih => rcases u with ⟨⟩; exact congrArg (() :: ·) ih
  have h3 : (L₃.map (Sum.inr : Bool → (Unit ⊕ Unit) ⊕ Bool)).filterMap projTempL = [] := by
    induction L₃ with | nil => rfl | cons _ _ ih => exact ih
  rw [h1, h2, h3]; simp

/-- Projecting `numVerts I = I.1` from `encodeFinTemporalGraph` is computable in poly time. -/
theorem computableInPolyTime_numVerts :
    ComputableInPolyTime encodeFinTemporalGraph unaryUnit numVerts :=
  (computableInPolyTime_filterMap projTempN).reencode fun I ↦ by
    rw [encodeFinTemporalGraph_def, encodeProdList_apply, encodeProdList_apply, numVerts_def,
      filterMap_projTempN]

/-- Projecting `lifetime I = I.2.lifetime` from `encodeFinTemporalGraph` is computable in poly
time. -/
theorem computableInPolyTime_lifetime :
    ComputableInPolyTime encodeFinTemporalGraph unaryUnit lifetime :=
  (computableInPolyTime_filterMap projTempL).reencode fun I ↦ by
    rw [encodeFinTemporalGraph_def, encodeProdList_apply, encodeProdList_apply, lifetime_def,
      filterMap_projTempL]

/-- Projecting `snapBits I` from `encodeFinTemporalGraph` is computable in polynomial time. -/
theorem computableInPolyTime_snapBits :
    ComputableInPolyTime encodeFinTemporalGraph (id : List Bool → List Bool) snapBits :=
  (computableInPolyTime_filterMap (projInr : (Unit ⊕ Unit) ⊕ Bool → Option Bool)).reencode fun I ↦
    by rw [encodeFinTemporalGraph_def, encodeProdList_apply, filterMap_projInr_append]

/-- Total Boolean snapshot-adjacency query on `(I, t, u, v)`. -/
noncomputable def temporalAdjBool (I : FinTemporalGraph) (t u v : ℕ) : Bool := by
  classical
  exact decide (∃ (ht : t < I.2.lifetime) (hu : u < I.1) (hv : v < I.1),
    (I.2.snapshot ⟨t, ht⟩).Adj ⟨u, hu⟩ ⟨v, hv⟩)

@[simp] theorem temporalAdjBool_eq_true_iff (I : FinTemporalGraph) (t u v : ℕ) :
    temporalAdjBool I t u v = true ↔
      ∃ (ht : t < I.2.lifetime) (hu : u < I.1) (hv : v < I.1),
        (I.2.snapshot ⟨t, ht⟩).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical simp [temporalAdjBool]

@[simp] theorem temporalAdjBool_fin (I : FinTemporalGraph) (t : Fin I.2.lifetime) (u v : Fin I.1) :
    temporalAdjBool I t.1 u.1 v.1 =
      (let _ := Classical.decRel (I.2.snapshot t).Adj; decide ((I.2.snapshot t).Adj u v)) := by
  dsimp only; let _ := Classical.decRel (I.2.snapshot t).Adj
  by_cases h : (I.2.snapshot t).Adj u v
  · rw [(temporalAdjBool_eq_true_iff I t.1 u.1 v.1).mpr ⟨t.2, u.2, v.2, h⟩]
    exact (decide_eq_true h).symm
  · have hf : temporalAdjBool I t.1 u.1 v.1 = false := by
      rw [Bool.eq_false_iff, ne_eq, temporalAdjBool_eq_true_iff]
      rintro ⟨_, _, _, hadj⟩; exact h hadj
    rw [hf]; exact (decide_eq_false h).symm

/-- Parameterized polynomial-time combinator for `temporalAdjBool`. -/
theorem computableInPolyTime_temporalAdjBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ft fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ temporalAdjBool (fI x) (ft x) (fu x) (fv x)) := by
  have hn := hI.comp computableInPolyTime_numVerts
  have hL := hI.comp computableInPolyTime_lifetime
  have hbits := hI.comp computableInPolyTime_snapBits
  have hnn := (hn.prodMk hn).comp computableInPolyTime_mul_unary
  have huv := (((hu.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hv).comp
    computableInPolyTime_add_unary
  have hidx := (((ht.prodMk hnn).comp computableInPolyTime_mul_unary).prodMk huv).comp
    computableInPolyTime_add_unary
  have hbounds := ((ht.prodMk hL).comp computableInPolyTime_lt_unary).and
    (((hu.prodMk hn).comp computableInPolyTime_lt_unary).and
      ((hv.prodMk hn).comp computableInPolyTime_lt_unary))
  refine (hbounds.and ((hbits.prodMk hidx).comp computableInPolyTime_list_getD)).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, numVerts, lifetime]
  by_cases htl : ft x < (fI x).2.lifetime
  · by_cases hun : fu x < (fI x).1
    · by_cases hvn : fv x < (fI x).1
      · simp only [htl, hun, hvn, decide_true, Bool.true_and]
        rw [getD_snapBits (fI x) ⟨ft x, htl⟩ ⟨fu x, hun⟩ ⟨fv x, hvn⟩]
        exact (temporalAdjBool_fin (fI x) ⟨ft x, htl⟩ ⟨fu x, hun⟩ ⟨fv x, hvn⟩).symm
      · simp [htl, hun, hvn, Bool.eq_false_iff, temporalAdjBool_eq_true_iff]
    · simp [htl, hun, Bool.eq_false_iff, temporalAdjBool_eq_true_iff]
  · simp [htl, Bool.eq_false_iff, temporalAdjBool_eq_true_iff]

/-- Tuple polynomial-time computability of `temporalAdjBool`. -/
theorem computableInPolyTime_temporalAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinTemporalGraph unaryUnit)
        (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ temporalAdjBool p.1.1 p.1.2 p.2.1 p.2.2) :=
  computableInPolyTime_temporalAdjBool_of (pfst.comp pfst) (pfst.comp psnd)
    (psnd.comp pfst) (psnd.comp psnd)

/-- Bundled finite temporal walk `(I, v, u, p)` in `I.2` from `v` to `u`. -/
abbrev FinTemporalWalk : Type := Σ (I : FinTemporalGraph) (v u : Fin I.1), I.2.TemporalWalk v u

/-- Fixed-width unary vertex sequence encoding using `(len + 1)` blocks of width `n`. -/
def walkVertexBits (n len : ℕ) (verts : Fin (len + 1) → Fin n) : List Bool :=
  (List.finRange (len + 1)).flatMap fun k ↦
    List.replicate (verts k).1 true ++ List.replicate (n - (verts k).1) false

theorem walkVertexBits_eq_flatMap_natCellEncode (n len : ℕ) (verts : Fin (len + 1) → Fin n) :
    walkVertexBits n len verts =
      (List.finRange (len + 1)).flatMap fun k ↦ natCellEncode n (verts k).1 := by
  simp only [walkVertexBits, natCellEncode_eq_replicate_append]
  exact List.flatMap_congr fun k _ ↦ by rw [min_eq_left (Nat.le_of_lt (verts k).2)]

/-- Fixed-width unary timestamp sequence encoding using `len` blocks of width `L`. -/
def walkTimeBits (L len : ℕ) (ts : Fin len → Fin L) : List Bool :=
  (List.finRange len).flatMap fun k ↦
    List.replicate (ts k).1 true ++ List.replicate (L - (ts k).1) false

theorem walkTimeBits_eq_flatMap_natCellEncode (L len : ℕ) (ts : Fin len → Fin L) :
    walkTimeBits L len ts = (List.finRange len).flatMap fun k ↦ natCellEncode L (ts k).1 := by
  simp only [walkTimeBits, natCellEncode_eq_replicate_append]
  exact List.flatMap_congr fun k _ ↦ by rw [min_eq_left (Nat.le_of_lt (ts k).2)]

/-- Finite alphabet for `encodeFinTemporalWalk`. -/
abbrev FinTemporalWalkAlphabet : Type :=
  (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Unit)) ⊕ (Bool ⊕ Bool)

/-- Canonical finite-alphabet encoding of `W : FinTemporalWalk`. -/
noncomputable def encodeFinTemporalWalk (W : FinTemporalWalk) : List FinTemporalWalkAlphabet :=
  encodeProdList
    (encodeProdList encodeFinTemporalGraph
      (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit))
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    ((W.1, ((W.2.1.1, W.2.2.1.1), W.2.2.2.length)),
      (walkVertexBits W.1.1 W.2.2.2.length W.2.2.2.vertices,
        walkTimeBits W.1.2.lifetime W.2.2.2.length W.2.2.2.times))

theorem encodeFinTemporalWalk_def (W : FinTemporalWalk) :
    encodeFinTemporalWalk W =
      encodeProdList
        (encodeProdList encodeFinTemporalGraph
          (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        ((W.1, ((W.2.1.1, W.2.2.1.1), W.2.2.2.length)),
          (walkVertexBits W.1.1 W.2.2.2.length W.2.2.2.vertices,
            walkTimeBits W.1.2.lifetime W.2.2.2.length W.2.2.2.times)) := by rfl

/-- `encodeFinTemporalWalk` is injective on `FinTemporalWalk`. -/
theorem encodeFinTemporalWalk_injective : Function.Injective encodeFinTemporalWalk := by
  rintro ⟨I₁, v₁, u₁, p₁⟩ ⟨I₂, v₂, u₂, p₂⟩ h
  have hprod := encodeProdList_injective
    (encodeProdList_injective encodeFinTemporalGraph_injective
      (encodeProdList_injective (encodeProdList_injective unaryUnit_injective unaryUnit_injective)
        unaryUnit_injective))
    (encodeProdList_injective Function.injective_id Function.injective_id) h
  have hI : I₁ = I₂ := congrArg (Prod.fst ∘ Prod.fst) hprod; subst hI
  have hv : v₁ = v₂ := Fin.ext (congrArg (fun q ↦ q.1.2.1.1) hprod); subst hv
  have hu : u₁ = u₂ := Fin.ext (congrArg (fun q ↦ q.1.2.1.2) hprod); subst hu
  have hlen : p₁.length = p₂.length := congrArg (fun q ↦ q.1.2.2) hprod
  have hverts : walkVertexBits I₁.1 p₁.length p₁.vertices =
      walkVertexBits I₁.1 p₂.length p₂.vertices := congrArg (fun q ↦ q.2.1) hprod
  have htimes : walkTimeBits I₁.2.lifetime p₁.length p₁.times =
      walkTimeBits I₁.2.lifetime p₂.length p₂.times := congrArg (fun q ↦ q.2.2) hprod
  congr 1
  rcases p₁ with ⟨ℓ₁, verts₁, ts₁, _, _, _, _⟩
  rcases p₂ with ⟨ℓ₂, verts₂, ts₂, _, _, _, _⟩
  dsimp at hlen hverts htimes; subst hlen; congr
  · funext k; ext
    have hr := congrArg (fun arr ↦ natArrayRead arr I₁.1 k.1) hverts
    rwa [walkVertexBits_eq_flatMap_natCellEncode, walkVertexBits_eq_flatMap_natCellEncode,
      natArrayRead_flatMap_natCellEncode, natArrayRead_flatMap_natCellEncode,
      min_eq_left (Nat.le_of_lt (verts₁ k).2), min_eq_left (Nat.le_of_lt (verts₂ k).2)] at hr
  · funext k; ext
    have hr := congrArg (fun arr ↦ natArrayRead arr I₁.2.lifetime k.1) htimes
    rwa [walkTimeBits_eq_flatMap_natCellEncode, walkTimeBits_eq_flatMap_natCellEncode,
      natArrayRead_flatMap_natCellEncode, natArrayRead_flatMap_natCellEncode,
      min_eq_left (Nat.le_of_lt (ts₁ k).2), min_eq_left (Nat.le_of_lt (ts₂ k).2)] at hr

/-- Builder combinator showing `f : α → FinTemporalWalk` is polynomial-time computable whenever its
six encoded components are polynomial-time computable. -/
theorem computableInPolyTime_mkFinTemporalWalk {α αΓ : Type} {ea : α → List αΓ}
    {f : α → FinTemporalWalk} {fI : α → FinTemporalGraph} {fv fu flen : α → ℕ}
    {fverts ftimes : α → List Bool}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hv : ComputableInPolyTime ea unaryUnit fv) (hu : ComputableInPolyTime ea unaryUnit fu)
    (hlen : ComputableInPolyTime ea unaryUnit flen)
    (hverts : ComputableInPolyTime ea (id : List Bool → List Bool) fverts)
    (htimes : ComputableInPolyTime ea (id : List Bool → List Bool) ftimes)
    (heqI : ∀ x, (f x).1 = fI x) (heqv : ∀ x, (f x).2.1.1 = fv x)
    (hequ : ∀ x, (f x).2.2.1.1 = fu x) (heqlen : ∀ x, (f x).2.2.2.length = flen x)
    (heqverts : ∀ x,
      walkVertexBits (f x).1.1 (f x).2.2.2.length (f x).2.2.2.vertices = fverts x)
    (heqtimes : ∀ x,
      walkTimeBits (f x).1.2.lifetime (f x).2.2.2.length (f x).2.2.2.times = ftimes x) :
    ComputableInPolyTime ea encodeFinTemporalWalk f := by
  have hprod := (hI.prodMk ((hv.prodMk hu).prodMk hlen)).prodMk (hverts.prodMk htimes)
  rcases computableInPolyTime_iff.mp hprod with ⟨M⟩
  have hout : ∀ x, TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (ea x))
      (some (List.map M.outputAlphabet.invFun (encodeFinTemporalWalk (f x))))
      (M.time.eval (ea x).length) := fun x ↦ by
    have hM := M.outputsFun x
    have henc : encodeFinTemporalWalk (f x) =
        encodeProdList
          (encodeProdList encodeFinTemporalGraph
            (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit))
          (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
          ((fI x, ((fv x, fu x), flen x)), (fverts x, ftimes x)) := by
      rw [encodeFinTemporalWalk_def, heqverts x, heqtimes x, heqv x, hequ x, heqlen x, heqI x]
    rwa [← henc] at hM
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := hout }⟩

end Papers.arxiv_2605_15833
