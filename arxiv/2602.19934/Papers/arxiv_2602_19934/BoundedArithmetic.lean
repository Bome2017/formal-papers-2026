module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.PVLanguage
public import Papers.arxiv_2602_19934.ModelWitnessing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.FinCases

/-!
# Bounded Arithmetic Formulas and Universal Theories `PV_{i+1}`

This module formalizes the bounded-arithmetic syntax, formula hierarchy, and universal theories
`PV_{i+1}` from Section 1 (`preliminaries.tex`) and Lemma `lemmapvifthenelse` (`witnessing.tex`)
over the first-order languages `PVLang i`:

* Auxiliary `PV_1` sequence and prefix-shift symbols (`pvPrefix`, `pvSeqMax`, `pvSeqTrunc`).
* Bounded, sharply bounded, and `b`-sharply bounded quantifier builders over any language `L`
  extending `PVLang 0`, with realization lemmas.
* Formula classes `Σ^b_0 = Π^b_0` (`IsSharpBounded`), `Σ^b_i` / `Π^b_i` (`IsSigmaB` / `IsPiB`),
  strict `sΣ^b_i` / `sΠ^b_i` (`IsStrictSigmaB` / `IsStrictPiB`), `bΣ^b_i` / `bΠ^b_i`
  (`IsBSigmaB` / `IsBPiB`), and `Δ^b_i` (`IsDeltaB`).
* Universal theories `TPV i` (`PV_{i+1}`), universal-fact transfer (`tpv_fact`), and closure under
  definition by cases by open formulas (`lemmapvifthenelse`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Additional `PV_1` arithmetic and sequence helper symbols -/

/-- Prefix shift `x >>> (|x| - k)`, hitting every bit-length `k ≤ |x|` while staying `≤ x`. -/
def pvPrefixFn (x k : ℕ) : ℕ := x >>> (x.size - min k x.size)

theorem pvPrefixFn_zero (x : ℕ) : pvPrefixFn x 0 = 0 := by
  simp only [pvPrefixFn, Nat.zero_min, Nat.sub_zero]
  exact Nat.shiftRight_eq_zero x x.size (Nat.lt_size_self x)

theorem pvPrefixFn_size (x : ℕ) : pvPrefixFn x x.size = x := by
  simp [pvPrefixFn]

theorem pvPrefixFn_le (x k : ℕ) : pvPrefixFn x k ≤ x := by
  rw [pvPrefixFn, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

theorem pvPrefixFn_size_eq {x k : ℕ} (hk : k ≤ x.size) : (pvPrefixFn x k).size = k := by
  rw [pvPrefixFn, Nat.min_eq_left hk, ← Nat.size_eq_bits_len, Nat.bits_shiftRight,
    List.length_drop, Nat.size_eq_bits_len]
  omega

theorem pvPrefixFn_succ_div_two {x k : ℕ} (hk : k < x.size) :
    pvPrefixFn x (k + 1) / 2 = pvPrefixFn x k := by
  have hk1 : k + 1 ≤ x.size := hk
  rw [pvPrefixFn, pvPrefixFn, Nat.min_eq_left hk1, Nat.min_eq_left (Nat.le_of_lt hk)]
  rw [← Nat.shiftRight_one, ← Nat.shiftRight_add]
  congr 1; omega

theorem computableInPolyTime_pvPrefixFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvPrefixFn p.1 p.2) (encPair encNat encNat) encNat := by
  have hx := ComputableInPolyTime.fst encNat encNat
  have hk := ComputableInPolyTime.snd encNat encNat
  have hsx := ComputableInPolyTime.binary_size.comp hx
  have hmin := ComputableInPolyTime.binary_min_unary' hsx hk
  have hsh := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_sub.comp (hsx.prod hmin))
  exact (ComputableInPolyTime.binary_shiftRight' hx hsh).of_enc_eq fun p => congrArg encNat (by
    rw [pvPrefixFn, Nat.min_comm]; rfl)

/-- `PV_1` prefix-shift symbol `pvPrefix(x, k) = x >>> (|x| - min k |x|)`. -/
def pvPrefix (i : ℕ) : PVFunc i 2 :=
  pvBinary pvPrefixFn computableInPolyTime_pvPrefixFn

/-- Maximum element of a coded sequence (`0` for empty sequences). -/
def pvSeqMaxFn (s : ℕ) : ℕ := (pvSeqDecode s).foldl max 0

theorem pvSeqMaxFn_le_iff {l : List ℕ} {M : ℕ} :
    l.foldl max 0 ≤ M ↔ ∀ a ∈ l, a ≤ M := by
  have aux : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc ≤ M ↔ acc ≤ M ∧ ∀ a ∈ l, a ≤ M := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa using aux l 0

theorem pvSeqMaxFn_encode_le_iff {l : List ℕ} {M : ℕ} :
    pvSeqMaxFn (pvSeqEncode l) ≤ M ↔ ∀ a ∈ l, a ≤ M := by
  simp only [pvSeqMaxFn, pvSeqDecode_encode, pvSeqMaxFn_le_iff]

theorem pvSeqMaxFn_empty : pvSeqMaxFn pvSeqEmptyFn = 0 := by
  simp [pvSeqMaxFn, pvSeqDecode_empty]

theorem pvSeqMaxFn_ext (s a : ℕ) : pvSeqMaxFn (pvSeqExtFn s a) = max (pvSeqMaxFn s) a := by
  simp [pvSeqMaxFn, pvSeqDecode_ext]

theorem pvSeqMaxFn_append (u v : ℕ) :
    pvSeqMaxFn (pvSeqAppendFn u v) = max (pvSeqMaxFn u) (pvSeqMaxFn v) := by
  apply Nat.le_antisymm
  · rw [pvSeqMaxFn, pvSeqDecode_append, pvSeqMaxFn_le_iff]
    intro a ha
    rcases List.mem_append.mp ha with hu | hv
    · exact le_trans (pvSeqMaxFn_le_iff.mp le_rfl a hu) (le_max_left _ _)
    · exact le_trans (pvSeqMaxFn_le_iff.mp le_rfl a hv) (le_max_right _ _)
  · rw [max_le_iff]
    constructor
    · rw [pvSeqMaxFn, pvSeqMaxFn_le_iff]
      intro a ha
      rw [pvSeqMaxFn, pvSeqDecode_append]
      exact pvSeqMaxFn_le_iff.mp le_rfl a (List.mem_append_left _ ha)
    · rw [pvSeqMaxFn, pvSeqMaxFn_le_iff]
      intro a ha
      rw [pvSeqMaxFn, pvSeqDecode_append]
      exact pvSeqMaxFn_le_iff.mp le_rfl a (List.mem_append_right _ ha)

theorem pvSeq_le_pvSeqBoundFn {s x M : ℕ} (his : pvSeqIsFn s = 1)
    (hlen : pvSeqLenFn s ≤ x.size) (hmax : pvSeqMaxFn s ≤ M) :
    s ≤ pvSeqBoundFn x M := by
  rw [← pvSeqEncode_of_is his]
  rw [pvSeqLenFn_eq] at hlen
  exact pvSeqEncode_le_pvSeqBoundFn hlen (pvSeqMaxFn_le_iff.mp hmax)

theorem computableInPolyTime_pvSeqMaxFn :
    ComputableInPolyTime pvSeqMaxFn encNat encNat := by
  have hmax : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat := by
    have h := ComputableInPolyTime.ite' ComputableInPolyTime.binary_le
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat)
    exact h.of_enc_eq fun p => congrArg encNat (by
      by_cases hle : p.1 ≤ p.2 <;> simp [hle, Nat.le_of_not_le])
  exact ComputableInPolyTime.foldl'
    (encIn := encNat) (encA := encNat) (encB := encNat) (encL := encList encNat)
    computableInPolyTime_pvSeqDecode (ComputableInPolyTime.const 0) hmax
    (B := fun s => (encList encNat (pvSeqDecode s)).length)
    computableInPolyTime_pvSeqDecode.polyBounded_length
    (fun s i _ => by
      have aux : ∀ (l : List ℕ) (acc : ℕ),
          (encNat (l.foldl max acc)).length ≤
            max (encNat acc).length (encList encNat l).length := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons a as ih =>
          intro acc
          have h1 := ih (max acc a)
          have hma : (encNat (max acc a)).length ≤ max (encNat acc).length (encNat a).length := by
            simp only [encNat_apply, Nat.size_eq_bits_len]
            rcases le_total acc a with h | h
            · rw [max_eq_right h]; exact le_max_right _ _
            · rw [max_eq_left h]; exact le_max_left _ _
          have ha_le : (encNat a).length ≤ (encList encNat (a :: as)).length := by
            simp only [encList_cons, List.length_append, length_frame]; omega
          have has_le : (encList encNat as).length ≤ (encList encNat (a :: as)).length := by
            simp only [encList_cons, List.length_append]; omega
          exact h1.trans (max_le (hma.trans (max_le (le_max_left _ _)
            (ha_le.trans (le_max_right _ _)))) (has_le.trans (le_max_right _ _)))
      have htake_le : (encList encNat ((pvSeqDecode s).take i)).length ≤
          (encList encNat (pvSeqDecode s)).length := by
        have hdrop := congrArg (fun l => (encList encNat l).length)
          (List.take_append_drop i (pvSeqDecode s))
        rw [encList_append, List.length_append] at hdrop
        omega
      have h0 := aux ((pvSeqDecode s).take i) 0
      have h0z : (encNat 0).length = 0 := by simp [encNat_apply]
      rw [h0z, Nat.zero_max] at h0
      exact h0.trans htake_le)

/-- Truncate a coded sequence `s` to length `min len x.size`, capping each entry at `cap`. -/
def pvSeqTruncFn (s len x cap : ℕ) : ℕ :=
  let l := min len x.size
  pvSeqEncode ((List.range l).map fun j => min (pvSeqGetFn s j) cap)

theorem pvSeqIsFn_trunc (s len x cap : ℕ) : pvSeqIsFn (pvSeqTruncFn s len x cap) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqLenFn_trunc (s len x cap : ℕ) :
    pvSeqLenFn (pvSeqTruncFn s len x cap) = min len x.size := by
  rw [pvSeqTruncFn, pvSeqLenFn_encode]
  simp

theorem pvSeqGetFn_trunc {s len x cap j : ℕ} (hj : j < min len x.size) :
    pvSeqGetFn (pvSeqTruncFn s len x cap) j = min (pvSeqGetFn s j) cap := by
  rw [pvSeqTruncFn, pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_map, List.getElem_range]

theorem pvSeqTruncFn_le_pvSeqBoundFn (s len x cap : ℕ) :
    pvSeqTruncFn s len x cap ≤ pvSeqBoundFn x cap := by
  apply pvSeqEncode_le_pvSeqBoundFn
  · simp
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨_, _, rfl⟩ := ha
    exact Nat.min_le_right _ _

theorem computableInPolyTime_pvSeqTruncFn :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => pvSeqTruncFn p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let enc2 := encPair encNat encNat
  let enc4 := encPair enc2 enc2
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) enc4 encNat :=
    (ComputableInPolyTime.fst enc2 enc2).fst'
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) enc4 encNat :=
    (ComputableInPolyTime.fst enc2 enc2).snd'
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) enc4 encNat :=
    (ComputableInPolyTime.snd enc2 enc2).fst'
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) enc4 encNat :=
    (ComputableInPolyTime.snd enc2 enc2).snd'
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => min p.1.2 p.2.1.size)
      enc4 encUnary :=
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.binary_size.comp hx)
      hlen).of_enc_eq fun p => congrArg encUnary (by rw [Nat.min_comm]; rfl)
  have hmin : ComputableInPolyTime (fun q : ℕ × ℕ => min q.1 q.2)
      (encPair encNat encNat) encNat :=
    (ComputableInPolyTime.ite' ComputableInPolyTime.binary_le
      (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)).of_enc_eq
      fun q => congrArg encNat (by by_cases h : q.1 ≤ q.2 <;> simp [h, Nat.le_of_not_le])
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range (min p.1.2 p.2.1.size)).map fun j => min (pvSeqGetFn p.1.1 j) p.2.2)
      enc4 (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hl) ?_
    have hp := ComputableInPolyTime.fst enc4 encUnary
    have hj := ComputableInPolyTime.snd enc4 encUnary
    have hget := computableInPolyTime_pvSeqGetFn.comp
      ((hs.comp hp).prod (ComputableInPolyTime.unary_to_binary.comp hj))
    exact hmin.comp (hget.prod (hcap.comp hp))
  exact computableInPolyTime_pvSeqEncode.comp hmap

/-- `PV_1` sequence maximum-element symbol. -/
def pvSeqMax (i : ℕ) : PVFunc i 1 := pvUnary pvSeqMaxFn computableInPolyTime_pvSeqMaxFn

/-- `PV_1` sequence truncation-and-capping symbol. -/
def pvSeqTrunc (i : ℕ) : PVFunc i 4 := pvQuaternary pvSeqTruncFn computableInPolyTime_pvSeqTruncFn

theorem pvPrefix_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvPrefix i).fn v = pvPrefixFn (v 0) (v 1) := by
  rw [pvPrefix, pvBinary_fn]
theorem pvSeqMax_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvSeqMax i).fn v = pvSeqMaxFn (v 0) := by
  rw [pvSeqMax, pvUnary_fn]
theorem pvSeqTrunc_fn (i : ℕ) (v : Fin 4 → ℕ) :
    (pvSeqTrunc i).fn v = pvSeqTruncFn (v 0) (v 1) (v 2) (v 3) := by
  rw [pvSeqTrunc, pvQuaternary_fn]

/-! ### Term and bounded-quantifier builders over languages extending `PVLang 0` -/

section BoundedSyntax

variable {L : FirstOrder.Language.{0, 0}}

/-- Lift a term over `α ⊕ Fin n` into `α ⊕ Fin (n + 1)` by shifting bound variables. -/
@[expose]
def liftTerm1 {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

theorem realize_liftTerm1 {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    (liftTerm1 t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [liftTerm1, Term.realize_relabel]
  congr 1; funext x
  cases x with
  | inl u => rfl
  | inr j => simp [Fin.snoc_castSucc]

/-- Apply a `PV_1` function symbol inside any language `L` equipped with `e : PVLang 0 →ᴸ L`. -/
@[expose]
def pvFuncT (e : PVLang 0 →ᴸ L) {k : ℕ} (f : PVFunc 0 k) {β : Type} (ts : Fin k → L.Term β) :
    L.Term β :=
  Term.func (e.onFunction f) ts

/-- Order atom `t₁ ≤ t₂` in `L`. -/
@[expose]
def pvLe (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    L.BoundedFormula α n :=
  Relations.boundedFormula (e.onRelation PVRel.le) ![t₁, t₂]

/-- Strict order formula `t₁ < t₂` defined as `t₁ ≤ t₂ ∧ ¬(t₁ = t₂)`. -/
@[expose]
def pvLt (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    L.BoundedFormula α n :=
  pvLe e t₁ t₂ ⊓ ∼(t₁ =' t₂)

/-- `0` term in `L`. -/
@[expose]
def pvZeroT (e : PVLang 0 →ᴸ L) {β : Type} : L.Term β := pvFuncT e (pvZero 0) ![]

/-- `1` term in `L`. -/
@[expose]
def pvOneT (e : PVLang 0 →ᴸ L) {β : Type} : L.Term β := pvFuncT e (pvOne 0) ![]

/-- Successor term `t + 1` in `L`. -/
@[expose]
def pvSuccT (e : PVLang 0 →ᴸ L) {β : Type} (t : L.Term β) : L.Term β :=
  pvFuncT e (pvSucc 0) ![t]

/-- Halving term `⌊t / 2⌋` in `L`. -/
@[expose]
def pvHalfT (e : PVLang 0 →ᴸ L) {β : Type} (t : L.Term β) : L.Term β :=
  pvFuncT e (pvHalf 0) ![t]

/-- Bit-length term `|t|` in `L`. -/
@[expose]
def pvBitLenT (e : PVLang 0 →ᴸ L) {β : Type} (t : L.Term β) : L.Term β :=
  pvFuncT e (pvBitLen 0) ![t]

/-- Sequence indexing term `(w)_j` in `L`. -/
@[expose]
def pvSeqGetT (e : PVLang 0 →ᴸ L) {β : Type} (w j : L.Term β) : L.Term β :=
  pvFuncT e (pvSeqGet 0) ![w, j]

/-- Bounded existential quantifier `∃ y ≤ t, φ` (where `y` is bound variable `Fin.last n`). -/
@[expose]
def bdEx (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  (pvLe e (Term.var (Sum.inr (Fin.last n))) (liftTerm1 t) ⊓ φ).ex

/-- Bounded universal quantifier `∀ y ≤ t, φ`. -/
@[expose]
def bdAll (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  (pvLe e (Term.var (Sum.inr (Fin.last n))) (liftTerm1 t) ⟹ φ).all

/-- Strictly bounded universal quantifier `∀ y < t, φ`. -/
@[expose]
def bdAllLt (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  (pvLt e (Term.var (Sum.inr (Fin.last n))) (liftTerm1 t) ⟹ φ).all

/-- Sharply bounded existential quantifier `∃ y ≤ |t|, φ`. -/
@[expose]
def sbdEx (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  bdEx e (pvBitLenT e t) φ

/-- Sharply bounded universal quantifier `∀ y ≤ |t|, φ`. -/
@[expose]
def sbdAll (e : PVLang 0 →ᴸ L) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  bdAll e (pvBitLenT e t) φ

/-- `b`-sharply bounded existential quantifier `∃ y ≤ b(|t|), φ`. -/
@[expose]
def bSbdEx (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  bdEx e (pvFuncT e b ![pvBitLenT e t]) φ

/-- `b`-sharply bounded universal quantifier `∀ y ≤ b(|t|), φ`. -/
@[expose]
def bSbdAll (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  bdAll e (pvFuncT e b ![pvBitLenT e t]) φ

theorem realize_pvFuncT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type} {n : ℕ}
    (f : PVFunc 0 n) (ts : Fin n → L.Term β) (v : β → M) :
    (pvFuncT e f ts).realize v =
      Structure.funMap (e.onFunction f) (fun j => (ts j).realize v) := by
  simp only [pvFuncT, Term.realize]

theorem realize_pvFuncT0 (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (f : PVFunc 0 0) (v : β → M) :
    (pvFuncT e f ![]).realize v = Structure.funMap (e.onFunction f) ![] := by
  simp only [pvFuncT, Term.realize]; exact congrArg _ (Subsingleton.elim _ _)

theorem realize_pvFuncT1 (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (f : PVFunc 0 1) (t₀ : L.Term β) (v : β → M) :
    (pvFuncT e f ![t₀]).realize v = Structure.funMap (e.onFunction f) ![t₀.realize v] := by
  simp only [pvFuncT, Term.realize]; congr 1; ext k; fin_cases k; rfl

theorem realize_pvFuncT2 (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (f : PVFunc 0 2) (t₀ t₁ : L.Term β) (v : β → M) :
    (pvFuncT e f ![t₀, t₁]).realize v =
      Structure.funMap (e.onFunction f) ![t₀.realize v, t₁.realize v] := by
  simp only [pvFuncT, Term.realize]; congr 1; ext k; fin_cases k <;> rfl

theorem realize_pvFuncT3 (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (f : PVFunc 0 3) (t₀ t₁ t₂ : L.Term β) (v : β → M) :
    (pvFuncT e f ![t₀, t₁, t₂]).realize v =
      Structure.funMap (e.onFunction f) ![t₀.realize v, t₁.realize v, t₂.realize v] := by
  simp only [pvFuncT, Term.realize]; congr 1; ext k; fin_cases k <;> rfl

theorem realize_pvFuncT4 (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (f : PVFunc 0 4) (t₀ t₁ t₂ t₃ : L.Term β) (v : β → M) :
    (pvFuncT e f ![t₀, t₁, t₂, t₃]).realize v =
      Structure.funMap (e.onFunction f)
        ![t₀.realize v, t₁.realize v, t₂.realize v, t₃.realize v] := by
  simp only [pvFuncT, Term.realize]; congr 1; ext k; fin_cases k <;> rfl

theorem realize_pvZeroT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type} (v : β → M) :
    (pvZeroT e).realize v = Structure.funMap (e.onFunction (pvZero 0)) ![] :=
  realize_pvFuncT0 e (pvZero 0) v

theorem realize_pvOneT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type} (v : β → M) :
    (pvOneT e).realize v = Structure.funMap (e.onFunction (pvOne 0)) ![] :=
  realize_pvFuncT0 e (pvOne 0) v

theorem realize_pvSuccT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (t : L.Term β) (v : β → M) :
    (pvSuccT e t).realize v = Structure.funMap (e.onFunction (pvSucc 0)) ![t.realize v] :=
  realize_pvFuncT1 e (pvSucc 0) t v

theorem realize_pvHalfT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (t : L.Term β) (v : β → M) :
    (pvHalfT e t).realize v = Structure.funMap (e.onFunction (pvHalf 0)) ![t.realize v] :=
  realize_pvFuncT1 e (pvHalf 0) t v

theorem realize_pvBitLenT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (t : L.Term β) (v : β → M) :
    (pvBitLenT e t).realize v = Structure.funMap (e.onFunction (pvBitLen 0)) ![t.realize v] :=
  realize_pvFuncT1 e (pvBitLen 0) t v

theorem realize_pvSeqGetT (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {β : Type}
    (w i : L.Term β) (v : β → M) :
    (pvSeqGetT e w i).realize v =
      Structure.funMap (e.onFunction (pvSeqGet 0)) ![w.realize v, i.realize v] :=
  realize_pvFuncT2 e (pvSeqGet 0) w i v

theorem realize_pvLe (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (pvLe e t₁ t₂).Realize v xs ↔
      Structure.RelMap (e.onRelation PVRel.le)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp only [pvLe, BoundedFormula.realize_rel]
  refine iff_of_eq (congrArg (Structure.RelMap (e.onRelation PVRel.le)) ?_)
  ext k; fin_cases k <;> rfl

theorem realize_pvLt (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (pvLt e t₁ t₂).Realize v xs ↔
      Structure.RelMap (e.onRelation PVRel.le)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] ∧
        t₁.realize (Sum.elim v xs) ≠ t₂.realize (Sum.elim v xs) := by
  simp only [pvLt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_pvLe]

theorem realize_bdEx (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (bdEx e t φ).Realize v xs ↔
      ∃ y : M, Structure.RelMap (e.onRelation PVRel.le) ![y, t.realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs y) := by
  simp only [bdEx, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_pvLe,
    realize_liftTerm1, Term.realize, Sum.elim_inr, Fin.snoc_last]

theorem realize_bdAll (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (bdAll e t φ).Realize v xs ↔
      ∀ y : M, Structure.RelMap (e.onRelation PVRel.le) ![y, t.realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs y) := by
  simp only [bdAll, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_pvLe,
    realize_liftTerm1, Term.realize, Sum.elim_inr, Fin.snoc_last]

theorem realize_bdAllLt (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (bdAllLt e t φ).Realize v xs ↔
      ∀ y : M, (Structure.RelMap (e.onRelation PVRel.le) ![y, t.realize (Sum.elim v xs)] ∧
        y ≠ t.realize (Sum.elim v xs)) → φ.Realize v (Fin.snoc xs y) := by
  simp only [bdAllLt, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_pvLt,
    realize_liftTerm1, Term.realize, Sum.elim_inr, Fin.snoc_last]

theorem realize_sbdEx (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (sbdEx e t φ).Realize v xs ↔
      ∃ y : M, Structure.RelMap (e.onRelation PVRel.le)
          ![y, (pvBitLenT e t).realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs y) :=
  realize_bdEx e (pvBitLenT e t) φ v xs

theorem realize_sbdAll (e : PVLang 0 →ᴸ L) {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (sbdAll e t φ).Realize v xs ↔
      ∀ y : M, Structure.RelMap (e.onRelation PVRel.le)
          ![y, (pvBitLenT e t).realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs y) :=
  realize_bdAll e (pvBitLenT e t) φ v xs

theorem realize_bSbdEx (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {M : Type*} [L.Structure M]
    {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (bSbdEx e b t φ).Realize v xs ↔
      ∃ y : M, Structure.RelMap (e.onRelation PVRel.le)
          ![y, (pvFuncT e b ![pvBitLenT e t]).realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs y) :=
  realize_bdEx e (pvFuncT e b ![pvBitLenT e t]) φ v xs

theorem realize_bSbdAll (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {M : Type*} [L.Structure M]
    {α : Type} {n : ℕ} (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (bSbdAll e b t φ).Realize v xs ↔
      ∀ y : M, Structure.RelMap (e.onRelation PVRel.le)
          ![y, (pvFuncT e b ![pvBitLenT e t]).realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs y) :=
  realize_bdAll e (pvFuncT e b ![pvBitLenT e t]) φ v xs

/-- Lift a variable substitution `α ⊕ Fin k → L.Term (β ⊕ Fin n)` under one additional bound
variable. -/
@[expose]
def liftSubst {α β : Type} {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) :
    α ⊕ Fin (k + 1) → L.Term (β ⊕ Fin (n + 1))
  | Sum.inl a => liftTerm1 (f (Sum.inl a))
  | Sum.inr j => Fin.lastCases (Term.var (Sum.inr (Fin.last n)))
      (fun j' => liftTerm1 (f (Sum.inr j'))) j

/-- Simultaneously substitute terms for both free and bound variables in a bounded formula. -/
@[expose]
def substVar {α β : Type} :
    ∀ {k n : ℕ}, (α ⊕ Fin k → L.Term (β ⊕ Fin n)) →
      L.BoundedFormula α k → L.BoundedFormula β n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.subst f) (t₂.subst f)
  | _, _, f, .rel R ts => .rel R (fun r => (ts r).subst f)
  | _, _, f, .imp φ₁ φ₂ => .imp (substVar f φ₁) (substVar f φ₂)
  | _, _, f, .all φ => .all (substVar (liftSubst f) φ)

private theorem liftTerm1_subst {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k)) :
    (liftTerm1 t).subst (liftSubst f) = liftTerm1 (t.subst f) := by
  induction t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr j =>
      simp only [liftTerm1, Term.relabel, Term.subst, Sum.map_inr, liftSubst,
        Fin.lastCases_castSucc]
  | func g ts ih =>
    simp only [liftTerm1, Term.relabel, Term.subst]
    congr 1; funext r; exact ih r

theorem substVar_not {α β : Type} {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n))
    (φ : L.BoundedFormula α k) : substVar f (∼φ) = ∼(substVar f φ) := by rfl

theorem substVar_inf {α β : Type} {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n))
    (φ₁ φ₂ : L.BoundedFormula α k) :
    substVar f (φ₁ ⊓ φ₂) = substVar f φ₁ ⊓ substVar f φ₂ := by rfl

theorem substVar_sup {α β : Type} {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n))
    (φ₁ φ₂ : L.BoundedFormula α k) :
    substVar f (φ₁ ⊔ φ₂) = substVar f φ₁ ⊔ substVar f φ₂ := by rfl

theorem substVar_pvLe (e : PVLang 0 →ᴸ L) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    substVar f (pvLe e t₁ t₂) = pvLe e (t₁.subst f) (t₂.subst f) := by
  simp only [pvLe, Relations.boundedFormula, substVar]
  congr 1; funext r; fin_cases r <;> rfl

theorem substVar_bdEx (e : PVLang 0 →ᴸ L) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (bdEx e t φ) = bdEx e (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [bdEx, substVar, substVar_inf, substVar_pvLe, liftTerm1_subst]
  congr 4
  simp only [Term.subst, liftSubst, Fin.lastCases_last]

theorem substVar_bdAll (e : PVLang 0 →ᴸ L) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (bdAll e t φ) = bdAll e (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [bdAll, substVar, substVar_pvLe, liftTerm1_subst]
  congr 3
  simp only [Term.subst, liftSubst, Fin.lastCases_last]

theorem substVar_sbdEx (e : PVLang 0 →ᴸ L) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (sbdEx e t φ) = sbdEx e (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [sbdEx, substVar_bdEx, pvBitLenT, pvFuncT, Term.subst]
  congr 2; funext r; fin_cases r; rfl

theorem substVar_sbdAll (e : PVLang 0 →ᴸ L) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (sbdAll e t φ) = sbdAll e (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [sbdAll, substVar_bdAll, pvBitLenT, pvFuncT, Term.subst]
  congr 2; funext r; fin_cases r; rfl

theorem substVar_bSbdEx (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (bSbdEx e b t φ) = bSbdEx e b (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [bSbdEx, substVar_bdEx, pvBitLenT, pvFuncT, Term.subst]
  congr 2; funext r; fin_cases r
  simp only [Matrix.cons_val_fin_one, Term.subst]
  congr 1; funext j; fin_cases j; rfl

theorem substVar_bSbdAll (e : PVLang 0 →ᴸ L) (b : PVFunc 0 1) {α β : Type} {k n : ℕ}
    (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    substVar f (bSbdAll e b t φ) = bSbdAll e b (t.subst f) (substVar (liftSubst f) φ) := by
  simp only [bSbdAll, substVar_bdAll, pvBitLenT, pvFuncT, Term.subst]
  congr 2; funext r; fin_cases r
  simp only [Matrix.cons_val_fin_one, Term.subst]
  congr 1; funext j; fin_cases j; rfl

theorem realize_substVar {M : Type*} [L.Structure M] {α β : Type} :
    ∀ {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n)) (φ : L.BoundedFormula α k)
      (v : β → M) (xs : Fin n → M),
      (substVar f φ).Realize v xs ↔
        φ.Realize (fun a => (f (Sum.inl a)).realize (Sum.elim v xs))
          (fun j => (f (Sum.inr j)).realize (Sum.elim v xs))
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, f, .equal t₁ t₂, v, xs => by
    simp only [substVar, BoundedFormula.Realize, Term.realize_subst]
    have h : (fun x => (f x).realize (Sum.elim v xs)) =
        Sum.elim (fun a => (f (Sum.inl a)).realize (Sum.elim v xs))
          (fun j => (f (Sum.inr j)).realize (Sum.elim v xs)) := by
      ext (a | j) <;> rfl
    rw [h]
  | _, _, f, .rel R ts, v, xs => by
    simp only [substVar, BoundedFormula.Realize, Term.realize_subst]
    have h : (fun x => (f x).realize (Sum.elim v xs)) =
        Sum.elim (fun a => (f (Sum.inl a)).realize (Sum.elim v xs))
          (fun j => (f (Sum.inr j)).realize (Sum.elim v xs)) := by
      ext (a | j) <;> rfl
    rw [h]
  | _, _, f, .imp φ₁ φ₂, v, xs => by
    simp only [substVar, BoundedFormula.realize_imp, realize_substVar f φ₁,
      realize_substVar f φ₂]
  | _, _, f, .all φ, v, xs => by
    simp only [substVar, BoundedFormula.realize_all]
    refine forall_congr' fun y => (realize_substVar (liftSubst f) φ v (Fin.snoc xs y)).trans ?_
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ ?_)
    · ext a; exact realize_liftTerm1 (f (Sum.inl a)) v xs y
    · ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [liftSubst, Fin.lastCases_last, Term.realize, Sum.elim_inr, Fin.snoc_last]
      · simp only [liftSubst, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        exact realize_liftTerm1 (f (Sum.inr j')) v xs y

/-- Substitute two terms for the two bound variables (`Fin 2`) of a bounded formula. -/
def substBound2 {α : Type} (φ : L.BoundedFormula α 2) (t₁ t₂ : L.Term α) : L.Formula α :=
  φ.toFormula.subst (Sum.elim Term.var ![t₁, t₂])

theorem realize_substBound2 {M : Type*} [L.Structure M] {α : Type}
    (φ : L.BoundedFormula α 2) (t₁ t₂ : L.Term α) (v : α → M) :
    (substBound2 φ t₁ t₂).Realize v ↔ φ.Realize v ![t₁.realize v, t₂.realize v] := by
  have h1 : (fun a : α ⊕ Fin 2 => (Sum.elim Term.var ![t₁, t₂] a).realize v) =
      Sum.elim v ![t₁.realize v, t₂.realize v] := by
    ext (a | i)
    · simp
    · fin_cases i <;> simp
  rw [substBound2, Formula.Realize, BoundedFormula.realize_subst, h1]
  exact (BoundedFormula.realize_toFormula φ (Sum.elim v ![t₁.realize v, t₂.realize v])).trans (by
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr])

end BoundedSyntax

/-! ### Bounded arithmetic formula hierarchy over `PVLang 0` (`preliminaries.tex:7-32`) -/

/-- Shorthand for the identity language homomorphism on `PVLang 0`. -/
abbrev pvId : PVLang 0 →ᴸ PVLang 0 := LHom.id (PVLang 0)

theorem pvId_onFunction {n : ℕ} (f : PVFunc 0 n) : pvId.onFunction f = f := rfl

theorem pvId_onRelation {n : ℕ} (R : PVRel n) : pvId.onRelation R = R := rfl

theorem pvId_onTheory (T : (PVLang 0).Theory) : pvId.onTheory T = T := by
  have hid : ∀ σ : (PVLang 0).Sentence, (LHom.id (PVLang 0)).onSentence σ = σ :=
    fun σ => congrFun (LHom.id_onBoundedFormula (L := PVLang 0) (α := Empty) (n := 0)) σ
  simp only [pvId, LHom.onTheory, hid, Set.image_id']

/-- **Definition (`preliminaries.tex:12`)**: Sharply bounded formulas `Σ^b_0 = Π^b_0` over `PV`,
built from quantifier-free formulas using Boolean connectives and sharply bounded quantifiers. -/
inductive IsSharpBounded {α : Type} : ∀ {n : ℕ}, (PVLang 0).BoundedFormula α n → Prop
  | of_isQF {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      φ.IsQF → IsSharpBounded φ
  | imp {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n} :
      IsSharpBounded φ₁ → IsSharpBounded φ₂ → IsSharpBounded (φ₁ ⟹ φ₂)
  | sbdEx {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsSharpBounded φ → IsSharpBounded (sbdEx pvId t φ)
  | sbdAll {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsSharpBounded φ → IsSharpBounded (sbdAll pvId t φ)

theorem IsSharpBounded.not {α : Type} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n}
    (h : IsSharpBounded φ) : IsSharpBounded (∼φ) :=
  h.imp (IsSharpBounded.of_isQF BoundedFormula.isQF_bot)

theorem IsSharpBounded.inf {α : Type} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n}
    (h₁ : IsSharpBounded φ₁) (h₂ : IsSharpBounded φ₂) : IsSharpBounded (φ₁ ⊓ φ₂) :=
  (h₁.imp h₂.not).not

theorem IsSharpBounded.sup {α : Type} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n}
    (h₁ : IsSharpBounded φ₁) (h₂ : IsSharpBounded φ₂) : IsSharpBounded (φ₁ ⊔ φ₂) :=
  h₁.not.imp h₂

/-- **Definition (`preliminaries.tex:13-19`)**: Bounded arithmetic hierarchy `Σ^b_i` (`pol = true`)
and `Π^b_i` (`pol = false`) over `PVLang 0`. -/
inductive IsBArith {α : Type} : Bool → ℕ → ∀ {n : ℕ}, (PVLang 0).BoundedFormula α n → Prop
  | zero {pol : Bool} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      IsSharpBounded φ → IsBArith pol 0 φ
  | of_prev {pol pol' : Bool} {i : ℕ} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      IsBArith pol' i φ → IsBArith pol (i + 1) φ
  | bdEx {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBArith true (i + 1) φ → IsBArith true (i + 1) (bdEx pvId t φ)
  | bdAll {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBArith false (i + 1) φ → IsBArith false (i + 1) (bdAll pvId t φ)
  | not {pol : Bool} {i : ℕ} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      IsBArith (!pol) (i + 1) φ → IsBArith pol (i + 1) (∼φ)
  | sbdEx {pol : Bool} {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBArith pol (i + 1) φ → IsBArith pol (i + 1) (sbdEx pvId t φ)
  | sbdAll {pol : Bool} {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBArith pol (i + 1) φ → IsBArith pol (i + 1) (sbdAll pvId t φ)
  | inf {pol : Bool} {i : ℕ} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n} :
      IsBArith pol (i + 1) φ₁ → IsBArith pol (i + 1) φ₂ → IsBArith pol (i + 1) (φ₁ ⊓ φ₂)
  | sup {pol : Bool} {i : ℕ} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n} :
      IsBArith pol (i + 1) φ₁ → IsBArith pol (i + 1) φ₂ → IsBArith pol (i + 1) (φ₁ ⊔ φ₂)

/-- Formula class `Σ^b_i` over `PV`. -/
@[expose]
def IsSigmaB (i : ℕ) {α : Type} {n : ℕ} (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsBArith true i φ

/-- Formula class `Π^b_i` over `PV`. -/
@[expose]
def IsPiB (i : ℕ) {α : Type} {n : ℕ} (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsBArith false i φ

theorem IsBArith.of_isSharpBounded {pol : Bool} :
    ∀ {i : ℕ} {α : Type} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n},
      IsSharpBounded φ → IsBArith pol i φ
  | 0, _, _, _, h => .zero h
  | _ + 1, _, _, _, h => .of_prev (pol' := pol) (IsBArith.of_isSharpBounded h)

theorem IsBArith.of_isQF {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    {φ : (PVLang 0).BoundedFormula α n} (h : φ.IsQF) : IsBArith pol i φ :=
  IsBArith.of_isSharpBounded (.of_isQF h)

theorem IsBArith.mono {pol : Bool} {i j : ℕ} (hij : i ≤ j) {α : Type} {n : ℕ}
    {φ : (PVLang 0).BoundedFormula α n} (h : IsBArith pol i φ) : IsBArith pol j φ := by
  induction hij with
  | refl => exact h
  | step _ ih => exact .of_prev ih

theorem IsBArith.inf' {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    {φ₁ φ₂ : (PVLang 0).BoundedFormula α n}
    (h₁ : IsBArith pol i φ₁) (h₂ : IsBArith pol i φ₂) : IsBArith pol i (φ₁ ⊓ φ₂) := by
  cases i with
  | zero =>
    cases h₁ with | zero h₁ =>
    cases h₂ with | zero h₂ => exact .zero (h₁.inf h₂)
  | succ i => exact .inf h₁ h₂

theorem IsBArith.sup' {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    {φ₁ φ₂ : (PVLang 0).BoundedFormula α n}
    (h₁ : IsBArith pol i φ₁) (h₂ : IsBArith pol i φ₂) : IsBArith pol i (φ₁ ⊔ φ₂) := by
  cases i with
  | zero =>
    cases h₁ with | zero h₁ =>
    cases h₂ with | zero h₂ => exact .zero (h₁.sup h₂)
  | succ i => exact .sup h₁ h₂

theorem IsBArith.not' {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    {φ : (PVLang 0).BoundedFormula α n} (h : IsBArith (!pol) i φ) : IsBArith pol i (∼φ) := by
  cases i with
  | zero => cases pol <;> cases h with | zero h => exact .zero h.not
  | succ i => exact .not h

theorem IsBArith.sbdEx' {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    (t : (PVLang 0).Term (α ⊕ Fin n)) {φ : (PVLang 0).BoundedFormula α (n + 1)}
    (h : IsBArith pol i φ) :
    IsBArith pol i (Papers.arxiv_2602_19934.sbdEx pvId t φ) := by
  cases i with
  | zero => cases h with | zero h => exact .zero (IsSharpBounded.sbdEx t h)
  | succ i => exact IsBArith.sbdEx t h

theorem IsBArith.sbdAll' {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    (t : (PVLang 0).Term (α ⊕ Fin n)) {φ : (PVLang 0).BoundedFormula α (n + 1)}
    (h : IsBArith pol i φ) :
    IsBArith pol i (Papers.arxiv_2602_19934.sbdAll pvId t φ) := by
  cases i with
  | zero => cases h with | zero h => exact .zero (IsSharpBounded.sbdAll t h)
  | succ i => exact IsBArith.sbdAll t h

/-- **Definition (`preliminaries.tex:20-24`)**: Strict bounded arithmetic classes `sΣ^b_i`
(`pol = true`) and `sΠ^b_i` (`pol = false`), with exactly `i` alternating bounded quantifiers
in front of a sharply bounded matrix. -/
inductive IsStrictBArith {α : Type} : Bool → ℕ → ∀ {n : ℕ}, (PVLang 0).BoundedFormula α n → Prop
  | zero {pol : Bool} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      IsSharpBounded φ → IsStrictBArith pol 0 φ
  | bdEx {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsStrictBArith false i φ → IsStrictBArith true (i + 1) (bdEx pvId t φ)
  | bdAll {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsStrictBArith true i φ → IsStrictBArith false (i + 1) (bdAll pvId t φ)

/-- Strict `sΣ^b_i` formula class. -/
@[expose]
def IsStrictSigmaB (i : ℕ) {α : Type} {n : ℕ} (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsStrictBArith true i φ

/-- Strict `sΠ^b_i` formula class. -/
@[expose]
def IsStrictPiB (i : ℕ) {α : Type} {n : ℕ} (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsStrictBArith false i φ

theorem IsStrictBArith.isBArith {pol : Bool} {i : ℕ} {α : Type} {n : ℕ}
    {φ : (PVLang 0).BoundedFormula α n} (h : IsStrictBArith pol i φ) : IsBArith pol i φ := by
  induction h with
  | zero h => exact .zero h
  | bdEx t _ ih => exact .bdEx t (.of_prev ih)
  | bdAll t _ ih => exact .bdAll t (.of_prev ih)

/-- **Definition (`preliminaries.tex:30-32`)**: `b`-bounded formula classes `bΣ^b_i` (`pol = true`)
and `bΠ^b_i` (`pol = false`), closing `sΣ^b_i` / `sΠ^b_i` under `b`-sharply bounded quantification,
conjunction, and disjunction. -/
inductive IsBBArith (b : PVFunc 0 1) {α : Type} :
    Bool → ℕ → ∀ {n : ℕ}, (PVLang 0).BoundedFormula α n → Prop
  | of_strict {pol : Bool} {i : ℕ} {n : ℕ} {φ : (PVLang 0).BoundedFormula α n} :
      IsStrictBArith pol i φ → IsBBArith b pol i φ
  | bSbdEx {pol : Bool} {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBBArith b pol i φ → IsBBArith b pol i (bSbdEx pvId b t φ)
  | bSbdAll {pol : Bool} {i : ℕ} {n : ℕ} (t : (PVLang 0).Term (α ⊕ Fin n))
      {φ : (PVLang 0).BoundedFormula α (n + 1)} :
      IsBBArith b pol i φ → IsBBArith b pol i (bSbdAll pvId b t φ)
  | inf {pol : Bool} {i : ℕ} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n} :
      IsBBArith b pol i φ₁ → IsBBArith b pol i φ₂ → IsBBArith b pol i (φ₁ ⊓ φ₂)
  | sup {pol : Bool} {i : ℕ} {n : ℕ} {φ₁ φ₂ : (PVLang 0).BoundedFormula α n} :
      IsBBArith b pol i φ₁ → IsBBArith b pol i φ₂ → IsBBArith b pol i (φ₁ ⊔ φ₂)

/-- Formula class `bΣ^b_i`. -/
@[expose]
def IsBSigmaB (b : PVFunc 0 1) (i : ℕ) {α : Type} {n : ℕ}
    (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsBBArith b true i φ

/-- Formula class `bΠ^b_i`. -/
@[expose]
def IsBPiB (b : PVFunc 0 1) (i : ℕ) {α : Type} {n : ℕ}
    (φ : (PVLang 0).BoundedFormula α n) : Prop :=
  IsBBArith b false i φ

/-- **Definition (`preliminaries.tex:25`)**: `Δ^b_i` formulas over a base theory `T`. -/
@[expose]
def IsDeltaB (T : (PVLang 0).Theory) (i : ℕ) {α : Type} (φ : (PVLang 0).Formula α) : Prop :=
  IsSigmaB i φ ∧ ∃ ψ : (PVLang 0).Formula α, IsPiB i ψ ∧ T ⊨ᵇ (φ.iff ψ)

/-! ### Universal theories `TPV i` (`PV_{i+1}`) and closure under definition by cases -/

/-- Universal theory `PV_{i+1}` (`TPV i`): all true universal `PVLang i`-sentences in `ℕ`.
In particular `TPV 0` is the semantic universal theory `PV_1`. -/
@[expose]
def TPV (i : ℕ) : (PVLang i).Theory :=
  {σ : (PVLang i).Sentence | σ.IsUniversal ∧ @Sentence.Realize (PVLang i) ℕ (pvNatStructure i) σ}

instance TPV_isUniversal (i : ℕ) : (TPV i).IsUniversal :=
  ⟨fun _ h => h.1⟩

theorem nat_models_TPV (i : ℕ) : @Theory.Model (PVLang i) ℕ (pvNatStructure i) (TPV i) :=
  @Theory.Model.mk (PVLang i) ℕ (pvNatStructure i) (TPV i) (fun _ h => h.2)

theorem pvLangHom_onTheory_TPV_subset {i j : ℕ} (hij : i ≤ j) :
    (pvLangHom hij).onTheory (TPV i) ⊆ TPV j := by
  rintro _ ⟨σ, ⟨hu, hreal⟩, rfl⟩
  let _ : (PVLang i).Structure ℕ := pvNatStructure i
  let _ : (PVLang j).Structure ℕ := pvNatStructure j
  refine ⟨isUniversal_onBoundedFormula (pvLangHom hij) hu, ?_⟩
  rw [LHom.onSentence, LHom.onFormula, Sentence.Realize, Formula.Realize]
  rw [Sentence.Realize, Formula.Realize] at hreal
  exact (pvLangHom_realize_boundedFormula hij σ _ _).mpr hreal

/-- Transfer any true quantifier-free `PVLang i` identity on `ℕ` to every model `M ⊨ e(TPV i)`. -/
theorem tpv_fact {i : ℕ} {L : FirstOrder.Language.{0, 0}} (e : PVLang i →ᴸ L) {M : Type*}
    [L.Structure M] (hM : M ⊨ e.onTheory (TPV i)) {m : ℕ} (φ : (PVLang i).Formula (Fin m))
    (hqf : φ.IsQF)
    (hnat : ∀ v : Fin m → ℕ,
      @Formula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin m) φ v) :
    ∀ v : Fin m → M, (e.onFormula φ).Realize v := by
  have hmem : closeAllFin φ ∈ TPV i := by
    refine ⟨isUniversal_closeAllFin hqf, ?_⟩
    exact (@realize_closeAllFin (PVLang i) m ℕ (pvNatStructure i) φ).mpr hnat
  have hM' : M ⊨ e.onSentence (closeAllFin φ) := hM.realize_of_mem _ ⟨_, hmem, rfl⟩
  let _ : (PVLang i).Structure M := e.reduct M
  have hred : M ⊨ closeAllFin φ := (e.realize_onSentence (M := M) (closeAllFin φ)).mp hM'
  intro v
  exact (e.realize_onFormula (M := M) φ).mpr ((realize_closeAllFin φ).mp hred v)

/-- **Lemma (`lemmapvifthenelse`, `witnessing.tex:27-38`)**:
Any language `L` extending `PVLang 0` (with the same relation symbols) and theory `T` extending
`TPV 0` has terms closed under definition by cases by open formulas. -/
theorem lemmapvifthenelse {L : FirstOrder.Language.{0, 0}} (e : PVLang 0 →ᴸ L)
    (hrel : ∀ k (R : L.Relations k), ∃ R₀ : PVRel k, e.onRelation R₀ = R)
    (T : L.Theory) (hTPV : e.onTheory (TPV 0) ⊆ T) :
    ClosedUnderDefByCases T := by
  have hnatF : ∀ {k} (f : PVFunc 0 k) (u : Fin k → ℕ),
      @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) u = f.fn u :=
    fun f u => pvNatStructure_funMap f u
  have hnatR : ∀ (u : Fin 2 → ℕ),
      @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) u =
        (u 0 ≤ u 1) := fun u => propext (pvNatStructure_relMap_le u)
  have hredF : ∀ (M : Type) [L.Structure M] {k} (f : PVFunc 0 k) (u : Fin k → M),
      @Structure.funMap (PVLang 0) M (e.reduct M) k (pvId.onFunction f) u =
        Structure.funMap (e.onFunction f) u := fun _ _ _ _ _ => rfl
  have hredR : ∀ (M : Type) [L.Structure M] (u : Fin 2 → M),
      @Structure.RelMap (PVLang 0) M (e.reduct M) 2 (pvId.onRelation PVRel.le) u =
        Structure.RelMap (e.onRelation PVRel.le) u := fun _ _ _ => rfl
  -- First construct a Boolean indicator term `ind(φ)` with `T ⊨ ind(φ) = 1 ↔ φ`.
  have hind : ∀ (m : ℕ) (φ : L.Formula (Fin m)), φ.IsQF →
      ∃ f : L.Term (Fin m), ∀ (M : Type) [L.Structure M] [M ⊨ T] (v : Fin m → M),
        f.realize v = (pvOneT e).realize v ↔ φ.Realize v := by
    intro m φ hqf
    have h01 : ∀ (M : Type) [L.Structure M] [M ⊨ T],
        Structure.funMap (e.onFunction (pvZero 0)) ![] ≠
          Structure.funMap (e.onFunction (pvOne 0)) (![] : Fin 0 → M) := by
      intro M _ hMT
      let _ : (PVLang 0).Structure M := e.reduct M
      have h := (e.realize_onFormula (M := M) _).mp (tpv_fact e (Theory.Model.mono hMT hTPV)
        (∼((pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)) =' pvOneT pvId))
        ((BoundedFormula.IsAtomic.equal _ _).isQF.not)
        (fun _ => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          rw [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
            realize_pvZeroT, realize_pvOneT, hnatF, hnatF, pvZero_fn, pvOne_fn]
          decide) Fin.elim0)
      rw [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        realize_pvZeroT, realize_pvOneT, hredF, hredF] at h
      exact h
    have heq_spec : ∀ (M : Type) [L.Structure M] [M ⊨ T] (a b : M),
        Structure.funMap (e.onFunction (pvEqBool 0)) ![a, b] =
          Structure.funMap (e.onFunction (pvOne 0)) ![] ↔ a = b := by
      intro M _ hMT a b
      let _ : (PVLang 0).Structure M := e.reduct M
      let φe : (PVLang 0).Formula (Fin 2) :=
        ((pvFuncT pvId (pvEqBool 0) ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] ='
            pvOneT pvId) ⟹ (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))) ⊓
        ((Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ⟹
          (pvFuncT pvId (pvEqBool 0) ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] ='
            pvOneT pvId))
      have h := (e.realize_onFormula (M := M) φe).mp (tpv_fact e (Theory.Model.mono hMT hTPV) φe
        (((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            (BoundedFormula.IsAtomic.equal _ _).isQF).inf
          ((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            (BoundedFormula.IsAtomic.equal _ _).isQF))
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
            BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
            BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT,
            hnatF, hnatF, pvEqBool_fn, pvOne_fn]
          simp only [Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases hv : v 0 = v 1 <;> simp [hv]) ![a, b])
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT, hredF, hredF] at h
      simpa [Term.realize, iff_iff_implies_and_implies] using h
    have hle_spec : ∀ (M : Type) [L.Structure M] [M ⊨ T] (a b : M),
        Structure.funMap (e.onFunction (pvLeBool 0)) ![a, b] =
          Structure.funMap (e.onFunction (pvOne 0)) ![] ↔
          Structure.RelMap (e.onRelation PVRel.le) ![a, b] := by
      intro M _ hMT a b
      let _ : (PVLang 0).Structure M := e.reduct M
      let φl : (PVLang 0).Formula (Fin 2) :=
        ((pvFuncT pvId (pvLeBool 0) ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] ='
            pvOneT pvId) ⟹ pvLe pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))) ⊓
        (pvLe pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⟹
          (pvFuncT pvId (pvLeBool 0) ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] ='
            pvOneT pvId))
      have h := (e.realize_onFormula (M := M) φl).mp (tpv_fact e (Theory.Model.mono hMT hTPV) φl
        (((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            (BoundedFormula.IsAtomic.rel _ _).isQF).inf
          ((BoundedFormula.IsAtomic.rel _ _).isQF.imp
            (BoundedFormula.IsAtomic.equal _ _).isQF))
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
            BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
            realize_pvLe, realize_pvFuncT2, realize_pvOneT,
            hnatF, hnatF, hnatR, pvLeBool_fn, pvOne_fn]
          simp only [Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases hv : v 0 ≤ v 1 <;> simp [hv]) ![a, b])
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_pvLe, realize_pvFuncT2, realize_pvOneT, hredF, hredF, hredR] at h
      simpa [Term.realize, iff_iff_implies_and_implies] using h
    have himp_spec : ∀ (M : Type) [L.Structure M] [M ⊨ T] (a b : M),
        Structure.funMap (e.onFunction (pvImpBool 0)) ![a, b] =
          Structure.funMap (e.onFunction (pvOne 0)) ![] ↔
          (a = Structure.funMap (e.onFunction (pvOne 0)) ![] →
            b = Structure.funMap (e.onFunction (pvOne 0)) ![]) := by
      intro M _ hMT a b
      let _ : (PVLang 0).Structure M := e.reduct M
      let one0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvOneT pvId
      let lhs0 : (PVLang 0).Formula (Fin 2) :=
        pvFuncT pvId (pvImpBool 0) ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] =' one0
      let rhs0 : (PVLang 0).Formula (Fin 2) :=
        (Term.var (Sum.inl 0) =' one0) ⟹ (Term.var (Sum.inl 1) =' one0)
      have h := (e.realize_onFormula (M := M) ((lhs0 ⟹ rhs0) ⊓ (rhs0 ⟹ lhs0))).mp
        (tpv_fact e (Theory.Model.mono hMT hTPV) ((lhs0 ⟹ rhs0) ⊓ (rhs0 ⟹ lhs0))
        ((((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            ((BoundedFormula.IsAtomic.equal _ _).isQF.imp
              (BoundedFormula.IsAtomic.equal _ _).isQF)).inf
          (((BoundedFormula.IsAtomic.equal _ _).isQF.imp
              (BoundedFormula.IsAtomic.equal _ _).isQF).imp
            (BoundedFormula.IsAtomic.equal _ _).isQF)))
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          dsimp only [lhs0, rhs0, one0]
          rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
            BoundedFormula.realize_imp, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
            BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
            BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT,
            hnatF, hnatF, pvImpBool_fn, pvOne_fn]
          simp only [Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases h1 : v 0 = 1 <;> by_cases h2 : v 1 = 1 <;> simp [h1, h2]) ![a, b])
      dsimp only [lhs0, rhs0, one0] at h
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_imp, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT, hredF, hredF] at h
      simpa [Term.realize, iff_iff_implies_and_implies] using h
    induction hqf with
    | falsum =>
      refine ⟨pvZeroT e, fun M _ _ v => ?_⟩
      rw [realize_pvZeroT, realize_pvOneT, Formula.Realize]
      exact ⟨fun h => (h01 M h).elim, False.elim⟩
    | of_isAtomic hA =>
      cases hA with
      | equal t₁ t₂ =>
        let t₁' : L.Term (Fin m) := t₁.relabel (Sum.elim id Fin.elim0)
        let t₂' : L.Term (Fin m) := t₂.relabel (Sum.elim id Fin.elim0)
        refine ⟨pvFuncT e (pvEqBool 0) ![t₁', t₂'], fun M _ _ v => ?_⟩
        have ht : ∀ t : L.Term (Fin m ⊕ Fin 0),
            (t.relabel (Sum.elim id Fin.elim0)).realize v = t.realize (Sum.elim v default) := by
          intro t; rw [Term.realize_relabel]; congr 1; ext (a | i)
          · rfl
          · exact i.elim0
        rw [realize_pvFuncT2, realize_pvOneT, ht, ht, Formula.Realize,
          BoundedFormula.realize_bdEqual]
        exact heq_spec M _ _
      | rel R ts =>
        obtain ⟨R₀, hR₀⟩ := hrel _ R
        cases R₀ with
        | le =>
          subst hR₀
          let t₀ : L.Term (Fin m) := (ts 0).relabel (Sum.elim id Fin.elim0)
          let t₁ : L.Term (Fin m) := (ts 1).relabel (Sum.elim id Fin.elim0)
          refine ⟨pvFuncT e (pvLeBool 0) ![t₀, t₁], fun M _ _ v => ?_⟩
          have ht : ∀ t : L.Term (Fin m ⊕ Fin 0),
              (t.relabel (Sum.elim id Fin.elim0)).realize v = t.realize (Sum.elim v default) := by
            intro t; rw [Term.realize_relabel]; congr 1; ext (a | i)
            · rfl
            · exact i.elim0
          have hts : (fun k : Fin 2 => (ts k).realize (Sum.elim v default)) =
              ![(ts 0).realize (Sum.elim v default), (ts 1).realize (Sum.elim v default)] := by
            ext k; fin_cases k <;> rfl
          rw [realize_pvFuncT2, realize_pvOneT, ht, ht, Formula.Realize,
            BoundedFormula.realize_rel, hts]
          exact hle_spec M _ _
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨f₁, hf₁⟩ := ih₁
      obtain ⟨f₂, hf₂⟩ := ih₂
      refine ⟨pvFuncT e (pvImpBool 0) ![f₁, f₂], fun M _ _ v => ?_⟩
      rw [realize_pvFuncT2, realize_pvOneT, Formula.Realize, BoundedFormula.realize_imp]
      have h1 := hf₁ M v
      have h2 := hf₂ M v
      rw [realize_pvOneT, Formula.Realize] at h1 h2
      rw [← h1, ← h2]
      exact himp_spec M _ _
  -- Combine indicator term with `pvIfThenElse`.
  intro m φ hqf t₁ t₂
  obtain ⟨f, hf⟩ := hind m φ hqf
  refine ⟨pvFuncT e (pvIfThenElse 0) ![f, t₁, t₂], ?_⟩
  rw [Theory.models_formula_iff]
  intro M v
  have hMT : M ⊨ T := M.is_model
  let _ : (PVLang 0).Structure M := e.reduct M
  let iteSpec : (PVLang 0).Formula (Fin 3) :=
    ((Term.var (Sum.inl 0) =' pvOneT pvId) ⟹
      (pvFuncT pvId (pvIfThenElse 0)
        ![Term.var (Sum.inl 0), Term.var (Sum.inl 1), Term.var (Sum.inl 2)] ='
          Term.var (Sum.inl 1))) ⊓
    (∼(Term.var (Sum.inl 0) =' pvOneT pvId) ⟹
      (pvFuncT pvId (pvIfThenElse 0)
        ![Term.var (Sum.inl 0), Term.var (Sum.inl 1), Term.var (Sum.inl 2)] ='
          Term.var (Sum.inl 2)))
  have hite := (e.realize_onFormula (M := M) iteSpec).mp
    (tpv_fact e (Theory.Model.mono hMT hTPV) iteSpec
    (((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF.not.imp (BoundedFormula.IsAtomic.equal _ _).isQF))
    (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
        realize_pvFuncT3, realize_pvOneT, hnatF, hnatF, pvIfThenElse_fn, pvOne_fn]
      simp only [Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h : w 0 = 1 <;> simp [h]) ![f.realize v, t₁.realize v, t₂.realize v])
  rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
    realize_pvFuncT3, realize_pvOneT, hredF, hredF] at hite
  have hite' : (f.realize v = (pvOneT e).realize v →
      (pvFuncT e (pvIfThenElse 0) ![f, t₁, t₂]).realize v = t₁.realize v) ∧
      (f.realize v ≠ (pvOneT e).realize v →
      (pvFuncT e (pvIfThenElse 0) ![f, t₁, t₂]).realize v = t₂.realize v) := by
    rw [realize_pvFuncT3, realize_pvOneT]
    simpa [Term.realize] using hite
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not, Formula.realize_equal]
  by_cases hφ : φ.Realize v
  · exact Or.inl ⟨hφ, hite'.1 ((hf M v).mpr hφ)⟩
  · exact Or.inr ⟨hφ, hite'.2 (fun h => hφ ((hf M v).mp h))⟩


end Papers.arxiv_2602_19934
