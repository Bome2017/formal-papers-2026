module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2602_02091.LambdaBase

/-!
# Primitive Recursive Coding of Simple Types, Terms, and Worklist Type-Checking

This module defines natural-number encodings `encodeTy`/`decodeTy` for `STy` and
`encodeTerm`/`decodeTerm` for `LTerm`, equips `RawHOMInstance` with `Primcodable`, and builds a
primitive recursive worklist type-checker (`checkStep`, `checkExec`) for closed STLC typability
parameterized by explicit application-type annotations.

## Main definitions

* `Papers.arxiv_2602_02091.encodeTy`, `Papers.arxiv_2602_02091.decodeTy`: bijection `STy ≃ ℕ`.
* `Papers.arxiv_2602_02091.encodeTerm`, `Papers.arxiv_2602_02091.decodeTerm`: injection of
  `LTerm` into `ℕ` with primitive recursive range.
* `Papers.arxiv_2602_02091.instPrimcodableRawHOMInstance`: `Primcodable` on `RawHOMInstance`.
* `Papers.arxiv_2602_02091.checkStep`, `Papers.arxiv_2602_02091.checkExec`: primitive recursive
  annotated worklist type-checker.

## Main results

* `Papers.arxiv_2602_02091.hasType_of_checkExec`: soundness of the worklist type-checker.
* `Papers.arxiv_2602_02091.primrec_unpair_left`, `primrec_unpair_right`,
  `primrec_encodeTy_arrN`, `primrec_encodeTerm_absN`, `primrec_encodeTerm_multiApp`: primitive
  recursion combinators for pairing projections and term/type builders.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Pairing Helpers -/

/-- Pairing upper bound: `Nat.pair x y < (m + 1) * (m + 1)` whenever `x ≤ m` and `y ≤ m`. -/
theorem nat_pair_lt_sq_succ {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    Nat.pair x y < (m + 1) * (m + 1) := by
  unfold Nat.pair
  split_ifs with h
  · have h1 : y * y ≤ m * m := Nat.mul_le_mul hy hy
    nlinarith
  · have h1 : x * x ≤ m * m := Nat.mul_le_mul hx hx
    nlinarith

/-- For `tag ≥ 2`, `arg < Nat.pair tag arg`. -/
theorem lt_nat_pair_of_two_le {tag arg : ℕ} (ht : 2 ≤ tag) : arg < Nat.pair tag arg := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

/-- If `2 ≤ n.unpair.1`, then `n.unpair.2 < n`. -/
theorem unpair_snd_lt_of_two_le {n : ℕ} (h : 2 ≤ n.unpair.1) : n.unpair.2 < n := by
  conv_rhs => rw [← Nat.pair_unpair n]
  exact lt_nat_pair_of_two_le h

/-- Left projection of `Nat.unpair` is primitive recursive. -/
theorem primrec_unpair_left : Primrec (fun n : ℕ ↦ n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

/-- Right projection of `Nat.unpair` is primitive recursive. -/
theorem primrec_unpair_right : Primrec (fun n : ℕ ↦ n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

/-- Binary `max` on `ℕ` is primitive recursive. -/
theorem primrec_max_nat : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp .fst .snd) .snd .fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le]

/-! ### Encoding `STy` and `LTerm` into `ℕ` -/

/-- Encode a simple type `STy` as a natural number. -/
@[expose] def encodeTy : STy → ℕ
  | .base () => 0
  | .arrow σ τ => Nat.pair (encodeTy σ) (encodeTy τ) + 1

@[simp] theorem encodeTy_base : encodeTy (.base ()) = 0 := rfl
@[simp] theorem encodeTy_iota : encodeTy iota = 0 := rfl
@[simp] theorem encodeTy_arrow (σ τ : STy) :
    encodeTy (σ ⤳ τ) = Nat.pair (encodeTy σ) (encodeTy τ) + 1 := rfl

/-- Decode a natural number to a simple type `STy`. -/
@[expose] def decodeTy : ℕ → STy
  | 0 => iota
  | k + 1 =>
    have _hlt1 : k.unpair.1 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le k)
    have _hlt2 : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
    decodeTy k.unpair.1 ⤳ decodeTy k.unpair.2

theorem decodeTy_encodeTy (σ : STy) : decodeTy (encodeTy σ) = σ := by
  induction σ with
  | base u => cases u; rw [encodeTy_base, decodeTy, ← base_unit_eq_iota]
  | arrow σ₁ σ₂ ih₁ ih₂ =>
    simp only [encodeTy, decodeTy, Nat.unpair_pair, ih₁, ih₂]

theorem encodeTy_decodeTy (n : ℕ) : encodeTy (decodeTy n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [decodeTy]
    | succ k =>
      have h1 : k.unpair.1 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le k)
      have h2 : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      simp only [decodeTy, encodeTy, ih _ h1, ih _ h2, Nat.pair_unpair]

/-- Bijection between `STy` and `ℕ`. -/
def equivTyNat : STy ≃ ℕ where
  toFun := encodeTy
  invFun := decodeTy
  left_inv := decodeTy_encodeTy
  right_inv := encodeTy_decodeTy

/-- Encode a locally nameless term `LTerm` as a natural number. -/
@[expose] def encodeTerm : LTerm → ℕ
  | .bvar n => Nat.pair 0 n
  | .fvar x => Nat.pair 1 x
  | .abs M => Nat.pair 2 (encodeTerm M)
  | .app M N => Nat.pair 3 (Nat.pair (encodeTerm M) (encodeTerm N))

@[simp] theorem encodeTerm_bvar (n : ℕ) : encodeTerm (.bvar n) = Nat.pair 0 n := rfl
@[simp] theorem encodeTerm_fvar (x : ℕ) : encodeTerm (fvar x) = Nat.pair 1 x := rfl
@[simp] theorem encodeTerm_abs (M : LTerm) : encodeTerm M.abs = Nat.pair 2 (encodeTerm M) := rfl
@[simp] theorem encodeTerm_app (M N : LTerm) :
    encodeTerm (.app M N) = Nat.pair 3 (Nat.pair (encodeTerm M) (encodeTerm N)) := rfl

/-- Primitive recursive validity predicate for `encodeTerm` codes. -/
private def validTermCode : ℕ → Bool
  | n =>
    if n.unpair.1 = 0 then true
    else if n.unpair.1 = 1 then true
    else if h2 : n.unpair.1 = 2 then
      have _hlt2 : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      validTermCode n.unpair.2
    else if h3 : n.unpair.1 = 3 then
      have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      have _hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have _hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      validTermCode n.unpair.2.unpair.1 && validTermCode n.unpair.2.unpair.2
    else false

/-- Decode a natural number into an `Option LTerm`. -/
@[expose] def decodeTerm : ℕ → Option LTerm
  | n =>
    if n.unpair.1 = 0 then some (.bvar n.unpair.2)
    else if n.unpair.1 = 1 then some (.fvar n.unpair.2)
    else if h2 : n.unpair.1 = 2 then
      have _hlt2 : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      (decodeTerm n.unpair.2).map .abs
    else if h3 : n.unpair.1 = 3 then
      have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      have _hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have _hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      (decodeTerm n.unpair.2.unpair.1).bind fun l ↦
        (decodeTerm n.unpair.2.unpair.2).map fun r ↦ .app l r
    else none

theorem decodeTerm_encodeTerm (M : LTerm) : decodeTerm (encodeTerm M) = some M := by
  induction M with
  | bvar n => simp [encodeTerm, decodeTerm]
  | fvar x => simp [encodeTerm, decodeTerm]
  | abs M ih =>
    rw [encodeTerm, decodeTerm]
    simp [ih]
  | app M N ihM ihN =>
    rw [encodeTerm, decodeTerm]
    simp [ihM, ihN]

private lemma validTermCode_iff (n : ℕ) :
    (validTermCode n = true → ∃ M, decodeTerm n = some M ∧ encodeTerm M = n) ∧
    (validTermCode n = false → decodeTerm n = none) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have htag : n = Nat.pair n.unpair.1 n.unpair.2 := (Nat.pair_unpair n).symm
    rw [validTermCode, decodeTerm]
    by_cases h0 : n.unpair.1 = 0
    · simp only [h0, ↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      refine ⟨.bvar n.unpair.2, rfl, ?_⟩
      simp [encodeTerm, ← h0, ← htag]
    · by_cases h1 : n.unpair.1 = 1
      · simp only [h1, Nat.reduceEqDiff, ↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff,
          and_true]
        intro _
        refine ⟨.fvar n.unpair.2, rfl, ?_⟩
        simp [encodeTerm, ← h1, ← htag]
      · by_cases h2 : n.unpair.1 = 2
        · have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
          simp only [h2, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte]
          constructor
          · intro hv
            obtain ⟨M, hd, he⟩ := (ih _ hlt).1 hv
            refine ⟨.abs M, by rw [hd]; rfl, ?_⟩
            simp [encodeTerm, he, ← h2, ← htag]
          · intro hv
            rw [(ih _ hlt).2 hv]; rfl
        · by_cases h3 : n.unpair.1 = 3
          · have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
            have hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
            have hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
            simp only [h3, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte]
            constructor
            · intro hv
              rw [Bool.and_eq_true] at hv
              obtain ⟨M₁, hd₁, he₁⟩ := (ih _ hlt1).1 hv.1
              obtain ⟨M₂, hd₂, he₂⟩ := (ih _ hlt2).1 hv.2
              refine ⟨.app M₁ M₂, by rw [hd₁, hd₂]; rfl, ?_⟩
              simp [encodeTerm, he₁, he₂, Nat.pair_unpair, ← h3, ← htag]
            · intro hv
              rw [Bool.and_eq_false_iff] at hv
              rcases hv with h | h
              · rw [(ih _ hlt1).2 h]; rfl
              · cases hdm : decodeTerm n.unpair.2.unpair.1 with
                | none => rfl
                | some M₁ => simp [(ih _ hlt2).2 h]
          · simp [h0, h1, h2, h3]

private lemma primrec_termCode_fold {α : Type} [Primcodable α] (d : α) (f : ℕ → α)
    (b0 b1 : ℕ → α) (b2 : α → α) (b3 : α → α → α)
    (hb0 : Primrec b0) (hb1 : Primrec b1) (hb2 : Primrec b2) (hb3 : Primrec₂ b3)
    (hf : ∀ n, f n =
      if n.unpair.1 = 0 then b0 n.unpair.2
      else if n.unpair.1 = 1 then b1 n.unpair.2
      else if n.unpair.1 = 2 then b2 (f n.unpair.2)
      else if n.unpair.1 = 3 then b3 (f n.unpair.2.unpair.1) (f n.unpair.2.unpair.2)
      else d) :
    Primrec f := by
  have hrec : Primrec₂ (fun (_ : Unit) n ↦ f n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) n ↦ f n)
      (g := fun _ xs ↦
        let n := xs.length
        let tag := n.unpair.1
        let arg := n.unpair.2
        some (if tag = 0 then b0 arg
          else if tag = 1 then b1 arg
          else if tag = 2 then b2 (xs.getD arg d)
          else if tag = 3 then b3 (xs.getD arg.unpair.1 d) (xs.getD arg.unpair.2 d)
          else d)) ?_ ?_
    · have hlen : Primrec (fun p : Unit × List α ↦ p.2.length) := Primrec.list_length.comp .snd
      have htag : Primrec (fun p : Unit × List α ↦ p.2.length.unpair.1) :=
        primrec_unpair_left.comp hlen
      have harg : Primrec (fun p : Unit × List α ↦ p.2.length.unpair.2) :=
        primrec_unpair_right.comp hlen
      have h2 : Primrec (fun p : Unit × List α ↦ b2 (p.2.getD p.2.length.unpair.2 d)) :=
        hb2.comp ((Primrec.list_getD d).comp .snd harg)
      have h3 : Primrec (fun p : Unit × List α ↦
          b3 (p.2.getD p.2.length.unpair.2.unpair.1 d)
            (p.2.getD p.2.length.unpair.2.unpair.2 d)) :=
        hb3.comp
          ((Primrec.list_getD d).comp .snd (primrec_unpair_left.comp harg))
          ((Primrec.list_getD d).comp .snd (primrec_unpair_right.comp harg))
      refine Primrec.option_some.comp ?_
      refine Primrec.ite (Primrec.eq.comp htag (.const 0)) (hb0.comp harg) ?_
      refine Primrec.ite (Primrec.eq.comp htag (.const 1)) (hb1.comp harg) ?_
      refine Primrec.ite (Primrec.eq.comp htag (.const 2)) h2 ?_
      exact Primrec.ite (Primrec.eq.comp htag (.const 3)) h3 (.const d)
    · intro _ n
      rw [hf n]
      have hlen : ((List.range n).map f).length = n := by simp
      simp only [hlen]
      congr 1
      by_cases h0 : n.unpair.1 = 0
      · simp [h0]
      · by_cases h1 : n.unpair.1 = 1
        · simp [h1]
        · by_cases h2 : n.unpair.1 = 2
          · have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
            simp [h2, List.getD_eq_getElem?_getD, hlt]
          · by_cases h3 : n.unpair.1 = 3
            · have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
              have hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
              have hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
              simp [h3, List.getD_eq_getElem?_getD, hlt1, hlt2]
            · simp [h0, h1, h2, h3]
  exact hrec.comp (.const ()) .id

private lemma primrec_validTermCode : Primrec validTermCode :=
  primrec_termCode_fold false validTermCode (fun _ ↦ true) (fun _ ↦ true) id (· && ·)
    (.const true) (.const true) .id Primrec.and (fun n ↦ by rw [validTermCode]; rfl)

/-! ### `Primcodable RawHOMInstance` -/

/-- Encode a `RawHOMInstance` as a natural number. -/
@[expose] def encodeRawHOM (r : RawHOMInstance) : ℕ :=
  Nat.pair (Nat.pair (encodeTy r.σ) (encodeTy r.τ))
    (Nat.pair (encodeTerm r.F) (encodeTerm r.N))

/-- Decode a natural number into an `Option RawHOMInstance`. -/
@[expose] def decodeRawHOM (n : ℕ) : Option RawHOMInstance :=
  let tyPart := n.unpair.1
  let tmPart := n.unpair.2
  let σ := decodeTy tyPart.unpair.1
  let τ := decodeTy tyPart.unpair.2
  (decodeTerm tmPart.unpair.1).bind fun F ↦
    (decodeTerm tmPart.unpair.2).map fun N ↦ ⟨σ, τ, F, N⟩

/-- `Encodable` instance for `RawHOMInstance`. -/
instance instEncodableRawHOMInstance : Encodable RawHOMInstance where
  encode := encodeRawHOM
  decode := decodeRawHOM
  encodek r := by
    simp [encodeRawHOM, decodeRawHOM, decodeTy_encodeTy, decodeTerm_encodeTerm]

theorem encode_rawHOMInstance (r : RawHOMInstance) :
    Encodable.encode r = Nat.pair (Nat.pair (encodeTy r.σ) (encodeTy r.τ))
      (Nat.pair (encodeTerm r.F) (encodeTerm r.N)) := rfl

/-- `Primcodable` instance for `RawHOMInstance`. -/
instance instPrimcodableRawHOMInstance : Primcodable RawHOMInstance where
  prim := by
    have hvalid : Primrec (fun n : ℕ ↦
        validTermCode n.unpair.2.unpair.1 && validTermCode n.unpair.2.unpair.2) :=
      Primrec.and.comp
        (primrec_validTermCode.comp (primrec_unpair_left.comp primrec_unpair_right))
        (primrec_validTermCode.comp (primrec_unpair_right.comp primrec_unpair_right))
    have hfun : Primrec (fun n : ℕ ↦
        if validTermCode n.unpair.2.unpair.1 && validTermCode n.unpair.2.unpair.2 then
          n + 1
        else 0) :=
      Primrec.ite (Primrec.eq.comp hvalid (.const true)) Primrec.succ (.const 0)
    refine (Primrec.nat_iff.mp hfun).of_eq fun n ↦ ?_
    change _ = Encodable.encode (decodeRawHOM n)
    unfold decodeRawHOM
    dsimp only
    cases hv1 : validTermCode n.unpair.2.unpair.1 with
    | false =>
      rw [(validTermCode_iff _).2 hv1]
      rfl
    | true =>
      obtain ⟨F, hdF, heF⟩ := (validTermCode_iff _).1 hv1
      rw [hdF]
      cases hv2 : validTermCode n.unpair.2.unpair.2 with
      | false =>
        rw [(validTermCode_iff _).2 hv2]
        rfl
      | true =>
        obtain ⟨N, hdN, heN⟩ := (validTermCode_iff _).1 hv2
        rw [hdN]
        simp only [Bool.true_and, ↓reduceIte, Option.bind_some, Option.map_some,
          Encodable.encode_some]
        change n + 1 = encodeRawHOM ⟨decodeTy n.unpair.1.unpair.1,
          decodeTy n.unpair.1.unpair.2, F, N⟩ + 1
        simp [encodeRawHOM, encodeTy_decodeTy, heF, heN, Nat.pair_unpair]

/-! ### Explicit Type-Checking Machine on Encoded Terms and Types -/

/-- Structural size of a simple type (`base = 1`, `arrow = 1 + left + right`). -/
@[expose] def tySize : STy → ℕ
  | .base _ => 1
  | .arrow σ τ => 1 + tySize σ + tySize τ

@[simp] theorem tySize_base (u : Unit) : tySize (.base u) = 1 := rfl
@[simp] theorem tySize_iota : tySize iota = 1 := rfl
@[simp] theorem tySize_arrow (σ τ : STy) : tySize (σ ⤳ τ) = 1 + tySize σ + tySize τ := rfl

theorem tySize_pos (σ : STy) : 1 ≤ tySize σ := by
  cases σ <;> simp [tySize]; omega

/-- Structural size of a type code. -/
def tySizeCode : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    have _hlt1 : k.unpair.1 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le k)
    have _hlt2 : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
    1 + tySizeCode k.unpair.1 + tySizeCode k.unpair.2

theorem tySizeCode_encodeTy (σ : STy) : tySizeCode (encodeTy σ) = tySize σ := by
  induction σ with
  | base u => cases u; simp [encodeTy, tySizeCode, tySize]
  | arrow σ₁ σ₂ ih₁ ih₂ =>
    rw [encodeTy, tySizeCode, Nat.unpair_pair, ih₁, ih₂, tySize]

theorem primrec_tySizeCode : Primrec tySizeCode := by
  have hrec : Primrec₂ (fun (_ : Unit) n ↦ tySizeCode n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) n ↦ tySizeCode n)
      (g := fun _ xs ↦
        let n := xs.length
        some (if n = 0 then 1
          else 1 + xs.getD (n - 1).unpair.1 0 + xs.getD (n - 1).unpair.2 0)) ?_ ?_
    · have hlen : Primrec (fun p : Unit × List ℕ ↦ p.2.length) :=
        Primrec.list_length.comp .snd
      have hpred : Primrec (fun p : Unit × List ℕ ↦ p.2.length - 1) :=
        Primrec.pred.comp hlen
      refine Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp hlen (.const 0)) (.const 1) ?_)
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (.const 1)
          ((Primrec.list_getD 0).comp .snd (primrec_unpair_left.comp hpred)))
        ((Primrec.list_getD 0).comp .snd (primrec_unpair_right.comp hpred))
    · intro _ n
      have hlen : ((List.range n).map tySizeCode).length = n := by simp
      simp only [hlen]
      cases n with
      | zero => simp [tySizeCode]
      | succ k =>
        have h1 : k.unpair.1 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le k)
        have h2 : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
        simp [tySizeCode, List.getD_eq_getElem?_getD, h1, h2]
  exact hrec.comp (.const ()) .id

/-- Structural size of a term code. -/
def termSizeCode : ℕ → ℕ
  | n =>
    if n.unpair.1 = 0 then 1
    else if n.unpair.1 = 1 then 1
    else if h2 : n.unpair.1 = 2 then
      have _hlt2 : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      1 + termSizeCode n.unpair.2
    else if h3 : n.unpair.1 = 3 then
      have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      have _hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have _hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      1 + termSizeCode n.unpair.2.unpair.1 + termSizeCode n.unpair.2.unpair.2
    else 0

theorem termSizeCode_encodeTerm (M : LTerm) :
    termSizeCode (encodeTerm M) = termSize M := by
  induction M with
  | bvar n => simp [termSizeCode]
  | fvar x => simp [termSizeCode]
  | abs M ih =>
    rw [encodeTerm, termSizeCode]
    simp [ih]; omega
  | app M N ihM ihN =>
    rw [encodeTerm, termSizeCode]
    simp [ihM, ihN]; omega

theorem primrec_termSizeCode : Primrec termSizeCode :=
  primrec_termCode_fold 0 termSizeCode (fun _ ↦ 1) (fun _ ↦ 1) (fun a ↦ 1 + a)
    (fun a b ↦ 1 + a + b) (.const 1) (.const 1) (Primrec.nat_add.comp (.const 1) .id)
    (Primrec.to₂ (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 1) .fst) .snd))
    (fun n ↦ by rw [termSizeCode]; rfl)

/-- Strict upper bound on all free variable identifiers appearing in a term code. -/
def maxFvarCode : ℕ → ℕ
  | n =>
    if n.unpair.1 = 0 then 0
    else if n.unpair.1 = 1 then n.unpair.2 + 1
    else if h2 : n.unpair.1 = 2 then
      have _hlt2 : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      maxFvarCode n.unpair.2
    else if h3 : n.unpair.1 = 3 then
      have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      have _hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have _hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      max (maxFvarCode n.unpair.2.unpair.1) (maxFvarCode n.unpair.2.unpair.2)
    else 0

theorem lt_maxFvarCode_of_mem_fv {M : LTerm} {x : ℕ} (hx : x ∈ M.fv) :
    x < maxFvarCode (encodeTerm M) := by
  induction M with
  | bvar n => simp [fv] at hx
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    subst hx
    simp [encodeTerm, maxFvarCode]
  | abs M ih =>
    rw [encodeTerm, maxFvarCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact ih hx
  | app M N ihM ihN =>
    rw [encodeTerm, maxFvarCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    simp only [fv, Finset.mem_union] at hx
    rcases hx with h | h
    · exact Nat.lt_of_lt_of_le (ihM h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ihN h) (Nat.le_max_right _ _)

theorem primrec_maxFvarCode : Primrec maxFvarCode :=
  primrec_termCode_fold 0 maxFvarCode (fun _ ↦ 0) (fun a ↦ a + 1) id max
    (.const 0) Primrec.succ .id primrec_max_nat (fun n ↦ by rw [maxFvarCode]; rfl)

/-- Open bound variable `k` with `fvar x` directly on term codes. -/
def openFvarCode (k x : ℕ) : ℕ → ℕ
  | n =>
    if n.unpair.1 = 0 then if n.unpair.2 = k then Nat.pair 1 x else n
    else if n.unpair.1 = 1 then n
    else if h2 : n.unpair.1 = 2 then
      have _hlt2 : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      Nat.pair 2 (openFvarCode (k + 1) x n.unpair.2)
    else if h3 : n.unpair.1 = 3 then
      have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
      have _hlt1 : n.unpair.2.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have _hlt2 : n.unpair.2.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      Nat.pair 3 (Nat.pair (openFvarCode k x n.unpair.2.unpair.1)
        (openFvarCode k x n.unpair.2.unpair.2))
    else 0
termination_by n => n

theorem openFvarCode_encodeTerm (k x : ℕ) (M : LTerm) :
    openFvarCode k x (encodeTerm M) = encodeTerm (M⟦k ↝ fvar x⟧) := by
  induction M generalizing k with
  | bvar n =>
    rw [encodeTerm, openFvarCode]
    by_cases h : n = k
    · subst h; simp [openRec_bvar]
    · simp [openRec_bvar, h, eq_comm]
  | fvar y =>
    rw [encodeTerm, openFvarCode]
    simp [openRec_fvar]
  | abs M ih =>
    rw [encodeTerm, openFvarCode]
    simp [ih, openRec_abs]
  | app M N ihM ihN =>
    rw [encodeTerm, openFvarCode]
    simp [ihM, ihN, openRec_app]

theorem primrec_openFvarCode :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ openFvarCode p.1.1 p.1.2 p.2) := by
  let l : ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ) := fun p ↦
    let k := p.1.1; let x := p.1.2; let n := p.2
    let tag := n.unpair.1; let arg := n.unpair.2
    if tag = 2 then [((k + 1, x), arg)]
    else if tag = 3 then [((k, x), arg.unpair.1), ((k, x), arg.unpair.2)]
    else []
  let g : ((ℕ × ℕ) × ℕ) → List ℕ → Option ℕ := fun p ys ↦
    let k := p.1.1; let x := p.1.2; let n := p.2
    let tag := n.unpair.1; let arg := n.unpair.2
    some (if tag = 0 then if arg = k then Nat.pair 1 x else n
      else if tag = 1 then n
      else if tag = 2 then Nat.pair 2 (ys.getD 0 0)
      else if tag = 3 then Nat.pair 3 (Nat.pair (ys.getD 0 0) (ys.getD 1 0))
      else 0)
  have hl : Primrec l := by
    have hk : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) := Primrec.fst.comp .fst
    have hx : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp .fst
    have htag : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.2.unpair.1) := primrec_unpair_left.comp .snd
    have harg : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.2.unpair.2) := primrec_unpair_right.comp .snd
    have h2 : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ [((p.1.1 + 1, p.1.2), p.2.unpair.2)]) :=
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair (Primrec.succ.comp hk) hx) harg) (.const [])
    have h3 : Primrec (fun p : (ℕ × ℕ) × ℕ ↦
        [((p.1.1, p.1.2), p.2.unpair.2.unpair.1), ((p.1.1, p.1.2), p.2.unpair.2.unpair.2)]) :=
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hk hx) (primrec_unpair_left.comp harg))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.pair hk hx) (primrec_unpair_right.comp harg)) (.const []))
    exact Primrec.ite (Primrec.eq.comp htag (.const 2)) h2
      (Primrec.ite (Primrec.eq.comp htag (.const 3)) h3 (.const []))
  have hg : Primrec₂ g := by
    have hk : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp .fst)
    have hx : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp .fst)
    have hn : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.1.2) := Primrec.snd.comp .fst
    have htag : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.1.2.unpair.1) :=
      primrec_unpair_left.comp hn
    have harg : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.1.2.unpair.2) :=
      primrec_unpair_right.comp hn
    have hy0 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.2.getD 0 0) :=
      (Primrec.list_getD 0).comp .snd (.const 0)
    have hy1 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ q.2.getD 1 0) :=
      (Primrec.list_getD 0).comp .snd (.const 1)
    refine Primrec.option_some.comp ?_
    refine Primrec.ite (Primrec.eq.comp htag (.const 0))
      (Primrec.ite (Primrec.eq.comp harg hk)
        (Primrec₂.natPair.comp (.const 1) hx) hn) ?_
    refine Primrec.ite (Primrec.eq.comp htag (.const 1)) hn ?_
    refine Primrec.ite (Primrec.eq.comp htag (.const 2))
      (Primrec₂.natPair.comp (.const 2) hy0) ?_
    exact Primrec.ite (Primrec.eq.comp htag (.const 3))
      (Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp hy0 hy1)) (.const 0)
  refine Primrec.nat_omega_rec' (fun p : (ℕ × ℕ) × ℕ ↦ openFvarCode p.1.1 p.1.2 p.2)
    (m := fun p : (ℕ × ℕ) × ℕ ↦ p.2) (l := l) (g := g)
    Primrec.snd hl hg ?_ ?_
  · intro ⟨⟨k, x⟩, n⟩ p' hp'
    dsimp only [l] at hp'
    by_cases h2 : n.unpair.1 = 2
    · simp only [h2, ↓reduceIte, List.mem_singleton] at hp'
      subst hp'
      exact unpair_snd_lt_of_two_le (by omega)
    · by_cases h3 : n.unpair.1 = 3
      · simp only [h3, Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hp'
        have hlt : n.unpair.2 < n := unpair_snd_lt_of_two_le (by omega)
        rcases hp' with rfl | rfl
        · exact Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hlt
        · exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      · simp [h2, h3] at hp'
  · intro ⟨⟨k, x⟩, n⟩
    rw [openFvarCode]
    dsimp only [g, l]
    congr 1
    by_cases h0 : n.unpair.1 = 0
    · simp [h0]
    · by_cases h1 : n.unpair.1 = 1
      · simp [h1]
      · by_cases h2 : n.unpair.1 = 2
        · simp [h2]
        · by_cases h3 : n.unpair.1 = 3
          · simp [h3]
          · simp [h0, h1, h2, h3]

/-- Context encoding as `List (ℕ × ℕ)` (variable id, type code). -/
abbrev CodeCtx := List (ℕ × ℕ)

/-- Fresh variable id strictly larger than all keys in `Γ` and free variables of `m`. -/
def freshCodeVar (Γ : CodeCtx) (m : ℕ) : ℕ :=
  max (Γ.foldr (fun p acc ↦ max (p.1 + 1) acc) 0) (maxFvarCode m)

theorem primrec_freshCodeVar : Primrec₂ freshCodeVar := by
  have hfold : Primrec (fun Γ : CodeCtx ↦ Γ.foldr (fun p acc ↦ max (p.1 + 1) acc) 0) :=
    Primrec.list_foldr .id (.const 0)
      (Primrec.to₂ (primrec_max_nat.comp
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
        (Primrec.snd.comp .snd)))
  exact primrec_max_nat.comp (hfold.comp .fst) (primrec_maxFvarCode.comp .snd)

theorem lt_freshCodeVar_ctx {Γ : CodeCtx} {m x t : ℕ} (h : (x, t) ∈ Γ) :
    x < freshCodeVar Γ m := by
  have h1 : x < Γ.foldr (fun p acc ↦ max (p.1 + 1) acc) 0 := by
    induction Γ with
    | nil => cases h
    | cons p ps ih =>
      simp only [List.mem_cons] at h
      simp only [List.foldr_cons]
      rcases h with rfl | h
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _)

theorem lt_freshCodeVar_term {Γ : CodeCtx} {M : LTerm} {x : ℕ} (hx : x ∈ M.fv) :
    x < freshCodeVar Γ (encodeTerm M) :=
  Nat.lt_of_lt_of_le (lt_maxFvarCode_of_mem_fv hx) (Nat.le_max_right _ _)

theorem freshCodeVar_eq_of_map_fst {Γ₁ Γ₂ : CodeCtx} (h : Γ₁.map Prod.fst = Γ₂.map Prod.fst)
    (m : ℕ) : freshCodeVar Γ₁ m = freshCodeVar Γ₂ m := by
  unfold freshCodeVar
  congr 1
  induction Γ₁ generalizing Γ₂ with
  | nil =>
    cases Γ₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p₁ ps₁ ih =>
    cases Γ₂ with
    | nil => simp at h
    | cons p₂ ps₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.foldr_cons, h.1, ih h.2]

/-- Worklist item `(Γ, mCode, τCode)` and remaining application-type annotations `ann`. -/
abbrev CheckState := Option (List (CodeCtx × ℕ × ℕ) × List ℕ)

/-- One step of the worklist type-checker consuming application-type annotations. -/
@[expose] def checkStep : CheckState → CheckState
  | none => none
  | some ([], ann) => some ([], ann)
  | some ((Γ, m, τ) :: rest, ann) =>
    let tag := m.unpair.1
    let arg := m.unpair.2
    if tag = 0 then none
    else if tag = 1 then
      if Γ.any (fun p ↦ p.1 == arg && p.2 == τ) then some (rest, ann) else none
    else if tag = 2 then
      if τ = 0 then none
      else
        let σ₁ := (τ - 1).unpair.1
        let σ₂ := (τ - 1).unpair.2
        let x := freshCodeVar Γ arg
        some (((x, σ₁) :: Γ, openFvarCode 0 x arg, σ₂) :: rest, ann)
    else if tag = 3 then
      match ann with
      | [] => none
      | σ :: ann' =>
        some ((Γ, arg.unpair.1, Nat.pair σ τ + 1) :: (Γ, arg.unpair.2, σ) :: rest, ann')
    else none

theorem primrec_checkStep : Primrec checkStep := by
  let hΓ : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦ q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .snd)
  let hm : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦ q.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
  let hτ : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦ q.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
  let hrest : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦ q.2.2) :=
    Primrec.snd.comp .snd
  let hann : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦ q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  let htag := primrec_unpair_left.comp hm
  let harg := primrec_unpair_right.comp hm
  have hcase1 : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦
      if q.2.1.1.any (fun p ↦ p.1 == q.2.1.2.1.unpair.2 && p.2 == q.2.1.2.2) then
        some (q.2.2, q.1.2.2)
      else (none : CheckState)) := by
    have hany : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
        ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦
        q.2.1.1.any (fun p ↦ p.1 == q.2.1.2.1.unpair.2 && p.2 == q.2.1.2.2)) :=
      Primrec.list_any hΓ (Primrec.to₂ (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp .snd) (harg.comp .fst))
        (Primrec.beq.comp (Primrec.snd.comp .snd) (hτ.comp .fst))))
    exact Primrec.ite (Primrec.eq.comp hany (.const true))
      (Primrec.option_some.comp (Primrec.pair hrest hann)) (.const none)
  have hcase2 : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦
      if q.2.1.2.2 = 0 then (none : CheckState)
      else
        let σ₁ := (q.2.1.2.2 - 1).unpair.1
        let σ₂ := (q.2.1.2.2 - 1).unpair.2
        let x := freshCodeVar q.2.1.1 q.2.1.2.1.unpair.2
        some (((x, σ₁) :: q.2.1.1, openFvarCode 0 x q.2.1.2.1.unpair.2, σ₂) :: q.2.2,
          q.1.2.2)) := by
    let hσ₁ := primrec_unpair_left.comp (Primrec.pred.comp hτ)
    let hσ₂ := primrec_unpair_right.comp (Primrec.pred.comp hτ)
    let hx := primrec_freshCodeVar.comp hΓ harg
    let hopen := primrec_openFvarCode.comp (Primrec.pair (Primrec.pair (.const 0) hx) harg)
    let hitem := Primrec.pair (Primrec.list_cons.comp (Primrec.pair hx hσ₁) hΓ)
      (Primrec.pair hopen hσ₂)
    exact Primrec.ite (Primrec.eq.comp hτ (.const 0)) (.const none)
      (Primrec.option_some.comp (Primrec.pair (Primrec.list_cons.comp hitem hrest) hann))
  have hcase3 : Primrec (fun q : (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ)) ↦
      match q.1.2.2 with
      | [] => (none : CheckState)
      | σ :: ann' =>
        some ((q.2.1.1, q.2.1.2.1.unpair.2.unpair.1, Nat.pair σ q.2.1.2.2 + 1) ::
          (q.2.1.1, q.2.1.2.1.unpair.2.unpair.2, σ) :: q.2.2, ann')) := by
    let Q := (CheckState × (List (CodeCtx × ℕ × ℕ) × List ℕ)) ×
      ((CodeCtx × ℕ × ℕ) × List (CodeCtx × ℕ × ℕ))
    let pfst : Primrec (Prod.fst : Q × (ℕ × List ℕ) → Q) := Primrec.fst
    let psnd : Primrec (Prod.snd : Q × (ℕ × List ℕ) → ℕ × List ℕ) := Primrec.snd
    let hΓ' := hΓ.comp pfst
    let harg' := harg.comp pfst
    let hτ' := hτ.comp pfst
    let hrest' := hrest.comp pfst
    let hσ := Primrec.fst.comp psnd
    let hann' := Primrec.snd.comp psnd
    let hitem1 := Primrec.pair hΓ' (Primrec.pair (primrec_unpair_left.comp harg')
      (Primrec.succ.comp (Primrec₂.natPair.comp hσ hτ')))
    let hitem2 := Primrec.pair hΓ' (Primrec.pair (primrec_unpair_right.comp harg') hσ)
    have hcons : Primrec₂ (fun (q : Q) (p : ℕ × List ℕ) ↦
        (some ((q.2.1.1, q.2.1.2.1.unpair.2.unpair.1, Nat.pair p.1 q.2.1.2.2 + 1) ::
          (q.2.1.1, q.2.1.2.1.unpair.2.unpair.2, p.1) :: q.2.2, p.2) : CheckState)) :=
      Primrec.to₂ (Primrec.option_some.comp
        (Primrec.pair (Primrec.list_cons.comp hitem1 (Primrec.list_cons.comp hitem2 hrest')) hann'))
    exact (Primrec.list_casesOn hann (.const (none : CheckState)) hcons).of_eq fun q ↦ by
      cases q.1.2.2 <;> rfl
  have hbody :=
    Primrec.ite (Primrec.eq.comp htag (.const 0)) (.const (none : CheckState))
      (Primrec.ite (Primrec.eq.comp htag (.const 1)) hcase1
        (Primrec.ite (Primrec.eq.comp htag (.const 2)) hcase2
          (Primrec.ite (Primrec.eq.comp htag (.const 3)) hcase3 (.const none))))
  have hsome := Primrec.list_casesOn (Primrec.fst.comp .snd)
    (Primrec.option_some.comp (Primrec.pair (.const []) (Primrec.snd.comp .snd)))
    (Primrec.to₂ hbody)
  have hall := Primrec.option_casesOn (α := CheckState) .id (.const (none : CheckState))
    (Primrec.to₂ hsome)
  exact hall.of_eq fun st ↦ by
    cases st with
    | none => rfl
    | some p =>
      rcases p with ⟨w, ann⟩
      cases w with
      | nil => rfl
      | cons item rest =>
        rcases item with ⟨Γ, m, τ⟩
        rfl

/-- Execute `checkStep` for `termSizeCode m` steps on `(m, τ, ann)`. -/
@[expose] def checkExec (m τ : ℕ) (ann : List ℕ) : Bool :=
  decide ((checkStep^[termSizeCode m] (some ([([], m, τ)], ann))) = some ([], []))

theorem checkExec_eq_decide (m τ : ℕ) (ann : List ℕ) :
    checkExec m τ ann =
      decide ((checkStep^[termSizeCode m] (some ([([], m, τ)], ann))) = some ([], [])) := rfl

theorem checkStep_fvar (Γ : CodeCtx) (x : ℕ) (τ : ℕ) (rest : List (CodeCtx × ℕ × ℕ))
    (ann : List ℕ) :
    checkStep (some ((Γ, encodeTerm (fvar x), τ) :: rest, ann)) =
      if Γ.any (fun p ↦ p.1 == x && p.2 == τ) then some (rest, ann) else none := by
  simp [checkStep]

theorem checkStep_abs (Γ : CodeCtx) (body : LTerm) (σ₁ σ₂ : STy)
    (rest : List (CodeCtx × ℕ × ℕ)) (ann : List ℕ) :
    checkStep (some ((Γ, encodeTerm body.abs, encodeTy (σ₁ ⤳ σ₂)) :: rest, ann)) =
      let x := freshCodeVar Γ (encodeTerm body)
      some (((x, encodeTy σ₁) :: Γ, encodeTerm (body ^ fvar x), encodeTy σ₂) :: rest, ann) := by
  dsimp only [checkStep]
  simp only [encodeTerm_abs, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte,
    encodeTy_arrow, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
    openFvarCode_encodeTerm, open']

theorem checkStep_app (Γ : CodeCtx) (l r : LTerm) (σ τ : STy)
    (rest : List (CodeCtx × ℕ × ℕ)) (ann : List ℕ) :
    checkStep (some ((Γ, encodeTerm (.app l r), encodeTy τ) :: rest, encodeTy σ :: ann)) =
      some ((Γ, encodeTerm l, encodeTy (σ ⤳ τ)) :: (Γ, encodeTerm r, encodeTy σ) :: rest, ann) := by
  dsimp only [checkStep]
  simp only [encodeTerm_app, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte, encodeTy_arrow]

theorem primrec_checkExec :
    Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ checkExec p.1.1 p.1.2 p.2) := by
  have hsteps : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ termSizeCode p.1.1) :=
    primrec_termSizeCode.comp (Primrec.fst.comp .fst)
  have hinit : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦
      (some ([([], p.1.1, p.1.2)], p.2) : CheckState)) :=
    Primrec.option_some.comp
      (Primrec.pair (Primrec.list_cons.comp
        (Primrec.pair (.const []) (Primrec.pair (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)))
        (.const [])) .snd)
  have hiter : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦
      checkStep^[termSizeCode p.1.1] (some ([([], p.1.1, p.1.2)], p.2))) :=
    Primrec.nat_iterate hsteps hinit (primrec_checkStep.comp .snd)
  have hpred : PrimrecPred (fun p : (ℕ × ℕ) × List ℕ ↦
      checkStep^[termSizeCode p.1.1] (some ([([], p.1.1, p.1.2)], p.2)) = some ([], [])) :=
    Primrec.eq.comp hiter (.const (some ([], [])))
  exact @PrimrecPred.decide _ _ _ (fun _ ↦ inferInstance) hpred

/-- Encode a context `Ctx` as a `CodeCtx`. -/
@[expose] def encodeCtx (Γ : Ctx) : CodeCtx :=
  Γ.map fun p ↦ (p.1, encodeTy p.2)

@[simp] theorem encodeCtx_nil : encodeCtx [] = [] := rfl
@[simp] theorem encodeCtx_cons (p : (_ : ℕ) × STy) (Γ : Ctx) :
    encodeCtx (p :: Γ) = (p.1, encodeTy p.2) :: encodeCtx Γ := rfl

theorem encodeCtx_map_fst (Γ : Ctx) :
    (encodeCtx Γ).map Prod.fst = Γ.map (fun p ↦ p.1) := by
  simp [encodeCtx]

theorem mem_encodeCtx_iff {Γ : Ctx} {x : ℕ} {τ : STy} :
    (x, encodeTy τ) ∈ encodeCtx Γ ↔ ⟨x, τ⟩ ∈ Γ := by
  unfold encodeCtx
  constructor
  · intro h
    obtain ⟨⟨y, σ⟩, hmem, heq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hσ⟩
    have hτ : σ = τ := by
      have := congrArg decodeTy hσ
      simpa [decodeTy_encodeTy] using this
    subst hτ; exact hmem
  · intro h
    exact List.mem_map.mpr ⟨⟨x, τ⟩, h, rfl⟩

private lemma checkStep_iter_none (k : ℕ) : checkStep^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem termSize_pos (M : LTerm) : 1 ≤ termSize M := by
  cases M <;> simp

theorem termSize_openRec (k x : ℕ) (M : LTerm) :
    termSize (M⟦k ↝ fvar x⟧) = termSize M := by
  induction M generalizing k with
  | bvar n =>
    by_cases h : k = n
    · subst h; simp [openRec_bvar]
    · simp [openRec_bvar, h]
  | fvar y => simp [openRec_fvar]
  | abs M ih => simp [openRec_abs, ih]
  | app M N ihM ihN => simp [openRec_app, ihM, ihN]

/-- Soundness of the worklist checker: if `termSize M` steps turn `(Γ, M, τ) :: rest` into
`some s`, then `s.1 = rest` and `HasType Γ M τ`. -/
private lemma checkStep_sound (n : ℕ) :
    ∀ (Γ : Ctx) (M : LTerm) (τ : STy) (rest : List (CodeCtx × ℕ × ℕ)) (ann : List ℕ)
      (s : List (CodeCtx × ℕ × ℕ) × List ℕ),
      termSize M ≤ n →
      Γ✓ →
      checkStep^[termSize M] (some ((encodeCtx Γ, encodeTerm M, encodeTy τ) :: rest, ann)) =
        some s →
      s.1 = rest ∧ HasType Γ M τ := by
  induction n with
  | zero =>
    intro Γ M _ _ _ _ hle
    have := termSize_pos M; omega
  | succ n ih =>
    intro Γ M τ rest ann s hle hwf hrun
    cases M with
    | bvar k =>
      simp only [termSize_bvar, Function.iterate_one, checkStep, encodeTerm, Nat.unpair_pair,
        ↓reduceIte, reduceCtorEq] at hrun
    | fvar x =>
      simp only [termSize_fvar, Function.iterate_one, checkStep, encodeTerm, Nat.unpair_pair,
        Nat.reduceEqDiff, ↓reduceIte] at hrun
      cases hany : (encodeCtx Γ).any (fun p ↦ p.1 == x && p.2 == encodeTy τ) with
      | false =>
        rw [hany] at hrun
        simp at hrun
      | true =>
        rw [hany] at hrun
        simp only [↓reduceIte, Option.some.injEq] at hrun
        subst hrun
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
        obtain ⟨⟨y, t⟩, hmem, rfl, rfl⟩ := hany
        exact ⟨rfl, Typing.var hwf (mem_encodeCtx_iff.mp hmem)⟩
    | abs body =>
      simp only [termSize_abs, Function.iterate_succ_apply] at hrun
      dsimp only [checkStep] at hrun
      simp only [encodeTerm, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte] at hrun
      cases τ with
      | base u =>
        cases u
        simp only [encodeTy, ↓reduceIte] at hrun
        rw [checkStep_iter_none] at hrun
        cases hrun
      | arrow σ₁ σ₂ =>
        simp only [encodeTy, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.unpair_pair, openFvarCode_encodeTerm] at hrun
        set x := freshCodeVar (encodeCtx Γ) (encodeTerm body)
        have hxΓ : x ∉ Γ.dom := by
          intro hmem
          simp only [Context.dom, List.mem_toFinset, List.mem_keys] at hmem
          obtain ⟨t, ht⟩ := hmem
          exact Nat.lt_irrefl x (lt_freshCodeVar_ctx (mem_encodeCtx_iff.mpr ht))
        have hxM : x ∉ body.fv := fun hmem ↦
          Nat.lt_irrefl x (lt_freshCodeVar_term (Γ := encodeCtx Γ) hmem)
        have hwf' : (⟨x, σ₁⟩ :: Γ)✓ :=
          List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hxΓ, hwf⟩
        have hsz : termSize (body ^ fvar x) = termSize body := termSize_openRec 0 x body
        have hbody := ih (⟨x, σ₁⟩ :: Γ) (body ^ fvar x) σ₂ rest ann s
          (by simp only [termSize_abs] at hle; omega) hwf'
          (by rw [hsz]; simpa only [encodeCtx, List.map_cons, open'] using hrun)
        exact ⟨hbody.1, HasType.abs_of_fresh (x := x)
          (by simp only [Finset.mem_union, not_or]; exact ⟨hxΓ, hxM⟩) hbody.2⟩
    | app l r =>
      have hsz : termSize (.app l r) = termSize r + termSize l + 1 := by
        simp only [termSize_app]; omega
      rw [hsz, Function.iterate_succ_apply] at hrun
      dsimp only [checkStep] at hrun
      simp only [encodeTerm, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte] at hrun
      cases ann with
      | nil =>
        rw [checkStep_iter_none] at hrun
        cases hrun
      | cons σCode ann₁ =>
        dsimp only at hrun
        rw [Function.iterate_add_apply] at hrun
        set σ := decodeTy σCode
        have hσCode : encodeTy σ = σCode := encodeTy_decodeTy σCode
        have hpair : Nat.pair σCode (encodeTy τ) + 1 = encodeTy (σ ⤳ τ) := by
          simp [encodeTy, hσCode]
        rw [hpair, ← hσCode] at hrun
        cases hmid : checkStep^[termSize l]
            (some ((encodeCtx Γ, encodeTerm l, encodeTy (σ ⤳ τ)) ::
              (encodeCtx Γ, encodeTerm r, encodeTy σ) :: rest, ann₁)) with
        | none =>
          rw [hmid, checkStep_iter_none] at hrun
          cases hrun
        | some s₁ =>
          have hl := ih Γ l (σ ⤳ τ) ((encodeCtx Γ, encodeTerm r, encodeTy σ) :: rest)
            ann₁ s₁ (by simp only [termSize_app] at hle; have := termSize_pos r; omega) hwf hmid
          rw [hmid] at hrun
          rcases s₁ with ⟨w₁, ann₂⟩
          rcases hl with ⟨rfl, hl⟩
          have hr := ih Γ r σ rest ann₂ s
            (by simp only [termSize_app] at hle; have := termSize_pos l; omega) hwf hrun
          exact ⟨hr.1, Typing.app hl hr.2⟩

/-- Soundness of `checkExec`: acceptance implies closed typing `∅ ⊢ M : τ`. -/
theorem hasType_of_checkExec {M : LTerm} {τ : STy} {ann : List ℕ}
    (h : checkExec (encodeTerm M) (encodeTy τ) ann = true) :
    HasType [] M τ := by
  unfold checkExec at h
  rw [decide_eq_true_eq, termSizeCode_encodeTerm] at h
  exact (checkStep_sound (termSize M) [] M τ [] ann ([], []) le_rfl List.nodupKeys_nil h).2

/-! ### Primitive Recursion Combinators for `encodeTy` and `encodeTerm` -/

/-- `encodeTy` combinator for `arrN`. -/
theorem encodeTy_arrN (n : ℕ) (σ τ : STy) :
    encodeTy (arrN n σ τ) = n.rec (encodeTy τ) (fun _ ih ↦ Nat.pair (encodeTy σ) ih + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- `Primrec` combinator for `encodeTy (arrN n σ τ)`. -/
theorem primrec_encodeTy_arrN {α : Type*} [Primcodable α]
    {fn : α → ℕ} {fσ fτ : α → STy}
    (hn : Primrec fn) (hσ : Primrec fun a ↦ encodeTy (fσ a))
    (hτ : Primrec fun a ↦ encodeTy (fτ a)) :
    Primrec fun a ↦ encodeTy (arrN (fn a) (fσ a) (fτ a)) := by
  have hrec := Primrec.nat_rec' hn hτ
    (Primrec.to₂ (Primrec.succ.comp (Primrec₂.natPair.comp (hσ.comp .fst)
      (Primrec.snd.comp .snd))))
  exact hrec.of_eq fun a ↦ (encodeTy_arrN (fn a) (fσ a) (fτ a)).symm

/-- `encodeTerm` combinator for `absN`. -/
theorem encodeTerm_absN (n : ℕ) (M : LTerm) :
    encodeTerm (absN n M) = n.rec (encodeTerm M) (fun _ ih ↦ Nat.pair 2 ih) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- `Primrec` combinator for `encodeTerm (absN n M)`. -/
theorem primrec_encodeTerm_absN {α : Type*} [Primcodable α]
    {fn : α → ℕ} {fM : α → LTerm}
    (hn : Primrec fn) (hM : Primrec fun a ↦ encodeTerm (fM a)) :
    Primrec fun a ↦ encodeTerm (absN (fn a) (fM a)) := by
  have hrec := Primrec.nat_rec' hn hM
    (Primrec.to₂ (Primrec₂.natPair.comp (.const 2) (Primrec.snd.comp .snd)))
  exact hrec.of_eq fun a ↦ (encodeTerm_absN (fn a) (fM a)).symm

/-- `encodeTerm` combinator for `multiApp`. -/
theorem encodeTerm_multiApp (M : LTerm) (Ns : List LTerm) :
    encodeTerm (multiApp M Ns) =
      Ns.foldl (fun acc N ↦ Nat.pair 3 (Nat.pair acc (encodeTerm N))) (encodeTerm M) := by
  induction Ns generalizing M with
  | nil => rfl
  | cons N Ns ih => simp [multiApp, List.foldl_cons, ih, encodeTerm]

/-- `Primrec` combinator for `encodeTerm (multiApp M Ns)`. -/
theorem primrec_encodeTerm_multiApp {α : Type*} [Primcodable α]
    {fM : α → LTerm} {fNs : α → List LTerm}
    (hM : Primrec fun a ↦ encodeTerm (fM a))
    (hNs : Primrec fun a ↦ (fNs a).map encodeTerm) :
    Primrec fun a ↦ encodeTerm (multiApp (fM a) (fNs a)) := by
  have hfold := Primrec.list_foldl hNs hM
    (Primrec.to₂ (Primrec₂.natPair.comp (.const 3)
      (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))))
  exact hfold.of_eq fun a ↦ by
    rw [encodeTerm_multiApp, List.foldl_map]

end Papers.arxiv_2602_02091
