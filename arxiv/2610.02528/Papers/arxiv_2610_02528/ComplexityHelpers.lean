module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.Complexity
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Combinators and Bit-List Helpers

Shared polynomial-time combinators, little-endian bit-list arithmetic (`natOfBits`,
`stripTrailingFalse`, `bitPrefix`, `computableInPolyTime_addBits`), and segmented binary-list
indexing (`extractBitsAt`, `computableInPolyTime_length_bin`, `computableInPolyTime_extractBitsAt`,
`computableInPolyTime_allPos`) supporting `ComplexityPolyTime` and `ComplexityNPComplete` for
`arXiv:2610.02528v1`, under standard Lean axioms.

## Main declarations

- `pfst`, `psnd`, `pconst`, `padd`, `psub`, `pmul`, `pdiv`, `pmod`, `peq`, `ple`, `plt`, `pgetD`,
  `pheadD`, `ptail`, `prev`, `pcons`, `papp`, `pxor`, `reencode_target`, `reencode_in`,
  `reencode_intList`, `reencode_intList_nat`: polynomial-time combinators.
- `natOfBits`, `stripTrailingFalse`, `bitPrefix`, `computableInPolyTime_addBits`: bit-list
  decoding, normalization, and polynomial-time addition.
- `extractBitsAt`, `computableInPolyTime_length_bin`, `computableInPolyTime_extractBitsAt`,
  `computableInPolyTime_allPos`: length, bit-block extraction, and positivity checks on
  `encodeBinaryNatList`.

## Source correspondence

- Infrastructure supporting `iclr2027_conference.tex` in `ComplexityPolyTime` and
  `ComplexityNPComplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Computability

section PolyTimeCombinators

/-- Polynomial-time first projection on product encodings. -/
lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

/-- Polynomial-time second projection on product encodings. -/
lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-- Polynomial-time constant function. -/
lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-- Polynomial-time sum of two unary-encoded natural-valued functions. -/
lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

/-- Polynomial-time truncated difference of two unary-encoded natural-valued functions. -/
lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

/-- Polynomial-time product of two unary-encoded natural-valued functions. -/
lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

/-- Polynomial-time quotient of two unary-encoded natural-valued functions. -/
lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

/-- Polynomial-time remainder of two unary-encoded natural-valued functions. -/
lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

/-- Polynomial-time equality test on two unary-encoded natural-valued functions. -/
lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-- Polynomial-time `≤` comparison on two unary-encoded natural-valued functions. -/
lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

/-- Polynomial-time `<` comparison on two unary-encoded natural-valued functions. -/
lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

/-- Polynomial-time indexed lookup in a Boolean list with default `false`. -/
lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- Polynomial-time head extraction on a Boolean list with default `false`. -/
lemma pheadD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

/-- Polynomial-time tail of a Boolean list. -/
lemma ptail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail

/-- Polynomial-time reversal of a Boolean list. -/
lemma prev {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).reverse) :=
  hf.comp computableInPolyTime_list_reverse

/-- Polynomial-time cons onto a Boolean list. -/
lemma pcons {α αΓ : Type} {ea : α → List αΓ} {hb : α → Bool} {hl : α → List Bool}
    (h1 : ComputableInPolyTime ea encodeBool hb) (h2 : ComputableInPolyTime ea id hl) :
    ComputableInPolyTime ea id (fun x ↦ hb x :: hl x) :=
  (h1.prodMk h2).comp computableInPolyTime_list_cons

/-- Polynomial-time concatenation of two Boolean lists. -/
lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-- Polynomial-time Boolean exclusive-or. -/
lemma pxor {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x ^^ g x) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

/-- Transfer `ComputableInPolyTime` to a target encoding agreeing pointwise with an `id` map. -/
lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

/-- Transfer `ComputableInPolyTime` between pointwise-equal input encodings. -/
lemma reencode_in {α β αΓ βΓ : Type} {ea ea' : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea' eb f) (heq : ∀ x, ea x = ea' x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by rw [heq a]; exact M.outputsFun a }⟩

/-- Transfer `ComputableInPolyTime` from `encodeBinaryNatList` to `encodeIntList` via zig-zag. -/
lemma reencode_intList {β βΓ : Type} {eb : β → List βΓ} {f : List ℕ → β}
    {g : List ℤ → β} (h : ComputableInPolyTime encodeBinaryNatList eb f)
    (heq : ∀ zs, g zs = f (zs.map encodeZigZagInt)) :
    ComputableInPolyTime encodeIntList eb g := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun zs ↦ by rw [encodeIntList_def, heq zs]; exact M.outputsFun _ }⟩

/-- Transfer `ComputableInPolyTime` from `List ℕ × ℕ` to `List ℤ × ℕ` via zig-zag. -/
lemma reencode_intList_nat {β βΓ : Type} {eb : β → List βΓ}
    {f : List ℕ × ℕ → β} {g : List ℤ × ℕ → β}
    (h : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) eb f)
    (heq : ∀ zs k, g (zs, k) = f (zs.map encodeZigZagInt, k)) :
    ComputableInPolyTime (encodeProdList encodeIntList unaryUnit) eb g := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun ⟨zs, k⟩ ↦ by
      have h1 : encodeProdList encodeIntList unaryUnit (zs, k) =
          encodeProdList encodeBinaryNatList unaryUnit (zs.map encodeZigZagInt, k) := by
        simp [encodeProdList_apply, encodeIntList_def]
      rw [h1, heq zs k]
      exact M.outputsFun (zs.map encodeZigZagInt, k) }⟩

end PolyTimeCombinators

section BitListArith

/-- Decode a little-endian Boolean bit list into a natural number. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Definitional unfolding of `natOfBits`. -/
lemma natOfBits_def (bs : List Bool) :
    natOfBits bs =
      match bs with | [] => 0 | b :: bs' => (if b then 1 else 0) + 2 * natOfBits bs' := by
  cases bs <;> rfl

/-- `natOfBits` of the empty bit list is `0`. -/
@[simp]
lemma natOfBits_zero : natOfBits [] = 0 := by rfl

/-- `natOfBits` on a cons `b :: bs`. -/
@[simp]
lemma natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = (if b then 1 else 0) + 2 * natOfBits bs := by rfl

/-- Little-endian decoding of a concatenation `L₁ ++ L₂`. -/
lemma natOfBits_append (L₁ L₂ : List Bool) :
    natOfBits (L₁ ++ L₂) = natOfBits L₁ + 2 ^ L₁.length * natOfBits L₂ := by
  induction L₁ with
  | nil => simp [natOfBits_zero]
  | cons b bs ih =>
    simp only [List.cons_append, natOfBits_cons, List.length_cons, pow_succ', ih]
    ring

/-- Any `bs : List Bool` decodes to a natural number strictly below `2 ^ bs.length`. -/
lemma natOfBits_lt_two_pow : ∀ (bs : List Bool), natOfBits bs < 2 ^ bs.length
  | [] => by simp [natOfBits_zero]
  | b :: bs => by
    rw [natOfBits_cons, List.length_cons, pow_succ']
    have ih := natOfBits_lt_two_pow bs
    cases b <;> simp <;> omega

/-- Cons expansion of `encodeBinaryNat n` for nonzero `n`. -/
lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]
    rfl

/-- Nonzero natural numbers have non-empty binary encodings. -/
lemma encodeBinaryNat_ne_nil (n : ℕ) (hn : n ≠ 0) : encodeBinaryNat n ≠ [] := by
  rw [encodeBinaryNat_eq_cons n hn]
  exact List.cons_ne_nil _ _

/-- `natOfBits` is left-inverse to `encodeBinaryNat`. -/
lemma natOfBits_encodeBinaryNat (n : ℕ) : natOfBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [encodeBinaryNat_zero]; rfl
    · rw [encodeBinaryNat_eq_cons n hn, natOfBits_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      cases hn2 : decide (n % 2 = 1)
      · have : n % 2 = 0 := by simp only [decide_eq_false_iff_not] at hn2; omega
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
      · have : n % 2 = 1 := by simpa using hn2
        simp only [↓reduceIte]; omega

/-- Upper bound `n < 2 ^ (encodeBinaryNat n).length`. -/
lemma lt_two_pow_encodeBinaryNat (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  simpa [natOfBits_encodeBinaryNat] using natOfBits_lt_two_pow (encodeBinaryNat n)

/-- Bit-length bound `(encodeBinaryNat n).length ≤ k` whenever `n < 2 ^ k`. -/
lemma encodeBinaryNat_length_le_of_lt :
    ∀ {k n : ℕ}, n < 2 ^ k → (encodeBinaryNat n).length ≤ k
  | 0, n, h => by
    simp only [pow_zero] at h
    obtain rfl : n = 0 := by omega
    rw [encodeBinaryNat_zero]; simp
  | k + 1, 0, _ => by rw [encodeBinaryNat_zero]; simp
  | k + 1, n + 1, h => by
    rw [encodeBinaryNat_eq_cons (n + 1) (Nat.succ_ne_zero n), List.length_cons]
    exact Nat.succ_le_succ (encodeBinaryNat_length_le_of_lt (by rw [pow_succ'] at h; omega))

/-- Appending a single high `true` bit adds `2 ^ L.length` to `natOfBits L`. -/
lemma encodeBinaryNat_natOfBits_add_pow :
    ∀ (L : List Bool), encodeBinaryNat (natOfBits L + 2 ^ L.length) = L ++ [true]
  | [] => by
    simp only [natOfBits_zero, List.length_nil, pow_zero, zero_add, List.nil_append]
    rw [encodeBinaryNat_def, Nat.one_bits]
  | b :: bs => by
    let m := natOfBits bs + 2 ^ bs.length
    have hm : 0 < m := by simp only [m]; positivity
    rw [natOfBits_cons, List.length_cons, pow_succ',
      show (if b then 1 else 0) + 2 * natOfBits bs + 2 * 2 ^ bs.length =
        (if b then 1 else 0) + 2 * m by dsimp only [m]; omega,
      encodeBinaryNat_eq_cons _ (by omega)]
    have ih := encodeBinaryNat_natOfBits_add_pow bs
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mul_mod_right, zero_ne_one,
        decide_false, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [ih]; rfl
    · simp only [↓reduceIte, show (1 + 2 * m) % 2 = 1 by omega, decide_true,
        show (1 + 2 * m) / 2 = m by omega]
      rw [ih]; rfl

/-- Strip trailing `false` bits from a little-endian bit list. -/
def stripTrailingFalse (L : List Bool) : List Bool :=
  (L.reverse.dropWhile (!·)).reverse

/-- Definitional unfolding of `stripTrailingFalse`. -/
lemma stripTrailingFalse_def (L : List Bool) :
    stripTrailingFalse L = (L.reverse.dropWhile (!·)).reverse := by rfl

/-- Stripping trailing `false` bits yields the canonical `encodeBinaryNat` representation. -/
lemma stripTrailingFalse_eq_encodeBinaryNat (L : List Bool) :
    stripTrailingFalse L = encodeBinaryNat (natOfBits L) := by
  induction L using List.reverseRecOn with
  | nil => rw [natOfBits_zero, encodeBinaryNat_zero]; rfl
  | append_singleton xs b ih =>
    rw [natOfBits_append]
    cases b
    · simp only [stripTrailingFalse, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.dropWhile_cons, Bool.not_false,
        ↓reduceIte] at ih ⊢
      simpa [natOfBits] using ih
    · simp only [stripTrailingFalse, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.dropWhile_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]
      rw [show natOfBits [true] = 1 by simp, mul_one, encodeBinaryNat_natOfBits_add_pow]

private def drop1Bool (s : List Bool) : List Bool :=
  if s.headD true then s else s.tail

private lemma drop1Bool_iterate_length_le (R : List Bool) (k : ℕ) :
    (drop1Bool^[k] R).length ≤ R.length := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (drop1Bool R)).trans ?_
    cases R with
    | nil => simp [drop1Bool]
    | cons b bs => cases b <;> simp [drop1Bool]

private lemma drop1Bool_iterate_eq_dropWhile (R : List Bool) :
    ∀ k, R.length ≤ k → drop1Bool^[k] R = R.dropWhile (!·) := by
  induction R with
  | nil =>
    intro k _
    have hnil : ∀ m, drop1Bool^[m] [] = [] := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply, show drop1Bool [] = [] from rfl]; exact ihm
    exact hnil k
  | cons b bs ih =>
    intro k hk
    cases b
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      rw [Function.iterate_succ_apply, show drop1Bool (false :: bs) = bs from rfl,
        ih k' (by simp only [List.length_cons] at hk; omega)]
      simp
    · have htrue : ∀ m, drop1Bool^[m] (true :: bs) = true :: bs := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply, show drop1Bool (true :: bs) = true :: bs from rfl]
          exact ihm
      exact (htrue k).trans (by simp)

/-- Stripping trailing `false` bits is computable in polynomial time. -/
lemma computableInPolyTime_stripTrailingFalse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      stripTrailingFalse := by
  let eid := (id : List Bool → List Bool)
  have hheadT : ComputableInPolyTime eid encodeBool (fun L ↦ L.headD true) :=
    ((computableInPolyTime_map Bool.not).comp computableInPolyTime_list_headD).not.of_eq
      fun L ↦ by cases L <;> simp
  have hdrop1 : ComputableInPolyTime eid eid drop1Bool :=
    ComputableInPolyTime.ite hheadT (computableInPolyTime_id eid) computableInPolyTime_list_tail
  let step : (List Bool × ℕ) × List Bool → List Bool := drop1Bool ∘ Prod.snd
  have hinv : ∀ R k, iterUnary step id R k = drop1Bool^[k] R := fun R k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']; rfl
  have hdropWhile : ComputableInPolyTime eid eid (List.dropWhile (!·)) :=
    ((computableInPolyTime_length eid).iterate_unary (computableInPolyTime_id eid)
      (psnd.comp hdrop1) Polynomial.X fun R j _ ↦ by
        rw [hinv R j]; simpa [eid] using drop1Bool_iterate_length_le R j).of_eq fun R ↦ by
      dsimp only [eid, id_eq]
      rw [hinv R R.length, drop1Bool_iterate_eq_dropWhile R R.length le_rfl]
  exact ((computableInPolyTime_list_reverse.comp hdropWhile).comp
    computableInPolyTime_list_reverse).of_eq fun _ ↦ rfl

/-- Zero-padded `k`-bit little-endian prefix of a Boolean list. -/
def bitPrefix (L : List Bool) (k : ℕ) : List Bool :=
  (List.range k).map fun j ↦ L.getD j false

/-- Definitional unfolding of `bitPrefix`. -/
lemma bitPrefix_def (L : List Bool) (k : ℕ) :
    bitPrefix L k = (List.range k).map fun j ↦ L.getD j false := by rfl

/-- One-step recurrence for `natOfBits (bitPrefix L (k + 1))`. -/
lemma natOfBits_bitPrefix_succ (L : List Bool) (k : ℕ) :
    natOfBits (bitPrefix L (k + 1)) =
      natOfBits (bitPrefix L k) + if L.getD k false then 2 ^ k else 0 := by
  rw [bitPrefix, List.range_succ, List.map_append, List.map_singleton, natOfBits_append,
    List.length_map, List.length_range]
  cases L.getD k false <;> simp [natOfBits_cons, bitPrefix]

/-- `bitPrefix L k` decodes to `natOfBits L` whenever `L.length ≤ k`. -/
lemma natOfBits_bitPrefix_of_length_le (L : List Bool) (k : ℕ) (hk : L.length ≤ k) :
    natOfBits (bitPrefix L k) = natOfBits L := by
  have h : bitPrefix L k = L ++ List.replicate (k - L.length) false := by
    refine List.ext_getElem (by simp [bitPrefix, hk]) fun j hj _ ↦ ?_
    simp only [bitPrefix, List.length_map, List.length_range] at hj
    simp only [bitPrefix, List.getElem_map, List.getElem_range]
    by_cases hjl : j < L.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl,
        List.getElem_append_left hjl]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getElem_append_right (by omega)]
      simp
  have hrep : ∀ m, natOfBits (List.replicate m false) = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, natOfBits_cons, ih]
  rw [h, natOfBits_append, hrep, mul_zero, add_zero]

/-- Little-endian binary addition of two bit lists is computable in polynomial time. -/
lemma computableInPolyTime_addBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦ encodeBinaryNat (natOfBits p.1 + natOfBits p.2)) := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList eid eid
  let encQ := encodeProdList enc unaryUnit
  let encS := encodeProdList encQ eid
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let ba := q.1.1.1.getD q.1.2 false
    let bb := q.1.1.2.getD q.1.2 false
    let c := q.2.headD false
    ((ba && bb) || ((ba || bb) && c)) :: (ba ^^ bb ^^ c) :: q.2.tail
  have hba : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD
      (((pfst (ea := encQ) (eb := eid)).comp (pfst (ea := enc) (eb := unaryUnit))).comp
        (pfst (ea := eid) (eb := eid)))
      ((pfst (ea := encQ) (eb := eid)).comp (psnd (ea := enc) (eb := unaryUnit)))
  have hbb : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD
      (((pfst (ea := encQ) (eb := eid)).comp (pfst (ea := enc) (eb := unaryUnit))).comp
        (psnd (ea := eid) (eb := eid)))
      ((pfst (ea := encQ) (eb := eid)).comp (psnd (ea := enc) (eb := unaryUnit)))
  have hhead : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.headD false) := pheadD psnd
  have hstep : ComputableInPolyTime encS eid step :=
    (pcons ((hba.and hbb).or ((hba.or hbb).and hhead))
      (pcons (pxor (pxor hba hbb) hhead) (ptail psnd))).of_eq fun _ ↦ rfl
  let bound : List Bool × List Bool → ℕ := fun p ↦ p.1.length + p.2.length + 1
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    ((computableInPolyTime_length enc).comp computableInPolyTime_succ_unary).of_eq fun p ↦ by
      dsimp only [Function.comp_apply, bound]; rw [length_encodeProdList]; rfl
  have hinv : ∀ as bs k, (iterUnary step (fun _ ↦ [false]) (as, bs) k).length = k + 1 ∧
      natOfBits (iterUnary step (fun _ ↦ [false]) (as, bs) k).tail.reverse +
        (if (iterUnary step (fun _ ↦ [false]) (as, bs) k).headD false then 2 ^ k else 0) =
      natOfBits (bitPrefix as k) + natOfBits (bitPrefix bs k) := by
    intro as bs k
    induction k with
    | zero => simp [bitPrefix, natOfBits_zero]
    | succ k ih =>
      obtain ⟨hlen, hsum⟩ := ih
      rw [iterUnary_succ]; dsimp only [step]
      set s := iterUnary step (fun _ ↦ [false]) (as, bs) k
      set ba := as.getD k false; set bb := bs.getD k false; set c := s.headD false
      have htl : s.tail.length = k := by simp [hlen]
      have hbit : (if ba ^^ bb ^^ c then 1 else 0) +
          2 * (if (ba && bb) || ((ba || bb) && c) then 1 else 0) =
          (if ba then 1 else 0) + (if bb then 1 else 0) + (if c then 1 else 0) := by
        cases ba <;> cases bb <;> cases c <;> rfl
      refine ⟨by simp [htl], ?_⟩
      simp only [List.tail_cons, List.headD_cons, List.reverse_cons, natOfBits_append,
        List.length_reverse, htl, natOfBits_cons, natOfBits_zero, mul_zero, add_zero, pow_succ']
      rw [natOfBits_bitPrefix_succ, natOfBits_bitPrefix_succ]
      have hmul := congrArg (· * 2 ^ k) hbit
      have hpow1 : ∀ x : Bool, (if x then 1 else 0) * 2 ^ k = if x then 2 ^ k else 0 :=
        fun x ↦ by cases x <;> simp
      have hpow2 : ∀ x : Bool, 2 ^ k * (if x then 1 else 0) = if x then 2 ^ k else 0 :=
        fun x ↦ by cases x <;> simp
      have hpow3 : ∀ x : Bool, (if x then 2 * 2 ^ k else 0) = 2 * (if x then 2 ^ k else 0) :=
        fun x ↦ by cases x <;> simp
      simp only [add_mul, mul_assoc, hpow1] at hmul; simp only [hpow2, hpow3]; linarith
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 2)
    fun p j hj ↦ by
      rw [(hinv p.1 p.2 j).1]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        enc, length_encodeProdList]
      dsimp only [eid, id_eq, bound] at hj ⊢
      omega
  refine ((prev (ptail hiter)).comp computableInPolyTime_stripTrailingFalse).of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply]; rw [stripTrailingFalse_eq_encodeBinaryNat]; congr 1
  set N := bound p; have hsum := (hinv p.1 p.2 N).2
  rw [natOfBits_bitPrefix_of_length_le p.1 N (by dsimp only [N, bound]; omega),
    natOfBits_bitPrefix_of_length_le p.2 N (by dsimp only [N, bound]; omega)] at hsum
  have ha_lt := (natOfBits_lt_two_pow p.1).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ p.2.length))
  have hb_lt := (natOfBits_lt_two_pow p.2).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left p.2.length p.1.length))
  have hc0 : (iterUnary step (fun _ ↦ [false]) p N).headD false = false := by
    by_contra hc1
    have hcT : (iterUnary step (fun _ ↦ [false]) p N).headD false = true := by
      cases h : (iterUnary step (fun _ ↦ [false]) p N).headD false <;> simp_all
    simp only [hcT, ↓reduceIte] at hsum
    have hpow : 2 ^ N = 2 * 2 ^ (p.1.length + p.2.length) := by
      dsimp only [N, bound]; rw [pow_succ']
    omega
  rw [hc0] at hsum; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum; exact hsum

/-- Cons decomposition of `List.range (n + 1)`. -/
lemma list_range_succ_eq (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2)
        = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := rfl
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- Append decomposition of `List.range (a + b)`. -/
lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-- Parity and cons half-length formulas for `encodeBinaryNatList`. -/
lemma enc_len_props (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => rw [encodeBinaryNatList_nil]; rfl
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

/-- Bit-level indexing lemma for `encodeBinaryNatList (d :: ds)`. -/
lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using
            (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have hr1 :=
    (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 :=
    (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

/-- Bound on `ds.sum` by `2 ^ ((encodeBinaryNatList ds).length / 2)`. -/
lemma sum_lt_two_pow_half_length (ds : List ℕ) :
    ds.sum < 2 ^ ((encodeBinaryNatList ds).length / 2) := by
  induction ds with
  | nil => simp [encodeBinaryNatList_nil]
  | cons d ds ih =>
    rw [(enc_len_props ds).2 d, List.sum_cons]
    have hd := lt_two_pow_encodeBinaryNat d
    set m := (encodeBinaryNat d).length
    set B := (encodeBinaryNatList ds).length / 2
    have h1 : 2 ^ m ≤ 2 ^ (max m B) := Nat.pow_le_pow_right (by decide) (le_max_left m B)
    have h2 : 2 ^ B ≤ 2 ^ (max m B) := Nat.pow_le_pow_right (by decide) (le_max_right m B)
    have h3 : 2 ^ (max m B + 1) ≤ 2 ^ (m + 1 + B) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at h3
    omega

/-- Extract the `i`-th bit-block from a delimited `encodeBinaryNatList`-style bit stream. -/
def extractBitsAt (L : List Bool) (i : ℕ) : List Bool :=
  let B := L.length / 2
  (List.range B).flatMap fun p ↦
    let segIdx := ((List.range p).filter fun r ↦ !L.getD (2 * r) false).length
    if decide (segIdx = i) && L.getD (2 * p) false then [L.getD (2 * p + 1) false] else []

/-- Definitional unfolding of `extractBitsAt`. -/
lemma extractBitsAt_def (L : List Bool) (i : ℕ) :
    extractBitsAt L i =
      let B := L.length / 2
      (List.range B).flatMap fun p ↦
        let segIdx := ((List.range p).filter fun r ↦ !L.getD (2 * r) false).length
        if decide (segIdx = i) && L.getD (2 * p) false then [L.getD (2 * p + 1) false]
        else [] := by rfl

/-- `extractBitsAt` recovers the `i`-th element's binary encoding from `encodeBinaryNatList`. -/
lemma extractBitsAt_encodeBinaryNatList : ∀ (ds : List ℕ) (i : ℕ),
    extractBitsAt (encodeBinaryNatList ds) i = encodeBinaryNat (ds.getD i 0)
  | [], _ => by simp [extractBitsAt, encodeBinaryNatList_nil, encodeBinaryNat_zero]
  | d :: ds, i => by
    let m := (encodeBinaryNat d).length
    let B := (encodeBinaryNatList ds).length / 2
    have hlen : (encodeBinaryNatList (d :: ds)).length / 2 = m + 1 + B :=
      (enc_len_props ds).2 d
    have hget := getD_enc_cons d ds
    have hcnt_pre : ∀ p ≤ m, ((List.range p).filter fun r ↦
        !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = 0 := by
      intro p hp
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr
      have hr' := List.mem_range.mp hr
      rw [((hget r).1 (by omega)).1]
      simp
    have hcnt_post : ∀ q, ((List.range (m + 1 + q)).filter fun r ↦
        !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length =
        ((List.range q).filter fun r ↦
          !(encodeBinaryNatList ds).getD (2 * r) false).length + 1 := by
      intro q
      rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append, hcnt_pre m le_rfl, zero_add]
      have hmid_cnt : ([m].filter fun r ↦
          !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = 1 := by
        dsimp only [m]
        simp only [List.filter_cons, List.filter_nil, (hget 0).2.1, Bool.not_false, ↓reduceIte,
          List.length_singleton]
      have htail_cnt : (((List.range q).map (m + 1 + ·)).filter fun r ↦
          !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length =
          ((List.range q).filter fun r ↦
            !(encodeBinaryNatList ds).getD (2 * r) false).length := by
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun r _ ↦ ?_
        dsimp only [Function.comp_def]
        rw [(hget r).2.2.1]
      rw [hmid_cnt, htail_cnt, add_comm 1]
    dsimp only [extractBitsAt]
    rw [hlen, list_range_add (m + 1), List.range_succ, List.flatMap_append, List.flatMap_append]
    have hmid : ([m].flatMap fun p ↦
        if decide (((List.range p).filter fun r ↦
            !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = i) &&
          (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
          [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) = [] := by
      dsimp only [m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, (hget 0).2.1,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have h1 : ((List.range m).flatMap fun p ↦
          if decide (((List.range p).filter fun r ↦
              !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = 0) &&
            (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
            [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) =
          encodeBinaryNat d := by
        have hrb : encodeBinaryNat d =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have h2 : ((List.range m).flatMap fun p ↦ [(encodeBinaryNat d).getD p false]) =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false := by
          clear hrb
          induction (List.range m) with
          | nil => rfl
          | cons a l ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
        have h3 : ((List.range m).flatMap fun p ↦
            if decide (((List.range p).filter fun r ↦
                !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = 0) &&
              (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
              [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) =
            (List.range m).flatMap fun p ↦ [(encodeBinaryNat d).getD p false] := by
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpm := List.mem_range.mp hp
          rw [hcnt_pre p (by omega), ((hget p).1 hpm).1, ((hget p).1 hpm).2]
          rfl
        exact h3.trans (h2.trans hrb.symm)
      have h2 : (((List.range B).map (m + 1 + ·)).flatMap fun p ↦
          if decide (((List.range p).filter fun r ↦
              !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = 0) &&
            (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
            [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _
        rw [hcnt_post q]
        simp
      rw [h1, h2, List.append_nil]
      rfl
    | succ i' =>
      have h1 : ((List.range m).flatMap fun p ↦
          if decide (((List.range p).filter fun r ↦
              !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = i' + 1) &&
            (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
            [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [hcnt_pre p (by have := List.mem_range.mp hp; omega)]
        simp
      have h2 : (((List.range B).map (m + 1 + ·)).flatMap fun p ↦
          if decide (((List.range p).filter fun r ↦
              !(encodeBinaryNatList (d :: ds)).getD (2 * r) false).length = i' + 1) &&
            (encodeBinaryNatList (d :: ds)).getD (2 * p) false then
            [(encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false] else []) =
          extractBitsAt (encodeBinaryNatList ds) i' := by
        rw [List.flatMap_map]
        dsimp only [extractBitsAt]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hcnt_post q, (hget q).2.2.1, (hget q).2.2.2]
        have heq : decide (((List.range q).filter fun r ↦
            !(encodeBinaryNatList ds).getD (2 * r) false).length + 1 = i' + 1) =
            decide (((List.range q).filter fun r ↦
            !(encodeBinaryNatList ds).getD (2 * r) false).length = i') :=
          Bool.eq_iff_iff.mpr (by simp)
        rw [heq]
      rw [h1, List.nil_append, h2, extractBitsAt_encodeBinaryNatList ds i']
      rfl

/-- Polynomial-time identity from `encodeBinaryNatList` to raw `List Bool`. -/
lemma hL_bin :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Polynomial-time half-bit-length of `encodeBinaryNatList`. -/
lemma hB_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNatList ds).length / 2) :=
  pdiv (hL_bin.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)

/-- List length of `encodeBinaryNatList` is computable in polynomial time. -/
lemma computableInPolyTime_length_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit List.length := by
  refine (hB_bin.count_lt (pgetD (pfst.comp hL_bin) (pmul (pconst 2) psnd)).not).of_eq fun ds ↦ ?_
  change ((List.range ((encodeBinaryNatList ds).length / 2)).filter fun p ↦
    !((encodeBinaryNatList ds).getD (2 * p) false)).length = ds.length
  induction ds with
  | nil => simp [encodeBinaryNatList_nil]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have hget := getD_enc_cons d ds
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      dsimp only [f]
      rw [((hget p).1 (List.mem_range.mp hp)).1]
      simp
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (hget 0).2.1]
      rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]
      congr 1
      refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def, f, m]
      rw [(hget q).2.2.1]
    change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]
    omega

/-- Random-access extraction of the `i`-th bit-block in `encodeBinaryNatList` is computable in
polynomial time. -/
lemma computableInPolyTime_extractBitsAt :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) (id : List Bool → List Bool)
      (fun q : List ℕ × ℕ ↦ extractBitsAt (encodeBinaryNatList q.1) q.2) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList encodeBinaryNatList unaryUnit
  let encP := encodeProdList encQ unaryUnit
  have hL' : ComputableInPolyTime encP eid (fun r ↦ encodeBinaryNatList r.1.1) :=
    (pfst (ea := encQ) (eb := unaryUnit)).comp (pfst.comp hL_bin)
  have hi' : ComputableInPolyTime encP unaryUnit (fun r ↦ r.1.2) :=
    (pfst (ea := encQ) (eb := unaryUnit)).comp psnd
  have hp' : ComputableInPolyTime encP unaryUnit (fun r ↦ r.2) := psnd
  have hB' : ComputableInPolyTime encQ unaryUnit (fun q ↦ (encodeBinaryNatList q.1).length / 2) :=
    (pfst (ea := encodeBinaryNatList) (eb := unaryUnit)).comp hB_bin
  have hseg : ComputableInPolyTime encP unaryUnit (fun r ↦
      ((List.range r.2).filter fun x ↦ !(encodeBinaryNatList r.1.1).getD (2 * x) false).length) :=
    hp'.count_lt (pgetD (pfst.comp hL') (pmul (pconst 2) psnd)).not
  have hcond := (peq hseg hi').and (pgetD hL' (pmul (pconst 2) hp'))
  have hbit := (pgetD hL' (padd (pmul (pconst 2) hp') (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (hB'.build_flatMap_bool (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun _ ↦ rfl

/-- Deciding whether every entry in a `List ℕ` is at least `1` is computable in polynomial
time. -/
lemma computableInPolyTime_allPos :
    ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds : List ℕ ↦ decide (∀ d ∈ ds, 1 ≤ d)) := by
  have hchk := hB_bin.forall_lt
    ((pgetD (pfst.comp hL_bin) (pmul (pconst 2) psnd)).or
      ((plt (pconst 0) psnd).and
        (pgetD (pfst.comp hL_bin) (pmul (pconst 2) (psub psnd (pconst 1))))))
  refine hchk.of_eq fun ds ↦ Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Function.comp_apply]
  induction ds with
  | nil => simp [encodeBinaryNatList_nil]
  | cons d ds ih =>
    have hget := getD_enc_cons d ds
    let m := (encodeBinaryNat d).length
    have hlen : (encodeBinaryNatList (d :: ds)).length / 2 =
        m + 1 + (encodeBinaryNatList ds).length / 2 := (enc_len_props ds).2 d
    rcases eq_or_ne d 0 with rfl | hd0
    · constructor
      · intro h
        have hm0 : (encodeBinaryNat 0).length = 0 := by rw [encodeBinaryNat_zero]; rfl
        have h0 := h 0 (by rw [hlen]; omega)
        rw [show 2 * 0 = 2 * (encodeBinaryNat 0).length by rw [hm0], (hget 0).2.1] at h0
        simp only [Bool.false_eq_true, lt_self_iff_false, false_and, or_self] at h0
      · intro h; have := h 0 List.mem_cons_self; omega
    · have hmpos : 1 ≤ m := List.length_pos_iff.mpr (encodeBinaryNat_ne_nil d hd0)
      rw [hlen]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · refine ih.mp (fun q hq ↦ ?_) x hx'
          have hq' := h (m + 1 + q) (by omega)
          dsimp only [m] at hq'; rw [(hget q).2.2.1] at hq'
          cases q with
          | zero =>
            rcases hq' with hq1 | ⟨_, hq2⟩
            · exact Or.inl hq1
            · rw [Nat.add_zero, Nat.add_sub_cancel, (hget 0).2.1] at hq2; cases hq2
          | succ q' =>
            rcases hq' with hq1 | ⟨_, hq2⟩
            · exact Or.inl hq1
            · rw [show (encodeBinaryNat d).length + 1 + (q' + 1) - 1 =
                (encodeBinaryNat d).length + 1 + q' by omega, (hget q').2.2.1] at hq2
              exact Or.inr ⟨Nat.zero_lt_succ q', hq2⟩
      · intro h p hp
        rcases lt_trichotomy p m with hpm | rfl | hpm
        · exact Or.inl ((hget p).1 hpm).1
        · exact Or.inr ⟨hmpos, ((hget (m - 1)).1 (by omega)).1⟩
        · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
          have hds := ih.mpr (fun x hx ↦ h x (List.mem_cons_of_mem d hx)) q (by omega)
          dsimp only [m]; rw [(hget q).2.2.1]
          cases q with
          | zero =>
            rcases hds with h1 | ⟨h0, _⟩
            · exact Or.inl h1
            · omega
          | succ q' =>
            rcases hds with h1 | ⟨_, h2⟩
            · exact Or.inl h1
            · rw [show (encodeBinaryNat d).length + 1 + (q' + 1) - 1 =
                (encodeBinaryNat d).length + 1 + q' by omega, (hget q').2.2.1]
              exact Or.inr ⟨by omega, h2⟩

end BitListArith

end Papers.arxiv_2610_02528
