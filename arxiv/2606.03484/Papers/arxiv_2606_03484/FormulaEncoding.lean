module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2606_03484.Defs
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

/-!
# Polish Bitstring Encoding and Polynomial-Time Subformula Indexing

This module defines an injective, prefix-free 3-bit-block Polish bitstring encoding
`encodeFormula : Formula ℕ → List Bool` of modal formulas over countable atoms $\mathbb{N}$,
together with polynomial-time Polish boundary scanning, canonical subformula rank indexing, and
exact bijection theorems identifying canonical ranks $0, \dots, |\mathsf{sufo}(\varphi)| - 1$ with
$\varphi.\mathsf{subformulas}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.encodeNatBlocks`, `Papers.arxiv_2606_03484.encodeFormula`,
  `Papers.arxiv_2606_03484.decodeFormula`: prefix-free 3-bit-block Polish formula encoding and
  decoder, with `encodeFormula_injective` and `symbolLength_le_length_encodeFormula`.
- `Papers.arxiv_2606_03484.findFirst`, `Papers.arxiv_2606_03484.numCanon`,
  `Papers.arxiv_2606_03484.formAt`: least-witness prefix search, canonical subformula count, and
  the exact subformula rank bijection (`numCanon_encodeFormula`, `formAt_inj`,
  `exists_rank_eq_of_mem_subformulas`).
- `Papers.arxiv_2606_03484.computableInPolyTime_numCanon`,
  `Papers.arxiv_2606_03484.computableInPolyTime_boxSubRank`,
  `Papers.arxiv_2606_03484.computableInPolyTime_impLeftRank`,
  `Papers.arxiv_2606_03484.computableInPolyTime_impRightRank`: `Turing.FinTM2` polynomial-time
  computability of all syntactic rank operations on encoded formulas.

## Source correspondence

- `sec-logical-prelims.tex`: formula syntax,
  syntactic symbol length $|\varphi|$, and subformula set $\mathsf{sufo}(\varphi)$.
- `sec-proof-search.tex`: bit-level
  representation of formulas $\varphi \in \mathscr{L}$ and subformula indexing for $\mathrm{PSPACE}$
  proof search.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

open Computability

private lemma getD_append_mid (pre mid post : List Bool) {k : ℕ} (hk : k < mid.length) :
    (pre ++ mid ++ post).getD (pre.length + k) false = mid.getD k false := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

/-! ### 1. Prefix-Free 3-Bit-Block Polish Encoding of `Formula ℕ` -/

/-- Self-delimiting 3-bit-block binary payload for an atomic proposition index `p : ℕ`. Every
payload block begins with `false`, distinguishing atom payload blocks from formula constructor
headers (which begin with `true`). -/
def encodeNatBlocks (p : ℕ) : List Bool :=
  if p = 0 then [false, false, true]
  else [false, decide (p % 2 = 1), false] ++ encodeNatBlocks (p / 2)
termination_by p

/-- Definitional unfolding of `encodeNatBlocks`. -/
lemma encodeNatBlocks_def (p : ℕ) :
    encodeNatBlocks p = if p = 0 then [false, false, true]
      else [false, decide (p % 2 = 1), false] ++ encodeNatBlocks (p / 2) := by
  rw [encodeNatBlocks]

/-- Evaluation of `encodeNatBlocks` at `0`. -/
@[simp] theorem encodeNatBlocks_zero : encodeNatBlocks 0 = [false, false, true] := by
  rw [encodeNatBlocks_def]; rfl

private theorem encodeNatBlocks_pos {p : ℕ} (hp : p ≠ 0) :
    encodeNatBlocks p = [false, decide (p % 2 = 1), false] ++ encodeNatBlocks (p / 2) := by
  rw [encodeNatBlocks_def, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]

private theorem three_le_length_encodeNatBlocks (p : ℕ) : 3 ≤ (encodeNatBlocks p).length := by
  rw [encodeNatBlocks_def]; split_ifs <;> simp

private theorem length_encodeNatBlocks_mod_three (p : ℕ) : (encodeNatBlocks p).length % 3 = 0 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp : p = 0
    · subst hp; simp
    · rw [encodeNatBlocks_pos hp, List.length_append]
      have h := ih (p / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hp) (by decide))
      have h3 : ([false, decide (p % 2 = 1), false] : List Bool).length = 3 := rfl
      rw [h3]; omega

private theorem getD_encodeNatBlocks_three_mul (p m : ℕ) :
    (encodeNatBlocks p).getD (3 * m) false = false := by
  induction p using Nat.strongRecOn generalizing m with
  | ind p ih =>
    by_cases hp : p = 0
    · subst hp; rw [encodeNatBlocks_zero]
      cases m with | zero => rfl | succ _ => simp [List.getD_eq_getElem?_getD]
    · rw [encodeNatBlocks_pos hp]
      cases m with
      | zero => rfl
      | succ m =>
        rw [show 3 * (m + 1) = 3 + 3 * m by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp),
          show ([false, decide (p % 2 = 1), false] : List Bool).length = 3 from rfl,
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        exact ih (p / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hp) (by decide)) m

private theorem length_encodeNatBlocks_le_of_lt_pow {p B : ℕ} (hp : p < 2 ^ B) :
    (encodeNatBlocks p).length ≤ 3 * (B + 1) := by
  induction B generalizing p with
  | zero =>
    obtain rfl : p = 0 := by rw [pow_zero] at hp; omega
    simp
  | succ B ih =>
    by_cases hp0 : p = 0
    · subst hp0; simp
    · rw [encodeNatBlocks_pos hp0, List.length_append]
      have hrec := ih (p := p / 2) (by rw [pow_succ] at hp; omega)
      have h3 : ([false, decide (p % 2 = 1), false] : List Bool).length = 3 := rfl
      rw [h3]; omega

/-- Prefix-free Polish 3-bit-block encoding of modal formulas over countable atoms `ℕ`. -/
def encodeFormula : Formula ℕ → List Bool
  | .bot => [true, false, false]
  | .box φ => [true, false, true] ++ encodeFormula φ
  | .imp φ ψ => [true, true, false] ++ encodeFormula φ ++ encodeFormula ψ
  | .var p => [true, true, true] ++ encodeNatBlocks p

/-- Definitional unfolding of `encodeFormula`. -/
lemma encodeFormula_def (φ : Formula ℕ) :
    encodeFormula φ = match φ with
      | .bot => [true, false, false]
      | .box ψ => [true, false, true] ++ encodeFormula ψ
      | .imp ψ χ => [true, true, false] ++ encodeFormula ψ ++ encodeFormula χ
      | .var p => [true, true, true] ++ encodeNatBlocks p := by cases φ <;> rfl

/-- Polish bitstring encoding of $\bot$. -/
@[simp, grind =] theorem encodeFormula_bot : encodeFormula .bot = [true, false, false] := by rfl
/-- Polish bitstring encoding of $\Box \varphi$. -/
@[simp, grind =] theorem encodeFormula_box (φ : Formula ℕ) :
    encodeFormula φ.box = [true, false, true] ++ encodeFormula φ := by rfl
/-- Polish bitstring encoding of $\varphi \to \psi$. -/
@[simp, grind =] theorem encodeFormula_imp (φ ψ : Formula ℕ) :
    encodeFormula (φ.imp ψ) = [true, true, false] ++ encodeFormula φ ++ encodeFormula ψ := by rfl
/-- Polish bitstring encoding of an atomic proposition $p$. -/
@[simp, grind =] theorem encodeFormula_var (p : ℕ) :
    encodeFormula (.var p) = [true, true, true] ++ encodeNatBlocks p := by rfl

/-- Every formula symbol contributes at least $3$ bits to `encodeFormula φ`. -/
theorem three_mul_symbolLength_le_length_encodeFormula (φ : Formula ℕ) :
    3 * φ.symbolLength ≤ (encodeFormula φ).length := by
  induction φ with
  | bot => rw [Formula.symbolLength_def]; simp
  | var p =>
    rw [Formula.symbolLength_def, encodeFormula_var, List.length_append]
    have := three_le_length_encodeNatBlocks p
    have h3 : ([true, true, true] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; omega
  | box φ ih =>
    rw [Formula.symbolLength_def, encodeFormula_box, List.length_append]
    have h3 : ([true, false, true] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; omega
  | imp φ ψ ih₁ ih₂ =>
    rw [Formula.symbolLength_def, encodeFormula_imp, List.length_append, List.length_append]
    have h3 : ([true, true, false] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; omega

/-- Syntactic symbol length $|\varphi|$ never exceeds the bit-length of `encodeFormula φ`. -/
theorem symbolLength_le_length_encodeFormula (φ : Formula ℕ) :
    φ.symbolLength ≤ (encodeFormula φ).length := by
  have := three_mul_symbolLength_le_length_encodeFormula φ; omega

private theorem three_le_length_encodeFormula (φ : Formula ℕ) : 3 ≤ (encodeFormula φ).length := by
  have h1 := φ.symbolLength_pos; have h2 := three_mul_symbolLength_le_length_encodeFormula φ; omega

/-- Every encoded formula has positive bit-length. -/
theorem length_encodeFormula_pos (φ : Formula ℕ) : 0 < (encodeFormula φ).length := by
  have := three_le_length_encodeFormula φ; omega

private theorem length_encodeFormula_mod_three (φ : Formula ℕ) :
    (encodeFormula φ).length % 3 = 0 := by
  induction φ with
  | bot => rfl
  | var p =>
    rw [encodeFormula_var, List.length_append]
    have h := length_encodeNatBlocks_mod_three p
    have h3 : ([true, true, true] : List Bool).length = 3 := rfl
    rw [h3]; omega
  | box φ ih =>
    rw [encodeFormula_box, List.length_append]
    have h3 : ([true, false, true] : List Bool).length = 3 := rfl
    rw [h3]; omega
  | imp φ ψ ih₁ ih₂ =>
    rw [encodeFormula_imp, List.length_append, List.length_append]
    have h3 : ([true, true, false] : List Bool).length = 3 := rfl
    rw [h3]; omega

private theorem getD_zero_encodeFormula (φ : Formula ℕ) :
    (encodeFormula φ).getD 0 false = true := by cases φ <;> rfl

/-- Linear upper bound on `(encodeFormula φ).length` in terms of `φ.symbolLength` whenever all atom
indices occurring in `φ` are bounded by `2 ^ B`. -/
theorem length_encodeFormula_le_of_var_lt {φ : Formula ℕ} {B : ℕ}
    (hB : ∀ p, .var p ∈ φ.subformulas → p < 2 ^ B) :
    (encodeFormula φ).length ≤ 3 * (B + 2) * φ.symbolLength := by
  induction φ with
  | bot => rw [Formula.symbolLength_def]; simp
  | var p =>
    rw [Formula.symbolLength_def, encodeFormula_var, List.length_append]
    have hp := length_encodeNatBlocks_le_of_lt_pow (hB p (Formula.self_mem_subformulas _))
    have h3 : ([true, true, true] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; omega
  | box ψ ih =>
    rw [Formula.symbolLength_def, encodeFormula_box, List.length_append]
    have hrec := ih fun p hp ↦ hB p (Formula.mem_subformulas_box.mpr (Or.inr hp))
    have h3 : ([true, false, true] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; rw [Nat.mul_add, mul_one]; omega
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [Formula.symbolLength_def, encodeFormula_imp, List.length_append, List.length_append]
    have h₁ := ih₁ fun p hp ↦ hB p (Formula.mem_subformulas_imp.mpr (Or.inr (Or.inl hp)))
    have h₂ := ih₂ fun p hp ↦ hB p (Formula.mem_subformulas_imp.mpr (Or.inr (Or.inr hp)))
    have h3 : ([true, true, false] : List Bool).length = 3 := rfl
    rw [h3]; dsimp only; rw [Nat.mul_add, Nat.mul_add, mul_one]; omega

private def parseNatBlocks : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: true :: rest => some (0, rest)
  | fuel + 1, false :: b :: false :: rest =>
      match parseNatBlocks fuel rest with
      | some (q, rest') => some (2 * q + cond b 1 0, rest')
      | none => none
  | _ + 1, _ => none

private theorem parseNatBlocks_encodeNatBlocks_append (p : ℕ) (rest : List Bool) {fuel : ℕ}
    (hfuel : (encodeNatBlocks p).length ≤ fuel) :
    parseNatBlocks fuel (encodeNatBlocks p ++ rest) = some (p, rest) := by
  induction p using Nat.strongRecOn generalizing fuel with
  | ind p ih =>
    by_cases hp : p = 0
    · subst hp; rw [encodeNatBlocks_zero] at hfuel ⊢
      cases fuel with | zero => simp at hfuel | succ _ => rfl
    · have hlen := three_le_length_encodeNatBlocks (p / 2)
      rw [encodeNatBlocks_pos hp, List.length_append] at hfuel
      have h3 : ([false, decide (p % 2 = 1), false] : List Bool).length = 3 := rfl
      rw [h3] at hfuel
      cases fuel with
      | zero => omega
      | succ f =>
        rw [encodeNatBlocks_pos hp]
        simp only [List.cons_append, List.nil_append, parseNatBlocks]
        rw [ih (p / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hp) (by decide)) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one p with hm | hm <;> simp [hm] <;> omega

private def parseFormulaAux : ℕ → List Bool → Option (Formula ℕ × List Bool)
  | 0, _ => none
  | _ + 1, true :: false :: false :: rest => some (.bot, rest)
  | fuel + 1, true :: false :: true :: rest =>
      match parseFormulaAux fuel rest with
      | some (ψ, rest') => some (.box ψ, rest')
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match parseFormulaAux fuel rest with
      | some (ψ₁, rest₁) =>
          match parseFormulaAux fuel rest₁ with
          | some (ψ₂, rest₂) => some (.imp ψ₁ ψ₂, rest₂)
          | none => none
      | none => none
  | fuel + 1, true :: true :: true :: rest =>
      match parseNatBlocks fuel rest with
      | some (p, rest') => some (.var p, rest')
      | none => none
  | _ + 1, _ => none

private theorem parseFormulaAux_encodeFormula_append (φ : Formula ℕ) (rest : List Bool) {fuel : ℕ}
    (hfuel : (encodeFormula φ).length ≤ fuel) :
    parseFormulaAux fuel (encodeFormula φ ++ rest) = some (φ, rest) := by
  induction φ generalizing rest fuel with
  | bot => cases fuel with | zero => simp at hfuel | succ _ => rfl
  | var p =>
    rw [encodeFormula_var, List.length_append] at hfuel
    have h3 : ([true, true, true] : List Bool).length = 3 := rfl
    rw [h3] at hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeFormula_var, List.cons_append, List.nil_append, parseFormulaAux]
      rw [parseNatBlocks_encodeNatBlocks_append p rest (by omega)]
  | box ψ ih =>
    rw [encodeFormula_box, List.length_append] at hfuel
    have h3 : ([true, false, true] : List Bool).length = 3 := rfl
    rw [h3] at hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeFormula_box, List.cons_append, List.nil_append, parseFormulaAux]
      rw [ih rest (by omega)]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [encodeFormula_imp, List.length_append, List.length_append] at hfuel
    have h3 : ([true, true, false] : List Bool).length = 3 := rfl
    rw [h3] at hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeFormula_imp, List.append_assoc, List.cons_append, List.nil_append,
        parseFormulaAux]
      rw [ih₁ (encodeFormula ψ₂ ++ rest) (by omega)]; dsimp only; rw [ih₂ rest (by omega)]

/-- Total `Option`-valued left inverse for `encodeFormula`. -/
def decodeFormula (bs : List Bool) : Option (Formula ℕ) :=
  (parseFormulaAux bs.length bs).map Prod.fst

/-- Round-trip decoding identity for `encodeFormula`. -/
@[simp, grind =] theorem decodeFormula_encodeFormula (φ : Formula ℕ) :
    decodeFormula (encodeFormula φ) = some φ := by
  rw [decodeFormula, ← List.append_nil (encodeFormula φ), List.length_append,
    parseFormulaAux_encodeFormula_append φ [] (by simp)]
  rfl

/-- `encodeFormula` is injective on `Formula ℕ`. -/
theorem encodeFormula_injective : Function.Injective encodeFormula := fun _ _ h ↦ by
  have hdec := congrArg decodeFormula h; simpa using hdec

/-! ### 2. Subformula Bit Offsets and Polish Subterm Boundary Scanner -/

private def isSubformOffset (w : List Bool) (i : ℕ) : Bool :=
  decide (i < w.length) && decide (i % 3 = 0) && w.getD i false

private def decodeOffset (w : List Bool) (i : ℕ) : Formula ℕ :=
  match parseFormulaAux w.length (w.drop i) with
  | some (ψ, _) => ψ
  | none => .bot

private theorem decodeOffset_of_eq_append {w pre post : List Bool} {ψ : Formula ℕ}
    (hw : w = pre ++ encodeFormula ψ ++ post) : decodeOffset w pre.length = ψ := by
  have hdrop : w.drop pre.length = encodeFormula ψ ++ post := by
    rw [hw, List.append_assoc, List.drop_left]
  have hlen : (encodeFormula ψ).length ≤ w.length := by
    rw [hw, List.length_append, List.length_append]; omega
  rw [decodeOffset, hdrop, parseFormulaAux_encodeFormula_append ψ post hlen]

private theorem isSubformOffset_encodeFormula_iff (φ : Formula ℕ) (i : ℕ) :
    isSubformOffset (encodeFormula φ) i = true ↔
      ∃ ψ ∈ φ.subformulas, ∃ pre post : List Bool,
        encodeFormula φ = pre ++ encodeFormula ψ ++ post ∧ pre.length = i ∧ i % 3 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, _, pre, post, heq, hlen, hmod⟩ ↦ ?_⟩
  · simp only [isSubformOffset, Bool.and_eq_true, decide_eq_true_eq] at h
    suffices ∀ (θ : Formula ℕ) (j : ℕ), j < (encodeFormula θ).length → j % 3 = 0 →
        (encodeFormula θ).getD j false = true →
        ∃ ψ ∈ θ.subformulas, ∃ pre post : List Bool,
          encodeFormula θ = pre ++ encodeFormula ψ ++ post ∧ pre.length = j ∧ j % 3 = 0 from
      this φ i h.1.1 h.1.2 h.2
    intro θ
    induction θ with
    | bot =>
      intro j hjlt hjmod _
      obtain rfl : j = 0 := by simp at hjlt; omega
      exact ⟨.bot, Formula.self_mem_subformulas _, [], [], by simp, rfl, rfl⟩
    | var p =>
      intro j _ hjmod hjget
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨.var p, Formula.self_mem_subformulas _, [], [], by simp, rfl, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = 3 * (k + 1) := ⟨j / 3 - 1, by omega⟩
        have hfalse : (encodeFormula (.var p)).getD (3 * (k + 1)) false = false := by
          rw [encodeFormula_var, show 3 * (k + 1) = 3 + 3 * k by omega,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
            show ([true, true, true] : List Bool).length = 3 from rfl,
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
          exact getD_encodeNatBlocks_three_mul p k
        rw [hfalse] at hjget; cases hjget
    | box χ ih =>
      intro j hjlt hjmod hjget
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨χ.box, Formula.self_mem_subformulas _, [], [], by simp, rfl, rfl⟩
      · have hj3 : 3 ≤ j := by omega
        have hjlt' : j - 3 < (encodeFormula χ).length := by
          rw [encodeFormula_box, List.length_append] at hjlt
          have h3 : ([true, false, true] : List Bool).length = 3 := rfl
          rw [h3] at hjlt; omega
        have hjget' : (encodeFormula χ).getD (j - 3) false = true := by
          have heq : encodeFormula χ.box = [true, false, true] ++ encodeFormula χ ++ [] := by simp
          have hmid := getD_append_mid [true, false, true] (encodeFormula χ) [] hjlt'
          have hidx : ([true, false, true] : List Bool).length + (j - 3) = j := by
            change 3 + (j - 3) = j; omega
          rw [← heq, hidx] at hmid; exact hmid.symm.trans hjget
        obtain ⟨ψ, hψ, pre, post, heq, hpre, _⟩ := ih (j - 3) hjlt' (by omega) hjget'
        exact ⟨ψ, Formula.mem_subformulas_box.mpr (Or.inr hψ), [true, false, true] ++ pre, post,
          by simp [heq, List.append_assoc], by simp [hpre]; omega, hjmod⟩
    | imp χ₁ χ₂ ih₁ ih₂ =>
      intro j hjlt hjmod hjget
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨χ₁.imp χ₂, Formula.self_mem_subformulas _, [], [], by simp, rfl, rfl⟩
      · have hj3 : 3 ≤ j := by omega
        let L₁ := (encodeFormula χ₁).length
        have hL₁_mod := length_encodeFormula_mod_three χ₁
        by_cases hleft : j - 3 < L₁
        · have hjget₁ : (encodeFormula χ₁).getD (j - 3) false = true := by
            have hmid := getD_append_mid [true, true, false] (encodeFormula χ₁) (encodeFormula χ₂)
              hleft
            have hidx : ([true, true, false] : List Bool).length + (j - 3) = j := by
              change 3 + (j - 3) = j; omega
            rw [← encodeFormula_imp, hidx] at hmid; exact hmid.symm.trans hjget
          obtain ⟨ψ, hψ, pre, post, heq, hpre, _⟩ := ih₁ (j - 3) hleft (by omega) hjget₁
          exact ⟨ψ, Formula.mem_subformulas_imp.mpr (Or.inr (Or.inl hψ)),
            [true, true, false] ++ pre, post ++ encodeFormula χ₂,
            by simp [heq, List.append_assoc], by simp [hpre]; omega, hjmod⟩
        · have hjlt₂ : j - 3 - L₁ < (encodeFormula χ₂).length := by
            rw [encodeFormula_imp, List.length_append, List.length_append] at hjlt
            have h3 : ([true, true, false] : List Bool).length = 3 := rfl
            rw [h3] at hjlt; omega
          have hjget₂ : (encodeFormula χ₂).getD (j - 3 - L₁) false = true := by
            have heq : encodeFormula (χ₁.imp χ₂) =
                ([true, true, false] ++ encodeFormula χ₁) ++ encodeFormula χ₂ ++ [] := by simp
            have hmid := getD_append_mid ([true, true, false] ++ encodeFormula χ₁)
              (encodeFormula χ₂) [] hjlt₂
            have hidx : ([true, true, false] ++ encodeFormula χ₁).length + (j - 3 - L₁) = j := by
              rw [List.length_append]
              have h3 : ([true, true, false] : List Bool).length = 3 := rfl
              rw [h3]; omega
            rw [← heq, hidx] at hmid; exact hmid.symm.trans hjget
          obtain ⟨ψ, hψ, pre, post, heq, hpre, _⟩ := ih₂ (j - 3 - L₁) hjlt₂ (by omega) hjget₂
          refine ⟨ψ, Formula.mem_subformulas_imp.mpr (Or.inr (Or.inr hψ)),
            [true, true, false] ++ encodeFormula χ₁ ++ pre, post,
            by simp [heq, List.append_assoc], ?_, hjmod⟩
          rw [List.length_append, List.length_append, hpre]
          have h3 : ([true, true, false] : List Bool).length = 3 := rfl
          rw [h3]; omega
  · subst hlen
    have hψ_pos := three_le_length_encodeFormula ψ
    have hilt : pre.length < (encodeFormula φ).length := by
      rw [heq, List.length_append, List.length_append]; omega
    have hget : (encodeFormula φ).getD pre.length false = true := by
      have hmid := getD_append_mid pre (encodeFormula ψ) post (k := 0) (by omega)
      rw [Nat.add_zero, ← heq, getD_zero_encodeFormula] at hmid; exact hmid
    simp only [isSubformOffset, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hilt, hmod⟩, hget⟩

private theorem exists_subformOffset_of_mem_subformulas {φ ψ : Formula ℕ} (h : ψ ∈ φ.subformulas) :
    ∃ pre post : List Bool,
      encodeFormula φ = pre ++ encodeFormula ψ ++ post ∧ pre.length % 3 = 0 := by
  induction φ with
  | bot => rw [Formula.mem_subformulas_bot] at h; subst h; exact ⟨[], [], by simp, rfl⟩
  | var p => rw [Formula.mem_subformulas_var] at h; subst h; exact ⟨[], [], by simp, rfl⟩
  | box χ ih =>
    rcases Formula.mem_subformulas_box.mp h with rfl | hχ
    · exact ⟨[], [], by simp, rfl⟩
    · obtain ⟨pre, post, heq, hmod⟩ := ih hχ
      refine ⟨[true, false, true] ++ pre, post, by simp [heq, List.append_assoc], ?_⟩
      rw [List.length_append]
      have h3 : ([true, false, true] : List Bool).length = 3 := rfl
      rw [h3]; omega
  | imp χ₁ χ₂ ih₁ ih₂ =>
    rcases Formula.mem_subformulas_imp.mp h with rfl | h₁ | h₂
    · exact ⟨[], [], by simp, rfl⟩
    · obtain ⟨pre, post, heq, hmod⟩ := ih₁ h₁
      refine ⟨[true, true, false] ++ pre, post ++ encodeFormula χ₂,
        by simp [heq, List.append_assoc], ?_⟩
      rw [List.length_append]
      have h3 : ([true, true, false] : List Bool).length = 3 := rfl
      rw [h3]; omega
    · obtain ⟨pre, post, heq, hmod⟩ := ih₂ h₂
      refine ⟨[true, true, false] ++ encodeFormula χ₁ ++ pre, post,
        by simp [heq, List.append_assoc], ?_⟩
      rw [List.length_append, List.length_append]
      have h3 : ([true, true, false] : List Bool).length = 3 := rfl
      have hL₁ := length_encodeFormula_mod_three χ₁
      rw [h3]; omega

private def blockStep (w : List Bool) (q need : ℕ) : ℕ :=
  if need = 0 then 0
  else
    let b₀ := w.getD (3 * q) false
    let b₁ := w.getD (3 * q + 1) false
    let b₂ := w.getD (3 * q + 2) false
    if (b₀ && !b₁ && !b₂) || (!b₀ && b₂) then need - 1
    else if b₀ && b₁ && !b₂ then need + 1
    else need

private def needSeqAux (w : List Bool) (q₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, need => need
  | s + 1, need => blockStep w (q₀ + s) (needSeqAux w q₀ s need)

private theorem needSeqAux_add (w : List Bool) (q₀ s₁ s₂ need : ℕ) :
    needSeqAux w q₀ (s₁ + s₂) need = needSeqAux w (q₀ + s₁) s₂ (needSeqAux w q₀ s₁ need) := by
  induction s₂ with
  | zero => rfl
  | succ s₂ ih => rw [Nat.add_succ, needSeqAux, ih, needSeqAux, Nat.add_assoc]

private theorem needSeqAux_of_zero (w : List Bool) (q₀ s : ℕ) : needSeqAux w q₀ s 0 = 0 := by
  induction s with | zero => rfl | succ s ih => rw [needSeqAux, ih, blockStep]; rfl

private theorem needSeqAux_le_add (w : List Bool) (q₀ s need : ℕ) :
    needSeqAux w q₀ s need ≤ need + s := by
  induction s with
  | zero => simp [needSeqAux]
  | succ s ih => rw [needSeqAux]; dsimp only [blockStep]; split_ifs <;> omega

private lemma needSeqAux_shift {w pre mid post : List Bool} {q₀ t : ℕ} (need : ℕ)
    (hw : w = pre ++ mid ++ post) (hpre : pre.length = 3 * q₀) (ht : 3 * t ≤ mid.length) :
    needSeqAux w q₀ t need = needSeqAux mid 0 t need := by
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [needSeqAux, needSeqAux, ih (by omega), Nat.zero_add]
    have hbit : ∀ r < 3, w.getD (3 * (q₀ + s) + r) false = mid.getD (3 * s + r) false :=
      fun r hr ↦ by
        rw [hw, show 3 * (q₀ + s) + r = pre.length + (3 * s + r) by omega]
        exact getD_append_mid pre mid post (by omega)
    have h0 := hbit 0 (by decide); have h1 := hbit 1 (by decide); have h2 := hbit 2 (by decide)
    simp only [Nat.add_zero] at h0; simp only [blockStep, h0, h1, h2]

private lemma needSeqAux_encodeNatBlocks (p n : ℕ) :
    let B := (encodeNatBlocks p).length / 3
    (∀ s < B, needSeqAux (encodeNatBlocks p) 0 s (n + 1) = n + 1) ∧
      needSeqAux (encodeNatBlocks p) 0 B (n + 1) = n := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp : p = 0
    · subst hp; rw [encodeNatBlocks_zero]
      refine ⟨fun s hs ↦ ?_, by simp [needSeqAux, blockStep]⟩
      obtain rfl : s = 0 := by simpa using hs
      rfl
    · have hrec := ih (p / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hp) (by decide))
      let B' := (encodeNatBlocks (p / 2)).length / 3
      have hmod' := length_encodeNatBlocks_mod_three (p / 2)
      have hB_eq : (encodeNatBlocks p).length / 3 = 1 + B' := by
        rw [encodeNatBlocks_pos hp, List.length_append]
        have h3 : ([false, decide (p % 2 = 1), false] : List Bool).length = 3 := rfl
        rw [h3]; omega
      have hstep0 : needSeqAux (encodeNatBlocks p) 0 1 (n + 1) = n + 1 := by
        rw [needSeqAux, needSeqAux, Nat.add_zero, encodeNatBlocks_pos hp]; simp [blockStep]
      have hshift : ∀ t ≤ B',
          needSeqAux (encodeNatBlocks p) 1 t (n + 1) =
            needSeqAux (encodeNatBlocks (p / 2)) 0 t (n + 1) := fun t ht ↦
        needSeqAux_shift (n + 1) (pre := [false, decide (p % 2 = 1), false])
          (mid := encodeNatBlocks (p / 2)) (post := [])
          (by rw [List.append_nil, encodeNatBlocks_pos hp]) rfl (by omega)
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rw [hB_eq] at hs
        cases s with
        | zero => rfl
        | succ t =>
          rw [show t + 1 = 1 + t by omega, needSeqAux_add, hstep0, Nat.zero_add,
            hshift t (by omega)]
          exact hrec.1 t (by omega)
      · rw [hB_eq, needSeqAux_add, hstep0, Nat.zero_add, hshift B' le_rfl]; exact hrec.2

private lemma needSeqAux_encodeFormula (ψ : Formula ℕ) (n : ℕ) :
    let B := (encodeFormula ψ).length / 3
    (∀ s < B, n + 1 ≤ needSeqAux (encodeFormula ψ) 0 s (n + 1)) ∧
      needSeqAux (encodeFormula ψ) 0 B (n + 1) = n := by
  induction ψ generalizing n with
  | bot =>
    refine ⟨fun s hs ↦ ?_, by simp [needSeqAux, blockStep]⟩
    obtain rfl : s = 0 := by simpa using hs
    exact le_rfl
  | var p =>
    let Bp := (encodeNatBlocks p).length / 3
    have hmodp := length_encodeNatBlocks_mod_three p
    have hBp := needSeqAux_encodeNatBlocks p n
    have hB_eq : (encodeFormula (.var p)).length / 3 = 1 + Bp := by
      rw [encodeFormula_var, List.length_append]
      have h3 : ([true, true, true] : List Bool).length = 3 := rfl
      rw [h3]; omega
    have hstep0 : needSeqAux (encodeFormula (.var p)) 0 1 (n + 1) = n + 1 := by
      rw [needSeqAux, needSeqAux, Nat.add_zero, encodeFormula_var]; simp [blockStep]
    have hshift : ∀ t ≤ Bp,
        needSeqAux (encodeFormula (.var p)) 1 t (n + 1) =
          needSeqAux (encodeNatBlocks p) 0 t (n + 1) := fun t ht ↦
      needSeqAux_shift (n + 1) (pre := [true, true, true]) (mid := encodeNatBlocks p) (post := [])
        (by simp) rfl (by omega)
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [hB_eq] at hs
      cases s with
      | zero => exact le_rfl
      | succ t =>
        rw [show t + 1 = 1 + t by omega, needSeqAux_add, hstep0, Nat.zero_add,
          hshift t (by omega), hBp.1 t (by omega)]
    · rw [hB_eq, needSeqAux_add, hstep0, Nat.zero_add, hshift Bp le_rfl, hBp.2]
  | box χ ih =>
    let Bχ := (encodeFormula χ).length / 3
    have hmodχ := length_encodeFormula_mod_three χ
    have hχ := ih n
    have hB_eq : (encodeFormula χ.box).length / 3 = 1 + Bχ := by
      rw [encodeFormula_box, List.length_append]
      have h3 : ([true, false, true] : List Bool).length = 3 := rfl
      rw [h3]; omega
    have hstep0 : needSeqAux (encodeFormula χ.box) 0 1 (n + 1) = n + 1 := by
      rw [needSeqAux, needSeqAux, Nat.add_zero, encodeFormula_box]; simp [blockStep]
    have hshift : ∀ t ≤ Bχ,
        needSeqAux (encodeFormula χ.box) 1 t (n + 1) =
          needSeqAux (encodeFormula χ) 0 t (n + 1) := fun t ht ↦
      needSeqAux_shift (n + 1) (pre := [true, false, true]) (mid := encodeFormula χ) (post := [])
        (by simp) rfl (by omega)
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [hB_eq] at hs
      cases s with
      | zero => exact le_rfl
      | succ t =>
        rw [show t + 1 = 1 + t by omega, needSeqAux_add, hstep0, Nat.zero_add,
          hshift t (by omega)]
        exact hχ.1 t (by omega)
    · rw [hB_eq, needSeqAux_add, hstep0, Nat.zero_add, hshift Bχ le_rfl, hχ.2]
  | imp χ₁ χ₂ ih₁ ih₂ =>
    let B₁ := (encodeFormula χ₁).length / 3
    let B₂ := (encodeFormula χ₂).length / 3
    have hmod₁ := length_encodeFormula_mod_three χ₁
    have hmod₂ := length_encodeFormula_mod_three χ₂
    have h₁ : (∀ s < B₁, n + 2 ≤ needSeqAux (encodeFormula χ₁) 0 s (n + 2)) ∧
        needSeqAux (encodeFormula χ₁) 0 B₁ (n + 2) = n + 1 := ih₁ (n + 1)
    have h₂ := ih₂ n
    have hB_eq : (encodeFormula (χ₁.imp χ₂)).length / 3 = 1 + B₁ + B₂ := by
      rw [encodeFormula_imp, List.length_append, List.length_append]
      have h3 : ([true, true, false] : List Bool).length = 3 := rfl
      rw [h3]; omega
    have hstep0 : needSeqAux (encodeFormula (χ₁.imp χ₂)) 0 1 (n + 1) = n + 2 := by
      rw [needSeqAux, needSeqAux, Nat.add_zero, encodeFormula_imp]; simp [blockStep]
    have hshift₁ : ∀ t ≤ B₁,
        needSeqAux (encodeFormula (χ₁.imp χ₂)) 1 t (n + 2) =
          needSeqAux (encodeFormula χ₁) 0 t (n + 2) := fun t ht ↦
      needSeqAux_shift (n + 2) (pre := [true, true, false]) (mid := encodeFormula χ₁)
        (post := encodeFormula χ₂) (encodeFormula_imp χ₁ χ₂) rfl (by omega)
    have hshift₂ : ∀ t ≤ B₂,
        needSeqAux (encodeFormula (χ₁.imp χ₂)) (1 + B₁) t (n + 1) =
          needSeqAux (encodeFormula χ₂) 0 t (n + 1) := fun t ht ↦
      needSeqAux_shift (n + 1) (pre := [true, true, false] ++ encodeFormula χ₁)
        (mid := encodeFormula χ₂) (post := []) (by simp)
        (by
          rw [List.length_append]
          have h3 : ([true, true, false] : List Bool).length = 3 := rfl
          rw [h3]; omega) (by omega)
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [hB_eq] at hs
      cases s with
      | zero => exact le_rfl
      | succ t =>
        by_cases ht₁ : t < B₁
        · rw [show t + 1 = 1 + t by omega, needSeqAux_add, hstep0, Nat.zero_add,
            hshift₁ t (by omega)]
          exact Nat.le_of_succ_le (h₁.1 t ht₁)
        · rw [show t + 1 = (1 + B₁) + (t - B₁) by omega, needSeqAux_add, needSeqAux_add,
            hstep0, Nat.zero_add, hshift₁ B₁ le_rfl, h₁.2, hshift₂ (t - B₁) (by omega)]
          exact h₂.1 (t - B₁) (by omega)
    · rw [hB_eq, needSeqAux_add, needSeqAux_add, hstep0, Nat.zero_add, hshift₁ B₁ le_rfl, h₁.2,
        hshift₂ B₂ le_rfl, h₂.2]

private def needListStep (p : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool) : List Bool :=
  let w := p.1.1.1.1
  let q := p.1.1.1.2 + p.1.2
  let acc := p.2
  if !(acc.headD false) then []
  else
    let b₀ := w.getD (3 * q) false
    let b₁ := w.getD (3 * q + 1) false
    let b₂ := w.getD (3 * q + 2) false
    if (b₀ && !b₁ && !b₂) || (!b₀ && b₂) then acc.tail
    else if b₀ && b₁ && !b₂ then true :: acc
    else acc

private lemma iterUnary_needListStep (x : (List Bool × ℕ) × ℕ) (j : ℕ) :
    iterUnary needListStep (fun _ ↦ [true]) x j =
      List.replicate (needSeqAux x.1.1 x.1.2 j 1) true := by
  induction j with
  | zero => rw [iterUnary_zero, needSeqAux]; rfl
  | succ j ih =>
    rw [iterUnary_succ, ih, needSeqAux]
    generalize needSeqAux x.1.1 x.1.2 j 1 = n
    cases n with
    | zero => simp [needListStep, blockStep]
    | succ m =>
      dsimp only [needListStep, blockStep]
      simp only [List.replicate_succ, List.headD_cons, Bool.not_true, Bool.false_eq_true,
        ite_false, Nat.succ_ne_zero, List.tail_cons, Nat.add_sub_cancel]
      split_ifs <;> rfl

private def subformBlockLen (w : List Bool) (q₀ : ℕ) : ℕ :=
  ((List.range w.length).filter fun s ↦
    (iterUnary needListStep (fun _ ↦ [true]) ((w, q₀), s) s).headD false).length

private lemma length_filter_range_lt {L B : ℕ} (hB : B ≤ L) :
    ((List.range L).filter fun s ↦ decide (s < B)).length = B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
  have heq : ∀ k, (List.range (B + k)).filter (fun s ↦ decide (s < B)) = List.range B := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact List.filter_eq_self.mpr fun s hs ↦ decide_eq_true (List.mem_range.mp hs)
    | succ k ih => rw [Nat.add_succ, List.range_succ, List.filter_append, ih]; simp
  rw [heq d, List.length_range]

private theorem subformBlockLen_of_eq_append {w pre post : List Bool} {ψ : Formula ℕ} {q₀ : ℕ}
    (hw : w = pre ++ encodeFormula ψ ++ post) (hpre : pre.length = 3 * q₀) :
    3 * subformBlockLen w q₀ = (encodeFormula ψ).length := by
  let B := (encodeFormula ψ).length / 3
  have hmod := length_encodeFormula_mod_three ψ
  have hBL : B ≤ w.length := by rw [hw, List.length_append, List.length_append]; omega
  have hscan := needSeqAux_encodeFormula ψ 0
  have hshift : ∀ s ≤ B, needSeqAux w q₀ s 1 = needSeqAux (encodeFormula ψ) 0 s 1 := fun s hs ↦
    needSeqAux_shift 1 hw hpre (by omega)
  have hpred : ∀ s : ℕ,
      (iterUnary needListStep (fun _ ↦ [true]) ((w, q₀), s) s).headD false = decide (s < B) := by
    intro s; rw [iterUnary_needListStep]
    by_cases hs : s < B
    · have hpos : 1 ≤ needSeqAux w q₀ s 1 := by rw [hshift s (by omega)]; exact hscan.1 s hs
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
      rw [hm, show 1 + m = m + 1 by omega, List.replicate_succ, List.headD_cons,
        decide_eq_true hs]
    · have hzero : needSeqAux w q₀ s 1 = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hs)
        rw [needSeqAux_add, hshift B le_rfl, hscan.2, needSeqAux_of_zero]
      rw [hzero, List.replicate_zero, List.headD_nil, decide_eq_false hs]
  rw [subformBlockLen]; simp only [hpred]; rw [length_filter_range_lt hBL]; omega

/-- Ending bit offset of the Polish subformula starting at bit `i` in `w`. -/
def subformEnd (w : List Bool) (i : ℕ) : ℕ := i + 3 * subformBlockLen w (i / 3)

private theorem subformEnd_of_eq_append {w pre post : List Bool} {ψ : Formula ℕ}
    (hw : w = pre ++ encodeFormula ψ ++ post) (hmod : pre.length % 3 = 0) :
    subformEnd w pre.length = pre.length + (encodeFormula ψ).length := by
  rw [subformEnd, subformBlockLen_of_eq_append hw (by omega)]

private def sliceEq (w : List Bool) (i j : ℕ) : Bool :=
  decide (subformBlockLen w (i / 3) = subformBlockLen w (j / 3)) &&
    (List.range (3 * subformBlockLen w (i / 3))).all fun r ↦
      w.getD (i + r) false == w.getD (j + r) false

private theorem sliceEq_refl (w : List Bool) (i : ℕ) : sliceEq w i i = true := by simp [sliceEq]

private theorem sliceEq_encodeFormula_iff {φ : Formula ℕ} {i j : ℕ}
    (hi : isSubformOffset (encodeFormula φ) i = true)
    (hj : isSubformOffset (encodeFormula φ) j = true) :
    sliceEq (encodeFormula φ) i j = true ↔
      decodeOffset (encodeFormula φ) i = decodeOffset (encodeFormula φ) j := by
  obtain ⟨ψ₁, -, pre₁, post₁, heq₁, rfl, hmod₁⟩ := (isSubformOffset_encodeFormula_iff φ i).mp hi
  obtain ⟨ψ₂, -, pre₂, post₂, heq₂, rfl, hmod₂⟩ := (isSubformOffset_encodeFormula_iff φ j).mp hj
  have hd₁ : decodeOffset (encodeFormula φ) pre₁.length = ψ₁ := decodeOffset_of_eq_append heq₁
  have hd₂ : decodeOffset (encodeFormula φ) pre₂.length = ψ₂ := decodeOffset_of_eq_append heq₂
  have hb₁ := subformBlockLen_of_eq_append (q₀ := pre₁.length / 3) heq₁ (by omega)
  have hb₂ := subformBlockLen_of_eq_append (q₀ := pre₂.length / 3) heq₂ (by omega)
  have hget₁ : ∀ r < (encodeFormula ψ₁).length,
      (encodeFormula φ).getD (pre₁.length + r) false = (encodeFormula ψ₁).getD r false :=
    fun r hr ↦ by rw [heq₁]; exact getD_append_mid pre₁ (encodeFormula ψ₁) post₁ hr
  have hget₂ : ∀ r < (encodeFormula ψ₂).length,
      (encodeFormula φ).getD (pre₂.length + r) false = (encodeFormula ψ₂).getD r false :=
    fun r hr ↦ by rw [heq₂]; exact getD_append_mid pre₂ (encodeFormula ψ₂) post₂ hr
  rw [hd₁, hd₂, sliceEq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨hlen, hall⟩ ↦ encodeFormula_injective ?_, fun hψ ↦ ?_⟩
  · refine List.ext_getElem (by omega) fun r hr₁ hr₂ ↦ ?_
    have heq_r := hall r (by omega); rw [hget₁ r hr₁, hget₂ r hr₂] at heq_r
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₁,
      List.getElem?_eq_getElem hr₂] using heq_r
  · subst hψ; exact ⟨by omega, fun r hr ↦ by rw [hget₁ r (by omega), hget₂ r (by omega)]⟩

/-! ### 3. Least-Witness Search, Canonical Offsets, and Subformula Rank Bijection -/

/-- Least index `< B` satisfying Boolean predicate `P` (returning `B` when none exists). -/
def findFirst (B : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range B).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !(P j)).length

/-- Definitional unfolding of `findFirst`. -/
lemma findFirst_def (B : ℕ) (P : ℕ → Bool) :
    findFirst B P =
      ((List.range B).filter fun k ↦ (List.range (k + 1)).all fun j ↦ !(P j)).length := by rfl

/-- Upper bound `findFirst B P ≤ B`. -/
theorem findFirst_le (B : ℕ) (P : ℕ → Bool) : findFirst B P ≤ B := by
  simpa [findFirst_def] using List.length_filter_le _ (List.range B)

/-- When `P` is `false` below `B`, `findFirst B P = B`. -/
theorem findFirst_eq_of_forall_false {B : ℕ} {P : ℕ → Bool} (h : ∀ j < B, P j = false) :
    findFirst B P = B := by
  rw [findFirst_def]
  have hall : (List.range B).filter (fun k ↦ (List.range (k + 1)).all fun j ↦ !(P j)) =
      List.range B := List.filter_eq_self.mpr fun k hk ↦ by
    rw [List.mem_range] at hk
    exact List.all_eq_true.mpr fun j hj ↦ by rw [List.mem_range] at hj; simp [h j (by omega)]
  rw [hall, List.length_range]

/-- Least-witness specification of `findFirst B P` when some `j < B` satisfies `P j = true`. -/
theorem findFirst_spec {B : ℕ} {P : ℕ → Bool} (hex : ∃ j < B, P j = true) :
    findFirst B P < B ∧ P (findFirst B P) = true ∧ ∀ j < findFirst B P, P j = false := by
  classical
  set j₀ := Nat.find hex
  obtain ⟨hj₀_lt, hj₀_true⟩ := Nat.find_spec hex
  have hj₀_min : ∀ j < j₀, P j = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun ht ↦ Nat.find_min hex hj ⟨by omega, ht⟩
  have hfilt : ∀ k ∈ List.range B,
      ((List.range (k + 1)).all fun j ↦ !(P j)) = decide (k < j₀) := fun k _ ↦ by
    by_cases hk : k < j₀
    · rw [decide_eq_true hk]
      exact List.all_eq_true.mpr fun j hj ↦ by
        rw [List.mem_range] at hj; simp [hj₀_min j (by omega)]
    · rw [decide_eq_false hk, Bool.eq_false_iff]; intro hall
      have hfalse := List.all_eq_true.mp hall j₀ (List.mem_range.mpr (by omega))
      rw [hj₀_true] at hfalse; cases hfalse
  rw [show findFirst B P = j₀ by
    rw [findFirst_def, List.filter_congr hfilt, length_filter_range_lt (by omega)]]
  exact ⟨hj₀_lt, hj₀_true, hj₀_min⟩

/-- Equivalence `findFirst B P < B ↔ ∃ j < B, P j = true`. -/
theorem findFirst_lt_iff {B : ℕ} {P : ℕ → Bool} :
    findFirst B P < B ↔ ∃ j < B, P j = true :=
  ⟨fun hlt ↦ by
    by_contra hno; push Not at hno
    rw [findFirst_eq_of_forall_false fun j hj ↦ Bool.eq_false_iff.mpr (hno j hj)] at hlt
    exact Nat.lt_irrefl B hlt,
   fun hex ↦ (findFirst_spec hex).1⟩

/-- Canonical (first-occurrence) bit offset in `w` of the subformula starting at `i`. -/
def canonOffset (w : List Bool) (i : ℕ) : ℕ :=
  findFirst w.length fun j ↦ isSubformOffset w j && sliceEq w j i

private def isCanon (w : List Bool) (c : ℕ) : Bool :=
  isSubformOffset w c && (List.range c).all fun j ↦ !(isSubformOffset w j && sliceEq w j c)

private theorem isCanon_zero_encodeFormula (φ : Formula ℕ) :
    isCanon (encodeFormula φ) 0 = true := by
  rw [isCanon, isSubformOffset, getD_zero_encodeFormula]; simp [length_encodeFormula_pos φ]

private theorem lt_length_of_isCanon {w : List Bool} {c : ℕ} (h : isCanon w c = true) :
    c < w.length := by
  simp only [isCanon, isSubformOffset, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private theorem isSubformOffset_of_isCanon {w : List Bool} {c : ℕ} (h : isCanon w c = true) :
    isSubformOffset w c = true := by simp only [isCanon, Bool.and_eq_true] at h; exact h.1

private theorem canonOffset_spec {φ : Formula ℕ} {i : ℕ}
    (hi : isSubformOffset (encodeFormula φ) i = true) :
    canonOffset (encodeFormula φ) i ≤ i ∧
      isCanon (encodeFormula φ) (canonOffset (encodeFormula φ) i) = true ∧
      decodeOffset (encodeFormula φ) (canonOffset (encodeFormula φ) i) =
        decodeOffset (encodeFormula φ) i := by
  have hilt : i < (encodeFormula φ).length := by
    simp only [isSubformOffset, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1
  have hex : ∃ j < (encodeFormula φ).length,
      (isSubformOffset (encodeFormula φ) j && sliceEq (encodeFormula φ) j i) = true :=
    ⟨i, hilt, by rw [hi, sliceEq_refl]; rfl⟩
  have hspec := findFirst_spec hex; rw [← canonOffset] at hspec
  obtain ⟨_, hctrue, hcmin⟩ := hspec; rw [Bool.and_eq_true] at hctrue
  have hcle : canonOffset (encodeFormula φ) i ≤ i := by
    by_contra hgt; have hf := hcmin i (by omega); rw [hi, sliceEq_refl] at hf; cases hf
  have hdec := (sliceEq_encodeFormula_iff hctrue.1 hi).mp hctrue.2
  refine ⟨hcle, ?_, hdec⟩
  rw [isCanon, Bool.and_eq_true]
  refine ⟨hctrue.1, List.all_eq_true.mpr fun j hj ↦ ?_⟩
  rw [List.mem_range] at hj
  cases hjoff : isSubformOffset (encodeFormula φ) j
  · rfl
  · have hminj := hcmin j hj; rw [hjoff, Bool.true_and] at hminj; simp only [Bool.true_and]
    cases hjeq : sliceEq (encodeFormula φ) j (canonOffset (encodeFormula φ) i)
    · rfl
    · have hd_jc := (sliceEq_encodeFormula_iff hjoff hctrue.1).mp hjeq
      rw [(sliceEq_encodeFormula_iff hjoff hi).mpr (hd_jc.trans hdec)] at hminj; cases hminj

private theorem decodeOffset_inj_on_isCanon {φ : Formula ℕ} {c₁ c₂ : ℕ}
    (h₁ : isCanon (encodeFormula φ) c₁ = true) (h₂ : isCanon (encodeFormula φ) c₂ = true)
    (heq : decodeOffset (encodeFormula φ) c₁ = decodeOffset (encodeFormula φ) c₂) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have hoff₁ := isSubformOffset_of_isCanon h₁; rw [isCanon, Bool.and_eq_true] at h₂
    have hall := List.all_eq_true.mp h₂.2 c₁ (List.mem_range.mpr hlt)
    rw [hoff₁, (sliceEq_encodeFormula_iff hoff₁ h₂.1).mpr heq] at hall; cases hall
  · rfl
  · have hoff₂ := isSubformOffset_of_isCanon h₂; rw [isCanon, Bool.and_eq_true] at h₁
    have hall := List.all_eq_true.mp h₁.2 c₂ (List.mem_range.mpr hgt)
    rw [hoff₂, (sliceEq_encodeFormula_iff hoff₂ h₁.1).mpr heq.symm] at hall; cases hall

private def canonRank (w : List Bool) (c : ℕ) : ℕ := ((List.range c).filter (isCanon w)).length

/-- Total number of canonical subformula offsets in `w`. -/
def numCanon (w : List Bool) : ℕ := canonRank w w.length

/-- Canonical bit offset in `w` of the `r`-th canonical subformula (`0 ≤ r < numCanon w`). -/
def nthCanon (w : List Bool) (r : ℕ) : ℕ :=
  findFirst w.length fun c ↦ isCanon w c && decide (canonRank w c = r)

private def rankOfOffset (w : List Bool) (i : ℕ) : ℕ := canonRank w (canonOffset w i)

private theorem canonRank_succ (w : List Bool) (c : ℕ) :
    canonRank w (c + 1) = canonRank w c + cond (isCanon w c) 1 0 := by
  rw [canonRank, List.range_succ, List.filter_append, List.length_append, ← canonRank]
  cases h : isCanon w c <;> simp [h]

private theorem canonRank_mono (w : List Bool) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    canonRank w c₁ ≤ canonRank w c₂ := by
  induction c₂ with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have := ih (Nat.lt_succ_iff.mp hlt)
      rw [canonRank_succ]; cases isCanon w m <;> simp <;> omega

private theorem canonRank_lt_of_lt_of_isCanon {w : List Bool} {c₁ c₂ : ℕ} (hlt : c₁ < c₂)
    (hc₁ : isCanon w c₁ = true) : canonRank w c₁ < canonRank w c₂ := by
  have h1 : canonRank w (c₁ + 1) = canonRank w c₁ + 1 := by rw [canonRank_succ, hc₁]; rfl
  have h2 := canonRank_mono w (show c₁ + 1 ≤ c₂ by omega); omega

private theorem canonRank_lt_numCanon {w : List Bool} {c : ℕ} (hc : isCanon w c = true) :
    canonRank w c < numCanon w :=
  canonRank_lt_of_lt_of_isCanon (lt_length_of_isCanon hc) hc

/-- Every encoded formula has at least one canonical subformula rank. -/
theorem numCanon_encodeFormula_pos (φ : Formula ℕ) : 0 < numCanon (encodeFormula φ) := by
  have := canonRank_lt_numCanon (isCanon_zero_encodeFormula φ); omega

private lemma exists_canon_of_lt_canonRank (w : List Bool) (m : ℕ) :
    ∀ r < canonRank w m, ∃ c < m, isCanon w c = true ∧ canonRank w c = r := by
  induction m with
  | zero => intro _ hr; simp [canonRank] at hr
  | succ m ih =>
    intro r hr; rw [canonRank_succ] at hr
    cases hm : isCanon w m
    · rw [hm, Bool.cond_false, Nat.add_zero] at hr
      obtain ⟨c, hc, hcan, hrank⟩ := ih r hr; exact ⟨c, by omega, hcan, hrank⟩
    · rw [hm, Bool.cond_true] at hr
      rcases Nat.lt_or_eq_of_le (show r ≤ canonRank w m by omega) with hlt | rfl
      · obtain ⟨c, hc, hcan, hrank⟩ := ih r hlt; exact ⟨c, by omega, hcan, hrank⟩
      · exact ⟨m, Nat.lt_succ_self m, hm, rfl⟩

private theorem nthCanon_spec {w : List Bool} {r : ℕ} (hr : r < numCanon w) :
    nthCanon w r < w.length ∧ isCanon w (nthCanon w r) = true ∧
      canonRank w (nthCanon w r) = r := by
  obtain ⟨c, hclt, hcan, hrank⟩ := exists_canon_of_lt_canonRank w w.length r hr
  have hex : ∃ j < w.length, (isCanon w j && decide (canonRank w j = r)) = true :=
    ⟨c, hclt, by simp [hcan, hrank]⟩
  have hspec := findFirst_spec hex; rw [← nthCanon] at hspec
  obtain ⟨hlt, htrue, _⟩ := hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
  exact ⟨hlt, htrue.1, htrue.2⟩

private theorem nthCanon_canonRank {w : List Bool} {c : ℕ} (hc : isCanon w c = true) :
    nthCanon w (canonRank w c) = c := by
  obtain ⟨_, hcan', hrank'⟩ := nthCanon_spec (canonRank_lt_numCanon hc)
  rcases lt_trichotomy (nthCanon w (canonRank w c)) c with hlt | heq | hgt
  · have := canonRank_lt_of_lt_of_isCanon hlt hcan'; omega
  · exact heq
  · have := canonRank_lt_of_lt_of_isCanon hgt hc; omega

private theorem nthCanon_zero_encodeFormula (φ : Formula ℕ) :
    nthCanon (encodeFormula φ) 0 = 0 := by
  have h0 : canonRank (encodeFormula φ) 0 = 0 := rfl
  simpa [h0] using nthCanon_canonRank (isCanon_zero_encodeFormula φ)

/-- The `r`-th canonical subformula of `φ` (`0 ≤ r < numCanon (encodeFormula φ)`). -/
def formAt (φ : Formula ℕ) (r : ℕ) : Formula ℕ :=
  decodeOffset (encodeFormula φ) (nthCanon (encodeFormula φ) r)

/-- Canonical rank `0` always decodes to the root formula `φ`. -/
@[simp] theorem formAt_zero (φ : Formula ℕ) : formAt φ 0 = φ := by
  rw [formAt, nthCanon_zero_encodeFormula]
  exact decodeOffset_of_eq_append (pre := []) (post := []) (by simp)

/-- Every canonical rank `r < numCanon (encodeFormula φ)` decodes to a subformula of `φ`. -/
theorem formAt_mem_subformulas {φ : Formula ℕ} {r : ℕ} (hr : r < numCanon (encodeFormula φ)) :
    formAt φ r ∈ φ.subformulas := by
  obtain ⟨_, hcan, _⟩ := nthCanon_spec hr
  obtain ⟨ψ, hψ, pre, post, heq, hlen, _⟩ :=
    (isSubformOffset_encodeFormula_iff φ _).mp (isSubformOffset_of_isCanon hcan)
  rw [formAt, ← hlen, decodeOffset_of_eq_append heq]; exact hψ

/-- Injectivity of `formAt φ` across canonical ranks `< numCanon (encodeFormula φ)`. -/
theorem formAt_inj {φ : Formula ℕ} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < numCanon (encodeFormula φ)) (hr₂ : r₂ < numCanon (encodeFormula φ))
    (heq : formAt φ r₁ = formAt φ r₂) : r₁ = r₂ := by
  obtain ⟨_, hcan₁, hrank₁⟩ := nthCanon_spec hr₁
  obtain ⟨_, hcan₂, hrank₂⟩ := nthCanon_spec hr₂
  rw [← hrank₁, ← hrank₂, decodeOffset_inj_on_isCanon hcan₁ hcan₂ heq]

/-- Surjectivity of `formAt φ` onto `φ.subformulas`. -/
theorem exists_rank_eq_of_mem_subformulas {φ ψ : Formula ℕ} (hψ : ψ ∈ φ.subformulas) :
    ∃ r < numCanon (encodeFormula φ), formAt φ r = ψ := by
  obtain ⟨pre, post, heq, hmod⟩ := exists_subformOffset_of_mem_subformulas hψ
  have hoff : isSubformOffset (encodeFormula φ) pre.length = true :=
    (isSubformOffset_encodeFormula_iff φ pre.length).mpr ⟨ψ, hψ, pre, post, heq, rfl, hmod⟩
  obtain ⟨_, hcan, hdec⟩ := canonOffset_spec hoff
  refine ⟨canonRank (encodeFormula φ) (canonOffset (encodeFormula φ) pre.length),
    canonRank_lt_numCanon hcan, ?_⟩
  rw [formAt, nthCanon_canonRank hcan, hdec, decodeOffset_of_eq_append heq]

/-- The number of canonical subformula offsets in `encodeFormula φ` equals
`φ.subformulas.card`. -/
@[simp] theorem numCanon_encodeFormula (φ : Formula ℕ) :
    numCanon (encodeFormula φ) = φ.subformulas.card := by
  classical
  refine Finset.card_bij (s := Finset.range (numCanon (encodeFormula φ))) (t := φ.subformulas)
    (fun r _ ↦ formAt φ r)
    (fun r hr ↦ formAt_mem_subformulas (Finset.mem_range.mp hr))
    (fun r₁ hr₁ r₂ hr₂ heq ↦ formAt_inj (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) heq)
    (fun ψ hψ ↦ by
      obtain ⟨r, hr, rfl⟩ := exists_rank_eq_of_mem_subformulas hψ
      exact ⟨r, Finset.mem_range.mpr hr, rfl⟩) |>.symm.trans (Finset.card_range _) |>.symm

private theorem formAt_rankOfOffset {φ : Formula ℕ} {i : ℕ}
    (hi : isSubformOffset (encodeFormula φ) i = true) :
    rankOfOffset (encodeFormula φ) i < numCanon (encodeFormula φ) ∧
      formAt φ (rankOfOffset (encodeFormula φ) i) = decodeOffset (encodeFormula φ) i := by
  obtain ⟨_, hcan, hdec⟩ := canonOffset_spec hi
  exact ⟨canonRank_lt_numCanon hcan, by rw [formAt, rankOfOffset, nthCanon_canonRank hcan, hdec]⟩

/-! ### 4. Rank-Level Constructor Tests and Child-Rank Operations -/

/-- Tests whether canonical subformula rank `r` in `w` has outermost constructor $\bot$. -/
def isBotRank (w : List Bool) (r : ℕ) : Bool :=
  !w.getD (nthCanon w r + 1) false && !w.getD (nthCanon w r + 2) false
/-- Tests whether canonical subformula rank `r` in `w` has outermost constructor $\Box$. -/
def isBoxRank (w : List Bool) (r : ℕ) : Bool :=
  !w.getD (nthCanon w r + 1) false && w.getD (nthCanon w r + 2) false
/-- Tests whether canonical subformula rank `r` in `w` has outermost constructor $\to$. -/
def isImpRank (w : List Bool) (r : ℕ) : Bool :=
  w.getD (nthCanon w r + 1) false && !w.getD (nthCanon w r + 2) false
/-- Tests whether canonical subformula rank `r` in `w` is an atomic variable $p$. -/
def isVarRank (w : List Bool) (r : ℕ) : Bool :=
  w.getD (nthCanon w r + 1) false && w.getD (nthCanon w r + 2) false
/-- Immediate subformula rank of $\psi$ when rank `r` represents $\Box \psi$. -/
def boxSubRank (w : List Bool) (r : ℕ) : ℕ := rankOfOffset w (nthCanon w r + 3)
/-- Left subformula rank of $\psi_1$ when rank `r` represents $\psi_1 \to \psi_2$. -/
def impLeftRank (w : List Bool) (r : ℕ) : ℕ := rankOfOffset w (nthCanon w r + 3)
/-- Right subformula rank of $\psi_2$ when rank `r` represents $\psi_1 \to \psi_2$. -/
def impRightRank (w : List Bool) (r : ℕ) : ℕ := rankOfOffset w (subformEnd w (nthCanon w r + 3))

private lemma rank_decomp {φ : Formula ℕ} {r : ℕ} (hr : r < numCanon (encodeFormula φ)) :
    ∃ pre post : List Bool,
      encodeFormula φ = pre ++ encodeFormula (formAt φ r) ++ post ∧
        pre.length = nthCanon (encodeFormula φ) r ∧
        (nthCanon (encodeFormula φ) r) % 3 = 0 := by
  obtain ⟨_, hcan, _⟩ := nthCanon_spec hr
  obtain ⟨ψ, _, pre, post, heq, hlen, hmod⟩ :=
    (isSubformOffset_encodeFormula_iff φ _).mp (isSubformOffset_of_isCanon hcan)
  have hd : formAt φ r = ψ := by rw [formAt, ← hlen, decodeOffset_of_eq_append heq]
  rw [hd]; exact ⟨pre, post, heq, hlen, hmod⟩

private lemma getD_header {w pre post : List Bool} {ψ : Formula ℕ}
    (hw : w = pre ++ encodeFormula ψ ++ post) (k : ℕ) (hk : k < 3) :
    w.getD (pre.length + k) false = (encodeFormula ψ).getD k false := by
  have := three_le_length_encodeFormula ψ
  rw [hw]; exact getD_append_mid pre (encodeFormula ψ) post (by omega)

/-- Characterization of `isBotRank` on `encodeFormula φ`. -/
theorem isBotRank_encodeFormula_iff {φ : Formula ℕ} {r : ℕ}
    (hr : r < numCanon (encodeFormula φ)) :
    isBotRank (encodeFormula φ) r = true ↔ formAt φ r = .bot := by
  obtain ⟨pre, post, heq, hlen, _⟩ := rank_decomp hr
  rw [isBotRank, ← hlen, getD_header heq 1 (by decide), getD_header heq 2 (by decide)]
  cases formAt φ r <;> simp

/-- Characterization of `isVarRank` on `encodeFormula φ`. -/
theorem isVarRank_encodeFormula_iff {φ : Formula ℕ} {r : ℕ}
    (hr : r < numCanon (encodeFormula φ)) :
    isVarRank (encodeFormula φ) r = true ↔ ∃ p : ℕ, formAt φ r = .var p := by
  obtain ⟨pre, post, heq, hlen, _⟩ := rank_decomp hr
  rw [isVarRank, ← hlen, getD_header heq 1 (by decide), getD_header heq 2 (by decide)]
  cases formAt φ r <;> simp

/-- Characterization of `isBoxRank` on `encodeFormula φ`. -/
theorem isBoxRank_encodeFormula_iff {φ : Formula ℕ} {r : ℕ}
    (hr : r < numCanon (encodeFormula φ)) :
    isBoxRank (encodeFormula φ) r = true ↔ ∃ ψ : Formula ℕ, formAt φ r = ψ.box := by
  obtain ⟨pre, post, heq, hlen, _⟩ := rank_decomp hr
  rw [isBoxRank, ← hlen, getD_header heq 1 (by decide), getD_header heq 2 (by decide)]
  cases formAt φ r <;> simp

/-- Characterization of `isImpRank` on `encodeFormula φ`. -/
theorem isImpRank_encodeFormula_iff {φ : Formula ℕ} {r : ℕ}
    (hr : r < numCanon (encodeFormula φ)) :
    isImpRank (encodeFormula φ) r = true ↔ ∃ ψ₁ ψ₂ : Formula ℕ, formAt φ r = ψ₁.imp ψ₂ := by
  obtain ⟨pre, post, heq, hlen, _⟩ := rank_decomp hr
  rw [isImpRank, ← hlen, getD_header heq 1 (by decide), getD_header heq 2 (by decide)]
  cases formAt φ r <;> simp

/-- Immediate subformula recovery for `boxSubRank` when `formAt φ r = ψ.box`. -/
theorem boxSubRank_spec {φ ψ : Formula ℕ} {r : ℕ} (hr : r < numCanon (encodeFormula φ))
    (hbox : formAt φ r = ψ.box) :
    boxSubRank (encodeFormula φ) r < numCanon (encodeFormula φ) ∧
      formAt φ (boxSubRank (encodeFormula φ) r) = ψ := by
  obtain ⟨pre, post, heq, hlen, hmod⟩ := rank_decomp hr
  rw [hbox, encodeFormula_box] at heq
  have heq' : encodeFormula φ = (pre ++ [true, false, true]) ++ encodeFormula ψ ++ post := by
    simpa [List.append_assoc] using heq
  have hpre' : (pre ++ [true, false, true]).length = nthCanon (encodeFormula φ) r + 3 := by
    rw [List.length_append, hlen]; rfl
  have hψ_mem : ψ ∈ φ.subformulas :=
    Formula.mem_subformulas_trans (Formula.mem_subformulas_box_self ψ)
      (hbox ▸ formAt_mem_subformulas hr)
  have hoff : isSubformOffset (encodeFormula φ) (nthCanon (encodeFormula φ) r + 3) = true :=
    (isSubformOffset_encodeFormula_iff φ _).mpr
      ⟨ψ, hψ_mem, pre ++ [true, false, true], post, heq', hpre', by omega⟩
  obtain ⟨hlt, hform⟩ := formAt_rankOfOffset hoff
  have hdec := decodeOffset_of_eq_append heq'; rw [hpre'] at hdec
  exact ⟨hlt, hform.trans hdec⟩

/-- Left and right immediate subformula recovery for `impLeftRank` and `impRightRank`. -/
theorem impSubRanks_spec {φ ψ₁ ψ₂ : Formula ℕ} {r : ℕ} (hr : r < numCanon (encodeFormula φ))
    (himp : formAt φ r = ψ₁.imp ψ₂) :
    impLeftRank (encodeFormula φ) r < numCanon (encodeFormula φ) ∧
      formAt φ (impLeftRank (encodeFormula φ) r) = ψ₁ ∧
      impRightRank (encodeFormula φ) r < numCanon (encodeFormula φ) ∧
      formAt φ (impRightRank (encodeFormula φ) r) = ψ₂ := by
  obtain ⟨pre, post, heq, hlen, hmod⟩ := rank_decomp hr
  rw [himp, encodeFormula_imp] at heq
  have heq₁ : encodeFormula φ =
      (pre ++ [true, true, false]) ++ encodeFormula ψ₁ ++ (encodeFormula ψ₂ ++ post) := by
    simpa [List.append_assoc] using heq
  have hpre₁ : (pre ++ [true, true, false]).length = nthCanon (encodeFormula φ) r + 3 := by
    rw [List.length_append, hlen]; rfl
  have hmem_imp := himp ▸ formAt_mem_subformulas hr
  have hψ₁_mem : ψ₁ ∈ φ.subformulas :=
    Formula.mem_subformulas_trans (Formula.left_mem_subformulas_imp ψ₁ ψ₂) hmem_imp
  have hψ₂_mem : ψ₂ ∈ φ.subformulas :=
    Formula.mem_subformulas_trans (Formula.right_mem_subformulas_imp ψ₁ ψ₂) hmem_imp
  have hoff₁ : isSubformOffset (encodeFormula φ) (nthCanon (encodeFormula φ) r + 3) = true :=
    (isSubformOffset_encodeFormula_iff φ _).mpr
      ⟨ψ₁, hψ₁_mem, pre ++ [true, true, false], encodeFormula ψ₂ ++ post, heq₁, hpre₁, by omega⟩
  obtain ⟨hlt₁, hform₁⟩ := formAt_rankOfOffset hoff₁
  have hdec₁ := decodeOffset_of_eq_append heq₁; rw [hpre₁] at hdec₁
  have hend : subformEnd (encodeFormula φ) (nthCanon (encodeFormula φ) r + 3) =
      (pre ++ [true, true, false] ++ encodeFormula ψ₁).length := by
    have hse := subformEnd_of_eq_append heq₁ (by rw [hpre₁]; omega)
    rw [hpre₁] at hse; rw [hse, List.length_append, hpre₁]
  have heq₂ : encodeFormula φ =
      (pre ++ [true, true, false] ++ encodeFormula ψ₁) ++ encodeFormula ψ₂ ++ post := by
    simpa [List.append_assoc] using heq
  have hL₁_mod := length_encodeFormula_mod_three ψ₁
  have hoff₂ : isSubformOffset (encodeFormula φ)
      (subformEnd (encodeFormula φ) (nthCanon (encodeFormula φ) r + 3)) = true :=
    (isSubformOffset_encodeFormula_iff φ _).mpr
      ⟨ψ₂, hψ₂_mem, pre ++ [true, true, false] ++ encodeFormula ψ₁, post, heq₂, hend.symm, by
        rw [hend, List.length_append, hpre₁]; omega⟩
  obtain ⟨hlt₂, hform₂⟩ := formAt_rankOfOffset hoff₂
  have hdec₂ := decodeOffset_of_eq_append heq₂; rw [← hend] at hdec₂
  exact ⟨hlt₁, hform₁.trans hdec₁, hlt₂, hform₂.trans hdec₂⟩

/-! ### 5. Pointwise `ComputableInPolyTime` Combinators and Poly-Time Rank Primitives -/

section PolyCombinators

variable {α αΓ : Type} {ea : α → List αΓ}

/-- Constant unary natural number in `ComputableInPolyTime`. -/
theorem poly_nat [Finite αΓ] (c : ℕ) : ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
  computableInPolyTime_const ea unaryUnit c
/-- Constant Boolean in `ComputableInPolyTime`. -/
theorem poly_bool [Finite αΓ] (b : Bool) : ComputableInPolyTime ea encodeBool (fun _ ↦ b) :=
  computableInPolyTime_const ea encodeBool b
/-- Constant `List Bool` in `ComputableInPolyTime`. -/
theorem poly_bits [Finite αΓ] (bs : List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ bs) :=
  computableInPolyTime_const ea (id : List Bool → List Bool) bs
/-- Pointwise unary addition in `ComputableInPolyTime`. -/
theorem poly_add {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
/-- Pointwise unary multiplication in `ComputableInPolyTime`. -/
theorem poly_mul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
/-- Pointwise unary truncated subtraction in `ComputableInPolyTime`. -/
theorem poly_sub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
/-- Pointwise unary integer division in `ComputableInPolyTime`. -/
theorem poly_div {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
/-- Pointwise unary remainder in `ComputableInPolyTime`. -/
theorem poly_mod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
/-- Pointwise unary `≤` test in `ComputableInPolyTime`. -/
theorem poly_le {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
/-- Pointwise unary `<` test in `ComputableInPolyTime`. -/
theorem poly_lt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
/-- Pointwise unary `=` test in `ComputableInPolyTime`. -/
theorem poly_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
/-- Pointwise `List Bool` length in `ComputableInPolyTime`. -/
theorem poly_len {f : α → List Bool} (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
/-- Pointwise `List.getD` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_getD {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD
/-- Pointwise `List.set` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_set {f : α → List Bool} {i : α → ℕ} {b : α → Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).set (i x) (b x)) :=
  ((hf.prodMk hi).prodMk hb).comp computableInPolyTime_list_set
/-- Pointwise `List.append` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_append {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
/-- Pointwise `List.cons` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_cons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
/-- Pointwise `List.replicate` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_replicate {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

/-- Pointwise `List.drop` on `List Bool` in `ComputableInPolyTime`. -/
theorem poly_drop [Finite αΓ] {f : α → List Bool} {k : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).drop (k x)) := by
  have h1 := computableInPolyTime_fst ea unaryUnit
  have hbit := poly_getD (h1.comp hf)
    (poly_add (h1.comp hk) (computableInPolyTime_snd ea unaryUnit))
  refine ((poly_sub (poly_len hf) hk).build_bool_list hbit).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi₁
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k x + i < (f x).length by omega)]

/-- Pointwise `findFirst` in `ComputableInPolyTime`. -/
theorem poly_findFirst [Finite αΓ] {B : α → ℕ} {P : α → ℕ → Bool}
    (hB : ComputableInPolyTime ea unaryUnit B)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun q ↦ P q.1 q.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ findFirst (B x) (P x)) := by
  cases nonempty_fintype αΓ
  let enc1 := encodeProdList ea unaryUnit
  exact hB.count_lt ((poly_add (computableInPolyTime_snd ea unaryUnit) (poly_nat 1)).forall_lt
    (((((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst ea unaryUnit)).prodMk
        (computableInPolyTime_snd enc1 unaryUnit)).comp hP).not))

end PolyCombinators

/-- Identity encoding on `List Bool`. -/
abbrev encBits : List Bool → List Bool := id
/-- Product encoding on `List Bool × ℕ`. -/
abbrev encBitsNat : List Bool × ℕ → List (Bool ⊕ Unit) := encodeProdList encBits unaryUnit
/-- Product encoding on `(List Bool × ℕ) × ℕ`. -/
abbrev encBitsNat2 : (List Bool × ℕ) × ℕ → List ((Bool ⊕ Unit) ⊕ Unit) :=
  encodeProdList encBitsNat unaryUnit

private theorem computableInPolyTime_isSubformOffset :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isSubformOffset p.1 p.2) := by
  have hw := computableInPolyTime_fst encBits unaryUnit
  have hi := computableInPolyTime_snd encBits unaryUnit
  exact ((poly_lt hi (poly_len hw)).and (poly_eq (poly_mod hi (poly_nat 3)) (poly_nat 0))).and
    (poly_getD hw hi)

private theorem computableInPolyTime_needListStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encBitsNat2 unaryUnit) encBits) encBits needListStep := by
  let enc3 := encodeProdList encBitsNat2 unaryUnit
  let enc4 := encodeProdList enc3 encBits
  have hp1 := computableInPolyTime_fst enc3 encBits
  have hacc := computableInPolyTime_snd enc3 encBits
  have hp11 := hp1.comp (computableInPolyTime_fst encBitsNat2 unaryUnit)
  have hj := hp1.comp (computableInPolyTime_snd encBitsNat2 unaryUnit)
  have hp111 := hp11.comp (computableInPolyTime_fst encBitsNat unaryUnit)
  have hw := hp111.comp (computableInPolyTime_fst encBits unaryUnit)
  have hq3 := poly_mul (poly_nat 3) (poly_add (hp111.comp
    (computableInPolyTime_snd encBits unaryUnit)) hj)
  have hb0 := poly_getD hw hq3
  have hb1 := poly_getD hw (poly_add hq3 (poly_nat 1))
  have hb2 := poly_getD hw (poly_add hq3 (poly_nat 2))
  exact ComputableInPolyTime.ite (hacc.comp computableInPolyTime_list_headD).not (poly_bits [])
    (ComputableInPolyTime.ite (((hb0.and hb1.not).and hb2.not).or (hb0.not.and hb2))
      (hacc.comp computableInPolyTime_list_tail)
      (ComputableInPolyTime.ite ((hb0.and hb1).and hb2.not)
        (poly_cons (poly_bool true) hacc) hacc))

private theorem computableInPolyTime_subformBlockLen :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ subformBlockLen p.1 p.2) := by
  have hw1 := computableInPolyTime_fst encBits unaryUnit
  have hs := computableInPolyTime_snd encBitsNat unaryUnit
  have hiter := hs.iterate_unary (poly_bits [true]) computableInPolyTime_needListStep
    (Polynomial.X + Polynomial.C 1) fun ⟨⟨w, q₀⟩, s⟩ j _ ↦ by
      rw [iterUnary_needListStep, List.length_replicate]
      have := needSeqAux_le_add w q₀ j 1
      simp only [encBitsNat, encBits, length_encodeProdList, id_eq, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  exact (poly_len hw1).count_lt (hiter.comp computableInPolyTime_list_headD)

/-- `subformEnd` is computable in polynomial time. -/
theorem computableInPolyTime_subformEnd :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ subformEnd p.1 p.2) := by
  have hw := computableInPolyTime_fst encBits unaryUnit
  have hi := computableInPolyTime_snd encBits unaryUnit
  exact poly_add hi (poly_mul (poly_nat 3)
    ((hw.prodMk (poly_div hi (poly_nat 3))).comp computableInPolyTime_subformBlockLen))

private theorem computableInPolyTime_sliceEq :
    ComputableInPolyTime encBitsNat2 encodeBool (fun p ↦ sliceEq p.1.1 p.1.2 p.2) := by
  have hp1 := computableInPolyTime_fst encBitsNat unaryUnit
  have hj := computableInPolyTime_snd encBitsNat unaryUnit
  have hw := hp1.comp (computableInPolyTime_fst encBits unaryUnit)
  have hi := hp1.comp (computableInPolyTime_snd encBits unaryUnit)
  have hbli := (hw.prodMk (poly_div hi (poly_nat 3))).comp computableInPolyTime_subformBlockLen
  have hblj := (hw.prodMk (poly_div hj (poly_nat 3))).comp computableInPolyTime_subformBlockLen
  have hp3 := computableInPolyTime_fst encBitsNat2 unaryUnit
  have hr := computableInPolyTime_snd encBitsNat2 unaryUnit
  have hbit := (poly_getD (hp3.comp hw) (poly_add (hp3.comp hi) hr)).beq_bool
    (poly_getD (hp3.comp hw) (poly_add (hp3.comp hj) hr))
  exact (poly_eq hbli hblj).and ((poly_mul (poly_nat 3) hbli).forall_lt hbit)

/-- `canonOffset` is computable in polynomial time. -/
theorem computableInPolyTime_canonOffset :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ canonOffset p.1 p.2) := by
  have hw := computableInPolyTime_fst encBits unaryUnit
  have hp1 := computableInPolyTime_fst encBitsNat unaryUnit
  have hj := computableInPolyTime_snd encBitsNat unaryUnit
  have hwj := (hp1.comp hw).prodMk hj
  exact poly_findFirst (poly_len hw)
    ((hwj.comp computableInPolyTime_isSubformOffset).and
      ((hwj.prodMk (hp1.comp (computableInPolyTime_snd encBits unaryUnit))).comp
        computableInPolyTime_sliceEq))

private theorem computableInPolyTime_isCanon :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isCanon p.1 p.2) := by
  have hc := computableInPolyTime_snd encBits unaryUnit
  have hp1 := computableInPolyTime_fst encBitsNat unaryUnit
  have hwj := (hp1.comp (computableInPolyTime_fst encBits unaryUnit)).prodMk
    (computableInPolyTime_snd encBitsNat unaryUnit)
  exact computableInPolyTime_isSubformOffset.and (hc.forall_lt
    (((hwj.comp computableInPolyTime_isSubformOffset).and
      ((hwj.prodMk (hp1.comp hc)).comp computableInPolyTime_sliceEq)).not))

private theorem computableInPolyTime_canonRank :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ canonRank p.1 p.2) :=
  (computableInPolyTime_snd encBits unaryUnit).count_lt
    ((((computableInPolyTime_fst encBitsNat unaryUnit).comp
      (computableInPolyTime_fst encBits unaryUnit)).prodMk
        (computableInPolyTime_snd encBitsNat unaryUnit)).comp computableInPolyTime_isCanon)

/-- `numCanon` is computable in polynomial time. -/
theorem computableInPolyTime_numCanon : ComputableInPolyTime encBits unaryUnit numCanon :=
  ((computableInPolyTime_id encBits).prodMk
    (computableInPolyTime_length encBits)).comp computableInPolyTime_canonRank

/-- `nthCanon` is computable in polynomial time. -/
theorem computableInPolyTime_nthCanon :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ nthCanon p.1 p.2) := by
  have hw := computableInPolyTime_fst encBits unaryUnit
  have hp1 := computableInPolyTime_fst encBitsNat unaryUnit
  have hwc := (hp1.comp hw).prodMk (computableInPolyTime_snd encBitsNat unaryUnit)
  exact poly_findFirst (poly_len hw)
    ((hwc.comp computableInPolyTime_isCanon).and
      (poly_eq (hwc.comp computableInPolyTime_canonRank)
        (hp1.comp (computableInPolyTime_snd encBits unaryUnit))))

private theorem computableInPolyTime_rankOfOffset :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ rankOfOffset p.1 p.2) :=
  ((computableInPolyTime_fst encBits unaryUnit).prodMk
    computableInPolyTime_canonOffset).comp computableInPolyTime_canonRank

/-- `isBotRank` is computable in polynomial time. -/
theorem computableInPolyTime_isBotRank :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isBotRank p.1 p.2) :=
  (poly_getD (computableInPolyTime_fst encBits unaryUnit)
    (poly_add computableInPolyTime_nthCanon (poly_nat 1))).not.and
    (poly_getD (computableInPolyTime_fst encBits unaryUnit)
      (poly_add computableInPolyTime_nthCanon (poly_nat 2))).not

/-- `isBoxRank` is computable in polynomial time. -/
theorem computableInPolyTime_isBoxRank :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isBoxRank p.1 p.2) :=
  (poly_getD (computableInPolyTime_fst encBits unaryUnit)
    (poly_add computableInPolyTime_nthCanon (poly_nat 1))).not.and
    (poly_getD (computableInPolyTime_fst encBits unaryUnit)
      (poly_add computableInPolyTime_nthCanon (poly_nat 2)))

/-- `isImpRank` is computable in polynomial time. -/
theorem computableInPolyTime_isImpRank :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isImpRank p.1 p.2) :=
  (poly_getD (computableInPolyTime_fst encBits unaryUnit)
    (poly_add computableInPolyTime_nthCanon (poly_nat 1))).and
    (poly_getD (computableInPolyTime_fst encBits unaryUnit)
      (poly_add computableInPolyTime_nthCanon (poly_nat 2))).not

/-- `isVarRank` is computable in polynomial time. -/
theorem computableInPolyTime_isVarRank :
    ComputableInPolyTime encBitsNat encodeBool (fun p ↦ isVarRank p.1 p.2) :=
  (poly_getD (computableInPolyTime_fst encBits unaryUnit)
    (poly_add computableInPolyTime_nthCanon (poly_nat 1))).and
    (poly_getD (computableInPolyTime_fst encBits unaryUnit)
      (poly_add computableInPolyTime_nthCanon (poly_nat 2)))

/-- `boxSubRank` is computable in polynomial time. -/
theorem computableInPolyTime_boxSubRank :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ boxSubRank p.1 p.2) :=
  ((computableInPolyTime_fst encBits unaryUnit).prodMk
    (poly_add computableInPolyTime_nthCanon (poly_nat 3))).comp computableInPolyTime_rankOfOffset

/-- `impLeftRank` is computable in polynomial time. -/
theorem computableInPolyTime_impLeftRank :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ impLeftRank p.1 p.2) :=
  computableInPolyTime_boxSubRank

/-- `impRightRank` is computable in polynomial time. -/
theorem computableInPolyTime_impRightRank :
    ComputableInPolyTime encBitsNat unaryUnit (fun p ↦ impRightRank p.1 p.2) :=
  ((computableInPolyTime_fst encBits unaryUnit).prodMk
    (((computableInPolyTime_fst encBits unaryUnit).prodMk
      (poly_add computableInPolyTime_nthCanon (poly_nat 3))).comp computableInPolyTime_subformEnd)
  ).comp computableInPolyTime_rankOfOffset

end Papers.arxiv_2606_03484
