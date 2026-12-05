module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2607_08181.MuCalculus
public import Papers.arxiv_2607_08181.NNF

import Mathlib.Data.Nat.Pairing

/-!
# Primitive-Recursive Encodings and Validity Checking for `L_μ` and `NNF`

Provides canonical `Nat.pair`-based `Primcodable` instances for `Formula α Var` and `NNF α Var`,
constructor encoding equations, and primitive-recursive syntactic validity checking
(`formulaIsValidBool` for `WellFormed ∧ IsClosed`).

## Main definitions

* `encodeFormula`, `decodeFormula`, `instEncodableFormula`, `instPrimcodableFormula`: canonical
  Gödel numbering and `Primcodable` instance for `Formula α Var`.
* `encodeNNF`, `decodeNNF`, `instEncodableNNF`, `instPrimcodableNNF`: canonical Gödel numbering
  and `Primcodable` instance for `NNF α Var`.
* `formulaIsValidBool`: decidable syntactic check for `φ.WellFormed ∧ φ.IsClosed`.

## Main results

* `formulaIsValidBool_eq_true_iff`, `primrec_formulaIsValidBool`: correctness and primitive
  recursiveness of syntactic validity checking.
* `primrec_formula_neg`: primitive recursiveness of `Formula.neg`.
-/

public section

namespace Papers.arxiv_2607_08181

universe u v

variable {α : Type u} {Var : Type v}

/-- Pairing-descent bounds used across Gödel-code recursions. -/
theorem unpair_lt_add_two (k : ℕ) :
    k.unpair.2 < k + 2 ∧ k.unpair.2.unpair.1 < k + 2 ∧ k.unpair.2.unpair.2 < k + 2 := by
  have hp : k.unpair.2 < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
  exact ⟨hp, lt_of_le_of_lt (Nat.unpair_left_le k.unpair.2) hp,
    lt_of_le_of_lt (Nat.unpair_right_le k.unpair.2) hp⟩

/-! ### `Primcodable` Instances for `Formula` and `NNF` -/

/-- Canonical `Nat.pair`-based Gödel numbering of `Formula α Var`. -/
def encodeFormula [Encodable α] [Encodable Var] : Formula α Var → ℕ
  | .bot => 0
  | .top => 1
  | .atom a => 2 + Nat.pair 0 (Encodable.encode a)
  | .or φ ψ => 2 + Nat.pair 1 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | .and φ ψ => 2 + Nat.pair 2 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | .neg φ => 2 + Nat.pair 3 (encodeFormula φ)
  | .next φ => 2 + Nat.pair 4 (encodeFormula φ)
  | .var X => 2 + Nat.pair 5 (Encodable.encode X)
  | .fp .mu X φ => 2 + Nat.pair 6 (Nat.pair (Encodable.encode X) (encodeFormula φ))
  | .fp .nu X φ => 2 + Nat.pair 7 (Nat.pair (Encodable.encode X) (encodeFormula φ))

/-- Canonical partial inverse of `encodeFormula` using `Encodable.decode₂`. -/
def decodeFormula [Encodable α] [Encodable Var] : ℕ → Option (Formula α Var)
  | 0 => some .bot
  | 1 => some .top
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 0 => match Encodable.decode₂ α p with
      | some a => some (.atom a)
      | none => none
    | 1 => match decodeFormula p.unpair.1, decodeFormula p.unpair.2 with
      | some φ, some ψ => some (.or φ ψ)
      | _, _ => none
    | 2 => match decodeFormula p.unpair.1, decodeFormula p.unpair.2 with
      | some φ, some ψ => some (.and φ ψ)
      | _, _ => none
    | 3 => match decodeFormula p with
      | some φ => some (.neg φ)
      | none => none
    | 4 => match decodeFormula p with
      | some φ => some (.next φ)
      | none => none
    | 5 => match Encodable.decode₂ Var p with
      | some X => some (.var X)
      | none => none
    | 6 => match Encodable.decode₂ Var p.unpair.1, decodeFormula p.unpair.2 with
      | some X, some φ => some (.fp .mu X φ)
      | _, _ => none
    | 7 => match Encodable.decode₂ Var p.unpair.1, decodeFormula p.unpair.2 with
      | some X, some φ => some (.fp .nu X φ)
      | _, _ => none
    | _ => none
termination_by n => n

theorem decodeFormula_encodeFormula [Encodable α] [Encodable Var] (φ : Formula α Var) :
    decodeFormula (encodeFormula φ) = some φ := by
  induction φ with
  | bot => simp [encodeFormula, decodeFormula]
  | top => simp [encodeFormula, decodeFormula]
  | atom a =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, Encodable.decode₂_encode]
  | or φ ψ ih1 ih2 =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, ih1, ih2]
  | and φ ψ ih1 ih2 =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, ih1, ih2]
  | neg φ ih =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, ih]
  | next φ ih =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, ih]
  | var X =>
    rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
    simp [Nat.unpair_pair, Encodable.decode₂_encode]
  | fp σ X φ ih =>
    cases σ <;>
    · rw [encodeFormula, Nat.add_comm]; unfold decodeFormula
      simp [Nat.unpair_pair, Encodable.decode₂_encode, ih]

private lemma encodeFormula_of_decodeFormula [Encodable α] [Encodable Var] :
    ∀ (n : ℕ) (φ : Formula α Var), decodeFormula n = some φ → encodeFormula φ = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ h
    match n with
    | 0 => simp only [decodeFormula, Option.some.injEq] at h; subst h; rfl
    | 1 => simp only [decodeFormula, Option.some.injEq] at h; subst h; rfl
    | k + 2 =>
      unfold decodeFormula at h
      dsimp only at h
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      match htag : k.unpair.1 with
      | 0 =>
        rw [htag] at h
        cases ha : Encodable.decode₂ α k.unpair.2 with
        | none => rw [ha] at h; cases h
        | some a =>
          rw [ha] at h; cases h
          have ha' : Encodable.encode a = k.unpair.2 := Encodable.mem_decode₂.mp ha
          simp only [encodeFormula, ha', ← htag, Nat.pair_unpair, Nat.add_comm]
      | 1 =>
        rw [htag] at h
        cases h1 : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.1 with
        | none => rw [h1] at h; cases h
        | some ψ₁ =>
          cases h2 : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [h1, h2] at h; cases h
          | some ψ₂ =>
            rw [h1, h2] at h; cases h
            rw [encodeFormula, ih _ hp1 _ h1, ih _ hp2 _ h2, Nat.pair_unpair, ← htag,
              Nat.pair_unpair, Nat.add_comm]
      | 2 =>
        rw [htag] at h
        cases h1 : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.1 with
        | none => rw [h1] at h; cases h
        | some ψ₁ =>
          cases h2 : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [h1, h2] at h; cases h
          | some ψ₂ =>
            rw [h1, h2] at h; cases h
            rw [encodeFormula, ih _ hp1 _ h1, ih _ hp2 _ h2, Nat.pair_unpair, ← htag,
              Nat.pair_unpair, Nat.add_comm]
      | 3 =>
        rw [htag] at h
        cases h1 : decodeFormula (α := α) (Var := Var) k.unpair.2 with
        | none => rw [h1] at h; cases h
        | some ψ =>
          rw [h1] at h; cases h
          rw [encodeFormula, ih _ hp _ h1, ← htag, Nat.pair_unpair, Nat.add_comm]
      | 4 =>
        rw [htag] at h
        cases h1 : decodeFormula (α := α) (Var := Var) k.unpair.2 with
        | none => rw [h1] at h; cases h
        | some ψ =>
          rw [h1] at h; cases h
          rw [encodeFormula, ih _ hp _ h1, ← htag, Nat.pair_unpair, Nat.add_comm]
      | 5 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2 with
        | none => rw [hX] at h; cases h
        | some X =>
          rw [hX] at h; cases h
          have hX' : Encodable.encode X = k.unpair.2 := Encodable.mem_decode₂.mp hX
          simp only [encodeFormula, hX', ← htag, Nat.pair_unpair, Nat.add_comm]
      | 6 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2.unpair.1 with
        | none => rw [hX] at h; cases h
        | some X =>
          cases hψ : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [hX, hψ] at h; cases h
          | some ψ =>
            rw [hX, hψ] at h; cases h
            have hX' : Encodable.encode X = k.unpair.2.unpair.1 := Encodable.mem_decode₂.mp hX
            rw [encodeFormula, hX', ih _ hp2 _ hψ, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | 7 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2.unpair.1 with
        | none => rw [hX] at h; cases h
        | some X =>
          cases hψ : decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [hX, hψ] at h; cases h
          | some ψ =>
            rw [hX, hψ] at h; cases h
            have hX' : Encodable.encode X = k.unpair.2.unpair.1 := Encodable.mem_decode₂.mp hX
            rw [encodeFormula, hX', ih _ hp2 _ hψ, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | m + 8 => rw [htag] at h; cases h

private lemma primrec_option_isSome {γ β : Type*} [Primcodable γ] [Primcodable β]
    {f : γ → Option β} (hf : Primrec f) : Primrec (fun x ↦ (f x).isSome) := by
  have h : (fun x ↦ (f x).isSome) = fun x ↦ Option.casesOn (f x) false (fun _ ↦ true) := by
    funext x; cases f x <;> rfl
  rw [h]
  exact Primrec.option_casesOn hf (Primrec.const false) (Primrec₂.const true)

private lemma primrec_hist_bool_parts :
    Primrec (fun q : Unit × List Bool ↦ q.2.length) ∧
    Primrec (fun q : Unit × List Bool ↦ (q.2.length - 2).unpair.1) ∧
    Primrec (fun q : Unit × List Bool ↦ (q.2.length - 2).unpair.2) ∧
    Primrec (fun q : Unit × List Bool ↦ ((q.2.length - 2).unpair.2).unpair.1) ∧
    Primrec (fun q : Unit × List Bool ↦ ((q.2.length - 2).unpair.2).unpair.2) ∧
    ∀ {idx : Unit × List Bool → ℕ}, Primrec idx →
      Primrec (fun q : Unit × List Bool ↦ (q.2[idx q]?).getD false) := by
  have hn : Primrec (fun q : Unit × List Bool ↦ q.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hk : Primrec (fun q : Unit × List Bool ↦ q.2.length - 2) :=
    Primrec.nat_sub.comp hn (Primrec.const 2)
  have htag : Primrec (fun q : Unit × List Bool ↦ (q.2.length - 2).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hk)
  have hp : Primrec (fun q : Unit × List Bool ↦ (q.2.length - 2).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hk)
  exact ⟨hn, htag, hp, Primrec.fst.comp (Primrec.unpair.comp hp),
    Primrec.snd.comp (Primrec.unpair.comp hp),
    fun hidx ↦ Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx)
      (Primrec.const false)⟩

private def decodeFormulaStep [Encodable α] [Encodable Var] :
    Unit → List Bool → Option Bool := fun _ hist ↦
  let n := hist.length
  if n < 2 then some true
  else
    let k := n - 2
    let tag := k.unpair.1
    let p := k.unpair.2
    if tag = 0 then some (Encodable.decode₂ α p).isSome
    else if tag = 1 ∨ tag = 2 then
      some ((hist[p.unpair.1]?.getD false) && (hist[p.unpair.2]?.getD false))
    else if tag = 3 ∨ tag = 4 then some (hist[p]?.getD false)
    else if tag = 5 then some (Encodable.decode₂ Var p).isSome
    else if tag = 6 ∨ tag = 7 then
      some ((Encodable.decode₂ Var p.unpair.1).isSome && (hist[p.unpair.2]?.getD false))
    else some false

private lemma primrec_isSome_decodeFormula [Primcodable α] [Primcodable Var] :
    Primrec (fun n : ℕ ↦ (decodeFormula (α := α) (Var := Var) n).isSome) := by
  let step := decodeFormulaStep (α := α) (Var := Var)
  have hstep : Primrec₂ step := by
    obtain ⟨hn, htag, hp, hp1, hp2, hget⟩ := primrec_hist_bool_parts
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const (some true)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_some.comp (primrec_option_isSome (Primrec.decode₂.comp hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or
        (Primrec.eq.comp htag (Primrec.const 2)))
      (Primrec.option_some.comp (Primrec.and.comp (hget hp1) (hget hp2))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 3)).or
        (Primrec.eq.comp htag (Primrec.const 4)))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (primrec_option_isSome (Primrec.decode₂.comp hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.and.comp
        (primrec_option_isSome (Primrec.decode₂.comp hp1)) (hget hp2)))
      (Primrec.const (some false))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦
    (decodeFormula (α := α) (Var := Var) n).isSome) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, decodeFormulaStep, decodeFormula]
    | 1 => simp [step, decodeFormulaStep, decodeFormula]
    | k + 2 =>
      let hist := (List.range (k + 2)).map (fun m ↦ (decodeFormula (α := α) (Var := Var) m).isSome)
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD false =
          (decodeFormula (α := α) (Var := Var) m).isSome := fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (decodeFormula (k + 2)).isSome
      dsimp only [step, decodeFormulaStep]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold decodeFormula
      dsimp only
      match htag : k.unpair.1 with
      | 0 =>
        simp only [↓reduceIte]
        cases Encodable.decode₂ α k.unpair.2 <;> rfl
      | 1 =>
        simp only [one_ne_zero, ↓reduceIte, true_or, hget_lt _ hp1, hget_lt _ hp2]
        cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.1 <;>
          cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 2 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, or_true, hget_lt _ hp1, hget_lt _ hp2]
        cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.1 <;>
          cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 3 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
          hget_lt _ hp]
        cases decodeFormula (α := α) (Var := Var) k.unpair.2 <;> rfl
      | 4 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
          hget_lt _ hp]
        cases decodeFormula (α := α) (Var := Var) k.unpair.2 <;> rfl
      | 5 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self]
        cases Encodable.decode₂ Var k.unpair.2 <;> rfl
      | 6 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, true_or,
          hget_lt _ hp2]
        cases Encodable.decode₂ Var k.unpair.2.unpair.1 <;>
          cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 7 =>
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true,
          hget_lt _ hp2]
        cases Encodable.decode₂ Var k.unpair.2.unpair.1 <;>
          cases decodeFormula (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | m + 8 => split_ifs <;> simp_all)
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Canonical `Nat.pair`-based Gödel numbering of `NNF α Var`. -/
def encodeNNF [Encodable α] [Encodable Var] : NNF α Var → ℕ
  | .bot => 0
  | .top => 1
  | .atom a => 2 + Nat.pair 0 (Encodable.encode a)
  | .natom a => 2 + Nat.pair 1 (Encodable.encode a)
  | .or φ ψ => 2 + Nat.pair 2 (Nat.pair (encodeNNF φ) (encodeNNF ψ))
  | .and φ ψ => 2 + Nat.pair 3 (Nat.pair (encodeNNF φ) (encodeNNF ψ))
  | .next φ => 2 + Nat.pair 4 (encodeNNF φ)
  | .var X => 2 + Nat.pair 5 (Encodable.encode X)
  | .fp .mu X φ => 2 + Nat.pair 6 (Nat.pair (Encodable.encode X) (encodeNNF φ))
  | .fp .nu X φ => 2 + Nat.pair 7 (Nat.pair (Encodable.encode X) (encodeNNF φ))

/-- Canonical partial inverse of `encodeNNF` using `Encodable.decode₂`. -/
def decodeNNF [Encodable α] [Encodable Var] : ℕ → Option (NNF α Var)
  | 0 => some .bot
  | 1 => some .top
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 0 => match Encodable.decode₂ α p with
      | some a => some (.atom a)
      | none => none
    | 1 => match Encodable.decode₂ α p with
      | some a => some (.natom a)
      | none => none
    | 2 => match decodeNNF p.unpair.1, decodeNNF p.unpair.2 with
      | some φ, some ψ => some (.or φ ψ)
      | _, _ => none
    | 3 => match decodeNNF p.unpair.1, decodeNNF p.unpair.2 with
      | some φ, some ψ => some (.and φ ψ)
      | _, _ => none
    | 4 => match decodeNNF p with
      | some φ => some (.next φ)
      | none => none
    | 5 => match Encodable.decode₂ Var p with
      | some X => some (.var X)
      | none => none
    | 6 => match Encodable.decode₂ Var p.unpair.1, decodeNNF p.unpair.2 with
      | some X, some φ => some (.fp .mu X φ)
      | _, _ => none
    | 7 => match Encodable.decode₂ Var p.unpair.1, decodeNNF p.unpair.2 with
      | some X, some φ => some (.fp .nu X φ)
      | _, _ => none
    | _ => none
termination_by n => n

theorem decodeNNF_encodeNNF [Encodable α] [Encodable Var] (φ : NNF α Var) :
    decodeNNF (encodeNNF φ) = some φ := by
  induction φ with
  | bot => simp [encodeNNF, decodeNNF]
  | top => simp [encodeNNF, decodeNNF]
  | atom a =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, Encodable.decode₂_encode]
  | natom a =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, Encodable.decode₂_encode]
  | or φ ψ ih1 ih2 =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, ih1, ih2]
  | and φ ψ ih1 ih2 =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, ih1, ih2]
  | next φ ih =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, ih]
  | var X =>
    rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
    simp [Nat.unpair_pair, Encodable.decode₂_encode]
  | fp σ X φ ih =>
    cases σ <;>
    · rw [encodeNNF, Nat.add_comm]; unfold decodeNNF
      simp [Nat.unpair_pair, Encodable.decode₂_encode, ih]

private lemma encodeNNF_of_decodeNNF [Encodable α] [Encodable Var] :
    ∀ (n : ℕ) (φ : NNF α Var), decodeNNF n = some φ → encodeNNF φ = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ h
    match n with
    | 0 => simp only [decodeNNF, Option.some.injEq] at h; subst h; rfl
    | 1 => simp only [decodeNNF, Option.some.injEq] at h; subst h; rfl
    | k + 2 =>
      unfold decodeNNF at h
      dsimp only at h
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      match htag : k.unpair.1 with
      | 0 =>
        rw [htag] at h
        cases ha : Encodable.decode₂ α k.unpair.2 with
        | none => rw [ha] at h; cases h
        | some a =>
          rw [ha] at h; cases h
          have ha' : Encodable.encode a = k.unpair.2 := Encodable.mem_decode₂.mp ha
          simp only [encodeNNF, ha', ← htag, Nat.pair_unpair, Nat.add_comm]
      | 1 =>
        rw [htag] at h
        cases ha : Encodable.decode₂ α k.unpair.2 with
        | none => rw [ha] at h; cases h
        | some a =>
          rw [ha] at h; cases h
          have ha' : Encodable.encode a = k.unpair.2 := Encodable.mem_decode₂.mp ha
          simp only [encodeNNF, ha', ← htag, Nat.pair_unpair, Nat.add_comm]
      | 2 =>
        rw [htag] at h
        cases h1 : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.1 with
        | none => rw [h1] at h; cases h
        | some ψ₁ =>
          cases h2 : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [h1, h2] at h; cases h
          | some ψ₂ =>
            rw [h1, h2] at h; cases h
            rw [encodeNNF, ih _ hp1 _ h1, ih _ hp2 _ h2, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | 3 =>
        rw [htag] at h
        cases h1 : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.1 with
        | none => rw [h1] at h; cases h
        | some ψ₁ =>
          cases h2 : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [h1, h2] at h; cases h
          | some ψ₂ =>
            rw [h1, h2] at h; cases h
            rw [encodeNNF, ih _ hp1 _ h1, ih _ hp2 _ h2, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | 4 =>
        rw [htag] at h
        cases h1 : decodeNNF (α := α) (Var := Var) k.unpair.2 with
        | none => rw [h1] at h; cases h
        | some ψ =>
          rw [h1] at h; cases h
          rw [encodeNNF, ih _ hp _ h1, ← htag, Nat.pair_unpair, Nat.add_comm]
      | 5 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2 with
        | none => rw [hX] at h; cases h
        | some X =>
          rw [hX] at h; cases h
          have hX' : Encodable.encode X = k.unpair.2 := Encodable.mem_decode₂.mp hX
          simp only [encodeNNF, hX', ← htag, Nat.pair_unpair, Nat.add_comm]
      | 6 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2.unpair.1 with
        | none => rw [hX] at h; cases h
        | some X =>
          cases hψ : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [hX, hψ] at h; cases h
          | some ψ =>
            rw [hX, hψ] at h; cases h
            have hX' : Encodable.encode X = k.unpair.2.unpair.1 := Encodable.mem_decode₂.mp hX
            rw [encodeNNF, hX', ih _ hp2 _ hψ, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | 7 =>
        rw [htag] at h
        cases hX : Encodable.decode₂ Var k.unpair.2.unpair.1 with
        | none => rw [hX] at h; cases h
        | some X =>
          cases hψ : decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 with
          | none => rw [hX, hψ] at h; cases h
          | some ψ =>
            rw [hX, hψ] at h; cases h
            have hX' : Encodable.encode X = k.unpair.2.unpair.1 := Encodable.mem_decode₂.mp hX
            rw [encodeNNF, hX', ih _ hp2 _ hψ, Nat.pair_unpair, ← htag, Nat.pair_unpair,
              Nat.add_comm]
      | m + 8 => rw [htag] at h; cases h

private def decodeNNFStep [Encodable α] [Encodable Var] :
    Unit → List Bool → Option Bool := fun _ hist ↦
  let n := hist.length
  if n < 2 then some true
  else
    let k := n - 2
    let tag := k.unpair.1
    let p := k.unpair.2
    if tag = 0 ∨ tag = 1 then some (Encodable.decode₂ α p).isSome
    else if tag = 2 ∨ tag = 3 then
      some ((hist[p.unpair.1]?.getD false) && (hist[p.unpair.2]?.getD false))
    else if tag = 4 then some (hist[p]?.getD false)
    else if tag = 5 then some (Encodable.decode₂ Var p).isSome
    else if tag = 6 ∨ tag = 7 then
      some ((Encodable.decode₂ Var p.unpair.1).isSome && (hist[p.unpair.2]?.getD false))
    else some false

private lemma primrec_isSome_decodeNNF [Primcodable α] [Primcodable Var] :
    Primrec (fun n : ℕ ↦ (decodeNNF (α := α) (Var := Var) n).isSome) := by
  let step := decodeNNFStep (α := α) (Var := Var)
  have hstep : Primrec₂ step := by
    obtain ⟨hn, htag, hp, hp1, hp2, hget⟩ := primrec_hist_bool_parts
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const (some true)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 0)).or
        (Primrec.eq.comp htag (Primrec.const 1)))
      (Primrec.option_some.comp (primrec_option_isSome (Primrec.decode₂.comp hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 2)).or
        (Primrec.eq.comp htag (Primrec.const 3)))
      (Primrec.option_some.comp (Primrec.and.comp (hget hp1) (hget hp2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (primrec_option_isSome (Primrec.decode₂.comp hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.and.comp
        (primrec_option_isSome (Primrec.decode₂.comp hp1)) (hget hp2)))
      (Primrec.const (some false))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦
    (decodeNNF (α := α) (Var := Var) n).isSome) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, decodeNNFStep, decodeNNF]
    | 1 => simp [step, decodeNNFStep, decodeNNF]
    | k + 2 =>
      let hist := (List.range (k + 2)).map (fun m ↦ (decodeNNF (α := α) (Var := Var) m).isSome)
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD false =
          (decodeNNF (α := α) (Var := Var) m).isSome := fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (decodeNNF (k + 2)).isSome
      dsimp only [step, decodeNNFStep]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold decodeNNF
      dsimp only
      match htag : k.unpair.1 with
      | 0 =>
        simp only [true_or, ↓reduceIte]
        cases Encodable.decode₂ α k.unpair.2 <;> rfl
      | 1 =>
        simp only [or_true, ↓reduceIte]
        cases Encodable.decode₂ α k.unpair.2 <;> rfl
      | 2 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte, true_or,
          hget_lt _ hp1, hget_lt _ hp2]
        cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.1 <;>
          cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 3 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte, or_true,
          hget_lt _ hp1, hget_lt _ hp2]
        cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.1 <;>
          cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 4 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte, hget_lt _ hp]
        cases decodeNNF (α := α) (Var := Var) k.unpair.2 <;> rfl
      | 5 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte]
        cases Encodable.decode₂ Var k.unpair.2 <;> rfl
      | 6 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte, true_or,
          hget_lt _ hp2]
        cases Encodable.decode₂ Var k.unpair.2.unpair.1 <;>
          cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | 7 =>
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte, or_true,
          hget_lt _ hp2]
        cases Encodable.decode₂ Var k.unpair.2.unpair.1 <;>
          cases decodeNNF (α := α) (Var := Var) k.unpair.2.unpair.2 <;> rfl
      | m + 8 => split_ifs <;> simp_all)
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- `Encodable` instance for `Formula α Var`. -/
instance instEncodableFormula [Encodable α] [Encodable Var] : Encodable (Formula α Var) where
  encode := encodeFormula
  decode := decodeFormula
  encodek := decodeFormula_encodeFormula

/-- `Primcodable` instance for `Formula α Var`. -/
instance instPrimcodableFormula [Primcodable α] [Primcodable Var] :
    Primcodable (Formula α Var) where
  prim := by
    rw [← Primrec.nat_iff]
    have h : (fun n : ℕ ↦ Encodable.encode (Encodable.decode (α := Formula α Var) n)) =
        fun n ↦ bif (decodeFormula (α := α) (Var := Var) n).isSome then n + 1 else 0 := by
      funext n
      change Encodable.encode (decodeFormula (α := α) (Var := Var) n) = _
      cases hdec : decodeFormula (α := α) (Var := Var) n with
      | none => rfl
      | some φ =>
        have henc : encodeFormula φ = n := encodeFormula_of_decodeFormula n φ hdec
        change encodeFormula φ + 1 = n + 1
        rw [henc]
    rw [h]
    exact Primrec.cond (primrec_isSome_decodeFormula (α := α) (Var := Var))
      Primrec.succ (Primrec.const 0)

/-- `Encodable` instance for `NNF α Var`. -/
instance instEncodableNNF [Encodable α] [Encodable Var] : Encodable (NNF α Var) where
  encode := encodeNNF
  decode := decodeNNF
  encodek := decodeNNF_encodeNNF

/-- `Primcodable` instance for `NNF α Var`. -/
instance instPrimcodableNNF [Primcodable α] [Primcodable Var] :
    Primcodable (NNF α Var) where
  prim := by
    rw [← Primrec.nat_iff]
    have h : (fun n : ℕ ↦ Encodable.encode (Encodable.decode (α := NNF α Var) n)) =
        fun n ↦ bif (decodeNNF (α := α) (Var := Var) n).isSome then n + 1 else 0 := by
      funext n
      change Encodable.encode (decodeNNF (α := α) (Var := Var) n) = _
      cases hdec : decodeNNF (α := α) (Var := Var) n with
      | none => rfl
      | some φ =>
        have henc : encodeNNF φ = n := encodeNNF_of_decodeNNF n φ hdec
        change encodeNNF φ + 1 = n + 1
        rw [henc]
    rw [h]
    exact Primrec.cond (primrec_isSome_decodeNNF (α := α) (Var := Var))
      Primrec.succ (Primrec.const 0)

/-! ### Encoding Equations for `Formula α ℕ` and `NNF α ℕ` -/

theorem encode_formula_bot [Encodable α] : Encodable.encode (Formula.bot : Formula α ℕ) = 0 := by
  rfl
theorem encode_formula_top [Encodable α] : Encodable.encode (Formula.top : Formula α ℕ) = 1 := by
  rfl
theorem encode_formula_atom [Encodable α] (a : α) :
    Encodable.encode (Formula.atom a : Formula α ℕ) = 2 + Nat.pair 0 (Encodable.encode a) := by rfl
theorem encode_formula_or [Encodable α] (φ ψ : Formula α ℕ) :
    Encodable.encode (Formula.or φ ψ) =
      2 + Nat.pair 1 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) := by rfl
theorem encode_formula_and [Encodable α] (φ ψ : Formula α ℕ) :
    Encodable.encode (Formula.and φ ψ) =
      2 + Nat.pair 2 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) := by rfl
theorem encode_formula_neg [Encodable α] (φ : Formula α ℕ) :
    Encodable.encode (Formula.neg φ) = 2 + Nat.pair 3 (Encodable.encode φ) := by rfl
theorem encode_formula_next [Encodable α] (φ : Formula α ℕ) :
    Encodable.encode (Formula.next φ) = 2 + Nat.pair 4 (Encodable.encode φ) := by rfl
theorem encode_formula_var [Encodable α] (X : ℕ) :
    Encodable.encode (Formula.var X : Formula α ℕ) = 2 + Nat.pair 5 X := by rfl
theorem encode_formula_fp_mu [Encodable α] (X : ℕ) (φ : Formula α ℕ) :
    Encodable.encode (Formula.fp .mu X φ) = 2 + Nat.pair 6 (Nat.pair X (Encodable.encode φ)) := by
  rfl
theorem encode_formula_fp_nu [Encodable α] (X : ℕ) (φ : Formula α ℕ) :
    Encodable.encode (Formula.fp .nu X φ) = 2 + Nat.pair 7 (Nat.pair X (Encodable.encode φ)) := by
  rfl

theorem encode_nnf_bot [Encodable α] : Encodable.encode (NNF.bot : NNF α ℕ) = 0 := by rfl
theorem encode_nnf_top [Encodable α] : Encodable.encode (NNF.top : NNF α ℕ) = 1 := by rfl
theorem encode_nnf_atom [Encodable α] (a : α) :
    Encodable.encode (NNF.atom a : NNF α ℕ) = 2 + Nat.pair 0 (Encodable.encode a) := by rfl
theorem encode_nnf_natom [Encodable α] (a : α) :
    Encodable.encode (NNF.natom a : NNF α ℕ) = 2 + Nat.pair 1 (Encodable.encode a) := by rfl
theorem encode_nnf_or [Encodable α] (φ ψ : NNF α ℕ) :
    Encodable.encode (NNF.or φ ψ) =
      2 + Nat.pair 2 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) := by rfl
theorem encode_nnf_and [Encodable α] (φ ψ : NNF α ℕ) :
    Encodable.encode (NNF.and φ ψ) =
      2 + Nat.pair 3 (Nat.pair (Encodable.encode φ) (Encodable.encode ψ)) := by rfl
theorem encode_nnf_next [Encodable α] (φ : NNF α ℕ) :
    Encodable.encode (NNF.next φ) = 2 + Nat.pair 4 (Encodable.encode φ) := by rfl
theorem encode_nnf_var [Encodable α] (X : ℕ) :
    Encodable.encode (NNF.var X : NNF α ℕ) = 2 + Nat.pair 5 X := by rfl
theorem encode_nnf_fp_mu [Encodable α] (X : ℕ) (φ : NNF α ℕ) :
    Encodable.encode (NNF.fp .mu X φ) = 2 + Nat.pair 6 (Nat.pair X (Encodable.encode φ)) := by rfl
theorem encode_nnf_fp_nu [Encodable α] (X : ℕ) (φ : NNF α ℕ) :
    Encodable.encode (NNF.fp .nu X φ) = 2 + Nat.pair 7 (Nat.pair X (Encodable.encode φ)) := by rfl

theorem primrec_formula_neg [Primcodable α] :
    Primrec (Formula.neg : Formula α ℕ → Formula α ℕ) := by
  rw [← Primrec.encode_iff]
  have h : (fun φ : Formula α ℕ ↦ Encodable.encode (Formula.neg φ)) =
      fun φ ↦ 2 + Nat.pair 3 (Encodable.encode φ) := funext fun _ ↦ rfl
  rw [h]
  exact Primrec.nat_add.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.const 3) Primrec.encode)

/-! ### Primitive-Recursive Validity (`WellFormed ∧ IsClosed`) -/

/-- Decidable signed occurrence check on `Formula α ℕ`. -/
def formulaSignedOccursBool (pos : Bool) (X : ℕ) : Formula α ℕ → Bool
  | .bot | .top | .atom _ => false
  | .or φ ψ | .and φ ψ => formulaSignedOccursBool pos X φ || formulaSignedOccursBool pos X ψ
  | .neg φ => formulaSignedOccursBool (!pos) X φ
  | .next φ => formulaSignedOccursBool pos X φ
  | .var Y => pos && (X == Y)
  | .fp _ Y φ => (X != Y) && formulaSignedOccursBool pos X φ

theorem formulaSignedOccursBool_eq_true_iff (pos : Bool) (X : ℕ) (φ : Formula α ℕ) :
    formulaSignedOccursBool pos X φ = true ↔ Formula.SignedOccurs pos X φ := by
  induction φ generalizing pos with
  | bot | top | atom _ => simp [formulaSignedOccursBool]
  | or φ ψ ih1 ih2 =>
    rw [formulaSignedOccursBool, Bool.or_eq_true, ih1, ih2, Formula.signedOccurs_or_iff]
  | and φ ψ ih1 ih2 =>
    rw [formulaSignedOccursBool, Bool.or_eq_true, ih1, ih2, Formula.signedOccurs_and_iff]
  | neg φ ih =>
    rw [formulaSignedOccursBool, ih, Formula.signedOccurs_neg_iff]
  | next φ ih =>
    rw [formulaSignedOccursBool, ih, Formula.signedOccurs_next_iff]
  | var Y =>
    simp [formulaSignedOccursBool, Formula.signedOccurs_var_iff]
  | fp σ Y φ ih =>
    simp [formulaSignedOccursBool, ih, Formula.signedOccurs_fp_iff]

/-- Decidable well-formedness check on `Formula α ℕ`. -/
def formulaWellFormedBool : Formula α ℕ → Bool
  | .bot | .top | .atom _ | .var _ => true
  | .or φ ψ | .and φ ψ => formulaWellFormedBool φ && formulaWellFormedBool ψ
  | .neg φ | .next φ => formulaWellFormedBool φ
  | .fp _ X φ => !formulaSignedOccursBool false X φ && formulaWellFormedBool φ

theorem formulaWellFormedBool_eq_true_iff (φ : Formula α ℕ) :
    formulaWellFormedBool φ = true ↔ φ.WellFormed := by
  induction φ with
  | bot | top | atom _ | var _ => simp [formulaWellFormedBool]
  | or φ ψ ih1 ih2 =>
    rw [formulaWellFormedBool, Bool.and_eq_true, ih1, ih2, Formula.wellFormed_or_iff]
  | and φ ψ ih1 ih2 =>
    rw [formulaWellFormedBool, Bool.and_eq_true, ih1, ih2, Formula.wellFormed_and_iff]
  | neg φ ih => rw [formulaWellFormedBool, ih, Formula.wellFormed_neg_iff]
  | next φ ih => rw [formulaWellFormedBool, ih, Formula.wellFormed_next_iff]
  | fp σ X φ ih =>
    rw [formulaWellFormedBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Formula.wellFormed_fp_iff, Formula.isPositiveIn_iff]
    exact and_congr (not_congr (formulaSignedOccursBool_eq_true_iff false X φ)) ih

/-- Finite list of free variables of a `Formula α ℕ`. -/
def formulaFreeVarsList : Formula α ℕ → List ℕ
  | .bot | .top | .atom _ => []
  | .or φ ψ | .and φ ψ => formulaFreeVarsList φ ++ formulaFreeVarsList ψ
  | .neg φ | .next φ => formulaFreeVarsList φ
  | .var X => [X]
  | .fp _ X φ => (formulaFreeVarsList φ).filter (fun Y ↦ Y != X)

theorem mem_formulaFreeVarsList_iff (φ : Formula α ℕ) (X : ℕ) :
    X ∈ formulaFreeVarsList φ ↔ X ∈ φ.freeVars := by
  induction φ with
  | bot | top | atom _ => simp [formulaFreeVarsList]
  | or φ ψ ih1 ih2 => simp [formulaFreeVarsList, ih1, ih2]
  | and φ ψ ih1 ih2 => simp [formulaFreeVarsList, ih1, ih2]
  | neg φ ih => simp [formulaFreeVarsList, ih]
  | next φ ih => simp [formulaFreeVarsList, ih]
  | var Y => simp [formulaFreeVarsList]
  | fp σ Y φ ih => simp [formulaFreeVarsList, ih]

/-- Decidable check for `φ.WellFormed ∧ φ.IsClosed`. -/
def formulaIsValidBool (φ : Formula α ℕ) : Bool :=
  formulaWellFormedBool φ && ((formulaFreeVarsList φ).length == 0)

theorem formulaIsValidBool_eq_true_iff (φ : Formula α ℕ) :
    formulaIsValidBool φ = true ↔ φ.WellFormed ∧ φ.IsClosed := by
  rw [formulaIsValidBool, Bool.and_eq_true, formulaWellFormedBool_eq_true_iff, beq_iff_eq,
    List.length_eq_zero_iff, Formula.isClosed_iff]
  constructor
  · rintro ⟨hwf, hnil⟩
    refine ⟨hwf, Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_⟩
    have hmem := (mem_formulaFreeVarsList_iff φ X).mpr hX
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · rintro ⟨hwf, hemp⟩
    refine ⟨hwf, List.eq_nil_iff_forall_not_mem.mpr fun X hX ↦ ?_⟩
    have hmem := (mem_formulaFreeVarsList_iff φ X).mp hX
    rw [hemp] at hmem
    exact hmem

private def signedOccursCode (X : ℕ) : ℕ → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, false)
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 1 | 2 =>
      let r1 := signedOccursCode X p.unpair.1
      let r2 := signedOccursCode X p.unpair.2
      (r1.1 || r2.1, r1.2 || r2.2)
    | 3 =>
      let r := signedOccursCode X p
      (r.2, r.1)
    | 4 => signedOccursCode X p
    | 5 => (false, X == p)
    | 6 | 7 =>
      let r := signedOccursCode X p.unpair.2
      ((X != p.unpair.1) && r.1, (X != p.unpair.1) && r.2)
    | _ => (false, false)
termination_by n => n

private lemma signedOccursCode_encode [Encodable α] (X : ℕ) (φ : Formula α ℕ) :
    signedOccursCode X (Encodable.encode φ) =
      (formulaSignedOccursBool false X φ, formulaSignedOccursBool true X φ) := by
  induction φ with
  | bot => simp [signedOccursCode, formulaSignedOccursBool, encode_formula_bot]
  | top => simp [signedOccursCode, formulaSignedOccursBool, encode_formula_top]
  | atom a =>
    rw [encode_formula_atom, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, formulaSignedOccursBool]
  | or φ ψ ih1 ih2 =>
    rw [encode_formula_or, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, ih1, ih2, formulaSignedOccursBool]
  | and φ ψ ih1 ih2 =>
    rw [encode_formula_and, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, ih1, ih2, formulaSignedOccursBool]
  | neg φ ih =>
    rw [encode_formula_neg, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, ih, formulaSignedOccursBool]
  | next φ ih =>
    rw [encode_formula_next, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, ih, formulaSignedOccursBool]
  | var Y =>
    rw [encode_formula_var, Nat.add_comm]; unfold signedOccursCode
    simp [Nat.unpair_pair, formulaSignedOccursBool]
  | fp σ Y φ ih =>
    cases σ with
    | mu =>
      rw [encode_formula_fp_mu, Nat.add_comm]; unfold signedOccursCode
      simp [Nat.unpair_pair, ih, formulaSignedOccursBool]
    | nu =>
      rw [encode_formula_fp_nu, Nat.add_comm]; unfold signedOccursCode
      simp [Nat.unpair_pair, ih, formulaSignedOccursBool]

private lemma primrec₂_signedOccursCode : Primrec₂ signedOccursCode := by
  let step : ℕ → List (Bool × Bool) → Option (Bool × Bool) := fun X hist ↦
    let n := hist.length
    if n < 2 then some (false, false)
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 1 ∨ tag = 2 then
        let r1 := hist[p.unpair.1]?.getD (false, false)
        let r2 := hist[p.unpair.2]?.getD (false, false)
        some (r1.1 || r2.1, r1.2 || r2.2)
      else if tag = 3 then
        let r := hist[p]?.getD (false, false)
        some (r.2, r.1)
      else if tag = 4 then some (hist[p]?.getD (false, false))
      else if tag = 5 then some (false, X == p)
      else if tag = 6 ∨ tag = 7 then
        let r := hist[p.unpair.2]?.getD (false, false)
        some ((X != p.unpair.1) && r.1, (X != p.unpair.1) && r.2)
      else some (false, false)
  have hstep : Primrec₂ step := by
    have hX : Primrec (fun q : ℕ × List (Bool × Bool) ↦ q.1) := Primrec.fst
    have hn : Primrec (fun q : ℕ × List (Bool × Bool) ↦ q.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hk : Primrec (fun q : ℕ × List (Bool × Bool) ↦ q.2.length - 2) :=
      Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun q : ℕ × List (Bool × Bool) ↦ (q.2.length - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun q : ℕ × List (Bool × Bool) ↦ (q.2.length - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hp1 : Primrec (fun q : ℕ × List (Bool × Bool) ↦ ((q.2.length - 2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hp2 : Primrec (fun q : ℕ × List (Bool × Bool) ↦ ((q.2.length - 2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    have hget : ∀ {idx : ℕ × List (Bool × Bool) → ℕ}, Primrec idx →
        Primrec (fun q : ℕ × List (Bool × Bool) ↦ (q.2[idx q]?).getD (false, false)) := fun hidx ↦
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx)
        (Primrec.const (false, false))
    have hne : Primrec (fun q : ℕ × List (Bool × Bool) ↦
        q.1 != ((q.2.length - 2).unpair.2).unpair.1) :=
      Primrec.not.comp (Primrec.beq.comp hX hp1)
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2))
      (Primrec.const (some (false, false))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or
        (Primrec.eq.comp htag (Primrec.const 2)))
      (Primrec.option_some.comp (Primrec.pair
        (Primrec.or.comp (Primrec.fst.comp (hget hp1)) (Primrec.fst.comp (hget hp2)))
        (Primrec.or.comp (Primrec.snd.comp (hget hp1)) (Primrec.snd.comp (hget hp2))))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_some.comp (Primrec.pair
        (Primrec.snd.comp (hget hp)) (Primrec.fst.comp (hget hp)))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (Primrec.pair (Primrec.const false) (Primrec.beq.comp hX hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.pair
        (Primrec.and.comp hne (Primrec.fst.comp (hget hp2)))
        (Primrec.and.comp hne (Primrec.snd.comp (hget hp2)))))
      (Primrec.const (some (false, false)))
  exact Primrec.nat_strong_rec signedOccursCode hstep (by
    intro X n
    match n with
    | 0 => simp [step, signedOccursCode]
    | 1 => simp [step, signedOccursCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map (signedOccursCode X)
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD (false, false) = signedOccursCode X m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step X hist = some (signedOccursCode X (k + 2))
      dsimp only [step]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold signedOccursCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 5 => simp
      | 1 | 2 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 3 | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 => split_ifs <;> first | rfl | omega)

private def wellFormedCode : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 1 | 2 => wellFormedCode p.unpair.1 && wellFormedCode p.unpair.2
    | 3 | 4 => wellFormedCode p
    | 6 | 7 => !(signedOccursCode p.unpair.1 p.unpair.2).1 && wellFormedCode p.unpair.2
    | _ => true
termination_by n => n

private lemma wellFormedCode_encode [Encodable α] (φ : Formula α ℕ) :
    wellFormedCode (Encodable.encode φ) = formulaWellFormedBool φ := by
  induction φ with
  | bot => simp [wellFormedCode, formulaWellFormedBool, encode_formula_bot]
  | top => simp [wellFormedCode, formulaWellFormedBool, encode_formula_top]
  | atom a =>
    rw [encode_formula_atom, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, formulaWellFormedBool]
  | or φ ψ ih1 ih2 =>
    rw [encode_formula_or, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, ih1, ih2, formulaWellFormedBool]
  | and φ ψ ih1 ih2 =>
    rw [encode_formula_and, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, ih1, ih2, formulaWellFormedBool]
  | neg φ ih =>
    rw [encode_formula_neg, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, ih, formulaWellFormedBool]
  | next φ ih =>
    rw [encode_formula_next, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, ih, formulaWellFormedBool]
  | var X =>
    rw [encode_formula_var, Nat.add_comm]; unfold wellFormedCode
    simp [Nat.unpair_pair, formulaWellFormedBool]
  | fp σ X φ ih =>
    cases σ with
    | mu =>
      rw [encode_formula_fp_mu, Nat.add_comm]; unfold wellFormedCode
      simp [Nat.unpair_pair, ih, signedOccursCode_encode, formulaWellFormedBool]
    | nu =>
      rw [encode_formula_fp_nu, Nat.add_comm]; unfold wellFormedCode
      simp [Nat.unpair_pair, ih, signedOccursCode_encode, formulaWellFormedBool]

private def wellFormedStep : Unit → List Bool → Option Bool := fun _ hist ↦
  let n := hist.length
  if n < 2 then some true
  else
    let k := n - 2
    let tag := k.unpair.1
    let p := k.unpair.2
    if tag = 1 ∨ tag = 2 then
      some ((hist[p.unpair.1]?.getD false) && (hist[p.unpair.2]?.getD false))
    else if tag = 3 ∨ tag = 4 then some (hist[p]?.getD false)
    else if tag = 6 ∨ tag = 7 then
      some (!(signedOccursCode p.unpair.1 p.unpair.2).1 && (hist[p.unpair.2]?.getD false))
    else some true

private lemma primrec_wellFormedCode : Primrec wellFormedCode := by
  let step := wellFormedStep
  have hstep : Primrec₂ step := by
    obtain ⟨hn, htag, hp, hp1, hp2, hget⟩ := primrec_hist_bool_parts
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const (some true)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or
        (Primrec.eq.comp htag (Primrec.const 2)))
      (Primrec.option_some.comp (Primrec.and.comp (hget hp1) (hget hp2))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 3)).or
        (Primrec.eq.comp htag (Primrec.const 4)))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.and.comp
        (Primrec.not.comp (Primrec.fst.comp (primrec₂_signedOccursCode.comp hp1 hp2)))
        (hget hp2)))
      (Primrec.const (some true))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ wellFormedCode n) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, wellFormedStep, wellFormedCode]
    | 1 => simp [step, wellFormedStep, wellFormedCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map wellFormedCode
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD false = wellFormedCode m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (wellFormedCode (k + 2))
      dsimp only [step, wellFormedStep]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold wellFormedCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 5 => simp
      | 1 | 2 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 3 | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 => split_ifs <;> first | rfl | omega)
  exact hrec.comp (Primrec.const ()) Primrec.id

private def freeVarsCode : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 1 | 2 => freeVarsCode p.unpair.1 ++ freeVarsCode p.unpair.2
    | 3 | 4 => freeVarsCode p
    | 5 => [p]
    | 6 | 7 => (freeVarsCode p.unpair.2).filter (fun Y ↦ Y != p.unpair.1)
    | _ => []
termination_by n => n

private lemma freeVarsCode_encode [Encodable α] (φ : Formula α ℕ) :
    freeVarsCode (Encodable.encode φ) = formulaFreeVarsList φ := by
  induction φ with
  | bot => simp [freeVarsCode, formulaFreeVarsList, encode_formula_bot]
  | top => simp [freeVarsCode, formulaFreeVarsList, encode_formula_top]
  | atom a =>
    rw [encode_formula_atom, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, formulaFreeVarsList]
  | or φ ψ ih1 ih2 =>
    rw [encode_formula_or, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, ih1, ih2, formulaFreeVarsList]
  | and φ ψ ih1 ih2 =>
    rw [encode_formula_and, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, ih1, ih2, formulaFreeVarsList]
  | neg φ ih =>
    rw [encode_formula_neg, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, ih, formulaFreeVarsList]
  | next φ ih =>
    rw [encode_formula_next, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, ih, formulaFreeVarsList]
  | var X =>
    rw [encode_formula_var, Nat.add_comm]; unfold freeVarsCode
    simp [Nat.unpair_pair, formulaFreeVarsList]
  | fp σ X φ ih =>
    cases σ with
    | mu =>
      rw [encode_formula_fp_mu, Nat.add_comm]; unfold freeVarsCode
      simp [Nat.unpair_pair, ih, formulaFreeVarsList]
    | nu =>
      rw [encode_formula_fp_nu, Nat.add_comm]; unfold freeVarsCode
      simp [Nat.unpair_pair, ih, formulaFreeVarsList]

private lemma primrec_freeVarsCode : Primrec freeVarsCode := by
  let step : Unit → List (List ℕ) → Option (List ℕ) := fun _ hist ↦
    let n := hist.length
    if n < 2 then some []
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 1 ∨ tag = 2 then
        some ((hist[p.unpair.1]?.getD []) ++ (hist[p.unpair.2]?.getD []))
      else if tag = 3 ∨ tag = 4 then some (hist[p]?.getD [])
      else if tag = 5 then some [p]
      else if tag = 6 ∨ tag = 7 then
        some ((hist[p.unpair.2]?.getD []).filter (fun Y ↦ Y != p.unpair.1))
      else some []
  have hstep : Primrec₂ step := by
    have hn : Primrec (fun q : Unit × List (List ℕ) ↦ q.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hk : Primrec (fun q : Unit × List (List ℕ) ↦ q.2.length - 2) :=
      Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun q : Unit × List (List ℕ) ↦ (q.2.length - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun q : Unit × List (List ℕ) ↦ (q.2.length - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hp1 : Primrec (fun q : Unit × List (List ℕ) ↦ ((q.2.length - 2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hp2 : Primrec (fun q : Unit × List (List ℕ) ↦ ((q.2.length - 2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    have hget : ∀ {idx : Unit × List (List ℕ) → ℕ}, Primrec idx →
        Primrec (fun q : Unit × List (List ℕ) ↦ (q.2[idx q]?).getD []) := fun hidx ↦
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx) (Primrec.const [])
    have hfilt : Primrec (fun q : Unit × List (List ℕ) ↦
        (q.2[((q.2.length - 2).unpair.2).unpair.2]?.getD []).filter
          (fun Y ↦ Y != ((q.2.length - 2).unpair.2).unpair.1)) := by
      have hrel : PrimrecRel (fun (Y : ℕ) (x : ℕ) ↦ Y ≠ x) := PrimrecRel.not Primrec.eq
      have hf2 : Primrec₂ (fun (L : List ℕ) (x : ℕ) ↦ L.filter (fun Y ↦ decide (Y ≠ x))) :=
        PrimrecRel.listFilter hrel
      exact (hf2.comp (hget hp2) hp1).of_eq fun q ↦ by
        congr 1
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const (some [])) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or
        (Primrec.eq.comp htag (Primrec.const 2)))
      (Primrec.option_some.comp (Primrec.list_append.comp (hget hp1) (hget hp2))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 3)).or
        (Primrec.eq.comp htag (Primrec.const 4)))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (Primrec.list_cons.comp hp (Primrec.const []))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp hfilt) (Primrec.const (some []))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ freeVarsCode n) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, freeVarsCode]
    | 1 => simp [step, freeVarsCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map freeVarsCode
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD [] = freeVarsCode m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (freeVarsCode (k + 2))
      dsimp only [step]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold freeVarsCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 5 => simp
      | 1 | 2 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 3 | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 => split_ifs <;> first | rfl | omega)
  exact hrec.comp (Primrec.const ()) Primrec.id

theorem primrec_formulaIsValidBool [Primcodable α] :
    Primrec (formulaIsValidBool : Formula α ℕ → Bool) := by
  have h : (formulaIsValidBool : Formula α ℕ → Bool) =
      fun φ ↦ wellFormedCode (Encodable.encode φ) &&
        ((freeVarsCode (Encodable.encode φ)).length == 0) := by
    funext φ
    simp [formulaIsValidBool, wellFormedCode_encode, freeVarsCode_encode]
  rw [h]
  exact Primrec.and.comp (primrec_wellFormedCode.comp Primrec.encode)
    (Primrec.beq.comp (Primrec.list_length.comp (primrec_freeVarsCode.comp Primrec.encode))
      (Primrec.const 0))

end Papers.arxiv_2607_08181
