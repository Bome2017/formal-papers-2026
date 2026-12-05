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
public import Papers.arxiv_2607_08181.FormulaEncoding
public import Papers.arxiv_2607_08181.NNF

import Mathlib.Data.Nat.Pairing

/-!
# Primitive-Recursive `NNF` Code Transformations

Provides primitive-recursive code-level implementations of `Formula.toNNF`, `NNF.binderCount`,
`NNF.renameUnique`, and `NNF.subformulas` over the canonical `Nat.pair` Gödel numbering from
`FormulaEncoding.lean`, used by the certificate verifier in `Decidability.lean`.

## Main definitions

* `nnfBinderCountCode`: primitive-recursive binder count on encoded `NNF α ℕ`.
* `nnfRenameUniqueCode`: primitive-recursive unique-binder renaming on encoded `NNF α ℕ`.
* `nnfSubformulasCode`: primitive-recursive subformula code enumeration on encoded `NNF α ℕ`.

## Main results

* `primrec_toNNF`: `Formula.toNNF` is primitive recursive.
* `nnfBinderCountCode_encode`, `primrec_nnfBinderCountCode`: correctness and primitive
  recursiveness of `nnfBinderCountCode`.
* `nnfRenameUniqueCode_encode`, `primrec_nnfRenameUniqueCode`: correctness and primitive
  recursiveness of `nnfRenameUniqueCode`.
* `nnfSubformulasCode_encode`, `primrec_nnfSubformulasCode`: correctness and primitive
  recursiveness of `nnfSubformulasCode`.
-/

public section

namespace Papers.arxiv_2607_08181

universe u

variable {α : Type u}

/-! ### Code-Level `Formula.toNNF` -/

private def toNNFCode : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 0 => (2 + Nat.pair 1 p, 2 + Nat.pair 0 p)
    | 1 =>
      let a := toNNFCode p.unpair.1
      let b := toNNFCode p.unpair.2
      (2 + Nat.pair 3 (Nat.pair a.1 b.1), 2 + Nat.pair 2 (Nat.pair a.2 b.2))
    | 2 =>
      let a := toNNFCode p.unpair.1
      let b := toNNFCode p.unpair.2
      (2 + Nat.pair 2 (Nat.pair a.1 b.1), 2 + Nat.pair 3 (Nat.pair a.2 b.2))
    | 3 =>
      let a := toNNFCode p
      (a.2, a.1)
    | 4 =>
      let a := toNNFCode p
      (2 + Nat.pair 4 a.1, 2 + Nat.pair 4 a.2)
    | 5 => (2 + Nat.pair 5 p, 2 + Nat.pair 5 p)
    | 6 =>
      let a := toNNFCode p.unpair.2
      (2 + Nat.pair 7 (Nat.pair p.unpair.1 a.1), 2 + Nat.pair 6 (Nat.pair p.unpair.1 a.2))
    | 7 =>
      let a := toNNFCode p.unpair.2
      (2 + Nat.pair 6 (Nat.pair p.unpair.1 a.1), 2 + Nat.pair 7 (Nat.pair p.unpair.1 a.2))
    | _ => (0, 0)
termination_by n => n

private lemma toNNFCode_encode [Encodable α] (φ : Formula α ℕ) :
    toNNFCode (Encodable.encode φ) =
      (Encodable.encode (φ.toNNFAux false), Encodable.encode (φ.toNNFAux true)) := by
  induction φ with
  | bot =>
    simp [toNNFCode, encode_formula_bot, encode_nnf_bot, encode_nnf_top]
  | top =>
    simp [toNNFCode, encode_formula_top, encode_nnf_bot, encode_nnf_top]
  | atom a =>
    rw [encode_formula_atom, Nat.add_comm]; unfold toNNFCode
    simp [Nat.unpair_pair, encode_nnf_atom, encode_nnf_natom]
  | or φ ψ ih1 ih2 =>
    rw [encode_formula_or, Nat.add_comm]; unfold toNNFCode
    simp only [Nat.unpair_pair, ih1, ih2]
    simp [encode_nnf_or, encode_nnf_and]
  | and φ ψ ih1 ih2 =>
    rw [encode_formula_and, Nat.add_comm]; unfold toNNFCode
    simp only [Nat.unpair_pair, ih1, ih2]
    simp [encode_nnf_or, encode_nnf_and]
  | neg φ ih =>
    rw [encode_formula_neg, Nat.add_comm]; unfold toNNFCode
    simp [Nat.unpair_pair, ih]
  | next φ ih =>
    rw [encode_formula_next, Nat.add_comm]; unfold toNNFCode
    simp only [Nat.unpair_pair, ih]
    simp [encode_nnf_next]
  | var X =>
    rw [encode_formula_var, Nat.add_comm]; unfold toNNFCode
    simp [Nat.unpair_pair, encode_nnf_var]
  | fp σ X φ ih =>
    cases σ with
    | mu =>
      rw [encode_formula_fp_mu, Nat.add_comm]; unfold toNNFCode
      simp only [Nat.unpair_pair, ih]
      simp [encode_nnf_fp_mu, encode_nnf_fp_nu]
    | nu =>
      rw [encode_formula_fp_nu, Nat.add_comm]; unfold toNNFCode
      simp only [Nat.unpair_pair, ih]
      simp [encode_nnf_fp_mu, encode_nnf_fp_nu]

private lemma primrec_toNNFCode : Primrec toNNFCode := by
  let step : Unit → List (ℕ × ℕ) → Option (ℕ × ℕ) := fun _ hist ↦
    let n := hist.length
    if n = 0 then some (1, 0)
    else if n = 1 then some (0, 1)
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 0 then some (2 + Nat.pair 1 p, 2 + Nat.pair 0 p)
      else if tag = 1 then
        let a := hist[p.unpair.1]?.getD (0, 0)
        let b := hist[p.unpair.2]?.getD (0, 0)
        some (2 + Nat.pair 3 (Nat.pair a.1 b.1), 2 + Nat.pair 2 (Nat.pair a.2 b.2))
      else if tag = 2 then
        let a := hist[p.unpair.1]?.getD (0, 0)
        let b := hist[p.unpair.2]?.getD (0, 0)
        some (2 + Nat.pair 2 (Nat.pair a.1 b.1), 2 + Nat.pair 3 (Nat.pair a.2 b.2))
      else if tag = 3 then
        let a := hist[p]?.getD (0, 0)
        some (a.2, a.1)
      else if tag = 4 then
        let a := hist[p]?.getD (0, 0)
        some (2 + Nat.pair 4 a.1, 2 + Nat.pair 4 a.2)
      else if tag = 5 then some (2 + Nat.pair 5 p, 2 + Nat.pair 5 p)
      else if tag = 6 then
        let a := hist[p.unpair.2]?.getD (0, 0)
        some (2 + Nat.pair 7 (Nat.pair p.unpair.1 a.1), 2 + Nat.pair 6 (Nat.pair p.unpair.1 a.2))
      else if tag = 7 then
        let a := hist[p.unpair.2]?.getD (0, 0)
        some (2 + Nat.pair 6 (Nat.pair p.unpair.1 a.1), 2 + Nat.pair 7 (Nat.pair p.unpair.1 a.2))
      else some (0, 0)
  have hstep : Primrec₂ step := by
    have hn : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ q.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hk : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ q.2.length - 2) :=
      Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ (q.2.length - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ (q.2.length - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hp1 : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ ((q.2.length - 2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hp2 : Primrec (fun q : Unit × List (ℕ × ℕ) ↦ ((q.2.length - 2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    have hget : ∀ {idx : Unit × List (ℕ × ℕ) → ℕ}, Primrec idx →
        Primrec (fun q : Unit × List (ℕ × ℕ) ↦ (q.2[idx q]?).getD (0, 0)) := fun hidx ↦
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx) (Primrec.const (0, 0))
    have hmk : ∀ (t : ℕ) {f : Unit × List (ℕ × ℕ) → ℕ}, Primrec f →
        Primrec (fun q : Unit × List (ℕ × ℕ) ↦ 2 + Nat.pair t (f q)) := fun t _ hf ↦
      Primrec.nat_add.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const t) hf)
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some (1, 0))) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const (some (0, 1))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_some.comp (Primrec.pair (hmk 1 hp) (hmk 0 hp))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.option_some.comp (Primrec.pair
        (hmk 3 (Primrec₂.natPair.comp (Primrec.fst.comp (hget hp1)) (Primrec.fst.comp (hget hp2))))
        (hmk 2 (Primrec₂.natPair.comp (Primrec.snd.comp (hget hp1))
          (Primrec.snd.comp (hget hp2)))))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_some.comp (Primrec.pair
        (hmk 2 (Primrec₂.natPair.comp (Primrec.fst.comp (hget hp1)) (Primrec.fst.comp (hget hp2))))
        (hmk 3 (Primrec₂.natPair.comp (Primrec.snd.comp (hget hp1))
          (Primrec.snd.comp (hget hp2)))))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_some.comp (Primrec.pair
        (Primrec.snd.comp (hget hp)) (Primrec.fst.comp (hget hp)))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (Primrec.pair
        (hmk 4 (Primrec.fst.comp (hget hp))) (hmk 4 (Primrec.snd.comp (hget hp))))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (Primrec.pair (hmk 5 hp) (hmk 5 hp))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
      (Primrec.option_some.comp (Primrec.pair
        (hmk 7 (Primrec₂.natPair.comp hp1 (Primrec.fst.comp (hget hp2))))
        (hmk 6 (Primrec₂.natPair.comp hp1 (Primrec.snd.comp (hget hp2)))))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 7))
      (Primrec.option_some.comp (Primrec.pair
        (hmk 6 (Primrec₂.natPair.comp hp1 (Primrec.fst.comp (hget hp2))))
        (hmk 7 (Primrec₂.natPair.comp hp1 (Primrec.snd.comp (hget hp2))))))
      (Primrec.const (some (0, 0)))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ toNNFCode n) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, toNNFCode]
    | 1 => simp [step, toNNFCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map toNNFCode
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD (0, 0) = toNNFCode m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hne0 : k + 2 ≠ 0 := by omega
      have hne1 : k + 2 ≠ 1 := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (toNNFCode (k + 2))
      dsimp only [step]
      simp only [hlen, hne0, hne1, ↓reduceIte, hsub]
      conv_rhs => unfold toNNFCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 5 => simp
      | 1 | 2 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 3 | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 =>
        have hne : m + 8 ≠ 1 ∧ m + 8 ≠ 2 ∧ m + 8 ≠ 3 ∧ m + 8 ≠ 4 ∧
            m + 8 ≠ 5 ∧ m + 8 ≠ 6 ∧ m + 8 ≠ 7 := by omega
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
          hne.2.2.2.2.2.2])
  exact hrec.comp (Primrec.const ()) Primrec.id

theorem primrec_toNNF [Primcodable α] :
    Primrec (Formula.toNNF : Formula α ℕ → NNF α ℕ) := by
  rw [← Primrec.encode_iff]
  have h : (fun φ : Formula α ℕ ↦ Encodable.encode φ.toNNF) =
      fun φ ↦ (toNNFCode (Encodable.encode φ)).2 := by
    funext φ
    rw [Formula.toNNF_eq, toNNFCode_encode]
  rw [h]
  exact Primrec.snd.comp (primrec_toNNFCode.comp Primrec.encode)

/-! ### Code-Level `NNF.binderCount`, `NNF.renameUnique`, and `NNF.subformulas` -/

/-- Code-level binder count on encoded `NNF α ℕ`. -/
def nnfBinderCountCode : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 2 | 3 => nnfBinderCountCode p.unpair.1 + nnfBinderCountCode p.unpair.2
    | 4 => nnfBinderCountCode p
    | 6 | 7 => 1 + nnfBinderCountCode p.unpair.2
    | _ => 0
termination_by n => n

private lemma renameAux_snd_eq [Encodable α] (env : ℕ → ℕ) (next : ℕ) (ψ : NNF α ℕ) :
    (NNF.renameAux env next ψ).2 = next + nnfBinderCountCode (Encodable.encode ψ) := by
  induction ψ generalizing env next with
  | bot => simp [nnfBinderCountCode, encode_nnf_bot]
  | top => simp [nnfBinderCountCode, encode_nnf_top]
  | atom a =>
    rw [NNF.renameAux_atom, encode_nnf_atom, Nat.add_comm 2]
    unfold nnfBinderCountCode; simp [Nat.unpair_pair]
  | natom a =>
    rw [NNF.renameAux_natom, encode_nnf_natom, Nat.add_comm 2]
    unfold nnfBinderCountCode; simp [Nat.unpair_pair]
  | or a b iha ihb =>
    rw [NNF.renameAux_or, encode_nnf_or, Nat.add_comm 2]
    unfold nnfBinderCountCode
    simp only [Nat.unpair_pair]
    rw [ihb env (NNF.renameAux env next a).2, iha env next, Nat.add_assoc]
  | and a b iha ihb =>
    rw [NNF.renameAux_and, encode_nnf_and, Nat.add_comm 2]
    unfold nnfBinderCountCode
    simp only [Nat.unpair_pair]
    rw [ihb env (NNF.renameAux env next a).2, iha env next, Nat.add_assoc]
  | next a iha =>
    rw [NNF.renameAux_next, encode_nnf_next, Nat.add_comm 2]
    unfold nnfBinderCountCode
    simp only [Nat.unpair_pair]
    exact iha env next
  | var X =>
    rw [NNF.renameAux_var, encode_nnf_var, Nat.add_comm 2]
    unfold nnfBinderCountCode; simp [Nat.unpair_pair]
  | fp σ X a iha =>
    cases σ with
    | mu =>
      rw [NNF.renameAux_fp, encode_nnf_fp_mu, Nat.add_comm 2]
      unfold nnfBinderCountCode
      simp only [Nat.unpair_pair]
      rw [iha (updateEnv env X next) (next + 1)]
      omega
    | nu =>
      rw [NNF.renameAux_fp, encode_nnf_fp_nu, Nat.add_comm 2]
      unfold nnfBinderCountCode
      simp only [Nat.unpair_pair]
      rw [iha (updateEnv env X next) (next + 1)]
      omega

theorem nnfBinderCountCode_encode [Encodable α] (ψ : NNF α ℕ) :
    nnfBinderCountCode (Encodable.encode ψ) = ψ.binderCount := by
  rw [NNF.binderCount_eq, renameAux_snd_eq, Nat.zero_add]

theorem primrec_nnfBinderCountCode : Primrec nnfBinderCountCode := by
  let step : Unit → List ℕ → Option ℕ := fun _ hist ↦
    let n := hist.length
    if n < 2 then some 0
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 2 ∨ tag = 3 then
        some ((hist[p.unpair.1]?.getD 0) + (hist[p.unpair.2]?.getD 0))
      else if tag = 4 then some (hist[p]?.getD 0)
      else if tag = 6 ∨ tag = 7 then some (1 + (hist[p.unpair.2]?.getD 0))
      else some 0
  have hstep : Primrec₂ step := by
    have hn : Primrec (fun q : Unit × List ℕ ↦ q.2.length) := Primrec.list_length.comp Primrec.snd
    have hk : Primrec (fun q : Unit × List ℕ ↦ q.2.length - 2) :=
      Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun q : Unit × List ℕ ↦ (q.2.length - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun q : Unit × List ℕ ↦ (q.2.length - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hp1 : Primrec (fun q : Unit × List ℕ ↦ ((q.2.length - 2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hp2 : Primrec (fun q : Unit × List ℕ ↦ ((q.2.length - 2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    have hget : ∀ {idx : Unit × List ℕ → ℕ}, Primrec idx →
        Primrec (fun q : Unit × List ℕ ↦ (q.2[idx q]?).getD 0) := fun hidx ↦
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx) (Primrec.const 0)
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const (some 0)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 2)).or
        (Primrec.eq.comp htag (Primrec.const 3)))
      (Primrec.option_some.comp (Primrec.nat_add.comp (hget hp1) (hget hp2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (hget hp)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.nat_add.comp (Primrec.const 1) (hget hp2)))
      (Primrec.const (some 0))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ nnfBinderCountCode n) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, nnfBinderCountCode]
    | 1 => simp [step, nnfBinderCountCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map nnfBinderCountCode
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD 0 = nnfBinderCountCode m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (nnfBinderCountCode (k + 2))
      dsimp only [step]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold nnfBinderCountCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 1 | 5 => simp
      | 2 | 3 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 =>
        have hne : m + 8 ≠ 2 ∧ m + 8 ≠ 3 ∧ m + 8 ≠ 4 ∧ m + 8 ≠ 6 ∧ m + 8 ≠ 7 := by omega
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2])
  exact hrec.comp (Primrec.const ()) Primrec.id

private def nnfRenameAuxCode : List (ℕ × ℕ) × ℕ × ℕ → ℕ
  | (_, _, 0) => 0
  | (_, _, 1) => 1
  | (env, next, k + 2) =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 0 => k + 2
    | 1 => k + 2
    | 2 =>
      let r1 := nnfRenameAuxCode (env, next, p.unpair.1)
      let r2 := nnfRenameAuxCode (env, next + nnfBinderCountCode p.unpair.1, p.unpair.2)
      2 + Nat.pair 2 (Nat.pair r1 r2)
    | 3 =>
      let r1 := nnfRenameAuxCode (env, next, p.unpair.1)
      let r2 := nnfRenameAuxCode (env, next + nnfBinderCountCode p.unpair.1, p.unpair.2)
      2 + Nat.pair 3 (Nat.pair r1 r2)
    | 4 => 2 + Nat.pair 4 (nnfRenameAuxCode (env, next, p))
    | 5 => 2 + Nat.pair 5 ((env.lookup p).getD 0)
    | 6 =>
      let r := nnfRenameAuxCode ((p.unpair.1, next) :: env, next + 1, p.unpair.2)
      2 + Nat.pair 6 (Nat.pair next r)
    | 7 =>
      let r := nnfRenameAuxCode ((p.unpair.1, next) :: env, next + 1, p.unpair.2)
      2 + Nat.pair 7 (Nat.pair next r)
    | _ => 0
termination_by b => b.2.2

/-- Code-level `NNF.renameUnique` on encoded `NNF α ℕ`. -/
def nnfRenameUniqueCode (n : ℕ) : ℕ :=
  nnfRenameAuxCode ([], 0, n)

private lemma nnfRenameAuxCode_encode [Encodable α] (envL : List (ℕ × ℕ)) (next : ℕ)
    (ψ : NNF α ℕ) :
    nnfRenameAuxCode (envL, next, Encodable.encode ψ) =
      Encodable.encode (NNF.renameAux (fun X ↦ (envL.lookup X).getD 0) next ψ).1 := by
  induction ψ generalizing envL next with
  | bot => simp [nnfRenameAuxCode, encode_nnf_bot]
  | top => simp [nnfRenameAuxCode, encode_nnf_top]
  | atom a =>
    rw [NNF.renameAux_atom, encode_nnf_atom, Nat.add_comm]
    unfold nnfRenameAuxCode; simp [Nat.unpair_pair]
  | natom a =>
    rw [NNF.renameAux_natom, encode_nnf_natom, Nat.add_comm]
    unfold nnfRenameAuxCode; simp [Nat.unpair_pair]
  | or a b iha ihb =>
    rw [NNF.renameAux_or, encode_nnf_or, Nat.add_comm]
    unfold nnfRenameAuxCode
    simp only [Nat.unpair_pair, encode_nnf_or]
    rw [iha envL next, renameAux_snd_eq, ihb envL _]
  | and a b iha ihb =>
    rw [NNF.renameAux_and, encode_nnf_and, Nat.add_comm]
    unfold nnfRenameAuxCode
    simp only [Nat.unpair_pair, encode_nnf_and]
    rw [iha envL next, renameAux_snd_eq, ihb envL _]
  | next a iha =>
    rw [NNF.renameAux_next, encode_nnf_next, Nat.add_comm]
    unfold nnfRenameAuxCode
    simp only [Nat.unpair_pair, encode_nnf_next]
    rw [iha envL next]
  | var X =>
    rw [NNF.renameAux_var, encode_nnf_var, Nat.add_comm]
    unfold nnfRenameAuxCode
    simp [Nat.unpair_pair, encode_nnf_var]
  | fp σ X a iha =>
    have hupd : (fun Y ↦ (((X, next) :: envL).lookup Y).getD 0) =
        updateEnv (fun Y ↦ (envL.lookup Y).getD 0) X next := by
      funext Y
      by_cases hYX : Y = X
      · subst hYX; simp [List.lookup]
      · simp [List.lookup, beq_false_of_ne hYX, updateEnv_of_ne _ _ hYX]
    cases σ with
    | mu =>
      rw [NNF.renameAux_fp, encode_nnf_fp_mu, Nat.add_comm]
      unfold nnfRenameAuxCode
      simp only [Nat.unpair_pair, encode_nnf_fp_mu]
      rw [iha ((X, next) :: envL) (next + 1), hupd]
    | nu =>
      rw [NNF.renameAux_fp, encode_nnf_fp_nu, Nat.add_comm]
      unfold nnfRenameAuxCode
      simp only [Nat.unpair_pair, encode_nnf_fp_nu]
      rw [iha ((X, next) :: envL) (next + 1), hupd]

theorem nnfRenameUniqueCode_encode [Encodable α] (ψ : NNF α ℕ) :
    nnfRenameUniqueCode (Encodable.encode ψ) = Encodable.encode ψ.renameUnique := by
  rw [nnfRenameUniqueCode, NNF.renameUnique_eq, nnfRenameAuxCode_encode]
  rfl

theorem primrec_nnfRenameUniqueCode : Primrec nnfRenameUniqueCode := by
  let β := List (ℕ × ℕ) × ℕ × ℕ
  let m : β → ℕ := fun b ↦ b.2.2
  let l : β → List β := fun b ↦
    let env := b.1
    let next := b.2.1
    let n := b.2.2
    if n < 2 then []
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 2 ∨ tag = 3 then
        [(env, next, p.unpair.1), (env, next + nnfBinderCountCode p.unpair.1, p.unpair.2)]
      else if tag = 4 then [(env, next, p)]
      else if tag = 6 ∨ tag = 7 then [((p.unpair.1, next) :: env, next + 1, p.unpair.2)]
      else []
  let g : β → List ℕ → Option ℕ := fun b rs ↦
    let env := b.1
    let next := b.2.1
    let n := b.2.2
    if n = 0 then some 0
    else if n = 1 then some 1
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 0 ∨ tag = 1 then some n
      else if tag = 2 then some (2 + Nat.pair 2 (Nat.pair (rs[0]?.getD 0) (rs[1]?.getD 0)))
      else if tag = 3 then some (2 + Nat.pair 3 (Nat.pair (rs[0]?.getD 0) (rs[1]?.getD 0)))
      else if tag = 4 then some (2 + Nat.pair 4 (rs[0]?.getD 0))
      else if tag = 5 then some (2 + Nat.pair 5 ((env.lookup p).getD 0))
      else if tag = 6 then some (2 + Nat.pair 6 (Nat.pair next (rs[0]?.getD 0)))
      else if tag = 7 then some (2 + Nat.pair 7 (Nat.pair next (rs[0]?.getD 0)))
      else some 0
  have hm : Primrec m := Primrec.snd.comp Primrec.snd
  have hl : Primrec l := by
    have henv : Primrec (fun b : β ↦ b.1) := Primrec.fst
    have hnext : Primrec (fun b : β ↦ b.2.1) := Primrec.fst.comp Primrec.snd
    have hn : Primrec (fun b : β ↦ b.2.2) := Primrec.snd.comp Primrec.snd
    have hk : Primrec (fun b : β ↦ b.2.2 - 2) := Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun b : β ↦ (b.2.2 - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun b : β ↦ (b.2.2 - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hp1 : Primrec (fun b : β ↦ ((b.2.2 - 2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hp2 : Primrec (fun b : β ↦ ((b.2.2 - 2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2)) (Primrec.const []) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 2)).or
        (Primrec.eq.comp htag (Primrec.const 3)))
      (Primrec.list_cons.comp
        (Primrec.pair henv (Primrec.pair hnext hp1))
        (Primrec.list_cons.comp
          (Primrec.pair henv
            (Primrec.pair (Primrec.nat_add.comp hnext (primrec_nnfBinderCountCode.comp hp1)) hp2))
          (Primrec.const []))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.list_cons.comp (Primrec.pair henv (Primrec.pair hnext hp)) (Primrec.const [])) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.list_cons.comp (Primrec.pair hp1 hnext) henv)
          (Primrec.pair (Primrec.nat_add.comp hnext (Primrec.const 1)) hp2))
        (Primrec.const []))
      (Primrec.const [])
  have hg : Primrec₂ g := by
    have henv : Primrec (fun q : β × List ℕ ↦ q.1.1) := Primrec.fst.comp Primrec.fst
    have hnext : Primrec (fun q : β × List ℕ ↦ q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hn : Primrec (fun q : β × List ℕ ↦ q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec (fun q : β × List ℕ ↦ q.1.2.2 - 2) :=
      Primrec.nat_sub.comp hn (Primrec.const 2)
    have htag : Primrec (fun q : β × List ℕ ↦ (q.1.2.2 - 2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hk)
    have hp : Primrec (fun q : β × List ℕ ↦ (q.1.2.2 - 2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hk)
    have hr0 : Primrec (fun q : β × List ℕ ↦ (q.2[0]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
        (Primrec.const 0)
    have hr1 : Primrec (fun q : β × List ℕ ↦ (q.2[1]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1))
        (Primrec.const 0)
    have hmk : ∀ (t : ℕ) {f : β × List ℕ → ℕ}, Primrec f →
        Primrec (fun q : β × List ℕ ↦ 2 + Nat.pair t (f q)) := fun t _ hf ↦
      Primrec.nat_add.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const t) hf)
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some 0)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const (some 1)) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 0)).or
        (Primrec.eq.comp htag (Primrec.const 1)))
      (Primrec.option_some.comp hn) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.option_some.comp (hmk 2 (Primrec₂.natPair.comp hr0 hr1))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.option_some.comp (hmk 3 (Primrec₂.natPair.comp hr0 hr1))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (hmk 4 hr0)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.option_some.comp (hmk 5
        (Primrec.option_getD.comp (Primrec.listLookup.comp hp henv) (Primrec.const 0)))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
      (Primrec.option_some.comp (hmk 6 (Primrec₂.natPair.comp hnext hr0))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 7))
      (Primrec.option_some.comp (hmk 7 (Primrec₂.natPair.comp hnext hr0)))
      (Primrec.const (some 0))
  have haux : Primrec nnfRenameAuxCode :=
    Primrec.nat_omega_rec' nnfRenameAuxCode hm hl hg (by
      rintro ⟨env, next, n⟩ b' hb'
      match n with
      | 0 => simp [l] at hb'
      | 1 => simp [l] at hb'
      | k + 2 =>
        have hnotlt : ¬ (k + 2 < 2) := by omega
        have hsub : k + 2 - 2 = k := by omega
        obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
        dsimp only [l] at hb'
        simp only [hnotlt, ↓reduceIte, hsub] at hb'
        split_ifs at hb'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl <;> assumption
        · simp only [List.mem_singleton] at hb'
          subst hb'; exact hp
        · simp only [List.mem_singleton] at hb'
          subst hb'; exact hp2
        · simp at hb') (by
      rintro ⟨env, next, n⟩
      match n with
      | 0 => simp [g, l, nnfRenameAuxCode]
      | 1 => simp [g, l, nnfRenameAuxCode]
      | k + 2 =>
        have hnotlt : ¬ (k + 2 < 2) := by omega
        have hne0 : k + 2 ≠ 0 := by omega
        have hne1 : k + 2 ≠ 1 := by omega
        have hsub : k + 2 - 2 = k := by omega
        dsimp only [g, l]
        simp only [hne0, hne1, hnotlt, ↓reduceIte, hsub]
        conv_rhs => unfold nnfRenameAuxCode
        dsimp only
        match htag : k.unpair.1 with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
        | r + 8 =>
          have hne : r + 8 ≠ 1 ∧ r + 8 ≠ 2 ∧ r + 8 ≠ 3 ∧ r + 8 ≠ 4 ∧
              r + 8 ≠ 5 ∧ r + 8 ≠ 6 ∧ r + 8 ≠ 7 := by omega
          simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
            hne.2.2.2.2.2.2])
  exact haux.comp (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const 0) Primrec.id))

/-- Code-level list of encoded subformulas on encoded `NNF α ℕ`. -/
def nnfSubformulasCode : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1]
  | k + 2 =>
    let tag := k.unpair.1
    let p := k.unpair.2
    have hp : p < k + 2 := Nat.lt_of_le_of_lt (Nat.unpair_right_le k) (by omega)
    have hp1 : p.unpair.1 < k + 2 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
    have hp2 : p.unpair.2 < k + 2 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
    match tag with
    | 2 | 3 => (k + 2) :: (nnfSubformulasCode p.unpair.1 ++ nnfSubformulasCode p.unpair.2)
    | 4 => (k + 2) :: nnfSubformulasCode p
    | 6 | 7 => (k + 2) :: nnfSubformulasCode p.unpair.2
    | _ => [k + 2]
termination_by n => n

theorem nnfSubformulasCode_encode [Encodable α] (ψ : NNF α ℕ) :
    nnfSubformulasCode (Encodable.encode ψ) = ψ.subformulas.map Encodable.encode := by
  induction ψ with
  | bot => simp [nnfSubformulasCode, encode_nnf_bot]
  | top => simp [nnfSubformulasCode, encode_nnf_top]
  | atom a =>
    rw [NNF.subformulas_atom, encode_nnf_atom, Nat.add_comm]
    unfold nnfSubformulasCode; simp [Nat.unpair_pair, encode_nnf_atom, Nat.add_comm]
  | natom a =>
    rw [NNF.subformulas_natom, encode_nnf_natom, Nat.add_comm]
    unfold nnfSubformulasCode; simp [Nat.unpair_pair, encode_nnf_natom, Nat.add_comm]
  | or a b iha ihb =>
    rw [NNF.subformulas_or, encode_nnf_or, Nat.add_comm]
    unfold nnfSubformulasCode
    simp only [Nat.unpair_pair, List.map_cons, List.map_append, iha, ihb, encode_nnf_or,
      Nat.add_comm]
  | and a b iha ihb =>
    rw [NNF.subformulas_and, encode_nnf_and, Nat.add_comm]
    unfold nnfSubformulasCode
    simp only [Nat.unpair_pair, List.map_cons, List.map_append, iha, ihb, encode_nnf_and,
      Nat.add_comm]
  | next a iha =>
    rw [NNF.subformulas_next, encode_nnf_next, Nat.add_comm]
    unfold nnfSubformulasCode
    simp only [Nat.unpair_pair, List.map_cons, iha, encode_nnf_next, Nat.add_comm]
  | var X =>
    rw [NNF.subformulas_var, encode_nnf_var, Nat.add_comm]
    unfold nnfSubformulasCode; simp [Nat.unpair_pair, encode_nnf_var, Nat.add_comm]
  | fp σ X a iha =>
    cases σ with
    | mu =>
      rw [NNF.subformulas_fp, encode_nnf_fp_mu, Nat.add_comm]
      unfold nnfSubformulasCode
      simp only [Nat.unpair_pair, List.map_cons, iha, encode_nnf_fp_mu, Nat.add_comm]
    | nu =>
      rw [NNF.subformulas_fp, encode_nnf_fp_nu, Nat.add_comm]
      unfold nnfSubformulasCode
      simp only [Nat.unpair_pair, List.map_cons, iha, encode_nnf_fp_nu, Nat.add_comm]

theorem primrec_nnfSubformulasCode : Primrec nnfSubformulasCode := by
  let step : Unit → List (List ℕ) → Option (List ℕ) := fun _ hist ↦
    let n := hist.length
    if n < 2 then some [n]
    else
      let k := n - 2
      let tag := k.unpair.1
      let p := k.unpair.2
      if tag = 2 ∨ tag = 3 then
        some (n :: ((hist[p.unpair.1]?.getD []) ++ (hist[p.unpair.2]?.getD [])))
      else if tag = 4 then some (n :: (hist[p]?.getD []))
      else if tag = 6 ∨ tag = 7 then some (n :: (hist[p.unpair.2]?.getD []))
      else some [n]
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
    have hsing : Primrec (fun q : Unit × List (List ℕ) ↦ [q.2.length]) :=
      Primrec.list_cons.comp hn (Primrec.const [])
    refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 2))
      (Primrec.option_some.comp hsing) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 2)).or
        (Primrec.eq.comp htag (Primrec.const 3)))
      (Primrec.option_some.comp (Primrec.list_cons.comp hn
        (Primrec.list_append.comp (hget hp1) (hget hp2)))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.option_some.comp (Primrec.list_cons.comp hn (hget hp))) ?_
    refine Primrec.ite ((Primrec.eq.comp htag (Primrec.const 6)).or
        (Primrec.eq.comp htag (Primrec.const 7)))
      (Primrec.option_some.comp (Primrec.list_cons.comp hn (hget hp2)))
      (Primrec.option_some.comp hsing)
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ nnfSubformulasCode n) hstep (by
    intro u n
    cases u
    match n with
    | 0 => simp [step, nnfSubformulasCode]
    | 1 => simp [step, nnfSubformulasCode]
    | k + 2 =>
      let hist := (List.range (k + 2)).map nnfSubformulasCode
      have hlen : hist.length = k + 2 := by simp [hist]
      have hget_lt : ∀ m < k + 2, (hist[m]?).getD [] = nnfSubformulasCode m :=
        fun m hm ↦ by simp [hist, hm]
      obtain ⟨hp, hp1, hp2⟩ := unpair_lt_add_two k
      have hnotlt : ¬ (k + 2 < 2) := by omega
      have hsub : k + 2 - 2 = k := by omega
      change step () hist = some (nnfSubformulasCode (k + 2))
      dsimp only [step]
      simp only [hlen, hnotlt, ↓reduceIte, hsub]
      conv_rhs => unfold nnfSubformulasCode
      dsimp only
      match htag : k.unpair.1 with
      | 0 | 1 | 5 => simp
      | 2 | 3 => simp [hget_lt _ hp1, hget_lt _ hp2]
      | 4 => simp [hget_lt _ hp]
      | 6 | 7 => simp [hget_lt _ hp2]
      | m + 8 =>
        have hne : m + 8 ≠ 2 ∧ m + 8 ≠ 3 ∧ m + 8 ≠ 4 ∧ m + 8 ≠ 6 ∧ m + 8 ≠ 7 := by omega
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2])
  exact hrec.comp (Primrec.const ()) Primrec.id

end Papers.arxiv_2607_08181
