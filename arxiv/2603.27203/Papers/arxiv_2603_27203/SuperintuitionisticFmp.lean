module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Logic.Intuitionistic.Kripke
public import PaperLib.Logic.Intuitionistic.Intermediate
public import Papers.arxiv_2603_27203.DescriptiveCoding

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Encodable.Basic
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Data.Nat.BitIndices

/-!
# Degrees of the Finite Model Property for Superintuitionistic Logics

Formalizes **Remark 3.9** and **Remark 3.10** of Aguilera,
Bezhanishvili, and Takahashi (*The Cardinalities of Intervals of Equational Theories and Logics*,
`arXiv:2603.27203v2`), using standard Lean axioms only:

- Hilbert characterization of `IntermediateLogic` membership in Cantor space via the nine
  intuitionistic Hilbert axioms (`IntProvable.axI1`–`axD3`, `axEFQ`), modus ponens, and
  simultaneous uniform substitution (`IntFormula.bind`).
- Finite nonempty poset Kripke frames `FinPosetFrame` (`kripkeValidOn_iff_exists_finPosetFrame`),
  `siFFr`, `siFmpSpan`, `siDegreeFmp`, and non-vacuity (`ipcLogic_mem_siFmpSpan_self`,
  `one_le_siDegreeFmp`, `ipcLogic_nonvacuous`).
- Primitive-recursive coding (`encodeIntFormula`, `validIntCode`, `substIntCode`,
  `isFinPosetCode`, `isUpperSetBitmask`, `evalIntCodeVec`, `siValBool`) and $\Pi^0_1(L_0)$
  bound `codedExtSI_isPi0In_one`.
- **Remark 3.9**: `siFmpSpan_isPi0In_two` ($\Pi^0_2(L_0 \oplus L)$) and
  `si_degree_fmp_dichotomy` (`siDegreeFmp L₀ L ≤ ℵ₀ ∨ siDegreeFmp L₀ L = 2 ^ ℵ₀`).
- **Remark 3.10**: `siFmpSpan_ordConnected`, `siFFr_sSup_eq_iInter`, and `siFmpSpan_eq_Icc`
  (`siFmpSpan L₀ L = Set.Icc (sInf (siFmpSpan L₀ L)) (sSup (siFmpSpan L₀ L))`).

## Source correspondence

`main.tex` (lines 440–450): `\label{remark degree si}` and
Remark 3.10.
-/

public section

open Set Function Cardinal
open scoped Computability

namespace Papers.arxiv_2603_27203

/-! ### Hilbert axioms and intuitionistic formula coding -/

section IntCoding
private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  rw [Nat.pair]; split_ifs <;> nlinarith
private lemma unpair_rl_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.1 < c :=
  lt_of_le_of_lt (Nat.unpair_left_le _) ((lt_pair_of_pos h).trans_eq (Nat.pair_unpair c))
private lemma unpair_rr_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.2 < c :=
  lt_of_le_of_lt (Nat.unpair_right_le _) ((lt_pair_of_pos h).trans_eq (Nat.pair_unpair c))
private lemma primrec_decide_of_primrecPred {α : Type*} [Primcodable α] {P : α → Prop}
    (h : PrimrecPred P) (inst : ∀ a, Decidable (P a)) :
    Primrec fun a ↦ @decide (P a) (inst a) := by
  rcases h with ⟨_, h₀⟩; exact h₀.of_eq fun a ↦ by simp [decide_eq_decide]
/-- Decoding a natural number `e` to a list of natural numbers via `Encodable (List ℕ)`. -/
def decodeIntNatList (e : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) e).getD []
lemma decodeIntNatList_def (e : ℕ) :
    decodeIntNatList e = (Encodable.decode (α := List ℕ) e).getD [] := by rw [decodeIntNatList]
@[simp, grind =] lemma decodeIntNatList_encode (l : List ℕ) :
    decodeIntNatList (Encodable.encode l) = l := by
  simp [decodeIntNatList_def]
private lemma primrec_decodeIntNatList : Primrec decodeIntNatList :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])

/-- Pairing-based Gödel numbering of `IntFormula ℕ`. -/
def encodeIntFormula : IntFormula ℕ → ℕ
  | .var p => Nat.pair 0 p
  | .bot => Nat.pair 1 0
  | .and φ ψ => Nat.pair 2 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))
  | .or φ ψ => Nat.pair 3 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))
  | .imp φ ψ => Nat.pair 4 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))

@[simp, grind =] lemma encodeIntFormula_var (p : ℕ) :
    encodeIntFormula (.var p) = Nat.pair 0 p := by rw [encodeIntFormula]
@[simp, grind =] lemma encodeIntFormula_bot :
    encodeIntFormula .bot = Nat.pair 1 0 := by rw [encodeIntFormula]
@[simp, grind =] lemma encodeIntFormula_and (φ ψ : IntFormula ℕ) : encodeIntFormula (φ.and ψ) =
    Nat.pair 2 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ)) := by rw [encodeIntFormula]
@[simp, grind =] lemma encodeIntFormula_or (φ ψ : IntFormula ℕ) : encodeIntFormula (φ.or ψ) =
    Nat.pair 3 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ)) := by rw [encodeIntFormula]
@[simp, grind =] lemma encodeIntFormula_imp (φ ψ : IntFormula ℕ) : encodeIntFormula (φ.imp ψ) =
    Nat.pair 4 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ)) := by rw [encodeIntFormula]

/-- `encodeIntFormula` is injective on `IntFormula ℕ`. -/
theorem encodeIntFormula_injective : Function.Injective encodeIntFormula := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp only [encodeIntFormula, Nat.pair_eq_pair] at h <;>
    first | exact congrArg _ h.2 | omega
  | bot => cases ψ <;> simp only [encodeIntFormula, Nat.pair_eq_pair] at h <;>
    first | rfl | omega
  | and φ₁ φ₂ ih₁ ih₂ => cases ψ <;> simp only [encodeIntFormula, Nat.pair_eq_pair] at h <;>
    first | exact congrArg₂ IntFormula.and (ih₁ h.2.1) (ih₂ h.2.2) | omega
  | or φ₁ φ₂ ih₁ ih₂ => cases ψ <;> simp only [encodeIntFormula, Nat.pair_eq_pair] at h <;>
    first | exact congrArg₂ IntFormula.or (ih₁ h.2.1) (ih₂ h.2.2) | omega
  | imp φ₁ φ₂ ih₁ ih₂ => cases ψ <;> simp only [encodeIntFormula, Nat.pair_eq_pair] at h <;>
    first | exact congrArg₂ IntFormula.imp (ih₁ h.2.1) (ih₂ h.2.2) | omega

private lemma le_pair_bin {p a b t : ℕ} (h : p ≤ a ∨ p ≤ b) : p ≤ Nat.pair t (Nat.pair a b) :=
  h.elim (fun ha ↦ ha.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair t _)))
    (fun hb ↦ hb.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair t _)))

private lemma le_encodeIntFormula_of_mem_varSet :
    ∀ {φ : IntFormula ℕ} {p : ℕ}, p ∈ φ.varSet → p ≤ encodeIntFormula φ
  | .var q, p, hp => by
    rw [IntFormula.varSet_var, Set.mem_singleton_iff] at hp
    rw [hp, encodeIntFormula_var]; exact Nat.right_le_pair 0 q
  | .bot, _, hp => by simp at hp
  | .and _ _, _, hp => by
    rw [IntFormula.varSet_and] at hp
    exact le_pair_bin (hp.imp le_encodeIntFormula_of_mem_varSet le_encodeIntFormula_of_mem_varSet)
  | .or _ _, _, hp => by
    rw [IntFormula.varSet_or] at hp
    exact le_pair_bin (hp.imp le_encodeIntFormula_of_mem_varSet le_encodeIntFormula_of_mem_varSet)
  | .imp _ _, _, hp => by
    rw [IntFormula.varSet_imp] at hp
    exact le_pair_bin (hp.imp le_encodeIntFormula_of_mem_varSet le_encodeIntFormula_of_mem_varSet)

private def intCodeRec {α σ : Type*} (fVar : α → ℕ → σ) (fBot : α → σ)
    (fAnd fOr fImp : α → σ → σ → σ) (fBad : α → σ) (a : α) (c : ℕ) : σ :=
  Nat.lt_wfRel.wf.fix (fun c rec ↦
    if c.unpair.1 = 0 then fVar a c.unpair.2
    else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
    else if h2 : c.unpair.1 = 2 then
      fAnd a (rec c.unpair.2.unpair.1 (unpair_rl_lt (h2 ▸ Nat.two_pos)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h2 ▸ Nat.two_pos)))
    else if h3 : c.unpair.1 = 3 then
      fOr a (rec c.unpair.2.unpair.1 (unpair_rl_lt (h3 ▸ Nat.succ_pos 2)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h3 ▸ Nat.succ_pos 2)))
    else if h4 : c.unpair.1 = 4 then
      fImp a (rec c.unpair.2.unpair.1 (unpair_rl_lt (h4 ▸ Nat.succ_pos 3)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h4 ▸ Nat.succ_pos 3)))
    else fBad a) c

private lemma intCodeRec_eq {α σ : Type*} (fVar : α → ℕ → σ) (fBot : α → σ)
    (fAnd fOr fImp : α → σ → σ → σ) (fBad : α → σ) (a : α) (c : ℕ) :
    intCodeRec fVar fBot fAnd fOr fImp fBad a c =
      (if c.unpair.1 = 0 then fVar a c.unpair.2
      else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
      else if c.unpair.1 = 2 then
        fAnd a (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.1)
          (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.2)
      else if c.unpair.1 = 3 then
        fOr a (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.1)
          (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.2)
      else if c.unpair.1 = 4 then
        fImp a (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.1)
          (intCodeRec fVar fBot fAnd fOr fImp fBad a c.unpair.2.unpair.2)
      else fBad a) := by
  rw [intCodeRec, WellFounded.fix_eq]
  by_cases h0 : c.unpair.1 = 0; · simp [h0]
  by_cases h1 : c.unpair.1 = 1; · simp [h1]
  by_cases h2 : c.unpair.1 = 2; · simp [h2]; rfl
  by_cases h3 : c.unpair.1 = 3; · simp [h3]; rfl
  by_cases h4 : c.unpair.1 = 4; · simp [h4]; rfl
  simp [h0, h1, h2, h3, h4]

private theorem primrec₂_intCodeRec {α σ : Type*} [Primcodable α] [Primcodable σ] [Inhabited σ]
    {fVar : α → ℕ → σ} {fBot : α → σ} {fAnd fOr fImp : α → σ → σ → σ} {fBad : α → σ}
    (hfVar : Primrec₂ fVar) (hfBot : Primrec fBot)
    (hfAnd : Primrec fun p : α × σ × σ ↦ fAnd p.1 p.2.1 p.2.2)
    (hfOr : Primrec fun p : α × σ × σ ↦ fOr p.1 p.2.1 p.2.2)
    (hfImp : Primrec fun p : α × σ × σ ↦ fImp p.1 p.2.1 p.2.2)
    (hfBad : Primrec fBad) :
    Primrec₂ (intCodeRec fVar fBot fAnd fOr fImp fBad) := by
  let g : α → List σ → Option σ := fun a l ↦
    let c := l.length
    some (if c.unpair.1 = 0 then fVar a c.unpair.2
      else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
      else if c.unpair.1 = 2 then
        fAnd a (l.getD c.unpair.2.unpair.1 default) (l.getD c.unpair.2.unpair.2 default)
      else if c.unpair.1 = 3 then
        fOr a (l.getD c.unpair.2.unpair.1 default) (l.getD c.unpair.2.unpair.2 default)
      else if c.unpair.1 = 4 then
        fImp a (l.getD c.unpair.2.unpair.1 default) (l.getD c.unpair.2.unpair.2 default)
      else fBad a)
  have hg : Primrec₂ g := by
    have hc : Primrec fun p : α × List σ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
    have harg := Primrec.snd.comp (Primrec.unpair.comp hc)
    have ha1 := Primrec.fst.comp (Primrec.unpair.comp harg)
    have ha2 := Primrec.snd.comp (Primrec.unpair.comp harg)
    have hpairArgs := Primrec.fst.pair (((Primrec.list_getD default).comp Primrec.snd ha1).pair
      ((Primrec.list_getD default).comp Primrec.snd ha2))
    exact Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hfVar.comp Primrec.fst harg) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
          (hfBot.comp Primrec.fst) (hfBad.comp Primrec.fst)) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) (hfAnd.comp hpairArgs) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (hfOr.comp hpairArgs) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (hfImp.comp hpairArgs) <|
      (hfBad.comp Primrec.fst)
  refine Primrec.nat_strong_rec (intCodeRec fVar fBot fAnd fOr fImp fBad) hg fun a c ↦ ?_
  dsimp only [g]; congr 1; rw [intCodeRec_eq]
  simp only [List.length_map, List.length_range]
  split_ifs with h0 h1 h1z h2 h3 h4 <;> first
  | rfl
  | have hlt1 := unpair_rl_lt (c := c) (by omega)
    have hlt2 := unpair_rr_lt (c := c) (by omega)
    simp [List.getD, hlt1, hlt2]

/-- Boolean decision procedure checking whether `c : ℕ` codes a valid intuitionistic formula. -/
def validIntCode (c : ℕ) : Bool :=
  intCodeRec (fun _ _ ↦ true) (fun _ ↦ true)
    (fun _ b₁ b₂ ↦ b₁ && b₂) (fun _ b₁ b₂ ↦ b₁ && b₂) (fun _ b₁ b₂ ↦ b₁ && b₂)
    (fun _ ↦ false) () c

private lemma validIntCode_bin_iff {c t : ℕ} (ht : c.unpair.1 = t) (htpos : 0 < t)
    (mk : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ)
    (hmk : ∀ φ ψ, encodeIntFormula (mk φ ψ) =
      Nat.pair t (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ)))
    (hdisj : ∀ χ : IntFormula ℕ,
      (∃ φ ψ, χ = mk φ ψ) ∨ (encodeIntFormula χ).unpair.1 ≠ t)
    (ih : ∀ m < c, validIntCode m = true ↔ ∃ φ, encodeIntFormula φ = m) :
    (validIntCode c.unpair.2.unpair.1 && validIntCode c.unpair.2.unpair.2) = true ↔
      ∃ χ : IntFormula ℕ, encodeIntFormula χ = c := by
  have hlt1 : c.unpair.2.unpair.1 < c := unpair_rl_lt (ht ▸ htpos)
  have hlt2 : c.unpair.2.unpair.2 < c := unpair_rr_lt (ht ▸ htpos)
  simp only [Bool.and_eq_true, ih _ hlt1, ih _ hlt2]
  refine ⟨fun ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ ↦ ⟨mk φ ψ, by
    rw [hmk, hφ, hψ, Nat.pair_unpair, ← ht, Nat.pair_unpair]⟩, fun ⟨χ, hχ⟩ ↦ ?_⟩
  rcases hdisj χ with ⟨φ, ψ, rfl⟩ | hne
  · rw [← hχ, hmk, Nat.unpair_pair, Nat.unpair_pair]; exact ⟨⟨φ, rfl⟩, ⟨ψ, rfl⟩⟩
  · exact absurd (hχ ▸ ht) hne

/-- `validIntCode c = true` iff `c` lies in the range of `encodeIntFormula`. -/
@[simp, grind =]
theorem validIntCode_eq_true_iff (c : ℕ) :
    validIntCode c = true ↔ ∃ φ : IntFormula ℕ, encodeIntFormula φ = c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rw [validIntCode, intCodeRec_eq]
    split_ifs with h0 h1 h1z h2 h3 h4
    · exact ⟨fun _ ↦ ⟨.var c.unpair.2, by rw [encodeIntFormula_var, ← h0, Nat.pair_unpair]⟩,
        fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ ⟨.bot, by rw [encodeIntFormula_bot, ← h1, ← h1z, Nat.pair_unpair]⟩,
        fun _ ↦ rfl⟩
    · simp only [false_iff]; rintro ⟨φ, hφ⟩
      cases φ <;> simp only [encodeIntFormula] at hφ <;>
        (rw [← hφ, Nat.unpair_pair] at h1 h1z; omega)
    · change (validIntCode c.unpair.2.unpair.1 && validIntCode c.unpair.2.unpair.2) = true ↔ _
      exact validIntCode_bin_iff h2 (by omega) IntFormula.and encodeIntFormula_and
        (fun | .and φ ψ => .inl ⟨φ, ψ, rfl⟩
             | .var _ | .bot | .or _ _ | .imp _ _ => .inr (by simp [encodeIntFormula])) ih
    · change (validIntCode c.unpair.2.unpair.1 && validIntCode c.unpair.2.unpair.2) = true ↔ _
      exact validIntCode_bin_iff h3 (by omega) IntFormula.or encodeIntFormula_or
        (fun | .or φ ψ => .inl ⟨φ, ψ, rfl⟩
             | .var _ | .bot | .and _ _ | .imp _ _ => .inr (by simp [encodeIntFormula])) ih
    · change (validIntCode c.unpair.2.unpair.1 && validIntCode c.unpair.2.unpair.2) = true ↔ _
      exact validIntCode_bin_iff h4 (by omega) IntFormula.imp encodeIntFormula_imp
        (fun | .imp φ ψ => .inl ⟨φ, ψ, rfl⟩
             | .var _ | .bot | .and _ _ | .or _ _ => .inr (by simp [encodeIntFormula])) ih
    · simp only [false_iff]; rintro ⟨φ, rfl⟩
      cases φ <;> simp [encodeIntFormula] at h0 h1 h2 h3 h4

/-- `validIntCode` is primitive recursive. -/
theorem primrec_validIntCode : Primrec validIntCode := by
  have hconst : Primrec₂ (fun (_ : Unit) (_ : ℕ) ↦ true) := Primrec.const true
  have hbin : Primrec fun p : Unit × Bool × Bool ↦ p.2.1 && p.2.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (primrec₂_intCodeRec hconst (Primrec.const true) hbin hbin hbin
    (Primrec.const false)).comp (Primrec.const ()) Primrec.id

/-- Coded simultaneous substitution along an encoded list `σEnc` of replacement codes. -/
def substIntCode (σEnc c : ℕ) : ℕ :=
  intCodeRec (fun σEnc p ↦ (decodeIntNatList σEnc).getD p (Nat.pair 0 p)) (fun _ ↦ Nat.pair 1 0)
    (fun _ c₁ c₂ ↦ Nat.pair 2 (Nat.pair c₁ c₂))
    (fun _ c₁ c₂ ↦ Nat.pair 3 (Nat.pair c₁ c₂))
    (fun _ c₁ c₂ ↦ Nat.pair 4 (Nat.pair c₁ c₂)) (fun _ ↦ 0) σEnc c

/-- `substIntCode` is primitive recursive. -/
theorem primrec₂_substIntCode : Primrec₂ substIntCode := by
  have hp : ∀ t : ℕ, Primrec fun p : ℕ × ℕ × ℕ ↦ Nat.pair t (Nat.pair p.2.1 p.2.2) :=
    fun t ↦ Primrec₂.natPair.comp (Primrec.const t)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact primrec₂_intCodeRec
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (primrec_decodeIntNatList.comp Primrec.fst) Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))
    (Primrec.const (Nat.pair 1 0)) (hp 2) (hp 3) (hp 4) (Primrec.const 0)

/-- Correctness of `substIntCode` on `encodeIntFormula φ` whenever `σEnc` agrees with `σ` on
`φ.varSet`. -/
theorem substIntCode_encode {σEnc : ℕ} {σ : ℕ → IntFormula ℕ} :
    ∀ {φ : IntFormula ℕ},
      (∀ p ∈ φ.varSet, (decodeIntNatList σEnc).getD p (Nat.pair 0 p) = encodeIntFormula (σ p)) →
      substIntCode σEnc (encodeIntFormula φ) = encodeIntFormula (φ.bind σ)
  | .var p, hσ => by
    rw [substIntCode, intCodeRec_eq]
    simp only [encodeIntFormula_var, Nat.unpair_pair, ↓reduceIte, IntFormula.bind_var]
    exact hσ p (Set.mem_singleton p)
  | .bot, _ => by rw [substIntCode, intCodeRec_eq]; simp
  | .and φ ψ, hσ => by
    rw [substIntCode, intCodeRec_eq]; simp only [encodeIntFormula_and, Nat.unpair_pair,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, IntFormula.bind_and]
    exact congrArg (Nat.pair 2) (congrArg₂ Nat.pair
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_left _ hp))
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_right _ hp)))
  | .or φ ψ, hσ => by
    rw [substIntCode, intCodeRec_eq]; simp only [encodeIntFormula_or, Nat.unpair_pair,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, IntFormula.bind_or]
    exact congrArg (Nat.pair 3) (congrArg₂ Nat.pair
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_left _ hp))
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_right _ hp)))
  | .imp φ ψ, hσ => by
    rw [substIntCode, intCodeRec_eq]; simp only [encodeIntFormula_imp, Nat.unpair_pair,
      OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, IntFormula.bind_imp]
    exact congrArg (Nat.pair 4) (congrArg₂ Nat.pair
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_left _ hp))
      (substIntCode_encode fun p hp ↦ hσ p (Set.mem_union_right _ hp)))

/-- Predicate asserting every entry in `decodeIntNatList σEnc` is a valid intuitionistic formula
code. -/
def ValidIntSubstEnc (σEnc : ℕ) : Prop :=
  ∀ j < (decodeIntNatList σEnc).length, validIntCode ((decodeIntNatList σEnc).getD j 0) = true

lemma validIntSubstEnc_def (σEnc : ℕ) : ValidIntSubstEnc σEnc =
    (∀ j < (decodeIntNatList σEnc).length,
      validIntCode ((decodeIntNatList σEnc).getD j 0) = true) := by rw [ValidIntSubstEnc]

@[simp, grind =] lemma validIntSubstEnc_iff (σEnc : ℕ) :
    ValidIntSubstEnc σEnc ↔
      ∀ j < (decodeIntNatList σEnc).length,
        validIntCode ((decodeIntNatList σEnc).getD j 0) = true := Iff.rfl

/-- `ValidIntSubstEnc` is a primitive-recursive predicate. -/
theorem primrecPred_validIntSubstEnc : PrimrecPred ValidIntSubstEnc :=
  PrimrecRel.forall_lt_bound (Primrec.list_length.comp primrec_decodeIntNatList)
    (Primrec.eq.comp
      (primrec_validIntCode.comp
        ((Primrec.list_getD 0).comp (primrec_decodeIntNatList.comp Primrec.fst) Primrec.snd))
      (Primrec.const true))

private lemma exists_subst_of_validIntSubstEnc {σEnc : ℕ} (hσ : ValidIntSubstEnc σEnc) :
    ∃ σ : ℕ → IntFormula ℕ, ∀ φ : IntFormula ℕ,
      substIntCode σEnc (encodeIntFormula φ) = encodeIntFormula (φ.bind σ) := by
  classical
  let l := decodeIntNatList σEnc
  let σ : ℕ → IntFormula ℕ := fun p ↦
    if hp : p < l.length then ((validIntCode_eq_true_iff _).mp (hσ p hp)).choose else .var p
  refine ⟨σ, fun φ ↦ substIntCode_encode fun p _ ↦ ?_⟩
  by_cases hp : p < l.length
  · have hsp := ((validIntCode_eq_true_iff _).mp (hσ p hp)).choose_spec
    simp only [σ, hp, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hp, Option.getD_some,
      l] at hsp ⊢
    exact hsp.symm
  · simp [σ, hp, List.getD, l]

private lemma exists_validIntSubstEnc_of_subst (σ : ℕ → IntFormula ℕ) (φ : IntFormula ℕ) :
    ∃ σEnc : ℕ, ValidIntSubstEnc σEnc ∧
      substIntCode σEnc (encodeIntFormula φ) = encodeIntFormula (φ.bind σ) := by
  let l : List ℕ := (List.range (encodeIntFormula φ + 1)).map fun p ↦ encodeIntFormula (σ p)
  refine ⟨Encodable.encode l, fun j hj ↦ ?_, ?_⟩
  · rw [decodeIntNatList_encode] at hj ⊢
    simp only [l, List.length_map, List.length_range] at hj
    exact (validIntCode_eq_true_iff _).mpr ⟨σ j, by simp [l, List.getD, hj]⟩
  · refine substIntCode_encode fun p hp ↦ ?_
    have hlt := Nat.lt_succ_of_le (le_encodeIntFormula_of_mem_varSet hp)
    rw [decodeIntNatList_encode]; simp [l, List.getD, hlt]

/-- Intuitionistic Hilbert axiom `(I1)`: `p₀ → (p₁ → p₀)`. -/
def intAxI1 : IntFormula ℕ := (IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 0))
/-- Intuitionistic Hilbert axiom `(I2)`: `(p₀ → (p₁ → p₂)) → ((p₀ → p₁) → (p₀ → p₂))`. -/
def intAxI2 : IntFormula ℕ :=
  ((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 2))).imp
    (((IntFormula.var 0).imp (IntFormula.var 1)).imp ((IntFormula.var 0).imp (IntFormula.var 2)))
/-- Intuitionistic Hilbert axiom `(C1)`: `(p₀ ∧ p₁) → p₀`. -/
def intAxC1 : IntFormula ℕ := ((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 0)
/-- Intuitionistic Hilbert axiom `(C2)`: `(p₀ ∧ p₁) → p₁`. -/
def intAxC2 : IntFormula ℕ := ((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 1)
/-- Intuitionistic Hilbert axiom `(C3)`: `p₀ → (p₁ → (p₀ ∧ p₁))`. -/
def intAxC3 : IntFormula ℕ :=
  (IntFormula.var 0).imp ((IntFormula.var 1).imp ((IntFormula.var 0).and (IntFormula.var 1)))
/-- Intuitionistic Hilbert axiom `(D1)`: `p₀ → (p₀ ∨ p₁)`. -/
def intAxD1 : IntFormula ℕ := (IntFormula.var 0).imp ((IntFormula.var 0).or (IntFormula.var 1))
/-- Intuitionistic Hilbert axiom `(D2)`: `p₁ → (p₀ ∨ p₁)`. -/
def intAxD2 : IntFormula ℕ := (IntFormula.var 1).imp ((IntFormula.var 0).or (IntFormula.var 1))
/-- Intuitionistic Hilbert axiom `(D3)`: `(p₀ → p₂) → ((p₁ → p₂) → ((p₀ ∨ p₁) → p₂))`. -/
def intAxD3 : IntFormula ℕ :=
  ((IntFormula.var 0).imp (IntFormula.var 2)).imp
    (((IntFormula.var 1).imp (IntFormula.var 2)).imp
      (((IntFormula.var 0).or (IntFormula.var 1)).imp (IntFormula.var 2)))
/-- Intuitionistic Hilbert axiom `(EFQ)`: `⊥ → p₀`. -/
def intAxEFQ : IntFormula ℕ := IntFormula.bot.imp (IntFormula.var 0)

lemma intAxI1_def :
    intAxI1 = (IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 0)) := by rw [intAxI1]
lemma intAxI2_def : intAxI2 = ((IntFormula.var 0).imp ((IntFormula.var 1).imp
    (IntFormula.var 2))).imp (((IntFormula.var 0).imp (IntFormula.var 1)).imp
    ((IntFormula.var 0).imp (IntFormula.var 2))) := by rw [intAxI2]
lemma intAxC1_def :
    intAxC1 = ((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 0) := by rw [intAxC1]
lemma intAxC2_def :
    intAxC2 = ((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 1) := by rw [intAxC2]
lemma intAxC3_def : intAxC3 = (IntFormula.var 0).imp ((IntFormula.var 1).imp
    ((IntFormula.var 0).and (IntFormula.var 1))) := by rw [intAxC3]
lemma intAxD1_def :
    intAxD1 = (IntFormula.var 0).imp ((IntFormula.var 0).or (IntFormula.var 1)) := by rw [intAxD1]
lemma intAxD2_def :
    intAxD2 = (IntFormula.var 1).imp ((IntFormula.var 0).or (IntFormula.var 1)) := by rw [intAxD2]
lemma intAxD3_def : intAxD3 = ((IntFormula.var 0).imp (IntFormula.var 2)).imp
    (((IntFormula.var 1).imp (IntFormula.var 2)).imp
      (((IntFormula.var 0).or (IntFormula.var 1)).imp (IntFormula.var 2))) := by rw [intAxD3]
lemma intAxEFQ_def : intAxEFQ = IntFormula.bot.imp (IntFormula.var 0) := by rw [intAxEFQ]

private lemma isIntermediateCarrier_iff_hilbert (S : Set (IntFormula ℕ)) :
    (∀ ⦃φ : IntFormula ℕ⦄, IntProvable ∅ φ → φ ∈ S) ∧
      (∀ ⦃φ ψ : IntFormula ℕ⦄, φ.imp ψ ∈ S → φ ∈ S → ψ ∈ S) ∧
      (∀ ⦃φ : IntFormula ℕ⦄, φ ∈ S → ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ S) ↔
      intAxI1 ∈ S ∧ intAxI2 ∈ S ∧ intAxC1 ∈ S ∧ intAxC2 ∈ S ∧ intAxC3 ∈ S ∧
      intAxD1 ∈ S ∧ intAxD2 ∈ S ∧ intAxD3 ∈ S ∧ intAxEFQ ∈ S ∧
      (∀ φ ψ : IntFormula ℕ, φ.imp ψ ∈ S → φ ∈ S → ψ ∈ S) ∧
      (∀ φ : IntFormula ℕ, ∀ σ : ℕ → IntFormula ℕ, φ ∈ S → φ.bind σ ∈ S) := by
  constructor
  · rintro ⟨hipc, hmp, hsub⟩
    exact ⟨hipc (.axI1 _ _), hipc (.axI2 _ _ _), hipc (.axC1 _ _), hipc (.axC2 _ _),
      hipc (.axC3 _ _), hipc (.axD1 _ _), hipc (.axD2 _ _), hipc (.axD3 _ _ _), hipc (.axEFQ _),
      fun _ _ h₁ h₂ ↦ hmp h₁ h₂, fun _ σ h ↦ hsub h σ⟩
  · rintro ⟨hI1, hI2, hC1, hC2, hC3, hD1, hD2, hD3, hEFQ, hmp, hsub⟩
    refine ⟨fun φ hφ ↦ ?_, fun _ _ h₁ h₂ ↦ hmp _ _ h₁ h₂, fun _ h σ ↦ hsub _ σ h⟩
    induction hφ with
    | hyp h => exact h.elim
    | mp _ _ ih₁ ih₂ => exact hmp _ _ ih₁ ih₂
    | axI1 a b => simpa [intAxI1_def] using hsub _ (fun n ↦ if n = 0 then a else b) hI1
    | axI2 a b c =>
      simpa [intAxI2_def] using hsub _ (fun n ↦ if n = 0 then a else if n = 1 then b else c) hI2
    | axC1 a b => simpa [intAxC1_def] using hsub _ (fun n ↦ if n = 0 then a else b) hC1
    | axC2 a b => simpa [intAxC2_def] using hsub _ (fun n ↦ if n = 0 then a else b) hC2
    | axC3 a b => simpa [intAxC3_def] using hsub _ (fun n ↦ if n = 0 then a else b) hC3
    | axD1 a b => simpa [intAxD1_def] using hsub _ (fun n ↦ if n = 0 then a else b) hD1
    | axD2 a b => simpa [intAxD2_def] using hsub _ (fun n ↦ if n = 0 then a else b) hD2
    | axD3 a b c =>
      simpa [intAxD3_def] using hsub _ (fun n ↦ if n = 0 then a else if n = 1 then b else c) hD3
    | axEFQ a => simpa [intAxEFQ_def] using hsub _ (fun _ ↦ a) hEFQ

/-- Cantor-space coding of an intermediate logic `L : IntermediateLogic`. -/
noncomputable def encodeIntLogic (L : IntermediateLogic) : ℕ → Bool :=
  realOfSet (encodeIntFormula '' (L : Set (IntFormula ℕ)))

lemma encodeIntLogic_def (L : IntermediateLogic) :
    encodeIntLogic L = realOfSet (encodeIntFormula '' (L : Set (IntFormula ℕ))) := by
  rw [encodeIntLogic]

@[grind =] lemma encodeIntLogic_apply_eq_true (L : IntermediateLogic) (c : ℕ) :
    encodeIntLogic L c = true ↔ ∃ φ ∈ L, encodeIntFormula φ = c := by
  simp [encodeIntLogic]

@[simp, grind =] lemma encodeIntLogic_encode (L : IntermediateLogic) (φ : IntFormula ℕ) :
    encodeIntLogic L (encodeIntFormula φ) = true ↔ φ ∈ L := by
  simp [encodeIntLogic_apply_eq_true, encodeIntFormula_injective.eq_iff]

/-- `encodeIntLogic` is injective on `IntermediateLogic`. -/
theorem encodeIntLogic_injective : Function.Injective encodeIntLogic := fun L₁ L₂ h ↦
  IntermediateLogic.coe_inj.mp <| encodeIntFormula_injective.image_injective
    (by simpa [encodeIntLogic] using congrArg realSet h)

/-- Coded set of all superintuitionistic extensions of `L₀` in Cantor space `ℕ → Bool`. -/
noncomputable def codedExtSI (L₀ : IntermediateLogic) : Set (ℕ → Bool) :=
  encodeIntLogic '' {L : IntermediateLogic | L₀ ≤ L}

lemma codedExtSI_def (L₀ : IntermediateLogic) :
    codedExtSI L₀ = encodeIntLogic '' {L : IntermediateLogic | L₀ ≤ L} := by rw [codedExtSI]

private theorem mem_codedExtSI_iff (L₀ : IntermediateLogic) (x : ℕ → Bool) :
    x ∈ codedExtSI L₀ ↔
      (∀ k : ℕ, x k = true → validIntCode k = true) ∧
      (x (encodeIntFormula intAxI1) = true ∧ x (encodeIntFormula intAxI2) = true ∧
        x (encodeIntFormula intAxC1) = true ∧ x (encodeIntFormula intAxC2) = true ∧
        x (encodeIntFormula intAxC3) = true ∧ x (encodeIntFormula intAxD1) = true ∧
        x (encodeIntFormula intAxD2) = true ∧ x (encodeIntFormula intAxD3) = true ∧
        x (encodeIntFormula intAxEFQ) = true) ∧
      (∀ p : ℕ, x (Nat.pair 4 p) = true → x p.unpair.1 = true → x p.unpair.2 = true) ∧
      (∀ p : ℕ, x p.unpair.1 = true → ValidIntSubstEnc p.unpair.2 →
        x (substIntCode p.unpair.2 p.unpair.1) = true) ∧
      (∀ k : ℕ, encodeIntLogic L₀ k = true → x k = true) := by
  constructor
  · rintro ⟨L, hle, rfl⟩
    obtain ⟨hI1, hI2, hC1, hC2, hC3, hD1, hD2, hD3, hEFQ, hmp, hsub⟩ :=
      (isIntermediateCarrier_iff_hilbert (L : Set (IntFormula ℕ))).mp
        ⟨fun _ h ↦ L.intProvable_mem h, fun _ _ h₁ h₂ ↦ L.mp_mem h₁ h₂,
          fun _ h σ ↦ L.bind_mem h σ⟩
    refine ⟨fun k hk ↦ ?_, ⟨(encodeIntLogic_encode L _).mpr hI1,
      (encodeIntLogic_encode L _).mpr hI2, (encodeIntLogic_encode L _).mpr hC1,
      (encodeIntLogic_encode L _).mpr hC2, (encodeIntLogic_encode L _).mpr hC3,
      (encodeIntLogic_encode L _).mpr hD1, (encodeIntLogic_encode L _).mpr hD2,
      (encodeIntLogic_encode L _).mpr hD3, (encodeIntLogic_encode L _).mpr hEFQ⟩,
      fun p h4 h1 ↦ ?_, fun p hp1 hv ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨φ, _, rfl⟩ := (encodeIntLogic_apply_eq_true L k).mp hk
      exact (validIntCode_eq_true_iff _).mpr ⟨φ, rfl⟩
    · obtain ⟨χ, hχL, hχeq⟩ := (encodeIntLogic_apply_eq_true L (Nat.pair 4 p)).mp h4
      cases χ with
      | imp φ ψ =>
        simp only [encodeIntFormula_imp, Nat.pair_eq_pair, true_and] at hχeq
        rw [← hχeq, Nat.unpair_pair, encodeIntLogic_encode] at h1 ⊢
        exact hmp φ ψ hχL h1
      | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at hχeq; omega
    · obtain ⟨φ, hφL, hφeq⟩ := (encodeIntLogic_apply_eq_true L p.unpair.1).mp hp1
      obtain ⟨σ, hσ⟩ := exists_subst_of_validIntSubstEnc hv
      rw [← hφeq, hσ φ, encodeIntLogic_encode]; exact hsub φ σ hφL
    · obtain ⟨φ, hφ, rfl⟩ := (encodeIntLogic_apply_eq_true L₀ k).mp hk
      exact (encodeIntLogic_encode L φ).mpr (hle hφ)
  · rintro ⟨hval, ⟨hI1, hI2, hC1, hC2, hC3, hD1, hD2, hD3, hEFQ⟩, hmp, hsub, hext⟩
    let S : Set (IntFormula ℕ) := {φ | x (encodeIntFormula φ) = true}
    have hcar : (∀ ⦃φ : IntFormula ℕ⦄, IntProvable ∅ φ → φ ∈ S) ∧
        (∀ ⦃φ ψ : IntFormula ℕ⦄, φ.imp ψ ∈ S → φ ∈ S → ψ ∈ S) ∧
        (∀ ⦃φ : IntFormula ℕ⦄, φ ∈ S → ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ S) := by
      refine (isIntermediateCarrier_iff_hilbert S).mpr ⟨hI1, hI2, hC1, hC2, hC3, hD1, hD2, hD3,
        hEFQ, fun φ ψ h1 h2 ↦ ?_, fun φ σ hφ ↦ ?_⟩
      · have h := hmp (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ)) h1
        simp only [Nat.unpair_pair] at h; exact h h2
      · obtain ⟨σEnc, hσval, hσeq⟩ := exists_validIntSubstEnc_of_subst σ φ
        have h := hsub (Nat.pair (encodeIntFormula φ) σEnc)
        simp only [Nat.unpair_pair] at h
        change x (encodeIntFormula (φ.bind σ)) = true
        rw [← hσeq]; exact h hφ hσval
    let L : IntermediateLogic := ⟨S, hcar.1, hcar.2.1, hcar.2.2⟩
    refine ⟨L, fun φ hφ ↦ hext (encodeIntFormula φ) ((encodeIntLogic_encode L₀ φ).mpr hφ), ?_⟩
    funext k
    cases hxk : x k with
    | true =>
      obtain ⟨φ, rfl⟩ := (validIntCode_eq_true_iff k).mp (hval k hxk)
      exact (encodeIntLogic_encode L φ).mpr hxk
    | false =>
      by_contra hne
      have ht : encodeIntLogic L k = true := by cases h : encodeIntLogic L k <;> simp_all
      obtain ⟨φ, hφ, rfl⟩ := (encodeIntLogic_apply_eq_true L k).mp ht
      change x (encodeIntFormula φ) = true at hφ
      rw [hxk] at hφ; cases hφ

/-- The coded lattice `codedExtSI L₀` of extensions of `L₀` is $\Pi^0_1(L_0)$. -/
theorem codedExtSI_isPi0In_one (L₀ : IntermediateLogic) :
    IsPi0In 1 (encodeIntLogic L₀) (codedExtSI L₀) := by
  let a₀ := encodeIntLogic L₀
  let S1 : Set (ℕ → Bool) := {x | ∀ k, x k = true → validIntCode k = true}
  let S2 : Set (ℕ → Bool) := {x |
    x (encodeIntFormula intAxI1) = true ∧ x (encodeIntFormula intAxI2) = true ∧
    x (encodeIntFormula intAxC1) = true ∧ x (encodeIntFormula intAxC2) = true ∧
    x (encodeIntFormula intAxC3) = true ∧ x (encodeIntFormula intAxD1) = true ∧
    x (encodeIntFormula intAxD2) = true ∧ x (encodeIntFormula intAxD3) = true ∧
    x (encodeIntFormula intAxEFQ) = true}
  let S3 : Set (ℕ → Bool) := {x |
    ∀ p : ℕ, x (Nat.pair 4 p) = true → x p.unpair.1 = true → x p.unpair.2 = true}
  let S4 : Set (ℕ → Bool) := {x | ∀ p : ℕ, x p.unpair.1 = true →
    ValidIntSubstEnc p.unpair.2 → x (substIntCode p.unpair.2 p.unpair.1) = true}
  let S5 : Set (ℕ → Bool) := {x | ∀ k : ℕ, a₀ k = true → x k = true}
  have h1 : IsPi0In 1 a₀ S1 :=
    isPi0In_one_iff.mpr ⟨_, (isRecFam_query_left a₀ Primrec.id).himp
      (isRecFam_of_primrecPred a₀ (Primrec.eq.comp primrec_validIntCode (Primrec.const true))),
      by ext x; simp [S1, imp_iff_not_or]⟩
  have hax : ∀ φ : IntFormula ℕ,
      IsRecFam a₀ (fun _ : ℕ ↦ {x : ℕ → Bool | x (encodeIntFormula φ) = true}) :=
    fun φ ↦ isRecFam_query_left a₀ (Primrec.const (encodeIntFormula φ))
  have h2 : IsPi0In 1 a₀ S2 := isPi0In_one_iff.mpr ⟨_,
    (hax intAxI1).inter ((hax intAxI2).inter ((hax intAxC1).inter ((hax intAxC2).inter
      ((hax intAxC3).inter ((hax intAxD1).inter ((hax intAxD2).inter
        ((hax intAxD3).inter (hax intAxEFQ)))))))), by ext x; simp [S2]⟩
  have h3 : IsPi0In 1 a₀ S3 := isPi0In_one_iff.mpr ⟨_, ((isRecFam_query_left a₀
    (Primrec₂.natPair.comp (Primrec.const 4) Primrec.id)).inter
      (isRecFam_query_left a₀ (Primrec.fst.comp Primrec.unpair))).himp
    (isRecFam_query_left a₀ (Primrec.snd.comp Primrec.unpair)),
    by ext x; simp [S3, imp_iff_not_or, or_assoc]⟩
  have h4 : IsPi0In 1 a₀ S4 := isPi0In_one_iff.mpr ⟨_, ((isRecFam_query_left a₀
    (Primrec.fst.comp Primrec.unpair)).inter (isRecFam_of_primrecPred a₀
      (primrecPred_validIntSubstEnc.comp (Primrec.snd.comp Primrec.unpair)))).himp
    (isRecFam_query_left a₀ (primrec₂_substIntCode.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair))), by ext x; simp [S4, imp_iff_not_or, or_assoc]⟩
  have h5 : IsPi0In 1 a₀ S5 := isPi0In_one_iff.mpr ⟨_, (isRecFam_query_right a₀ Primrec.id).himp
    (isRecFam_query_left a₀ Primrec.id), by ext x; simp [S5, imp_iff_not_or]⟩
  have hall := h1.inter_one (h2.inter_one (h3.inter_one (h4.inter_one h5)))
  have heq : codedExtSI L₀ = S1 ∩ (S2 ∩ (S3 ∩ (S4 ∩ S5))) := by
    ext x; simpa only [Set.mem_inter_iff, S1, S2, S3, S4, S5, Set.mem_ofPred_eq] using
      mem_codedExtSI_iff L₀ x
  rwa [heq]

end IntCoding

/-! ### Finite poset Kripke frames, fmp span, and non-vacuity -/

section FinitePosetFrames

/-- Canonical representative of a finite nonempty partially ordered Kripke frame
`(Fin (size + 1), le)`. -/
structure FinPosetFrame where
  /-- One less than the number of worlds (`size + 1 ≥ 1`). -/
  size : ℕ
  /-- Decidable partial-order relation on `Fin (size + 1)`. -/
  le : Fin (size + 1) → Fin (size + 1) → Bool
  /-- Reflexivity of `le`. -/
  refl : ∀ x : Fin (size + 1), le x x = true
  /-- Transitivity of `le`. -/
  trans : ∀ x y z : Fin (size + 1), le x y = true → le y z = true → le x z = true
  /-- Antisymmetry of `le`. -/
  antisym : ∀ x y : Fin (size + 1), le x y = true → le y x = true → x = y

/-- World carrier for `F : FinPosetFrame`, carrying `F.le` as its `PartialOrder` without
colliding with `Fin`'s linear order. -/
structure FinPosetWorld (F : FinPosetFrame) where
  /-- Underlying index in `Fin (F.size + 1)`. -/
  toFin : Fin (F.size + 1)
  deriving DecidableEq

@[ext] lemma FinPosetWorld.ext {F : FinPosetFrame} {x y : FinPosetWorld F}
    (h : x.toFin = y.toFin) : x = y := by cases x; cases y; exact congrArg _ h

/-- Partial order on `FinPosetWorld F` induced by `F.le`. -/
scoped instance instPartialOrderFinPosetWorld (F : FinPosetFrame) :
    PartialOrder (FinPosetWorld F) where
  le x y := F.le x.toFin y.toFin = true
  lt x y := F.le x.toFin y.toFin = true ∧ ¬ F.le y.toFin x.toFin = true
  le_refl x := F.refl x.toFin
  le_trans _ _ _ := F.trans _ _ _
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hxy hyx := FinPosetWorld.ext (F.antisym _ _ hxy hyx)

@[simp, grind =] lemma FinPosetWorld.le_iff {F : FinPosetFrame} (x y : FinPosetWorld F) :
    x ≤ y ↔ F.le x.toFin y.toFin = true := Iff.rfl

/-- `Fintype` instance on `FinPosetWorld F` transferred from `Fin (F.size + 1)`. -/
scoped instance instFintypeFinPosetWorld (F : FinPosetFrame) : Fintype (FinPosetWorld F) :=
  Fintype.ofEquiv (Fin (F.size + 1)) ⟨FinPosetWorld.mk, FinPosetWorld.toFin, fun _ ↦ rfl,
    fun ⟨_⟩ ↦ rfl⟩

/-- `Nonempty` instance on `FinPosetWorld F` witnessed by world `0`. -/
scoped instance instNonemptyFinPosetWorld (F : FinPosetFrame) : Nonempty (FinPosetWorld F) :=
  ⟨⟨0⟩⟩

/-- Intuitionistic Kripke frame validity `F ⊨ φ` on `F : FinPosetFrame`. -/
def FinPosetFrame.Valid (F : FinPosetFrame) (φ : IntFormula ℕ) : Prop :=
  IntFormula.KripkeValidOn (FinPosetWorld F) φ

lemma FinPosetFrame.valid_def (F : FinPosetFrame) (φ : IntFormula ℕ) :
    F.Valid φ = IntFormula.KripkeValidOn (FinPosetWorld F) φ := by rw [FinPosetFrame.Valid]

@[simp, grind =] lemma FinPosetFrame.valid_iff (F : FinPosetFrame) (φ : IntFormula ℕ) :
    F.Valid φ ↔ IntFormula.KripkeValidOn (FinPosetWorld F) φ := Iff.rfl

/-- Every finite nonempty partially ordered Kripke frame `(W, ≤)` validates the exact same
intuitionistic formulas as some canonical representative `F : FinPosetFrame`. -/
theorem kripkeValidOn_iff_exists_finPosetFrame {W : Type*} [PartialOrder W] [Finite W]
    [Nonempty W] :
    ∃ F : FinPosetFrame, ∀ φ : IntFormula ℕ, IntFormula.KripkeValidOn W φ ↔ F.Valid φ := by
  classical
  let _ := Fintype.ofFinite W
  let n : ℕ := Fintype.card W - 1
  have hn : Fintype.card W = n + 1 := by have := Fintype.card_pos (α := W); omega
  let e : W ≃ Fin (n + 1) := (Fintype.equivFin W).trans (finCongr hn)
  let F : FinPosetFrame :=
    { size := n
      le := fun x y ↦ decide (e.symm x ≤ e.symm y)
      refl := fun _ ↦ by simp
      trans := fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
      antisym := fun _ _ h1 h2 ↦ by
        simp only [decide_eq_true_eq] at h1 h2; exact e.symm.injective (le_antisymm h1 h2) }
  let eo : W ≃o FinPosetWorld F :=
    { toFun := fun w ↦ ⟨e w⟩
      invFun := fun x ↦ e.symm x.toFin
      left_inv := e.symm_apply_apply
      right_inv := fun ⟨_⟩ ↦ by simp
      map_rel_iff' := by simp [FinPosetWorld.le_iff, F] }
  exact ⟨F, fun _ ↦
    ⟨IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism eo eo.surjective,
      IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism eo.symm eo.symm.surjective⟩⟩

/-- The intermediate logic validated by a finite poset frame `F : FinPosetFrame`. -/
def FinPosetFrame.logic (F : FinPosetFrame) : IntermediateLogic where
  carrier := {φ : IntFormula ℕ | F.Valid φ}
  intProvable_mem' _ h := IntProvable.kripkeValidOn h
  mp_mem' _ _ h₁ h₂ V w := (IntFormula.forces_imp ..).mp (h₁ V w) le_rfl (h₂ V w)
  bind_mem' _ h σ := IntFormula.KripkeValidOn.bind h σ

lemma FinPosetFrame.logic_def (F : FinPosetFrame) :
    (F.logic : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | F.Valid φ} := by
  rw [FinPosetFrame.logic]; rfl
@[simp, grind =] lemma FinPosetFrame.mem_logic_iff {F : FinPosetFrame} {φ : IntFormula ℕ} :
    φ ∈ F.logic ↔ F.Valid φ := by
  change φ ∈ (F.logic : Set (IntFormula ℕ)) ↔ _; rw [FinPosetFrame.logic_def]; rfl
/-- **Remark 3.9**: finite poset frames validating `L`. -/
def siFFr (L : IntermediateLogic) : Set FinPosetFrame :=
  {F : FinPosetFrame | ∀ φ ∈ L, F.Valid φ}
lemma siFFr_def (L : IntermediateLogic) :
    siFFr L = {F : FinPosetFrame | ∀ φ ∈ L, F.Valid φ} := by rw [siFFr]
@[simp, grind =] lemma mem_siFFr_iff {L : IntermediateLogic} {F : FinPosetFrame} :
    F ∈ siFFr L ↔ ∀ φ ∈ L, F.Valid φ := Iff.rfl
/-- **Remark 3.9**: fmp span of `L` above `L₀` among intermediate
logics. -/
def siFmpSpan (L₀ L : IntermediateLogic) : Set IntermediateLogic :=
  {L' : IntermediateLogic | L₀ ≤ L' ∧ siFFr L' = siFFr L}
lemma siFmpSpan_def (L₀ L : IntermediateLogic) :
    siFmpSpan L₀ L = {L' : IntermediateLogic | L₀ ≤ L' ∧ siFFr L' = siFFr L} := by
  rw [siFmpSpan]
@[simp, grind =] lemma mem_siFmpSpan_iff {L₀ L L' : IntermediateLogic} :
    L' ∈ siFmpSpan L₀ L ↔ L₀ ≤ L' ∧ siFFr L' = siFFr L := Iff.rfl
/-- **Remark 3.9**: degree of fmp of `L` above `L₀`. -/
noncomputable def siDegreeFmp (L₀ L : IntermediateLogic) : Cardinal :=
  #(siFmpSpan L₀ L)
lemma siDegreeFmp_def (L₀ L : IntermediateLogic) :
    siDegreeFmp L₀ L = #(siFmpSpan L₀ L) := by rw [siDegreeFmp]
/-- Any `L` extending `L₀` belongs to its own fmp span `siFmpSpan L₀ L`. -/
theorem mem_siFmpSpan_self {L₀ L : IntermediateLogic} (hL : L₀ ≤ L) :
    L ∈ siFmpSpan L₀ L := ⟨hL, rfl⟩
/-- Every intermediate logic `L` belongs to its own fmp span over `ipcLogic`. -/
theorem ipcLogic_mem_siFmpSpan_self (L : IntermediateLogic) :
    L ∈ siFmpSpan ipcLogic L := mem_siFmpSpan_self bot_le
/-- Any `L` extending `L₀` has superintuitionistic degree of fmp at least `1`. -/
theorem one_le_siDegreeFmp {L₀ L : IntermediateLogic} (hL : L₀ ≤ L) :
    1 ≤ siDegreeFmp L₀ L := by
  rw [siDegreeFmp_def]
  exact Cardinal.one_le_iff_ne_zero.mpr
    (Cardinal.mk_ne_zero_iff.mpr ⟨⟨L, mem_siFmpSpan_self hL⟩⟩)
/-- Non-vacuity: every `L : IntermediateLogic` belongs to `siFmpSpan ipcLogic L`. -/
theorem ipcLogic_nonvacuous (L : IntermediateLogic) :
    L ∈ siFmpSpan ipcLogic L := ipcLogic_mem_siFmpSpan_self L
/-- Non-vacuity of the minimal intermediate logic `ipcLogic`: `⊥ ∉ ipcLogic` and
`ipcLogic ∈ siFmpSpan ipcLogic ipcLogic`. -/
theorem ipcLogic_consistent_nonvacuous :
    IntFormula.bot ∉ ipcLogic ∧ ipcLogic ∈ siFmpSpan ipcLogic ipcLogic :=
  ⟨IntermediateLogic.isConsistent_ipcLogic, ipcLogic_mem_siFmpSpan_self ipcLogic⟩

end FinitePosetFrames

/-! ### Finite poset coding and primitive-recursive validity $\mathsf{Val}_{\mathrm{SI}}(f, c)$ -/

section PosetFrameCoding

private lemma primrecPred_testBit_mul_add {α : Type*} [Primcodable α]
    {src a s b : α → ℕ} (hsrc : Primrec src) (ha : Primrec a)
    (hs : Primrec s) (hb : Primrec b) :
    PrimrecPred fun t ↦ (src t).testBit (a t * s t + b t) = true :=
  Primrec.eq.comp
    (Primrec.nat_testBit.comp hsrc (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hs) hb))
    (Primrec.const true)

private lemma pair_idx_lt_div_mod {p B u m : ℕ} (hp : p < B) (hu : u < m) :
    p * m + u < B * m ∧ (p * m + u) / m = p ∧ (p * m + u) % m = u := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le u) hu
  refine ⟨?_, ?_, ?_⟩
  · calc p * m + u < p * m + m := Nat.add_lt_add_left hu _
      _ = (p + 1) * m := by ring
      _ ≤ B * m := Nat.mul_le_mul_right m hp
  · rw [mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hu, add_zero]
  · rw [mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

/-- Primitive-recursive test checking whether `(n, m)` encodes a partial order on `Fin (n + 1)`
via `R i j := m.testBit (i * (n + 1) + j)`. -/
def isFinPosetCode (n m : ℕ) : Bool :=
  let s := n + 1
  decide (
    (∀ x < s, m.testBit (x * s + x) = true) ∧
    (∀ x < s, ∀ y < s, ∀ z < s,
      m.testBit (x * s + y) = true → m.testBit (y * s + z) = true →
      m.testBit (x * s + z) = true) ∧
    (∀ x < s, ∀ y < s,
      m.testBit (x * s + y) = true → m.testBit (y * s + x) = true → x = y))

lemma isFinPosetCode_def (n m : ℕ) :
    isFinPosetCode n m =
      decide (
        (∀ x < n + 1, m.testBit (x * (n + 1) + x) = true) ∧
        (∀ x < n + 1, ∀ y < n + 1, ∀ z < n + 1,
          m.testBit (x * (n + 1) + y) = true → m.testBit (y * (n + 1) + z) = true →
          m.testBit (x * (n + 1) + z) = true) ∧
        (∀ x < n + 1, ∀ y < n + 1,
          m.testBit (x * (n + 1) + y) = true → m.testBit (y * (n + 1) + x) = true → x = y)) := by
  rw [isFinPosetCode]

@[simp, grind =] lemma isFinPosetCode_iff (n m : ℕ) :
    isFinPosetCode n m = true ↔
      (∀ x < n + 1, m.testBit (x * (n + 1) + x) = true) ∧
      (∀ x < n + 1, ∀ y < n + 1, ∀ z < n + 1,
        m.testBit (x * (n + 1) + y) = true → m.testBit (y * (n + 1) + z) = true →
        m.testBit (x * (n + 1) + z) = true) ∧
      (∀ x < n + 1, ∀ y < n + 1,
        m.testBit (x * (n + 1) + y) = true → m.testBit (y * (n + 1) + x) = true → x = y) := by
  rw [isFinPosetCode_def, decide_eq_true_eq]

/-- `isFinPosetCode` is primitive recursive. -/
theorem primrec₂_isFinPosetCode : Primrec₂ isFinPosetCode := by
  have hs : Primrec fun p : ℕ × ℕ ↦ p.1 + 1 := Primrec.succ.comp Primrec.fst
  have hrefl : PrimrecPred fun p : ℕ × ℕ ↦
      ∀ x < p.1 + 1, p.2.testBit (x * (p.1 + 1) + x) = true :=
    PrimrecRel.forall_lt_bound hs <| primrecPred_testBit_mul_add
      (Primrec.snd.comp Primrec.fst) Primrec.snd (hs.comp Primrec.fst) Primrec.snd
  have htransBody : PrimrecRel fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (z : ℕ) ↦
      q.1.1.2.testBit (q.1.2 * (q.1.1.1 + 1) + q.2) = true →
      q.1.1.2.testBit (q.2 * (q.1.1.1 + 1) + z) = true →
      q.1.1.2.testBit (q.1.2 * (q.1.1.1 + 1) + z) = true := by
    let T := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ
    have hp : Primrec fun t : T ↦ t.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hm := Primrec.snd.comp hp; have hsn := hs.comp hp
    have hx : Primrec fun t : T ↦ t.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hy : Primrec fun t : T ↦ t.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_testBit_mul_add hm hx hsn hy).not.or
      ((primrecPred_testBit_mul_add hm hy hsn Primrec.snd).not.or
        (primrecPred_testBit_mul_add hm hx hsn Primrec.snd))).of_eq
      fun _ ↦ by simp [imp_iff_not_or]
  have htrans : PrimrecPred fun p : ℕ × ℕ ↦
      ∀ x < p.1 + 1, ∀ y < p.1 + 1, ∀ z < p.1 + 1,
        p.2.testBit (x * (p.1 + 1) + y) = true → p.2.testBit (y * (p.1 + 1) + z) = true →
        p.2.testBit (x * (p.1 + 1) + z) = true :=
    PrimrecRel.forall_lt_bound hs
      (PrimrecRel.forall_lt_bound (hs.comp Primrec.fst)
        (PrimrecRel.forall_lt_bound (hs.comp (Primrec.fst.comp Primrec.fst)) htransBody))
  have hantiBody : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (y : ℕ) ↦
      q.1.2.testBit (q.2 * (q.1.1 + 1) + y) = true →
      q.1.2.testBit (y * (q.1.1 + 1) + q.2) = true → q.2 = y := by
    let T := ((ℕ × ℕ) × ℕ) × ℕ
    have hp : Primrec fun t : T ↦ t.1.1 := Primrec.fst.comp Primrec.fst
    have hm := Primrec.snd.comp hp; have hsn := hs.comp hp
    have hx : Primrec fun t : T ↦ t.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_testBit_mul_add hm hx hsn Primrec.snd).not.or
      ((primrecPred_testBit_mul_add hm Primrec.snd hsn hx).not.or
        (Primrec.eq.comp hx Primrec.snd))).of_eq
      fun _ ↦ by simp [imp_iff_not_or]
  have hanti : PrimrecPred fun p : ℕ × ℕ ↦
      ∀ x < p.1 + 1, ∀ y < p.1 + 1,
        p.2.testBit (x * (p.1 + 1) + y) = true →
        p.2.testBit (y * (p.1 + 1) + x) = true → x = y :=
    PrimrecRel.forall_lt_bound hs (PrimrecRel.forall_lt_bound (hs.comp Primrec.fst) hantiBody)
  have hdec := primrec_decide_of_primrecPred (hrefl.and (htrans.and hanti)) fun _ ↦ inferInstance
  exact hdec.of_eq fun _ ↦ by simp [isFinPosetCode_def]

/-- Construct a `FinPosetFrame` from valid code pair `(n, m)`. -/
def mkFinPosetFrame (n m : ℕ) (h : isFinPosetCode n m = true) : FinPosetFrame where
  size := n
  le x y := m.testBit (x.val * (n + 1) + y.val)
  refl x := ((isFinPosetCode_iff n m).mp h).1 x.val x.isLt
  trans x y z hxy hyz :=
    ((isFinPosetCode_iff n m).mp h).2.1 x.val x.isLt y.val y.isLt z.val z.isLt hxy hyz
  antisym x y hxy hyx :=
    Fin.ext (((isFinPosetCode_iff n m).mp h).2.2 x.val x.isLt y.val y.isLt hxy hyx)

@[simp, grind =] lemma mkFinPosetFrame_size (n m : ℕ) (h : isFinPosetCode n m = true) :
    (mkFinPosetFrame n m h).size = n := by rw [mkFinPosetFrame]

@[simp, grind =] lemma mkFinPosetFrame_le (n m : ℕ) (h : isFinPosetCode n m = true)
    (x y : Fin ((mkFinPosetFrame n m h).size + 1)) :
    (mkFinPosetFrame n m h).le x y = m.testBit (x.val * (n + 1) + y.val) := by
  revert x y; rw [mkFinPosetFrame]; intro x y; rfl

/-- Total decoder from `ℕ` to `FinPosetFrame`, returning `mkFinPosetFrame f.unpair.1 f.unpair.2`
when `isFinPosetCode f.unpair.1 f.unpair.2 = true` and the one-point poset otherwise. -/
def decodeFinPosetFrame (f : ℕ) : FinPosetFrame :=
  if h : isFinPosetCode f.unpair.1 f.unpair.2 = true then
    mkFinPosetFrame f.unpair.1 f.unpair.2 h
  else
    ⟨0, fun _ _ ↦ true, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun x y _ _ ↦ Fin.ext (by omega)⟩

lemma decodeFinPosetFrame_eq_mkFinPosetFrame {f : ℕ}
    (h : isFinPosetCode f.unpair.1 f.unpair.2 = true) :
    decodeFinPosetFrame f = mkFinPosetFrame f.unpair.1 f.unpair.2 h := by
  rw [decodeFinPosetFrame]; split_ifs; rfl

@[simp, grind =] lemma decodeFinPosetFrame_size {f : ℕ}
    (h : isFinPosetCode f.unpair.1 f.unpair.2 = true) :
    (decodeFinPosetFrame f).size = f.unpair.1 := by
  rw [decodeFinPosetFrame_eq_mkFinPosetFrame h, mkFinPosetFrame_size]

lemma decodeFinPosetFrame_le {f : ℕ} (h : isFinPosetCode f.unpair.1 f.unpair.2 = true)
    (x y : Fin ((decodeFinPosetFrame f).size + 1)) :
    (decodeFinPosetFrame f).le x y = f.unpair.2.testBit (x.val * (f.unpair.1 + 1) + y.val) := by
  revert x y; rw [decodeFinPosetFrame_eq_mkFinPosetFrame h]; intro x y
  exact mkFinPosetFrame_le _ _ h x y

private lemma finPosetFrame_ext {F₁ F₂ : FinPosetFrame} (hsz : F₁.size = F₂.size)
    (hle : ∀ x y : Fin (F₁.size + 1),
      F₁.le x y = F₂.le ⟨x.val, hsz ▸ x.isLt⟩ ⟨y.val, hsz ▸ y.isLt⟩) : F₁ = F₂ := by
  rcases F₁ with ⟨n₁, le₁, r₁, t₁, a₁⟩; rcases F₂ with ⟨n₂, le₂, r₂, t₂, a₂⟩
  dsimp only at hsz hle; subst hsz; congr 1; funext x y; exact hle x y

private lemma sum_two_pow_lt_of_subset {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N) :
    ∑ j ∈ S, 2 ^ j < 2 ^ N := by
  have hsum : ∀ M : ℕ, (∑ j ∈ Finset.range M, 2 ^ j) + 1 = 2 ^ M := fun M ↦ by
    induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have hle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ Finset.range N, 2 ^ j := Finset.sum_le_sum_of_subset hS
  have hN := hsum N; omega

/-- Every `F : FinPosetFrame` is represented by some valid code `f : ℕ` with
`isFinPosetCode f.unpair.1 f.unpair.2 = true` and `decodeFinPosetFrame f = F`. -/
theorem exists_code_of_finPosetFrame (F : FinPosetFrame) :
    ∃ f : ℕ, isFinPosetCode f.unpair.1 f.unpair.2 = true ∧ decodeFinPosetFrame f = F := by
  let n := F.size; let m := n + 1
  let S : Finset ℕ := (Finset.range (m * m)).filter fun idx ↦
    if h : idx / m < m then F.le ⟨idx / m, h⟩ ⟨idx % m, Nat.mod_lt _ (Nat.succ_pos n)⟩ else false
  let mat := ∑ j ∈ S, 2 ^ j; let f := Nat.pair n mat
  have hbit : ∀ x y : Fin (n + 1), mat.testBit (x.val * m + y.val) = F.le x y := fun x y ↦ by
    obtain ⟨hlt, hd, hm⟩ := pair_idx_lt_div_mod (B := m) (m := m) x.isLt y.isLt
    have hx' : x.val < m := x.isLt
    rw [Nat.testBit_sum_two_pow]
    change decide (x.val * m + y.val ∈ S) = F.le x y
    simp only [S, Finset.mem_filter, Finset.mem_range, hlt, true_and, hd, hm, hx', ↓reduceDIte,
      Fin.eta, Bool.decide_eq_true]
  have hf1 : f.unpair.1 = n := congrArg Prod.fst (Nat.unpair_pair n mat)
  have hf2 : f.unpair.2 = mat := congrArg Prod.snd (Nat.unpair_pair n mat)
  have hcode : isFinPosetCode f.unpair.1 f.unpair.2 = true := by
    rw [hf1, hf2, isFinPosetCode_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy z hz hxy hyz ↦ ?_, fun x hx y hy hxy hyx ↦ ?_⟩
    · rw [hbit ⟨x, hx⟩ ⟨x, hx⟩]; exact F.refl ⟨x, hx⟩
    · rw [hbit ⟨x, hx⟩ ⟨y, hy⟩] at hxy; rw [hbit ⟨y, hy⟩ ⟨z, hz⟩] at hyz
      rw [hbit ⟨x, hx⟩ ⟨z, hz⟩]; exact F.trans ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz
    · rw [hbit ⟨x, hx⟩ ⟨y, hy⟩] at hxy; rw [hbit ⟨y, hy⟩ ⟨x, hx⟩] at hyx
      exact Fin.val_eq_of_eq (F.antisym ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx)
  refine ⟨f, hcode, ?_⟩
  have hsz : (decodeFinPosetFrame f).size = n := (decodeFinPosetFrame_size hcode).trans hf1
  refine finPosetFrame_ext hsz fun x y ↦ ?_
  rw [decodeFinPosetFrame_le hcode x y, hf1, hf2]
  exact hbit ⟨x.val, hsz ▸ x.isLt⟩ ⟨y.val, hsz ▸ y.isLt⟩

/-- `decodeFinPosetFrame` is surjective onto `FinPosetFrame`. -/
theorem decodeFinPosetFrame_surjective : Function.Surjective decodeFinPosetFrame := fun F ↦
  let ⟨f, _, hf⟩ := exists_code_of_finPosetFrame F
  ⟨f, hf⟩

/-- Boolean check that bitmask `v` represents persistent (upper-set) valuations for all variables
`p < c + 1` with respect to the relation encoded by `(n, m)`. -/
def isUpperSetBitmask (n m c v : ℕ) : Bool :=
  let s := n + 1
  decide (∀ p < c + 1, ∀ x < s, ∀ y < s,
    m.testBit (x * s + y) = true →
    v.testBit (p * s + x) = true → v.testBit (p * s + y) = true)

lemma isUpperSetBitmask_def (n m c v : ℕ) :
    isUpperSetBitmask n m c v =
      decide (∀ p < c + 1, ∀ x < n + 1, ∀ y < n + 1,
        m.testBit (x * (n + 1) + y) = true →
        v.testBit (p * (n + 1) + x) = true → v.testBit (p * (n + 1) + y) = true) := by
  rw [isUpperSetBitmask]

@[simp, grind =] lemma isUpperSetBitmask_iff (n m c v : ℕ) :
    isUpperSetBitmask n m c v = true ↔
      ∀ p < c + 1, ∀ x < n + 1, ∀ y < n + 1,
        m.testBit (x * (n + 1) + y) = true →
        v.testBit (p * (n + 1) + x) = true → v.testBit (p * (n + 1) + y) = true := by
  rw [isUpperSetBitmask_def, decide_eq_true_eq]

/-- `isUpperSetBitmask` is primitive recursive. -/
theorem primrec_isUpperSetBitmask :
    Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ isUpperSetBitmask q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  let Q := ((ℕ × ℕ) × ℕ) × ℕ
  have hs : Primrec fun q : Q ↦ q.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hc1 : Primrec fun q : Q ↦ q.1.2 + 1 := Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hbody : PrimrecRel fun (t : (Q × ℕ) × ℕ) (y : ℕ) ↦
      t.1.1.1.1.2.testBit (t.2 * (t.1.1.1.1.1 + 1) + y) = true →
      t.1.1.2.testBit (t.1.2 * (t.1.1.1.1.1 + 1) + t.2) = true →
      t.1.1.2.testBit (t.1.2 * (t.1.1.1.1.1 + 1) + y) = true := by
    let T := ((Q × ℕ) × ℕ) × ℕ
    have hq : Primrec fun t : T ↦ t.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hm := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hq))
    have hv := Primrec.snd.comp hq; have hsn := hs.comp hq
    have hp : Primrec fun t : T ↦ t.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hx : Primrec fun t : T ↦ t.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_testBit_mul_add hm hx hsn Primrec.snd).not.or
      ((primrecPred_testBit_mul_add hv hp hsn hx).not.or
        (primrecPred_testBit_mul_add hv hp hsn Primrec.snd))).of_eq
      fun _ ↦ by simp [imp_iff_not_or]
  have hpred : PrimrecPred fun q : Q ↦
      ∀ p < q.1.2 + 1, ∀ x < q.1.1.1 + 1, ∀ y < q.1.1.1 + 1,
        q.1.1.2.testBit (x * (q.1.1.1 + 1) + y) = true →
        q.2.testBit (p * (q.1.1.1 + 1) + x) = true →
        q.2.testBit (p * (q.1.1.1 + 1) + y) = true :=
    PrimrecRel.forall_lt_bound hc1 (PrimrecRel.forall_lt_bound (hs.comp Primrec.fst)
      (PrimrecRel.forall_lt_bound (hs.comp (Primrec.fst.comp Primrec.fst)) hbody))
  have hdec := primrec_decide_of_primrecPred hpred fun _ ↦ inferInstance
  exact hdec.of_eq fun _ ↦ by simp [isUpperSetBitmask_def]

/-- Truth-value vector on `0, ..., p.1.1` of coded intuitionistic formula `c` under poset code
`(p.1.1, p.1.2)` and bit-encoded valuation `p.2`. -/
def evalIntCodeVec (p : (ℕ × ℕ) × ℕ) (c : ℕ) : List Bool :=
  intCodeRec
    (fun p k ↦ (List.range (p.1.1 + 1)).map fun w ↦ p.2.testBit (k * (p.1.1 + 1) + w))
    (fun p ↦ (List.range (p.1.1 + 1)).map fun _ ↦ false)
    (fun p v1 v2 ↦ (List.range (p.1.1 + 1)).map fun w ↦ v1.getD w false && v2.getD w false)
    (fun p v1 v2 ↦ (List.range (p.1.1 + 1)).map fun w ↦ v1.getD w false || v2.getD w false)
    (fun p v1 v2 ↦ (List.range (p.1.1 + 1)).map fun w ↦
      decide (∀ u < p.1.1 + 1, p.1.2.testBit (w * (p.1.1 + 1) + u) = true →
        v1.getD u false = true → v2.getD u false = true))
    (fun _ ↦ []) p c

/-- `evalIntCodeVec` is primitive recursive. -/
theorem primrec₂_evalIntCodeVec : Primrec₂ evalIntCodeVec := by
  let P := (ℕ × ℕ) × ℕ
  have hm : Primrec fun p : P ↦ p.1.1 + 1 := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hmat : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hrange : Primrec fun p : P ↦ List.range (p.1.1 + 1) := Primrec.list_range.comp hm
  have hfVar : Primrec₂ fun (p : P) (k : ℕ) ↦
      (List.range (p.1.1 + 1)).map fun w ↦ p.2.testBit (k * (p.1.1 + 1) + w) :=
    Primrec.list_map (hrange.comp Primrec.fst) <| Primrec.nat_testBit.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
        (hm.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
  have hget1 : Primrec fun t : (P × List Bool × List Bool) × ℕ ↦ (t.1.2.1.getD t.2 false) :=
    (Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hget2 : Primrec fun t : (P × List Bool × List Bool) × ℕ ↦ (t.1.2.2.getD t.2 false) :=
    (Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have himpRel : PrimrecRel fun (qw : (P × List Bool × List Bool) × ℕ) (u : ℕ) ↦
      qw.1.1.1.2.testBit (qw.2 * (qw.1.1.1.1 + 1) + u) = true →
      qw.1.2.1.getD u false = true → qw.1.2.2.getD u false = true := by
    have hq : Primrec fun t : ((P × List Bool × List Bool) × ℕ) × ℕ ↦ t.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hR := primrecPred_testBit_mul_add
      (hmat.comp (Primrec.fst.comp hq)) (Primrec.snd.comp Primrec.fst)
      (hm.comp (Primrec.fst.comp hq)) Primrec.snd
    have hv1 : PrimrecPred fun t : ((P × List Bool × List Bool) × ℕ) × ℕ ↦
        (t.1.1.2.1.getD t.2 false) = true := Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp hq)) Primrec.snd)
      (Primrec.const true)
    have hv2 : PrimrecPred fun t : ((P × List Bool × List Bool) × ℕ) × ℕ ↦
        (t.1.1.2.2.getD t.2 false) = true := Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.snd.comp hq)) Primrec.snd)
      (Primrec.const true)
    exact (hR.not.or (hv1.not.or hv2)).of_eq fun _ ↦ by simp [imp_iff_not_or]
  exact primrec₂_intCodeRec hfVar (Primrec.list_map hrange (Primrec.const false))
    (Primrec.list_map (hrange.comp Primrec.fst) (Primrec.and.comp hget1 hget2))
    (Primrec.list_map (hrange.comp Primrec.fst) (Primrec.or.comp hget1 hget2))
    (Primrec.list_map (hrange.comp Primrec.fst) (primrec_decide_of_primrecPred
      (PrimrecRel.forall_lt_bound (hm.comp (Primrec.fst.comp Primrec.fst)) himpRel) _))
    (Primrec.const [])

private lemma evalIntCodeVec_correct (F : FinPosetFrame) (m v : ℕ)
    (hm : ∀ x y : Fin (F.size + 1), m.testBit (x.val * (F.size + 1) + y.val) = F.le x y)
    (V : ℕ → UpperSet (FinPosetWorld F)) :
    ∀ (φ : IntFormula ℕ) (_ : ∀ p ∈ φ.varSet, ∀ u : FinPosetWorld F,
      u ∈ V p ↔ v.testBit (p * (F.size + 1) + u.toFin.val) = true) (w : FinPosetWorld F),
      (evalIntCodeVec ((F.size, m), v) (encodeIntFormula φ)).getD w.toFin.val false = true ↔
        IntFormula.Forces V w φ
  | .var p, hV, w => by
    rw [evalIntCodeVec, intCodeRec_eq]
    simp only [encodeIntFormula_var, Nat.unpair_pair, ↓reduceIte, List.getD, List.getElem?_map,
      List.getElem?_range w.toFin.isLt, Option.map_some, Option.getD_some]
    exact (hV p (Set.mem_singleton p) w).symm
  | .bot, _, w => by rw [evalIntCodeVec, intCodeRec_eq]; simp [List.getD, w.toFin.isLt]
  | .and φ ψ, hV, w => by
    rw [evalIntCodeVec, intCodeRec_eq]
    simp only [encodeIntFormula_and, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, List.getD, List.getElem?_map, List.getElem?_range w.toFin.isLt,
      Option.map_some, Option.getD_some, Bool.and_eq_true, IntFormula.forces_and]
    exact and_congr
      (evalIntCodeVec_correct F m v hm V φ (fun p hp ↦ hV p (Set.mem_union_left _ hp)) w)
      (evalIntCodeVec_correct F m v hm V ψ (fun p hp ↦ hV p (Set.mem_union_right _ hp)) w)
  | .or φ ψ, hV, w => by
    rw [evalIntCodeVec, intCodeRec_eq]
    simp only [encodeIntFormula_or, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, List.getD, List.getElem?_map, List.getElem?_range w.toFin.isLt,
      Option.map_some, Option.getD_some, Bool.or_eq_true, IntFormula.forces_or]
    exact or_congr
      (evalIntCodeVec_correct F m v hm V φ (fun p hp ↦ hV p (Set.mem_union_left _ hp)) w)
      (evalIntCodeVec_correct F m v hm V ψ (fun p hp ↦ hV p (Set.mem_union_right _ hp)) w)
  | .imp φ ψ, hV, w => by
    rw [evalIntCodeVec, intCodeRec_eq]
    simp only [encodeIntFormula_imp, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, List.getD, List.getElem?_map, List.getElem?_range w.toFin.isLt,
      Option.map_some, Option.getD_some, decide_eq_true_eq, IntFormula.forces_imp]
    have ihφ := fun u ↦
      evalIntCodeVec_correct F m v hm V φ (fun p hp ↦ hV p (Set.mem_union_left _ hp)) u
    have ihψ := fun u ↦
      evalIntCodeVec_correct F m v hm V ψ (fun p hp ↦ hV p (Set.mem_union_right _ hp)) u
    refine ⟨fun h u hwu huφ ↦ ?_, fun h u hu hwu huφ ↦ ?_⟩
    · rw [FinPosetWorld.le_iff] at hwu
      exact (ihψ u).mp (h u.toFin.val u.toFin.isLt ((hm w.toFin u.toFin).trans hwu)
        ((ihφ u).mpr huφ))
    · have hwu' : w ≤ ⟨⟨u, hu⟩⟩ := by
        rw [FinPosetWorld.le_iff, ← hm w.toFin ⟨u, hu⟩]; exact hwu
      exact (ihψ ⟨⟨u, hu⟩⟩).mpr (h hwu' ((ihφ ⟨⟨u, hu⟩⟩).mp huφ))

/-- Decidable finite-poset validity relation $\mathsf{Val}_{\mathrm{SI}}(f, c)$ checking that
`f` codes a finite poset, `c` codes an intuitionistic formula, and `decodeFinPosetFrame f ⊨ φ`. -/
def siValBool (f c : ℕ) : Bool :=
  isFinPosetCode f.unpair.1 f.unpair.2 && validIntCode c &&
  decide (∀ v < 2 ^ ((c + 1) * (f.unpair.1 + 1)),
    isUpperSetBitmask f.unpair.1 f.unpair.2 c v = true → ∀ w < f.unpair.1 + 1,
      (evalIntCodeVec ((f.unpair.1, f.unpair.2), v) c).getD w false = true)

lemma siValBool_def (f c : ℕ) :
    siValBool f c = (isFinPosetCode f.unpair.1 f.unpair.2 && validIntCode c &&
      decide (∀ v < 2 ^ ((c + 1) * (f.unpair.1 + 1)),
        isUpperSetBitmask f.unpair.1 f.unpair.2 c v = true → ∀ w < f.unpair.1 + 1,
          (evalIntCodeVec ((f.unpair.1, f.unpair.2), v) c).getD w false = true)) := by
  rw [siValBool]

/-- The finite-poset validity function `siValBool` is primitive recursive. -/
theorem primrec₂_siValBool : Primrec₂ siValBool := by
  have hm : Primrec fun fc : ℕ × ℕ ↦ fc.1.unpair.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hbound : Primrec fun fc : ℕ × ℕ ↦ 2 ^ ((fc.2 + 1) * (fc.1.unpair.1 + 1)) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) hm)
  have heval : PrimrecRel fun (fcv : (ℕ × ℕ) × ℕ) (w : ℕ) ↦
      (evalIntCodeVec ((fcv.1.1.unpair.1, fcv.1.1.unpair.2), fcv.2) fcv.1.2).getD w false = true :=
    Primrec.eq.comp ((Primrec.list_getD false).comp (primrec₂_evalIntCodeVec.comp
      ((Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd) (Primrec.const true)
  have hup : PrimrecRel fun (fc : ℕ × ℕ) (v : ℕ) ↦
      isUpperSetBitmask fc.1.unpair.1 fc.1.unpair.2 fc.2 v = true :=
    Primrec.eq.comp (primrec_isUpperSetBitmask.comp (((Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
      (Primrec.const true)
  have hallW : PrimrecPred fun fcv : (ℕ × ℕ) × ℕ ↦ ∀ w < fcv.1.1.unpair.1 + 1,
      (evalIntCodeVec ((fcv.1.1.unpair.1, fcv.1.1.unpair.2), fcv.2) fcv.1.2).getD w false = true :=
    PrimrecRel.forall_lt_bound (hm.comp Primrec.fst) heval
  have hvRel : PrimrecRel fun (fc : ℕ × ℕ) (v : ℕ) ↦
      isUpperSetBitmask fc.1.unpair.1 fc.1.unpair.2 fc.2 v = true →
      ∀ w < fc.1.unpair.1 + 1,
        (evalIntCodeVec ((fc.1.unpair.1, fc.1.unpair.2), v) fc.2).getD w false = true :=
    (hup.not.or hallW).of_eq fun _ ↦ by simp [imp_iff_not_or]
  have hpos : Primrec fun fc : ℕ × ℕ ↦ isFinPosetCode fc.1.unpair.1 fc.1.unpair.2 :=
    primrec₂_isFinPosetCode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have hdec := primrec_decide_of_primrecPred (PrimrecRel.forall_lt_bound hbound hvRel)
    fun _ ↦ inferInstance
  exact Primrec.and.comp (Primrec.and.comp hpos (primrec_validIntCode.comp Primrec.snd)) hdec

/-- On any formula code `encodeIntFormula φ`, `siValBool f (encodeIntFormula φ) = true` holds iff
`isFinPosetCode f.unpair.1 f.unpair.2 = true` and `decodeFinPosetFrame f` validates `φ`. -/
@[simp, grind =]
theorem siValBool_encode_iff (f : ℕ) (φ : IntFormula ℕ) :
    siValBool f (encodeIntFormula φ) = true ↔
      isFinPosetCode f.unpair.1 f.unpair.2 = true ∧ (decodeFinPosetFrame f).Valid φ := by
  let c := encodeIntFormula φ
  have hvc : validIntCode c = true := (validIntCode_eq_true_iff c).mpr ⟨φ, rfl⟩
  rw [siValBool_def]
  simp only [c, hvc, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hf : isFinPosetCode f.unpair.1 f.unpair.2 = true
  · simp only [hf, true_and]
    let F := decodeFinPosetFrame f
    have hsz : F.size = f.unpair.1 := decodeFinPosetFrame_size hf
    have hsz1 : F.size + 1 = f.unpair.1 + 1 := congrArg (· + 1) hsz
    have hle : ∀ x y : Fin (F.size + 1),
        f.unpair.2.testBit (x.val * (F.size + 1) + y.val) = F.le x y := fun x y ↦
      (congrArg (fun k ↦ f.unpair.2.testBit (x.val * (k + 1) + y.val)) hsz).trans
        (decodeFinPosetFrame_le hf x y).symm
    rw [FinPosetFrame.valid_iff, IntFormula.kripkeValidOn_iff]
    refine ⟨fun h V ↦ ?_, fun h v _ hup w hw ↦ ?_⟩
    · classical
      let n := F.size; let m := n + 1
      let S : Finset ℕ := (Finset.range ((c + 1) * m)).filter fun idx ↦
        (⟨⟨idx % m, Nat.mod_lt _ (Nat.succ_pos n)⟩⟩ : FinPosetWorld F) ∈ V (idx / m)
      let v := ∑ j ∈ S, 2 ^ j
      have hvlt : v < 2 ^ ((c + 1) * (f.unpair.1 + 1)) := by
        rw [← hsz1]; exact sum_two_pow_lt_of_subset (Finset.filter_subset _ _)
      have hagree : ∀ p < c + 1, ∀ u : FinPosetWorld F,
          u ∈ V p ↔ v.testBit (p * m + u.toFin.val) = true := fun p hp u ↦ by
        obtain ⟨hidx, hd, hm'⟩ := pair_idx_lt_div_mod (B := c + 1) (m := m) hp u.toFin.isLt
        have hu : (⟨⟨(p * m + u.toFin.val) % m, Nat.mod_lt _ (Nat.succ_pos n)⟩⟩ :
            FinPosetWorld F) = u := FinPosetWorld.ext (Fin.ext hm')
        simp only [v, Nat.testBit_sum_two_pow, decide_eq_true_eq, S, Finset.mem_filter,
          Finset.mem_range, hidx, true_and, hd, hu]
      have hup : isUpperSetBitmask f.unpair.1 f.unpair.2 c v = true := by
        rw [isUpperSetBitmask_iff]; intro p hp x hx y hy hxy hxbit
        have hx' : x < F.size + 1 := hsz.symm ▸ hx
        have hy' : y < F.size + 1 := hsz.symm ▸ hy
        have hxy' : (⟨⟨x, hx'⟩⟩ : FinPosetWorld F) ≤ ⟨⟨y, hy'⟩⟩ := by
          rw [FinPosetWorld.le_iff, ← hle ⟨x, hx'⟩ ⟨y, hy'⟩]
          exact (congrArg (fun k ↦ f.unpair.2.testBit (x * (k + 1) + y)) hsz).trans hxy
        have hxV : (⟨⟨x, hx'⟩⟩ : FinPosetWorld F) ∈ V p := (hagree p hp ⟨⟨x, hx'⟩⟩).mpr
          ((congrArg (fun k ↦ v.testBit (p * (k + 1) + x)) hsz).trans hxbit)
        exact (congrArg (fun k ↦ v.testBit (p * (k + 1) + y)) hsz).symm.trans
          ((hagree p hp ⟨⟨y, hy'⟩⟩).mp ((V p).upper hxy' hxV))
      intro w
      have hsat := h v hvlt hup w.toFin.val (hsz ▸ w.toFin.isLt)
      refine (evalIntCodeVec_correct F f.unpair.2 v hle V φ (fun p hp ↦
        hagree p (Nat.lt_succ_of_le (le_encodeIntFormula_of_mem_varSet hp))) w).mp ?_
      exact (congrArg (fun k ↦ (evalIntCodeVec ((k, f.unpair.2), v) c).getD w.toFin.val false)
        hsz).trans hsat
    · have hup' := (isUpperSetBitmask_iff _ _ _ _).mp hup
      let V : ℕ → UpperSet (FinPosetWorld F) := fun p ↦
        if hp : p < c + 1 then
          ⟨{u : FinPosetWorld F | v.testBit (p * (F.size + 1) + u.toFin.val) = true},
            fun x y hxy hx ↦ by
              rw [FinPosetWorld.le_iff, ← hle x.toFin y.toFin] at hxy
              have hxy' := (congrArg (fun k ↦
                f.unpair.2.testBit (x.toFin.val * (k + 1) + y.toFin.val)) hsz).symm.trans hxy
              have hx' := (congrArg (fun k ↦
                v.testBit (p * (k + 1) + x.toFin.val)) hsz).symm.trans hx
              exact (congrArg (fun k ↦ v.testBit (p * (k + 1) + y.toFin.val)) hsz).trans
                (hup' p hp x.toFin.val (hsz ▸ x.toFin.isLt) y.toFin.val
                  (hsz ▸ y.toFin.isLt) hxy' hx')⟩
        else ⊤
      have hV : ∀ p ∈ φ.varSet, ∀ u : FinPosetWorld F,
          u ∈ V p ↔ v.testBit (p * (F.size + 1) + u.toFin.val) = true := fun p hp u ↦ by
        have hlt : p < c + 1 := Nat.lt_succ_of_le (le_encodeIntFormula_of_mem_varSet hp)
        dsimp only [V]; split_ifs; rfl
      have hw' : w < F.size + 1 := hsz ▸ hw
      have hres :=
        (evalIntCodeVec_correct F f.unpair.2 v hle V φ hV ⟨⟨w, hw'⟩⟩).mpr (h V ⟨⟨w, hw'⟩⟩)
      exact (congrArg (fun k ↦
        (evalIntCodeVec ((k, f.unpair.2), v) c).getD w false) hsz).symm.trans hres
  · simp [hf]

/-- For valid poset codes `f`, `siValBool f (encodeIntFormula φ) = true` iff
`(decodeFinPosetFrame f).Valid φ`. -/
theorem siValBool_encode_iff_of_poset {f : ℕ}
    (hf : isFinPosetCode f.unpair.1 f.unpair.2 = true) (φ : IntFormula ℕ) :
    siValBool f (encodeIntFormula φ) = true ↔ (decodeFinPosetFrame f).Valid φ := by
  simp [siValBool_encode_iff, hf]

end PosetFrameCoding

/-! ### Remark 3.9: $\Pi^0_2$ complexity and cardinality dichotomy for superintuitionistic logics -/

section SuperintuitionisticDichotomy

/-- Cantor-space coded fmp span `encodeIntLogic '' siFmpSpan L₀ L`. -/
noncomputable def codedSiFmpSpan (L₀ L : IntermediateLogic) : Set (ℕ → Bool) :=
  encodeIntLogic '' siFmpSpan L₀ L

lemma codedSiFmpSpan_def (L₀ L : IntermediateLogic) :
    codedSiFmpSpan L₀ L = encodeIntLogic '' siFmpSpan L₀ L := by rw [codedSiFmpSpan]

private lemma siFFr_eq_iff_coded (L' L : IntermediateLogic) :
    siFFr L' = siFFr L ↔
      ∀ f : ℕ, (∀ i, encodeIntLogic L' i = true → siValBool f i = true) ↔
        (∀ j, encodeIntLogic L j = true → siValBool f j = true) := by
  have hc : ∀ (M : IntermediateLogic) (f : ℕ),
      (∀ i, encodeIntLogic M i = true → siValBool f i = true) ↔
        isFinPosetCode f.unpair.1 f.unpair.2 = true ∧ decodeFinPosetFrame f ∈ siFFr M :=
    fun M f ↦ by
    simp only [encodeIntLogic_apply_eq_true, mem_siFFr_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hf := ((siValBool_encode_iff f .top).mp
        (h (encodeIntFormula .top) ⟨.top, M.top_mem, rfl⟩)).1
      exact ⟨hf, fun φ hφ ↦ (siValBool_encode_iff_of_poset hf φ).mp
        (h (encodeIntFormula φ) ⟨φ, hφ, rfl⟩)⟩
    · rintro ⟨hf, hF⟩ _ ⟨φ, hφ, rfl⟩
      exact (siValBool_encode_iff_of_poset hf φ).mpr (hF φ hφ)
  simp only [hc]; refine ⟨fun h f ↦ by rw [h], fun h ↦ ?_⟩
  ext F; obtain ⟨f, hf, rfl⟩ := exists_code_of_finPosetFrame F; simpa [hf] using h f

/-- **Remark 3.9 (`\label{remark degree si}`, $\Pi^0_2$ complexity)**: the coded superintuitionistic
fmp span `codedSiFmpSpan L₀ L` is $\Pi^0_2(L_0 \oplus L)$ in Cantor space. -/
theorem siFmpSpan_isPi0In_two (L₀ L : IntermediateLogic) :
    IsPi0In 2 (realJoin (encodeIntLogic L₀) (encodeIntLogic L)) (codedSiFmpSpan L₀ L) := by
  let a₀ := encodeIntLogic L₀; let aL := encodeIntLogic L; let a := realJoin a₀ aL
  have hExt : IsPi0In 2 a (codedExtSI L₀) := ((codedExtSI_isPi0In_one L₀).join_left).one_to_two
  have hVT : PrimrecRel fun (f i : ℕ) ↦ siValBool f i = true :=
    Primrec.eq.comp primrec₂_siValBool (Primrec.const true)
  have hVF : PrimrecRel fun (f i : ℕ) ↦ siValBool f i = false :=
    Primrec.eq.comp primrec₂_siValBool (Primrec.const false)
  have hfP : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hjP : Primrec fun p : ℕ ↦ p.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hiP : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  let Q₁ : ℕ → Set (ℕ → Bool) := fun p ↦
    ((Set.ofPred fun _ : ℕ → Bool ↦ aL p.unpair.1.unpair.2 = true)ᶜ ∪
      Set.ofPred fun _ ↦ siValBool p.unpair.1.unpair.1 p.unpair.1.unpair.2 = true) ∪
    ({x : ℕ → Bool | x p.unpair.2 = true} ∩
      Set.ofPred fun _ ↦ siValBool p.unpair.1.unpair.1 p.unpair.2 = false)
  have hB₁ : IsPi0In 2 a (⋂ m₁, ⋃ m₂, Q₁ (Nat.pair m₁ m₂)) := isPi0In_two_iff.mpr ⟨Q₁,
    (((isRecFam_query_right aL hjP).join_right).himp
      (isRecFam_of_primrecPred a (hVT.comp hfP hjP))).union
    ((isRecFam_query_left a hiP).inter (isRecFam_of_primrecPred a (hVF.comp hfP hiP))), rfl⟩
  let Q₂ : ℕ → Set (ℕ → Bool) := fun p ↦
    (({x : ℕ → Bool | x p.unpair.1.unpair.2 = true})ᶜ ∪
      Set.ofPred fun _ ↦ siValBool p.unpair.1.unpair.1 p.unpair.1.unpair.2 = true) ∪
    ((Set.ofPred fun _ : ℕ → Bool ↦ aL p.unpair.2 = true) ∩
      Set.ofPred fun _ ↦ siValBool p.unpair.1.unpair.1 p.unpair.2 = false)
  have hB₂ : IsPi0In 2 a (⋂ m₁, ⋃ m₂, Q₂ (Nat.pair m₁ m₂)) := isPi0In_two_iff.mpr ⟨Q₂,
    ((isRecFam_query_left a hjP).himp (isRecFam_of_primrecPred a (hVT.comp hfP hjP))).union
    (((isRecFam_query_right aL hiP).join_right).inter
      (isRecFam_of_primrecPred a (hVF.comp hfP hiP))), rfl⟩
  have heq : codedSiFmpSpan L₀ L = codedExtSI L₀ ∩ ((⋂ m₁, ⋃ m₂, Q₁ (Nat.pair m₁ m₂)) ∩
      (⋂ m₁, ⋃ m₂, Q₂ (Nat.pair m₁ m₂))) := by
    ext x; simp only [codedSiFmpSpan, codedExtSI, Set.mem_image, Set.mem_inter_iff,
      Set.mem_ofPred_eq, mem_siFmpSpan_iff, Q₁, Q₂, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_union, Set.mem_compl_iff, Nat.unpair_pair]
    constructor
    · rintro ⟨L', ⟨hL', hffr⟩, rfl⟩
      have hb := (siFFr_eq_iff_coded L' L).mp hffr
      refine ⟨⟨L', hL', rfl⟩, fun m₁ ↦ ?_, fun m₁ ↦ ?_⟩
      · by_cases hall : ∀ i, encodeIntLogic L' i = true → siValBool m₁.unpair.1 i = true
        · exact ⟨0, Or.inl <| if haj : aL m₁.unpair.2 = true
            then Or.inr ((hb _).mp hall _ haj) else Or.inl haj⟩
        · push Not at hall; obtain ⟨i, hi, _⟩ := hall
          exact ⟨i, Or.inr ⟨hi, by cases h' : siValBool m₁.unpair.1 i <;> simp_all⟩⟩
      · by_cases hall : ∀ j, aL j = true → siValBool m₁.unpair.1 j = true
        · exact ⟨0, Or.inl <| if hxi : encodeIntLogic L' m₁.unpair.2 = true
            then Or.inr ((hb _).mpr hall _ hxi) else Or.inl hxi⟩
        · push Not at hall; obtain ⟨j, hj, _⟩ := hall
          exact ⟨j, Or.inr ⟨hj, by cases h' : siValBool m₁.unpair.1 j <;> simp_all⟩⟩
    · rintro ⟨⟨L', hL', rfl⟩, hx1, hx2⟩
      refine ⟨L', ⟨hL', (siFFr_eq_iff_coded L' L).mpr fun f ↦ ⟨fun hL'f j hj ↦ ?_,
        fun hLf i hi ↦ ?_⟩⟩, rfl⟩
      · obtain ⟨i, (hnj | hv) | ⟨hi, hf⟩⟩ := hx1 (Nat.pair f j) <;>
          simp only [Nat.unpair_pair] at *
        exacts [absurd hj hnj, hv, absurd (hL'f i hi) (by simp [hf])]
      · obtain ⟨j, (hni | hv) | ⟨hj, hf⟩⟩ := hx2 (Nat.pair f i) <;>
          simp only [Nat.unpair_pair] at *
        exacts [absurd hi hni, hv, absurd (hLf j hj) (by simp [hf])]
  rw [heq]; exact hExt.inter_two (hB₁.inter_two hB₂)

/-- **Remark 3.9 (`\label{remark degree si}`, cardinality dichotomy)**: for any intermediate
logics `L₀` and `L`, the degree of fmp of `L` above `L₀` is either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem si_degree_fmp_dichotomy (L₀ L : IntermediateLogic) :
    siDegreeFmp L₀ L ≤ ℵ₀ ∨ siDegreeFmp L₀ L = 2 ^ ℵ₀ := by
  have hcard : #(codedSiFmpSpan L₀ L) = siDegreeFmp L₀ L :=
    Cardinal.mk_image_eq encodeIntLogic_injective
  rw [← hcard]; exact (siFmpSpan_isPi0In_two L₀ L).card_dichotomy

/-- **Remark 3.9 (`\label{remark degree si}`, with nonemptiness)**: for any `L` extending `L₀`,
the degree of fmp of `L` above `L₀` is at least `1` and is either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem si_degree_fmp_dichotomy_of_mem {L₀ L : IntermediateLogic} (hL : L₀ ≤ L) :
    1 ≤ siDegreeFmp L₀ L ∧ (siDegreeFmp L₀ L ≤ ℵ₀ ∨ siDegreeFmp L₀ L = 2 ^ ℵ₀) :=
  ⟨one_le_siDegreeFmp hL, si_degree_fmp_dichotomy L₀ L⟩

private lemma siFFr_antitone : Antitone siFFr := fun _ _ hle _ hF φ hφ ↦ hF φ (hle hφ)

/-- **Remark 3.10 (order-convexity of fmp spans)**: `siFmpSpan L₀ L` is order-connected in
`IntermediateLogic`. -/
theorem siFmpSpan_ordConnected (L₀ L : IntermediateLogic) : (siFmpSpan L₀ L).OrdConnected :=
  ⟨fun _ ⟨hL₀, hffr₁⟩ _ ⟨_, hffr₃⟩ _ ⟨h₁₂, h₂₃⟩ ↦ ⟨hL₀.trans h₁₂, Subset.antisymm
    ((siFFr_antitone h₁₂).trans_eq hffr₁) (hffr₃.symm.trans_subset (siFFr_antitone h₂₃))⟩⟩

/-- **Remark 3.10 (finite frames of a supremum)**: `siFFr (sSup S) = ⋂ M ∈ S, siFFr M`. -/
theorem siFFr_sSup_eq_iInter (S : Set IntermediateLogic) : siFFr (sSup S) = ⋂ M ∈ S, siFFr M := by
  have hmem : ∀ (M : IntermediateLogic) (F : FinPosetFrame), F ∈ siFFr M ↔ M ≤ F.logic :=
    fun _ _ ↦ Iff.rfl
  ext F; simp only [hmem, sSup_le_iff, mem_iInter]

private lemma mem_siFFr_iff_forall_Ici {M : IntermediateLogic} {F : FinPosetFrame} :
    F ∈ siFFr M ↔ ∀ (w : FinPosetWorld F) (φ : IntFormula ℕ),
      φ ∈ M → IntFormula.KripkeValidOn (Set.Ici w) φ := by
  refine ⟨fun hF w φ hφ V' u ↦ ?_, fun h φ hφ V w₀ ↦ ?_⟩
  · let V : ℕ → UpperSet (FinPosetWorld F) := fun p ↦
      ⟨{x : FinPosetWorld F | ∃ hx : w ≤ x, ⟨x, hx⟩ ∈ V' p},
        fun _ _ hxy ⟨hx, hmem⟩ ↦ ⟨hx.trans hxy, (V' p).upper hxy hmem⟩⟩
    have hcomap : (fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.mono_coe _⟩ (V p)) = V' := by
      ext p ⟨x, hx⟩; exact ⟨fun ⟨_, hmem⟩ ↦ hmem, fun hmem ↦ ⟨hx, hmem⟩⟩
    rw [← hcomap, IntFormula.forces_subtype_Ici_iff]; exact hF φ hφ V u.1
  · exact (IntFormula.forces_subtype_Ici_iff V w₀ ⟨w₀, Set.mem_Ici.mpr le_rfl⟩ φ).mp
      (h w₀ φ hφ _ ⟨w₀, Set.mem_Ici.mpr le_rfl⟩)

private lemma diagram_eval_biimp {H B : Type*} [HeytingAlgebra H] [HeytingAlgebra B]
    (v₀ : ℕ → H) (b : H → B) (d : B) (hBot : d ≤ b ⊥ ⇨ ⊥)
    (hSup : ∀ h₁ h₂ : H, d ≤ (b (h₁ ⊔ h₂) ⇨ (b h₁ ⊔ b h₂)) ⊓ ((b h₁ ⊔ b h₂) ⇨ b (h₁ ⊔ h₂)))
    (hInf : ∀ h₁ h₂ : H, d ≤ (b (h₁ ⊓ h₂) ⇨ (b h₁ ⊓ b h₂)) ⊓ ((b h₁ ⊓ b h₂) ⇨ b (h₁ ⊓ h₂)))
    (hImp : ∀ h₁ h₂ : H, d ≤ (b (h₁ ⇨ h₂) ⇨ (b h₁ ⇨ b h₂)) ⊓ ((b h₁ ⇨ b h₂) ⇨ b (h₁ ⇨ h₂)))
    (φ : IntFormula ℕ) : d ≤ (φ.eval (fun p ↦ b (v₀ p)) ⇨ b (φ.eval v₀)) ⊓
      (b (φ.eval v₀) ⇨ φ.eval (fun p ↦ b (v₀ p))) := by
  have htr : ∀ {u v w : B}, d ≤ (u ⇨ v) ⊓ (v ⇨ u) → d ≤ (w ⇨ v) ⊓ (v ⇨ w) →
      d ≤ (u ⇨ w) ⊓ (w ⇨ u) := fun h₁ h₂ ↦ le_inf
    (le_himp_iff.mpr ((le_inf inf_le_left (le_himp_iff.mp (h₁.trans inf_le_left))).trans
      (le_himp_iff.mp (h₂.trans inf_le_right))))
    (le_himp_iff.mpr ((le_inf inf_le_left (le_himp_iff.mp (h₂.trans inf_le_left))).trans
      (le_himp_iff.mp (h₁.trans inf_le_right))))
  have hcongr : ∀ {opA : B → B → B} {opH : H → H → H},
      (∀ {x₁ x₂ y₁ y₂ : B}, d ≤ x₁ ⇨ y₁ → d ≤ y₁ ⇨ x₁ → d ≤ x₂ ⇨ y₂ → d ≤ y₂ ⇨ x₂ →
        d ≤ opA x₁ x₂ ⇨ opA y₁ y₂) →
      (∀ h₁ h₂ : H, d ≤ (b (opH h₁ h₂) ⇨ opA (b h₁) (b h₂)) ⊓ (opA (b h₁) (b h₂) ⇨ b (opH h₁ h₂))) →
      ∀ {x₁ x₂ : B} {h₁ h₂ : H}, d ≤ (x₁ ⇨ b h₁) ⊓ (b h₁ ⇨ x₁) → d ≤ (x₂ ⇨ b h₂) ⊓ (b h₂ ⇨ x₂) →
        d ≤ (opA x₁ x₂ ⇨ b (opH h₁ h₂)) ⊓ (b (opH h₁ h₂) ⇨ opA x₁ x₂) :=
    fun hop hd ↦ fun {_ _ _ _} i₁ i₂ ↦
    htr (le_inf (hop (i₁.trans inf_le_left) (i₁.trans inf_le_right) (i₂.trans inf_le_left)
      (i₂.trans inf_le_right)) (hop (i₁.trans inf_le_right) (i₁.trans inf_le_left)
      (i₂.trans inf_le_right) (i₂.trans inf_le_left))) (hd _ _)
  induction φ with
  | var _ => simp
  | bot => exact le_inf (le_himp_iff.mpr (by simp)) hBot
  | and _ _ i₁ i₂ => exact hcongr (fun h₁ _ h₂ _ ↦ le_himp_iff.mpr <| le_inf
      ((inf_le_inf_left d inf_le_left).trans (le_himp_iff.mp h₁))
      ((inf_le_inf_left d inf_le_right).trans (le_himp_iff.mp h₂))) hInf i₁ i₂
  | or _ _ i₁ i₂ => exact hcongr (fun h₁ _ h₂ _ ↦ le_himp_iff.mpr <| by
      rw [inf_sup_left]; exact sup_le ((le_himp_iff.mp h₁).trans le_sup_left)
        ((le_himp_iff.mp h₂).trans le_sup_right)) hSup i₁ i₂
  | imp _ _ i₁ i₂ => exact hcongr (fun _ h₁ h₂ _ ↦ le_himp_iff.mpr <| le_himp_iff.mpr <|
      (le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (le_himp_iff.mp h₁)))).trans
      ((inf_le_inf_left d himp_inf_le).trans (le_himp_iff.mp h₂))) hImp i₁ i₂

private lemma exists_mem_of_mem_siFFr_sInf {S : Set IntermediateLogic}
    {F : FinPosetFrame} (hF : F ∈ siFFr (sInf S)) (w : FinPosetWorld F) :
    ∃ M ∈ S, ∀ φ ∈ M, IntFormula.KripkeValidOn (Set.Ici w) φ := by
  let W := Set.Ici w; let H := OrderDual (UpperSet W); let w₀ : W := ⟨w, Set.mem_Ici.mpr le_rfl⟩
  have : Finite H := Finite.of_injective (fun x : H ↦ ((OrderDual.ofDual x : UpperSet W) : Set W))
    (fun _ _ h ↦ OrderDual.ofDual_inj.mp (SetLike.coe_injective h))
  let _ : Fintype H := Fintype.ofFinite H
  let c : H := OrderDual.toDual ⟨{u : W | u ≠ w₀},
    fun u _ huv hu hbot ↦ hu (Subtype.ext (le_antisymm (hbot ▸ huv) u.2))⟩
  have hc_top : c ≠ ⊤ := fun htop ↦ (show w₀ ∉ (OrderDual.ofDual c : UpperSet W) from (· rfl))
    (htop ▸ (show w₀ ∈ (OrderDual.ofDual (⊤ : H) : UpperSet W) from trivial))
  have hle_c : ∀ x : H, x ≠ ⊤ → x ≤ c := fun x hx u hux hbot ↦ hx <| by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ (OrderDual.ofDual x : UpperSet W).upper y.2 (hbot ▸ hux)⟩
  let m := Fintype.card H; let e := Fintype.equivFin H
  let v₀ : ℕ → H := fun i ↦ if hi : i < m then e.symm ⟨i, hi⟩ else ⊥
  have hv₀_eq : ∀ h : H, v₀ (e h).val = h := fun h ↦ by
    dsimp only [v₀]; split_ifs with hlt; exacts [e.symm_apply_apply h, (hlt (e h).isLt).elim]
  let Γ₀ : Set (IntFormula ℕ) := (sInf S : IntermediateLogic)
  let f₀ : HeytingHom (IntLindenbaum Γ₀) H := IntLindenbaum.lift v₀ fun ψ hψ ↦
    (heytingValid_dual_upperSet_iff_kripkeValidOn ψ).mpr (mem_siFFr_iff_forall_Ici.mp hF w ψ hψ) v₀
  let a : H → IntLindenbaum Γ₀ := fun h ↦ IntLindenbaum.mk Γ₀ (.var (e h).val)
  let gOp {K : Type} [HeytingAlgebra K] (b : H → K) (op : H → H → H) (syn : K → K → K) : K :=
    Finset.univ.inf fun p : Fin m × Fin m ↦
      (b (op (e.symm p.1) (e.symm p.2)) ⇨ syn (b (e.symm p.1)) (b (e.symm p.2))) ⊓
      (syn (b (e.symm p.1)) (b (e.symm p.2)) ⇨ b (op (e.symm p.1) (e.symm p.2)))
  let gStar : IntLindenbaum Γ₀ :=
    a ⊤ ⊓ (a ⊥ ⇨ ⊥) ⊓ gOp a (· ⊔ ·) (· ⊔ ·) ⊓ gOp a (· ⊓ ·) (· ⊓ ·) ⊓ gOp a (· ⇨ ·) (· ⇨ ·)
  have hfa : ∀ h : H, f₀ (a h) = h := hv₀_eq
  have hfg : f₀ gStar = ⊤ := by
    dsimp only [gStar]; simp only [map_inf, inf_eq_top_iff]
    refine ⟨⟨⟨⟨hfa ⊤, by rw [map_himp, map_bot, hfa, himp_self]⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals
      dsimp only [gOp]; rw [map_finset_inf]
      exact top_le_iff.mp (Finset.le_inf fun p _ ↦ le_of_eq <| by
        simp only [Function.comp_apply, map_inf, map_himp, map_sup, hfa, himp_self, inf_idem])
  obtain ⟨γ, hγ⟩ := IntLindenbaum.surjective_mk Γ₀ gStar
  have hnot_mem : ¬ (γ.imp (.var (e c).val) ∈ sInf S) := fun hmem ↦ hc_top (top_le_iff.mp
    (hfg ▸ (hv₀_eq c ▸ OrderHomClass.mono f₀ (hγ ▸ IntLindenbaum.mk_le_mk_iff.mpr
      ((IntermediateLogic.intProvable_iff_mem (sInf S)).mpr hmem)))))
  rw [IntermediateLogic.mem_sInf] at hnot_mem; push Not at hnot_mem; obtain ⟨M, hMS, hγM⟩ :=
    hnot_mem
  let π : HeytingHom (IntLindenbaum Γ₀) (IntLindenbaum (↑M : Set (IntFormula ℕ))) :=
    IntLindenbaum.lift (fun p ↦ IntLindenbaum.mk (↑M) (.var p)) fun ψ hψ ↦ by
      rw [IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff]
      exact IntProvable.hyp (IntermediateLogic.mem_sInf.mp hψ M hMS)
  have hπ_mk : ∀ χ : IntFormula ℕ, π (IntLindenbaum.mk Γ₀ χ) = IntLindenbaum.mk (↑M) χ :=
    fun χ ↦ IntLindenbaum.eval_mk_var χ
  let d := π gStar; let b : H → IntLindenbaum (↑M : Set (IntFormula ℕ)) := fun h ↦ π (a h)
  have hd_le : d ≤ b ⊤ ∧ d ≤ b ⊥ ⇨ ⊥ ∧ d ≤ gOp b (· ⊔ ·) (· ⊔ ·) ∧
      d ≤ gOp b (· ⊓ ·) (· ⊓ ·) ∧ d ≤ gOp b (· ⇨ ·) (· ⇨ ·) := by
    dsimp only [d, b, gStar, gOp]; simp only [map_inf, map_himp, map_bot, map_finset_inf]
    exact ⟨inf_le_of_left_le (inf_le_of_left_le (inf_le_of_left_le inf_le_left)),
      inf_le_of_left_le (inf_le_of_left_le (inf_le_of_left_le inf_le_right)),
      inf_le_of_left_le (inf_le_of_left_le inf_le_right), inf_le_of_left_le inf_le_right,
        inf_le_right⟩
  have hOp_inst : ∀ {op : H → H → H} {syn}, d ≤ gOp b op syn → ∀ h₁ h₂ : H,
      d ≤ (b (op h₁ h₂) ⇨ syn (b h₁) (b h₂)) ⊓ (syn (b h₁) (b h₂) ⇨ b (op h₁ h₂)) := fun hle h₁ h₂ ↦
    by simpa only [e.symm_apply_apply] using hle.trans (Finset.inf_le (Finset.mem_univ (e h₁,
      e h₂)))
  have hdiag := diagram_eval_biimp v₀ b d hd_le.2.1 (hOp_inst hd_le.2.2.1)
    (hOp_inst hd_le.2.2.2.1) (hOp_inst hd_le.2.2.2.2)
  refine ⟨M, hMS, fun φ hφ ↦ (heytingValid_dual_upperSet_iff_kripkeValidOn φ).mp fun v ↦ ?_⟩
  rw [← show v₀ ∘ (fun p ↦ (e (v p)).val) = v from funext fun p ↦ hv₀_eq (v p),
    ← IntFormula.eval_map]; set ψ := φ.map fun p ↦ (e (v p)).val
  have hevalB : ψ.eval (fun p ↦ b (v₀ p)) = ⊤ := by
    rw [show (fun p ↦ b (v₀ p)) = (fun p ↦ IntLindenbaum.mk (↑M) (.var p)) ∘
      (fun p ↦ (e (v₀ p)).val) from funext fun p ↦ hπ_mk _,
      ← IntFormula.eval_map, IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff]
    exact IntProvable.hyp (M.map_mem (M.map_mem hφ _) _)
  have hdbc : d ≤ b (ψ.eval v₀) := by
    have h1 := (hdiag ψ).trans inf_le_left; rwa [hevalB, top_himp] at h1
  by_contra hne
  have hd_imp : d ≤ b ⊤ ⇨ (b (ψ.eval v₀) ⇨ b c) := by
    have h1 := (hOp_inst hd_le.2.2.2.2 (ψ.eval v₀) c).trans inf_le_left
    rwa [himp_eq_top_iff.mpr (hle_c _ hne)] at h1
  exact hγM <| (IntermediateLogic.intProvable_iff_mem M).mp (IntLindenbaum.mk_le_mk_iff.mp <| by
    simpa only [d, b, a, ← hγ, hπ_mk] using (le_inf le_rfl hdbc).trans
      (le_himp_iff.mp ((le_inf le_rfl hd_le.1).trans (le_himp_iff.mp hd_imp))))

/-- **Remark 3.10 (superintuitionistic fmp spans are closed intervals)**: for `L₀ ≤ L`,
`siFmpSpan L₀ L = Set.Icc (sInf (siFmpSpan L₀ L)) (sSup (siFmpSpan L₀ L))`. -/
theorem siFmpSpan_eq_Icc {L₀ L : IntermediateLogic} (hL : L₀ ≤ L) :
    siFmpSpan L₀ L = Set.Icc (sInf (siFmpSpan L₀ L)) (sSup (siFmpSpan L₀ L)) := by
  let S := siFmpSpan L₀ L; have hL_mem : L ∈ S := mem_siFmpSpan_self hL
  have hSup_mem : sSup S ∈ S := by
    refine ⟨hL.trans (le_sSup hL_mem), ?_⟩
    rw [siFFr_sSup_eq_iInter]; ext F; simp only [mem_iInter]
    exact ⟨fun h ↦ h L hL_mem, fun h M hM ↦ hM.2 ▸ h⟩
  have hInf_mem : sInf S ∈ S := by
    refine ⟨le_sInf fun _ hM ↦ hM.1, Subset.antisymm ?_ (siFFr_antitone (sInf_le hL_mem))⟩
    refine fun F hF ↦ mem_siFFr_iff_forall_Ici.mpr fun w φ hφ ↦ ?_
    obtain ⟨M, hMS, hM_valid⟩ := exists_mem_of_mem_siFFr_sInf hF w
    obtain ⟨Gw, hGw⟩ := kripkeValidOn_iff_exists_finPosetFrame (W := Set.Ici w)
    have hGwM : Gw ∈ siFFr M := fun ψ hψ ↦ (hGw ψ).mp (hM_valid ψ hψ)
    exact (hGw φ).mpr ((hMS.2 ▸ hGwM) φ hφ)
  exact Subset.antisymm (fun _ hM ↦ ⟨sInf_le hM, le_sSup hM⟩)
    ((siFmpSpan_ordConnected L₀ L).out hInf_mem hSup_mem)

end SuperintuitionisticDichotomy

end Papers.arxiv_2603_27203
