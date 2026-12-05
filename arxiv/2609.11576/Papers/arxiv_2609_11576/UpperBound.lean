module

public import Papers.arxiv_2609_11576.Recognition
public import TauCeti.Computability.Hierarchy.One
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.RE

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Gödel Encoding and Bounded Countermodel Search for Medvedev Logic (`prop:upper`)

Formalizes the effective Gödel encoding of `IntFormula ℕ` and the bounded frame countermodel
search establishing `MLᶜ ∈ Σ⁰₁` (`REPred`) and `ML ∈ Π⁰₁` in Section 6 of Pawel Pawlowski,
*Medvedev Logic is Not Decidable. It is
$\Pi^0_1$-complete. Who Would Have Guessed?* (`arXiv:2609.11576v1`).

## Main declarations

- `Papers.arxiv_2609_11576.encodeIntFormula`,
  `Papers.arxiv_2609_11576.decodeIntFormula`,
  `Papers.arxiv_2609_11576.intFormulaEquivNat`,
  `Papers.arxiv_2609_11576.instPrimcodableIntFormula`: primitive recursive Gödel encoding of
  `IntFormula ℕ`.
- `Papers.arxiv_2609_11576.primrec_bigAnd_nat`,
  `Papers.arxiv_2609_11576.primrec_intFormula_varList`: primitive recursiveness of finite
  conjunctions and variable extraction.
- `Papers.arxiv_2609_11576.countermodelsFrameBool`,
  `Papers.arxiv_2609_11576.primrec₂_countermodelsFrameBool`,
  `Papers.arxiv_2609_11576.countermodelsFrameBool_eq_true_iff`,
  `Papers.arxiv_2609_11576.isSigma_one_not_mem_mlLogic`,
  `Papers.arxiv_2609_11576.rePred_not_mem_mlLogic`,
  `Papers.arxiv_2609_11576.isPi_one_mlLogic`,
  `Papers.arxiv_2609_11576.isPi_one_mlLogic_nat`: bounded search over finite Medvedev frames
  establishing `ML ∈ Π⁰₁`.

## Source correspondence

- `The_one.tex`:
  `encodeIntFormula`, `decodeIntFormula`, `intFormulaEquivNat`, `instPrimcodableIntFormula`.
- `The_one.tex`:
  `countermodelsFrameBool`, `primrec₂_countermodelsFrameBool`,
  `countermodelsFrameBool_eq_true_iff`, `not_mem_mlLogic_iff_exists_countermodelsFrameBool`,
  `isSigma_one_not_mem_mlLogic`, `rePred_not_mem_mlLogic`, `isPi_one_mlLogic`,
  `isPi_one_mlLogic_nat`.
-/

public section

namespace Papers.arxiv_2609_11576

open TauCeti.ArithmeticalHierarchy

/-! ### 1. Effective Gödel Encoding of `IntFormula ℕ` -/

section FormulaEncoding

/-- Primitive recursive Gödel encoding `IntFormula ℕ → ℕ`. -/
def encodeIntFormula : IntFormula ℕ → ℕ
  | .bot => 0
  | .var p => 4 * p + 1
  | .and φ ψ => 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2
  | .or φ ψ => 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3
  | .imp φ ψ => 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 4

lemma encodeIntFormula_bot : encodeIntFormula .bot = 0 := by rw [encodeIntFormula]
lemma encodeIntFormula_var (p : ℕ) : encodeIntFormula (.var p) = 4 * p + 1 := by
  rw [encodeIntFormula]
lemma encodeIntFormula_and (φ ψ : IntFormula ℕ) :
    encodeIntFormula (φ.and ψ) = 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2 := by
  rw [encodeIntFormula]
lemma encodeIntFormula_or (φ ψ : IntFormula ℕ) :
    encodeIntFormula (φ.or ψ) = 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3 := by
  rw [encodeIntFormula]
lemma encodeIntFormula_imp (φ ψ : IntFormula ℕ) :
    encodeIntFormula (φ.imp ψ) = 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 4 := by
  rw [encodeIntFormula]

/-- Inverse Gödel decoder `ℕ → IntFormula ℕ`. -/
def decodeIntFormula (n : ℕ) : IntFormula ℕ :=
  match n with
  | 0 => .bot
  | m + 1 =>
    let q := m / 4
    let r := m % 4
    if r = 0 then .var q
    else if r = 1 then .and (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2)
    else if r = 2 then .or (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2)
    else .imp (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2)
termination_by n
decreasing_by
  all_goals
    have h1 : (m / 4).unpair.1 ≤ m / 4 := Nat.unpair_left_le _
    have h2 : (m / 4).unpair.2 ≤ m / 4 := Nat.unpair_right_le _
    omega

lemma decodeIntFormula_zero : decodeIntFormula 0 = .bot := by
  rw [decodeIntFormula]

lemma decodeIntFormula_succ (m : ℕ) :
    decodeIntFormula (m + 1) =
      let q := m / 4
      let r := m % 4
      if r = 0 then .var q
      else if r = 1 then .and (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2)
      else if r = 2 then .or (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2)
      else .imp (decodeIntFormula q.unpair.1) (decodeIntFormula q.unpair.2) := by
  rw [decodeIntFormula]

@[simp]
theorem decodeIntFormula_encodeIntFormula (φ : IntFormula ℕ) :
    decodeIntFormula (encodeIntFormula φ) = φ := by
  induction φ with
  | var p =>
    change decodeIntFormula (4 * p + 1) = .var p
    rw [show 4 * p + 1 = 4 * p + 0 + 1 by omega, decodeIntFormula_succ]
    simp
  | bot => exact decodeIntFormula_zero
  | and φ ψ ih₁ ih₂ =>
    change decodeIntFormula (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) = _
    rw [show 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2 =
      (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) + 1 by omega,
      decodeIntFormula_succ]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) % 4 = 1 := by omega
    simp [hq, hr, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    change decodeIntFormula (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) = _
    rw [show 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3 =
      (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) + 1 by omega,
      decodeIntFormula_succ]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) % 4 = 2 := by omega
    simp [hq, hr, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    change decodeIntFormula (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 4) = _
    rw [show 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 4 =
      (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) + 1 by omega,
      decodeIntFormula_succ]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) % 4 = 3 := by omega
    simp [hq, hr, ih₁, ih₂]

@[simp]
theorem encodeIntFormula_decodeIntFormula (n : ℕ) :
    encodeIntFormula (decodeIntFormula n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [decodeIntFormula_zero]; rfl
    | succ m =>
      rw [decodeIntFormula_succ]
      have h1 : (m / 4).unpair.1 < m + 1 := by
        have := Nat.unpair_left_le (m / 4); omega
      have h2 : (m / 4).unpair.2 < m + 1 := by
        have := Nat.unpair_right_le (m / 4); omega
      have ih₁ := ih _ h1
      have ih₂ := ih _ h2
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with hr | hr | hr | hr
      · rw [ite_eq_left hr]
        simp only [encodeIntFormula]
        omega
      · rw [ite_eq_right (by omega), ite_eq_left hr]
        simp only [encodeIntFormula, ih₁, ih₂, Nat.pair_unpair]
        omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
        simp only [encodeIntFormula, ih₁, ih₂, Nat.pair_unpair]
        omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [encodeIntFormula, ih₁, ih₂, Nat.pair_unpair]
        omega

/-- Explicit bijection `IntFormula ℕ ≃ ℕ` backing `instPrimcodableIntFormula`. -/
def intFormulaEquivNat : IntFormula ℕ ≃ ℕ where
  toFun := encodeIntFormula
  invFun := decodeIntFormula
  left_inv := decodeIntFormula_encodeIntFormula
  right_inv := encodeIntFormula_decodeIntFormula

/-- Scoped `Primcodable` instance on `IntFormula ℕ`. -/
scoped instance instPrimcodableIntFormula : Primcodable (IntFormula ℕ) :=
  Primcodable.ofEquiv ℕ intFormulaEquivNat

@[simp]
lemma encode_intFormula_eq (φ : IntFormula ℕ) :
    Encodable.encode φ = encodeIntFormula φ := by
  rfl

@[simp]
lemma intFormulaEquivNat_apply (φ : IntFormula ℕ) :
    intFormulaEquivNat φ = encodeIntFormula φ := by rfl

@[simp]
lemma intFormulaEquivNat_symm_apply (n : ℕ) :
    intFormulaEquivNat.symm n = decodeIntFormula n := by rfl

/-- Primitive recursiveness of `encodeIntFormula`. -/
theorem primrec_encodeIntFormula : Primrec encodeIntFormula :=
  Primrec.encode.of_eq fun φ ↦ (encode_intFormula_eq φ).symm

/-- Primitive recursiveness of `decodeIntFormula`. -/
theorem primrec_decodeIntFormula : Primrec decodeIntFormula := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n ↦ by simp

/-- Computability of `encodeIntFormula`. -/
theorem computable_encodeIntFormula : Computable encodeIntFormula :=
  primrec_encodeIntFormula.to_comp

/-- Computability of `decodeIntFormula`. -/
theorem computable_decodeIntFormula : Computable decodeIntFormula :=
  primrec_decodeIntFormula.to_comp

/-- Primitive recursiveness of `IntFormula.var : ℕ → IntFormula ℕ`. -/
theorem primrec_intFormula_var : Primrec (IntFormula.var : ℕ → IntFormula ℕ) := by
  rw [← Primrec.encode_iff]
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) .id)
    (Primrec.const 1)).of_eq fun p ↦ by
    simp [encodeIntFormula]

private lemma primrec₂_intFormula_bin (op : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) (k : ℕ)
    (hk : ∀ φ ψ : IntFormula ℕ,
      encodeIntFormula (op φ ψ) = 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + k) :
    Primrec₂ op := by
  refine Primrec₂.mk <| Primrec.encode_iff.1 ?_
  have hpair : Primrec (fun p : IntFormula ℕ × IntFormula ℕ ↦
      Nat.pair (Encodable.encode p.1) (Encodable.encode p.2)) :=
    Primrec₂.natPair.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hpair)
    (Primrec.const k)).of_eq fun ⟨φ, ψ⟩ ↦ by simp [hk]

/-- Primitive recursiveness of `IntFormula.and` on `IntFormula ℕ`. -/
theorem primrec₂_intFormula_and :
    Primrec₂ (IntFormula.and : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) :=
  primrec₂_intFormula_bin IntFormula.and 2 encodeIntFormula_and

/-- Primitive recursiveness of `IntFormula.or` on `IntFormula ℕ`. -/
theorem primrec₂_intFormula_or :
    Primrec₂ (IntFormula.or : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) :=
  primrec₂_intFormula_bin IntFormula.or 3 encodeIntFormula_or

/-- Primitive recursiveness of `IntFormula.imp` on `IntFormula ℕ`. -/
theorem primrec₂_intFormula_imp :
    Primrec₂ (IntFormula.imp : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) :=
  primrec₂_intFormula_bin IntFormula.imp 4 encodeIntFormula_imp

/-- Primitive recursiveness of `IntFormula.neg` on `IntFormula ℕ`. -/
theorem primrec_intFormula_neg : Primrec (IntFormula.neg : IntFormula ℕ → IntFormula ℕ) :=
  (primrec₂_intFormula_imp.comp .id (Primrec.const (.bot : IntFormula ℕ))).of_eq fun φ ↦ by
    dsimp only [id_eq]
    rw [IntFormula.neg_def]

/-- Primitive recursiveness of finite list conjunctions `bigAnd` on `IntFormula ℕ`. -/
theorem primrec_bigAnd_nat : Primrec (bigAnd : List (IntFormula ℕ) → IntFormula ℕ) := by
  let step : List (IntFormula ℕ) → IntFormula ℕ × IntFormula ℕ → IntFormula ℕ :=
    fun _ q ↦ q.1.and q.2
  have hstep : Primrec₂ step :=
    Primrec₂.mk (primrec₂_intFormula_and.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr Primrec.id (Primrec.const (.top : IntFormula ℕ)) hstep).of_eq
    fun φs ↦ ?_
  induction φs with
  | nil => exact bigAnd_nil.symm
  | cons φ φs ih =>
    dsimp only [step, id_eq] at ih ⊢
    rw [List.foldr_cons, bigAnd_cons, ih]

/-- Primitive recursiveness of variable extraction `IntFormula.varList` on `IntFormula ℕ`. -/
theorem primrec_intFormula_varList :
    Primrec (IntFormula.varList : IntFormula ℕ → List ℕ) := by
  let g : Unit → List (List ℕ) → Option (List ℕ) := fun _ hist ↦
    match hist.length with
    | 0 => some []
    | m + 1 =>
      let q := m / 4
      let r := m % 4
      if r = 0 then some [q]
      else some ((hist[q.unpair.1]?.getD []) ++ (hist[q.unpair.2]?.getD []))
  have hg : Primrec₂ g := by
    refine Primrec₂.mk ?_
    have hlen : Primrec (fun p : Unit × List (List ℕ) ↦ p.2.length) :=
      Primrec.list_length.comp .snd
    let step : Unit × List (List ℕ) → ℕ → Option (List ℕ) := fun p m ↦
      if m % 4 = 0 then some [m / 4]
      else some ((p.2[(m / 4).unpair.1]?.getD []) ++ (p.2[(m / 4).unpair.2]?.getD []))
    have hstep : Primrec₂ step := by
      refine Primrec₂.mk ?_
      have hq : Primrec (fun p : (Unit × List (List ℕ)) × ℕ ↦ p.2 / 4) :=
        Primrec.nat_div.comp .snd (Primrec.const 4)
      have hr : Primrec (fun p : (Unit × List (List ℕ)) × ℕ ↦ p.2 % 4) :=
        Primrec.nat_mod.comp .snd (Primrec.const 4)
      have hhist : Primrec (fun p : (Unit × List (List ℕ)) × ℕ ↦ p.1.2) :=
        Primrec.snd.comp .fst
      have h1 : Primrec (fun p : (Unit × List (List ℕ)) × ℕ ↦
          (p.1.2[(p.2 / 4).unpair.1]?).getD []) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hhist (Primrec.fst.comp (Primrec.unpair.comp hq)))
          (Primrec.const [])
      have h2 : Primrec (fun p : (Unit × List (List ℕ)) × ℕ ↦
          (p.1.2[(p.2 / 4).unpair.2]?).getD []) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hhist (Primrec.snd.comp (Primrec.unpair.comp hq)))
          (Primrec.const [])
      exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
        (Primrec.option_some.comp (Primrec.list_cons.comp hq (Primrec.const [])))
        (Primrec.option_some.comp (Primrec.list_append.comp h1 h2))
    refine (Primrec.nat_casesOn hlen (Primrec.const (some ([] : List ℕ))) hstep).of_eq
      fun ⟨_, hist⟩ ↦ ?_
    cases h : hist.length <;> simp [g, step, h]
  have hrec := Primrec.nat_strong_rec
    (fun (_ : Unit) n ↦ (decodeIntFormula n).varList) hg fun _ n ↦ by
    cases n with
    | zero => simp [g, decodeIntFormula_zero]
    | succ m =>
      have h1 : (m / 4).unpair.1 < m + 1 := by
        have := Nat.unpair_left_le (m / 4); omega
      have h2 : (m / 4).unpair.2 < m + 1 := by
        have := Nat.unpair_right_le (m / 4); omega
      simp only [g, List.length_map, List.length_range]
      rw [decodeIntFormula_succ]
      have hl₁ : ((List.range (m + 1)).map (fun k ↦ (decodeIntFormula k).varList))[
          (m / 4).unpair.1]? = some (decodeIntFormula (m / 4).unpair.1).varList := by
        rw [List.getElem?_map, List.getElem?_range h1]; rfl
      have hl₂ : ((List.range (m + 1)).map (fun k ↦ (decodeIntFormula k).varList))[
          (m / 4).unpair.2]? = some (decodeIntFormula (m / 4).unpair.2).varList := by
        rw [List.getElem?_map, List.getElem?_range h2]; rfl
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with hr | hr | hr | hr
      · simp [hr]
      · simp [hr, hl₁, hl₂]
      · simp [hr, hl₁, hl₂]
      · simp [hr, hl₁, hl₂]
  have hdec : Primrec (fun n : ℕ ↦ (decodeIntFormula n).varList) :=
    hrec.comp (Primrec.const ()) Primrec.id
  exact (hdec.comp Primrec.encode).of_eq fun φ ↦ by
    simp

end FormulaEncoding

/-! ### 2. Bounded Countermodel Search and `ML ∈ Π⁰₁` (`prop:upper`) -/

section UpperBound

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) := by
  let step : α → β × Bool → Bool := fun a q ↦ p a q.1 || q.2
  have hstep : Primrec₂ step :=
    (Primrec.or.comp (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => simp [List.any_cons, step, ih]

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).all (p a)) := by
  let step : α → β × Bool → Bool := fun a q ↦ p a q.1 && q.2
  have hstep : Primrec₂ step :=
    (Primrec.and.comp (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const true) hstep).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, step, ih]

private lemma primrec₂_list_elem {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (x : α) ↦ l.elem x) := by
  let p : List α × α → α → Bool := fun a y ↦ decide (y = a.2)
  have hp : Primrec₂ p :=
    Primrec₂.mk (Primrec.beq.comp .snd (Primrec.snd.comp .fst))
  refine Primrec₂.mk <| (primrec_list_any .fst hp).of_eq fun ⟨l, x⟩ ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [p, List.any_eq_true, decide_eq_true_eq, List.elem_eq_mem]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (x :: ·)

private lemma primrec_allSublists {α : Type*} [Primcodable α] :
    Primrec (allSublists : List α → List (List α)) := by
  have hstep : Primrec₂ (fun (_ : List α) (st : α × List α × List (List α)) ↦
      st.2.2 ++ st.2.2.map (fun s ↦ st.1 :: s)) :=
    Primrec₂.mk <| Primrec.list_append.comp
      (Primrec.snd.comp (Primrec.snd.comp .snd))
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .snd))
        (Primrec₂.mk (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)))
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) hstep).of_eq fun xs ↦ ?_
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [id_eq] at ih ⊢
    rw [allSublists, ← ih]

private lemma mem_allSublists_iff {α : Type*} {xs ys : List α} :
    ys ∈ allSublists xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [allSublists]
  | cons x xs ih =>
    simp only [allSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨zs, hzs, rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x hzs
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_, h, rfl⟩

private def medWorlds (n : ℕ) : List (List ℕ) :=
  (allSublists (List.range (n + 1))).filter (fun w ↦ !w.isEmpty)

private lemma primrec_medWorlds : Primrec medWorlds := by
  have hne : PrimrecPred (fun w : List ℕ ↦ !w.isEmpty = true) :=
    Primrec.primrecPred <| (Primrec.not.comp
      (Primrec.list_casesOn .id (Primrec.const true) (Primrec.const false).to₂)).of_eq
      fun w ↦ by cases w <;> rfl
  refine ((Primrec.listFilter hne).comp (primrec_allSublists.comp
    (Primrec.list_range.comp (Primrec.succ.comp .id)))).of_eq fun n ↦ ?_
  simp only [medWorlds]
  rfl

private lemma medWorlds_props {n : ℕ} {w : List ℕ} (hw : w ∈ medWorlds n) :
    w ≠ [] ∧ ∀ x ∈ w, x < n + 1 := by
  simp only [medWorlds, List.mem_filter, mem_allSublists_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hw
  exact ⟨hw.2, fun x hx ↦ List.mem_range.mp (hw.1.subset hx)⟩

private def worldLe (w₁ w₂ : List ℕ) : Bool :=
  w₂.all (fun x ↦ w₁.elem x)

private lemma primrec₂_worldLe : Primrec₂ worldLe := by
  let p : List ℕ × List ℕ → ℕ → Bool := fun w x ↦ w.1.elem x
  have hp : Primrec₂ p := Primrec₂.mk (primrec₂_list_elem.comp (Primrec.fst.comp .fst) .snd)
  exact Primrec₂.mk <| (primrec_list_all .snd hp).of_eq fun ⟨w₁, w₂⟩ ↦ rfl

private def listToFrame (n : ℕ) (w : List ℕ) (hw : w ∈ medWorlds n) : MedvedevFrame (n + 1) :=
  ⟨Finset.univ.filter (fun i : Fin (n + 1) ↦ decide (i.1 ∈ w)), by
    have hp := medWorlds_props hw
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w hp.1
    exact ⟨⟨x, hp.2 x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hx⟩⟩⟩

private lemma mem_listToFrame_iff {n : ℕ} {w : List ℕ} (hw : w ∈ medWorlds n)
    (i : Fin (n + 1)) : i ∈ (listToFrame n w hw).1 ↔ i.1 ∈ w := by
  simp [listToFrame]

private def frameToList {n : ℕ} (s : MedvedevFrame (n + 1)) : List ℕ :=
  (List.range (n + 1)).filter
    (fun x ↦ if hx : x < n + 1 then decide (⟨x, hx⟩ ∈ s.1) else false)

private lemma mem_frameToList_iff {n : ℕ} {s : MedvedevFrame (n + 1)} {x : ℕ} :
    x ∈ frameToList s ↔ ∃ h : x < n + 1, (⟨x, h⟩ : Fin (n + 1)) ∈ s.1 := by
  simp only [frameToList, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hx, hdec⟩
    rw [dite_eq_left hx, decide_eq_true_eq] at hdec
    exact ⟨hx, hdec⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨hx, by rw [dite_eq_left hx, decide_eq_true_eq]; exact hmem⟩

private lemma frameToList_mem_medWorlds {n : ℕ} (s : MedvedevFrame (n + 1)) :
    frameToList s ∈ medWorlds n := by
  rw [medWorlds, List.mem_filter, mem_allSublists_iff]
  refine ⟨List.filter_sublist, ?_⟩
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
  obtain ⟨i, hi⟩ := s.2
  exact List.ne_nil_of_mem (mem_frameToList_iff.mpr ⟨i.2, hi⟩)

private lemma listToFrame_frameToList {n : ℕ} (s : MedvedevFrame (n + 1)) :
    listToFrame n (frameToList s) (frameToList_mem_medWorlds s) = s := by
  ext i
  rw [mem_listToFrame_iff, mem_frameToList_iff]
  exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨i.2, hi⟩⟩

private lemma listToFrame_le_iff {n : ℕ} {w₁ w₂ : List ℕ}
    (h₁ : w₁ ∈ medWorlds n) (h₂ : w₂ ∈ medWorlds n) :
    listToFrame n w₁ h₁ ≤ listToFrame n w₂ h₂ ↔ worldLe w₁ w₂ = true := by
  rw [MedvedevFrame.le_iff, worldLe, List.all_eq_true]
  constructor
  · intro h x hx
    have hlt := (medWorlds_props h₂).2 x hx
    have hmem := h ((mem_listToFrame_iff h₂ ⟨x, hlt⟩).mpr hx)
    rw [mem_listToFrame_iff] at hmem
    exact List.elem_iff.mpr hmem
  · intro h i hi
    rw [mem_listToFrame_iff] at hi ⊢
    exact List.elem_iff.mp (h i.1 hi)

private def upSetOfList (n : ℕ) (U : List (List ℕ)) : UpperSet (MedvedevFrame (n + 1)) where
  carrier := {s : MedvedevFrame (n + 1) | ∃ w₀ ∈ U, ∀ i ∈ s.1, i.1 ∈ w₀}
  upper' _ _ hst := by
    rintro ⟨w₀, hw₀, hs⟩
    exact ⟨w₀, hw₀, fun i hi ↦ hs i (hst hi)⟩

private lemma mem_upSetOfList_iff {n : ℕ} {U : List (List ℕ)} {w : List ℕ}
    (hw : w ∈ medWorlds n) :
    listToFrame n w hw ∈ upSetOfList n U ↔ U.any (fun w₀ ↦ worldLe w₀ w) = true := by
  simp only [upSetOfList, List.any_eq_true, worldLe, List.all_eq_true]
  constructor
  · rintro ⟨w₀, hw₀, hall⟩
    refine ⟨w₀, hw₀, fun x hx ↦ ?_⟩
    exact List.elem_iff.mpr (hall ⟨x, (medWorlds_props hw).2 x hx⟩
      ((mem_listToFrame_iff hw ⟨x, (medWorlds_props hw).2 x hx⟩).mpr hx))
  · rintro ⟨w₀, hw₀, hall⟩
    exact ⟨w₀, hw₀, fun i hi ↦
      List.elem_iff.mp (hall i.1 ((mem_listToFrame_iff hw i).mp hi))⟩

private lemma exists_sublist_upSetOfList_eq (n : ℕ) (V₀ : UpperSet (MedvedevFrame (n + 1))) :
    ∃ U ∈ allSublists (medWorlds n), upSetOfList n U = V₀ := by
  classical
  let U := (medWorlds n).filter (fun w ↦ decide (∃ hw : w ∈ medWorlds n, listToFrame n w hw ∈ V₀))
  refine ⟨U, mem_allSublists_iff.mpr List.filter_sublist, UpperSet.ext (Set.ext fun s ↦ ?_)⟩
  simp only [upSetOfList, U, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨w₀, ⟨hw₀, ⟨_, hV⟩⟩, hs⟩
    exact V₀.upper (show listToFrame n w₀ hw₀ ≤ s from fun i hi ↦
      (mem_listToFrame_iff hw₀ i).mpr (hs i hi)) hV
  · intro hs
    refine ⟨frameToList s, ⟨frameToList_mem_medWorlds s,
      frameToList_mem_medWorlds s, (listToFrame_frameToList s).symm ▸ hs⟩, fun i hi ↦ ?_⟩
    exact mem_frameToList_iff.mpr ⟨i.2, hi⟩

private def allEnvs : List ℕ → List (List (List ℕ)) → List (List (ℕ × List (List ℕ)))
  | [], _ => [[]]
  | p :: ps, ups => ups.flatMap fun u ↦ (allEnvs ps ups).map fun e ↦ (p, u) :: e

private lemma primrec₂_allEnvs : Primrec₂ allEnvs := by
  refine Primrec₂.mk ?_
  let step : List ℕ × List (List (List ℕ)) →
      ℕ × List ℕ × List (List (ℕ × List (List ℕ))) →
      List (List (ℕ × List (List ℕ))) := fun q st ↦
    q.2.flatMap fun u ↦ st.2.2.map fun e ↦ (st.1, u) :: e
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    refine Primrec.list_flatMap (Primrec.snd.comp .fst) ?_
    refine Primrec₂.mk ?_
    refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))) ?_
    refine Primrec₂.mk ?_
    exact Primrec.list_cons.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst)))
        (Primrec.snd.comp .fst)) .snd
  refine (Primrec.list_rec .fst (Primrec.const [[]]) hstep).of_eq fun ⟨vars, ups⟩ ↦ ?_
  induction vars with
  | nil => rfl
  | cons p ps ih => simp [allEnvs, step, ih]

private lemma exists_mem_allEnvs_eq (n : ℕ) (V : ℕ → UpperSet (MedvedevFrame (n + 1)))
    (vars : List ℕ) :
    ∃ env ∈ allEnvs vars (allSublists (medWorlds n)),
      ∀ p ∈ vars, upSetOfList n ((env.lookup p).getD []) = V p := by
  induction vars with
  | nil => exact ⟨[], by simp [allEnvs], by simp⟩
  | cons p ps ih =>
    obtain ⟨u, hu, huV⟩ := exists_sublist_upSetOfList_eq n (V p)
    obtain ⟨e, he, heV⟩ := ih
    refine ⟨(p, u) :: e, ?_, fun q hq ↦ ?_⟩
    · simp only [allEnvs, List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, e, he, rfl⟩
    · simp only [List.mem_cons] at hq
      by_cases hqp : q = p
      · subst hqp
        simp [List.lookup, huV]
      · have hqps : q ∈ ps := hq.resolve_left hqp
        have hbeq : (q == p) = false := beq_false_of_ne hqp
        simp only [List.lookup, hbeq]
        exact heV q hqps

private def evalVarVec (ws : List (List ℕ)) (U : List (List ℕ)) : List Bool :=
  ws.map fun w ↦ U.any fun w₀ ↦ worldLe w₀ w

private lemma primrec₂_evalVarVec : Primrec₂ evalVarVec := by
  let p : List (List ℕ) × List (List ℕ) → List ℕ → Bool :=
    fun a w ↦ a.2.any fun w₀ ↦ worldLe w₀ w
  have hp : Primrec₂ p :=
    Primrec₂.mk <| primrec_list_any (Primrec.snd.comp .fst)
      (Primrec₂.mk (primrec₂_worldLe.comp .snd (Primrec.snd.comp .fst)))
  exact Primrec₂.mk <| (Primrec.list_map .fst hp).of_eq fun ⟨_, _⟩ ↦ rfl

private def evalBinVec (len : ℕ) (op : Bool → Bool → Bool) (v₁ v₂ : List Bool) : List Bool :=
  (List.range len).map fun i ↦ op (v₁[i]?.getD false) (v₂[i]?.getD false)

private lemma primrec_evalBinVec (op : Bool → Bool → Bool) (hop : Primrec₂ op) :
    Primrec (fun x : ℕ × List Bool × List Bool ↦ evalBinVec x.1 op x.2.1 x.2.2) := by
  let g : ℕ × List Bool × List Bool → ℕ → Bool :=
    fun x i ↦ op (x.2.1[i]?.getD false) (x.2.2[i]?.getD false)
  have hg : Primrec₂ g :=
    Primrec₂.mk <| hop.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)
        (Primrec.const false))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd)
        (Primrec.const false))
  exact (Primrec.list_map (Primrec.list_range.comp .fst) hg).of_eq fun ⟨_, _, _⟩ ↦ rfl

private def evalImpVec (ws : List (List ℕ)) (v₁ v₂ : List Bool) : List Bool :=
  (List.range ws.length).map fun i ↦
    let w := ws[i]?.getD []
    (List.range ws.length).all fun j ↦
      !(worldLe w (ws[j]?.getD [])) || !(v₁[j]?.getD false) || (v₂[j]?.getD false)

private lemma primrec_evalImpVec :
    Primrec (fun x : List (List ℕ) × List Bool × List Bool ↦ evalImpVec x.1 x.2.1 x.2.2) := by
  let cell : (List (List ℕ) × List Bool × List Bool) × ℕ → ℕ → Bool := fun xi j ↦
    let w := xi.1.1[xi.2]?.getD []
    !(worldLe w (xi.1.1[j]?.getD [])) || !(xi.1.2.1[j]?.getD false) ||
      (xi.1.2.2[j]?.getD false)
  have hcell : Primrec₂ cell := by
    refine Primrec₂.mk ?_
    have hw1 : Primrec (fun z : ((List (List ℕ) × List Bool × List Bool) × ℕ) × ℕ ↦
        z.1.1.1[z.1.2]?.getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
          (Primrec.snd.comp .fst))
        (Primrec.const [])
    have hw2 : Primrec (fun z : ((List (List ℕ) × List Bool × List Bool) × ℕ) × ℕ ↦
        z.1.1.1[z.2]?.getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp .fst)) .snd)
        (Primrec.const [])
    have hv1 : Primrec (fun z : ((List (List ℕ) × List Bool × List Bool) × ℕ) × ℕ ↦
        z.1.1.2.1[z.2]?.getD false) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst))) .snd)
        (Primrec.const false)
    have hv2 : Primrec (fun z : ((List (List ℕ) × List Bool × List Bool) × ℕ) × ℕ ↦
        z.1.1.2.2[z.2]?.getD false) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .fst))) .snd)
        (Primrec.const false)
    exact Primrec.or.comp
      (Primrec.or.comp (Primrec.not.comp (primrec₂_worldLe.comp hw1 hw2)) (Primrec.not.comp hv1))
      hv2
  let row : List (List ℕ) × List Bool × List Bool → ℕ → Bool := fun x i ↦
    (List.range x.1.length).all (cell (x, i))
  have hrow : Primrec₂ row :=
    Primrec₂.mk <| primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp
      (Primrec.fst.comp .fst))) hcell
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp .fst)) hrow).of_eq
    fun ⟨_, _, _⟩ ↦ rfl

private def evalVecStep (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ)))
    (hist : List (List Bool)) (m : ℕ) : List Bool :=
  match m with
  | 0 => ws.map (fun _ ↦ false)
  | k + 1 =>
    let q := k / 4
    let r := k % 4
    if r = 0 then
      evalVarVec ws ((env.lookup q).getD [])
    else
      let v₁ := hist[q.unpair.1]?.getD []
      let v₂ := hist[q.unpair.2]?.getD []
      if r = 1 then evalBinVec ws.length and v₁ v₂
      else if r = 2 then evalBinVec ws.length or v₁ v₂
      else evalImpVec ws v₁ v₂

private lemma primrec₂_evalVecStep :
    Primrec₂ (fun (a : List (List ℕ) × List (ℕ × List (List ℕ))) (hist : List (List Bool)) ↦
      evalVecStep a.1 a.2 hist hist.length) := by
  refine Primrec₂.mk ?_
  have hws : Primrec (fun p : (List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool) ↦
      p.1.1) := Primrec.fst.comp .fst
  have hm : Primrec (fun p : (List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool) ↦
      p.2.length) := Primrec.list_length.comp .snd
  have hzero : Primrec (fun p : (List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool) ↦
      p.1.1.map (fun _ ↦ false)) :=
    Primrec.list_map hws (Primrec.const false).to₂
  let step : ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) → ℕ → List Bool :=
    fun x k ↦
      let q := k / 4
      let r := k % 4
      if r = 0 then evalVarVec x.1.1 ((x.1.2.lookup q).getD [])
      else
        let v₁ := x.2[q.unpair.1]?.getD []
        let v₂ := x.2[q.unpair.2]?.getD []
        if r = 1 then evalBinVec x.1.1.length and v₁ v₂
        else if r = 2 then evalBinVec x.1.1.length or v₁ v₂
        else evalImpVec x.1.1 v₁ v₂
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have hws' : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦ x.1.1.1) :=
      hws.comp .fst
    have henv' : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦ x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp .fst)
    have hhist' : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦ x.1.2) :=
      Primrec.snd.comp .fst
    have hq : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦ x.2 / 4) :=
      Primrec.nat_div.comp .snd (Primrec.const 4)
    have hr : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦ x.2 % 4) :=
      Primrec.nat_mod.comp .snd (Primrec.const 4)
    have hU : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦
        (x.1.1.2.lookup (x.2 / 4)).getD []) :=
      Primrec.option_getD.comp (Primrec.listLookup.comp hq henv') (Primrec.const [])
    have hv₁ : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦
        (x.1.2[(x.2 / 4).unpair.1]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hhist' (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have hv₂ : Primrec (fun x :
        ((List (List ℕ) × List (ℕ × List (List ℕ))) × List (List Bool)) × ℕ ↦
        (x.1.2[(x.2 / 4).unpair.2]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hhist' (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have hvar := primrec₂_evalVarVec.comp hws' hU
    have hand := (primrec_evalBinVec and Primrec.and).comp
      (Primrec.pair (Primrec.list_length.comp hws') (Primrec.pair hv₁ hv₂))
    have hor := (primrec_evalBinVec or Primrec.or).comp
      (Primrec.pair (Primrec.list_length.comp hws') (Primrec.pair hv₁ hv₂))
    have himp := primrec_evalImpVec.comp (Primrec.pair hws' (Primrec.pair hv₁ hv₂))
    exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hvar <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hand <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hor himp
  refine (Primrec.nat_casesOn hm hzero hstep).of_eq fun p ↦ ?_
  cases h : p.2.length with
  | zero => simp [evalVecStep]
  | succ m => simp [evalVecStep, step]

private def evalVecTable (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ))) :
    ℕ → List (List Bool)
  | 0 => []
  | k + 1 =>
    let hist := evalVecTable ws env k
    hist ++ [evalVecStep ws env hist k]

private def evalVec (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ))) (m : ℕ) : List Bool :=
  (evalVecTable ws env (m + 1))[m]?.getD []

private lemma evalVecTable_length (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ)))
    (k : ℕ) : (evalVecTable ws env k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evalVecTable, ih]

private lemma evalVecTable_getElem?_lt (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ)))
    {m k : ℕ} (hmk : m < k) :
    (evalVecTable ws env k)[m]? = (evalVecTable ws env (m + 1))[m]? := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmk) with hlt | rfl
    · rw [evalVecTable, List.getElem?_append_left (by rw [evalVecTable_length]; exact hlt)]
      exact ih hlt
    · rfl

private lemma evalVec_eq (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ))) (m : ℕ) :
    evalVec ws env m = evalVecStep ws env (evalVecTable ws env m) m := by
  simp only [evalVec, evalVecTable]
  rw [List.getElem?_append_right (by rw [evalVecTable_length]), evalVecTable_length, Nat.sub_self]
  rfl

private lemma evalVecTable_getElem?_eq_some (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ)))
    {k m : ℕ} (hkm : k < m) :
    (evalVecTable ws env m)[k]? = some (evalVec ws env k) := by
  rw [evalVecTable_getElem?_lt ws env hkm]
  simp only [evalVec, evalVecTable]
  rw [List.getElem?_append_right (by rw [evalVecTable_length]), evalVecTable_length, Nat.sub_self]
  rfl

private lemma primrec₂_evalVecTable :
    Primrec₂ (fun (a : List (List ℕ) × List (ℕ × List (List ℕ))) (k : ℕ) ↦
      evalVecTable a.1 a.2 k) := by
  let step : List (List ℕ) × List (ℕ × List (List ℕ)) → ℕ × List (List Bool) → List (List Bool) :=
    fun a nh ↦ nh.2 ++ [evalVecStep a.1 a.2 nh.2 nh.2.length]
  have hstep : Primrec₂ step :=
    Primrec₂.mk <| Primrec.list_append.comp (Primrec.snd.comp .snd)
      (Primrec.list_cons.comp (primrec₂_evalVecStep.comp .fst (Primrec.snd.comp .snd))
        (Primrec.const []))
  refine (Primrec.nat_rec (Primrec.const ([] : List (List Bool))) hstep).of_eq fun a k ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [step] at ih ⊢
    rw [ih, evalVecTable, evalVecTable_length]

private lemma primrec₂_evalVec :
    Primrec₂ (fun (a : List (List ℕ) × List (ℕ × List (List ℕ))) (m : ℕ) ↦ evalVec a.1 a.2 m) :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec₂_evalVecTable.comp .fst (Primrec.succ.comp .snd)) .snd)
    (Primrec.const [])).to₂.of_eq fun _ _ ↦ rfl

private lemma evalVecStep_length (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ)))
    (hist : List (List Bool)) (m : ℕ) : (evalVecStep ws env hist m).length = ws.length := by
  cases m with
  | zero => simp [evalVecStep]
  | succ k =>
    dsimp only [evalVecStep]
    split_ifs <;> simp [evalVarVec, evalBinVec, evalImpVec]

private lemma evalVec_length (ws : List (List ℕ)) (env : List (ℕ × List (List ℕ))) (m : ℕ) :
    (evalVec ws env m).length = ws.length := by
  rw [evalVec_eq]
  exact evalVecStep_length _ _ _ _

private lemma evalVec_getElem_eq_true (n : ℕ) (env : List (ℕ × List (List ℕ))) (φ : IntFormula ℕ)
    (i : ℕ) (hi : i < (medWorlds n).length) :
    (evalVec (medWorlds n) env (encodeIntFormula φ))[i]'(by rw [evalVec_length]; exact hi) =
        true ↔
      IntFormula.Forces (fun p ↦ upSetOfList n ((env.lookup p).getD []))
        (listToFrame n (medWorlds n)[i] (List.getElem_mem hi)) φ := by
  let V : ℕ → UpperSet (MedvedevFrame (n + 1)) := fun p ↦ upSetOfList n ((env.lookup p).getD [])
  induction φ generalizing i with
  | var p =>
    rw [List.getElem_eq_iff, evalVec_eq]
    have hm : encodeIntFormula (.var p) = 4 * p + 1 := rfl
    rw [hm, evalVecStep]
    have hq : (4 * p) / 4 = p := by omega
    have hr : (4 * p) % 4 = 0 := by omega
    rw [ite_eq_left hr, hq, evalVarVec, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq]
    exact (mem_upSetOfList_iff (List.getElem_mem hi)).symm
  | bot =>
    rw [List.getElem_eq_iff, evalVec_eq]
    have hm : encodeIntFormula .bot = 0 := rfl
    rw [hm, evalVecStep, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  | and φ ψ ih₁ ih₂ =>
    rw [List.getElem_eq_iff, evalVec_eq]
    have hm : encodeIntFormula (φ.and ψ) =
        (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) + 1 := rfl
    rw [hm, evalVecStep]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1) % 4 = 1 := by omega
    have hlt1 :
        encodeIntFormula φ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1 + 1 := by
      have := Nat.left_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    have hlt2 :
        encodeIntFormula ψ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 1 + 1 := by
      have := Nat.right_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    rw [ite_eq_right (by omega), ite_eq_left hr, hq, Nat.unpair_pair,
      evalVecTable_getElem?_eq_some _ _ hlt1, evalVecTable_getElem?_eq_some _ _ hlt2,
      Option.getD_some, Option.getD_some, evalBinVec, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.some.injEq]
    have hp₁ : i < (evalVec (medWorlds n) env (encodeIntFormula φ)).length := by
      rw [evalVec_length]; exact hi
    have hp₂ : i < (evalVec (medWorlds n) env (encodeIntFormula ψ)).length := by
      rw [evalVec_length]; exact hi
    rw [List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂, Option.getD_some,
      Option.getD_some, Bool.and_eq_true, IntFormula.forces_and]
    exact and_congr (ih₁ i hi) (ih₂ i hi)
  | or φ ψ ih₁ ih₂ =>
    rw [List.getElem_eq_iff, evalVec_eq]
    have hm : encodeIntFormula (φ.or ψ) =
        (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) + 1 := rfl
    rw [hm, evalVecStep]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2) % 4 = 2 := by omega
    have hlt1 :
        encodeIntFormula φ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2 + 1 := by
      have := Nat.left_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    have hlt2 :
        encodeIntFormula ψ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 2 + 1 := by
      have := Nat.right_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr, hq, Nat.unpair_pair,
      evalVecTable_getElem?_eq_some _ _ hlt1, evalVecTable_getElem?_eq_some _ _ hlt2,
      Option.getD_some, Option.getD_some, evalBinVec, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.some.injEq]
    have hp₁ : i < (evalVec (medWorlds n) env (encodeIntFormula φ)).length := by
      rw [evalVec_length]; exact hi
    have hp₂ : i < (evalVec (medWorlds n) env (encodeIntFormula ψ)).length := by
      rw [evalVec_length]; exact hi
    rw [List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂, Option.getD_some,
      Option.getD_some, Bool.or_eq_true, IntFormula.forces_or]
    exact or_congr (ih₁ i hi) (ih₂ i hi)
  | imp φ ψ ih₁ ih₂ =>
    rw [List.getElem_eq_iff, evalVec_eq]
    have hm : encodeIntFormula (φ.imp ψ) =
        (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) + 1 := rfl
    rw [hm, evalVecStep]
    have hq : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) / 4 =
        Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) := by omega
    have hr : (4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3) % 4 = 3 := by omega
    have hlt1 :
        encodeIntFormula φ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3 + 1 := by
      have := Nat.left_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    have hlt2 :
        encodeIntFormula ψ < 4 * Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ) + 3 + 1 := by
      have := Nat.right_le_pair (encodeIntFormula φ) (encodeIntFormula ψ); omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hq,
      Nat.unpair_pair, evalVecTable_getElem?_eq_some _ _ hlt1,
      evalVecTable_getElem?_eq_some _ _ hlt2, Option.getD_some, Option.getD_some,
      evalImpVec, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq,
      List.getElem?_eq_getElem hi, Option.getD_some, List.all_eq_true, IntFormula.forces_imp]
    constructor
    · intro hall u hle huf
      let j := (medWorlds n).idxOf (frameToList u)
      have hjmem : frameToList u ∈ medWorlds n := frameToList_mem_medWorlds u
      have hj : j < (medWorlds n).length := List.idxOf_lt_length_of_mem hjmem
      have hgetj : (medWorlds n)[j] = frameToList u := List.getElem_idxOf hj
      have hu_eq : listToFrame n (medWorlds n)[j] (List.getElem_mem hj) = u := by
        ext k
        rw [mem_listToFrame_iff, hgetj, mem_frameToList_iff]
        exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨k.2, hk⟩⟩
      have hp₁ : j < (evalVec (medWorlds n) env (encodeIntFormula φ)).length := by
        rw [evalVec_length]; exact hj
      have hp₂ : j < (evalVec (medWorlds n) env (encodeIntFormula ψ)).length := by
        rw [evalVec_length]; exact hj
      have hcond := hall j (List.mem_range.mpr hj)
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂,
        Option.getD_some, Option.getD_some, Option.getD_some, Bool.or_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hcond
      have hle_b : worldLe (medWorlds n)[i] (medWorlds n)[j] = true :=
        (listToFrame_le_iff (List.getElem_mem hi) (List.getElem_mem hj)).mp (hu_eq.symm ▸ hle)
      rcases hcond with (hne | hnf) | hpos
      · exact absurd hle_b (by rw [hne]; exact Bool.false_ne_true)
      · have huf' := (ih₁ j hj).mpr (hu_eq.symm ▸ huf)
        exact absurd huf' (by rw [hnf]; exact Bool.false_ne_true)
      · exact hu_eq ▸ (ih₂ j hj).mp hpos
    · intro himp j hj_mem
      have hj : j < (medWorlds n).length := List.mem_range.mp hj_mem
      have hp₁ : j < (evalVec (medWorlds n) env (encodeIntFormula φ)).length := by
        rw [evalVec_length]; exact hj
      have hp₂ : j < (evalVec (medWorlds n) env (encodeIntFormula ψ)).length := by
        rw [evalVec_length]; exact hj
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂,
        Option.getD_some, Option.getD_some, Option.getD_some, Bool.or_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      by_cases hle : worldLe (medWorlds n)[i] (medWorlds n)[j] = true
      · by_cases hf1 : IntFormula.Forces V (listToFrame n (medWorlds n)[j]
            (List.getElem_mem hj)) φ
        · right
          exact (ih₂ j hj).mpr (himp
            ((listToFrame_le_iff (List.getElem_mem hi) (List.getElem_mem hj)).mpr hle) hf1)
        · left; right
          exact Bool.eq_false_iff.mpr (mt (ih₁ j hj).mp hf1)
      · left; left
        exact Bool.eq_false_iff.mpr hle

/-- Decidable check whether `φ : IntFormula ℕ` has a countermodel on
`MedvedevFrame (n + 1)`. -/
def countermodelsFrameBool (φ : IntFormula ℕ) (n : ℕ) : Bool :=
  let ws := medWorlds n
  let envs := allEnvs φ.varList (allSublists ws)
  envs.any fun env ↦
    (evalVec ws env (encodeIntFormula φ)).any (fun b ↦ !b)

theorem primrec₂_countermodelsFrameBool : Primrec₂ countermodelsFrameBool := by
  refine Primrec₂.mk ?_
  have hws : Primrec (fun p : IntFormula ℕ × ℕ ↦ medWorlds p.2) :=
    primrec_medWorlds.comp .snd
  have hevs : Primrec (fun p : IntFormula ℕ × ℕ ↦
      allEnvs p.1.varList (allSublists (medWorlds p.2))) :=
    primrec₂_allEnvs.comp (primrec_intFormula_varList.comp .fst)
      (primrec_allSublists.comp hws)
  let checkEnv : IntFormula ℕ × ℕ → List (ℕ × List (List ℕ)) → Bool := fun p env ↦
    (evalVec (medWorlds p.2) env (Encodable.encode p.1)).any (fun b ↦ !b)
  have hcheck : Primrec₂ checkEnv :=
    Primrec₂.mk <| primrec_list_any
      (primrec₂_evalVec.comp (Primrec.pair (hws.comp .fst) .snd)
        (Primrec.encode.comp (Primrec.fst.comp .fst)))
      (Primrec₂.mk (Primrec.not.comp .snd))
  exact (primrec_list_any hevs hcheck).of_eq fun ⟨φ, n⟩ ↦ by
    simp [countermodelsFrameBool, checkEnv]

theorem countermodelsFrameBool_eq_true_iff (φ : IntFormula ℕ) (n : ℕ) :
    countermodelsFrameBool φ n = true ↔
      ¬ IntFormula.KripkeValidOn (MedvedevFrame (n + 1)) φ := by
  simp only [countermodelsFrameBool, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨env, _, b, hb, rfl⟩ hvalid
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
    have hhi : i < (medWorlds n).length := by
      simpa [evalVec_length] using hi
    have hf := (evalVec_getElem_eq_true n env φ i hhi).mpr
      (hvalid _ (listToFrame n (medWorlds n)[i] (List.getElem_mem hhi)))
    rw [hget] at hf
    exact Bool.false_ne_true hf
  · intro hnot
    rw [IntFormula.kripkeValidOn_iff] at hnot
    push Not at hnot
    obtain ⟨V, hV⟩ := hnot
    rw [IntFormula.validInKripke_iff] at hV
    push Not at hV
    obtain ⟨s, hs⟩ := hV
    obtain ⟨env, henv, henv_eq⟩ := exists_mem_allEnvs_eq n V φ.varList
    have hcongr : ¬ IntFormula.Forces
        (fun p ↦ upSetOfList n ((env.lookup p).getD [])) s φ := by
      intro hforces
      apply hs
      exact (IntFormula.forces_congr (fun p hp ↦
        henv_eq p (IntFormula.mem_varList_iff.mpr hp))).mp hforces
    let i := (medWorlds n).idxOf (frameToList s)
    have hmem : frameToList s ∈ medWorlds n := frameToList_mem_medWorlds s
    have hi : i < (medWorlds n).length := List.idxOf_lt_length_of_mem hmem
    have hget : (medWorlds n)[i] = frameToList s := List.getElem_idxOf hi
    have hframe : listToFrame n (medWorlds n)[i] (List.getElem_mem hi) = s := by
      ext k
      rw [mem_listToFrame_iff, hget, mem_frameToList_iff]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨k.2, hk⟩⟩
    have hfalse : (evalVec (medWorlds n) env (encodeIntFormula φ))[i]'(by
        rw [evalVec_length]; exact hi) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      exact hcongr (hframe ▸ (evalVec_getElem_eq_true n env φ i hi).mp htrue)
    exact ⟨env, henv, false, hfalse ▸ List.getElem_mem _, rfl⟩

theorem not_mem_mlLogic_iff_exists_countermodelsFrameBool (φ : IntFormula ℕ) :
    φ ∉ mlLogic ↔ ∃ n : ℕ, countermodelsFrameBool φ n = true := by
  rw [mem_mlLogic_iff]
  push Not
  constructor
  · rintro ⟨n, hpos, hnot⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ⟨m, (countermodelsFrameBool_eq_true_iff φ m).mpr hnot⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, Nat.succ_pos m, (countermodelsFrameBool_eq_true_iff φ m).mp hm⟩

/-- The complement of Medvedev logic is in `Σ⁰₁`. -/
theorem isSigma_one_not_mem_mlLogic :
    IsSigma ∅ 1 (fun φ : IntFormula ℕ ↦ φ ∉ mlLogic) :=
  isSigma_one_iff.2 ⟨Function.uncurry countermodelsFrameBool,
    primrec₂_countermodelsFrameBool.computableIn,
    not_mem_mlLogic_iff_exists_countermodelsFrameBool⟩

/-- The complement of Medvedev logic is recursively enumerable. -/
theorem rePred_not_mem_mlLogic : REPred (fun φ : IntFormula ℕ ↦ φ ∉ mlLogic) :=
  isSigma_one_empty_iff_rePred.mp isSigma_one_not_mem_mlLogic

/-- **Upper bound (`prop:upper`)**: Medvedev logic belongs to `Π⁰₁`. -/
theorem isPi_one_mlLogic : IsPi ∅ 1 (· ∈ mlLogic) :=
  isSigma_not_iff.mp isSigma_one_not_mem_mlLogic

/-- Numerical Gödel-coded form of `prop:upper`: `{n | decodeIntFormula n ∈ mlLogic}` is `Π⁰₁`. -/
theorem isPi_one_mlLogic_nat : IsPi ∅ 1 (fun n : ℕ ↦ decodeIntFormula n ∈ mlLogic) :=
  isPi_one_mlLogic.preimage
    (Primrec.of_equiv_symm (e := intFormulaEquivNat)).to_comp.computableIn

end UpperBound

end Papers.arxiv_2609_11576
