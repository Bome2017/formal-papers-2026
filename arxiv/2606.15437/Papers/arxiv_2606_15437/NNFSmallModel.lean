module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15437.Certificates
import Mathlib.Tactic.FinCases

/-! # Structural 2-World Small-Model Theorem for Constant-Free Formulas of `≤ 7` Nodes

This module develops a purely structural Negation-Normal-Form (NNF) small-model proof underlying
Section 6 (`sec:frontier`, `main.tex:489-534`) of `arXiv:2606.15437`, proved unconditionally under
standard Lean axioms with zero brute-force enumeration and over an arbitrary atom type.

## Main definitions

* `Papers.arxiv_2606_15437.NNF`: constant-free modal Negation Normal Form (`lit`, `and`, `or`,
  `box`, `dia`).
* `Papers.arxiv_2606_15437.NNF.ofFormula`: polarity-directed conversion of a constant-free
  `ModalFormula` to `NNF` without increasing node count.

## Main results

* `Papers.arxiv_2606_15437.constantFree_le_seven_k_frontier`: every constant-free modal formula
  of at most 7 nodes over *any* atom type is either `K`-valid or refutable on a 2-world Kripke
  model (strictly generalizing the 2-variable corpus bound of Proposition 3).
-/

public section

namespace Papers.arxiv_2606_15437

universe u v u'

/-! ### Constant-Free Negation Normal Form (NNF) -/

/-- Constant-free modal formulas in Negation Normal Form. -/
inductive NNF (Atom : Type v) : Type v where
  /-- Propositional literal (`pol = true` for `p`, `pol = false` for `¬p`). -/
  | lit (p : Atom) (pol : Bool)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : NNF Atom)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : NNF Atom)
  /-- Necessity `□φ`. -/
  | box (φ : NNF Atom)
  /-- Possibility `◇φ`. -/
  | dia (φ : NNF Atom)

namespace NNF

variable {Atom : Type v}

/-- Node count of an NNF formula (literals have size `1`). -/
@[expose]
def size : NNF Atom → ℕ
  | .lit _ _ => 1
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .box φ => 1 + φ.size
  | .dia φ => 1 + φ.size

theorem size_pos (φ : NNF Atom) : 1 ≤ φ.size := by
  cases φ <;> simp [size] <;> omega

/-- Kripke satisfaction for NNF formulas. -/
@[expose]
def Satisfies {W : Type u} (M : KripkeModel W Atom) (w : W) : NNF Atom → Prop
  | .lit p true => M.val w p
  | .lit p false => ¬M.val w p
  | .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .or φ ψ => Satisfies M w φ ∨ Satisfies M w ψ
  | .box φ => ∀ v, M.rel w v → Satisfies M v φ
  | .dia φ => ∃ v, M.rel w v ∧ Satisfies M v φ

/-- Convert a constant-free `ModalFormula` (with polarity `pos : Bool`) into `NNF`. -/
@[expose]
def ofFormula : (pos : Bool) → (φ : ModalFormula Atom) → φ.isConstantFree = true → NNF Atom
  | _, .top, h => Bool.noConfusion h
  | _, .bot, h => Bool.noConfusion h
  | pos, .atom p, _ => .lit p pos
  | pos, .not φ, h => ofFormula (!pos) φ h
  | true, .and φ ψ, h =>
      .and (ofFormula true φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula true ψ (Bool.and_eq_true_iff.mp h).2)
  | false, .and φ ψ, h =>
      .or (ofFormula false φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula false ψ (Bool.and_eq_true_iff.mp h).2)
  | true, .or φ ψ, h =>
      .or (ofFormula true φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula true ψ (Bool.and_eq_true_iff.mp h).2)
  | false, .or φ ψ, h =>
      .and (ofFormula false φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula false ψ (Bool.and_eq_true_iff.mp h).2)
  | true, .imp φ ψ, h =>
      .or (ofFormula false φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula true ψ (Bool.and_eq_true_iff.mp h).2)
  | false, .imp φ ψ, h =>
      .and (ofFormula true φ (Bool.and_eq_true_iff.mp h).1)
        (ofFormula false ψ (Bool.and_eq_true_iff.mp h).2)
  | true, .box φ, h => .box (ofFormula true φ h)
  | false, .box φ, h => .dia (ofFormula false φ h)
  | true, .dia φ, h => .dia (ofFormula true φ h)
  | false, .dia φ, h => .box (ofFormula false φ h)

/-- NNF conversion never increases node count. -/
theorem size_ofFormula_le (pos : Bool) (φ : ModalFormula Atom) (h : φ.isConstantFree = true) :
    (ofFormula pos φ h).size ≤ φ.nodeCount := by
  induction φ generalizing pos with
  | top | bot => exact Bool.noConfusion h
  | atom p => cases pos <;> simp [ofFormula, size]
  | not φ ih =>
    simp only [ofFormula, ModalFormula.nodeCount_not]
    exact (ih (!pos) h).trans (by omega)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    cases pos <;> simp only [ofFormula, size, ModalFormula.nodeCount_and, ModalFormula.nodeCount_or,
        ModalFormula.nodeCount_imp] <;>
      have := ih₁ true h₁ <;> have := ih₁ false h₁ <;>
      have := ih₂ true h₂ <;> have := ih₂ false h₂ <;> omega
  | box φ ih | dia φ ih =>
    cases pos <;> simp only [ofFormula, size, ModalFormula.nodeCount_box,
        ModalFormula.nodeCount_dia] <;>
      have := ih true h <;> have := ih false h <;> omega

/-- Exact semantic faithfulness of `NNF.ofFormula`. -/
theorem satisfies_ofFormula {W : Type u} (M : KripkeModel W Atom) (pos : Bool)
    (φ : ModalFormula Atom) (h : φ.isConstantFree = true) (w : W) :
    Satisfies M w (ofFormula pos φ h) ↔
      if pos then Papers.arxiv_2606_15437.Satisfies M w φ
      else ¬Papers.arxiv_2606_15437.Satisfies M w φ := by
  induction φ generalizing pos w with
  | top | bot => exact Bool.noConfusion h
  | atom p => cases pos <;> rfl
  | not φ ih =>
    cases pos
    · simp only [ofFormula, Bool.not_false, ih true h w, Bool.false_eq_true, ↓reduceIte,
        satisfies_not, not_not]
    · simp only [ofFormula, Bool.not_true, ih false h w, Bool.false_eq_true, ↓reduceIte,
        satisfies_not]
  | and φ ψ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    cases pos
    · simp only [ofFormula, Satisfies, ih₁ false h₁ w, ih₂ false h₂ w, Bool.false_eq_true,
        ↓reduceIte, satisfies_and]
      exact not_and_or.symm
    · simp only [ofFormula, Satisfies, ih₁ true h₁ w, ih₂ true h₂ w, ↓reduceIte, satisfies_and]
  | or φ ψ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    cases pos
    · simp only [ofFormula, Satisfies, ih₁ false h₁ w, ih₂ false h₂ w, Bool.false_eq_true,
        ↓reduceIte, satisfies_or]
      exact not_or.symm
    · simp only [ofFormula, Satisfies, ih₁ true h₁ w, ih₂ true h₂ w, ↓reduceIte, satisfies_or]
  | imp φ ψ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    cases pos
    · simp only [ofFormula, Satisfies, ih₁ true h₁ w, ih₂ false h₂ w, Bool.false_eq_true,
        ↓reduceIte, satisfies_imp]
      exact Classical.not_imp.symm
    · simp only [ofFormula, Satisfies, ih₁ false h₁ w, ih₂ true h₂ w, Bool.false_eq_true,
        ↓reduceIte, satisfies_imp]
      exact imp_iff_not_or.symm
  | box φ ih =>
    cases pos
    · simp only [ofFormula, Satisfies, ih false h, Bool.false_eq_true, ↓reduceIte, satisfies_box]
      push Not; rfl
    · simp only [ofFormula, Satisfies, ih true h, ↓reduceIte, satisfies_box]
  | dia φ ih =>
    cases pos
    · simp only [ofFormula, Satisfies, ih false h, Bool.false_eq_true, ↓reduceIte, satisfies_dia]
      push Not; rfl
    · simp only [ofFormula, Satisfies, ih true h, ↓reduceIte, satisfies_dia]

/-! ### Budget-Preserving Saturation & Structural Small-Model Lemmas -/

/-- Additive budget weight `∑ (size φ + 1)` of a list of NNF conjuncts:
splitting `φ ∧ ψ` into `[φ, ψ]` preserves `listWeight`, and projecting `φ ∨ ψ` strictly
decreases `listWeight`. -/
private def listWeight (Γ : List (NNF Atom)) : ℕ :=
  (Γ.map fun φ => φ.size + 1).sum

private def litSat {W : Type u} (V : W → Atom → Prop) (w : W) (p : Atom) (b : Bool) : Prop :=
  if b then V w p else ¬V w p

private lemma litSat_iff_satisfies {W : Type u} (M : KripkeModel W Atom) (w : W)
    (p : Atom) (b : Bool) :
    litSat M.val w p b ↔ Satisfies M w (.lit p b) := by
  cases b <;> rfl

/-- A saturated conjunction `(L, B, D)` of literals, boxes, and diamonds. -/
private def SatTriple {W : Type u} (L : List (Atom × Bool)) (B D : List (NNF Atom))
    (M : KripkeModel W Atom) (w : W) : Prop :=
  (∀ lb ∈ L, litSat M.val w lb.1 lb.2) ∧
  (∀ β ∈ B, Satisfies M w (.box β)) ∧
  (∀ δ ∈ D, Satisfies M w (.dia δ))

private def tripleWeight (L : List (Atom × Bool)) (B D : List (NNF Atom)) : ℕ :=
  2 * L.length + (B.map fun β => β.size + 2).sum + (D.map fun δ => δ.size + 2).sum

private lemma listWeight_cons (φ : NNF Atom) (Γ : List (NNF Atom)) :
    listWeight (φ :: Γ) = φ.size + 1 + listWeight Γ := rfl

/-- Saturation lemma: any satisfied list `Γ` of NNF formulas saturates into a triple `(L, B, D)`
of no greater weight, satisfied at `(M, w)`, and implying `Γ` at every world of every model. -/
private theorem exists_saturated {W : Type u} (M : KripkeModel W Atom) (w : W)
    (Γ : List (NNF Atom)) (hSat : ∀ φ ∈ Γ, Satisfies M w φ) :
    ∃ (L : List (Atom × Bool)) (B D : List (NNF Atom)),
      tripleWeight L B D ≤ listWeight Γ ∧
      (Γ ≠ [] → 0 < L.length + B.length + D.length) ∧
      SatTriple L B D M w ∧
      ∀ {W' : Type u'} (M' : KripkeModel W' Atom) (w' : W'),
        SatTriple L B D M' w' → ∀ φ ∈ Γ, Satisfies M' w' φ := by
  suffices hMain : ∀ (k : ℕ) (Γ : List (NNF Atom)), (Γ.map NNF.size).sum ≤ k →
      (∀ φ ∈ Γ, Satisfies M w φ) →
      ∃ (L : List (Atom × Bool)) (B D : List (NNF Atom)),
        tripleWeight L B D ≤ listWeight Γ ∧
        (Γ ≠ [] → 0 < L.length + B.length + D.length) ∧
        SatTriple L B D M w ∧
        ∀ {W' : Type u'} (M' : KripkeModel W' Atom) (w' : W'),
          SatTriple L B D M' w' → ∀ φ ∈ Γ, Satisfies M' w' φ by
    exact hMain _ Γ le_rfl hSat
  intro k
  induction k with
  | zero =>
    intro Γ hSum _
    cases Γ with
    | nil =>
      exact ⟨[], [], [], by simp [tripleWeight, listWeight], fun h => absurd rfl h,
        ⟨by simp, by simp, by simp⟩, fun _ _ _ _ h => nomatch h⟩
    | cons φ _ =>
      have := φ.size_pos
      simp only [List.map_cons, List.sum_cons] at hSum
      omega
  | succ k ih =>
    intro Γ hSum hSat
    cases Γ with
    | nil =>
      exact ⟨[], [], [], by simp [tripleWeight, listWeight], fun h => absurd rfl h,
        ⟨by simp, by simp, by simp⟩, fun _ _ _ _ h => nomatch h⟩
    | cons φ rest =>
      have hφ : Satisfies M w φ := hSat φ List.mem_cons_self
      have hRest : ∀ ψ ∈ rest, Satisfies M w ψ := fun ψ hψ => hSat ψ (List.mem_cons_of_mem φ hψ)
      simp only [List.map_cons, List.sum_cons] at hSum
      cases φ with
      | lit p b =>
        have hSizeRest : (rest.map NNF.size).sum ≤ k := by simp [size] at hSum; omega
        obtain ⟨L, B, D, hW, _, hT, hSnd⟩ := ih rest hSizeRest hRest
        refine ⟨(p, b) :: L, B, D, ?_, fun _ => by simp; omega, ?_, ?_⟩
        · simp only [tripleWeight, List.length_cons, listWeight_cons, size] at hW ⊢; omega
        · exact ⟨fun lb hlb => (List.mem_cons.mp hlb).elim
            (fun heq => heq ▸ (litSat_iff_satisfies M w p b).mpr hφ) (hT.1 lb), hT.2.1, hT.2.2⟩
        · intro W' M' w' hT' ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact (litSat_iff_satisfies M' w' p b).mp (hT'.1 (p, b) List.mem_cons_self)
          · exact hSnd M' w' ⟨fun lb hlb => hT'.1 lb (List.mem_cons_of_mem _ hlb),
              hT'.2.1, hT'.2.2⟩ ψ hψ'
      | box β =>
        have hSizeRest : (rest.map NNF.size).sum ≤ k := by
          have := β.size_pos; simp [size] at hSum; omega
        obtain ⟨L, B, D, hW, _, hT, hSnd⟩ := ih rest hSizeRest hRest
        refine ⟨L, β :: B, D, ?_, fun _ => by simp; omega, ?_, ?_⟩
        · simp only [tripleWeight, List.map_cons, List.sum_cons, listWeight_cons, size] at hW ⊢
          omega
        · exact ⟨hT.1, fun b' hb' => (List.mem_cons.mp hb').elim (fun heq => heq ▸ hφ) (hT.2.1 b'),
            hT.2.2⟩
        · intro W' M' w' hT' ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact hT'.2.1 β List.mem_cons_self
          · exact hSnd M' w' ⟨hT'.1, fun b' hb' => hT'.2.1 b' (List.mem_cons_of_mem _ hb'),
              hT'.2.2⟩ ψ hψ'
      | dia δ =>
        have hSizeRest : (rest.map NNF.size).sum ≤ k := by
          have := δ.size_pos; simp [size] at hSum; omega
        obtain ⟨L, B, D, hW, _, hT, hSnd⟩ := ih rest hSizeRest hRest
        refine ⟨L, B, δ :: D, ?_, fun _ => by simp; omega, ?_, ?_⟩
        · simp only [tripleWeight, List.map_cons, List.sum_cons, listWeight_cons, size] at hW ⊢
          omega
        · exact ⟨hT.1, hT.2.1, fun d' hd' => (List.mem_cons.mp hd').elim
            (fun heq => heq ▸ hφ) (hT.2.2 d')⟩
        · intro W' M' w' hT' ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact hT'.2.2 δ List.mem_cons_self
          · exact hSnd M' w' ⟨hT'.1, hT'.2.1,
              fun d' hd' => hT'.2.2 d' (List.mem_cons_of_mem _ hd')⟩ ψ hψ'
      | and φ₁ φ₂ =>
        have hSize' : ((φ₁ :: φ₂ :: rest).map NNF.size).sum ≤ k := by
          simp only [List.map_cons, List.sum_cons, size] at hSum ⊢; omega
        have hSat' : ∀ ψ ∈ φ₁ :: φ₂ :: rest, Satisfies M w ψ := by
          intro ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ1
          · exact hφ.1
          · rcases List.mem_cons.mp hψ1 with rfl | hψ2
            · exact hφ.2
            · exact hRest ψ hψ2
        obtain ⟨L, B, D, hW, hNE, hT, hSnd⟩ := ih (φ₁ :: φ₂ :: rest) hSize' hSat'
        refine ⟨L, B, D, ?_, fun _ => hNE (List.cons_ne_nil _ _), hT, ?_⟩
        · simp only [listWeight_cons, size] at hW ⊢; omega
        · intro W' M' w' hT' ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact ⟨hSnd M' w' hT' φ₁ List.mem_cons_self,
              hSnd M' w' hT' φ₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · exact hSnd M' w' hT' ψ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hψ'))
      | or φ₁ φ₂ =>
        rcases hφ with h₁ | h₂
        · have hSize' : ((φ₁ :: rest).map NNF.size).sum ≤ k := by
            have := φ₂.size_pos; simp only [List.map_cons, List.sum_cons, size] at hSum ⊢; omega
          have hSat' : ∀ ψ ∈ φ₁ :: rest, Satisfies M w ψ := fun ψ hψ =>
            (List.mem_cons.mp hψ).elim (fun heq => heq ▸ h₁) (hRest ψ)
          obtain ⟨L, B, D, hW, hNE, hT, hSnd⟩ := ih (φ₁ :: rest) hSize' hSat'
          refine ⟨L, B, D, ?_, fun _ => hNE (List.cons_ne_nil _ _), hT, ?_⟩
          · have := φ₂.size_pos; simp only [listWeight_cons, size] at hW ⊢; omega
          · intro W' M' w' hT' ψ hψ
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · exact Or.inl (hSnd M' w' hT' φ₁ List.mem_cons_self)
            · exact hSnd M' w' hT' ψ (List.mem_cons_of_mem _ hψ')
        · have hSize' : ((φ₂ :: rest).map NNF.size).sum ≤ k := by
            have := φ₁.size_pos; simp only [List.map_cons, List.sum_cons, size] at hSum ⊢; omega
          have hSat' : ∀ ψ ∈ φ₂ :: rest, Satisfies M w ψ := fun ψ hψ =>
            (List.mem_cons.mp hψ).elim (fun heq => heq ▸ h₂) (hRest ψ)
          obtain ⟨L, B, D, hW, hNE, hT, hSnd⟩ := ih (φ₂ :: rest) hSize' hSat'
          refine ⟨L, B, D, ?_, fun _ => hNE (List.cons_ne_nil _ _), hT, ?_⟩
          · have := φ₁.size_pos; simp only [listWeight_cons, size] at hW ⊢; omega
          · intro W' M' w' hT' ψ hψ
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · exact Or.inr (hSnd M' w' hT' φ₂ List.mem_cons_self)
            · exact hSnd M' w' hT' ψ (List.mem_cons_of_mem _ hψ')

/-! ### 1-World Self-Loop, Generated Submodel, and In-Degree Boosting Lemmas -/

/-- One-world self-loop model with valuation `V`. -/
private def loopModel (V : Atom → Prop) : FinModel 1 Atom where
  rel _ _ := True
  val _ p := V p

/-- Valuation satisfying a single literal `(p, b)`. -/
private def singleLitVal (p : Atom) (b : Bool) : Atom → Prop :=
  fun a => a = p ∧ b = true

private lemma loopModel_box_iff (V : Atom → Prop) (φ : NNF Atom) :
    Satisfies (loopModel V) 0 (.box φ) ↔ Satisfies (loopModel V) 0 φ := by
  simp [Satisfies, loopModel]

private lemma loopModel_dia_iff (V : Atom → Prop) (φ : NNF Atom) :
    Satisfies (loopModel V) 0 (.dia φ) ↔ Satisfies (loopModel V) 0 φ := by
  simp [Satisfies, loopModel]

/-- Generated-submodel invariance for a 2-world model whose world `1` has no edge to `0`. -/
private lemma twoModel_submodel_right (M : FinModel 2 Atom) (hNoBack : ¬M.rel 1 0)
    (φ : NNF Atom) :
    Satisfies M 1 φ ↔
      Satisfies (⟨⟨fun _ _ => M.rel 1 1⟩, fun _ p => M.val 1 p⟩ : FinModel 1 Atom) 0 φ := by
  induction φ with
  | lit p b => cases b <;> rfl
  | and φ ψ ih₁ ih₂ => simp only [Satisfies, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [Satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [Satisfies]
    constructor
    · intro h v h11
      fin_cases v
      exact ih.mp (h 1 h11)
    · intro h v hv
      fin_cases v
      · exact absurd hv hNoBack
      · exact ih.mpr (h 0 hv)
  | dia φ ih =>
    simp only [Satisfies]
    constructor
    · rintro ⟨v, hv, hφ⟩
      fin_cases v
      · exact absurd hv hNoBack
      · exact ⟨0, hv, ih.mp hφ⟩
    · rintro ⟨v, h11, hφ⟩
      fin_cases v
      exact ⟨1, h11, ih.mpr hφ⟩

/-- Every NNF formula of size `≤ 2` is unconditionally satisfiable on a 1-world self-loop. -/
private lemma size_le_two_loopSat (φ : NNF Atom) (hsz : φ.size ≤ 2) :
    ∃ V : Atom → Prop, Satisfies (loopModel V) 0 φ := by
  cases φ with
  | lit p b =>
    refine ⟨singleLitVal p b, ?_⟩
    cases b <;> simp [Satisfies, loopModel, singleLitVal]
  | and φ₁ φ₂ =>
    have := φ₁.size_pos; have := φ₂.size_pos; simp [size] at hsz; omega
  | or φ₁ φ₂ =>
    have := φ₁.size_pos; have := φ₂.size_pos; simp [size] at hsz; omega
  | box ψ =>
    cases ψ with
    | lit p b =>
      refine ⟨singleLitVal p b, ?_⟩
      rw [loopModel_box_iff]
      cases b <;> simp [Satisfies, loopModel, singleLitVal]
    | and φ₁ φ₂ | or φ₁ φ₂ =>
      have := φ₁.size_pos; have := φ₂.size_pos; simp [size] at hsz; omega
    | box φ₁ | dia φ₁ =>
      have := φ₁.size_pos; simp [size] at hsz; omega
  | dia ψ =>
    cases ψ with
    | lit p b =>
      refine ⟨singleLitVal p b, ?_⟩
      rw [loopModel_dia_iff]
      cases b <;> simp [Satisfies, loopModel, singleLitVal]
    | and φ₁ φ₂ | or φ₁ φ₂ =>
      have := φ₁.size_pos; have := φ₂.size_pos; simp [size] at hsz; omega
    | box φ₁ | dia φ₁ =>
      have := φ₁.size_pos; simp [size] at hsz; omega

/-- Helper: every satisfied list `Γ` with `listWeight Γ ≤ 4` (in particular any single NNF
formula of size `≤ 3`) is satisfiable on a 1-world self-loop. -/
private theorem listWeight_le_four_loopSat {W : Type u} (M : KripkeModel W Atom) (w : W)
    (Γ : List (NNF Atom)) (hW : listWeight Γ ≤ 4) (hSat : ∀ φ ∈ Γ, Satisfies M w φ) :
    ∃ V : Atom → Prop, ∀ φ ∈ Γ, Satisfies (loopModel V) 0 φ := by
  obtain ⟨L, B, D, hTW, _, hT, hSnd⟩ := exists_saturated.{u, v, 0} M w Γ hSat
  have hBnd : tripleWeight L B D ≤ 4 := hTW.trans hW
  cases B with
  | nil =>
    cases D with
    | nil =>
      refine ⟨M.val w, hSnd (loopModel (M.val w)) 0 ⟨?_, by simp, by simp⟩⟩
      intro lb hlb; exact hT.1 lb hlb
    | cons δ D' =>
      have hδ : δ.size ≥ 1 := δ.size_pos
      have hL0 : L = [] := by
        cases L with
        | nil => rfl
        | cons _ _ =>
          simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd; omega
      have hD'0 : D' = [] := by
        cases D' with
        | nil => rfl
        | cons δ₂ _ =>
          have := δ₂.size_pos
          simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
      subst hL0; subst hD'0
      have hδ2 : δ.size ≤ 2 := by simp [tripleWeight] at hBnd; omega
      obtain ⟨V, hV⟩ := size_le_two_loopSat δ hδ2
      refine ⟨V, hSnd (loopModel V) 0 ⟨by simp, by simp, ?_⟩⟩
      intro d hd
      rw [List.mem_singleton.mp hd]
      exact (loopModel_dia_iff V δ).mpr hV
  | cons β B' =>
    have hβ : β.size ≥ 1 := β.size_pos
    have hL0 : L = [] := by
      cases L with
      | nil => rfl
      | cons _ _ =>
        simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd; omega
    have hB'0 : B' = [] := by
      cases B' with
      | nil => rfl
      | cons β₂ _ =>
        have := β₂.size_pos
        simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
    have hD0 : D = [] := by
      cases D with
      | nil => rfl
      | cons δ _ =>
        have := δ.size_pos
        simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
    subst hL0; subst hB'0; subst hD0
    have hβ2 : β.size ≤ 2 := by simp [tripleWeight] at hBnd; omega
    obtain ⟨V, hV⟩ := size_le_two_loopSat β hβ2
    refine ⟨V, hSnd (loopModel V) 0 ⟨by simp, ?_, by simp⟩⟩
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact (loopModel_box_iff V β).mpr hV

/-- Helper: build a 2-world model with custom edges `r00, r01, r10, r11` and valuations `V0, V1`. -/
private def mkTwoModel (r00 r01 r10 r11 : Prop) (V0 V1 : Atom → Prop) : FinModel 2 Atom where
  rel u v :=
    if u = 0 then (if v = 0 then r00 else r01)
    else (if v = 0 then r10 else r11)
  val u p := if u = 0 then V0 p else V1 p

/-- **In-Degree Boosting Lemma**: If a 2-world model has an edge `u → w` with `w ⊨ δ`, then
there is a 2-world model with an edge `u' → w'` and `w' ⊨ ◇δ`. -/
private lemma twoReachSat_dia {δ : NNF Atom}
    (h : ∃ (M : FinModel 2 Atom) (u w : Fin 2), M.rel u w ∧ Satisfies M w δ) :
    ∃ (M' : FinModel 2 Atom) (u' w' : Fin 2), M'.rel u' w' ∧ Satisfies M' w' (.dia δ) := by
  classical
  obtain ⟨M, u, w, huw, hδ⟩ := h
  by_cases heq : u = w
  · subst heq
    exact ⟨M, u, u, huw, ⟨u, huw, hδ⟩⟩
  · by_cases hback : M.rel w u
    · exact ⟨M, w, u, hback, ⟨w, huw, hδ⟩⟩
    · let M' : FinModel 2 Atom :=
        { rel := fun a b => if a = u then (b = u ∨ b = w) else M.rel a b
          val := M.val }
      have hGen : ∀ (ψ : NNF Atom), Satisfies M' w ψ ↔ Satisfies M w ψ := by
        intro ψ
        induction ψ with
        | lit p b => cases b <;> rfl
        | and ψ₁ ψ₂ ih₁ ih₂ => simp only [Satisfies, ih₁, ih₂]
        | or ψ₁ ψ₂ ih₁ ih₂ => simp only [Satisfies, ih₁, ih₂]
        | box ψ ih =>
          have hwu : w ≠ u := Ne.symm heq
          simp only [Satisfies, M', hwu, ↓reduceIte]
          constructor
          · intro hb v hv
            have hvw : v = w := by
              fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all
            subst hvw; exact ih.mp (hb v hv)
          · intro hb v hv
            have hvw : v = w := by
              fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all
            subst hvw; exact ih.mpr (hb v hv)
        | dia ψ ih =>
          have hwu : w ≠ u := Ne.symm heq
          simp only [Satisfies, M', hwu, ↓reduceIte]
          constructor
          · rintro ⟨v, hv, hSat⟩
            have hvw : v = w := by
              fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all
            subst hvw; exact ⟨v, hv, ih.mp hSat⟩
          · rintro ⟨v, hv, hSat⟩
            have hvw : v = w := by
              fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all
            subst hvw; exact ⟨v, hv, ih.mpr hSat⟩
      refine ⟨M', u, u, by simp [M'], ⟨w, by simp [M'], (hGen δ).mpr hδ⟩⟩

/-- Every NNF formula of size `≤ 2` is either a literal, `□(lit)`, or `◇(lit)`. -/
private lemma size_le_two_cases (φ : NNF Atom) (hsz : φ.size ≤ 2) :
    (∃ p b, φ = .lit p b) ∨ (∃ p b, φ = .box (.lit p b)) ∨ (∃ p b, φ = .dia (.lit p b)) := by
  cases φ with
  | lit p b => exact Or.inl ⟨p, b, rfl⟩
  | and a b | or a b => have := a.size_pos; have := b.size_pos; simp [size] at hsz; omega
  | box ψ =>
    cases ψ with
    | lit p b => exact Or.inr (Or.inl ⟨p, b, rfl⟩)
    | and a b | or a b => have := a.size_pos; have := b.size_pos; simp [size] at hsz; omega
    | box a | dia a => have := a.size_pos; simp [size] at hsz; omega
  | dia ψ =>
    cases ψ with
    | lit p b => exact Or.inr (Or.inr ⟨p, b, rfl⟩)
    | and a b | or a b => have := a.size_pos; have := b.size_pos; simp [size] at hsz; omega
    | box a | dia a => have := a.size_pos; simp [size] at hsz; omega

private lemma size_eq_one_cases (φ : NNF Atom) (hsz : φ.size ≤ 1) :
    ∃ p b, φ = .lit p b := by
  cases φ with
  | lit p b => exact ⟨p, b, rfl⟩
  | and a b | or a b => have := a.size_pos; have := b.size_pos; simp [size] at hsz; omega
  | box a | dia a => have := a.size_pos; simp [size] at hsz; omega

/-- Helper: embed a 1-world self-loop model at world `1` of a 2-world model
with `0 → 0, 0 → 1, 1 → 1`. -/
private lemma mkTwoModel_loop_right (V0 V1 : Atom → Prop) (φ : NNF Atom)
    (h : Satisfies (loopModel V1) 0 φ) :
    Satisfies (mkTwoModel True True False True V0 V1) 1 φ := by
  have hSub :=
    twoModel_submodel_right (mkTwoModel True True False True V0 V1) (by simp [mkTwoModel]) φ
  exact hSub.mpr h

/-- Helper: two literals `(p₁, b₁)` and `(p₂, b₂)` either clash (`p₁ = p₂ ∧ b₁ ≠ b₂`) or admit a
joint satisfying valuation. -/
private lemma two_lits_joint_or_clash (p₁ p₂ : Atom) (b₁ b₂ : Bool) :
    (p₁ = p₂ ∧ b₁ ≠ b₂) ∨
      ∃ V : Atom → Prop,
        Satisfies (loopModel V) 0 (.lit p₁ b₁) ∧ Satisfies (loopModel V) 0 (.lit p₂ b₂) := by
  classical
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases hb : b₁ = b₂
    · subst hb
      refine Or.inr ⟨singleLitVal p₁ b₁, ?_, ?_⟩ <;>
        cases b₁ <;> simp [Satisfies, loopModel, singleLitVal]
    · exact Or.inl ⟨rfl, hb⟩
  · refine Or.inr ⟨fun a => (a = p₁ ∧ b₁ = true) ∨ (a = p₂ ∧ b₂ = true), ?_, ?_⟩
    · cases b₁ <;> simp [Satisfies, loopModel, hp]
    · cases b₂ <;> simp [Satisfies, loopModel, Ne.symm hp]

/-- **Cost `≤ 7` In-Degree-1 Small-Model Theorem**:
Every satisfied NNF list `Γ` with `listWeight Γ ≤ 7` (in particular any single NNF formula of
size `≤ 6`) is satisfied at a reachable world `w₂` (`∃ u, rel u w₂`) of a 2-world model. -/
private theorem listWeight_le_seven_twoReachSat :
    ∀ (k : ℕ), k ≤ 7 → ∀ {W : Type u} (M : KripkeModel W Atom) (w : W) (Γ : List (NNF Atom)),
      listWeight Γ ≤ k → (∀ φ ∈ Γ, Satisfies M w φ) →
      ∃ (M₂ : FinModel 2 Atom) (u w₂ : Fin 2), M₂.rel u w₂ ∧ ∀ φ ∈ Γ, Satisfies M₂ w₂ φ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk7 W M w Γ hW hSat
    obtain ⟨L, B, D, hTW, _, hT, hSnd⟩ := exists_saturated.{u, v, 0} M w Γ hSat
    have hBnd : tripleWeight L B D ≤ k := hTW.trans hW
    have hBnd7 : tripleWeight L B D ≤ 7 := hBnd.trans hk7
    cases D with
    | nil =>
      let M₂ := mkTwoModel False True False False (M.val w) (M.val w)
      refine ⟨M₂, 0, 1, by simp [M₂, mkTwoModel], hSnd M₂ 1 ⟨?_, ?_, by simp⟩⟩
      · intro lb hlb; exact hT.1 lb hlb
      · intro β _ v hv
        fin_cases v <;> simp [M₂, mkTwoModel] at hv
    | cons δ₁ Drest =>
      cases Drest with
      | nil =>
        cases B with
        | nil =>
          cases L with
          | nil =>
            obtain ⟨v, _, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
            have hδLt : δ₁.size + 1 < k := by simp [tripleWeight] at hBnd; omega
            have hRec := ih (δ₁.size + 1) hδLt (by omega) M v [δ₁] (by simp [listWeight])
              (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ₁)
            obtain ⟨M₂, u, w₂, huw, hSat₂⟩ := hRec
            obtain ⟨M', u', w', huw', hDia'⟩ :=
              twoReachSat_dia ⟨M₂, u, w₂, huw, hSat₂ δ₁ List.mem_cons_self⟩
            refine ⟨M', u', w', huw', hSnd M' w' ⟨by simp, by simp, ?_⟩⟩
            intro d hd; rw [List.mem_singleton.mp hd]; exact hDia'
          | cons lb L' =>
            obtain ⟨v, _, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
            have hδ3 : δ₁.size ≤ 3 := by
              simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons,
                List.map_nil, List.sum_nil] at hBnd7; omega
            obtain ⟨V₁, hV₁⟩ := listWeight_le_four_loopSat M v [δ₁]
              (by simp [listWeight]; omega) (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ₁)
            let M₂ := mkTwoModel True True False True (M.val w) V₁
            refine ⟨M₂, 0, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨?_, by simp, ?_⟩⟩
            · intro x hx; exact hT.1 x hx
            · intro d hd
              rw [List.mem_singleton.mp hd]
              exact ⟨1, by simp [M₂, mkTwoModel],
                mkTwoModel_loop_right (M.val w) V₁ δ₁ (hV₁ δ₁ List.mem_cons_self)⟩
        | cons β₁ Brest =>
          have hL0 : L = [] := by
            cases L with
            | nil => rfl
            | cons _ _ =>
              have := β₁.size_pos; have := δ₁.size_pos
              simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd7
              omega
          have hBrest0 : Brest = [] := by
            cases Brest with
            | nil => rfl
            | cons β₂ _ =>
              have := β₁.size_pos; have := β₂.size_pos; have := δ₁.size_pos
              simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd7; omega
          subst hL0; subst hBrest0
          have hSum3 : β₁.size + δ₁.size ≤ 3 := by
            simp only [tripleWeight, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at hBnd7; omega
          obtain ⟨v, hwv, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
          have hβ₁ : Satisfies M v β₁ := hT.2.1 β₁ List.mem_cons_self v hwv
          have hB1 : β₁.size ≥ 1 := β₁.size_pos
          have hD1 : δ₁.size ≥ 1 := δ₁.size_pos
          by_cases hβLit : β₁.size ≤ 1
          · obtain ⟨p, b, rfl⟩ := size_eq_one_cases β₁ hβLit
            rcases size_le_two_cases δ₁ (by omega) with
              ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩
            · let M₂ := mkTwoModel True False False False (M.val v) (M.val v)
              refine ⟨M₂, 0, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
              · intro x hx u hu
                rw [List.mem_singleton.mp hx]
                fin_cases u
                · cases b <;> exact hβ₁
                · simp [M₂, mkTwoModel] at hu
              · intro x hx
                rw [List.mem_singleton.mp hx]
                refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                cases c <;> exact hδ₁
            · let M₂ := mkTwoModel True True False False (M.val v) (M.val v)
              refine ⟨M₂, 0, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
              · intro x hx u _
                rw [List.mem_singleton.mp hx]
                fin_cases u <;> (cases b <;> exact hβ₁)
              · intro x hx
                rw [List.mem_singleton.mp hx]
                refine ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩
                fin_cases z <;> simp [M₂, mkTwoModel] at hz
            · let M₂ := mkTwoModel False True True False (singleLitVal q c) (M.val v)
              refine ⟨M₂, 1, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
              · intro x hx u hu
                rw [List.mem_singleton.mp hx]
                fin_cases u
                · simp [M₂, mkTwoModel] at hu
                · cases b <;> exact hβ₁
              · intro x hx
                rw [List.mem_singleton.mp hx]
                refine ⟨1, by simp [M₂, mkTwoModel], 0, by simp [M₂, mkTwoModel], ?_⟩
                cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          · obtain ⟨p, b, rfl⟩ := size_eq_one_cases δ₁ (by omega)
            rcases size_le_two_cases β₁ (by omega) with
              ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩
            · simp [size] at hβLit
            · let M₂ := mkTwoModel False True True False (singleLitVal q c) (M.val v)
              refine ⟨M₂, 1, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
              · intro x hx u hu
                rw [List.mem_singleton.mp hx]
                fin_cases u
                · simp [M₂, mkTwoModel] at hu
                · intro z hz
                  fin_cases z
                  · cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
                  · simp [M₂, mkTwoModel] at hz
              · intro x hx
                rw [List.mem_singleton.mp hx]
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b <;> exact hδ₁
            · let M₂ := mkTwoModel False True True False (singleLitVal q c) (M.val v)
              refine ⟨M₂, 1, 0, by simp [M₂, mkTwoModel], hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
              · intro x hx u hu
                rw [List.mem_singleton.mp hx]
                fin_cases u
                · simp [M₂, mkTwoModel] at hu
                · refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                  cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
              · intro x hx
                rw [List.mem_singleton.mp hx]
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b <;> exact hδ₁
      | cons δ₂ Drest2 =>
        have hL0 : L = [] := by
          cases L with
          | nil => rfl
          | cons _ _ =>
            have := δ₁.size_pos; have := δ₂.size_pos
            simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd7
            omega
        have hB0 : B = [] := by
          cases B with
          | nil => rfl
          | cons β _ =>
            have := β.size_pos; have := δ₁.size_pos; have := δ₂.size_pos
            simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd7; omega
        have hD2 : Drest2 = [] := by
          cases Drest2 with
          | nil => rfl
          | cons δ₃ _ =>
            have := δ₁.size_pos; have := δ₂.size_pos; have := δ₃.size_pos
            simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd7; omega
        subst hL0; subst hB0; subst hD2
        have hSum3 : δ₁.size + δ₂.size ≤ 3 := by
          simp only [tripleWeight, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hBnd7; omega
        have hPair : ∀ (a b : NNF Atom), a.size ≤ 1 → b.size ≤ 2 →
            ∃ (M₂ : FinModel 2 Atom), M₂.rel 0 0 ∧ Satisfies M₂ 0 (.dia a) ∧
              Satisfies M₂ 0 (.dia b) := by
          intro a b ha hb
          obtain ⟨p, bp, rfl⟩ := size_eq_one_cases a ha
          rcases size_le_two_cases b hb with ⟨q, bq, rfl⟩ | ⟨q, bq, rfl⟩ | ⟨q, bq, rfl⟩
          · let M₂ := mkTwoModel True True False False (singleLitVal p bp) (singleLitVal q bq)
            refine ⟨M₂, by simp [M₂, mkTwoModel], ⟨0, by simp [M₂, mkTwoModel], ?_⟩,
              ⟨1, by simp [M₂, mkTwoModel], ?_⟩⟩
            · cases bp <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
            · cases bq <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          · let M₂ := mkTwoModel True True False False (singleLitVal p bp) (singleLitVal q bq)
            refine ⟨M₂, by simp [M₂, mkTwoModel], ⟨0, by simp [M₂, mkTwoModel], ?_⟩,
              ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩⟩
            · cases bp <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
            · fin_cases z <;> simp [M₂, mkTwoModel] at hz
          · let M₂ := mkTwoModel True True False True (singleLitVal p bp) (singleLitVal q bq)
            refine ⟨M₂, by simp [M₂, mkTwoModel], ⟨0, by simp [M₂, mkTwoModel], ?_⟩,
              ⟨1, by simp [M₂, mkTwoModel], 1, by simp [M₂, mkTwoModel], ?_⟩⟩
            · cases bp <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
            · cases bq <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
        have h1 : δ₁.size ≥ 1 := δ₁.size_pos
        have h2 : δ₂.size ≥ 1 := δ₂.size_pos
        by_cases hδ1 : δ₁.size ≤ 1
        · obtain ⟨M₂, h00, hd1, hd2⟩ := hPair δ₁ δ₂ hδ1 (by omega)
          refine ⟨M₂, 0, 0, h00, hSnd M₂ 0 ⟨by simp, by simp, ?_⟩⟩
          intro d hd
          rcases List.mem_cons.mp hd with hEq | hd'
          · rw [hEq]; exact hd1
          · rw [List.mem_singleton.mp hd']; exact hd2
        · obtain ⟨M₂, h00, hd2, hd1⟩ := hPair δ₂ δ₁ (by omega) (by omega)
          refine ⟨M₂, 0, 0, h00, hSnd M₂ 0 ⟨by simp, by simp, ?_⟩⟩
          intro d hd
          rcases List.mem_cons.mp hd with hEq | hd'
          · rw [hEq]; exact hd1
          · rw [List.mem_singleton.mp hd']; exact hd2

/-- **Cost `≤ 8` 2-World Small-Model Theorem**:
Every satisfied NNF list `Γ` with `listWeight Γ ≤ 8` (in particular any single NNF formula of
size `≤ 7`) is satisfied on a 2-world Kripke model. -/
private theorem listWeight_le_eight_twoSat {W : Type u} (M : KripkeModel W Atom) (w : W)
    (Γ : List (NNF Atom)) (hW : listWeight Γ ≤ 8) (hSat : ∀ φ ∈ Γ, Satisfies M w φ) :
    ∃ (M₂ : FinModel 2 Atom) (w₂ : Fin 2), ∀ φ ∈ Γ, Satisfies M₂ w₂ φ := by
  obtain ⟨L, B, D, hTW, _, hT, hSnd⟩ := exists_saturated.{u, v, 0} M w Γ hSat
  have hBnd : tripleWeight L B D ≤ 8 := hTW.trans hW
  cases D with
  | nil =>
    let M₂ := mkTwoModel False False False False (M.val w) (M.val w)
    refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun lb hlb => hT.1 lb hlb, ?_, by simp⟩⟩
    intro β _ v hv; fin_cases v <;> simp [M₂, mkTwoModel] at hv
  | cons δ₁ Drest =>
    cases Drest with
    | nil =>
      cases B with
      | nil =>
        obtain ⟨v, _, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
        cases L with
        | nil =>
          have hδ6 : δ₁.size ≤ 6 := by simp [tripleWeight] at hBnd; omega
          obtain ⟨M₂, u, w₂, huw, hSat₂⟩ :=
            listWeight_le_seven_twoReachSat 7 le_rfl M v [δ₁] (by simp [listWeight]; omega)
              (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ₁)
          refine ⟨M₂, u, hSnd M₂ u ⟨by simp, by simp, ?_⟩⟩
          intro d hd; rw [List.mem_singleton.mp hd]
          exact ⟨w₂, huw, hSat₂ δ₁ List.mem_cons_self⟩
        | cons lb₀ Lrest =>
          cases Lrest with
          | nil =>
            have hδ4 : δ₁.size ≤ 4 := by
              simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil] at hBnd; omega
            obtain ⟨L', B', D', hTW', _, hT', hSnd'⟩ :=
              exists_saturated.{u, v, 0} M v [δ₁] (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ₁)
            have hBnd' : tripleWeight L' B' D' ≤ 5 :=
              hTW'.trans (by simp [listWeight]; omega)
            cases D' with
            | nil =>
              let M₂ := mkTwoModel False True False False (M.val w) (M.val v)
              refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, by simp, ?_⟩⟩
              intro d hd; rw [List.mem_singleton.mp hd]
              refine ⟨1, by simp [M₂, mkTwoModel], hSnd' M₂ 1 ⟨?_, ?_, by simp⟩ δ₁
                List.mem_cons_self⟩
              · intro x hx; exact hT'.1 x hx
              · intro β _ z hz; fin_cases z <;> simp [M₂, mkTwoModel] at hz
            | cons δ' D'rest =>
              have hB'0 : B' = [] := by
                cases B' with
                | nil => rfl
                | cons β _ =>
                  have := β.size_pos; have := δ'.size_pos
                  simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd'; omega
              have hD'r : D'rest = [] := by
                cases D'rest with
                | nil => rfl
                | cons δ'' _ =>
                  have := δ'.size_pos; have := δ''.size_pos
                  simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd'; omega
              subst hB'0; subst hD'r
              cases L' with
              | nil =>
                obtain ⟨z, _, hδ'⟩ := hT'.2.2 δ' List.mem_cons_self
                have hδ'3 : δ'.size ≤ 3 := by simp [tripleWeight] at hBnd'; omega
                obtain ⟨V₁, hV₁⟩ := listWeight_le_four_loopSat M z [δ']
                  (by simp [listWeight]; omega) (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ')
                let M₂ := mkTwoModel False True False True (M.val w) V₁
                refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, by simp, ?_⟩⟩
                intro d hd; rw [List.mem_singleton.mp hd]
                refine ⟨1, by simp [M₂, mkTwoModel], hSnd' M₂ 1 ⟨by simp, by simp, ?_⟩ δ₁
                  List.mem_cons_self⟩
                intro d' hd'; rw [List.mem_singleton.mp hd']
                have h1 : Satisfies M₂ 1 δ' :=
                  (twoModel_submodel_right M₂ (by simp [M₂, mkTwoModel]) δ').mpr
                    (hV₁ δ' List.mem_cons_self)
                exact ⟨1, by simp [M₂, mkTwoModel], h1⟩
              | cons lb₁ L'rest =>
                have hL'r : L'rest = [] := by
                  cases L'rest with
                  | nil => rfl
                  | cons _ _ =>
                    have := δ'.size_pos
                    simp only [tripleWeight, List.length_cons, List.map_cons,
                      List.sum_cons] at hBnd'; omega
                subst hL'r
                have hδ'1 : δ'.size ≤ 1 := by
                  simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hBnd'; omega
                obtain ⟨p₂, b₂, rfl⟩ := size_eq_one_cases δ' hδ'1
                rcases lb₀ with ⟨p₀, b₀⟩
                rcases lb₁ with ⟨p₁, b₁⟩
                rcases two_lits_joint_or_clash p₀ p₁ b₀ b₁ with ⟨rfl, hne01⟩ | ⟨V₀, hV₀0, hV₀1⟩
                · rcases two_lits_joint_or_clash p₀ p₂ b₁ b₂ with ⟨rfl, hne12⟩ | ⟨V₁, hV₁1, hV₁2⟩
                  · have hb20 : b₂ = b₀ := by cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all
                    subst hb20
                    let M₂ := mkTwoModel False True True False (M.val w) (M.val v)
                    refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, by simp, ?_⟩⟩
                    intro d hd; rw [List.mem_singleton.mp hd]
                    refine ⟨1, by simp [M₂, mkTwoModel], hSnd' M₂ 1 ⟨?_, by simp, ?_⟩ δ₁
                      List.mem_cons_self⟩
                    · intro x hx; exact hT'.1 x hx
                    · intro d' hd'; rw [List.mem_singleton.mp hd']
                      refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                      exact (litSat_iff_satisfies M₂ 0 p₀ b₂).mp (hT.1 (p₀, b₂) List.mem_cons_self)
                  · let M₂ := mkTwoModel False True False True (M.val w) V₁
                    refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, by simp, ?_⟩⟩
                    intro d hd; rw [List.mem_singleton.mp hd]
                    refine ⟨1, by simp [M₂, mkTwoModel], hSnd' M₂ 1 ⟨?_, by simp, ?_⟩ δ₁
                      List.mem_cons_self⟩
                    · intro x hx; rw [List.mem_singleton.mp hx]
                      exact (litSat_iff_satisfies M₂ 1 p₀ b₁).mpr (by cases b₁ <;> exact hV₁1)
                    · intro d' hd'; rw [List.mem_singleton.mp hd']
                      refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                      cases b₂ <;> exact hV₁2
                · let M₂ := mkTwoModel True True False False V₀ (singleLitVal p₂ b₂)
                  refine ⟨M₂, 0, hSnd M₂ 0 ⟨?_, by simp, ?_⟩⟩
                  · intro x hx; rw [List.mem_singleton.mp hx]
                    exact (litSat_iff_satisfies M₂ 0 p₀ b₀).mpr (by cases b₀ <;> exact hV₀0)
                  · intro d hd; rw [List.mem_singleton.mp hd]
                    refine ⟨0, by simp [M₂, mkTwoModel], hSnd' M₂ 0 ⟨?_, by simp, ?_⟩ δ₁
                      List.mem_cons_self⟩
                    · intro x hx; rw [List.mem_singleton.mp hx]
                      exact (litSat_iff_satisfies M₂ 0 p₁ b₁).mpr (by cases b₁ <;> exact hV₀1)
                    · intro d' hd'; rw [List.mem_singleton.mp hd']
                      refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                      cases b₂ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          | cons lb₁ Lrest2 =>
            have hδ2 : δ₁.size ≤ 2 := by
              simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd
              omega
            obtain ⟨V₁, hV₁⟩ := size_le_two_loopSat δ₁ hδ2
            let M₂ := mkTwoModel False True False True (M.val w) V₁
            refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, by simp, ?_⟩⟩
            intro d hd; rw [List.mem_singleton.mp hd]
            exact ⟨1, by simp [M₂, mkTwoModel],
              (twoModel_submodel_right M₂ (by simp [M₂, mkTwoModel]) δ₁).mpr hV₁⟩
      | cons β₁ Brest =>
        have hBrest0 : Brest = [] := by
          cases Brest with
          | nil => rfl
          | cons β₂ _ =>
            have := β₁.size_pos; have := β₂.size_pos; have := δ₁.size_pos
            simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
        subst hBrest0
        obtain ⟨v, hwv, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
        have hβ₁ : Satisfies M v β₁ := hT.2.1 β₁ List.mem_cons_self v hwv
        cases L with
        | cons lb Lrest =>
          have hLrest0 : Lrest = [] := by
            cases Lrest with
            | nil => rfl
            | cons _ _ =>
              have := β₁.size_pos; have := δ₁.size_pos
              simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd
              omega
          subst hLrest0
          have hβ1 : β₁.size ≤ 1 := by
            have := δ₁.size_pos
            simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil] at hBnd; omega
          have hδ1 : δ₁.size ≤ 1 := by
            have := β₁.size_pos
            simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil] at hBnd; omega
          obtain ⟨p₁, b₁, rfl⟩ := size_eq_one_cases β₁ hβ1
          obtain ⟨p₂, b₂, rfl⟩ := size_eq_one_cases δ₁ hδ1
          let M₂ := mkTwoModel False True False False (M.val w) (M.val v)
          refine ⟨M₂, 0, hSnd M₂ 0 ⟨fun x hx => hT.1 x hx, ?_, ?_⟩⟩
          · intro x hx u hu
            rw [List.mem_singleton.mp hx]
            fin_cases u
            · simp [M₂, mkTwoModel] at hu
            · cases b₁ <;> exact hβ₁
          · intro x hx
            rw [List.mem_singleton.mp hx]
            refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
            cases b₂ <;> exact hδ₁
        | nil =>
          have hSum4 : β₁.size + δ₁.size ≤ 4 := by
            simp only [tripleWeight, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at hBnd; omega
          obtain ⟨L₁, B₁, D₁, hW₁, hNE₁, hT₁, hSnd₁⟩ :=
            exists_saturated.{u, v, 0} M v [β₁] (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hβ₁)
          obtain ⟨L₂, B₂, D₂, hW₂, hNE₂, hT₂, hSnd₂⟩ :=
            exists_saturated.{u, v, 0} M v [δ₁] (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hδ₁)
          have hNE₁' : 0 < L₁.length + B₁.length + D₁.length := hNE₁ (List.cons_ne_nil _ _)
          have hNE₂' : 0 < L₂.length + B₂.length + D₂.length := hNE₂ (List.cons_ne_nil _ _)
          set Lc := L₁ ++ L₂
          set Bc := B₁ ++ B₂
          set Dc := D₁ ++ D₂
          have hTWc : tripleWeight Lc Bc Dc ≤ 6 := by
            have h1 : tripleWeight L₁ B₁ D₁ ≤ β₁.size + 1 := by
              simpa [listWeight] using hW₁
            have h2 : tripleWeight L₂ B₂ D₂ ≤ δ₁.size + 1 := by
              simpa [listWeight] using hW₂
            simp only [Lc, Bc, Dc, tripleWeight, List.length_append, List.map_append,
              List.sum_append] at h1 h2 ⊢
            omega
          have hTc : SatTriple Lc Bc Dc M v :=
            ⟨fun lb hlb => (List.mem_append.mp hlb).elim (hT₁.1 lb) (hT₂.1 lb),
             fun b hb => (List.mem_append.mp hb).elim (hT₁.2.1 b) (hT₂.2.1 b),
             fun d hd => (List.mem_append.mp hd).elim (hT₁.2.2 d) (hT₂.2.2 d)⟩
          have hFromRight : ∀ (M₂ : FinModel 2 Atom),
              M₂.rel 0 1 → ¬M₂.rel 0 0 → SatTriple Lc Bc Dc M₂ 1 →
              ∃ (M' : FinModel 2 Atom) (w' : Fin 2), ∀ φ ∈ Γ, Satisfies M' w' φ := by
            intro M₂ h01 h00 hT1
            have hT1_1 : SatTriple L₁ B₁ D₁ M₂ 1 :=
              ⟨fun x hx => hT1.1 x (List.mem_append_left _ hx),
               fun x hx => hT1.2.1 x (List.mem_append_left _ hx),
               fun x hx => hT1.2.2 x (List.mem_append_left _ hx)⟩
            have hT1_2 : SatTriple L₂ B₂ D₂ M₂ 1 :=
              ⟨fun x hx => hT1.1 x (List.mem_append_right _ hx),
               fun x hx => hT1.2.1 x (List.mem_append_right _ hx),
               fun x hx => hT1.2.2 x (List.mem_append_right _ hx)⟩
            refine ⟨M₂, 0, hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
            · intro b hb u hu
              rw [List.mem_singleton.mp hb]
              fin_cases u
              · exact absurd hu h00
              · exact hSnd₁ M₂ 1 hT1_1 β₁ List.mem_cons_self
            · intro d hd
              rw [List.mem_singleton.mp hd]
              exact ⟨1, h01, hSnd₂ M₂ 1 hT1_2 δ₁ List.mem_cons_self⟩
          cases hDc : Dc with
          | nil =>
            let M₂ := mkTwoModel False True False False (M.val v) (M.val v)
            refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel]) ⟨?_, ?_, ?_⟩
            · intro x hx; exact hTc.1 x hx
            · intro β _ z hz; fin_cases z <;> simp [M₂, mkTwoModel] at hz
            · simp [hDc]
          | cons d₁ Dcr =>
            cases Dcr with
            | cons d₂ Dcr2 =>
              have hLc0 : Lc = [] := by
                cases hLc : Lc with
                | nil => rfl
                | cons _ _ =>
                  have := d₁.size_pos; have := d₂.size_pos
                  simp only [tripleWeight, hDc, hLc, List.length_cons, List.map_cons,
                    List.sum_cons] at hTWc; omega
              have hBc0 : Bc = [] := by
                cases hBc : Bc with
                | nil => rfl
                | cons b _ =>
                  have := b.size_pos; have := d₁.size_pos; have := d₂.size_pos
                  simp only [tripleWeight, hDc, hBc, List.map_cons, List.sum_cons] at hTWc; omega
              have hDcr2 : Dcr2 = [] := by
                cases Dcr2 with
                | nil => rfl
                | cons d₃ _ =>
                  have := d₁.size_pos; have := d₂.size_pos; have := d₃.size_pos
                  simp only [tripleWeight, hDc, List.map_cons, List.sum_cons] at hTWc; omega
              have hd1 : d₁.size ≤ 1 := by
                have := d₂.size_pos
                simp only [tripleWeight, hDc, hLc0, hBc0, hDcr2, List.length_nil, List.map_cons,
                  List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
              have hd2 : d₂.size ≤ 1 := by
                have := d₁.size_pos
                simp only [tripleWeight, hDc, hLc0, hBc0, hDcr2, List.length_nil, List.map_cons,
                  List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
              obtain ⟨p₁, b₁, rfl⟩ := size_eq_one_cases d₁ hd1
              obtain ⟨p₂, b₂, rfl⟩ := size_eq_one_cases d₂ hd2
              let M₂ := mkTwoModel False True True True (singleLitVal p₁ b₁) (singleLitVal p₂ b₂)
              refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                ⟨by simp [hLc0], by simp [hBc0], ?_⟩
              intro d hd
              rw [hDc, hDcr2] at hd
              rcases List.mem_cons.mp hd with hEq | hd'
              · rw [hEq]
                refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                cases b₁ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
              · rw [List.mem_singleton.mp hd']
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b₂ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
            | nil =>
              cases hBc : Bc with
              | cons b₁ Bcr =>
                have hLc0 : Lc = [] := by
                  cases hLc : Lc with
                  | nil => rfl
                  | cons _ _ =>
                    have := b₁.size_pos; have := d₁.size_pos
                    simp only [tripleWeight, hDc, hBc, hLc, List.length_cons, List.map_cons,
                      List.sum_cons] at hTWc; omega
                have hBcr0 : Bcr = [] := by
                  cases Bcr with
                  | nil => rfl
                  | cons b₂ _ =>
                    have := b₁.size_pos; have := b₂.size_pos; have := d₁.size_pos
                    simp only [tripleWeight, hDc, hBc, List.map_cons, List.sum_cons] at hTWc; omega
                have hb1 : b₁.size ≤ 1 := by
                  have := d₁.size_pos
                  simp only [tripleWeight, hDc, hBc, hLc0, hBcr0, List.length_nil, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
                have hd1 : d₁.size ≤ 1 := by
                  have := b₁.size_pos
                  simp only [tripleWeight, hDc, hBc, hLc0, hBcr0, List.length_nil, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
                obtain ⟨p₁, pol₁, rfl⟩ := size_eq_one_cases b₁ hb1
                obtain ⟨p₂, pol₂, rfl⟩ := size_eq_one_cases d₁ hd1
                obtain ⟨z, hvz, hz2⟩ := hTc.2.2 (.lit p₂ pol₂) (by simp [hDc])
                have hz1 : Satisfies M z (.lit p₁ pol₁) :=
                  hTc.2.1 (.lit p₁ pol₁) (by simp [hBc]) z hvz
                let M₂ := mkTwoModel False True False True (M.val z) (M.val z)
                refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                  ⟨by simp [hLc0], ?_, ?_⟩
                · intro b hb u hu
                  rw [hBc, hBcr0] at hb
                  rw [List.mem_singleton.mp hb]
                  fin_cases u
                  · simp [M₂, mkTwoModel] at hu
                  · cases pol₁ <;> exact hz1
                · intro d hd
                  rw [hDc] at hd
                  rw [List.mem_singleton.mp hd]
                  refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                  cases pol₂ <;> exact hz2
              | nil =>
                have hLcLen : 1 ≤ Lc.length := by
                  have h1 : Lc.length + Bc.length + Dc.length =
                      (L₁.length + B₁.length + D₁.length) +
                      (L₂.length + B₂.length + D₂.length) := by
                    simp [Lc, Bc, Dc]; omega
                  rw [hBc, hDc] at h1
                  simp only [List.length_nil, List.length_cons] at h1
                  omega
                cases hLc : Lc with
                | nil => simp [hLc] at hLcLen
                | cons lb Lcr =>
                  cases Lcr with
                  | cons lb2 Lcr2 =>
                    have hd1 : d₁.size ≤ 1 := by
                      simp only [tripleWeight, hDc, hBc, hLc, List.length_cons, List.map_cons,
                        List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
                    obtain ⟨q, c, rfl⟩ := size_eq_one_cases d₁ hd1
                    let M₂ := mkTwoModel False True True False (singleLitVal q c) (M.val v)
                    refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                      ⟨fun x hx => hTc.1 x hx, by simp [hBc], ?_⟩
                    intro d hd
                    rw [hDc] at hd; rw [List.mem_singleton.mp hd]
                    refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                    cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
                  | nil =>
                    rcases lb with ⟨p, b⟩
                    have hd2 : d₁.size ≤ 2 := by
                      simp only [tripleWeight, hDc, hBc, hLc, List.length_cons, List.length_nil,
                        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hTWc; omega
                    rcases size_le_two_cases d₁ hd2 with
                      ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩ | ⟨q, c, rfl⟩
                    · let M₂ := mkTwoModel False True True False (singleLitVal q c) (M.val v)
                      refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                        ⟨fun x hx => hTc.1 x hx, by simp [hBc], ?_⟩
                      intro d hd
                      rw [hDc] at hd; rw [List.mem_singleton.mp hd]
                      refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                      cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
                    · rcases two_lits_joint_or_clash p q b c with ⟨rfl, hne⟩ | ⟨V₁, hVp, hVq⟩
                      · have hB10 : B₁ = [] := (List.append_eq_nil_iff.mp hBc).1
                        have hB20 : B₂ = [] := (List.append_eq_nil_iff.mp hBc).2
                        rcases List.append_eq_singleton_iff.mp hLc with ⟨hL1, hL2⟩ | ⟨hL1, hL2⟩
                        · -- `L₁ = []`, `L₂ = [(p, b)]`, so `D₁ = [□(lit p c)]`, `D₂ = []`!
                          have hD1 : D₁ = [.box (.lit p c)] := by
                            rcases List.append_eq_singleton_iff.mp hDc with ⟨hD10, _⟩ | ⟨hD1, _⟩
                            · rw [hL1, hB10, hD10] at hNE₁'; simp at hNE₁'
                            · exact hD1
                          have hD20 : D₂ = [] := by
                            rcases List.append_eq_singleton_iff.mp hDc with ⟨hD10, _⟩ | ⟨_, hD20⟩
                            · rw [hL1, hB10, hD10] at hNE₁'; simp at hNE₁'
                            · exact hD20
                          let M₂ := mkTwoModel True True False True (singleLitVal p b)
                            (singleLitVal p c)
                          refine ⟨M₂, 0, hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
                          · intro x hx u _
                            rw [List.mem_singleton.mp hx]
                            refine hSnd₁ M₂ u ⟨by simp [hL1], by simp [hB10], ?_⟩ β₁
                              List.mem_cons_self
                            intro d hd; rw [hD1] at hd; rw [List.mem_singleton.mp hd]
                            refine ⟨1, ?_, fun z hz => ?_⟩
                            · fin_cases u <;> simp [M₂, mkTwoModel]
                            · fin_cases z
                              · simp [M₂, mkTwoModel] at hz
                              · cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
                          · intro x hx
                            rw [List.mem_singleton.mp hx]
                            refine ⟨0, by simp [M₂, mkTwoModel],
                              hSnd₂ M₂ 0 ⟨?_, by simp [hB20], by simp [hD20]⟩ δ₁
                                List.mem_cons_self⟩
                            intro lb hlb; rw [hL2] at hlb; rw [List.mem_singleton.mp hlb]
                            cases b <;> simp [litSat, M₂, mkTwoModel, singleLitVal]
                        · -- `L₁ = [(p, b)]`, `L₂ = []`, so `D₁ = []`, `D₂ = [□(lit p c)]`!
                          have hD10 : D₁ = [] := by
                            rcases List.append_eq_singleton_iff.mp hDc with ⟨hD10, _⟩ | ⟨_, hD20⟩
                            · exact hD10
                            · rw [hL2, hB20, hD20] at hNE₂'; simp at hNE₂'
                          have hD2 : D₂ = [.box (.lit p c)] := by
                            rcases List.append_eq_singleton_iff.mp hDc with ⟨_, hD2⟩ | ⟨_, hD20⟩
                            · exact hD2
                            · rw [hL2, hB20, hD20] at hNE₂'; simp at hNE₂'
                          let M₂ := mkTwoModel True True False False (singleLitVal p b)
                            (singleLitVal p b)
                          refine ⟨M₂, 0, hSnd M₂ 0 ⟨by simp, ?_, ?_⟩⟩
                          · intro x hx u _
                            rw [List.mem_singleton.mp hx]
                            refine hSnd₁ M₂ u ⟨?_, by simp [hB10], by simp [hD10]⟩ β₁
                              List.mem_cons_self
                            intro lb hlb; rw [hL1] at hlb; rw [List.mem_singleton.mp hlb]
                            fin_cases u <;>
                              (cases b <;> simp [litSat, M₂, mkTwoModel, singleLitVal])
                          · intro x hx
                            rw [List.mem_singleton.mp hx]
                            refine ⟨0, by simp [M₂, mkTwoModel],
                              hSnd₂ M₂ 0 ⟨by simp [hL2], by simp [hB20], ?_⟩ δ₁
                                List.mem_cons_self⟩
                            intro d hd; rw [hD2] at hd; rw [List.mem_singleton.mp hd]
                            refine ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩
                            fin_cases z <;> simp [M₂, mkTwoModel] at hz
                      · let M₂ := mkTwoModel False True False True V₁ V₁
                        refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                          ⟨?_, by simp [hBc], ?_⟩
                        · intro lb hlb; rw [hLc] at hlb; rw [List.mem_singleton.mp hlb]
                          exact (litSat_iff_satisfies M₂ 1 p b).mpr (by cases b <;> exact hVp)
                        · intro d hd; rw [hDc] at hd; rw [List.mem_singleton.mp hd]
                          refine ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩
                          fin_cases z
                          · simp [M₂, mkTwoModel] at hz
                          · cases c <;> exact hVq
                    · let M₂ := mkTwoModel False True True True (singleLitVal q c) (M.val v)
                      refine hFromRight M₂ (by simp [M₂, mkTwoModel]) (by simp [M₂, mkTwoModel])
                        ⟨fun x hx => hTc.1 x hx, by simp [hBc], ?_⟩
                      intro d hd; rw [hDc] at hd; rw [List.mem_singleton.mp hd]
                      refine ⟨1, by simp [M₂, mkTwoModel], 0, by simp [M₂, mkTwoModel], ?_⟩
                      cases c <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
    | cons δ₂ Drest2 =>
      have hB0 : B = [] := by
        cases B with
        | nil => rfl
        | cons β _ =>
          have := β.size_pos; have := δ₁.size_pos; have := δ₂.size_pos
          simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
      have hD2 : Drest2 = [] := by
        cases Drest2 with
        | nil => rfl
        | cons δ₃ _ =>
          have := δ₁.size_pos; have := δ₂.size_pos; have := δ₃.size_pos
          simp only [tripleWeight, List.map_cons, List.sum_cons] at hBnd; omega
      subst hB0; subst hD2
      cases L with
      | cons lb₀ Lrest =>
        have hLr0 : Lrest = [] := by
          cases Lrest with
          | nil => rfl
          | cons _ _ =>
            have := δ₁.size_pos; have := δ₂.size_pos
            simp only [tripleWeight, List.length_cons, List.map_cons, List.sum_cons] at hBnd
            omega
        subst hLr0
        have hδ1 : δ₁.size ≤ 1 := by
          have := δ₂.size_pos
          simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil] at hBnd; omega
        have hδ2 : δ₂.size ≤ 1 := by
          have := δ₁.size_pos
          simp only [tripleWeight, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil] at hBnd; omega
        obtain ⟨p₁, b₁, rfl⟩ := size_eq_one_cases δ₁ hδ1
        obtain ⟨p₂, b₂, rfl⟩ := size_eq_one_cases δ₂ hδ2
        rcases lb₀ with ⟨p₀, b₀⟩
        rcases two_lits_joint_or_clash p₀ p₁ b₀ b₁ with ⟨rfl, hne01⟩ | ⟨V₀, hV₀0, hV₀1⟩
        · rcases two_lits_joint_or_clash p₀ p₂ b₀ b₂ with ⟨rfl, hne02⟩ | ⟨V₀, hV₀0, hV₀2⟩
          · have hb12 : b₁ = b₂ := by cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all
            subst hb12
            let M₂ := mkTwoModel False True False False (singleLitVal p₀ b₀) (singleLitVal p₀ b₁)
            refine ⟨M₂, 0, hSnd M₂ 0 ⟨?_, by simp, ?_⟩⟩
            · intro x hx; rw [List.mem_singleton.mp hx]
              cases b₀ <;> simp [litSat, M₂, mkTwoModel, singleLitVal]
            · intro d hd
              rcases List.mem_cons.mp hd with hEq | hd'
              · rw [hEq]
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b₁ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
              · rw [List.mem_singleton.mp hd']
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b₁ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          · let M₂ := mkTwoModel True True False False V₀ (singleLitVal p₀ b₁)
            refine ⟨M₂, 0, hSnd M₂ 0 ⟨?_, by simp, ?_⟩⟩
            · intro x hx; rw [List.mem_singleton.mp hx]
              exact (litSat_iff_satisfies M₂ 0 p₀ b₀).mpr (by cases b₀ <;> exact hV₀0)
            · intro d hd
              rcases List.mem_cons.mp hd with hEq | hd'
              · rw [hEq]
                refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
                cases b₁ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
              · rw [List.mem_singleton.mp hd']
                refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
                cases b₂ <;> exact hV₀2
        · let M₂ := mkTwoModel True True False False V₀ (singleLitVal p₂ b₂)
          refine ⟨M₂, 0, hSnd M₂ 0 ⟨?_, by simp, ?_⟩⟩
          · intro x hx; rw [List.mem_singleton.mp hx]
            exact (litSat_iff_satisfies M₂ 0 p₀ b₀).mpr (by cases b₀ <;> exact hV₀0)
          · intro d hd
            rcases List.mem_cons.mp hd with hEq | hd'
            · rw [hEq]
              refine ⟨0, by simp [M₂, mkTwoModel], ?_⟩
              cases b₁ <;> exact hV₀1
            · rw [List.mem_singleton.mp hd']
              refine ⟨1, by simp [M₂, mkTwoModel], ?_⟩
              cases b₂ <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
      | nil =>
        have hSum4 : δ₁.size + δ₂.size ≤ 4 := by
          simp only [tripleWeight, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hBnd; omega
        obtain ⟨v₁, _, hδ₁⟩ := hT.2.2 δ₁ List.mem_cons_self
        obtain ⟨v₂, _, hδ₂⟩ := hT.2.2 δ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hPairClean : ∀ (a b : NNF Atom), a.size ≤ 2 → a.size + b.size ≤ 4 →
            (∃ w_b : W, Satisfies M w_b b) →
            ∃ M₂ : FinModel 2 Atom, Satisfies M₂ 0 (.dia a) ∧ Satisfies M₂ 0 (.dia b) := by
          intro a b ha hsum ⟨wb, hwb⟩
          have hb3 : b.size ≤ 3 := by have := a.size_pos; omega
          obtain ⟨Vb, hVb⟩ := listWeight_le_four_loopSat M wb [b]
            (by simp [listWeight]; omega) (fun ψ hψ => (List.mem_singleton.mp hψ) ▸ hwb)
          rcases size_le_two_cases a ha with ⟨p, bp, rfl⟩ | ⟨p, bp, rfl⟩ | ⟨p, bp, rfl⟩
          · let M₂ := mkTwoModel True True False True (singleLitVal p bp) Vb
            refine ⟨M₂, ⟨0, by simp [M₂, mkTwoModel], ?_⟩,
              ⟨1, by simp [M₂, mkTwoModel],
                mkTwoModel_loop_right _ Vb b (hVb b List.mem_cons_self)⟩⟩
            cases bp <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          · have hb2 : b.size ≤ 2 := by simp [size] at hsum; omega
            rcases size_le_two_cases b hb2 with ⟨q, bq, rfl⟩ | ⟨q, bq, rfl⟩ | ⟨q, bq, rfl⟩
            · let M₂ := mkTwoModel True True False False (singleLitVal q bq) (singleLitVal p bp)
              refine ⟨M₂, ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩,
                ⟨0, by simp [M₂, mkTwoModel], ?_⟩⟩
              · fin_cases z <;> simp [M₂, mkTwoModel] at hz
              · cases bq <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
            · let M₂ := mkTwoModel False True False False (singleLitVal p bp) (singleLitVal q bq)
              refine ⟨M₂, ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩,
                ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩⟩
              · fin_cases z <;> simp [M₂, mkTwoModel] at hz
              · fin_cases z <;> simp [M₂, mkTwoModel] at hz
            · let M₂ := mkTwoModel True True False False (singleLitVal q bq) (singleLitVal p bp)
              refine ⟨M₂, ⟨1, by simp [M₂, mkTwoModel], fun z hz => ?_⟩,
                ⟨0, by simp [M₂, mkTwoModel], 0, by simp [M₂, mkTwoModel], ?_⟩⟩
              · fin_cases z <;> simp [M₂, mkTwoModel] at hz
              · cases bq <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
          · let M₂ := mkTwoModel True True False True (singleLitVal p bp) Vb
            refine ⟨M₂, ⟨0, by simp [M₂, mkTwoModel], 0, by simp [M₂, mkTwoModel], ?_⟩,
              ⟨1, by simp [M₂, mkTwoModel],
                mkTwoModel_loop_right _ Vb b (hVb b List.mem_cons_self)⟩⟩
            cases bp <;> simp [Satisfies, M₂, mkTwoModel, singleLitVal]
        by_cases h1 : δ₁.size ≤ 2
        · obtain ⟨M₂, hd1, hd2⟩ := hPairClean δ₁ δ₂ h1 hSum4 ⟨v₂, hδ₂⟩
          refine ⟨M₂, 0, hSnd M₂ 0 ⟨by simp, by simp, ?_⟩⟩
          intro d hd
          rcases List.mem_cons.mp hd with hEq | hd'
          · rw [hEq]; exact hd1
          · rw [List.mem_singleton.mp hd']; exact hd2
        · obtain ⟨M₂, hd2, hd1⟩ := hPairClean δ₂ δ₁ (by omega) (by omega) ⟨v₁, hδ₁⟩
          refine ⟨M₂, 0, hSnd M₂ 0 ⟨by simp, by simp, ?_⟩⟩
          intro d hd
          rcases List.mem_cons.mp hd with hEq | hd'
          · rw [hEq]; exact hd1
          · rw [List.mem_singleton.mp hd']; exact hd2

end NNF

/-- **General 2-World Small-Model Theorem for Constant-Free Formulas of `≤ 7` Nodes**:
For *any* atom type `Atom` and *any* constant-free modal formula `φ` with `|φ| ≤ 7`,
either `φ` is valid on all Kripke frames (`ValidOnClassIn .K φ`), or `φ` has a finite
countermodel on `2` worlds (and hence a minimal countermodel on at most `2` worlds). -/
theorem constantFree_le_seven_k_frontier {Atom : Type v} (φ : ModalFormula Atom)
    (hcf : φ.isConstantFree = true) (hsz : φ.nodeCount ≤ 7) :
    ValidOnClassIn.{u} .K φ ∨ ∃ n ≤ 2, HasCountermodelOfSize .K n φ := by
  by_cases hVal : ValidOnClassIn.{u} .K φ
  · exact Or.inl hVal
  · right
    rw [validOnClassIn_iff] at hVal
    push Not at hVal
    obtain ⟨W, F, _, hNotFV⟩ := hVal
    rw [frameValid_iff] at hNotFV
    push Not at hNotFV
    obtain ⟨V, w, hFail⟩ := hNotFV
    let ψ := NNF.ofFormula false φ hcf
    have hSatψ : NNF.Satisfies ⟨F, V⟩ w ψ :=
      (NNF.satisfies_ofFormula ⟨F, V⟩ false φ hcf w).mpr hFail
    have hSizeψ : ψ.size ≤ 7 := (NNF.size_ofFormula_le false φ hcf).trans hsz
    obtain ⟨M₂, w₂, hSat₂⟩ := NNF.listWeight_le_eight_twoSat ⟨F, V⟩ w [ψ]
      (by simp [NNF.listWeight]; omega) (fun χ hχ => (List.mem_singleton.mp hχ) ▸ hSatψ)
    have hFail₂ : ¬Satisfies M₂ w₂ φ :=
      (NNF.satisfies_ofFormula M₂ false φ hcf w₂).mp (hSat₂ ψ List.mem_cons_self)
    exact ⟨2, le_rfl, hasCountermodelOfSize_iff.mpr ⟨M₂.toKripkeFrame, trivial, M₂.val, w₂, hFail₂⟩⟩

end Papers.arxiv_2606_15437
