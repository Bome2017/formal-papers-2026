module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.AC0FourierGrowth
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Furst–Saxe–Sipser Translation and Proposition `Theorem:PH`

This module formalizes the Furst–Saxe–Sipser translation from alternating oracle algorithms to
constant-depth unbounded fan-in circuits and proves **Proposition `Theorem:PH`**
(`iqpmain3.tex:194-196`, Raz–Tal):

1. `patchOracle`, `wordQueryCompToTree`, `decisionTreeToFormula`, `alternationToFormula`, and
   `alternation_oracle_to_circuit`: any `k`-level `Alternation` over `q`-query deterministic
   oracle programs translates (with fixed background oracle `S` outside length `n + 1`) into an
   `Unbounded.Circuit` on `2 ^ (n + 1)` inputs of depth `≤ k + 3` and size
   `≤ 2 ^ ns.sum * (2 ^ q * (q + 1) + 2)`.
2. **Proposition `Theorem:PH` (`proposition_PH_advantage_le`, `proposition_PH_negligible_advantage`,
   `proposition_PH_query_lower_bound`)**: any `k`-level `PH` oracle algorithm requires `2^{Ω(n)}`
   queries/witness bits to distinguish `razTalDist n` from uniform `U_n` with non-negligible
   advantage, and every polynomial-bounded `PH` algorithm has negligible advantage.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open scoped BigOperators NNReal

/-! ## Furst–Saxe–Sipser Translation: Alternating Oracle Queries to AC⁰ Circuits -/

/-- Patch an arbitrary background oracle `S` at length `n + 1` with a Boolean table
`x : BitString (n + 1) → Bool`. -/
@[expose]
def patchOracle (S : Set (List Bool)) (n : ℕ) (x : BitString (n + 1) → Bool) : Set (List Bool) :=
  {w | if h : w.length = n + 1 then x (fun i ↦ w[i.1]'(by omega)) = true else w ∈ S}

theorem mem_patchOracle_iff (S : Set (List Bool)) (n : ℕ) (x : BitString (n + 1) → Bool)
    (w : List Bool) :
    w ∈ patchOracle S n x ↔
      if h : w.length = n + 1 then x (fun i ↦ w[i.1]'(by omega)) = true else w ∈ S := Iff.rfl

/-- Translate a deterministic word-query program `prog` into a decision tree of depth `≤ q`
querying the length-`(n + 1)` slice `x : BitString (n + 1) → Bool` (encoded via
`bitStringEquivFin (n + 1)`), with all other lengths answered by the fixed background oracle `S`. -/
noncomputable def wordQueryCompToTree (S : Set (List Bool)) (n : ℕ) :
    ℕ → WordQueryComp Unit Bool → DecisionTree (Fin (2 ^ (n + 1))) Bool
  | 0, .pure b => .leaf b
  | 0, .liftBind _ _ => .leaf false
  | _ + 1, .pure b => .leaf b
  | q + 1, .liftBind (_, w) cont =>
    if hw : w.length = n + 1 then
      .node (bitStringEquivFin (n + 1) (fun i ↦ w[i.1]'(by omega)))
        (wordQueryCompToTree S n q (cont [false]))
        (wordQueryCompToTree S n q (cont [true]))
    else
      wordQueryCompToTree S n q (cont [@decide (w ∈ S) (Classical.propDecidable _)])

theorem depth_wordQueryCompToTree_le (S : Set (List Bool)) (n : ℕ) :
    ∀ (q : ℕ) (prog : WordQueryComp Unit Bool),
      (wordQueryCompToTree S n q prog).depth ≤ q := by
  intro q
  induction q with
  | zero =>
    intro prog
    cases prog <;> simp [wordQueryCompToTree]
  | succ q ih =>
    intro prog
    cases prog with
    | pure b => simp [wordQueryCompToTree]
    | liftBind u cont =>
      rcases u with ⟨_, w⟩
      simp only [wordQueryCompToTree]
      split_ifs
      · simp only [DecisionTree.depth_node]
        exact Nat.succ_le_succ (max_le (ih _) (ih _))
      · exact (ih _).trans (Nat.le_succ q)

theorem eval_wordQueryCompToTree (S : Set (List Bool)) (n : ℕ) :
    ∀ (q : ℕ) (prog : WordQueryComp Unit Bool) (x : BitString (n + 1) → Bool),
      (OracleComp.queriesWith (languageOracle (patchOracle S n x)) prog).length ≤ q →
      (wordQueryCompToTree S n q prog).eval (x ∘ (bitStringEquivFin (n + 1)).symm) =
        OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) prog := by
  intro q
  induction q with
  | zero =>
    intro prog x hlen
    cases prog with
    | pure b => rfl
    | liftBind u cont =>
      simp [OracleComp.queriesWith] at hlen
  | succ q ih =>
    intro prog x hlen
    cases prog with
    | pure b => rfl
    | liftBind u cont =>
      rcases u with ⟨u₀, w⟩
      simp only [OracleComp.queriesWith, List.length_cons] at hlen
      have hq' : (OracleComp.queriesWith (languageOracle (patchOracle S n x))
          (cont (languageOracle (patchOracle S n x) (u₀, w)))).length ≤ q :=
        Nat.le_of_succ_le_succ hlen
      simp only [wordQueryCompToTree]
      by_cases hw : w.length = n + 1
      · simp only [hw, ↓reduceDIte, DecisionTree.eval_node, Function.comp_apply,
          Equiv.symm_apply_apply]
        have hans : languageOracle (patchOracle S n x) (u₀, w) =
            [x (fun i ↦ w[i.1]'(by omega))] := by
          simp [languageOracle, patchOracle, hw]
        change cond (x (fun i ↦ w[i.1]'(by omega))) _ _ =
          OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
            (cont (languageOracle (patchOracle S n x) (u₀, w)))
        rw [hans] at hq' ⊢
        cases hbit : x (fun i ↦ w[i.1]'(by omega))
        · simp only [Bool.cond_false]
          rw [hbit] at hq'
          exact ih _ x hq'
        · simp only [Bool.cond_true]
          rw [hbit] at hq'
          exact ih _ x hq'
      · simp only [hw, ↓reduceDIte]
        have hans : languageOracle (patchOracle S n x) (u₀, w) =
            [@decide (w ∈ S) (Classical.propDecidable _)] := by
          classical
          simp [languageOracle, patchOracle, hw]
        change _ = OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
          (cont (languageOracle (patchOracle S n x) (u₀, w)))
        rw [hans] at hq' ⊢
        exact ih _ x hq'

/-- Accepting root-to-leaf paths of a Boolean decision tree as lists of `(coordinate, bit)`
pairs. -/
private def dtPaths {M : ℕ} : DecisionTree (Fin M) Bool → List (List (Fin M × Bool))
  | .leaf true => [[]]
  | .leaf false => []
  | .node i t₀ t₁ => (dtPaths t₀).map ((i, false) :: ·) ++ (dtPaths t₁).map ((i, true) :: ·)

private lemma length_dtPaths_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (dtPaths t).length ≤ 2 ^ t.depth := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtPaths, List.length_append, List.length_map, DecisionTree.depth_node, pow_succ]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

private lemma mem_dtPaths_length_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    ∀ c ∈ dtPaths t, c.length ≤ t.depth := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    intro c hc
    simp only [dtPaths, List.mem_append, List.mem_map, DecisionTree.depth_node] at hc ⊢
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ((ih₀ c₀ hc₀).trans (le_max_left _ _))
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ((ih₁ c₁ hc₁).trans (le_max_right _ _))

private lemma eval_eq_true_iff_dtPaths {M : ℕ} (t : DecisionTree (Fin M) Bool) (y : BitString M) :
    t.eval y = true ↔ ∃ c ∈ dtPaths t, ∀ p ∈ c, y p.1 = p.2 := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, dtPaths, List.mem_append, List.mem_map]
    cases hy : y i
    · simp only [Bool.cond_false, ih₀]
      constructor
      · rintro ⟨c, hc, hall⟩
        exact ⟨(i, false) :: c, Or.inl ⟨c, hc, rfl⟩, fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hy
          · exact hall p hp'⟩
      · rintro ⟨c, ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩, hall⟩
        · exact ⟨c₀, hc₀, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩
        · have := hall (i, true) (List.mem_cons_self ..)
          simp [hy] at this
    · simp only [Bool.cond_true, ih₁]
      constructor
      · rintro ⟨c, hc, hall⟩
        exact ⟨(i, true) :: c, Or.inr ⟨c, hc, rfl⟩, fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hy
          · exact hall p hp'⟩
      · rintro ⟨c, ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩, hall⟩
        · have := hall (i, false) (List.mem_cons_self ..)
          simp [hy] at this
        · exact ⟨c₁, hc₁, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩

private def litFormula {M : ℕ} (p : Fin M × Bool) : Formula Unbounded.signature M :=
  if p.2 then Formula.input p.1 else Formula.gate .not (fun _ ↦ Formula.input p.1)

private lemma eval_litFormula {M : ℕ} (p : Fin M × Bool) (y : BitString M) :
    (litFormula p).eval Unbounded.interpretation y = true ↔ y p.1 = p.2 := by
  unfold litFormula
  cases hp : p.2
  · simp [Formula.eval_gate, Formula.eval_input]
  · simp [Formula.eval_input]

private lemma size_litFormula_le {M : ℕ} (p : Fin M × Bool) : (litFormula p).size ≤ 1 := by
  unfold litFormula
  cases p.2 <;> simp [Formula.size_gate, Formula.size_input]

private lemma depth_litFormula_le {M : ℕ} (p : Fin M × Bool) : (litFormula p).depth ≤ 1 := by
  unfold litFormula
  cases p.2 <;> simp [Formula.depth_gate, Formula.depth_input]

private def clauseFormula {M : ℕ} (c : List (Fin M × Bool)) : Formula Unbounded.signature M :=
  Formula.gate (.and c.length) (fun j ↦ litFormula (c[j.1]'j.isLt))

private lemma eval_clauseFormula {M : ℕ} (c : List (Fin M × Bool)) (y : BitString M) :
    (clauseFormula c).eval Unbounded.interpretation y = true ↔ ∀ p ∈ c, y p.1 = p.2 := by
  simp only [clauseFormula, Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_eq,
    eval_litFormula]
  constructor
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact h ⟨j, hj⟩
  · intro h j
    exact h _ (List.getElem_mem j.isLt)

private lemma size_clauseFormula_le {M : ℕ} (c : List (Fin M × Bool)) :
    (clauseFormula c).size ≤ c.length + 1 := by
  simp only [clauseFormula, Formula.size_gate]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ j : Fin c.length, (litFormula (c[j.1]'j.isLt)).size
      ≤ ∑ _j : Fin c.length, 1 := Finset.sum_le_sum fun j _ ↦ size_litFormula_le _
    _ = c.length := by simp

private lemma depth_clauseFormula_le {M : ℕ} (c : List (Fin M × Bool)) :
    (clauseFormula c).depth ≤ 2 := by
  simp only [clauseFormula, Formula.depth_gate]
  exact Nat.add_le_add_right
    (Finset.sup_le fun j _ ↦ depth_litFormula_le (c[j.1]'j.isLt)) 1

/-- DNF `Formula Unbounded.signature M` computing a decision tree with depth `≤ 3` and size
`≤ 2 ^ t.depth * (t.depth + 1) + 1`. -/
def decisionTreeToFormula {M : ℕ} (t : DecisionTree (Fin M) Bool) : Formula Unbounded.signature M :=
  let ps := dtPaths t
  Formula.gate (.or ps.length) (fun j ↦ clauseFormula (ps[j.1]'j.isLt))

theorem eval_decisionTreeToFormula {M : ℕ} (t : DecisionTree (Fin M) Bool) (y : BitString M) :
    (decisionTreeToFormula t).eval Unbounded.interpretation y = t.eval y := by
  rw [Bool.eq_iff_iff, eval_eq_true_iff_dtPaths]
  simp only [decisionTreeToFormula, Formula.eval_gate, Unbounded.interpretation_or,
    decide_eq_true_eq, eval_clauseFormula]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, List.getElem_mem j.isLt, hj⟩
  · rintro ⟨c, hc, hall⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨j, hj⟩, hall⟩

theorem depth_decisionTreeToFormula_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (decisionTreeToFormula t).depth ≤ 3 := by
  simp only [decisionTreeToFormula, Formula.depth_gate]
  exact Nat.add_le_add_right
    (Finset.sup_le fun j _ ↦ depth_clauseFormula_le ((dtPaths t)[j.1]'j.isLt)) 1

theorem size_decisionTreeToFormula_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (decisionTreeToFormula t).size ≤ 2 ^ t.depth * (t.depth + 1) + 1 := by
  simp only [decisionTreeToFormula, Formula.size_gate]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ j : Fin (dtPaths t).length, (clauseFormula ((dtPaths t)[j.1]'j.isLt)).size
      ≤ ∑ _j : Fin (dtPaths t).length, (t.depth + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := size_clauseFormula_le ((dtPaths t)[j.1]'j.isLt)
        have h2 := mem_dtPaths_length_le t _ (List.getElem_mem j.isLt)
        omega
    _ = (dtPaths t).length * (t.depth + 1) := by simp
    _ ≤ 2 ^ t.depth * (t.depth + 1) := Nat.mul_le_mul_right _ (length_dtPaths_le t)

/-- Wrap a family of unbounded fan-in formulas indexed by witness strings `w : List Bool` into a
single formula computing `Alternation qFlag ns (fun w ↦ (F w).eval y = true)`. -/
noncomputable def alternationToFormula {M : ℕ} :
    Bool → List ℕ → (List Bool → Formula Unbounded.signature M) → Formula Unbounded.signature M
  | _, [], F => F []
  | true, m :: ms, F =>
    Formula.gate (.or (2 ^ m)) fun idx ↦
      alternationToFormula false ms fun v ↦
        F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)
  | false, m :: ms, F =>
    Formula.gate (.and (2 ^ m)) fun idx ↦
      alternationToFormula true ms fun v ↦
        F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)

theorem eval_alternationToFormula {M : ℕ} (y : BitString M) :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M),
      (alternationToFormula qFlag ns F).eval Unbounded.interpretation y = true ↔
        Alternation qFlag ns fun w ↦ (F w).eval Unbounded.interpretation y = true := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F
    cases qFlag <;> simp [alternationToFormula]
  | cons m ms ih =>
    intro F
    cases qFlag
    · simp only [alternationToFormula, Formula.eval_gate, Unbounded.interpretation_and,
        decide_eq_true_eq, alternation_false_cons]
      constructor
      · intro h w hw
        let bs : BitString m := fun i ↦ w[i.1]'(by omega)
        have hlist : List.ofFn bs = w := by
          apply List.ext_getElem
          · simp [hw]
          · intro i hi1 hi2; simp [bs]
        have hidx := (ih true _).mp (h (bitStringEquivFin m bs))
        simpa [hlist] using hidx
      · intro h idx
        exact (ih true _).mpr (h _ (List.length_ofFn))
    · simp only [alternationToFormula, Formula.eval_gate, Unbounded.interpretation_or,
        decide_eq_true_eq, alternation_true_cons]
      constructor
      · rintro ⟨idx, hidx⟩
        exact ⟨List.ofFn ((bitStringEquivFin m).symm idx), List.length_ofFn, (ih false _).mp hidx⟩
      · rintro ⟨w, hw, h⟩
        let bs : BitString m := fun i ↦ w[i.1]'(by omega)
        have hlist : List.ofFn bs = w := by
          apply List.ext_getElem
          · simp [hw]
          · intro i hi1 hi2; simp [bs]
        refine ⟨bitStringEquivFin m bs, (ih false _).mpr ?_⟩
        simpa [hlist] using h

theorem depth_alternationToFormula_le {M : ℕ} :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M) (D : ℕ),
      (∀ w, (F w).depth ≤ D) → (alternationToFormula qFlag ns F).depth ≤ ns.length + D := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F D hD
    cases qFlag <;> simpa [alternationToFormula] using hD []
  | cons m ms ih =>
    intro F D hD
    cases qFlag
    · simp only [alternationToFormula, Formula.depth_gate, List.length_cons]
      have hsup : Finset.univ.sup (fun idx : Fin (2 ^ m) ↦
          (alternationToFormula true ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).depth) ≤ ms.length + D :=
        Finset.sup_le fun idx _ ↦ ih true _ D (fun v ↦ hD _)
      exact (Nat.add_le_add_right hsup 1).trans (by omega)
    · simp only [alternationToFormula, Formula.depth_gate, List.length_cons]
      have hsup : Finset.univ.sup (fun idx : Fin (2 ^ m) ↦
          (alternationToFormula false ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).depth) ≤ ms.length + D :=
        Finset.sup_le fun idx _ ↦ ih false _ D (fun v ↦ hD _)
      exact (Nat.add_le_add_right hsup 1).trans (by omega)

theorem size_alternationToFormula_le {M : ℕ} :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M) (S : ℕ),
      (∀ w, (F w).size ≤ S) →
      (alternationToFormula qFlag ns F).size + 1 ≤ 2 ^ (ns.sum + ns.length) * (S + 1) := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F S hS
    cases qFlag <;> simpa [alternationToFormula] using Nat.add_le_add_right (hS []) 1
  | cons m ms ih =>
    intro F S hS
    set X := 2 ^ (ms.sum + ms.length) * (S + 1)
    have hX : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have hpowm : 1 ≤ 2 ^ m := Nat.pow_pos (by norm_num)
    have hmul : 2 ^ m * (X - 1) + 2 ^ m = 2 ^ m * X := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hX]
    have hexp : 2 ^ (m + ms.sum + (ms.length + 1)) * (S + 1) = 2 * (2 ^ m * X) := by
      dsimp only [X]
      have : m + ms.sum + (ms.length + 1) = 1 + m + (ms.sum + ms.length) := by omega
      rw [this, pow_add, pow_add, pow_one, mul_assoc, mul_assoc]
    have h2X : 2 ^ m * (X - 1) + 2 ≤ 2 * (2 ^ m * X) := by
      have : 1 ≤ 2 ^ m * X := Nat.mul_pos hpowm hX
      omega
    cases qFlag
    · simp only [alternationToFormula, Formula.size_gate, List.sum_cons, List.length_cons]
      have hsum : ∑ idx : Fin (2 ^ m),
          (alternationToFormula true ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size ≤ 2 ^ m * (X - 1) := by
        calc ∑ idx : Fin (2 ^ m),
              (alternationToFormula true ms fun v ↦
                F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size
            ≤ ∑ _idx : Fin (2 ^ m), (X - 1) := by
              refine Finset.sum_le_sum fun idx _ ↦ ?_
              have h1 := ih true
                (fun v ↦ F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)) S (fun v ↦ hS _)
              omega
          _ = 2 ^ m * (X - 1) := by simp
      rw [hexp]
      exact (Nat.add_le_add_right hsum 2).trans h2X
    · simp only [alternationToFormula, Formula.size_gate, List.sum_cons, List.length_cons]
      have hsum : ∑ idx : Fin (2 ^ m),
          (alternationToFormula false ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size ≤ 2 ^ m * (X - 1) := by
        calc ∑ idx : Fin (2 ^ m),
              (alternationToFormula false ms fun v ↦
                F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size
            ≤ ∑ _idx : Fin (2 ^ m), (X - 1) := by
              refine Finset.sum_le_sum fun idx _ ↦ ?_
              have h1 := ih false
                (fun v ↦ F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)) S (fun v ↦ hS _)
              omega
          _ = 2 ^ m * (X - 1) := by simp
      rw [hexp]
      exact (Nat.add_le_add_right hsum 2).trans h2X

/-- **Furst–Saxe–Sipser translation**: any `Alternation qFlag ns` over deterministic oracle programs
making at most `q` queries each (with fixed background oracle `S` outside length `n + 1`) is
computed by an unbounded fan-in Boolean circuit on `2 ^ (n + 1)` inputs of depth `≤ ns.length + 3`
and size `≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2)`. -/
theorem alternation_oracle_to_circuit (S : Set (List Bool)) (n : ℕ)
    (qFlag : Bool) (ns : List ℕ) (prog : List Bool → WordQueryComp Unit Bool) (q : ℕ)
    (hqueries : ∀ w (x : BitString (n + 1) → Bool),
      w.length = ns.sum →
      (OracleComp.queriesWith (languageOracle (patchOracle S n x)) (prog w)).length ≤ q) :
    ∃ (C : Circuit Unbounded.signature (2 ^ (n + 1)) 1) (f : BooleanFunction (2 ^ (n + 1))),
      C.Computes Unbounded.interpretation (single f) ∧
      C.depth ≤ ns.length + 3 ∧
      C.size ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2) ∧
      ∀ x : BitString (n + 1) → Bool,
        f (x ∘ (bitStringEquivFin (n + 1)).symm) = true ↔
          Alternation qFlag ns fun w ↦
            OracleComp.interpret (m := Id)
              (languageOracle (patchOracle S n x)) (prog w) = true := by
  let F : List Bool → Formula Unbounded.signature (2 ^ (n + 1)) :=
    fun w ↦ decisionTreeToFormula (wordQueryCompToTree S n q (prog w))
  let Φ : Formula Unbounded.signature (2 ^ (n + 1)) := alternationToFormula qFlag ns F
  refine ⟨Φ.toCircuit, fun y ↦ Φ.eval Unbounded.interpretation y,
    Formula.Computes.toCircuit (fun _ ↦ rfl), ?_, ?_, fun x ↦ ?_⟩
  · exact (Formula.depth_toCircuit_le Φ).trans
      (depth_alternationToFormula_le qFlag ns F 3 fun w ↦ depth_decisionTreeToFormula_le _)
  · rw [Formula.size_toCircuit]
    have hFsize : ∀ w, (F w).size ≤ 2 ^ q * (q + 1) + 1 := fun w ↦ by
      have h1 := size_decisionTreeToFormula_le (wordQueryCompToTree S n q (prog w))
      have hd := depth_wordQueryCompToTree_le S n q (prog w)
      have hpow : 2 ^ (wordQueryCompToTree S n q (prog w)).depth ≤ 2 ^ q :=
        Nat.pow_le_pow_right (by norm_num) hd
      calc (F w).size ≤ 2 ^ (wordQueryCompToTree S n q (prog w)).depth *
            ((wordQueryCompToTree S n q (prog w)).depth + 1) + 1 := h1
        _ ≤ 2 ^ q * (q + 1) + 1 := by
            have := Nat.mul_le_mul hpow (Nat.add_le_add_right hd 1)
            omega
    have hΦ := size_alternationToFormula_le qFlag ns F (2 ^ q * (q + 1) + 1) hFsize
    have hgoal : Φ.size + 1 ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2) := hΦ
    omega
  · rw [eval_alternationToFormula]
    have hlen_alt : ∀ (qF : Bool) (ms : List ℕ) (P Q : List Bool → Prop),
        (∀ w, w.length = ms.sum → (P w ↔ Q w)) →
        (Alternation qF ms P ↔ Alternation qF ms Q) := by
      intro qF ms
      induction ms generalizing qF with
      | nil =>
        intro P Q hPQ
        cases qF <;> exact hPQ [] rfl
      | cons m ms ih =>
        intro P Q hPQ
        cases qF
        · simp only [alternation_false_cons]
          refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ih true _ _ fun v hv ↦ ?_
          exact hPQ (w ++ v) (by simp [hw, hv])
        · simp only [alternation_true_cons]
          refine exists_congr fun w ↦ and_congr_right fun hw ↦ ih false _ _ fun v hv ↦ ?_
          exact hPQ (w ++ v) (by simp [hw, hv])
    refine hlen_alt qFlag ns _ _ fun w hw ↦ ?_
    simp only [F, eval_decisionTreeToFormula]
    rw [eval_wordQueryCompToTree S n q (prog w) x (hqueries w x hw)]

/-! ## Proposition `Theorem:PH` (`iqpmain3.tex:194-196`) -/

private lemma clog_two_le (m : ℕ) : Nat.clog 2 m ≤ m :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le

/-- Explicit upper bound on the Raz–Tal distinguishing advantage of any `k`-level alternating
oracle algorithm with witness sum `W = ns.sum` and per-path query budget `q`:
with `s = n + W + ns.length + q + ⌈log₂(q + 5)⌉ + 5`,
`|𝔼_{D_n}[p] - 𝔼_{U_n}[p]| ≤ 32 · ((16 s + 1)^{k + 4})² · (s² + 1) · rtVar n / √(2^n)
  + 8 · 2^n · exp(-3 n)`. -/
theorem proposition_PH_advantage_le {n : ℕ} (hn : 1 ≤ n)
    (S : Set (List Bool)) (qFlag : Bool) (ns : List ℕ)
    (prog : List Bool → WordQueryComp Unit Bool) (q : ℕ)
    (hqueries : ∀ w (x : BitString (n + 1) → Bool),
      w.length = ns.sum →
      (OracleComp.queriesWith (languageOracle (patchOracle S n x)) (prog w)).length ≤ q) :
    let p : (BitString (n + 1) → Bool) → ℝ := fun x ↦
      @ite ℝ (Alternation qFlag ns fun w ↦
          OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) (prog w) = true)
        (Classical.propDecidable _) 1 0
    let s : ℕ := n + ns.sum + ns.length + q + Nat.clog 2 (q + 5) + 5
    |expectRazTal n p - expectUniform n p| ≤
      32 * ((16 * s + 1) ^ (ns.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
          ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := by
  classical
  dsimp only
  obtain ⟨C, f, hC, hdepth, hsize, heval⟩ :=
    alternation_oracle_to_circuit S n qFlag ns prog q hqueries
  let s : ℕ := n + ns.sum + ns.length + q + Nat.clog 2 (q + 5) + 5
  have hs2 : 2 ≤ s := by omega
  have hcirc := abs_expectRazTal_sub_expectUniform_le_of_circuit hn hC hs2
  dsimp only at hcirc
  have hp_eq : (fun x : BitString (n + 1) → Bool ↦
      if Alternation qFlag ns fun w ↦
          OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) (prog w) = true then
        (1 : ℝ)
      else 0) = fun x ↦ if f (x ∘ (bitStringEquivFin (n + 1)).symm) then 1 else 0 := by
    funext x
    by_cases h : f (x ∘ (bitStringEquivFin (n + 1)).symm) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd ((heval x).mp h) hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd ((heval x).mpr hc) h]
  rw [hp_eq]
  have hq5_le : q + 5 ≤ 2 ^ Nat.clog 2 (q + 5) := Nat.le_pow_clog (by norm_num) (q + 5)
  have hC2_le : C.size + 2 ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 5)) := by
    have hpow1 : 1 ≤ 2 ^ (ns.sum + ns.length) := Nat.pow_pos (by norm_num)
    have hpow2 : 1 ≤ 2 ^ q := Nat.pow_pos (by norm_num)
    have h3 : 2 ^ q * (q + 1) + 2 + 2 ≤ 2 ^ q * (q + 5) := by
      have : 4 ≤ 4 * 2 ^ q := by omega
      nlinarith
    have h4 : 2 ≤ 2 ^ (ns.sum + ns.length) * 2 := by nlinarith
    calc C.size + 2 ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2) +
          2 ^ (ns.sum + ns.length) * 2 := by omega
      _ = 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2 + 2) := by ring
      _ ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 5)) := Nat.mul_le_mul_left _ h3
  have hprod_le_2s : 2 ^ (n + 1) * (C.size + 2) ≤ 2 ^ s := by
    calc 2 ^ (n + 1) * (C.size + 2)
        ≤ 2 ^ (n + 1) * (2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 5))) :=
            Nat.mul_le_mul_left _ hC2_le
      _ ≤ 2 ^ (n + 1) * (2 ^ (ns.sum + ns.length) * (2 ^ q * 2 ^ Nat.clog 2 (q + 5))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq5_le))
      _ = 2 ^ (n + 1 + (ns.sum + ns.length) + q + Nat.clog 2 (q + 5)) := by
          simp only [pow_add, mul_assoc]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfrac_le1 : ((2 ^ (n + 1) : ℕ) : ℝ) * ((C.size + 2 : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hprod_le_2s
  have hpow_depth : ((16 * s + 1) ^ (C.depth + 1) : ℝ) ≤ ((16 * s + 1) ^ (ns.length + 4) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 16 * s + 1) (by omega)
  have h1 : 4 * (8 * ((16 * s + 1) ^ (C.depth + 1) : ℝ) ^ 2 *
      ((s : ℝ) ^ 2 + ((2 ^ (n + 1) : ℕ) : ℝ) * ((C.size + 2 : ℕ) : ℝ) / (2 : ℝ) ^ s)) ≤
      32 * ((16 * s + 1) ^ (ns.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) := by
    have hsq : ((16 * s + 1) ^ (C.depth + 1) : ℝ) ^ 2 ≤
        ((16 * s + 1) ^ (ns.length + 4) : ℝ) ^ 2 := by gcongr
    have hsum : (s : ℝ) ^ 2 + ((2 ^ (n + 1) : ℕ) : ℝ) * ((C.size + 2 : ℕ) : ℝ) / (2 : ℝ) ^ s ≤
        (s : ℝ) ^ 2 + 1 := by linarith
    have hmul : ((16 * s + 1) ^ (C.depth + 1) : ℝ) ^ 2 *
        ((s : ℝ) ^ 2 + ((2 ^ (n + 1) : ℕ) : ℝ) * ((C.size + 2 : ℕ) : ℝ) / (2 : ℝ) ^ s) ≤
        ((16 * s + 1) ^ (ns.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) :=
      mul_le_mul hsq hsum (by positivity) (by positivity)
    linarith
  refine hcirc.trans ?_
  have hrt_nn : (0 : ℝ) ≤ ((rtVar n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  gcongr

/-- Elementary exponential-vs-polynomial tail lemma: for every exponent `D` and constant `K`,
`K * (n + 1)^D / √(2^n) + 8 · 2^n · exp(-3 n)` is eventually strictly smaller than `1 / n^r`. -/
theorem eventually_razTal_ac0_error_lt (D r : ℕ) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n →
      K * ((n + 1 : ℕ) : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n) +
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) < ((n : ℝ) ^ r)⁻¹ := by
  have hexp_half : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (D + r + 1)) / Real.sqrt ((2 : ℝ) ^ n) ≤
        ((2 * (D + r + 1) : ℕ).factorial : ℝ) / (Real.log 2 / 2) ^ (2 * (D + r + 1)) *
          ((n : ℝ) ^ (D + r + 1))⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let M := 2 * (D + r + 1)
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ n) = Real.exp ((n : ℝ) * (Real.log 2 / 2)) := by
      have h2 : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [h2, ← Real.exp_half]
      congr 1; ring
    have hterm := Real.pow_div_factorial_le_exp ((n : ℝ) * (Real.log 2 / 2)) (by positivity) M
    rw [← hsq_eq] at hterm
    have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have hl_pos : (0 : ℝ) < (Real.log 2 / 2) ^ M := by positivity
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hpow_split : (n : ℝ) ^ M = (n : ℝ) ^ (D + r + 1) * (n : ℝ) ^ (D + r + 1) := by
      simp [M, two_mul, pow_add]
    have h1 : (n : ℝ) ^ M * (Real.log 2 / 2) ^ M / (M.factorial : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      simpa [mul_pow] using hterm
    have h2 : (n : ℝ) ^ (D + r + 1) =
        (M.factorial : ℝ) / (Real.log 2 / 2) ^ M * ((n : ℝ) ^ (D + r + 1))⁻¹ *
          ((n : ℝ) ^ M * (Real.log 2 / 2) ^ M / (M.factorial : ℝ)) := by
      rw [hpow_split]
      have hne1 : (n : ℝ) ^ (D + r + 1) ≠ 0 := by positivity
      have hne2 : (Real.log 2 / 2) ^ M ≠ 0 := ne_of_gt hl_pos
      have hne3 : (M.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
      field_simp
    calc (n : ℝ) ^ (D + r + 1)
        = (M.factorial : ℝ) / (Real.log 2 / 2) ^ M * ((n : ℝ) ^ (D + r + 1))⁻¹ *
            ((n : ℝ) ^ M * (Real.log 2 / 2) ^ M / (M.factorial : ℝ)) := h2
      _ ≤ (M.factorial : ℝ) / (Real.log 2 / 2) ^ M * ((n : ℝ) ^ (D + r + 1))⁻¹ *
            Real.sqrt ((2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hexp_three : ∀ n : ℕ, 1 ≤ n →
      8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) ≤
        8 * (((r + 1).factorial : ℝ) / ((n : ℝ) ^ (r + 1))) := by
    intro n hn
    have h2le : (2 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hpow2 : (2 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by norm_num) h2le n
        _ = Real.exp ((n : ℝ) * 2) := (Real.exp_nat_mul 2 n).symm
        _ = Real.exp (2 * (n : ℝ)) := by ring_nf
    have hcomb : (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) ≤ Real.exp (-(n : ℝ)) := by
      calc (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ))
          ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-(3 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
        _ = Real.exp (2 * (n : ℝ) + -(3 : ℝ) * (n : ℝ)) := (Real.exp_add _ _).symm
        _ = Real.exp (-(n : ℝ)) := by ring_nf
    have hterm := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) (r + 1)
    have hexp_inv : Real.exp (-(n : ℝ)) ≤ ((r + 1).factorial : ℝ) / (n : ℝ) ^ (r + 1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (r + 1)
      have := (div_le_iff₀ hfac_pos).mp hterm
      linarith
    calc 8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ))
        = 8 * ((2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ))) := by ring
      _ ≤ 8 * Real.exp (-(n : ℝ)) := by gcongr
      _ ≤ 8 * (((r + 1).factorial : ℝ) / (n : ℝ) ^ (r + 1)) := by gcongr
  let C₁ : ℝ := max 0 K * (2 : ℝ) ^ D *
    (((2 * (D + r + 1) : ℕ).factorial : ℝ) / (Real.log 2 / 2) ^ (2 * (D + r + 1)))
  let C₂ : ℝ := 8 * ((r + 1).factorial : ℝ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (C₁ + C₂) + 2)
  refine ⟨max 1 N₁, fun n hn hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hbig : 2 * (C₁ + C₂) + 2 < (n : ℝ) := lt_of_lt_of_le hN₁ (by
    exact_mod_cast (le_max_right 1 N₁).trans hn)
  have hC₁_nn : 0 ≤ C₁ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hterm1 : K * ((n + 1 : ℕ) : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n) ≤ C₁ / (n : ℝ) ^ (r + 1) := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast
      linarith
    have hpowD : ((n + 1 : ℕ) : ℝ) ^ D ≤ (2 : ℝ) ^ D * (n : ℝ) ^ D := by
      calc ((n + 1 : ℕ) : ℝ) ^ D ≤ (2 * (n : ℝ)) ^ D := pow_le_pow_left₀ (by positivity) hn1_le D
        _ = (2 : ℝ) ^ D * (n : ℝ) ^ D := mul_pow _ _ _
    have hK : K * ((n + 1 : ℕ) : ℝ) ^ D ≤ max 0 K * (2 : ℝ) ^ D * (n : ℝ) ^ D := by
      calc K * ((n + 1 : ℕ) : ℝ) ^ D ≤ max 0 K * ((n + 1 : ℕ) : ℝ) ^ D :=
            mul_le_mul_of_nonneg_right (le_max_right 0 K) (by positivity)
        _ ≤ max 0 K * ((2 : ℝ) ^ D * (n : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_left hpowD (le_max_left 0 K)
        _ = max 0 K * (2 : ℝ) ^ D * (n : ℝ) ^ D := by ring
    have hhalf := hexp_half n hn1
    have hrew : (n : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n) =
        ((n : ℝ) ^ (D + r + 1) / Real.sqrt ((2 : ℝ) ^ n)) * ((n : ℝ) ^ (r + 1))⁻¹ := by
      rw [show D + r + 1 = D + (r + 1) by omega, pow_add]
      have hne : (n : ℝ) ^ (r + 1) ≠ 0 := by positivity
      field_simp
    calc K * ((n + 1 : ℕ) : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n)
        ≤ max 0 K * (2 : ℝ) ^ D * (n : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _)
      _ = max 0 K * (2 : ℝ) ^ D * ((n : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n)) := by ring
      _ = max 0 K * (2 : ℝ) ^ D *
            (((n : ℝ) ^ (D + r + 1) / Real.sqrt ((2 : ℝ) ^ n)) * ((n : ℝ) ^ (r + 1))⁻¹) := by
          rw [hrew]
      _ ≤ max 0 K * (2 : ℝ) ^ D *
            ((((2 * (D + r + 1) : ℕ).factorial : ℝ) / (Real.log 2 / 2) ^ (2 * (D + r + 1)) *
              ((n : ℝ) ^ (D + r + 1))⁻¹) * ((n : ℝ) ^ (r + 1))⁻¹) := by
          gcongr
      _ ≤ max 0 K * (2 : ℝ) ^ D *
            ((((2 * (D + r + 1) : ℕ).factorial : ℝ) / (Real.log 2 / 2) ^ (2 * (D + r + 1)) *
              1) * ((n : ℝ) ^ (r + 1))⁻¹) := by
          have hinv1 : ((n : ℝ) ^ (D + r + 1))⁻¹ ≤ 1 := by
            refine inv_le_one_of_one_le₀ ?_
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            exact one_le_pow₀ this
          gcongr
      _ = C₁ / (n : ℝ) ^ (r + 1) := by dsimp only [C₁]; ring
  have hterm2 : 8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) ≤ C₂ / (n : ℝ) ^ (r + 1) := by
    simpa only [C₂, mul_div_assoc] using hexp_three n hn1
  have hsum_lt : (C₁ + C₂) / (n : ℝ) ^ (r + 1) < ((n : ℝ) ^ r)⁻¹ := by
    rw [pow_succ, ← div_div, div_lt_iff₀ hn_pos, inv_eq_one_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ r)]
    have hmul : 1 / (n : ℝ) ^ r * (n : ℝ) * (n : ℝ) ^ r = (n : ℝ) := by
      have hne : (n : ℝ) ^ r ≠ 0 := by positivity
      field_simp
    rw [hmul]
    linarith
  calc K * ((n + 1 : ℕ) : ℝ) ^ D / Real.sqrt ((2 : ℝ) ^ n) +
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ))
      ≤ C₁ / (n : ℝ) ^ (r + 1) + C₂ / (n : ℝ) ^ (r + 1) := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) / (n : ℝ) ^ (r + 1) := (add_div _ _ _).symm
    _ < ((n : ℝ) ^ r)⁻¹ := hsum_lt

/-- **Proposition `Theorem:PH` (negligible advantage for polynomial-bounded `PH`)**
(`iqpmain3.tex:194-196`, Raz–Tal): for any fixed number of alternating levels `k`, polynomial
witness lengths `ps`, and polynomial query bound `c · (m + 1)^d`, the distinguishing advantage
between `razTalDist n` and uniform `U_n` is strictly less than `1 / n^r` for every `r` and all
sufficiently large `n`. -/
theorem proposition_PH_negligible_advantage
    (qFlag : Bool) (ps : List (Polynomial ℕ)) (c d : ℕ) (r : ℕ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (_ : N₀ ≤ n) (_ : 1 ≤ n)
      (S : Set (List Bool)) (prog : List Bool → WordQueryComp Unit Bool),
      let ns := ps.map fun p ↦ p.eval n
      let q := c * (n + ns.sum + 1) ^ d
      (∀ w (x : BitString (n + 1) → Bool), w.length = ns.sum →
        (OracleComp.queriesWith (languageOracle (patchOracle S n x)) (prog w)).length ≤ q) →
      let p : (BitString (n + 1) → Bool) → ℝ := fun x ↦
        @ite ℝ (Alternation qFlag ns fun w ↦
            OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) (prog w) = true)
          (Classical.propDecidable _) 1 0
      |expectRazTal n p - expectUniform n p| < ((n : ℝ) ^ r)⁻¹ := by
  have hpoly_sum : ∃ A B : ℕ, ∀ n : ℕ, (ps.map fun p ↦ p.eval n).sum ≤ A * (n + 1) ^ B := by
    induction ps with
    | nil => exact ⟨0, 0, fun _ ↦ by simp⟩
    | cons p ps ih =>
      obtain ⟨A, B, hAB⟩ := ih
      have hp_bound : ∃ Ap Bp : ℕ, ∀ n : ℕ, p.eval n ≤ Ap * (n + 1) ^ Bp := by
        refine ⟨(Finset.range (p.natDegree + 1)).sum (fun i ↦ p.coeff i), p.natDegree, fun n ↦ ?_⟩
        rw [Polynomial.eval_eq_sum_range]
        calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i
            ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + 1) ^ p.natDegree := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact Nat.mul_le_mul_left _
                ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
                  (Nat.pow_le_pow_right (Nat.succ_pos n) hi_le))
          _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (n + 1) ^ p.natDegree := by
              rw [Finset.sum_mul]
      obtain ⟨Ap, Bp, hAp⟩ := hp_bound
      refine ⟨A + Ap, max B Bp, fun n ↦ ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have h1 : p.eval n ≤ Ap * (n + 1) ^ max B Bp :=
        (hAp n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
      have h2 : (ps.map fun p ↦ p.eval n).sum ≤ A * (n + 1) ^ max B Bp :=
        (hAB n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
      nlinarith
  obtain ⟨A, B, hAB⟩ := hpoly_sum
  let K₁ : ℕ := 1 + A + ps.length + c * (A + 2) ^ d * 2 + 12
  let D₁ : ℕ := max (B + 1) ((B + 1) * d)
  let K_tot : ℝ := 32 * ((17 * (K₁ : ℝ)) ^ (ps.length + 4)) ^ 2 * ((K₁ : ℝ) ^ 2 + 1)
  let D_tot : ℕ := 2 * (ps.length + 4) * D₁ + 2 * D₁
  obtain ⟨N₀, hN₀⟩ := eventually_razTal_ac0_error_lt D_tot r K_tot
  refine ⟨N₀, fun n hn hn1 S prog hq ↦ ?_⟩
  dsimp only
  let ns := ps.map fun p ↦ p.eval n
  let q := c * (n + ns.sum + 1) ^ d
  let s : ℕ := n + ns.sum + ps.length + q + Nat.clog 2 (q + 5) + 5
  have hns_le : ns.sum ≤ A * (n + 1) ^ B := hAB n
  have hbase : n + ns.sum + 1 ≤ (A + 2) * (n + 1) ^ (B + 1) := by
    have h1 : n + 1 ≤ (n + 1) ^ (B + 1) := Nat.le_self_pow (Nat.succ_ne_zero B) (n + 1)
    have h2 : (n + 1) ^ B ≤ (n + 1) ^ (B + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ B)
    have h3 : ns.sum ≤ A * (n + 1) ^ (B + 1) := hns_le.trans (Nat.mul_le_mul_left A h2)
    nlinarith
  have hq_le : q ≤ c * (A + 2) ^ d * (n + 1) ^ D₁ := by
    have h1 : (n + ns.sum + 1) ^ d ≤ ((A + 2) * (n + 1) ^ (B + 1)) ^ d :=
      Nat.pow_le_pow_left hbase d
    rw [mul_pow, ← pow_mul] at h1
    have h2 : (n + 1) ^ ((B + 1) * d) ≤ (n + 1) ^ D₁ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc q = c * (n + ns.sum + 1) ^ d := rfl
      _ ≤ c * ((A + 2) ^ d * (n + 1) ^ ((B + 1) * d)) := Nat.mul_le_mul_left c h1
      _ ≤ c * ((A + 2) ^ d * (n + 1) ^ D₁) :=
          Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ h2)
      _ = c * (A + 2) ^ d * (n + 1) ^ D₁ := by ring
  have hclog_le : Nat.clog 2 (q + 5) ≤ q + 5 := clog_two_le (q + 5)
  have hlen_ns : ns.length = ps.length := List.length_map _
  have hs_le : s ≤ K₁ * (n + 1) ^ D₁ := by
    have hpow1 : 1 ≤ (n + 1) ^ D₁ := Nat.pow_pos (Nat.succ_pos n)
    have hn_le : n ≤ (n + 1) ^ D₁ := by
      have : n + 1 ≤ (n + 1) ^ (B + 1) := Nat.le_self_pow (Nat.succ_ne_zero B) (n + 1)
      have h2 : (n + 1) ^ (B + 1) ≤ (n + 1) ^ D₁ :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      omega
    have hns_le' : ns.sum ≤ A * (n + 1) ^ D₁ := by
      have : (n + 1) ^ B ≤ (n + 1) ^ D₁ :=
        Nat.pow_le_pow_right (Nat.succ_pos n) ((Nat.le_succ B).trans (le_max_left _ _))
      exact hns_le.trans (Nat.mul_le_mul_left A this)
    dsimp only [s, K₁]
    nlinarith
  have hadv := proposition_PH_advantage_le hn1 S qFlag ns prog q hq
  dsimp only at hadv
  rw [hlen_ns] at hadv
  have hrt_le1 : ((rtVar n : ℝ≥0) : ℝ) ≤ 1 := by
    change (24 * (n : ℝ))⁻¹ ≤ 1
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact inv_le_one_of_one_le₀ (by linarith)
  have h16s : (16 * s + 1 : ℝ) ≤ 17 * (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁ := by
    have hsR : (s : ℝ) ≤ (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁ := by exact_mod_cast hs_le
    have h1 : (1 : ℝ) ≤ (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁ := by
      have hK1 : 1 ≤ K₁ := by dsimp only [K₁]; omega
      have hK1R : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
      have hp1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ D₁ := by
        exact_mod_cast Nat.one_le_pow D₁ (n + 1) (Nat.succ_pos n)
      nlinarith
    linarith
  have hs2_bound : (s : ℝ) ^ 2 + 1 ≤ ((K₁ : ℝ) ^ 2 + 1) * (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2 := by
    have hsR : (s : ℝ) ≤ (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁ := by exact_mod_cast hs_le
    have hp1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ D₁ := by
        exact_mod_cast Nat.one_le_pow D₁ (n + 1) (Nat.succ_pos n)
      nlinarith
    have hsq : (s : ℝ) ^ 2 ≤ (K₁ : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg s) hsR 2
      simpa [mul_pow] using this
    nlinarith
  have hnum_le :
      32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
          ((rtVar n : ℝ≥0) : ℝ) ≤
        K_tot * ((n + 1 : ℕ) : ℝ) ^ D_tot := by
    have hpow_main :
        ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 ≤
          ((17 * (K₁ : ℝ)) ^ (ps.length + 4)) ^ 2 *
            (((n + 1 : ℕ) : ℝ) ^ D₁) ^ (2 * (ps.length + 4)) := by
      have h1 : ((16 * s + 1 : ℝ) ^ (ps.length + 4)) ≤
          (17 * (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁) ^ (ps.length + 4) :=
        pow_le_pow_left₀ (by positivity) h16s _
      calc ((16 * s + 1 : ℝ) ^ (ps.length + 4)) ^ 2
          ≤ ((17 * (K₁ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D₁) ^ (ps.length + 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = ((17 * (K₁ : ℝ)) ^ (ps.length + 4)) ^ 2 *
              (((n + 1 : ℕ) : ℝ) ^ D₁) ^ (2 * (ps.length + 4)) := by
            rw [mul_pow, mul_pow]
            congr 1
            rw [← pow_mul, mul_comm]
    have hstep1 :
        32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
            ((rtVar n : ℝ≥0) : ℝ) ≤
          32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) := by
      have hnn : 0 ≤ 32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) := by
        positivity
      nlinarith
    have hstep2 :
        32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) ≤
          K_tot * ((n + 1 : ℕ) : ℝ) ^ D_tot := by
      have hprod := mul_le_mul hpow_main hs2_bound (by positivity) (by positivity)
      have hpow_eq :
          (((n + 1 : ℕ) : ℝ) ^ D₁) ^ (2 * (ps.length + 4)) * (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2 =
            ((n + 1 : ℕ) : ℝ) ^ D_tot := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        dsimp only [D_tot]
        ring
      calc 32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1)
          = 32 * (((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1)) := by ring
        _ ≤ 32 * ((((17 * (K₁ : ℝ)) ^ (ps.length + 4)) ^ 2 *
              (((n + 1 : ℕ) : ℝ) ^ D₁) ^ (2 * (ps.length + 4))) *
              (((K₁ : ℝ) ^ 2 + 1) * (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = K_tot * ((((n + 1 : ℕ) : ℝ) ^ D₁) ^ (2 * (ps.length + 4)) *
              (((n + 1 : ℕ) : ℝ) ^ D₁) ^ 2) := by
            dsimp only [K_tot]; ring
        _ = K_tot * ((n + 1 : ℕ) : ℝ) ^ D_tot := by rw [hpow_eq]
    exact hstep1.trans hstep2
  have hfinal := hN₀ n hn hn1
  calc |expectRazTal n _ - expectUniform n _|
      ≤ 32 * ((16 * s + 1) ^ (ps.length + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
          ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := hadv
    _ ≤ K_tot * ((n + 1 : ℕ) : ℝ) ^ D_tot / Real.sqrt ((2 : ℝ) ^ n) +
          8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := by
        gcongr
    _ < ((n : ℝ) ^ r)⁻¹ := hfinal

private lemma sq_le_two_pow_of_four_le : ∀ a : ℕ, 4 ≤ a → a * a ≤ 2 ^ a
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | a + 5, _ => by
    have ih := sq_le_two_pow_of_four_le (a + 4) (by omega)
    rw [pow_succ]
    nlinarith

/-- **Proposition `Theorem:PH` (quantitative `2^{Ω(n)}` query lower bound)**
(`iqpmain3.tex:194-196`, Raz–Tal): for any fixed number of alternation levels `k` and inverse
polynomial advantage `1 / n^r`, there exists `N₀` such that for all `n ≥ N₀`, any `k`-level
alternating oracle algorithm whose witness length sum plus query count is at most
`2 ^ (n / (8 * k + 40))` has distinguishing advantage strictly less than `1 / n^r`. -/
theorem proposition_PH_query_lower_bound (qFlag : Bool) (k r : ℕ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (_ : N₀ ≤ n) (_ : 1 ≤ n)
      (S : Set (List Bool)) (ns : List ℕ)
      (prog : List Bool → WordQueryComp Unit Bool) (q : ℕ),
      ns.length = k →
      ns.sum + q ≤ 2 ^ (n / (8 * k + 40)) →
      (∀ w (x : BitString (n + 1) → Bool), w.length = ns.sum →
        (OracleComp.queriesWith (languageOracle (patchOracle S n x)) (prog w)).length ≤ q) →
      let p : (BitString (n + 1) → Bool) → ℝ := fun x ↦
        @ite ℝ (Alternation qFlag ns fun w ↦
            OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) (prog w) = true)
          (Classical.propDecidable _) 1 0
      |expectRazTal n p - expectUniform n p| < ((n : ℝ) ^ r)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_aux : ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n →
      32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10 * ((2 : ℝ) ^ (n / 4)) / Real.sqrt ((2 : ℝ) ^ n) +
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) < ((n : ℝ) ^ r)⁻¹ := by
    let K : ℝ := 32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10
    have hpart1 : ∃ N₁ : ℕ, ∀ n ≥ N₁, 1 ≤ n →
        K * ((2 : ℝ) ^ (n / 4)) / Real.sqrt ((2 : ℝ) ^ n) < ((n : ℝ) ^ r)⁻¹ / 2 := by
      let C₁ : ℝ := 2 * K * (((r + 1).factorial : ℝ) / (Real.log 2 / 4) ^ (r + 1))
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C₁ + 2)
      refine ⟨max 1 N₁, fun n hn hn1 ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hbig : C₁ + 2 < (n : ℝ) := lt_of_lt_of_le hN₁ (by
        exact_mod_cast (le_max_right 1 N₁).trans hn)
      have hratio : (2 : ℝ) ^ (n / 4) / Real.sqrt ((2 : ℝ) ^ n) ≤
          Real.exp (-((n : ℝ) * (Real.log 2 / 4))) := by
        have h4 : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 4
        have h1 : (2 : ℝ) ^ (n / 4) = Real.exp (((n / 4 : ℕ) : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
        have h2 : Real.sqrt ((2 : ℝ) ^ n) = Real.exp ((n : ℝ) * (Real.log 2 / 2)) := by
          have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
          rw [hpow, ← Real.exp_half]; congr 1; ring
        rw [h1, h2, ← Real.exp_sub]
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      have hterm := Real.pow_div_factorial_le_exp
        ((n : ℝ) * (Real.log 2 / 4)) (by positivity) (r + 1)
      have hexp_le : Real.exp (-((n : ℝ) * (Real.log 2 / 4))) ≤
          ((r + 1).factorial : ℝ) / ((Real.log 2 / 4) ^ (r + 1) * (n : ℝ) ^ (r + 1)) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
        have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (r + 1)
        have h1 := (div_le_iff₀ hfac_pos).mp hterm
        rw [mul_pow, mul_comm ((n : ℝ) ^ (r + 1))] at h1
        linarith
      calc K * (2 : ℝ) ^ (n / 4) / Real.sqrt ((2 : ℝ) ^ n)
          = K * ((2 : ℝ) ^ (n / 4) / Real.sqrt ((2 : ℝ) ^ n)) := by ring
        _ ≤ K * Real.exp (-((n : ℝ) * (Real.log 2 / 4))) := by gcongr
        _ ≤ K * (((r + 1).factorial : ℝ) / ((Real.log 2 / 4) ^ (r + 1) * (n : ℝ) ^ (r + 1))) := by
            gcongr
        _ = (C₁ / 2) / (n : ℝ) ^ (r + 1) := by dsimp only [C₁]; ring
        _ < ((n : ℝ) ^ r)⁻¹ / 2 := by
            rw [pow_succ, ← div_div, div_lt_iff₀ hn_pos, inv_eq_one_div,
              div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ r)]
            have hmul : 1 / (n : ℝ) ^ r / 2 * (n : ℝ) * (n : ℝ) ^ r = (n : ℝ) / 2 := by
              have hne : (n : ℝ) ^ r ≠ 0 := by positivity
              field_simp
            rw [hmul]
            linarith
    have hpart2 : ∃ N₂ : ℕ, ∀ n ≥ N₂, 1 ≤ n →
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) < ((n : ℝ) ^ r)⁻¹ / 2 := by
      obtain ⟨N₂, hN₂⟩ := eventually_razTal_ac0_error_lt 0 (r + 1) 0
      refine ⟨max 2 N₂, fun n hn hn1 ↦ ?_⟩
      have h := hN₂ n ((le_max_right 2 N₂).trans hn) hn1
      simp only [zero_mul, zero_div, zero_add] at h
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 2 N₂).trans hn
      have hinv : ((n : ℝ) ^ (r + 1))⁻¹ ≤ ((n : ℝ) ^ r)⁻¹ / 2 := by
        rw [pow_succ, mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hn2) (by positivity)
      exact h.trans_le hinv
    obtain ⟨N₁, hN₁⟩ := hpart1
    obtain ⟨N₂, hN₂⟩ := hpart2
    refine ⟨max N₁ N₂, fun n hn hn1 ↦ ?_⟩
    have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn) hn1
    have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn) hn1
    linarith
  obtain ⟨N₀, hN₀⟩ := hN_aux
  let B := 8 * k + 40
  have hN_lin : ∃ N₁ : ℕ, ∀ n ≥ N₁, n + k + 10 ≤ 2 ^ (n / B) := by
    refine ⟨(2 * B + k + 10) * B, fun n hn ↦ ?_⟩
    set m := n / B
    have hB_pos : 0 < B := by dsimp only [B]; omega
    have hm_ge : 2 * B + k + 10 ≤ m := (Nat.le_div_iff_mul_le hB_pos).mpr hn
    have h2m : m * m ≤ 2 ^ m := sq_le_two_pow_of_four_le m (by dsimp only [B] at hm_ge; omega)
    have hn_le : n ≤ B * m + B := by
      have hdm : n = B * m + n % B := (Nat.div_add_mod n B).symm
      have hmod : n % B < B := Nat.mod_lt n hB_pos
      omega
    have hm_pos : 1 ≤ m := by dsimp only [B] at hm_ge; omega
    have hlin : B + k + 10 ≤ (B + k + 10) * m := Nat.le_mul_of_pos_right _ hm_pos
    have hmul : (2 * B + k + 10) * m ≤ m * m := Nat.mul_le_mul_right m hm_ge
    calc n + k + 10 ≤ B * m + (B + k + 10) := by omega
      _ ≤ B * m + (B + k + 10) * m := Nat.add_le_add_left hlin _
      _ = (2 * B + k + 10) * m := by ring
      _ ≤ m * m := hmul
      _ ≤ 2 ^ m := h2m
  obtain ⟨N₁, hN₁⟩ := hN_lin
  refine ⟨max N₀ N₁, fun n hn hn1 S ns prog q hlen hbudget hq ↦ ?_⟩
  dsimp only
  have hadv := proposition_PH_advantage_le hn1 S qFlag ns prog q hq
  dsimp only at hadv
  rw [hlen] at hadv
  let s : ℕ := n + ns.sum + k + q + Nat.clog 2 (q + 5) + 5
  set m := n / B
  have h2m_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by norm_num)
  have hclog_le : Nat.clog 2 (q + 5) ≤ q + 5 := clog_two_le (q + 5)
  have hn10 : n + k + 10 ≤ 2 ^ m := hN₁ n ((le_max_right N₀ N₁).trans hn)
  have hs_le : s ≤ 3 * 2 ^ m := by
    dsimp only [s]
    omega
  have h16s : (16 * s + 1 : ℝ) ≤ 50 * (2 : ℝ) ^ m := by
    have hsR : (s : ℝ) ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast hs_le
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_pos
    linarith
  have hs2_le : (s : ℝ) ^ 2 + 1 ≤ 10 * ((2 : ℝ) ^ m) ^ 2 := by
    have hsR : (s : ℝ) ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast hs_le
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_pos
      nlinarith
    have hsq : (s : ℝ) ^ 2 ≤ 9 * ((2 : ℝ) ^ m) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg s) hsR 2
      linarith [show (3 * (2 : ℝ) ^ m) ^ 2 = 9 * ((2 : ℝ) ^ m) ^ 2 by ring]
    linarith
  have hrt_le1 : ((rtVar n : ℝ≥0) : ℝ) ≤ 1 := by
    change (24 * (n : ℝ))⁻¹ ≤ 1
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact inv_le_one_of_one_le₀ (by linarith)
  have hm_exp : m * (2 * k + 10) ≤ n / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    have hbm : B * m ≤ n := Nat.mul_div_le n B
    dsimp only [B] at hbm
    linarith
  have hnum_le : 32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
      ((rtVar n : ℝ≥0) : ℝ) ≤
      32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10 * (2 : ℝ) ^ (n / 4) := by
    have hstep1 : 32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
        ((rtVar n : ℝ≥0) : ℝ) ≤
        32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) := by
      have hnn : 0 ≤ 32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) := by positivity
      nlinarith
    have hpow_main : ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 ≤
        ((50 : ℝ) ^ (k + 4)) ^ 2 * ((2 : ℝ) ^ m) ^ (2 * (k + 4)) := by
      have h1 : ((16 * s + 1 : ℝ) ^ (k + 4)) ≤ (50 * (2 : ℝ) ^ m) ^ (k + 4) :=
        pow_le_pow_left₀ (by positivity) h16s _
      calc ((16 * s + 1 : ℝ) ^ (k + 4)) ^ 2
          ≤ ((50 * (2 : ℝ) ^ m) ^ (k + 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((50 : ℝ) ^ (k + 4)) ^ 2 * ((2 : ℝ) ^ m) ^ (2 * (k + 4)) := by
            rw [mul_pow, mul_pow]
            congr 1
            rw [← pow_mul, mul_comm]
    have hpow_comb :
        ((2 : ℝ) ^ m) ^ (2 * (k + 4)) * ((2 : ℝ) ^ m) ^ 2 ≤ (2 : ℝ) ^ (n / 4) := by
      rw [← pow_add, ← pow_mul]
      have h2k : m * (2 * (k + 4) + 2) = m * (2 * k + 10) := by ring
      rw [h2k]
      exact pow_le_pow_right₀ (by norm_num) hm_exp
    calc 32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) * ((rtVar n : ℝ≥0) : ℝ)
        ≤ 32 * (((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1)) := by linarith
      _ ≤ 32 * ((((50 : ℝ) ^ (k + 4)) ^ 2 * ((2 : ℝ) ^ m) ^ (2 * (k + 4))) *
            (10 * ((2 : ℝ) ^ m) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_main hs2_le (by positivity) (by positivity)) (by norm_num)
      _ = 32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10 *
            (((2 : ℝ) ^ m) ^ (2 * (k + 4)) * ((2 : ℝ) ^ m) ^ 2) := by ring
      _ ≤ 32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10 * (2 : ℝ) ^ (n / 4) := by gcongr
  have h0 := hN₀ n ((le_max_left N₀ N₁).trans hn) hn1
  calc |expectRazTal n _ - expectUniform n _|
      ≤ 32 * ((16 * s + 1) ^ (k + 4) : ℝ) ^ 2 * ((s : ℝ) ^ 2 + 1) *
          ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := hadv
    _ ≤ 32 * ((50 : ℝ) ^ (k + 4)) ^ 2 * 10 * (2 : ℝ) ^ (n / 4) / Real.sqrt ((2 : ℝ) ^ n) +
          8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := by gcongr
    _ < ((n : ℝ) ^ r)⁻¹ := h0

end Papers.arxiv_2604_15248
