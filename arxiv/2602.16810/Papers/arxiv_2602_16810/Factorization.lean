module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16810.SheraliAdams
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factoring Reductions, Sherali-Adams on Reduced Problems, and Herbrandization

This module formalizes Section 5 (`Main.tex:1063-1170`) and Section 6 (`Main.tex:1188-1198`) of
`arXiv:2602.16810`:
* decision-tree `toDNF` partition-of-unity (`eval_juntaToMvPoly_toDNF`) and polynomial composition
  `p ∘ f` (`composeJunta`),
* counter-example reductions (`CounterExampleFormulation`, `def:c_reduc`, `Main.tex:1077-1082`),
* weakening formulations (`IsWeakeningFormulation`, `def:weakening4`, `Main.tex:1084-1092`),
* **Proposition 5.3 (`prop:weaknening_equiv`, `Main.tex:1094-1108`)**: equivalence between
  weakening formulations and `Σ₂`-weakenings,
* reduced problem `R(f, g)` (`ReducedInstance`, `ReducedProblem`, `def:reduced_pb`,
  `Main.tex:1127-1131`),
* **Lemma 5.4 (`lem:factorization`, `Main.tex:1111-1140`)**: factoring any `R`-formulation of `Q`
  into a weakening `Q → P` followed by an augmentable (counter-example) reduction `P → R`,
* **Proposition 5.6 (`prop:SA_proof_reduced_problem`, `Main.tex:1144-1169`)**: lifting a degree-`d'`
  `uSA` refutation of `R` through an `R`-formulation of depth `d` to a degree-`d * (d' + 2)` `uSA`
  refutation of `F_{R(f, g)}` (plus a leaf-filtered variant tracking proof size),
* Herbrandization `Checkable` (`Main.tex:1188-1190`), **Lemma 6.1 (`lem:c_reduc_and_tfnp`,
  `Main.tex:1191-1194`)**, and **Lemma 6.2 (`Main.tex:1196-1198`)**.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL MvPolynomial

/-! ### Decision-Tree `toDNF` Partition-of-Unity and Composition `p ∘ f` -/

private theorem eval_lookup_eq {ι : Type*} [DecidableEq ι] {p : Term ι} {i : ι} {b : Bool}
    (h : p.lookup i = some b) {x : ι → Bool} (hx : p.eval x = true) : x i = b := by
  induction p with
  | nil => simp at h
  | cons l p ih =>
    obtain ⟨j, c⟩ := l
    rw [Term.eval_cons, Bool.and_eq_true] at hx
    rw [List.lookup_cons] at h
    by_cases hji : i = j
    · subst hji
      simp only [BEq.rfl, Option.some.injEq] at h
      simpa [h] using hx.1
    · exact ih (by simpa [beq_eq_false_iff_ne.2 hji] using h) hx.2

/-- Exact polynomial evaluation of `DecisionTree.toDNFAux`: because every input follows a unique
branch of the tree, `juntaToMvPoly (toDNFAux t p)` evaluates without over-counting to
`bitVal ℝ (p.eval x) * bitVal ℝ (t.eval x)`. -/
theorem eval_juntaToMvPoly_toDNFAux {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) (p : Term ι) (x : ι → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly (DecisionTree.toDNFAux t p)) =
      bitVal ℝ (p.eval x) * bitVal ℝ (t.eval x) := by
  induction t generalizing p with
  | leaf b =>
    cases b <;> simp [DecisionTree.toDNFAux, bitVal]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.toDNFAux, DecisionTree.eval_node]
    cases h : p.lookup i with
    | some b =>
      cases b
      · rw [ih₀]
        cases hp : p.eval x
        · simp [bitVal]
        · rw [eval_lookup_eq h hp]; rfl
      · rw [ih₁]
        cases hp : p.eval x
        · simp [bitVal]
        · rw [eval_lookup_eq h hp]; rfl
    | none =>
      rw [juntaToMvPoly_append, map_add, ih₀, ih₁]
      simp only [Term.eval_cons, Literal.eval]
      cases hx : x i <;> simp [bitVal]

/-- Exact polynomial evaluation of `DecisionTree.toDNF`: for every decision tree `t`,
`juntaToMvPoly t.toDNF` computes the indicator `bitVal ℝ (t.eval x)` on `{0, 1}^ι`. -/
theorem eval_juntaToMvPoly_toDNF {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) (x : ι → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly t.toDNF) = bitVal ℝ (t.eval x) := by
  have h := eval_juntaToMvPoly_toDNFAux t [] x
  simpa [DecisionTree.toDNF, bitVal] using h

/-- Upper bound on the number of terms in `DecisionTree.toDNFAux`: at most `2 ^ t.depth`. -/
theorem length_toDNFAux_le {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) (p : Term ι) :
    (DecisionTree.toDNFAux t p).length ≤ 2 ^ t.depth := by
  induction t generalizing p with
  | leaf b => cases b <;> simp [DecisionTree.toDNFAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.toDNFAux, DecisionTree.depth_node]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpow : 2 ^ (max t₀.depth t₁.depth + 1) =
        2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := by
      rw [pow_succ, mul_two]
    cases p.lookup i with
    | some b =>
      cases b
      · exact (ih₀ p).trans (h0.trans (by rw [hpow]; exact Nat.le_add_right _ _))
      · exact (ih₁ p).trans (h1.trans (by rw [hpow]; exact Nat.le_add_right _ _))
    | none =>
      rw [List.length_append, hpow]
      exact Nat.add_le_add ((ih₀ _).trans h0) ((ih₁ _).trans h1)

/-- Number of terms in `t.toDNF` is at most `2 ^ t.depth`. -/
theorem length_toDNF_le {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool) :
    t.toDNF.length ≤ 2 ^ t.depth :=
  length_toDNFAux_le t []

/-- Degree of `t.toDNF` is at most `t.depth`. -/
theorem termsDeg_toDNF_le {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool) :
    termsDeg t.toDNF ≤ t.depth :=
  (termsDeg_le_iff _ _).mpr fun _ hq => length_le_depth_of_mem_toDNF hq

/-- List of all leaf outputs appearing in a decision tree. -/
def treeOutputs {ι α : Type*} : DecisionTree ι α → List α
  | leaf a => [a]
  | node _ l r => treeOutputs l ++ treeOutputs r

/-- Every output computed by `t.eval x` appears in `treeOutputs t`. -/
theorem eval_mem_treeOutputs {ι α : Type*} (t : DecisionTree ι α) (x : ι → Bool) :
    t.eval x ∈ treeOutputs t := by
  induction t with
  | leaf a => simp [treeOutputs]
  | node i l r ihl ihr =>
    simp only [treeOutputs, DecisionTree.eval_node, List.mem_append]
    cases x i
    · exact Or.inl ihl
    · exact Or.inr ihr

/-- `treeOutputs t` has length at most `2 ^ t.depth`. -/
theorem length_treeOutputs_le {ι α : Type*} (t : DecisionTree ι α) :
    (treeOutputs t).length ≤ 2 ^ t.depth := by
  induction t with
  | leaf a => simp [treeOutputs]
  | node i l r ihl ihr =>
    simp only [treeOutputs, List.length_append, DecisionTree.depth_node, pow_succ, mul_two]
    have h0 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h1 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    exact Nat.add_le_add (ihl.trans h0) (ihr.trans h1)

/-- Lift a decision tree along a variable-renaming map `inj : α → γ`. -/
def liftTree {α β γ : Type*} (inj : α → γ) : DecisionTree α β → DecisionTree γ β
  | leaf b => leaf b
  | node i l r => node (inj i) (liftTree inj l) (liftTree inj r)

/-- Evaluating `liftTree inj t` on `x` evaluates `t` on `x ∘ inj`. -/
@[simp] theorem eval_liftTree {α β γ : Type*} (inj : α → γ) (t : DecisionTree α β) (x : γ → Bool) :
    (liftTree inj t).eval x = t.eval (fun i => x (inj i)) := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr =>
    simp only [liftTree, DecisionTree.eval_node]
    cases x (inj i) <;> assumption

/-- `liftTree` preserves decision-tree depth. -/
@[simp] theorem depth_liftTree {α β γ : Type*} (inj : α → γ) (t : DecisionTree α β) :
    (liftTree inj t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr => simp [liftTree, ihl, ihr]

/-- Depth of `t.substitute f` when every tree `f i` has depth at most `d`. -/
theorem depth_substitute_le {α β γ : Type*} (t : DecisionTree α β)
    (f : α → DecisionTree γ Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) :
    (t.substitute f).depth ≤ t.depth * d := by
  induction t with
  | leaf b => simp
  | node i l r ihl ihr =>
    rw [substitute_node]
    refine (depth_bind_le _ _ (d := max l.depth r.depth * d) fun b => ?_).trans ?_
    · cases b
      · exact ihl.trans (Nat.mul_le_mul_right d (le_max_left _ _))
      · exact ihr.trans (Nat.mul_le_mul_right d (le_max_right _ _))
    · have hi := hf i
      simp only [depth_node, Nat.add_mul, one_mul]
      omega

/-- Compose a single literal `l` over `W` with decision trees `f : W → DecisionTree V Bool`. -/
def composeLit {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (l : Literal W) : ConicalJunta V :=
  if l.2 then (f l.1).toDNF else ((f l.1).map not).toDNF

/-- Compose a conjunct `t` over `W` with decision trees `f : W → DecisionTree V Bool`
(`Main.tex:1122`). -/
def composeTerm {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) : Term W → ConicalJunta V
  | [] => [[]]
  | l :: t => juntaMul (composeLit f l) (composeTerm f t)

/-- Compose a conical junta `J` over `W` with decision trees `f : W → DecisionTree V Bool`
(`Main.tex:1122`). -/
def composeJunta {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (J : ConicalJunta W) : ConicalJunta V :=
  J.flatMap (composeTerm f)

/-- `composeJunta` on the empty list is empty. -/
@[simp] theorem composeJunta_nil {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) : composeJunta f [] = [] := by
  simp [composeJunta]

/-- Evaluating `composeLit f l` on `x` equals `bitVal ℝ (l.eval (fun i => (f i).eval x))`. -/
theorem eval_composeLit {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (l : Literal W) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly (composeLit f l)) =
      bitVal ℝ (l.eval fun i => (f i).eval x) := by
  unfold composeLit
  cases hl : l.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_juntaToMvPoly_toDNF, DecisionTree.eval_map]
    simp [Literal.eval, hl]
  · simp only [↓reduceIte]
    rw [eval_juntaToMvPoly_toDNF]
    simp [Literal.eval, hl]

/-- Evaluating `composeTerm f t` on `x` equals `bitVal ℝ (t.eval (fun i => (f i).eval x))`. -/
theorem eval_composeTerm {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (t : Term W) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly (composeTerm f t)) =
      bitVal ℝ (Term.eval (fun i => (f i).eval x) t) := by
  induction t with
  | nil => simp [composeTerm, bitVal]
  | cons l t ih =>
    rw [composeTerm, juntaToMvPoly_mul, map_mul, eval_composeLit, ih, Term.eval_cons]
    cases l.eval (fun i => (f i).eval x) <;>
      cases Term.eval (fun i => (f i).eval x) t <;> simp [bitVal]

/-- Evaluating `composeJunta f J` on `x` equals evaluating `J` on `f(x)` (`Main.tex:1165`). -/
theorem eval_composeJunta {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (J : ConicalJunta W) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly (composeJunta f J)) =
      MvPolynomial.eval (bitPoint fun i => (f i).eval x) (juntaToMvPoly J) := by
  induction J with
  | nil => simp [composeJunta]
  | cons t J ih =>
    simp only [composeJunta, List.flatMap_cons] at ih ⊢
    rw [juntaToMvPoly_append, map_add, eval_composeTerm, ih, juntaToMvPoly_cons, map_add,
      eval_termToMvPoly]

/-- DNF evaluation of `composeJunta f D` agrees with evaluating `D` on `f(x)`. -/
theorem eval_dnf_composeJunta {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) (D : DNF W) (x : V → Bool) :
    DNF.eval x (composeJunta f D) = D.eval (fun i => (f i).eval x) := by
  rw [Bool.eq_iff_iff, ← eval_dnfToMvPoly_nonneg_iff, ← eval_dnfToMvPoly_nonneg_iff,
    dnfToMvPoly_eq, dnfToMvPoly_eq]
  simp only [map_sub, map_one, eval_composeJunta]

/-- Degree bound for `composeLit`. -/
theorem termsDeg_composeLit_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (l : Literal W) :
    termsDeg (composeLit f l) ≤ d := by
  unfold composeLit
  split_ifs
  · exact (termsDeg_toDNF_le _).trans (hf l.1)
  · exact (termsDeg_toDNF_le _).trans (by rw [depth_map]; exact hf l.1)

/-- Degree bound for `composeTerm`: `termsDeg (composeTerm f t) ≤ t.length * d`. -/
theorem termsDeg_composeTerm_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (t : Term W) :
    termsDeg (composeTerm f t) ≤ t.length * d := by
  induction t with
  | nil =>
    rw [composeTerm, termsDeg_le_iff]
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs; simp
  | cons l t ih =>
    rw [composeTerm, List.length_cons, Nat.add_mul, one_mul]
    exact (termsDeg_juntaMul_le _ _).trans
      (by have := termsDeg_composeLit_le f hf l; omega)

/-- Degree bound for `composeJunta`: `termsDeg (composeJunta f J) ≤ termsDeg J * d`. -/
theorem termsDeg_composeJunta_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (J : ConicalJunta W) :
    termsDeg (composeJunta f J) ≤ termsDeg J * d := by
  rw [termsDeg_le_iff]
  intro u hu
  obtain ⟨t, htJ, hut⟩ := List.mem_flatMap.mp hu
  have h1 := (termsDeg_le_iff _ _).mp (termsDeg_composeTerm_le f hf t) u hut
  exact h1.trans (Nat.mul_le_mul_right d (length_le_termsDeg htJ))

/-- Length of `juntaMul`. -/
theorem length_juntaMul {V : Type*} (J₁ J₂ : ConicalJunta V) :
    (juntaMul J₁ J₂).length = J₁.length * J₂.length := by
  induction J₁ with
  | nil => simp
  | cons t₁ J₁ ih =>
    rw [juntaMul_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul,
      one_mul]
    omega

/-- Length bound for `composeLit`. -/
theorem length_composeLit_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (l : Literal W) :
    (composeLit f l).length ≤ 2 ^ d := by
  unfold composeLit
  split_ifs
  · exact (length_toDNF_le _).trans (Nat.pow_le_pow_right (by omega) (hf l.1))
  · exact (length_toDNF_le _).trans
      (by rw [depth_map]; exact Nat.pow_le_pow_right (by omega) (hf l.1))

/-- Length bound for `composeTerm`: `(composeTerm f t).length ≤ 2 ^ (t.length * d)`. -/
theorem length_composeTerm_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (t : Term W) :
    (composeTerm f t).length ≤ 2 ^ (t.length * d) := by
  induction t with
  | nil => simp [composeTerm]
  | cons l t ih =>
    rw [composeTerm, length_juntaMul, List.length_cons, Nat.add_mul, one_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul ih (length_composeLit_le f hf l)

/-- Length bound for `composeJunta`. -/
theorem length_composeJunta_le {V W : Type*} [DecidableEq V]
    (f : W → DecisionTree V Bool) {d : ℕ} (hf : ∀ i, (f i).depth ≤ d) (J : ConicalJunta W) :
    (composeJunta f J).length ≤ J.length * 2 ^ (termsDeg J * d) := by
  have haux : ∀ L : ConicalJunta W, (∀ t ∈ L, t.length ≤ termsDeg J) →
      (composeJunta f L).length ≤ L.length * 2 ^ (termsDeg J * d) := by
    intro L hL
    induction L with
    | nil => simp [composeJunta]
    | cons t L ih =>
      simp only [composeJunta, List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, one_mul] at ih ⊢
      have h1 : (composeTerm f t).length ≤ 2 ^ (termsDeg J * d) :=
        (length_composeTerm_le f hf t).trans
          (Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right d (hL t List.mem_cons_self)))
      have h2 := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      omega
  exact haux J fun t ht => length_le_termsDeg ht

/-! ### Counter-Example Reductions (`def:c_reduc`) and Weakenings (`def:weakening4`) -/

/-- A counter-example `R`-formulation of `Q` (`def:c_reduc`, `Main.tex:1077-1082`): an
`R`-formulation `(f, g)` together with counter-example maps `h b z` translating `Q`-witnesses back
to `R`-witnesses. -/
structure CounterExampleFormulation (Q R : Sigma2SearchInstance) where
  /-- Input translation trees `f_i : {0,1}^{Q.Var} → {0,1}`. -/
  f : R.Var → DecisionTree Q.Var Bool
  /-- Output translation trees `g_b : {0,1}^{Q.Var} → Q.Out`. -/
  g : R.Out → DecisionTree Q.Var Q.Out
  /-- Counter-example translation trees `h_{b, z} : {0,1}^{Q.Var} → R.Wit`. -/
  h : R.Out → Q.Wit → DecisionTree Q.Var R.Wit
  /-- Counter-example soundness: `R(f(x), b; h_{b,z}(x)) → Q(x, g_b(x); z)`. -/
  counter_correct : ∀ (x : Q.Var → Bool) (b : R.Out) (z : Q.Wit),
    R.check (fun i => (f i).eval x) b ((h b z).eval x) → Q.check x ((g b).eval x) z

/-- Every counter-example formulation induces an ordinary `Formulation`. -/
@[expose] def CounterExampleFormulation.toFormulation {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) : Formulation Q.toQuerySearch R.toQuerySearch where
  f := ce.f
  g := ce.g
  correct x b hb z := ce.counter_correct x b z (hb ((ce.h b z).eval x))

/-- Depth of a counter-example formulation: maximum depth across `f`, `g`, and `h`. -/
def CounterExampleFormulation.depth {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) : ℕ :=
  max (max (Finset.univ.sup fun i => (ce.f i).depth)
           (Finset.univ.sup fun b => (ce.g b).depth))
      (Finset.univ.sup fun p : R.Out × Q.Wit => (ce.h p.1 p.2).depth)

/-- Depth bounds for `ce.f`, `ce.g`, and `ce.h`. -/
theorem CounterExampleFormulation.depth_f_le {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) (i : R.Var) : (ce.f i).depth ≤ ce.depth :=
  (Finset.le_sup (f := fun j => (ce.f j).depth) (Finset.mem_univ i)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

theorem CounterExampleFormulation.depth_g_le {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) (b : R.Out) : (ce.g b).depth ≤ ce.depth :=
  (Finset.le_sup (f := fun o => (ce.g o).depth) (Finset.mem_univ b)).trans
    ((le_max_right _ _).trans (le_max_left _ _))

theorem CounterExampleFormulation.depth_h_le {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) (b : R.Out) (z : Q.Wit) : (ce.h b z).depth ≤ ce.depth :=
  (Finset.le_sup (f := fun p : R.Out × Q.Wit => (ce.h p.1 p.2).depth)
    (Finset.mem_univ (b, z))).trans (le_max_right _ _)

/-- Size `|R.Var|` of a counter-example formulation. -/
@[expose] def CounterExampleFormulation.size {Q R : Sigma2SearchInstance}
    (_ce : CounterExampleFormulation Q R) : ℕ :=
  Fintype.card R.Var

/-- Complexity `logLen size + depth` of a counter-example formulation. -/
@[expose] def CounterExampleFormulation.complexity {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) : ℕ :=
  logLen ce.size + ce.depth

/-- Efficient counter-example reducibility between `TFΣ₂^{dt}` problems (`Main.tex:1193`). -/
@[expose] def CounterExampleReducible (Q R : Sigma2SearchProblem) : Prop :=
  ∃ C k : ℕ, ∀ n, ∃ m, ∃ ce : CounterExampleFormulation (Q.inst n) (R.inst m),
    ce.complexity ≤ C * (logLen (Q.inputCard n)) ^ k

/-- An `R`-formulation `red` of `Q` is augmentable (`Main.tex:1081`) if it extends to a
counter-example formulation without increasing depth. -/
@[expose] def IsAugmentable {Q R : Sigma2SearchInstance}
    (red : Formulation Q.toQuerySearch R.toQuerySearch) : Prop :=
  ∃ ce : CounterExampleFormulation Q R, ce.toFormulation = red ∧ ce.depth ≤ red.depth

/-- A weakening formulation from `Q` to `R` on the same variable set (`def:weakening4`,
`Main.tex:1084-1092`): `f` is the identity and each `g_b` is a constant leaf. -/
@[expose] def IsWeakeningFormulation {Q R : Sigma2SearchInstance} (hVar : Q.Var = R.Var)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) : Prop :=
  (∀ i : Q.Var, (red.f : R.Var → DecisionTree Q.Var Bool) (cast hVar i) =
      node i (leaf false) (leaf true)) ∧
    (∀ b : R.Out, ∃ y : Q.Out, (red.g : R.Out → DecisionTree Q.Var Q.Out) b = leaf y)

/-- Sequence-level weakening relation between `TFΣ₂^{dt}` problems sharing input spaces. -/
@[expose] def IsProblemWeakening (Q P : Sigma2SearchProblem) : Prop :=
  ∀ n, ∃ hVar : (Q.inst n).Var = (P.inst n).Var,
    ∃ red : Formulation (Q.inst n).toQuerySearch (P.inst n).toQuerySearch,
      IsWeakeningFormulation hVar red

/-- **Proposition 5.3 (`prop:weaknening_equiv`, `Main.tex:1094-1108`)** (instance level):
On the same input space (`Q.Var = R.Var`), there exists a weakening formulation from `Q` to `R`
iff `F_R` is a `Σ₂`-weakening of `F_Q`. -/
theorem prop_weakeningEquiv_inst (Q R : Sigma2SearchInstance) (hVar : Q.Var = R.Var) :
    (∃ red : Formulation Q.toQuerySearch R.toQuerySearch, IsWeakeningFormulation hVar red) ↔
      IsSigma2Weakening Q.toFormula (hVar ▸ R.toFormula) := by
  cases Q with
  | @mk VQ OQ WQ iFV1 iDV1 iFO1 iDO1 iFW1 iDW1 iNW1 vQ tQ =>
    cases R with
    | @mk VR OR WR iFV2 iDV2 iFO2 iDO2 iFW2 iDW2 iNW2 vR tR =>
      dsimp only at hVar
      subst hVar
      let Q : Sigma2SearchInstance :=
        @Sigma2SearchInstance.mk VQ OQ WQ iFV1 iDV1 iFO1 iDO1 iFW1 iDW1 iNW1 vQ tQ
      let R : Sigma2SearchInstance :=
        @Sigma2SearchInstance.mk VQ OR WR iFV2 iDV2 iFO2 iDO2 iFW2 iDW2 iNW2 vR tR
      change (∃ red : Formulation Q.toQuerySearch R.toQuerySearch,
          IsWeakeningFormulation (Q := Q) (R := R) rfl red) ↔
        IsSigma2Weakening Q.toFormula R.toFormula
      constructor
      · rintro ⟨red, hf, hg⟩ D' hD'
        rw [Sigma2SearchInstance.mem_toFormula_iff] at hD'
        obtain ⟨b, rfl⟩ := hD'
        obtain ⟨y, hy⟩ := hg b
        refine ⟨Q.axiomDNF y,
          List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), rfl⟩,
          fun x hx => ?_⟩
        by_contra hfalse
        have hRb : (R.axiomDNF b).eval x = false := by
          cases h : (R.axiomDNF b).eval x
          · rfl
          · exact (hfalse h).elim
        have hRrel : R.rel x b := (R.eval_axiomDNF_eq_false_iff b x).mp hRb
        let f' : R.Var → DecisionTree Q.Var Bool := red.f
        let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
        have hf_eval : (fun i : VQ => (f' i).eval x) = x := by
          funext i
          have hfi : f' i = node i (leaf false) (leaf true) := hf i
          rw [hfi, DecisionTree.eval_node]
          cases x i <;> rfl
        have hQrel : Q.rel x y := by
          have hc : Q.rel x ((g' b).eval x) := red.correct x b
            (by change R.rel (fun i => (f' i).eval x) b; rwa [hf_eval])
          have hgb : g' b = leaf y := hy
          rwa [hgb, DecisionTree.eval_leaf] at hc
        have hQf : (Q.axiomDNF y).eval x = false := (Q.eval_axiomDNF_eq_false_iff y x).mpr hQrel
        rw [hQf] at hx
        exact Bool.false_ne_true hx
      · intro hS2
        have hex : ∀ b : R.Out, ∃ y : Q.Out, IsWeakening (Q.axiomDNF y) (R.axiomDNF b) := by
          intro b
          have hb_mem : R.axiomDNF b ∈ R.toFormula :=
            List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
          obtain ⟨D, hD, hW⟩ := hS2 (R.axiomDNF b) hb_mem
          rw [Sigma2SearchInstance.mem_toFormula_iff] at hD
          obtain ⟨y, rfl⟩ := hD
          exact ⟨y, hW⟩
        choose g_out hg_out using hex
        refine ⟨{
          f := fun i => node i (leaf false) (leaf true)
          g := fun b => leaf (g_out b)
          correct := fun x b hb => by
            let x' : VQ → Bool := x
            have hf_eval : (fun i : VQ => (node i (leaf false) (leaf true)).eval x') = x' := by
              funext i; cases hxi : x' i <;> simp [hxi]
            have hRrel : R.rel x' b := by
              change R.rel (fun i => (node i (leaf false) (leaf true)).eval x') b at hb
              rwa [hf_eval] at hb
            have hRf : (R.axiomDNF b).eval x' = false :=
              (R.eval_axiomDNF_eq_false_iff b x').mpr hRrel
            have hQf : (Q.axiomDNF (g_out b)).eval x' = false := by
              cases h : (Q.axiomDNF (g_out b)).eval x'
              · rfl
              · have hRt := hg_out b x' h
                rw [hRf] at hRt
                exact (Bool.false_ne_true hRt).elim
            exact (Q.eval_axiomDNF_eq_false_iff (g_out b) x').mp hQf
        }, fun _ => rfl, fun b => ⟨g_out b, rfl⟩⟩

/-- **Proposition 5.3 (`prop:weaknening_equiv`, `Main.tex:1094-1108`)**: Sequence-level equivalence
between weakening formulations `Q → R` and pointwise `Σ₂`-weakenings `F_{R_n}` of `F_{Q_n}`. -/
theorem prop_weakeningEquiv (Q R : Sigma2SearchProblem)
    (hVar : ∀ n, (Q.inst n).Var = (R.inst n).Var) :
    (∀ n, ∃ red : Formulation (Q.inst n).toQuerySearch (R.inst n).toQuerySearch,
        IsWeakeningFormulation (hVar n) red) ↔
      (∀ n, IsSigma2Weakening (Q.inst n).toFormula (hVar n ▸ (R.inst n).toFormula)) :=
  forall_congr' fun n => prop_weakeningEquiv_inst (Q.inst n) (R.inst n) (hVar n)

/-! ### Reduced Problem `R(f, g)` (`def:reduced_pb`) and Factorization (`lem:factorization`) -/

/-- The reduced problem instance `R(f, g)` (`def:reduced_pb`, `Main.tex:1127-1131`):
`R(f, g)(x, (y, b); c) ↔ g_b(x) = y ∧ R(f(x), b; c)`. -/
@[expose] def ReducedInstance (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) : Sigma2SearchInstance where
  Var := Q.Var
  Out := Q.Out × R.Out
  Wit := R.Wit
  verifier yb c :=
    let f' : R.Var → DecisionTree Q.Var Bool := red.f
    let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    (g' yb.2).bind fun y' =>
      if y' = yb.1 then (R.verifier yb.2 c).substitute f' else leaf false
  total x := by
    let x' : Q.Var → Bool := x
    let f' : R.Var → DecisionTree Q.Var Bool := red.f
    let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    obtain ⟨b, hb⟩ := R.total (fun i => (f' i).eval x')
    refine ⟨((g' b).eval x', b), fun c => ?_⟩
    change ((g' b).bind fun y' =>
      if y' = (g' b).eval x' then (R.verifier b c).substitute f' else leaf false).eval x' = true
    rw [DecisionTree.eval_bind]
    simp only [ite_true, DecisionTree.eval_substitute]
    exact hb c

/-- Characterization of `ReducedInstance.check`. -/
theorem reducedInstance_check_iff (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch)
    (x : Q.Var → Bool) (y : Q.Out) (b : R.Out) (c : R.Wit) :
    (ReducedInstance Q R red).check x (y, b) c ↔
      ((red.g : R.Out → DecisionTree Q.Var Q.Out) b).eval x = y ∧
        R.check (fun i => ((red.f : R.Var → DecisionTree Q.Var Bool) i).eval x) b c := by
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  change ((g' b).bind fun y' =>
      if y' = y then (R.verifier b c).substitute f' else leaf false).eval x = true ↔
    (g' b).eval x = y ∧ (R.verifier b c).eval (fun i => (f' i).eval x) = true
  rw [DecisionTree.eval_bind]
  by_cases hgy : (g' b).eval x = y
  · simp [hgy, DecisionTree.eval_substitute]
  · simp [hgy]

/-- Sequence of reduced problem instances `R(f, g)` for a sequence of formulations. -/
@[expose] def ReducedProblem (Q R : Sigma2SearchProblem) (s : ℕ → ℕ)
    (red : ∀ n, Formulation (Q.inst n).toQuerySearch (R.inst (s n)).toQuerySearch) :
    Sigma2SearchProblem where
  inst n := ReducedInstance (Q.inst n) (R.inst (s n)) (red n)

/-- If `Q, R ∈ TFΣ₂^{dt}` and `(s, red)` is an efficient `R`-formulation of `Q`, then the reduced
problem `R(f, g)` belongs to `TFΣ₂^{dt}` (`Main.tex:1113`). -/
theorem reducedProblem_inTFSigma2 {Q R : Sigma2SearchProblem} (hQ : InTFSigma2 Q)
    (hR : InTFSigma2 R) (s : ℕ → ℕ)
    (red : ∀ n, Formulation (Q.inst n).toQuerySearch (R.inst (s n)).toQuerySearch)
    (hred : PolyLogBound Q.inputCard fun n => (red n).complexity) :
    InTFSigma2 (ReducedProblem Q R s red) := by
  have hcard_eq : (ReducedProblem Q R s red).inputCard = Q.inputCard := by
    funext n
    exact Fintype.card_congr (Equiv.refl (Q.inst n).Var)
  have hlogR : PolyLogBound Q.inputCard fun n => logLen (R.inputCard (s n)) :=
    hred.of_le fun n => by
      have hsz : (red n).size = R.inputCard (s n) := Fintype.card_congr (Equiv.refl _)
      rw [← hsz]
      exact (red n).logLen_size_le_complexity
  have hdep : PolyLogBound Q.inputCard fun n => (red n).depth :=
    hred.of_le fun n => (red n).depth_le_complexity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard_eq]
    have hRdep : PolyLogBound Q.inputCard fun n => (R.inst (s n)).maxVerifierDepth :=
      hR.1.comp_quasipoly hlogR
    exact (hdep.add (hRdep.mul hdep)).of_le fun n => Finset.sup_le fun p _ => by
      let f' : (R.inst (s n)).Var → DecisionTree (Q.inst n).Var Bool := (red n).f
      let g' : (R.inst (s n)).Out → DecisionTree (Q.inst n).Var (Q.inst n).Out := (red n).g
      rcases p with ⟨⟨y, b⟩, c⟩
      change ((g' b).bind fun y' =>
        if y' = y then ((R.inst (s n)).verifier b c).substitute f' else leaf false).depth ≤
        (red n).depth + (R.inst (s n)).maxVerifierDepth * (red n).depth
      refine (depth_bind_le _ _ (d := (R.inst (s n)).maxVerifierDepth * (red n).depth)
        fun y' => ?_).trans (Nat.add_le_add_right ((red n).depth_g_le b) _)
      split_ifs
      · exact (depth_substitute_le _ _ fun i => (red n).depth_f_le i).trans
          (Nat.mul_le_mul_right _ ((R.inst (s n)).depth_verifier_le b c))
      · exact Nat.zero_le _
  · rw [hcard_eq]
    exact (hR.2.1.comp_quasipoly hlogR).of_le fun n => by
      change Nat.clog 2 (Fintype.card (R.inst (s n)).Wit + 1) ≤
        Nat.clog 2 (Fintype.card (R.inst (s n)).Wit + 1)
      exact le_rfl
  · rw [hcard_eq]
    have hRout : PolyLogBound Q.inputCard fun n => logLen (Fintype.card (R.inst (s n)).Out) :=
      hR.2.2.comp_quasipoly hlogR
    exact (hQ.2.2.add hRout).of_le fun n => by
      have hcardO : Fintype.card ((ReducedProblem Q R s red).inst n).Out =
          Fintype.card (Q.inst n).Out * Fintype.card (R.inst (s n)).Out :=
        (Fintype.card_congr (Equiv.refl ((Q.inst n).Out × (R.inst (s n)).Out))).trans
          (Fintype.card_prod _ _)
      rw [hcardO]
      exact logLen_mul_le _ _

/-- The weakening step `Q → R(f, g)` in Lemma 5.4 (`Main.tex:1136-1137`). -/
def factorizationWeakening (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) :
    Formulation Q.toQuerySearch (ReducedInstance Q R red).toQuerySearch where
  f i := node i (leaf false) (leaf true)
  g yb := leaf yb.1
  correct x yb hyb := by
    let x' : Q.Var → Bool := x
    let yb' : Q.Out × R.Out := yb
    have hf_eval : (fun i : Q.Var => (node i (leaf false) (leaf true)).eval x') = x' := by
      funext i; cases hxi : x' i <;> simp [hxi]
    have hP : ∀ c : R.Wit, (ReducedInstance Q R red).check x' yb' c := fun c => by
      have hc : (ReducedInstance Q R red).check
          (fun i : Q.Var => (node i (leaf false) (leaf true)).eval x') yb' c := hyb c
      rwa [hf_eval] at hc
    have hRrel : R.rel (fun i => ((red.f : R.Var → DecisionTree Q.Var Bool) i).eval x') yb'.2 :=
      fun c => ((reducedInstance_check_iff Q R red x' yb'.1 yb'.2 c).mp (hP c)).2
    have hQ : Q.rel x' (((red.g : R.Out → DecisionTree Q.Var Q.Out) yb'.2).eval x') :=
      red.correct x' yb'.2 hRrel
    obtain ⟨c₀⟩ := R.instNonemptyWit
    have hgy : ((red.g : R.Out → DecisionTree Q.Var Q.Out) yb'.2).eval x' = yb'.1 :=
      ((reducedInstance_check_iff Q R red x' yb'.1 yb'.2 c₀).mp (hP c₀)).1
    rw [hgy] at hQ
    exact hQ

/-- The counter-example reduction `R(f, g) → R` in Lemma 5.4 (`Main.tex:1139`). -/
def factorizationCounterExample (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) :
    CounterExampleFormulation (ReducedInstance Q R red) R where
  f := (red.f : R.Var → DecisionTree Q.Var Bool)
  g b := ((red.g : R.Out → DecisionTree Q.Var Q.Out) b).map fun y => (y, b)
  h _ c := leaf c
  counter_correct x b c hcheck := by
    let x' : Q.Var → Bool := x
    let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    change (ReducedInstance Q R red).check x' (((g' b).map fun y => (y, b)).eval x') c
    rw [DecisionTree.eval_map]
    exact (reducedInstance_check_iff Q R red x' ((g' b).eval x') b c).mpr ⟨rfl, hcheck⟩

/-- Depth of `factorizationCounterExample` is at most `red.depth`. -/
theorem depth_factorizationCounterExample_le (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) :
    (factorizationCounterExample Q R red).depth ≤ red.depth := by
  unfold CounterExampleFormulation.depth
  refine max_le (max_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun b _ => ?_))
    (Finset.sup_le fun _ _ => Nat.zero_le _)
  · exact red.depth_f_le i
  · let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    change ((g' b).map fun y => (y, b)).depth ≤ red.depth
    rw [depth_map]
    exact red.depth_g_le b

/-- **Lemma 5.4 (`lem:factorization`, `Main.tex:1111-1140`)**: Any efficient `R`-formulation
`(s, red)` of `Q` (with `Q, R ∈ TFΣ₂^{dt}`) factors through `P = R(f, g) ∈ TFΣ₂^{dt}` into a
weakening `Q → P` and an efficient augmentable (counter-example) reduction `P → R` whose composition
computes the exact same input and output maps as `(s, red)`. -/
theorem lem_factorization {Q R : Sigma2SearchProblem} (hQ : InTFSigma2 Q) (hR : InTFSigma2 R)
    (s : ℕ → ℕ) (red : ∀ n, Formulation (Q.inst n).toQuerySearch (R.inst (s n)).toQuerySearch)
    (hred : PolyLogBound Q.inputCard fun n => (red n).complexity) :
    ∃ P : Sigma2SearchProblem,
      InTFSigma2 P ∧
      IsProblemWeakening Q P ∧
      CounterExampleReducible P R ∧
      (∀ n, ∃ hVar : (Q.inst n).Var = (P.inst n).Var,
        ∃ w : Formulation (Q.inst n).toQuerySearch (P.inst n).toQuerySearch,
        ∃ r : Formulation (P.inst n).toQuerySearch (R.inst (s n)).toQuerySearch,
          IsWeakeningFormulation hVar w ∧
          IsAugmentable r ∧
          r.complexity ≤ (red n).complexity ∧
          (∀ i x, ((w.comp r).f i).eval x = ((red n).f i).eval x) ∧
          (∀ b x, ((w.comp r).g b).eval x = ((red n).g b).eval x)) := by
  let P := ReducedProblem Q R s red
  have hPin : InTFSigma2 P := reducedProblem_inTFSigma2 hQ hR s red hred
  have hWeak : IsProblemWeakening Q P := fun n =>
    ⟨rfl, factorizationWeakening (Q.inst n) (R.inst (s n)) (red n),
      fun _ => rfl, fun yb => ⟨yb.1, rfl⟩⟩
  have hCE : CounterExampleReducible P R := by
    obtain ⟨C, k, hC⟩ := hred
    refine ⟨C, k, fun n => ⟨s n, factorizationCounterExample (Q.inst n) (R.inst (s n)) (red n), ?_⟩⟩
    have hcardP : P.inputCard n = Q.inputCard n := Fintype.card_congr (Equiv.refl _)
    have hsz : (factorizationCounterExample (Q.inst n) (R.inst (s n)) (red n)).size =
        (red n).size := Fintype.card_congr (Equiv.refl _)
    have hd := depth_factorizationCounterExample_le (Q.inst n) (R.inst (s n)) (red n)
    have hcn := (red n).logLen_size_add_depth_le.trans (hC n)
    change logLen (factorizationCounterExample (Q.inst n) (R.inst (s n)) (red n)).size +
        (factorizationCounterExample (Q.inst n) (R.inst (s n)) (red n)).depth ≤
      C * (logLen (P.inputCard n)) ^ k
    rw [hcardP, hsz]
    omega
  refine ⟨P, hPin, hWeak, hCE, fun n => ?_⟩
  let w : Formulation (Q.inst n).toQuerySearch (P.inst n).toQuerySearch :=
    factorizationWeakening (Q.inst n) (R.inst (s n)) (red n)
  let ce : CounterExampleFormulation (P.inst n) (R.inst (s n)) :=
    factorizationCounterExample (Q.inst n) (R.inst (s n)) (red n)
  have hdep_eq : ce.toFormulation.depth = (red n).depth := by
    refine le_antisymm ?_ ?_
    · rw [Formulation.depth_le_iff]
      refine ⟨fun i => (red n).depth_f_le i, fun b => ?_⟩
      let g' : (R.inst (s n)).Out → DecisionTree (Q.inst n).Var (Q.inst n).Out := (red n).g
      change ((g' b).map fun y => (y, b)).depth ≤ (red n).depth
      rw [depth_map]
      exact (red n).depth_g_le b
    · rw [Formulation.depth_le_iff]
      refine ⟨fun i => ce.toFormulation.depth_f_le i, fun b => ?_⟩
      let g' : (R.inst (s n)).Out → DecisionTree (Q.inst n).Var (Q.inst n).Out := (red n).g
      have h := ce.toFormulation.depth_g_le b
      change ((g' b).map fun y => (y, b)).depth ≤ ce.toFormulation.depth at h
      rwa [depth_map] at h
  refine ⟨rfl, w, ce.toFormulation, ⟨fun _ => rfl, fun yb => ⟨yb.1, rfl⟩⟩,
    ⟨ce, rfl, hdep_eq ▸ depth_factorizationCounterExample_le _ _ _⟩, ?_, ?_, ?_⟩
  · have hsz_eq : ce.toFormulation.size = (red n).size := Fintype.card_congr (Equiv.refl _)
    change logLen ce.toFormulation.size + ce.toFormulation.depth ≤
      logLen (red n).size + (red n).depth
    rw [hsz_eq, hdep_eq]
  · intro i x
    rw [Formulation.comp_f, DecisionTree.eval_substitute]
    let x' : (P.inst n).toQuerySearch.Var → Bool := x
    have hvar : (fun j : (P.inst n).toQuerySearch.Var => (w.f j).eval x') = x' := by
      funext j
      change (node j (leaf false) (leaf true)).eval x' = x' j
      rw [DecisionTree.eval_node]
      cases x' j <;> rfl
    change ((red n).f i).eval (fun j : (P.inst n).toQuerySearch.Var => (w.f j).eval x') =
      ((red n).f i).eval x'
    rw [hvar]
  · intro b x
    rw [Formulation.comp_g, DecisionTree.eval_bind, DecisionTree.eval_substitute]
    let x' : (P.inst n).toQuerySearch.Var → Bool := x
    have hvar : (fun j : (P.inst n).toQuerySearch.Var => (w.f j).eval x') = x' := by
      funext j
      change (node j (leaf false) (leaf true)).eval x' = x' j
      rw [DecisionTree.eval_node]
      cases x' j <;> rfl
    change (w.g ((((red n).g b).map fun y => (y, b)).eval
        (fun j : (P.inst n).toQuerySearch.Var => (w.f j).eval x'))).eval x' =
      ((red n).g b).eval x'
    rw [hvar, DecisionTree.eval_map]
    rfl

/-! ### Sherali-Adams Refutation of the Reduced Formula (`prop:SA_proof_reduced_problem`) -/

/-- The reduced-problem axiom DNF `Ḡ_{b,y}(x) ∨ (D_b ∘ f)(x)` (`Main.tex:1130, 1152`). -/
noncomputable def reducedAxiomDNF (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) (y : Q.Out) (b : R.Out) : DNF Q.Var :=
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  (((g' b).map fun y' => decide (y' ≠ y)).toDNF) ++ composeJunta f' (R.axiomDNF b)

/-- Every reduced-problem axiom `reducedAxiomDNF Q R red y b` weakens `Q.axiomDNF y`
(`Main.tex:1137`). -/
theorem reducedAxiomDNF_isWeakening (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) (y : Q.Out) (b : R.Out) :
    IsWeakening (Q.axiomDNF y) (reducedAxiomDNF Q R red y b) := by
  intro x hx
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  change DNF.eval x ((((g' b).map fun y' => decide (y' ≠ y)).toDNF) ++
    composeJunta f' (R.axiomDNF b)) = true
  rw [DNF.eval_append, eval_toDNF, DecisionTree.eval_map, eval_dnf_composeJunta,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases hgy : (g' b).eval x = y
  · right
    by_contra hRf
    have hRfalse : (R.axiomDNF b).eval (fun i => (f' i).eval x) = false := by
      cases h : (R.axiomDNF b).eval (fun i => (f' i).eval x)
      · rfl
      · exact (hRf h).elim
    have hRrel : R.rel (fun i => (f' i).eval x) b :=
      (R.eval_axiomDNF_eq_false_iff b _).mp hRfalse
    have hQrel : Q.rel x y := by
      have hc : Q.rel x ((g' b).eval x) := red.correct x b hRrel
      rwa [hgy] at hc
    have hQf := (Q.eval_axiomDNF_eq_false_iff y x).mpr hQrel
    rw [hQf] at hx
    exact Bool.false_ne_true hx
  · exact Or.inl hgy

/-- Pointwise evaluation of `reducedAxiomDNF` agrees with `(ReducedInstance Q R red).axiomDNF`. -/
theorem eval_reducedAxiomDNF_eq_reducedInstance (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) (y : Q.Out) (b : R.Out) (x : Q.Var → Bool) :
    (reducedAxiomDNF Q R red y b).eval x =
      ((ReducedInstance Q R red).axiomDNF (y, b)).eval x := by
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  let yb : (ReducedInstance Q R red).Out := (y, b)
  let x' : (ReducedInstance Q R red).Var → Bool := x
  change DNF.eval x ((((g' b).map fun y' => decide (y' ≠ y)).toDNF) ++
      composeJunta f' (R.axiomDNF b)) =
    ((ReducedInstance Q R red).axiomDNF yb).eval x'
  rw [Bool.eq_iff_iff, DNF.eval_append, eval_toDNF, DecisionTree.eval_map,
    eval_dnf_composeJunta, Bool.or_eq_true, decide_eq_true_eq]
  rw [Sigma2SearchInstance.eval_axiomDNF_eq_true_iff,
    Sigma2SearchInstance.eval_axiomDNF_eq_true_iff]
  constructor
  · rintro (hne | ⟨c, hc⟩)
    · obtain ⟨c₀⟩ := R.instNonemptyWit
      refine ⟨c₀, ?_⟩
      change ((g' b).bind fun y' =>
        if y' = y then (R.verifier b c₀).substitute f' else leaf false).eval x = false
      simp [DecisionTree.eval_bind, hne]
    · refine ⟨c, ?_⟩
      change ((g' b).bind fun y' =>
        if y' = y then (R.verifier b c).substitute f' else leaf false).eval x = false
      rw [DecisionTree.eval_bind]
      split_ifs with hgy
      · simpa [DecisionTree.eval_substitute] using hc
      · rfl
  · rintro ⟨c, hc⟩
    change ((g' b).bind fun y' =>
      if y' = y then (R.verifier b c).substitute f' else leaf false).eval x = false at hc
    rw [DecisionTree.eval_bind] at hc
    by_cases hgy : (g' b).eval x = y
    · right
      refine ⟨c, ?_⟩
      simp only [hgy, ite_true, DecisionTree.eval_substitute] at hc
      exact hc
    · exact Or.inl hgy

/-- Degree bound for `reducedAxiomDNF Q R red y b`. -/
theorem termsDeg_reducedAxiomDNF_le (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) (y : Q.Out) (b : R.Out) :
    termsDeg (reducedAxiomDNF Q R red y b) ≤
      max red.depth (termsDeg (R.axiomDNF b) * red.depth) := by
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  rw [termsDeg_le_iff]
  intro t ht
  change t ∈ (((g' b).map fun y' => decide (y' ≠ y)).toDNF) ++ composeJunta f' (R.axiomDNF b) at ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · have h1 := length_le_depth_of_mem_toDNF ht
    rw [depth_map] at h1
    exact (h1.trans (red.depth_g_le b)).trans (le_max_left _ _)
  · have h1 := (termsDeg_le_iff _ _).mp
      (termsDeg_composeJunta_le f' (fun i => red.depth_f_le i) (R.axiomDNF b)) t ht
    exact h1.trans (le_max_right _ _)

/-- The full reduced formula `F_{R(f, g)}` (`Main.tex:1130`), with one axiom per `(y, b)`. -/
noncomputable def reducedFormula (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) : List (DNF Q.Var) :=
  (Finset.univ : Finset (Q.Out × R.Out)).toList.map fun p => reducedAxiomDNF Q R red p.1 p.2

/-- Leaf-filtered active reduced formula retaining only `(y, b)` with `y` at a leaf of `red.g b`. -/
noncomputable def reducedFormulaActive (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) : List (DNF Q.Var) :=
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  ((Finset.univ : Finset R.Out).toList.flatMap fun b =>
    (treeOutputs (g' b)).dedup.map fun y => (y, b)).map
      fun p => reducedAxiomDNF Q R red p.1 p.2

/-- Both `reducedFormula` and `reducedFormulaActive` are `Σ₂`-weakenings of `Q.toFormula`. -/
theorem reducedFormula_isSigma2Weakening (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) :
    IsSigma2Weakening Q.toFormula (reducedFormula Q R red) := by
  intro D' hD'
  simp only [reducedFormula, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hD'
  obtain ⟨⟨y, b⟩, rfl⟩ := hD'
  exact ⟨Q.axiomDNF y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), rfl⟩,
    reducedAxiomDNF_isWeakening Q R red y b⟩

theorem reducedFormulaActive_isSigma2Weakening (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) :
    IsSigma2Weakening Q.toFormula (reducedFormulaActive Q R red) := by
  intro D' hD'
  simp only [reducedFormulaActive, List.mem_map] at hD'
  obtain ⟨⟨y, b⟩, _, rfl⟩ := hD'
  exact ⟨Q.axiomDNF y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), rfl⟩,
    reducedAxiomDNF_isWeakening Q R red y b⟩

/-- Helper index of `b : R.Out` inside `R.toFormula`. -/
private noncomputable def outIdx (R : Sigma2SearchInstance) (b : R.Out) : Fin R.toFormula.length :=
  ⟨(Finset.univ : Finset R.Out).toList.idxOf b, by
    rw [Sigma2SearchInstance.length_toFormula_eq_toList]
    exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ b))⟩

private theorem get_outIdx (R : Sigma2SearchInstance) (b : R.Out) :
    R.toFormula.get (outIdx R b) = R.axiomDNF b := by
  rw [List.get_eq_getElem, Sigma2SearchInstance.getElem_toFormula]
  congr 1
  exact List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ b)))

private theorem bijective_outIdx (R : Sigma2SearchInstance) : Function.Bijective (outIdx R) := by
  let bList : List R.Out := (Finset.univ : Finset R.Out).toList
  have hbLen : bList.length = R.toFormula.length := R.length_toFormula_eq_toList.symm
  constructor
  · intro b₁ b₂ h
    have h1 : bList.idxOf b₁ = bList.idxOf b₂ := congrArg Fin.val h
    have hm1 := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ b₁))
    have hm2 := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ b₂))
    calc b₁ = bList[bList.idxOf b₁]'hm1 := (List.getElem_idxOf hm1).symm
      _ = bList[bList.idxOf b₂]'hm2 := by congr 1
      _ = b₂ := List.getElem_idxOf hm2
  · intro i
    have hi : i.1 < bList.length := by rw [hbLen]; exact i.2
    refine ⟨bList[i.1]'hi, ?_⟩
    ext
    exact (Finset.nodup_toList _).idxOf_getElem i.1 hi

/-- Core lifting construction behind Proposition 5.6: lifts a `uSA` refutation `P` of `R.toFormula`
to any `Nodup` list of `(y, b)` pairs covering `((red.g b).eval x, b)` for all `x, b`. -/
private noncomputable def liftUSARefutation (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch)
    (pairs : List (Q.Out × R.Out))
    (hpairs_nd : pairs.Nodup)
    (hpairs_cov : ∀ (b : R.Out) (x : Q.Var → Bool),
      (((red.g : R.Out → DecisionTree Q.Var Q.Out) b).eval x, b) ∈ pairs)
    (P : USARefutation R.toFormula) :
    USARefutation (pairs.map fun p => reducedAxiomDNF Q R red p.1 p.2) where
  juntas k :=
    let f' : R.Var → DecisionTree Q.Var Bool := red.f
    let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    let p := pairs[k.1]'(by simpa using k.2)
    juntaMul (composeJunta f' (P.juntas (outIdx R p.2)))
      (((g' p.2).map fun y' => decide (y' = p.1)).toDNF)
  extra := composeJunta (red.f : R.Var → DecisionTree Q.Var Bool) P.extra
  eq_neg_one x := by
    let f' : R.Var → DecisionTree Q.Var Bool := red.f
    let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
    let eOut : R.Out ≃ Fin R.toFormula.length := Equiv.ofBijective (outIdx R) (bijective_outIdx R)
    let pairsF := pairs.map fun p => reducedAxiomDNF Q R red p.1 p.2
    have hplen : pairsF.length = pairs.length := List.length_map _
    let getPair (k : Fin pairsF.length) : Q.Out × R.Out := pairs[k.1]'(by omega)
    let α : R.Var → Bool := fun v => (f' v).eval x
    have hPα := P.eq_neg_one α
    simp only [map_add, map_sum, map_mul, map_neg, map_one] at hPα ⊢
    change (∑ k : Fin pairsF.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (pairsF.get k)) *
          MvPolynomial.eval (bitPoint x)
            (juntaToMvPoly (juntaMul (composeJunta f' (P.juntas (outIdx R (getPair k).2)))
              (((g' (getPair k).2).map fun y' => decide (y' = (getPair k).1)).toDNF)))) +
      MvPolynomial.eval (bitPoint x) (juntaToMvPoly (composeJunta f' P.extra)) = -1
    rw [eval_composeJunta f' P.extra x]
    have hterm : ∀ k : Fin pairsF.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (pairsF.get k)) *
          MvPolynomial.eval (bitPoint x)
            (juntaToMvPoly (juntaMul (composeJunta f' (P.juntas (outIdx R (getPair k).2)))
              (((g' (getPair k).2).map fun y' => decide (y' = (getPair k).1)).toDNF))) =
        if (getPair k).1 = (g' (getPair k).2).eval x then
          MvPolynomial.eval (bitPoint α) (dnfToMvPoly (R.axiomDNF (getPair k).2)) *
            MvPolynomial.eval (bitPoint α) (juntaToMvPoly (P.juntas (outIdx R (getPair k).2)))
        else 0 := by
      intro k
      have hfk : pairsF.get k = reducedAxiomDNF Q R red (getPair k).1 (getPair k).2 := by
        simp [pairsF, getPair]
      rw [hfk, juntaToMvPoly_mul, map_mul, eval_composeJunta, eval_juntaToMvPoly_toDNF,
        DecisionTree.eval_map]
      change MvPolynomial.eval (bitPoint x)
          (dnfToMvPoly ((((g' (getPair k).2).map fun y' => decide (y' ≠ (getPair k).1)).toDNF) ++
            composeJunta f' (R.axiomDNF (getPair k).2))) * _ = _
      rw [dnfToMvPoly_eq, juntaToMvPoly_append, map_sub, map_add, map_one,
        eval_juntaToMvPoly_toDNF, DecisionTree.eval_map, eval_composeJunta, dnfToMvPoly_eq,
        map_sub, map_one]
      by_cases hgy : (getPair k).1 = (g' (getPair k).2).eval x
      · simp only [hgy, ne_eq, not_true_eq_false, decide_false, decide_true, bitVal,
          Bool.false_eq_true, ↓reduceIte, zero_add, mul_one]
        rfl
      · have hne : ¬ (g' (getPair k).2).eval x = (getPair k).1 := Ne.symm hgy
        simp only [hgy, hne, decide_false, bitVal, Bool.false_eq_true, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    have hsum_eq : (∑ k : Fin pairsF.length,
        if (getPair k).1 = (g' (getPair k).2).eval x then
          MvPolynomial.eval (bitPoint α) (dnfToMvPoly (R.axiomDNF (getPair k).2)) *
            MvPolynomial.eval (bitPoint α) (juntaToMvPoly (P.juntas (outIdx R (getPair k).2)))
        else 0) =
        ∑ i : Fin R.toFormula.length,
          MvPolynomial.eval (bitPoint α) (dnfToMvPoly (R.toFormula.get i)) *
            MvPolynomial.eval (bitPoint α) (juntaToMvPoly (P.juntas i)) := by
      rw [← Fintype.sum_equiv eOut _ _ (fun b => by
        change MvPolynomial.eval (bitPoint α) (dnfToMvPoly (R.axiomDNF b)) *
            MvPolynomial.eval (bitPoint α) (juntaToMvPoly (P.juntas (outIdx R b))) =
          MvPolynomial.eval (bitPoint α) (dnfToMvPoly (R.toFormula.get (outIdx R b))) *
            MvPolynomial.eval (bitPoint α) (juntaToMvPoly (P.juntas (outIdx R b)))
        rw [get_outIdx R b])]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => (getPair k).2) (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => ?_) (fun b _ => ?_) (fun k _ => rfl)
      · have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have hpeq : getPair k₁ = getPair k₂ := Prod.ext (by rw [h1, h2, heq]) heq
        ext
        exact (List.Nodup.getElem_inj_iff hpairs_nd).mp hpeq
      · have hmem : ((g' b).eval x, b) ∈ pairs := hpairs_cov b x
        obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨⟨j, hplen.symm ▸ hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change (pairs[j]'hj).1 = (g' (pairs[j]'hj).2).eval x
          rw [hgetj]
        · change (pairs[j]'hj).2 = b
          rw [hgetj]
    rw [hsum_eq]
    exact hPα

/-- Degree bound for `liftUSARefutation`: at most `red.depth * (P.deg + 2)`. -/
private theorem deg_liftUSARefutation_le (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch)
    (pairs : List (Q.Out × R.Out))
    (hpairs_nd : pairs.Nodup)
    (hpairs_cov : ∀ (b : R.Out) (x : Q.Var → Bool),
      (((red.g : R.Out → DecisionTree Q.Var Q.Out) b).eval x, b) ∈ pairs)
    (P : USARefutation R.toFormula) :
    (liftUSARefutation Q R red pairs hpairs_nd hpairs_cov P).deg ≤ red.depth * (P.deg + 2) := by
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  rw [USARefutation.deg_le_iff]
  have hP := (P.deg_le_iff P.deg).mp le_rfl
  constructor
  · intro k s hs
    have hk_lt : k.1 < pairs.length := by simpa using k.2
    set p := pairs[k.1]'hk_lt
    change s ∈ juntaMul (composeJunta f' (P.juntas (outIdx R p.2)))
      (((g' p.2).map fun y' => decide (y' = p.1)).toDNF) at hs
    rw [mem_juntaMul_iff] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    obtain ⟨t, htJ, hut⟩ := List.mem_flatMap.mp hu
    have hD_le := termsDeg_reducedAxiomDNF_le Q R red p.1 p.2
    have hu_len : u.length ≤ t.length * red.depth :=
      (termsDeg_le_iff _ _).mp (termsDeg_composeTerm_le f' (fun i => red.depth_f_le i) t) u hut
    have hv_len : v.length ≤ red.depth := by
      have := length_le_depth_of_mem_toDNF hv
      rw [depth_map] at this
      exact this.trans (red.depth_g_le p.2)
    have hPt : termsDeg (R.axiomDNF p.2) + t.length ≤ P.deg := by
      have := hP.1 (outIdx R p.2) t htJ
      rwa [get_outIdx R p.2] at this
    have hfk : (pairs.map fun p => reducedAxiomDNF Q R red p.1 p.2).get k =
        reducedAxiomDNF Q R red p.1 p.2 := by
      simp [p]
    rw [hfk, List.length_append]
    have hD' : termsDeg (reducedAxiomDNF Q R red p.1 p.2) ≤
        (termsDeg (R.axiomDNF p.2) + 1) * red.depth := by
      refine hD_le.trans (max_le ?_ ?_)
      · rw [Nat.add_mul, one_mul]; omega
      · rw [Nat.add_mul, one_mul]; omega
    calc termsDeg (reducedAxiomDNF Q R red p.1 p.2) + (u.length + v.length)
        ≤ (termsDeg (R.axiomDNF p.2) + 1) * red.depth + (t.length * red.depth + red.depth) := by
          omega
      _ = red.depth * (termsDeg (R.axiomDNF p.2) + t.length + 2) := by ring
      _ ≤ red.depth * (P.deg + 2) := Nat.mul_le_mul_left _ (by omega)
  · intro r hr
    change r ∈ composeJunta f' P.extra at hr
    have hr1 : r.length ≤ termsDeg P.extra * red.depth :=
      (termsDeg_le_iff _ _).mp
        (termsDeg_composeJunta_le f' (fun i => red.depth_f_le i) P.extra) r hr
    have hPex : termsDeg P.extra ≤ P.deg := (termsDeg_le_iff _ _).mpr hP.2
    calc r.length ≤ termsDeg P.extra * red.depth := hr1
      _ = red.depth * termsDeg P.extra := mul_comm _ _
      _ ≤ red.depth * (P.deg + 2) := Nat.mul_le_mul_left _ (by omega)

/-- **Proposition 5.6 (`prop:SA_proof_reduced_problem`, `Main.tex:1144-1169`)**: Given an
`R`-formulation `red` of `Q` of depth `d` and a degree-`d'` `uSA` refutation of `R.toFormula`,
the reduced formula `F_{R(f, g)}` (`reducedFormula Q R red`) admits a `uSA` refutation of degree
at most `d * (d' + 2)`. -/
theorem prop_SA_proof_reduced_problem (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) {d' : ℕ}
    (hSA : HasDegreeUSA R.toFormula d') :
    HasDegreeUSA (reducedFormula Q R red) (red.depth * (d' + 2)) := by
  obtain ⟨P, hP⟩ := hSA
  let pairs := (Finset.univ : Finset (Q.Out × R.Out)).toList
  have hnd : pairs.Nodup := Finset.nodup_toList _
  have hcov : ∀ (b : R.Out) (x : Q.Var → Bool),
      (((red.g : R.Out → DecisionTree Q.Var Q.Out) b).eval x, b) ∈ pairs := fun b x =>
    Finset.mem_toList.mpr (Finset.mem_univ _)
  refine ⟨liftUSARefutation Q R red pairs hnd hcov P, ?_⟩
  exact (deg_liftUSARefutation_le Q R red pairs hnd hcov P).trans
    (Nat.mul_le_mul_left _ (by omega))

/-- Size-tracking companion to Proposition 5.6 on the leaf-filtered active reduced formula
`reducedFormulaActive Q R red`, used in the proof of Theorem 3.2 (`thm_wRACharact`). -/
theorem prop_SA_proof_reduced_problem_active (Q R : Sigma2SearchInstance)
    (red : Formulation Q.toQuerySearch R.toQuerySearch) (P : USARefutation R.toFormula) :
    ∃ P' : USARefutation (reducedFormulaActive Q R red),
      P'.deg ≤ red.depth * (P.deg + 2) ∧
      P'.size ≤
        Fintype.card R.Out * 2 ^ red.depth *
          (2 ^ red.depth + (R.toFormula.foldl (fun m D => max m D.length) 0) *
            2 ^ (P.deg * red.depth) + 1) *
          (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth) +
        P.size * 2 ^ (P.deg * red.depth) + 1 := by
  let f' : R.Var → DecisionTree Q.Var Bool := red.f
  let g' : R.Out → DecisionTree Q.Var Q.Out := red.g
  let pairs : List (Q.Out × R.Out) :=
    (Finset.univ : Finset R.Out).toList.flatMap fun b =>
      (treeOutputs (g' b)).dedup.map fun y => (y, b)
  have hnd : pairs.Nodup := by
    dsimp only [pairs]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (List.nodup_dedup _).map fun y₁ y₂ h => (Prod.mk.inj h).1, ?_⟩
    refine (Finset.nodup_toList _).imp fun {b₁ b₂} hne p hp₁ hp₂ => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).2.symm
  have hcov : ∀ (b : R.Out) (x : Q.Var → Bool), ((g' b).eval x, b) ∈ pairs := fun b x => by
    refine List.mem_flatMap.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b),
      List.mem_map.mpr ⟨(g' b).eval x, List.mem_dedup.mpr (eval_mem_treeOutputs (g' b) x), rfl⟩⟩
  let P' : USARefutation (reducedFormulaActive Q R red) :=
    liftUSARefutation Q R red pairs hnd hcov P
  refine ⟨P', deg_liftUSARefutation_le Q R red pairs hnd hcov P, ?_⟩
  have hP := (P.deg_le_iff P.deg).mp le_rfl
  have hpairs_len : pairs.length ≤ Fintype.card R.Out * 2 ^ red.depth := by
    have haux : ∀ L : List R.Out,
        (L.flatMap fun b => (treeOutputs (g' b)).dedup.map fun y => (y, b)).length ≤
          L.length * 2 ^ red.depth := by
      intro L
      induction L with
      | nil => simp
      | cons b L ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.add_mul, one_mul]
        have h1 : ((treeOutputs (g' b)).dedup).length ≤ 2 ^ red.depth :=
          ((List.Sublist.length_le (List.dedup_sublist _)).trans
            (length_treeOutputs_le (g' b))).trans
            (Nat.pow_le_pow_right (by omega) (red.depth_g_le b))
        omega
    have h := haux (Finset.univ : Finset R.Out).toList
    simpa [pairs, Finset.length_toList] using h
  set maxD := R.toFormula.foldl (fun m D => max m D.length) 0
  have hlen_le_maxD : ∀ D ∈ R.toFormula, D.length ≤ maxD := by
    have hfold : ∀ (L : List (DNF R.Var)) (init : ℕ),
        init ≤ L.foldl (fun m D => max m D.length) init ∧
        ∀ D ∈ L, D.length ≤ L.foldl (fun m D => max m D.length) init := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons D L ih =>
        intro init
        have h1 := ih (max init D.length)
        refine ⟨(le_max_left _ _).trans h1.1, fun D' hD' => ?_⟩
        rcases List.mem_cons.mp hD' with rfl | hL
        · exact (le_max_right _ _).trans h1.1
        · exact h1.2 D' hL
    exact (hfold R.toFormula 0).2
  have hP_junta_len : ∀ i : Fin R.toFormula.length, (P.juntas i).length ≤ P.size := by
    intro i
    have hle : ((R.toFormula.get i).length + 1) * (P.juntas i).length ≤
        ∑ j : Fin R.toFormula.length, ((R.toFormula.get j).length + 1) * (P.juntas j).length :=
      Finset.single_le_sum
        (f := fun j : Fin R.toFormula.length =>
          ((R.toFormula.get j).length + 1) * (P.juntas j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : (P.juntas i).length ≤ ((R.toFormula.get i).length + 1) * (P.juntas i).length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hsz : P.size = (∑ j : Fin R.toFormula.length,
        ((R.toFormula.get j).length + 1) * (P.juntas j).length) + P.extra.length + 1 := rfl
    omega
  have hP_extra_len : P.extra.length ≤ P.size := by
    have hsz : P.size = (∑ j : Fin R.toFormula.length,
        ((R.toFormula.get j).length + 1) * (P.juntas j).length) + P.extra.length + 1 := rfl
    omega
  have hP_extra_deg : termsDeg P.extra ≤ P.deg := (termsDeg_le_iff _ _).mpr hP.2
  have hextra_le : P'.extra.length ≤ P.size * 2 ^ (P.deg * red.depth) := by
    change (composeJunta f' P.extra).length ≤ P.size * 2 ^ (P.deg * red.depth)
    refine (length_composeJunta_le f' (fun i => red.depth_f_le i) P.extra).trans ?_
    exact Nat.mul_le_mul hP_extra_len
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hP_extra_deg))
  have hterm_le : ∀ k : Fin (reducedFormulaActive Q R red).length,
      (((reducedFormulaActive Q R red).get k).length + 1) * (P'.juntas k).length ≤
        (2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
          (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth) := by
    intro k
    have hk_lt : k.1 < pairs.length := by
      have hk2 := k.2
      simp only [reducedFormulaActive, List.length_map] at hk2
      exact hk2
    set p := pairs[k.1]'hk_lt
    have hgetk : (reducedFormulaActive Q R red).get k = reducedAxiomDNF Q R red p.1 p.2 := by
      rw [List.get_eq_getElem]
      simp [reducedFormulaActive, pairs, p, g']
    rw [hgetk]
    let i : Fin R.toFormula.length := outIdx R p.2
    have hget_i : R.toFormula.get i = R.axiomDNF p.2 := get_outIdx R p.2
    by_cases hJnil : P.juntas i = []
    · have hlen0 : (P'.juntas k).length = 0 := by
        change (juntaMul (composeJunta f' (P.juntas i))
          (((g' p.2).map fun y' => decide (y' = p.1)).toDNF)).length = 0
        rw [hJnil, composeJunta_nil, juntaMul_nil, List.length_nil]
      rw [hlen0, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ hJnil
      have hDdeg : termsDeg (R.axiomDNF p.2) ≤ P.deg := by
        have := hP.1 i s₀ hs₀; rw [hget_i] at this; omega
      have hJdeg : termsDeg (P.juntas i) ≤ P.deg := by
        rw [termsDeg_le_iff]
        intro s hs
        have := hP.1 i s hs; omega
      have hD_len : (reducedAxiomDNF Q R red p.1 p.2).length ≤
          2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) := by
        change ((((g' p.2).map fun y' => decide (y' ≠ p.1)).toDNF) ++
          composeJunta f' (R.axiomDNF p.2)).length ≤ _
        rw [List.length_append]
        have h1 : (((g' p.2).map fun y' => decide (y' ≠ p.1)).toDNF).length ≤ 2 ^ red.depth :=
          (length_toDNF_le _).trans
            (by rw [depth_map]; exact Nat.pow_le_pow_right (by omega) (red.depth_g_le p.2))
        have h2 : (composeJunta f' (R.axiomDNF p.2)).length ≤ maxD * 2 ^ (P.deg * red.depth) := by
          refine (length_composeJunta_le f' (fun v => red.depth_f_le v) _).trans ?_
          have hmem : R.axiomDNF p.2 ∈ R.toFormula :=
            List.mem_map.mpr ⟨p.2, Finset.mem_toList.mpr (Finset.mem_univ p.2), rfl⟩
          exact Nat.mul_le_mul (hlen_le_maxD _ hmem)
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hDdeg))
        omega
      have hJ_len : (P'.juntas k).length ≤ P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth := by
        change (juntaMul (composeJunta f' (P.juntas i))
          (((g' p.2).map fun y' => decide (y' = p.1)).toDNF)).length ≤ _
        rw [length_juntaMul]
        have h1 : (composeJunta f' (P.juntas i)).length ≤ P.size * 2 ^ (P.deg * red.depth) :=
          (length_composeJunta_le f' (fun v => red.depth_f_le v) _).trans
            (Nat.mul_le_mul (hP_junta_len i)
              (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hJdeg)))
        have h2 : (((g' p.2).map fun y' => decide (y' = p.1)).toDNF).length ≤ 2 ^ red.depth :=
          (length_toDNF_le _).trans
            (by rw [depth_map]; exact Nat.pow_le_pow_right (by omega) (red.depth_g_le p.2))
        exact Nat.mul_le_mul h1 h2
      exact Nat.mul_le_mul (Nat.add_le_add_right hD_len 1) hJ_len
  have hsum_le : (∑ k : Fin (reducedFormulaActive Q R red).length,
      (((reducedFormulaActive Q R red).get k).length + 1) * (P'.juntas k).length) ≤
      Fintype.card R.Out * 2 ^ red.depth *
        (2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
        (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth) := by
    calc ∑ k : Fin (reducedFormulaActive Q R red).length,
          (((reducedFormulaActive Q R red).get k).length + 1) * (P'.juntas k).length
        ≤ ∑ _k : Fin (reducedFormulaActive Q R red).length,
          ((2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
            (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth)) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = (reducedFormulaActive Q R red).length *
          ((2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
            (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (Fintype.card R.Out * 2 ^ red.depth) *
          ((2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
            (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth)) := by
          have hlen_eq : (reducedFormulaActive Q R red).length = pairs.length :=
            List.length_map _
          rw [hlen_eq]
          exact Nat.mul_le_mul_right _ hpairs_len
      _ = Fintype.card R.Out * 2 ^ red.depth *
          (2 ^ red.depth + maxD * 2 ^ (P.deg * red.depth) + 1) *
          (P.size * 2 ^ (P.deg * red.depth) * 2 ^ red.depth) := by ring
  change (∑ k : Fin (reducedFormulaActive Q R red).length,
      (((reducedFormulaActive Q R red).get k).length + 1) * (P'.juntas k).length) +
    P'.extra.length + 1 ≤ _
  omega

/-! ### Herbrandization (`Checkable`) and Section 6 (`lem:c_reduc_and_tfnp`) -/

/-- Decode a bit-vector of length `R.witBitLen` into a witness in `R.Wit`. -/
noncomputable def decodeWit (R : Sigma2SearchInstance) (bits : Fin R.witBitLen → Bool) : R.Wit :=
  (Fintype.equivFin R.Wit).symm
    ⟨min (bitsToNat bits) (Fintype.card R.Wit - 1), by
      have hpos : 0 < Fintype.card R.Wit := Fintype.card_pos_iff.mpr R.instNonemptyWit
      omega⟩

/-- Encode a witness `w : R.Wit` into `R.witBitLen` bits (LSB first). -/
noncomputable def encodeWit (R : Sigma2SearchInstance) (w : R.Wit) (r : Fin R.witBitLen) : Bool :=
  (Fintype.equivFin R.Wit w).1.testBit r.1

/-- Round-trip property: `decodeWit R (encodeWit R w) = w`. -/
theorem decodeWit_encodeWit (R : Sigma2SearchInstance) (w : R.Wit) :
    decodeWit R (encodeWit R w) = w := by
  have hlt : (Fintype.equivFin R.Wit w).1 < Fintype.card R.Wit := (Fintype.equivFin R.Wit w).2
  have hpow : Fintype.card R.Wit + 1 ≤ 2 ^ R.witBitLen :=
    Nat.le_pow_clog (by omega : 1 < 2) (Fintype.card R.Wit + 1)
  have hbits : bitsToNat (encodeWit R w) = (Fintype.equivFin R.Wit w).1 :=
    bitsToNat_testBit (by omega)
  have hmin : min (bitsToNat (encodeWit R w)) (Fintype.card R.Wit - 1) =
      (Fintype.equivFin R.Wit w).1 := by
    rw [hbits]
    omega
  unfold decodeWit
  have hfin : (⟨min (bitsToNat (encodeWit R w)) (Fintype.card R.Wit - 1), by
      have hpos : 0 < Fintype.card R.Wit := Fintype.card_pos_iff.mpr R.instNonemptyWit
      omega⟩ : Fin (Fintype.card R.Wit)) = Fintype.equivFin R.Wit w := Fin.ext hmin
  rw [hfin, Equiv.symm_apply_apply]

/-- Herbrandization `Checkable(R)` of a `Σ₂` search instance (`Main.tex:1190`): given an input `x`
together with an oracle table `w : R.Out → R.Wit` (encoded in `R.Out × Fin R.witBitLen` bits),
find an output `b : R.Out` accepted by `R.check x b (w b)`. -/
@[expose] noncomputable def CheckableInstance (R : Sigma2SearchInstance) : QuerySearchInstance where
  Var := R.Var ⊕ (R.Out × Fin R.witBitLen)
  Out := R.Out
  rel x b := R.check (fun i => x (.inl i)) b (decodeWit R fun r => x (.inr (b, r)))
  total x := by
    obtain ⟨b, hb⟩ := R.total (fun i => x (.inl i))
    exact ⟨b, hb (decodeWit R fun r => x (.inr (b, r)))⟩

/-- Sequence-level Herbrandization `Checkable(R)` (`Main.tex:1190`). -/
@[expose] noncomputable def Checkable (R : Sigma2SearchProblem) : QuerySearchProblem where
  inst n := CheckableInstance (R.inst n)

/-- Lifting a single counter-example formulation `ce : Q → R` to a formulation
`Checkable(Q) → Checkable(R)`. -/
private noncomputable def counterExampleToCheckable {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) :
    Formulation (CheckableInstance Q) (CheckableInstance R) where
  f
    | .inl i => liftTree Sum.inl (ce.f i)
    | .inr (b, r) =>
      (liftTree Sum.inl (ce.g b)).bind fun y =>
        graft ((List.finRange Q.witBitLen).map fun q => Sum.inr (y, q))
          (fun a =>
            let z := decodeWit Q fun q => a (.inr (y, q))
            (liftTree Sum.inl (ce.h b z)).map fun w => encodeWit R w r)
          (fun _ => false)
  g b := liftTree Sum.inl (ce.g b)
  correct x b hb := by
    let x' : (Q.Var ⊕ (Q.Out × Fin Q.witBitLen)) → Bool := x
    let b' : R.Out := b
    let xQ : Q.Var → Bool := fun i => x' (.inl i)
    let y : Q.Out := (ce.g b').eval xQ
    let z : Q.Wit := decodeWit Q fun q => x' (.inr (y, q))
    let w : R.Wit := (ce.h b' z).eval xQ
    have hfinl : (fun i : R.Var => (liftTree Sum.inl (ce.f i)).eval x') =
        fun i : R.Var => (ce.f i).eval xQ := by
      funext i; exact eval_liftTree Sum.inl (ce.f i) x'
    have hfinr : (fun r : Fin R.witBitLen =>
        ((liftTree Sum.inl (ce.g b')).bind fun y' =>
          graft ((List.finRange Q.witBitLen).map fun q => Sum.inr (y', q))
            (fun a =>
              let z' := decodeWit Q fun q => a (.inr (y', q))
              (liftTree Sum.inl (ce.h b' z')).map fun w' => encodeWit R w' r)
            (fun _ => false)).eval x') = encodeWit R w := by
      funext r
      rw [DecisionTree.eval_bind, eval_liftTree]
      change (graft ((List.finRange Q.witBitLen).map fun q => Sum.inr (y, q)) _ _).eval x' =
        encodeWit R w r
      rw [eval_graft, DecisionTree.eval_map, eval_liftTree]
      dsimp only
      refine congrArg (fun f => encodeWit R ((ce.h b' (decodeWit Q f)).eval xQ) r)
        (funext fun q => ?_)
      split_ifs with h
      · rfl
      · exact (h (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)).elim
    have hR : R.check (fun i => (ce.f i).eval xQ) b' w := by
      have hb' : R.check (fun i : R.Var => (liftTree Sum.inl (ce.f i)).eval x') b'
          (decodeWit R fun r => ((liftTree Sum.inl (ce.g b')).bind fun y' =>
            graft ((List.finRange Q.witBitLen).map fun q => Sum.inr (y', q))
              (fun a =>
                let z' := decodeWit Q fun q => a (.inr (y', q))
                (liftTree Sum.inl (ce.h b' z')).map fun w' => encodeWit R w' r)
              (fun _ => false)).eval x') := hb
      rw [hfinl, hfinr, decodeWit_encodeWit] at hb'
      exact hb'
    have hQ := ce.counter_correct xQ b' z hR
    change Q.check xQ ((liftTree Sum.inl (ce.g b')).eval x')
      (decodeWit Q fun q => x' (.inr ((liftTree Sum.inl (ce.g b')).eval x', q)))
    rw [eval_liftTree]
    exact hQ

/-- Depth bound for `counterExampleToCheckable`: at most `2 * ce.depth + Q.witBitLen`. -/
private theorem depth_counterExampleToCheckable_le {Q R : Sigma2SearchInstance}
    (ce : CounterExampleFormulation Q R) :
    (counterExampleToCheckable ce).depth ≤ 2 * ce.depth + Q.witBitLen := by
  rw [Formulation.depth_le_iff]
  refine ⟨fun v => ?_, fun b => ?_⟩
  · dsimp only [counterExampleToCheckable]
    cases v with
    | inl i =>
      change (liftTree Sum.inl (ce.f i)).depth ≤ 2 * ce.depth + Q.witBitLen
      rw [depth_liftTree]
      have := ce.depth_f_le i; omega
    | inr br =>
      rcases br with ⟨b, r⟩
      refine (depth_bind_le _ _ (d := Q.witBitLen + ce.depth) fun y => ?_).trans ?_
      · refine (depth_graft_le _ _ _ (d := ce.depth) fun a => ?_).trans ?_
        · let a' : Q.Var ⊕ (Q.Out × Fin Q.witBitLen) → Bool := a
          let z := decodeWit Q fun q => a' (.inr (y, q))
          change ((liftTree Sum.inl (ce.h b z)).map fun w => encodeWit R w r).depth ≤ ce.depth
          rw [depth_map, depth_liftTree]
          exact ce.depth_h_le b z
        · change ((List.finRange Q.witBitLen).map fun q => Sum.inr (y, q)).length + ce.depth ≤
            Q.witBitLen + ce.depth
          simp only [List.length_map, List.length_finRange, le_refl]
      · change (liftTree Sum.inl (ce.g b)).depth + (Q.witBitLen + ce.depth) ≤
          2 * ce.depth + Q.witBitLen
        rw [depth_liftTree]
        have := ce.depth_g_le b; omega
  · change (liftTree Sum.inl (ce.g b)).depth ≤ 2 * ce.depth + Q.witBitLen
    rw [depth_liftTree]
    have := ce.depth_g_le b; omega

/-- **Lemma 6.1 (`lem:c_reduc_and_tfnp`, `Main.tex:1191-1194`, [Thapen2024])**: If
`Q, R ∈ TFΣ₂^{dt}` and `Q` admits an efficient counter-example `R`-formulation, then
`Checkable(Q) ≤_{dt} Checkable(R)`. -/
theorem lem_c_reduc_and_tfnp {Q R : Sigma2SearchProblem} (hQ : InTFSigma2 Q) (hR : InTFSigma2 R)
    (hce : CounterExampleReducible Q R) :
    DtReducible (Checkable Q) (Checkable R) := by
  obtain ⟨C1, k1, h1⟩ := hce
  choose m ce hce_bound using h1
  have hQ_le_CQ : ∀ n, Q.inputCard n ≤ (Checkable Q).inputCard n := fun n => by
    have hcard : (Checkable Q).inputCard n =
        Q.inputCard n + Fintype.card (Q.inst n).Out * (Q.inst n).witBitLen := by
      change Fintype.card ((Q.inst n).Var ⊕ ((Q.inst n).Out × Fin (Q.inst n).witBitLen)) = _
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rfl
    rw [hcard]; omega
  have hlogQ_le : ∀ n, logLen (Q.inputCard n) ≤ logLen ((Checkable Q).inputCard n) := fun n =>
    logLen_mono (hQ_le_CQ n)
  have liftPL : ∀ f : ℕ → ℕ, PolyLogBound Q.inputCard f →
      PolyLogBound (Checkable Q).inputCard f := fun f ⟨C, k, hC⟩ =>
    ⟨C, k, fun n => (hC n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hlogQ_le n) k))⟩
  have hce_pl : PolyLogBound Q.inputCard fun n => (ce n).complexity := ⟨C1, k1, hce_bound⟩
  have hlogR : PolyLogBound Q.inputCard fun n => logLen (R.inputCard (m n)) :=
    hce_pl.of_le fun n => by
      have hsz : (ce n).size = R.inputCard (m n) := Fintype.card_congr (Equiv.refl _)
      dsimp only [CounterExampleFormulation.complexity]
      rw [hsz]; omega
  have hdep_ce : PolyLogBound Q.inputCard fun n => (ce n).depth :=
    hce_pl.of_le fun n => by dsimp only [CounterExampleFormulation.complexity]; omega
  have hRout : PolyLogBound Q.inputCard fun n => logLen (Fintype.card (R.inst (m n)).Out) :=
    hR.2.2.comp_quasipoly hlogR
  have hRwit : PolyLogBound Q.inputCard fun n => (R.inst (m n)).witBitLen :=
    hR.2.1.comp_quasipoly hlogR
  have hRwit_log : PolyLogBound Q.inputCard fun n => logLen (R.inst (m n)).witBitLen :=
    (PolyLogBound.const Q.inputCard 2 |>.add hRwit).of_le fun n => by
      have hle : (R.inst (m n)).witBitLen + 2 ≤ 2 ^ (2 + (R.inst (m n)).witBitLen) := by
        have := Nat.lt_two_pow_self (n := 2 + (R.inst (m n)).witBitLen)
        omega
      exact (Nat.clog_le_iff_le_pow (by omega)).mpr hle
  have hQwit : PolyLogBound Q.inputCard fun n => (Q.inst n).witBitLen := hQ.2.1
  have htotal : PolyLogBound (Checkable Q).inputCard fun n =>
      logLen (R.inputCard (m n)) + logLen (Fintype.card (R.inst (m n)).Out) +
        logLen (R.inst (m n)).witBitLen + (2 * (ce n).depth + (Q.inst n).witBitLen) :=
    liftPL _ (((hlogR.add hRout).add hRwit_log).add
      (((PolyLogBound.const Q.inputCard 2).mul hdep_ce).add hQwit))
  obtain ⟨C, k, hC⟩ := htotal
  refine ⟨C, k, fun n => ⟨m n, counterExampleToCheckable (ce n), ?_⟩⟩
  have hsz_eq : (counterExampleToCheckable (ce n)).size =
      R.inputCard (m n) + Fintype.card (R.inst (m n)).Out * (R.inst (m n)).witBitLen := by
    change Fintype.card
      ((R.inst (m n)).Var ⊕ ((R.inst (m n)).Out × Fin (R.inst (m n)).witBitLen)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rfl
  have hlog_sz : logLen (counterExampleToCheckable (ce n)).size ≤
      logLen (R.inputCard (m n)) + logLen (Fintype.card (R.inst (m n)).Out) +
        logLen (R.inst (m n)).witBitLen := by
    rw [hsz_eq]
    have h1 := logLen_add_le (R.inputCard (m n))
      (Fintype.card (R.inst (m n)).Out * (R.inst (m n)).witBitLen)
    have h2 := logLen_mul_le (Fintype.card (R.inst (m n)).Out) (R.inst (m n)).witBitLen
    omega
  have hd := depth_counterExampleToCheckable_le (ce n)
  calc (counterExampleToCheckable (ce n)).complexity
      = logLen (counterExampleToCheckable (ce n)).size + (counterExampleToCheckable (ce n)).depth :=
        rfl
    _ ≤ logLen (R.inputCard (m n)) + logLen (Fintype.card (R.inst (m n)).Out) +
          logLen (R.inst (m n)).witBitLen + (2 * (ce n).depth + (Q.inst n).witBitLen) := by omega
    _ ≤ C * (logLen ((Checkable Q).inputCard n)) ^ k := hC n

/-- **Lemma 6.2 (`Main.tex:1196-1198`)**: If for every `TFΣ₂^{dt}` weakening `P` of `Q`,
`Checkable(P) ≰_{dt} Checkable(R)`, then `Q ≰_{dt} R`. -/
theorem lem_herbrand_non_reduc {Q R : Sigma2SearchProblem} (hQ : InTFSigma2 Q) (hR : InTFSigma2 R)
    (hno : ∀ P : Sigma2SearchProblem, InTFSigma2 P → IsProblemWeakening Q P →
      ¬ DtReducible (Checkable P) (Checkable R)) :
    ¬ DtReducible Q.toQuerySearch R.toQuerySearch := by
  intro hred
  obtain ⟨C, k, hC⟩ := hred
  choose s red hred_bound using hC
  have hred_pl : PolyLogBound Q.inputCard fun n => (red n).complexity :=
    ⟨C, k, fun n => by
      have hcard : Q.toQuerySearch.inputCard n = Q.inputCard n :=
        Fintype.card_congr (Equiv.refl _)
      simpa [hcard] using hred_bound n⟩
  obtain ⟨P, hPin, hWeak, hCE, _⟩ := lem_factorization hQ hR s red hred_pl
  exact hno P hPin hWeak (lem_c_reduc_and_tfnp hPin hR hCE)

end Papers.arxiv_2602_16810
