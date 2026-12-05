module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_10941.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Proof Systems, Shape-DAGs, and Block-Encoding Reductions

This module formalizes the proof-complexity foundations of Section 2 (`sec-preliminaries.tex`) of
de Rezende, Engström, Ghannane, Janett, and Riazanov, *Average-Case Hardness of Binary-Encoded
Clique in Proof and Communication Complexity* (`arXiv:2605.10941`).

## Main definitions

* `Papers.arxiv_2605_10941.TotalSearchProblem`, `Papers.arxiv_2605_10941.clauseSearch`,
  `Papers.arxiv_2605_10941.clauseSearchBipartite`: total search problems and falsified clause
  search.
* `Papers.arxiv_2605_10941.ShapeDAG`, `Papers.arxiv_2605_10941.IsTriangle`,
  `Papers.arxiv_2605_10941.TriangleDAG`, `Papers.arxiv_2605_10941.AffineDAG`: shape-DAGs,
  triangle-DAGs, and affine-DAGs.
* `Papers.arxiv_2605_10941.RealIneq`, `Papers.arxiv_2605_10941.SemanticCPRefutation`:
  semantic cutting planes refutations of CNF formulas.
* `Papers.arxiv_2605_10941.LinearForm`, `Papers.arxiv_2605_10941.LinearClause`,
  `Papers.arxiv_2605_10941.LinearSystem`, `Papers.arxiv_2605_10941.ResLinRefutation`:
  resolution over parities (`Res(⊕)`) refutations with length and resolution depth.

## Main results

* `Papers.arxiv_2605_10941.CuttingPlanes.toSemanticCP`: syntactic cutting planes refutations
  (`Cslib.Logic.PL.CuttingPlanes.IsProof`) yield semantic cutting planes refutations of at most the
  same length.
* `Papers.arxiv_2605_10941.SemanticCPRefutation.exists_triangleDAG` (`prop:CP-to-triangleDAG`):
  every semantic cutting planes refutation yields a triangle-DAG of the exact same length.
* `Papers.arxiv_2605_10941.ResLinRefutation.exists_affineDAG` (`prop:ResLin-to-affineDAG`):
  every `Res(⊕)` refutation yields an affine-DAG of the same size and depth bound.
* `Papers.arxiv_2605_10941.SemanticCPRefutation.exists_bClique_to_block`,
  `Papers.arxiv_2605_10941.ResLinRefutation.exists_bClique_to_block` (`lem:blockToBinary`):
  restricting the block-index bits reduces `BClique(G, k)` refutations to
  `BClique_block(G ⊓ completeKPartite k b, k)` without increasing length or depth.
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Cslib.Logic.PL

/-! ### Total Search Problems and Shape-DAGs -/

section ShapeDAGs

/-- A total search problem `S ⊆ I × O` (`sec-preliminaries.tex:72`): every input `x : I` admits at
least one valid output `o : O`. -/
structure TotalSearchProblem (I O : Type*) where
  /-- Relation specifying valid input-output pairs. -/
  rel : I → O → Prop
  /-- Totality: every input has at least one valid output. -/
  total : ∀ x : I, ∃ o : O, rel x o

/-- The preimage `S⁻¹(o) = {x : I | S.rel x o}` of an output `o`. -/
@[expose]
def TotalSearchProblem.preimage {I O : Type*} (S : TotalSearchProblem I O) (o : O) : Set I :=
  {x | S.rel x o}

/-- The falsified clause search problem `Search_F` for an unsatisfiable CNF formula `F`
(`sec-preliminaries.tex:74`). -/
def clauseSearch {V : Type*} (F : CNF V) (hunsat : ¬ F.Satisfiable) :
    TotalSearchProblem (V → Bool) (Fin F.length) where
  rel σ i := (F.get i).eval σ = false
  total σ := by
    by_contra hall
    push Not at hall
    apply hunsat
    refine ⟨σ, (CNF.eval_eq_true_iff σ F).2 fun c hc ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact Bool.eq_true_of_not_eq_false (hall i)

/-- The bipartite falsified clause search problem `Search_F^{X,Y}` for a variable partition
`e : V ≃ V₁ ⊕ V₂` (`sec-preliminaries.tex:89`). -/
def clauseSearchBipartite {V V₁ V₂ : Type*} (F : CNF V) (hunsat : ¬ F.Satisfiable)
    (e : V ≃ V₁ ⊕ V₂) :
    TotalSearchProblem ((V₁ → Bool) × (V₂ → Bool)) (Fin F.length) where
  rel p i := (F.get i).eval (fun v ↦ Sum.elim p.1 p.2 (e v)) = false
  total p := (clauseSearch F hunsat).total (fun v ↦ Sum.elim p.1 p.2 (e v))

/-- Membership in an output preimage of `clauseSearchBipartite`. -/
theorem mem_clauseSearchBipartite_preimage_iff {V V₁ V₂ : Type*} (F : CNF V)
    (hunsat : ¬ F.Satisfiable) (e : V ≃ V₁ ⊕ V₂) (o : Fin F.length)
    (p : (V₁ → Bool) × (V₂ → Bool)) :
    p ∈ (clauseSearchBipartite F hunsat e).preimage o ↔
      (F.get o).eval (fun v ↦ Sum.elim p.1 p.2 (e v)) = false := by
  rfl

/-- A rooted shape-DAG (`F`-DAG) of fan-out at most 2 solving a total search problem `S`
(`sec-preliminaries.tex:76-86`). Nodes are indexed by `Fin size` in topological order from sinks
to root (children have strictly smaller indices than parents). -/
structure ShapeDAG {I O : Type*} (S : TotalSearchProblem I O) (shapes : Set (Set I)) where
  /-- Number of nodes (length) of the DAG. -/
  size : ℕ
  /-- Distinguished root node. -/
  root : Fin size
  /-- Shape labeling each node. -/
  shape : Fin size → Set I
  /-- Every node's label belongs to the allowed family `shapes`. -/
  shape_mem : ∀ v, shape v ∈ shapes
  /-- Outgoing children of each node (`none` for a leaf, `some (u, w)` for an internal node). -/
  children : Fin size → Option (Fin size × Fin size)
  /-- Acyclicity: every edge strictly decreases the node index. -/
  acyclic : ∀ v u w, children v = some (u, w) → u.1 < v.1 ∧ w.1 < v.1
  /-- Root condition: the root is labeled by the entire input space `Set.univ`. -/
  root_shape : shape root = Set.univ
  /-- Internal covering condition: `F_v ⊆ F_u ∪ F_w`. -/
  internal_cover : ∀ v u w, children v = some (u, w) → shape v ⊆ shape u ∪ shape w
  /-- Leaf condition: every leaf shape lies in `S⁻¹(o)` for some output `o`. -/
  leaf_sound : ∀ v, children v = none → ∃ o : O, shape v ⊆ S.preimage o

/-- A set `T ⊆ X × Y` is a triangle if `T = {(x, y) | a x ≤ b y}` for some `a : X → ℝ`,
`b : Y → ℝ` (`sec-preliminaries.tex:88`). -/
def IsTriangle {X Y : Type*} (T : Set (X × Y)) : Prop :=
  ∃ (a : X → ℝ) (b : Y → ℝ), T = {p : X × Y | a p.1 ≤ b p.2}

/-- Characterization of `IsTriangle`. -/
theorem isTriangle_iff {X Y : Type*} (T : Set (X × Y)) :
    IsTriangle T ↔ ∃ (a : X → ℝ) (b : Y → ℝ), T = {p : X × Y | a p.1 ≤ b p.2} := by
  rfl

/-- Every combinatorial rectangle `A ×ˢ B` is a triangle. -/
theorem isTriangle_prod {X Y : Type*} (A : Set X) (B : Set Y) :
    IsTriangle (A ×ˢ B) := by
  classical
  refine ⟨fun x ↦ if x ∈ A then 0 else 2, fun y ↦ if y ∈ B then 1 else -1, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]; norm_num

/-- Every `Set.univ` is a triangle. -/
theorem isTriangle_univ (X Y : Type*) : IsTriangle (Set.univ : Set (X × Y)) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, by ext; simp⟩

/-- The empty set is a triangle. -/
theorem isTriangle_empty (X Y : Type*) : IsTriangle (∅ : Set (X × Y)) :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, by ext; simp⟩

/-- A strict linear-threshold set `{(x, y) | a x < b y}` on a finite product `X × Y` is a
triangle. -/
theorem isTriangle_of_lt {X Y : Type*} [Finite X] [Finite Y] (a : X → ℝ) (b : Y → ℝ) :
    IsTriangle {p : X × Y | a p.1 < b p.2} := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let posGaps : Finset ℝ :=
    (Finset.univ.filter fun p : X × Y ↦ a p.1 < b p.2).image (fun p ↦ b p.2 - a p.1)
  by_cases hne : posGaps.Nonempty
  · let ε : ℝ := posGaps.min' hne
    have hε_pos : 0 < ε := by
      have hmem := Finset.min'_mem posGaps hne
      rw [Finset.mem_image] at hmem
      obtain ⟨p, hp, hp_eq⟩ := hmem
      rw [Finset.mem_filter] at hp
      linarith
    refine ⟨a, fun y ↦ b y - ε, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxy
      have hmem : b y - a x ∈ posGaps :=
        Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, rfl⟩
      have hle : ε ≤ b y - a x := Finset.min'_le posGaps _ hmem
      linarith
    · intro hxy
      linarith
  · have hemp : {p : X × Y | a p.1 < b p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      exact hne ⟨b p.2 - a p.1,
        Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩⟩
    rw [hemp]
    exact isTriangle_empty X Y

/-- A triangle-DAG solving a bipartite total search problem (`sec-preliminaries.tex:89`). -/
abbrev TriangleDAG {X Y O : Type*} (S : TotalSearchProblem (X × Y) O) :=
  ShapeDAG S {T : Set (X × Y) | IsTriangle T}

end ShapeDAGs

/-! ### Semantic Cutting Planes and Proposition 2.3 (`prop:CP-to-triangleDAG`) -/

section SemanticCP

/-- A real linear inequality `∑_v coeff v * x_v ≥ bound` over Boolean variables `V`. -/
@[ext]
structure RealIneq (V : Type*) where
  /-- Real coefficients on variables. -/
  coeff : V → ℝ
  /-- Real right-hand side bound. -/
  bound : ℝ

/-- Evaluation of the left-hand side of a `RealIneq` on a Boolean assignment `σ : V → Bool`. -/
def RealIneq.lhs {V : Type*} [Fintype V] (I : RealIneq V) (σ : V → Bool) : ℝ :=
  ∑ v : V, I.coeff v * if σ v then 1 else 0

/-- Satisfaction predicate `I.lhs σ ≥ I.bound`. -/
def RealIneq.Holds {V : Type*} [Fintype V] (I : RealIneq V) (σ : V → Bool) : Prop :=
  I.bound ≤ I.lhs σ

/-- The trivially false inequality `0 ≥ 1`. -/
@[expose]
def RealIneq.contra (V : Type*) : RealIneq V := ⟨fun _ ↦ 0, 1⟩

/-- `RealIneq.contra` holds for no assignment. -/
theorem RealIneq.not_holds_contra {V : Type*} [Fintype V] (σ : V → Bool) :
    ¬ (RealIneq.contra V).Holds σ := by
  simp [RealIneq.Holds, RealIneq.lhs, RealIneq.contra]

/-- The real linear inequality `∑_{v ∈ C} x_v + ∑_{¬v ∈ C} (1 - x_v) ≥ 1` corresponding to a
propositional clause `c` (`sec-preliminaries.tex:49`), matching `Cslib.Logic.PL.Clause.toIneq`. -/
noncomputable def clauseToRealIneq {V : Type*} [DecidableEq V] (c : Clause V) : RealIneq V where
  coeff v := (c.toIneq.coeff v : ℝ)
  bound := (c.toIneq.bound : ℝ)

/-- `clauseToRealIneq c` agrees with `Cslib.Logic.PL.Clause.eval`. -/
theorem clauseToRealIneq_holds_iff {V : Type*} [Fintype V] [DecidableEq V]
    (c : Clause V) (σ : V → Bool) :
    (clauseToRealIneq c).Holds σ ↔ c.eval σ = true := by
  rw [← Clause.holds_toIneq_iff σ c, Ineq.Holds, RealIneq.Holds, RealIneq.lhs,
    Ineq.lhs_eq_sum]
  simp only [clauseToRealIneq]
  have hsum : (∑ v : V, (c.toIneq.coeff v : ℝ) * if σ v then (1 : ℝ) else 0) =
      ((∑ v : V, c.toIneq.coeff v * (σ v).toInt : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases σ v <;> simp
  rw [hsum]
  exact_mod_cast Iff.rfl

/-- Translation of an integer `Cslib.Logic.PL.Ineq` into a `RealIneq`. -/
def ineqToRealIneq {V : Type*} (I : Ineq V) : RealIneq V where
  coeff v := (I.coeff v : ℝ)
  bound := (I.bound : ℝ)

/-- Satisfaction is preserved by `ineqToRealIneq`. -/
theorem ineqToRealIneq_holds_iff {V : Type*} [Fintype V] (I : Ineq V) (σ : V → Bool) :
    (ineqToRealIneq I).Holds σ ↔ I.Holds σ := by
  rw [Ineq.Holds, RealIneq.Holds, RealIneq.lhs, Ineq.lhs_eq_sum]
  simp only [ineqToRealIneq]
  have hsum : (∑ v : V, (I.coeff v : ℝ) * if σ v then (1 : ℝ) else 0) =
      ((∑ v : V, I.coeff v * (σ v).toInt : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases σ v <;> simp
  rw [hsum]
  exact_mod_cast Iff.rfl

/-- Boolean variable constraint `0 ≤ x_v` as a `RealIneq`. -/
@[expose]
def RealIneq.nonneg {V : Type*} [DecidableEq V] (v : V) : RealIneq V :=
  ⟨fun w ↦ if w = v then 1 else 0, 0⟩

/-- Boolean variable constraint `x_v ≤ 1` (i.e. `-x_v ≥ -1`) as a `RealIneq`. -/
@[expose]
def RealIneq.leOne {V : Type*} [DecidableEq V] (v : V) : RealIneq V :=
  ⟨fun w ↦ if w = v then -1 else 0, -1⟩

/-- Every Boolean assignment satisfies `RealIneq.nonneg v`. -/
theorem RealIneq.holds_nonneg {V : Type*} [Fintype V] [DecidableEq V] (v : V) (σ : V → Bool) :
    (RealIneq.nonneg v).Holds σ := by
  simp only [RealIneq.Holds, RealIneq.lhs, RealIneq.nonneg, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases σ v <;> norm_num

/-- Every Boolean assignment satisfies `RealIneq.leOne v`. -/
theorem RealIneq.holds_leOne {V : Type*} [Fintype V] [DecidableEq V] (v : V) (σ : V → Bool) :
    (RealIneq.leOne v).Holds σ := by
  simp only [RealIneq.Holds, RealIneq.lhs, RealIneq.leOne, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases σ v <;> norm_num

/-- A semantic cutting planes refutation of a CNF formula `F` (`sec-preliminaries.tex:40-49`). -/
structure SemanticCPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  /-- Number of lines in the refutation. -/
  length : ℕ
  /-- Positivity of length. -/
  length_pos : 0 < length
  /-- Sequence of real linear inequalities. -/
  line : Fin length → RealIneq V
  /-- The final line is `0 ≥ 1`. -/
  last_contra : line ⟨length - 1, Nat.sub_lt length_pos Nat.one_pos⟩ = RealIneq.contra V
  /-- Every line is a clause axiom, a Boolean axiom, or semantically deduced from two earlier
  lines. -/
  valid : ∀ i : Fin length,
    (∃ cIdx : Fin F.length, line i = clauseToRealIneq (F.get cIdx)) ∨
    (∃ v : V, line i = RealIneq.nonneg v ∨ line i = RealIneq.leOne v) ∨
    (∃ j k : Fin length, j.1 < i.1 ∧ k.1 < i.1 ∧
      ∀ σ : V → Bool, (line j).Holds σ → (line k).Holds σ → (line i).Holds σ)

/-- Soundness of semantic cutting planes: if `F` admits a semantic CP refutation, then `F` is
unsatisfiable. -/
theorem SemanticCPRefutation.unsat {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (π : SemanticCPRefutation F) : ¬ F.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hall : ∀ i : Fin π.length, (π.line i).Holds σ := by
    intro i
    induction h : i.1 using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      rcases π.valid i with ⟨cIdx, hline⟩ | ⟨v, hline | hline⟩ | ⟨j, k, hj, hk, hsem⟩
      · rw [hline, clauseToRealIneq_holds_iff]
        exact (CNF.eval_eq_true_iff σ F).1 hσ _ (List.get_mem F cIdx)
      · rw [hline]; exact RealIneq.holds_nonneg v σ
      · rw [hline]; exact RealIneq.holds_leOne v σ
      · exact hsem σ (ih j.1 (h ▸ hj) j rfl) (ih k.1 (h ▸ hk) k rfl)
  have hlast := hall ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
  rw [π.last_contra] at hlast
  exact RealIneq.not_holds_contra σ hlast

/-- Any semantic cutting planes refutation of a CNF formula whose clauses are all nonempty has
length at least 2. -/
theorem SemanticCPRefutation.two_le_length {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (hne : ∀ c ∈ F, c ≠ []) (π : SemanticCPRefutation F) : 2 ≤ π.length := by
  by_contra hlt
  have hlen1 : π.length = 1 := by have := π.length_pos; omega
  let i0 : Fin π.length := ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
  have hi0_val : i0.1 = 0 := by omega
  rcases π.valid i0 with ⟨cIdx, hline⟩ | ⟨v, hline | hline⟩ | ⟨j, _, hj, _, _⟩
  · have hcontra : (clauseToRealIneq (F.get cIdx)).Holds = (RealIneq.contra V).Holds := by
      rw [← hline, π.last_contra]
    have hcne : F.get cIdx ≠ [] := hne _ (List.get_mem F cIdx)
    cases hget : F.get cIdx with
    | nil => exact hcne hget
    | cons lit _ =>
      let σ : V → Bool := fun _ ↦ lit.2
      have hsat : (F.get cIdx).eval σ = true := by
        rw [hget, Clause.eval_cons, Literal.eval_mk]
        simp [σ]
      have hholds : (clauseToRealIneq (F.get cIdx)).Holds σ :=
        (clauseToRealIneq_holds_iff _ σ).2 hsat
      rw [hcontra] at hholds
      exact RealIneq.not_holds_contra σ hholds
  · have h := π.last_contra
    rw [hline] at h
    have h0 := RealIneq.holds_nonneg v (fun _ ↦ false)
    rw [h] at h0
    exact RealIneq.not_holds_contra _ h0
  · have h := π.last_contra
    rw [hline] at h
    have h0 := RealIneq.holds_leOne v (fun _ ↦ false)
    rw [h] at h0
    exact RealIneq.not_holds_contra _ h0
  · omega

private theorem list_reverse_cons_getElem {α : Type*} (a : α) (l : List α)
    {u : ℕ} (hu : u < l.length) :
    (a :: l).reverse[u]'(by simp; omega) = l.reverse[u]'(by simp [hu]) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simp [hu])

private theorem list_reverse_cons_last {α : Type*} (a : α) (l : List α) :
    (a :: l).reverse[l.length]'(by simp) = a := by
  simp [List.reverse_cons]

/-- Every syntactic cutting planes refutation (`Cslib.Logic.PL.CuttingPlanes.IsProof`) of a CNF
formula `F` yields a `SemanticCPRefutation F` of at most the same length. -/
theorem CuttingPlanes.toSemanticCP {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    {ls : List (Ineq V)} (hpf : CuttingPlanes.IsProof F.toIneqs ls) (hcontra : Ineq.contra ∈ ls) :
    ∃ π : SemanticCPRefutation F, π.length ≤ ls.length := by
  classical
  -- Helper predicate: every line `t < l.length` in `l.reverse` is a valid semantic CP step.
  let StepOk (l : List (Ineq V)) (t : ℕ) (ht : t < l.length) : Prop :=
    let cur := ineqToRealIneq (l.reverse[t]'(by simp [ht]))
    (∃ cIdx : Fin F.length, cur = clauseToRealIneq (F.get cIdx)) ∨
    (∃ v : V, cur = RealIneq.nonneg v ∨ cur = RealIneq.leOne v) ∨
    (∃ j k : ℕ, ∃ (hj : j < t) (hk : k < t),
      ∀ σ : V → Bool,
        (ineqToRealIneq (l.reverse[j]'(by simp; omega))).Holds σ →
        (ineqToRealIneq (l.reverse[k]'(by simp; omega))).Holds σ → cur.Holds σ)
  have hlift : ∀ (a : Ineq V) (l : List (Ineq V)),
      (∀ t (ht : t < l.length), StepOk l t ht) →
      ∀ t (ht : t < l.length), StepOk (a :: l) t (by simp; omega) := by
    intro a l ih t ht
    simp only [StepOk, list_reverse_cons_getElem a l ht]
    rcases ih t ht with h1 | h2 | ⟨j, k, hj, hk, hsem⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨j, k, hj, hk, fun σ hj' hk' ↦ ?_⟩
      rw [list_reverse_cons_getElem a l (lt_trans hj ht)] at hj'
      rw [list_reverse_cons_getElem a l (lt_trans hk ht)] at hk'
      exact hsem σ hj' hk'
  have hstep : ∀ (l : List (Ineq V)), CuttingPlanes.IsProof F.toIneqs l →
      ∀ (t : ℕ) (ht : t < l.length), StepOk l t ht := by
    intro l hl
    induction hl with
    | nil => intro t ht; simp at ht
    | @hyp ls' I h hI ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        rcases hI with ⟨c, hc, rfl⟩
        obtain ⟨cIdx, hcIdx⟩ := List.mem_iff_get.1 hc
        left; exact ⟨cIdx, by rw [hcIdx]; ext v <;> simp [ineqToRealIneq, clauseToRealIneq]⟩
      · exact hlift I ls' ih t (by simp at ht; omega)
    | @nonneg ls' h v ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        right; left; refine ⟨v, Or.inl ?_⟩
        ext w <;> simp [ineqToRealIneq, RealIneq.nonneg, Ineq.nonneg, Finsupp.single_apply, eq_comm]
      · exact hlift _ ls' ih t (by simp at ht; omega)
    | @leOne ls' h v ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        right; left; refine ⟨v, Or.inr ?_⟩
        ext w
        · simp only [ineqToRealIneq, RealIneq.leOne, Ineq.leOne, Finsupp.single_apply, eq_comm]
          split_ifs <;> norm_num
        · simp [ineqToRealIneq, RealIneq.leOne, Ineq.leOne]
      · exact hlift _ ls' ih t (by simp at ht; omega)
    | @add ls' I J h hI hJ ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hI)
        obtain ⟨k, hk⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hJ)
        have hjlt : j.1 < ls'.length := by simpa using j.2
        have hklt : k.1 < ls'.length := by simpa using k.2
        right; right
        refine ⟨j.1, k.1, hjlt, hklt, fun σ hj' hk' ↦ ?_⟩
        rw [list_reverse_cons_getElem _ ls' hjlt, show ls'.reverse[j.1] = I from hj,
          ineqToRealIneq_holds_iff] at hj'
        rw [list_reverse_cons_getElem _ ls' hklt, show ls'.reverse[k.1] = J from hk,
          ineqToRealIneq_holds_iff] at hk'
        rw [ineqToRealIneq_holds_iff]
        exact Ineq.Holds.add hj' hk'
      · exact hlift _ ls' ih t (by simp at ht; omega)
    | @smul ls' I h c hc hI ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hI)
        have hjlt : j.1 < ls'.length := by simpa using j.2
        right; right
        refine ⟨j.1, j.1, hjlt, hjlt, fun σ hj' _ ↦ ?_⟩
        rw [list_reverse_cons_getElem _ ls' hjlt, show ls'.reverse[j.1] = I from hj,
          ineqToRealIneq_holds_iff] at hj'
        rw [ineqToRealIneq_holds_iff]
        exact Ineq.Holds.nsmul c hj'
      · exact hlift _ ls' ih t (by simp at ht; omega)
    | @div ls' I h c hc hdvd hI ih =>
      intro t ht
      by_cases hlast : t = ls'.length
      · subst hlast
        simp only [StepOk, list_reverse_cons_last]
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hI)
        have hjlt : j.1 < ls'.length := by simpa using j.2
        right; right
        refine ⟨j.1, j.1, hjlt, hjlt, fun σ hj' _ ↦ ?_⟩
        rw [list_reverse_cons_getElem _ ls' hjlt, show ls'.reverse[j.1] = I from hj,
          ineqToRealIneq_holds_iff] at hj'
        rw [ineqToRealIneq_holds_iff]
        exact Ineq.Holds.div hdvd hj'
      · exact hlift _ ls' ih t (by simp at ht; omega)
  let rev := ls.reverse
  obtain ⟨pos, hpos⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hcontra)
  let m := pos.1 + 1
  have hm_le : m ≤ rev.length := pos.2
  have hm_pos : 0 < m := Nat.succ_pos _
  refine ⟨{
    length := m
    length_pos := hm_pos
    line := fun i ↦ ineqToRealIneq (rev[i.1]'(lt_of_lt_of_le i.2 hm_le))
    last_contra := by
      have hidx : rev[m - 1]'(by omega) = Ineq.contra := by
        simpa only [m, Nat.add_sub_cancel, List.get_eq_getElem] using hpos
      rw [hidx]
      ext v <;> simp [ineqToRealIneq, RealIneq.contra, Ineq.contra]
    valid := fun i ↦ by
      have hi : i.1 < ls.length := by simpa [rev] using lt_of_lt_of_le i.2 hm_le
      rcases hstep ls hpf i.1 hi with h1 | h2 | ⟨j, k, hj, hk, hsem⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right
        exact ⟨⟨j, lt_trans hj i.2⟩, ⟨k, lt_trans hk i.2⟩, hj, hk, hsem⟩
  }, by simpa [rev] using hm_le⟩

/-- **Proposition 2.3 (`prop:CP-to-triangleDAG`, Sokolov 2017; Hrubeš–Pudlák 2018)**:
Any semantic cutting planes refutation of a CNF formula `F` yields, for any bipartition
`e : V ≃ V₁ ⊕ V₂` of its variables, a triangle-DAG solving `Search_F^{X, Y}` of the exact same
length. -/
theorem SemanticCPRefutation.exists_triangleDAG
    {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} (π : SemanticCPRefutation F) (e : V ≃ V₁ ⊕ V₂) :
    ∃ D : TriangleDAG (clauseSearchBipartite F π.unsat e), D.size = π.length := by
  classical
  have : Finite (V₁ ⊕ V₂) := Finite.of_equiv V e
  have : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
  have : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  let combine : (V₁ → Bool) × (V₂ → Bool) → V → Bool :=
    fun p v ↦ Sum.elim p.1 p.2 (e v)
  have hFne : 0 < F.length := by
    by_contra h0
    have hnil : F = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact π.unsat ⟨fun _ ↦ false, by simp [hnil]⟩
  let dummyOut : Fin F.length := ⟨0, hFne⟩
  let shapeOf : Fin π.length → Set ((V₁ → Bool) × (V₂ → Bool)) :=
    fun i ↦ {p | ¬ (π.line i).Holds (combine p)}
  have htri : ∀ i : Fin π.length, IsTriangle (shapeOf i) := by
    intro i
    let a : (V₁ → Bool) → ℝ := fun x ↦
      ∑ v₁ : V₁, (π.line i).coeff (e.symm (.inl v₁)) * if x v₁ then 1 else 0
    let b : (V₂ → Bool) → ℝ := fun y ↦
      (π.line i).bound - ∑ v₂ : V₂, (π.line i).coeff (e.symm (.inr v₂)) * if y v₂ then 1 else 0
    have hset : shapeOf i = {p | a p.1 < b p.2} := by
      ext ⟨x, y⟩
      simp only [shapeOf, Set.mem_ofPred_eq, RealIneq.Holds, not_le, RealIneq.lhs, a, b]
      have hsplit : (∑ v : V, (π.line i).coeff v * if combine (x, y) v then (1 : ℝ) else 0) =
          (∑ v₁ : V₁, (π.line i).coeff (e.symm (.inl v₁)) * if x v₁ then 1 else 0) +
          (∑ v₂ : V₂, (π.line i).coeff (e.symm (.inr v₂)) * if y v₂ then 1 else 0) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
        simp [combine]
      rw [hsplit]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact isTriangle_of_lt a b
  let ch : Fin π.length → Option (Fin π.length × Fin π.length) := fun i ↦
    if h : ∃ j k : Fin π.length, j.1 < i.1 ∧ k.1 < i.1 ∧
        ∀ σ : V → Bool, (π.line j).Holds σ → (π.line k).Holds σ → (π.line i).Holds σ then
      some (h.choose, h.choose_spec.choose)
    else
      none
  refine ⟨{
    size := π.length
    root := ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
    shape := shapeOf
    shape_mem := htri
    children := ch
    acyclic := fun v u w hch ↦ by
      simp only [ch] at hch
      split_ifs at hch with hex
      have hspec := hex.choose_spec.choose_spec
      have hpair := Option.some.inj hch
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨hspec.1, hspec.2.1⟩
    root_shape := by
      ext p
      simp only [shapeOf, Set.mem_ofPred_eq, Set.mem_univ, iff_true, π.last_contra]
      exact RealIneq.not_holds_contra _
    internal_cover := fun v u w hch p hp ↦ by
      simp only [ch] at hch
      split_ifs at hch with hex
      have hspec := hex.choose_spec.choose_spec
      have hpair := Option.some.inj hch
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      by_contra hnot
      simp only [Set.mem_union, not_or, shapeOf, Set.mem_ofPred_eq, not_not] at hnot hp
      exact hp (hspec.2.2 (combine p) hnot.1 hnot.2)
    leaf_sound := fun v hch ↦ by
      simp only [ch] at hch
      split_ifs at hch with hex
      rcases π.valid v with ⟨cIdx, hline⟩ | ⟨w, hline | hline⟩ | hsem
      · refine ⟨cIdx, fun p hp ↦ ?_⟩
        simp only [shapeOf, Set.mem_ofPred_eq, hline, clauseToRealIneq_holds_iff] at hp
        exact Bool.eq_false_iff.2 hp
      · refine ⟨dummyOut, fun p hp ↦ ?_⟩
        simp only [shapeOf, Set.mem_ofPred_eq, hline] at hp
        exact absurd (RealIneq.holds_nonneg w (combine p)) hp
      · refine ⟨dummyOut, fun p hp ↦ ?_⟩
        simp only [shapeOf, Set.mem_ofPred_eq, hline] at hp
        exact absurd (RealIneq.holds_leOne w (combine p)) hp
      · exact absurd hsem hex
  }, rfl⟩

end SemanticCP

/-! ### Resolution over Parities (`Res(⊕)`), Affine-DAGs, and Proposition 2.4 -/

section ResLin

/-- A linear form over `𝔽₂ = ZMod 2` on variables `V`. -/
abbrev LinearForm (V : Type*) := V → ZMod 2

/-- Evaluate a linear form `f` at `x : V → ZMod 2`. -/
def LinearForm.eval {V : Type*} [Fintype V] (f : LinearForm V) (x : V → ZMod 2) : ZMod 2 :=
  ∑ v : V, f v * x v

/-- Explicit sum formula for `LinearForm.eval`. -/
theorem LinearForm.eval_eq_sum {V : Type*} [Fintype V] (f : LinearForm V) (x : V → ZMod 2) :
    f.eval x = ∑ v : V, f v * x v := by rfl

/-- `LinearForm.eval` is additive in the linear form. -/
theorem LinearForm.eval_add {V : Type*} [Fintype V] (f g : LinearForm V) (x : V → ZMod 2) :
    (f + g).eval x = f.eval x + g.eval x := by
  simp only [LinearForm.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `LinearForm.eval` is homogeneous in the linear form. -/
theorem LinearForm.eval_smul {V : Type*} [Fintype V] (c : ZMod 2) (f : LinearForm V)
    (x : V → ZMod 2) : (c • f).eval x = c * f.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A linear equation `f(x) = a` over `𝔽₂`. -/
abbrev LinearEq (V : Type*) := LinearForm V × ZMod 2

/-- Satisfaction of a linear equation `f(x) = a`. -/
def LinearEq.Holds {V : Type*} [Fintype V] (eq : LinearEq V) (x : V → ZMod 2) : Prop :=
  eq.1.eval x = eq.2

/-- Semantic characterization of `LinearEq.Holds`. -/
theorem LinearEq.holds_iff {V : Type*} [Fintype V] (eq : LinearEq V) (x : V → ZMod 2) :
    eq.Holds x ↔ eq.1.eval x = eq.2 := by rfl

/-- A linear clause `⋁_i (f_i(x) = a_i)` (`sec-preliminaries.tex:54`). -/
abbrev LinearClause (V : Type*) := List (LinearEq V)

/-- Satisfaction of a linear clause: at least one disjunct holds. -/
def LinearClause.Holds {V : Type*} [Fintype V] (C : LinearClause V) (x : V → ZMod 2) : Prop :=
  ∃ eq ∈ C, eq.Holds x

/-- A linear system `⋀_i (f_i(x) = a_i)` over `𝔽₂`. -/
abbrev LinearSystem (V : Type*) := List (LinearEq V)

/-- Satisfaction of a linear system: every equation in the list holds. -/
def LinearSystem.Holds {V : Type*} [Fintype V] (Ψ : LinearSystem V) (x : V → ZMod 2) : Prop :=
  ∀ eq ∈ Ψ, eq.Holds x

/-- Semantic characterization of `LinearSystem.Holds`. -/
theorem LinearSystem.holds_iff {V : Type*} [Fintype V] (Ψ : LinearSystem V) (x : V → ZMod 2) :
    Ψ.Holds x ↔ ∀ eq ∈ Ψ, eq.1.eval x = eq.2 := by rfl

/-- Solution set `{x | Ψ.Holds x}` of a linear system `Ψ`. -/
@[expose]
def LinearSystem.solSet {V : Type*} [Fintype V] (Ψ : LinearSystem V) : Set (V → ZMod 2) :=
  {x | Ψ.Holds x}

/-- Negation of a linear clause as a linear system: `¬ (⋁ (f_i = a_i)) ↔ ⋀ (f_i = a_i + 1)`. -/
def LinearClause.negSystem {V : Type*} (C : LinearClause V) : LinearSystem V :=
  C.map fun eq ↦ (eq.1, eq.2 + 1)

/-- `x` satisfies `C.negSystem` iff `x` falsifies `C`. -/
theorem LinearClause.holds_negSystem_iff {V : Type*} [Fintype V]
    (C : LinearClause V) (x : V → ZMod 2) :
    C.negSystem.Holds x ↔ ¬ C.Holds x := by
  simp only [LinearSystem.Holds, LinearClause.negSystem, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, LinearClause.Holds, not_exists, not_and, LinearEq.Holds]
  refine forall₂_congr fun eq _ ↦ ?_
  have h2 : ∀ a b : ZMod 2, a = b + 1 ↔ a ≠ b := by decide
  exact h2 _ _

/-- Convert a Boolean assignment `σ : V → Bool` to `V → ZMod 2`. -/
@[expose]
def boolToZMod2 {V : Type*} (σ : V → Bool) : V → ZMod 2 :=
  fun v ↦ if σ v then 1 else 0

/-- Convert `x : V → ZMod 2` back to a Boolean assignment `V → Bool`. -/
@[expose]
def zMod2ToBool {V : Type*} (x : V → ZMod 2) : V → Bool :=
  fun v ↦ decide (x v = 1)

/-- `boolToZMod2` and `zMod2ToBool` form an equivalence `(V → Bool) ≃ (V → ZMod 2)`. -/
@[expose, simps]
def boolZMod2Equiv (V : Type*) : (V → Bool) ≃ (V → ZMod 2) where
  toFun := boolToZMod2
  invFun := zMod2ToBool
  left_inv σ := by
    funext v
    cases h : σ v <;> simp [boolToZMod2, zMod2ToBool, h]
  right_inv x := by
    funext v
    have h2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
    exact h2 (x v)

/-- Indicator linear form for a single variable `v`. -/
@[expose]
def varForm {V : Type*} [DecidableEq V] (v : V) : LinearForm V :=
  fun w ↦ if w = v then 1 else 0

/-- Evaluating `varForm v` returns `x v`. -/
@[simp]
theorem varForm_eval {V : Type*} [Fintype V] [DecidableEq V] (v : V) (x : V → ZMod 2) :
    (varForm v).eval x = x v := by
  simp [LinearForm.eval, varForm]

/-- Convert a propositional clause to a linear clause over `𝔽₂`. -/
def clauseToLinearClause {V : Type*} [DecidableEq V] (c : Clause V) : LinearClause V :=
  c.map fun l ↦ (varForm l.1, if l.2 then 1 else 0)

/-- `clauseToLinearClause c` holds at `x` iff `c.eval (zMod2ToBool x) = true`. -/
theorem clauseToLinearClause_holds_iff {V : Type*} [Fintype V] [DecidableEq V]
    (c : Clause V) (x : V → ZMod 2) :
    (clauseToLinearClause c).Holds x ↔ c.eval (zMod2ToBool x) = true := by
  rw [LinearClause.Holds, Clause.eval_eq_true_iff]
  simp only [clauseToLinearClause, List.mem_map, exists_exists_and_eq_and, LinearEq.Holds,
    varForm_eval, zMod2ToBool]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  have h2 : ∀ (z : ZMod 2) (b : Bool),
      (z = if b then 1 else 0) ↔ decide (z = 1) = b := by decide
  exact h2 (x l.1) l.2

/-- A `Res(⊕)` refutation of a CNF formula `F` of length `length` and resolution depth at most
`depth` (`sec-preliminaries.tex:57-68`). -/
structure ResLinRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  /-- Number of linear clauses in the refutation. -/
  length : ℕ
  /-- Positivity of length. -/
  length_pos : 0 < length
  /-- Resolution depth bound. -/
  depth : ℕ
  /-- Sequence of linear clauses. -/
  line : Fin length → LinearClause V
  /-- Resolution height of each line (`<` on resolution steps, `≤` on weakening steps). -/
  height : Fin length → ℕ
  /-- All heights are bounded by `depth`. -/
  height_le_depth : ∀ i, height i ≤ depth
  /-- The final clause is the empty clause `[]`. -/
  last_empty : line ⟨length - 1, Nat.sub_lt length_pos Nat.one_pos⟩ = []
  /-- Valid derivation step at each line, respecting `height`. -/
  valid : ∀ i : Fin length,
    (∃ cIdx : Fin F.length, line i = clauseToLinearClause (F.get cIdx)) ∨
    (∃ (j k : Fin length) (P : LinearForm V), j.1 < i.1 ∧ k.1 < i.1 ∧
      height j < height i ∧ height k < height i ∧
      (∀ x, ¬ (line i).Holds x → P.eval x = 0 → ¬ (line j).Holds x) ∧
      (∀ x, ¬ (line i).Holds x → P.eval x = 1 → ¬ (line k).Holds x)) ∨
    (∃ j : Fin length, j.1 < i.1 ∧ height j ≤ height i ∧
      ∀ x, (line j).Holds x → (line i).Holds x)

/-- Soundness of `Res(⊕)`: a refutation implies `F` is unsatisfiable. -/
theorem ResLinRefutation.unsat {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (π : ResLinRefutation F) : ¬ F.Satisfiable := by
  rintro ⟨σ, hσ⟩
  let x : V → ZMod 2 := boolToZMod2 σ
  have hx : zMod2ToBool x = σ := (boolZMod2Equiv V).left_inv σ
  have hall : ∀ i : Fin π.length, (π.line i).Holds x := by
    intro i
    induction h : i.1 using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      rcases π.valid i with ⟨cIdx, hline⟩ | ⟨j, k, P, hj, hk, _, _, h0, h1⟩ | ⟨j, hj, _, hsem⟩
      · rw [hline, clauseToLinearClause_holds_iff, hx]
        exact (CNF.eval_eq_true_iff σ F).1 hσ _ (List.get_mem F cIdx)
      · by_contra hni
        have hj' := ih j.1 (h ▸ hj) j rfl
        have hk' := ih k.1 (h ▸ hk) k rfl
        have h2 : P.eval x = 0 ∨ P.eval x = 1 := by
          have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact this _
        rcases h2 with hP0 | hP1
        · exact h0 x hni hP0 hj'
        · exact h1 x hni hP1 hk'
      · exact hsem x (ih j.1 (h ▸ hj) j rfl)
  have hlast := hall ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
  rw [π.last_empty] at hlast
  obtain ⟨_, heq, _⟩ := hlast
  cases heq

/-- An affine-DAG solving a total search problem `S` over `V → ZMod 2`
(`sec-preliminaries.tex:95-99`). -/
structure AffineDAG {V O : Type*} [Fintype V] (S : TotalSearchProblem (V → ZMod 2) O) where
  /-- Number of nodes (size) of the affine-DAG. -/
  size : ℕ
  /-- Distinguished root node. -/
  root : Fin size
  /-- Depth bound (maximum length of a root-to-leaf path). -/
  depth : ℕ
  /-- Linear system labeling each node. -/
  sys : Fin size → LinearSystem V
  /-- Height (max distance to a leaf) of each node, bounded by `depth`. -/
  nodeDepth : Fin size → ℕ
  /-- All node depths are bounded by `depth`. -/
  nodeDepth_le : ∀ v, nodeDepth v ≤ depth
  /-- Branching specification: `none` for a leaf, `some (P, u, w)` for an internal node querying
  `P` and branching to `u` on `P = 0` and `w` on `P = 1`. -/
  branch : Fin size → Option (LinearForm V × Fin size × Fin size)
  /-- Depth strictly decreases along every outgoing edge. -/
  branch_depth : ∀ v P u w, branch v = some (P, u, w) →
    nodeDepth u < nodeDepth v ∧ nodeDepth w < nodeDepth v
  /-- The root is labeled by the empty linear system (all of `𝔽₂^V`). -/
  root_sys : sys root = []
  /-- Soundness of the `P = 0` and `P = 1` outgoing edges. -/
  branch_sound : ∀ v P u w, branch v = some (P, u, w) →
    (∀ x, (sys v).Holds x → P.eval x = 0 → (sys u).Holds x) ∧
    (∀ x, (sys v).Holds x → P.eval x = 1 → (sys w).Holds x)
  /-- Soundness at leaves: every solution to `sys v` is valid for some output `o`. -/
  leaf_sound : ∀ v, branch v = none → ∃ o : O, (sys v).solSet ⊆ S.preimage o

/-- Search problem `Search_F` viewed over `V → ZMod 2`. -/
def clauseSearchZMod2 {V : Type*} (F : CNF V) (hunsat : ¬ F.Satisfiable) :
    TotalSearchProblem (V → ZMod 2) (Fin F.length) where
  rel x i := (F.get i).eval (zMod2ToBool x) = false
  total x := (clauseSearch F hunsat).total (zMod2ToBool x)

/-- Membership in a preimage of `clauseSearchZMod2`. -/
theorem mem_clauseSearchZMod2_preimage_iff {V : Type*} (F : CNF V) (hunsat : ¬ F.Satisfiable)
    (i : Fin F.length) (x : V → ZMod 2) :
    x ∈ (clauseSearchZMod2 F hunsat).preimage i ↔ (F.get i).eval (zMod2ToBool x) = false := by rfl

/-- **Proposition 2.4 (`prop:ResLin-to-affineDAG`, Efremenko–Garlík–Itsykson 2024)**:
A `Res(⊕)` refutation of a CNF formula `F` of length `L` and depth `D` yields an affine-DAG
solving `Search_F` of size `L` and depth `D`. -/
theorem ResLinRefutation.exists_affineDAG {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} (π : ResLinRefutation F) :
    ∃ D : AffineDAG (clauseSearchZMod2 F π.unsat), D.size = π.length ∧ D.depth = π.depth := by
  classical
  have hrep : ∀ i : Fin π.length, ∃ r : Fin π.length,
      r.1 ≤ i.1 ∧ π.height r ≤ π.height i ∧
      (∀ x, ¬ (π.line i).Holds x → ¬ (π.line r).Holds x) ∧
      ((∃ cIdx : Fin F.length, π.line r = clauseToLinearClause (F.get cIdx)) ∨
        ∃ (j k : Fin π.length) (P : LinearForm V), j.1 < r.1 ∧ k.1 < r.1 ∧
          π.height j < π.height r ∧ π.height k < π.height r ∧
          (∀ x, ¬ (π.line r).Holds x → P.eval x = 0 → ¬ (π.line j).Holds x) ∧
          (∀ x, ¬ (π.line r).Holds x → P.eval x = 1 → ¬ (π.line k).Holds x)) := by
    intro i
    induction h : i.1 using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      subst h
      rcases π.valid i with hax | hres | ⟨j, hj, hhj, hsem⟩
      · exact ⟨i, le_rfl, le_rfl, fun _ h' ↦ h', Or.inl hax⟩
      · exact ⟨i, le_rfl, le_rfl, fun _ h' ↦ h', Or.inr hres⟩
      · obtain ⟨r, hrle, hrh, hrsem, hrkind⟩ := ih j.1 hj j rfl
        exact ⟨r, le_trans hrle (le_of_lt hj), le_trans hrh hhj,
          fun x hni ↦ hrsem x (fun hjx ↦ hni (hsem x hjx)), hrkind⟩
  choose rep hrep_le hrep_h hrep_sem hrep_kind using hrep
  let rootIdx : Fin π.length := ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
  let sysOf : Fin π.length → LinearSystem V := fun i ↦
    if i = rootIdx then [] else (π.line (rep i)).negSystem
  have hsys_holds : ∀ (i : Fin π.length) (x : V → ZMod 2),
      (sysOf i).Holds x → ¬ (π.line (rep i)).Holds x := by
    intro i x hx
    by_cases hi : i = rootIdx
    · subst hi
      have hnil : ¬ (π.line rootIdx).Holds x := by
        rw [π.last_empty]; rintro ⟨_, hm, _⟩; cases hm
      exact hrep_sem rootIdx x hnil
    · simp only [sysOf, hi, ↓reduceIte] at hx
      exact (LinearClause.holds_negSystem_iff _ x).1 hx
  let br : Fin π.length → Option (LinearForm V × Fin π.length × Fin π.length) := fun i ↦
    if h : ∃ (j k : Fin π.length) (P : LinearForm V), j.1 < (rep i).1 ∧ k.1 < (rep i).1 ∧
        π.height j < π.height (rep i) ∧ π.height k < π.height (rep i) ∧
        (∀ x, ¬ (π.line (rep i)).Holds x → P.eval x = 0 → ¬ (π.line j).Holds x) ∧
        (∀ x, ¬ (π.line (rep i)).Holds x → P.eval x = 1 → ¬ (π.line k).Holds x) then
      some (h.choose_spec.choose_spec.choose, h.choose, h.choose_spec.choose)
    else
      none
  refine ⟨{
    size := π.length
    root := rootIdx
    depth := π.depth
    sys := sysOf
    nodeDepth := fun i ↦ π.height (rep i)
    nodeDepth_le := fun i ↦ π.height_le_depth (rep i)
    branch := br
    branch_depth := fun v P u w hbr ↦ by
      simp only [br] at hbr
      split_ifs at hbr with hex
      have hspec := hex.choose_spec.choose_spec.choose_spec
      have hpair := Option.some.inj hbr
      rcases Prod.mk.inj hpair with ⟨_, hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
      exact ⟨lt_of_le_of_lt (hrep_h _) hspec.2.2.1, lt_of_le_of_lt (hrep_h _) hspec.2.2.2.1⟩
    root_sys := by simp [sysOf]
    branch_sound := fun v P u w hbr ↦ by
      simp only [br] at hbr
      split_ifs at hbr with hex
      have hspec := hex.choose_spec.choose_spec.choose_spec
      have hpair := Option.some.inj hbr
      rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
      constructor
      · intro x hv hP0
        have hnj := hspec.2.2.2.2.1 x (hsys_holds v x hv) hP0
        by_cases hu : hex.choose = rootIdx
        · simp only [sysOf, hu, ↓reduceIte, LinearSystem.Holds]
          intro _ hm; cases hm
        · simp only [sysOf, hu, ↓reduceIte]
          exact (LinearClause.holds_negSystem_iff _ x).2 (hrep_sem _ x hnj)
      · intro x hv hP1
        have hnk := hspec.2.2.2.2.2 x (hsys_holds v x hv) hP1
        by_cases hw : hex.choose_spec.choose = rootIdx
        · simp only [sysOf, hw, ↓reduceIte, LinearSystem.Holds]
          intro _ hm; cases hm
        · simp only [sysOf, hw, ↓reduceIte]
          exact (LinearClause.holds_negSystem_iff _ x).2 (hrep_sem _ x hnk)
    leaf_sound := fun v hbr ↦ by
      simp only [br] at hbr
      split_ifs at hbr with hex
      rcases hrep_kind v with ⟨cIdx, hline⟩ | hres
      · refine ⟨cIdx, fun x hx ↦ ?_⟩
        have hnr := hsys_holds v x hx
        rw [hline, clauseToLinearClause_holds_iff] at hnr
        exact Bool.eq_false_iff.2 hnr
      · exact absurd hres hex
  }, rfl, rfl⟩

end ResLin

/-! ### Lemma 2.5 (`lem:blockToBinary`): Block Restriction Reductions -/

section BlockToBinary

/-- Restrict a `RealIneq` on `FullVar k b` to `BlockVar k b` by substituting
`x_{i, .inl a} := blockBits k i a`. -/
def RealIneq.restrictBlock {k b : ℕ} (I : RealIneq (FullVar k b)) : RealIneq (BlockVar k b) where
  coeff p := I.coeff (p.1, .inr p.2)
  bound := I.bound -
    ∑ i : Fin k, ∑ a : Fin (blockBitWidth k),
      I.coeff (i, .inl a) * if blockBits k i a then 1 else 0

/-- Restricting a `RealIneq` agrees with evaluating on `liftBlockAssign`. -/
theorem RealIneq.holds_restrictBlock_iff {k b : ℕ} (I : RealIneq (FullVar k b))
    (σ : BlockVar k b → Bool) :
    I.restrictBlock.Holds σ ↔ I.Holds (liftBlockAssign σ) := by
  simp only [RealIneq.Holds, RealIneq.lhs, RealIneq.restrictBlock]
  have hsplit : (∑ v : FullVar k b, I.coeff v * if liftBlockAssign σ v then (1 : ℝ) else 0) =
      (∑ i : Fin k, ∑ a : Fin (blockBitWidth k),
        I.coeff (i, .inl a) * if blockBits k i a then (1 : ℝ) else 0) +
      (∑ p : BlockVar k b, I.coeff (p.1, .inr p.2) * if σ p then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, liftBlockAssign_inl, liftBlockAssign_inr,
      Finset.sum_add_distrib]
    rfl
  rw [hsplit]
  constructor <;> intro h <;> linarith

/-- **Lemma 2.5 (Cutting Planes part, `lem:blockToBinary`, Beame–Impagliazzo–Sabharwal 2007)**:
A semantic cutting planes refutation of `BClique(G, k)` of length `L` yields one of
`BClique_block(G ⊓ completeKPartite k b, k)` of the same length `L`. -/
theorem SemanticCPRefutation.exists_bClique_to_block {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    {G : SimpleGraph (Fin k × (Fin b → Bool))} (π : SemanticCPRefutation (bCliqueCNF G)) :
    ∃ π' : SemanticCPRefutation (bCliqueBlockCNF (G ⊓ completeKPartite k b)),
      π'.length = π.length := by
  classical
  let G' := G ⊓ completeKPartite k b
  let tautLine : RealIneq (BlockVar k b) := RealIneq.nonneg (⟨0, hk⟩, ⟨0, hb⟩)
  let trLine : Fin π.length → RealIneq (BlockVar k b) := fun i ↦
    if i.1 = π.length - 1 then RealIneq.contra (BlockVar k b)
    else if h : ∃ cIdx : Fin (bCliqueCNF G).length,
        π.line i = clauseToRealIneq ((bCliqueCNF G).get cIdx) then
      if h' : ∃ c' ∈ bCliqueBlockCNF G',
          ∀ σ, ((bCliqueCNF G).get h.choose).eval (liftBlockAssign σ) = c'.eval σ then
        clauseToRealIneq h'.choose
      else
        tautLine
    else if ∃ v : FullVar k b, π.line i = RealIneq.nonneg v ∨ π.line i = RealIneq.leOne v then
      tautLine
    else
      (π.line i).restrictBlock
  have htr_holds : ∀ (i : Fin π.length) (σ : BlockVar k b → Bool),
      (trLine i).Holds σ ↔ (π.line i).Holds (liftBlockAssign σ) := by
    intro i σ
    simp only [trLine]
    split_ifs with hlast hax hblk hbool
    · have hi : i = ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := Fin.ext hlast
      rw [hi, π.last_contra]
      simp [RealIneq.not_holds_contra]
    · have hspec := hax.choose_spec
      have hspec' := hblk.choose_spec.2 σ
      conv_rhs => rw [hspec]
      rw [clauseToRealIneq_holds_iff, clauseToRealIneq_holds_iff, hspec']
    · have hmem := List.get_mem (bCliqueCNF G) hax.choose
      rcases eval_bCliqueCNF_liftBlockAssign G _ hmem with htaut | hex
      · have hspec := hax.choose_spec
        rw [hspec, clauseToRealIneq_holds_iff, htaut σ]
        exact iff_of_true (RealIneq.holds_nonneg _ σ) rfl
      · exact absurd hex hblk
    · rcases hbool with ⟨v, hne | hle⟩
      · rw [hne]; exact iff_of_true (RealIneq.holds_nonneg _ σ) (RealIneq.holds_nonneg v _)
      · rw [hle]; exact iff_of_true (RealIneq.holds_nonneg _ σ) (RealIneq.holds_leOne v _)
    · exact RealIneq.holds_restrictBlock_iff _ σ
  refine ⟨{
    length := π.length
    length_pos := π.length_pos
    line := trLine
    last_contra := by simp [trLine]
    valid := fun i ↦ by
      by_cases hlast : i.1 = π.length - 1
      · rcases π.valid i with ⟨cIdx, hline⟩ | ⟨v, hline | hline⟩ | ⟨j, k', hj, hk', hsem⟩
        · exfalso
          have hi : i = ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := Fin.ext hlast
          have hc : (bCliqueCNF G).get cIdx ≠ [] := by
            rcases (mem_bCliqueCNF_iff G _).1 (List.get_mem _ cIdx) with
              ⟨_, _, _, _, _, _, heq⟩ | ⟨_, w, hno, heq⟩
            · rw [heq]; intro hnil
              have hlen := congrArg List.length hnil
              rw [fullPairClause_length, List.length_nil] at hlen; omega
            · rw [heq]; intro hnil
              have hlen := congrArg List.length hnil
              rw [invalidBlockClause_length, List.length_nil] at hlen
              have hpow := le_two_pow_blockBitWidth k
              have hk1 : k ≤ 1 := by simpa [hlen] using hpow
              exact hno ⟨0, hk⟩ (funext fun x ↦ absurd x.2 (by omega))
          cases hget : (bCliqueCNF G).get cIdx with
          | nil => exact hc hget
          | cons lit _ =>
            have h1 : (clauseToRealIneq ((bCliqueCNF G).get cIdx)).Holds (fun _ ↦ lit.2) := by
              rw [clauseToRealIneq_holds_iff, hget, Clause.eval_cons, Literal.eval_mk]; simp
            rw [← hline, hi, π.last_contra] at h1
            exact RealIneq.not_holds_contra _ h1
        · exfalso
          have hi : i = ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := Fin.ext hlast
          have h1 := RealIneq.holds_nonneg v (fun _ ↦ false)
          rw [← hline, hi, π.last_contra] at h1
          exact RealIneq.not_holds_contra _ h1
        · exfalso
          have hi : i = ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := Fin.ext hlast
          have h1 := RealIneq.holds_leOne v (fun _ ↦ false)
          rw [← hline, hi, π.last_contra] at h1
          exact RealIneq.not_holds_contra _ h1
        · right; right
          refine ⟨j, k', hj, hk', fun σ hj' hk' ↦ ?_⟩
          rw [htr_holds] at hj' hk' ⊢
          exact hsem (liftBlockAssign σ) hj' hk'
      · simp only [trLine, hlast, ↓reduceIte]
        split_ifs with hax hblk hbool
        · left
          obtain ⟨cIdx', hcIdx'⟩ := List.mem_iff_get.1 hblk.choose_spec.1
          exact ⟨cIdx', by rw [hcIdx']⟩
        · right; left; exact ⟨(⟨0, hk⟩, ⟨0, hb⟩), Or.inl rfl⟩
        · right; left; exact ⟨(⟨0, hk⟩, ⟨0, hb⟩), Or.inl rfl⟩
        · rcases π.valid i with h1 | h2 | ⟨j, k', hj, hk', hsem⟩
          · exact absurd h1 hax
          · exact absurd h2 hbool
          · right; right
            refine ⟨j, k', hj, hk', fun σ hj' hk' ↦ ?_⟩
            rw [htr_holds] at hj' hk'
            rw [RealIneq.holds_restrictBlock_iff]
            exact hsem (liftBlockAssign σ) hj' hk'
  }, rfl⟩

/-- Restrict a linear form on `FullVar k b` to `BlockVar k b` by substituting
`x_{i, .inl a} := blockBits k i a`, yielding `(restrictedForm, constantShift)`. -/
def LinearForm.restrictBlock {k b : ℕ} (f : LinearForm (FullVar k b)) :
    LinearForm (BlockVar k b) × ZMod 2 :=
  (fun p ↦ f (p.1, .inr p.2),
    ∑ i : Fin k, ∑ a : Fin (blockBitWidth k),
      f (i, .inl a) * if blockBits k i a then 1 else 0)

/-- Evaluating `f` at `boolToZMod2 (liftBlockAssign (zMod2ToBool x))` splits via `restrictBlock`. -/
theorem LinearForm.eval_restrictBlock {k b : ℕ} (f : LinearForm (FullVar k b))
    (x : BlockVar k b → ZMod 2) :
    f.eval (boolToZMod2 (liftBlockAssign (zMod2ToBool x))) =
      (f.restrictBlock.1).eval x + f.restrictBlock.2 := by
  simp only [LinearForm.eval, LinearForm.restrictBlock]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  change f (i, .inr a) * (if decide (x (i, a) = 1) = true then (1 : ZMod 2) else 0) =
    f (i, .inr a) * x (i, a)
  have h2 : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
  rw [h2 (x (i, a))]

/-- Restrict a linear clause on `FullVar k b` to `BlockVar k b`. -/
def LinearClause.restrictBlock {k b : ℕ} (C : LinearClause (FullVar k b)) :
    LinearClause (BlockVar k b) :=
  C.map fun eq ↦ (eq.1.restrictBlock.1, eq.2 + eq.1.restrictBlock.2)

/-- Satisfaction of a restricted linear clause agrees with evaluating on the lifted assignment. -/
theorem LinearClause.holds_restrictBlock_iff {k b : ℕ} (C : LinearClause (FullVar k b))
    (x : BlockVar k b → ZMod 2) :
    C.restrictBlock.Holds x ↔ C.Holds (boolToZMod2 (liftBlockAssign (zMod2ToBool x))) := by
  simp only [LinearClause.Holds, LinearClause.restrictBlock, List.mem_map,
    exists_exists_and_eq_and, LinearEq.Holds, LinearForm.eval_restrictBlock]
  refine exists_congr fun eq ↦ and_congr_right fun _ ↦ ?_
  have h2 : ∀ a c d : ZMod 2, a = c + d ↔ a + d = c := by decide
  exact h2 _ _ _

/-- **Lemma 2.5 (`Res(⊕)` part, `lem:blockToBinary`, Beame–Impagliazzo–Sabharwal 2007)**:
A `Res(⊕)` refutation of `BClique(G, k)` of length `L` and depth `D` yields one of
`BClique_block(G ⊓ completeKPartite k b, k)` of length at most `L` and depth `D`. -/
theorem ResLinRefutation.exists_bClique_to_block {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} (π : ResLinRefutation (bCliqueCNF G)) :
    ∃ π' : ResLinRefutation (bCliqueBlockCNF (G ⊓ completeKPartite k b)),
      π'.length ≤ π.length ∧ π'.depth = π.depth := by
  classical
  let G' := G ⊓ completeKPartite k b
  let trClause : Fin π.length → LinearClause (BlockVar k b) := fun i ↦
    if h : ∃ cIdx : Fin (bCliqueCNF G).length,
        π.line i = clauseToLinearClause ((bCliqueCNF G).get cIdx) then
      if h' : ∃ c' ∈ bCliqueBlockCNF G',
          ∀ σ, ((bCliqueCNF G).get h.choose).eval (liftBlockAssign σ) = c'.eval σ then
        clauseToLinearClause h'.choose
      else
        (π.line i).restrictBlock
    else
      (π.line i).restrictBlock
  have htr_holds : ∀ (i : Fin π.length) (x : BlockVar k b → ZMod 2),
      (trClause i).Holds x ↔ (π.line i).Holds (boolToZMod2 (liftBlockAssign (zMod2ToBool x))) := by
    intro i x
    simp only [trClause]
    split_ifs with hax hblk
    · have hspec := hax.choose_spec
      have hspec' := hblk.choose_spec.2 (zMod2ToBool x)
      have hinv : zMod2ToBool (boolToZMod2 (liftBlockAssign (zMod2ToBool x))) =
          liftBlockAssign (zMod2ToBool x) := (boolZMod2Equiv _).left_inv _
      conv_rhs => rw [hspec]
      rw [clauseToLinearClause_holds_iff, clauseToLinearClause_holds_iff, hinv, hspec']
    · exact LinearClause.holds_restrictBlock_iff _ x
    · exact LinearClause.holds_restrictBlock_iff _ x
  let isNonTaut : Fin π.length → Bool := fun i ↦ decide (∃ x, ¬ (trClause i).Holds x)
  let kept : List (Fin π.length) := (List.finRange π.length).filter isNonTaut
  have hlast_mem : (⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ : Fin π.length) ∈ kept := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, decide_eq_true ⟨fun _ ↦ 0, ?_⟩⟩
    rw [htr_holds, π.last_empty]
    rintro ⟨_, hm, _⟩; cases hm
  have hkept_sorted : kept.Pairwise (fun a b : Fin π.length ↦ a.1 < b.1) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  have hkept_pos : 0 < kept.length := List.length_pos_of_mem hlast_mem
  have hkept_last : kept[kept.length - 1]'(Nat.sub_lt hkept_pos Nat.one_pos) =
      ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := by
    obtain ⟨pos, hpos⟩ := List.mem_iff_get.1 hlast_mem
    have hle : pos.1 ≤ kept.length - 1 := Nat.le_sub_one_of_lt pos.2
    rcases eq_or_lt_of_le hle with heq | hlt
    · simpa [heq] using hpos
    · exfalso
      have hlt' := List.pairwise_iff_getElem.1 hkept_sorted pos.1 (kept.length - 1)
        pos.2 (Nat.sub_lt hkept_pos Nat.one_pos) hlt
      have hval : kept[pos.1].1 = π.length - 1 := congrArg Fin.val hpos
      have hbd := (kept[kept.length - 1]'(Nat.sub_lt hkept_pos Nat.one_pos)).2
      omega
  have hfind : ∀ (j : Fin π.length) (i : Fin kept.length),
      j.1 < (kept.get i).1 → (∃ x, ¬ (trClause j).Holds x) →
      ∃ j' : Fin kept.length, j'.1 < i.1 ∧ kept.get j' = j := by
    intro j i hj hnt
    have hmem : j ∈ kept := List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true hnt⟩
    obtain ⟨j', hj'⟩ := List.mem_iff_get.1 hmem
    refine ⟨j', ?_, hj'⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have : j = kept.get i := by rw [← hj', Fin.ext heq]
      omega
    · have hgt := List.pairwise_iff_getElem.1 hkept_sorted i.1 j'.1 i.2 j'.2 hlt
      have hjeq : j.1 = kept[j'.1].1 := congrArg Fin.val hj'.symm
      have hieq : (kept.get i).1 = kept[i.1].1 := rfl
      omega
  refine ⟨{
    length := kept.length
    length_pos := hkept_pos
    depth := π.depth
    line := fun i ↦ trClause (kept.get i)
    height := fun i ↦ π.height (kept.get i)
    height_le_depth := fun i ↦ π.height_le_depth _
    last_empty := by
      have hget : kept.get ⟨kept.length - 1, Nat.sub_lt hkept_pos Nat.one_pos⟩ =
          ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ := hkept_last
      rw [hget]
      simp only [trClause]
      split_ifs with hax hblk
      · exfalso
        have hc := hax.choose_spec
        have hlast : π.line ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ = [] := π.last_empty
        have hnil : (bCliqueCNF G).get hax.choose = [] := by
          cases h : (bCliqueCNF G).get hax.choose
          · rfl
          · rw [h, hlast] at hc
            simp [clauseToLinearClause] at hc
        rcases (mem_bCliqueCNF_iff G _).1 (List.get_mem _ hax.choose) with
          ⟨i, j, _, _, hij, _, heq⟩ | ⟨i, w, hno, heq⟩
        · rw [hnil] at heq
          have hlen := congrArg List.length heq
          rw [List.length_nil, fullPairClause_length] at hlen
          have hbw : blockBitWidth k = 0 := by omega
          have hpow := le_two_pow_blockBitWidth k
          have hk1 : k ≤ 1 := by simpa [hbw] using hpow
          exact hij (Fin.ext (by omega))
        · rw [hnil] at heq
          have hlen := congrArg List.length heq
          rw [List.length_nil, invalidBlockClause_length] at hlen
          have hbw : blockBitWidth k = 0 := hlen.symm
          have hpow := le_two_pow_blockBitWidth k
          have hk1 : k ≤ 1 := by simpa [hbw] using hpow
          have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i.elim0)
          exact hno ⟨0, hkpos⟩ (funext fun x ↦ absurd x.2 (by omega))
      · simp [π.last_empty, LinearClause.restrictBlock]
      · simp [π.last_empty, LinearClause.restrictBlock]
    valid := fun i ↦ by
      have horig_nt : ∃ x, ¬ (trClause (kept.get i)).Holds x :=
        of_decide_eq_true (List.mem_filter.1 (List.get_mem kept i)).2
      rcases π.valid (kept.get i) with ⟨cIdx, hline⟩ | ⟨j, k', P, hj, hk', hhj, hhk, h0, h1⟩ |
          ⟨j, hj, hhj, hsem⟩
      · left
        have hax : ∃ cIdx, π.line (kept.get i) = clauseToLinearClause ((bCliqueCNF G).get cIdx) :=
          ⟨cIdx, hline⟩
        have hmem := List.get_mem (bCliqueCNF G) hax.choose
        rcases eval_bCliqueCNF_liftBlockAssign G _ hmem with htaut | hblk
        · exfalso
          obtain ⟨x, hx⟩ := horig_nt
          have hspec := hax.choose_spec
          have hinv : zMod2ToBool (boolToZMod2 (liftBlockAssign (zMod2ToBool x))) =
              liftBlockAssign (zMod2ToBool x) := (boolZMod2Equiv _).left_inv _
          rw [htr_holds, hspec, clauseToLinearClause_holds_iff, hinv] at hx
          exact hx (htaut (zMod2ToBool x))
        · obtain ⟨cIdx', hcIdx'⟩ := List.mem_iff_get.1 hblk.choose_spec.1
          refine ⟨cIdx', ?_⟩
          change (if h : ∃ cIdx, π.line (kept.get i) =
              clauseToLinearClause ((bCliqueCNF G).get cIdx) then
            if h' : ∃ c' ∈ bCliqueBlockCNF G',
                ∀ σ, ((bCliqueCNF G).get h.choose).eval (liftBlockAssign σ) = c'.eval σ then
              clauseToLinearClause h'.choose
            else (π.line (kept.get i)).restrictBlock
          else (π.line (kept.get i)).restrictBlock) =
            clauseToLinearClause ((bCliqueBlockCNF G').get cIdx')
          rw [dite_eq_left hax, dite_eq_left hblk, hcIdx']
      · let Pr := P.restrictBlock.1
        let shift := P.restrictBlock.2
        have hP0 : ∀ x, ¬ (trClause (kept.get i)).Holds x → Pr.eval x = shift →
            ¬ (trClause j).Holds x := by
          intro x hni hPr
          rw [htr_holds] at hni ⊢
          apply h0 _ hni
          rw [LinearForm.eval_restrictBlock, hPr]
          have h2 : ∀ s : ZMod 2, s + s = 0 := by decide
          exact h2 shift
        have hP1 : ∀ x, ¬ (trClause (kept.get i)).Holds x → Pr.eval x = shift + 1 →
            ¬ (trClause k').Holds x := by
          intro x hni hPr
          rw [htr_holds] at hni ⊢
          apply h1 _ hni
          rw [LinearForm.eval_restrictBlock, hPr]
          have h2 : ∀ s : ZMod 2, (s + 1) + s = 1 := by decide
          exact h2 shift
        by_cases hjnt : ∃ x, ¬ (trClause j).Holds x
        · by_cases hknt : ∃ x, ¬ (trClause k').Holds x
          · obtain ⟨j', hj'lt, hj'eq⟩ := hfind j i hj hjnt
            obtain ⟨k'', hk'lt, hk'eq⟩ := hfind k' i hk' hknt
            right; left
            have h2s : shift = 0 ∨ shift = 1 := by
              have : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
              exact this shift
            rcases h2s with hs0 | hs1
            · refine ⟨j', k'', Pr, hj'lt, hk'lt, hj'eq.symm ▸ hhj, hk'eq.symm ▸ hhk, ?_, ?_⟩
              · intro x hni hPx; rw [hj'eq]; exact hP0 x hni (hs0.symm ▸ hPx)
              · intro x hni hPx; rw [hk'eq]; exact hP1 x hni (by rw [hs0, zero_add]; exact hPx)
            · refine ⟨k'', j', Pr, hk'lt, hj'lt, hk'eq.symm ▸ hhk, hj'eq.symm ▸ hhj, ?_, ?_⟩
              · intro x hni hPx; rw [hk'eq]; exact hP1 x hni (by rw [hs1, hPx]; decide)
              · intro x hni hPx; rw [hj'eq]; exact hP0 x hni (hs1.symm ▸ hPx)
          · push Not at hknt
            obtain ⟨j', hj'lt, hj'eq⟩ := hfind j i hj hjnt
            right; right
            refine ⟨j', hj'lt, le_of_lt (hj'eq.symm ▸ hhj), fun x hjx ↦ ?_⟩
            by_contra hni
            have h2 : Pr.eval x = shift ∨ Pr.eval x = shift + 1 := by
              have : ∀ a s : ZMod 2, a = s ∨ a = s + 1 := by decide
              exact this _ _
            rcases h2 with hPs | hPs1
            · exact hP0 x hni hPs (hj'eq ▸ hjx)
            · exact hP1 x hni hPs1 (hknt x)
        · push Not at hjnt
          have hknt : ∃ x, ¬ (trClause k').Holds x := by
            obtain ⟨x, hx⟩ := horig_nt
            refine ⟨x, ?_⟩
            have h2 : Pr.eval x = shift ∨ Pr.eval x = shift + 1 := by
              have : ∀ a s : ZMod 2, a = s ∨ a = s + 1 := by decide
              exact this _ _
            rcases h2 with hPs | hPs1
            · exact absurd (hjnt x) (hP0 x hx hPs)
            · exact hP1 x hx hPs1
          obtain ⟨k'', hk'lt, hk'eq⟩ := hfind k' i hk' hknt
          right; right
          refine ⟨k'', hk'lt, le_of_lt (hk'eq.symm ▸ hhk), fun x hkx ↦ ?_⟩
          by_contra hni
          have h2 : Pr.eval x = shift ∨ Pr.eval x = shift + 1 := by
            have : ∀ a s : ZMod 2, a = s ∨ a = s + 1 := by decide
            exact this _ _
          rcases h2 with hPs | hPs1
          · exact hP0 x hni hPs (hjnt x)
          · exact hP1 x hni hPs1 (hk'eq ▸ hkx)
      · have hjnt : ∃ x, ¬ (trClause j).Holds x := by
          obtain ⟨x, hx⟩ := horig_nt
          refine ⟨x, fun hjx ↦ hx ?_⟩
          rw [htr_holds] at hjx ⊢
          exact hsem _ hjx
        obtain ⟨j', hj'lt, hj'eq⟩ := hfind j i hj hjnt
        right; right
        refine ⟨j', hj'lt, hj'eq.symm ▸ hhj, fun x hjx ↦ ?_⟩
        rw [htr_holds] at hjx ⊢
        exact hsem _ (hj'eq ▸ hjx)
  }, by simpa [kept] using List.length_filter_le isNonTaut (List.finRange π.length), rfl⟩

end BlockToBinary

end Papers.arxiv_2605_10941
