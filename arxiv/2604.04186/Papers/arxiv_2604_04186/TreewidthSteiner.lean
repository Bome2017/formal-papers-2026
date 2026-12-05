module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04186.Defs
import Papers.arxiv_2604_04186.CentroidDecomp
import Papers.arxiv_2604_04186.VertexGadget
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

/-!
# Steiner DAG Cover with Bounded Pathwidth for Treewidth-`tw` Digraphs (Theorem 3)

Formalizes Theorem 3 (`thm:treewidth`, Section 4, `main.tex`
lines 677–803):

Every `n`-vertex weighted digraph `G` of treewidth `tw` admits an exact Steiner
`(1, 2, O(n · tw · log n))`-DAG cover `{D₁, D₂}` where BOTH DAGs have pathwidth
`O(tw · log n)`.

Construction:
1. Build a balanced-separator centroid decomposition tree `T` (`CentroidDecomp`) of height
   `≤ Nat.log 2 n + 1`, with DFS preorder bijection `σ : V ≃ Fin n` and its reversal
   `σ_rev v = (σ v).rev`.
2. Index all `(p, x)` with `p : T.Node` and `x ∈ p.bag` (`A (p, x) := p.verts`).
3. Form `D₁ := gadgetUnion G A σ center` and `D₂ := gadgetUnion G A σ_rev center` (`VertexGadget`),
   embedded into the shared Steiner vertex type `S₁ ⊕ S₂`.
4. Since every `p.verts` is a contiguous interval in `σ` (and in `σ_rev`) and every vertex belongs
   to `≤ (tw + 1) · (Nat.log 2 n + 1)` gadgets, each `D_i` admits an `n`-bag path decomposition
   of width `≤ 2 · (tw + 1) · (Nat.log 2 n + 1) = O(tw · log n)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

universe u

section SteinerEmbedding

variable {V S₁ S₂ : Type*}

/-- Embed a Steiner digraph `D` on `V ⊕ S₁` into `V ⊕ (S₁ ⊕ S₂)` by leaving `S₂` isolated. -/
private def embedSteinerLeft (D : WeightedDigraph (V ⊕ S₁)) (S₂ : Type*) :
    WeightedDigraph (V ⊕ (S₁ ⊕ S₂)) where
  Adj
    | .inl u, .inl v => D.Adj (.inl u) (.inl v)
    | .inl u, .inr (.inl s) => D.Adj (.inl u) (.inr s)
    | .inr (.inl s), .inl v => D.Adj (.inr s) (.inl v)
    | .inr (.inl s), .inr (.inl t) => D.Adj (.inr s) (.inr t)
    | _, _ => False
  loopless
    | .inl u, h => D.loopless (.inl u) h
    | .inr (.inl s), h => D.loopless (.inr s) h
    | .inr (.inr _), h => h
  weight
    | .inl u, .inl v => D.weight (.inl u) (.inl v)
    | .inl u, .inr (.inl s) => D.weight (.inl u) (.inr s)
    | .inr (.inl s), .inl v => D.weight (.inr s) (.inl v)
    | .inr (.inl s), .inr (.inl t) => D.weight (.inr s) (.inr t)
    | _, _ => 0
  weight_nonneg {x y} h := by
    cases x with
    | inl u => cases y with
      | inl v => exact D.weight_nonneg h
      | inr t => cases t with
        | inl s => exact D.weight_nonneg h
        | inr _ => exact False.elim h
    | inr t => cases t with
      | inl s => cases y with
        | inl v => exact D.weight_nonneg h
        | inr t' => cases t' with
          | inl s' => exact D.weight_nonneg h
          | inr _ => exact False.elim h
      | inr _ => exact False.elim h

/-- Pullback of a weighted digraph along a vertex equivalence. -/
private def comapEquiv {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) : WeightedDigraph W where
  Adj u v := D.Adj (e u) (e v)
  loopless u h := D.loopless (e u) h
  weight u v := D.weight (e u) (e v)
  weight_nonneg h := D.weight_nonneg h

/-- Embed a Steiner digraph `D` on `V ⊕ S₂` into `V ⊕ (S₁ ⊕ S₂)` by leaving `S₁` isolated. -/
private def embedSteinerRight (S₁ : Type*) (D : WeightedDigraph (V ⊕ S₂)) :
    WeightedDigraph (V ⊕ (S₁ ⊕ S₂)) :=
  comapEquiv (Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm S₁ S₂)) (embedSteinerLeft D S₁)

private def liftLeftFun : V ⊕ S₁ → V ⊕ (S₁ ⊕ S₂)
  | .inl v => .inl v
  | .inr s => .inr (.inl s)

private lemma liftLeftFun_injective :
    Function.Injective (liftLeftFun (V := V) (S₁ := S₁) (S₂ := S₂)) := by
  intro a b h
  cases a with
  | inl u => cases b with
    | inl v => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr _ => cases h
  | inr s => cases b with
    | inl _ => cases h
    | inr t => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

private lemma embedSteinerLeft_adj_lift {D : WeightedDigraph (V ⊕ S₁)} {a b : V ⊕ S₁} :
    (embedSteinerLeft D S₂).Adj (liftLeftFun a) (liftLeftFun b) ↔ D.Adj a b := by
  cases a <;> cases b <;> rfl

private lemma embedSteinerLeft_weight_lift {D : WeightedDigraph (V ⊕ S₁)} {a b : V ⊕ S₁} :
    (embedSteinerLeft D S₂).weight (liftLeftFun a) (liftLeftFun b) = D.weight a b := by
  cases a <;> cases b <;> rfl

private lemma embedSteinerLeft_not_adj_right_left {D : WeightedDigraph (V ⊕ S₁)}
    (x : V ⊕ (S₁ ⊕ S₂)) (s : S₂) : ¬ (embedSteinerLeft D S₂).Adj x (.inr (.inr s)) := by
  cases x with
  | inl _ => intro h; exact h
  | inr t => cases t <;> (intro h; exact h)

private lemma embedSteinerLeft_not_adj_right_out {D : WeightedDigraph (V ⊕ S₁)}
    (s : S₂) (y : V ⊕ (S₁ ⊕ S₂)) : ¬ (embedSteinerLeft D S₂).Adj (.inr (.inr s)) y := by
  intro h; exact h

private lemma embedSteinerLeft_isDAG [Finite V] [Finite S₁] {D : WeightedDigraph (V ⊕ S₁)}
    (hD : D.IsDAG) :
    (embedSteinerLeft D S₂).IsDAG := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype S₁ := Fintype.ofFinite S₁
  obtain ⟨ord, hord⟩ := hD.exists_topologicalOrder
  rw [WeightedDigraph.isTopologicalOrder_iff] at hord
  let rk : V ⊕ (S₁ ⊕ S₂) → ℕ
    | .inl u => (ord (.inl u)).1
    | .inr (.inl s) => (ord (.inr s)).1
    | .inr (.inr _) => 0
  refine WeightedDigraph.isDAG_of_rank rk fun x y hxy ↦ ?_
  cases x with
  | inl u => cases y with
    | inl v => exact hord hxy
    | inr t => cases t with
      | inl s => exact hord hxy
      | inr s => exact (embedSteinerLeft_not_adj_right_left _ s hxy).elim
  | inr t => cases t with
    | inl s => cases y with
      | inl v => exact hord hxy
      | inr t' => cases t' with
        | inl s' => exact hord hxy
        | inr s' => exact (embedSteinerLeft_not_adj_right_left _ s' hxy).elim
    | inr s => exact (embedSteinerLeft_not_adj_right_out s _ hxy).elim

private lemma embedSteinerLeft_dist_inl (D : WeightedDigraph (V ⊕ S₁)) (u v : V) :
    (embedSteinerLeft D S₂).dist (.inl u) (.inl v) = D.dist (.inl u) (.inl v) := by
  apply le_antisymm
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hmap : ∀ {a b : V ⊕ S₁} (w : D.DWalk a b),
        ∃ w' : (embedSteinerLeft D S₂).DWalk (liftLeftFun a) (liftLeftFun b),
          w'.walkWeight = w.walkWeight := by
      intro a b w
      induction w with
      | nil => exact ⟨.nil, by simp⟩
      | @cons a b c hab q ih =>
        obtain ⟨q', hq'⟩ := ih
        refine ⟨.cons (embedSteinerLeft_adj_lift.mpr hab) q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
          embedSteinerLeft_weight_lift, hq']
    obtain ⟨p', hp'⟩ := hmap p
    exact hp' ▸ (embedSteinerLeft D S₂).dist_le_walkWeight p'
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hpull : ∀ {a b : V ⊕ S₁}
        (w : (embedSteinerLeft D S₂).DWalk (liftLeftFun a) (liftLeftFun b)),
        ∃ w' : D.DWalk a b, w'.walkWeight = w.walkWeight := by
      intro a b w
      generalize ha : liftLeftFun (S₂ := S₂) a = x₁ at w
      generalize hb : liftLeftFun (S₂ := S₂) b = x₂ at w
      induction w generalizing a b with
      | nil =>
        have hab : a = b := liftLeftFun_injective (ha.trans hb.symm)
        subst hab
        exact ⟨.nil, by simp⟩
      | @cons x₁ x₂ x₃ h₁₂ q ih =>
        subst ha
        cases x₂ with
        | inl z =>
          obtain ⟨q', hq'⟩ := ih (a := .inl z) rfl hb
          refine ⟨.cons (embedSteinerLeft_adj_lift.mp h₁₂) q', ?_⟩
          rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
            ← embedSteinerLeft_weight_lift (a := a) (b := .inl z), hq']
          rfl
        | inr t₂ =>
          cases t₂ with
          | inl s₂ =>
            obtain ⟨q', hq'⟩ := ih (a := .inr s₂) rfl hb
            refine ⟨.cons (embedSteinerLeft_adj_lift.mp h₁₂) q', ?_⟩
            rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
              ← embedSteinerLeft_weight_lift (a := a) (b := .inr s₂), hq']
            rfl
          | inr s₂ => exact (embedSteinerLeft_not_adj_right_left _ s₂ h₁₂).elim
    obtain ⟨p', hp'⟩ := hpull (a := .inl u) (b := .inl v) p
    exact hp' ▸ D.dist_le_walkWeight p'

private lemma embedSteinerLeft_edgeCount (D : WeightedDigraph (V ⊕ S₁)) :
    ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) | (embedSteinerLeft D S₂).Adj e.1 e.2}).ncard =
      ({e : (V ⊕ S₁) × (V ⊕ S₁) | D.Adj e.1 e.2}).ncard := by
  have heq : {e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) | (embedSteinerLeft D S₂).Adj e.1 e.2} =
      (fun p : (V ⊕ S₁) × (V ⊕ S₁) ↦ (liftLeftFun p.1, liftLeftFun p.2)) ''
        {e : (V ⊕ S₁) × (V ⊕ S₁) | D.Adj e.1 e.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · intro hadj
      cases x with
      | inl u => cases y with
        | inl v => exact ⟨.inl u, .inl v, hadj, rfl⟩
        | inr t => cases t with
          | inl s => exact ⟨.inl u, .inr s, hadj, rfl⟩
          | inr s => exact (embedSteinerLeft_not_adj_right_left _ s hadj).elim
      | inr t => cases t with
        | inl s => cases y with
          | inl v => exact ⟨.inr s, .inl v, hadj, rfl⟩
          | inr t' => cases t' with
            | inl s' => exact ⟨.inr s, .inr s', hadj, rfl⟩
            | inr s' => exact (embedSteinerLeft_not_adj_right_left _ s' hadj).elim
        | inr s => exact (embedSteinerLeft_not_adj_right_out s _ hadj).elim
    · rintro ⟨a, b, hab, hpair⟩
      have hx : liftLeftFun (S₂ := S₂) a = x := congrArg Prod.fst hpair
      have hy : liftLeftFun (S₂ := S₂) b = y := congrArg Prod.snd hpair
      rw [← hx, ← hy]
      exact embedSteinerLeft_adj_lift.mpr hab
  rw [heq]
  exact Set.ncard_image_of_injective _ (fun p q h ↦
    Prod.ext (liftLeftFun_injective (congrArg Prod.fst h))
      (liftLeftFun_injective (congrArg Prod.snd h)))

private lemma embedSteinerLeft_pathwidth [Finite V] [Finite S₁] [Finite S₂]
    (D : WeightedDigraph (V ⊕ S₁)) :
    (embedSteinerLeft D S₂).pathwidth = D.pathwidth := by
  rw [WeightedDigraph.pathwidth_eq, WeightedDigraph.pathwidth_eq]
  let iso : (embedSteinerLeft D S₂).underlyingGraph ≃g
      (D.underlyingGraph ⊕g (⊥ : SimpleGraph S₂)) :=
    { toEquiv := (Equiv.sumAssoc V S₁ S₂).symm
      map_rel_iff' := by
        intro x y
        cases x with
        | inl u => cases y with
          | inl v =>
            simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
          | inr t => cases t with
            | inl s =>
              simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
            | inr s =>
              simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
        | inr t => cases t with
          | inl s => cases y with
            | inl v =>
              simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
            | inr t' => cases t' with
              | inl s' =>
                simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
              | inr s' =>
                simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
          | inr s => cases y with
            | inl v =>
              simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
            | inr t' => cases t' with
              | inl s' =>
                simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc]
              | inr s' =>
                simp [WeightedDigraph.underlyingGraph_adj, embedSteinerLeft, Equiv.sumAssoc] }
  rw [iso.pathwidth_eq, SimpleGraph.pathwidth_sum, SimpleGraph.pathwidth_bot,
    max_eq_left (Nat.zero_le _)]

private lemma comapEquiv_isDAG {W U : Type*} [Finite U] (e : W ≃ U) {D : WeightedDigraph U}
    (hD : D.IsDAG) :
    (comapEquiv e D).IsDAG := by
  have : Fintype U := Fintype.ofFinite U
  obtain ⟨ord, hord⟩ := hD.exists_topologicalOrder
  rw [WeightedDigraph.isTopologicalOrder_iff] at hord
  exact WeightedDigraph.isDAG_of_rank (fun w ↦ (ord (e w)).1) (fun _ _ h ↦ hord h)

private lemma comapEquiv_dist {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) (u v : W) :
    (comapEquiv e D).dist u v = D.dist (e u) (e v) := by
  apply le_antisymm
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hpull : ∀ {x y : U} (w : D.DWalk x y) (a b : W),
        e a = x → e b = y → ∃ w' : (comapEquiv e D).DWalk a b, w'.walkWeight = w.walkWeight := by
      intro x y w
      induction w with
      | nil =>
        intro a b ha hb
        have hab : a = b := e.injective (ha.trans hb.symm)
        subst hab
        exact ⟨.nil, by simp⟩
      | @cons x₁ x₂ x₃ h₁₂ q ih =>
        intro a b ha hb
        obtain ⟨q', hq'⟩ := ih (e.symm x₂) b (e.apply_symm_apply x₂) hb
        have hstep : (comapEquiv e D).Adj a (e.symm x₂) := by
          change D.Adj (e a) (e (e.symm x₂))
          rw [ha, e.apply_symm_apply]; exact h₁₂
        refine ⟨.cons hstep q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons, hq']
        change ENNReal.ofReal (D.weight (e a) (e (e.symm x₂))) + _ = _
        rw [ha, e.apply_symm_apply]
    obtain ⟨p', hp'⟩ := hpull p u v rfl rfl
    exact hp' ▸ (comapEquiv e D).dist_le_walkWeight p'
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hmap : ∀ {a b : W} (w : (comapEquiv e D).DWalk a b),
        ∃ w' : D.DWalk (e a) (e b), w'.walkWeight = w.walkWeight := by
      intro a b w
      induction w with
      | nil => exact ⟨.nil, by simp⟩
      | @cons a b c h q ih =>
        obtain ⟨q', hq'⟩ := ih
        have h' : D.Adj (e a) (e b) := h
        refine ⟨.cons h' q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons, hq']
        rfl
    obtain ⟨p', hp'⟩ := hmap p
    exact hp' ▸ D.dist_le_walkWeight p'

private lemma comapEquiv_edgeCount {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) :
    ({p : W × W | (comapEquiv e D).Adj p.1 p.2}).ncard =
      ({p : U × U | D.Adj p.1 p.2}).ncard := by
  have heq : {p : U × U | D.Adj p.1 p.2} =
      (fun p : W × W ↦ (e p.1, e p.2)) '' {p : W × W | (comapEquiv e D).Adj p.1 p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · intro h
      refine ⟨e.symm x, e.symm y, ?_, by simp⟩
      change D.Adj (e (e.symm x)) (e (e.symm y))
      simpa using h
    · rintro ⟨a, b, hab, hpair⟩
      have hx : e a = x := congrArg Prod.fst hpair
      have hy : e b = y := congrArg Prod.snd hpair
      rw [← hx, ← hy]
      exact hab
  rw [heq]
  exact (Set.ncard_image_of_injective _ (fun p q h ↦
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))).symm

private lemma comapEquiv_pathwidth {W U : Type*} [Finite W] [Finite U] (e : W ≃ U)
    (D : WeightedDigraph U) :
    (comapEquiv e D).pathwidth = D.pathwidth := by
  rw [WeightedDigraph.pathwidth_eq, WeightedDigraph.pathwidth_eq]
  let iso : (comapEquiv e D).underlyingGraph ≃g D.underlyingGraph :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [WeightedDigraph.underlyingGraph_adj, comapEquiv] }
  exact iso.pathwidth_eq

end SteinerEmbedding

section ContiguousPathwidth

variable {V : Type*}

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] {f : V → α}
    (hf : Function.Injective f) {L₁ L₂ : List V}
    (h1 : L₁.Pairwise (fun a b ↦ f a < f b))
    (h2 : L₂.Pairwise (fun a b ↦ f a < f b))
    (hmem : ∀ v : V, v ∈ L₁ ↔ v ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b t₂ =>
      have : b ∈ ([] : List V) := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t₁ ih =>
    cases L₂ with
    | nil =>
      have : a ∈ ([] : List V) := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have hba : f b ≤ f a := by
        have ha2 : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha2 with rfl | hat₂
        · exact le_rfl
        · exact le_of_lt (h2.1 a hat₂)
      have hab : f a ≤ f b := by
        have hb1 : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp hb1 with rfl | hbt₁
        · exact le_rfl
        · exact le_of_lt (h1.1 b hbt₁)
      have heq : a = b := hf (le_antisymm hab hba)
      subst heq
      congr 1
      refine ih h1.2 h2.2 fun v ↦ ?_
      have h1not : a ∉ t₁ := fun ha ↦ lt_irrefl _ (h1.1 a ha)
      have h2not : a ∉ t₂ := fun ha ↦ lt_irrefl _ (h2.1 a ha)
      constructor
      · intro hv
        have hne : v ≠ a := fun h ↦ h1not (h ▸ hv)
        rcases List.mem_cons.mp ((hmem v).mp (List.mem_cons_of_mem _ hv)) with rfl | hvt₂
        · exact (hne rfl).elim
        · exact hvt₂
      · intro hv
        have hne : v ≠ a := fun h ↦ h2not (h ▸ hv)
        rcases List.mem_cons.mp ((hmem v).mpr (List.mem_cons_of_mem _ hv)) with rfl | hvt₁
        · exact (hne rfl).elim
        · exact hvt₁

/-- If every set `A k` forms a contiguous interval in the vertex ordering `σ : V ≃ Fin n` and
every vertex belongs to at most `B` sets `A k`, then `gadgetUnion G A σ x` has pathwidth at most
`2 * B` (Section 4, Theorem 3 pathwidth analysis). -/
private theorem gadgetUnion_pathwidth_le [Fintype V] (G : WeightedDigraph V) {ι : Type*}
    [Finite ι] (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) (B : ℕ)
    (hn : 1 ≤ Fintype.card V)
    (hcont : ∀ k : ι, ∃ l : ℕ, l + (A k).card ≤ Fintype.card V ∧
      ∀ i : Fin (Fintype.card V), σ.symm i ∈ A k ↔ l ≤ i.1 ∧ i.1 < l + (A k).card)
    (hdeg : ∀ v : V, ({k : ι | v ∈ A k}).ncard ≤ B) :
    (gadgetUnion G A σ x).pathwidth ≤ 2 * B := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let n := Fintype.card V
  choose l hl_le hl_iff using hcont
  -- Exact position of every element of `sortedSubset (A k) σ` under `σ`.
  have hpos : ∀ (k : ι) (j : Fin (sortedSubset (A k) σ).length),
      (σ ((sortedSubset (A k) σ)[j.1]'j.2)).1 = l k + j.1 := by
    intro k j
    let Lref : List V :=
      (List.finRange (A k).card).map fun r ↦ σ.symm ⟨l k + r.1, by have := hl_le k; omega⟩
    have hpair_ref : Lref.Pairwise (fun a b ↦ σ a < σ b) := by
      rw [List.pairwise_map]
      refine (List.pairwise_iff_getElem.mpr ?_)
      intro a b ha hb hab
      rw [List.length_finRange] at ha hb
      simp only [List.getElem_finRange, Equiv.apply_symm_apply]
      change l k + a < l k + b
      omega
    have hpair_sub : (sortedSubset (A k) σ).Pairwise (fun a b ↦ σ a < σ b) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      exact sortedSubset_strictMono (A k) σ ha hb hab
    have hmem_eq : ∀ v : V, v ∈ sortedSubset (A k) σ ↔ v ∈ Lref := by
      intro v
      rw [mem_sortedSubset_iff]
      simp only [Lref, List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro hv
        have h1 := (hl_iff k (σ v)).mp (by simpa using hv)
        refine ⟨⟨(σ v).1 - l k, by omega⟩, ?_⟩
        apply σ.injective
        simp only [Equiv.apply_symm_apply]
        apply Fin.ext
        dsimp
        omega
      · rintro ⟨r, rfl⟩
        exact (hl_iff k ⟨l k + r.1, by have := hl_le k; omega⟩).mpr
          ⟨Nat.le_add_right _ _, by simp⟩
    have hlist_eq : sortedSubset (A k) σ = Lref :=
      list_eq_of_pairwise_lt σ.injective hpair_sub hpair_ref hmem_eq
    have hj_ref : j.1 < Lref.length := by rw [← hlist_eq]; exact j.2
    have hget : (sortedSubset (A k) σ)[j.1]'j.2 = Lref[j.1]'hj_ref := by
      congr 1
    rw [hget]
    simp [Lref]
  -- Define the `n`-bag path decomposition `X : Fin n → Set (V ⊕ Steiner)`.
  let St := Σ k : ι, Fin (sortedSubset (A k) σ).length
  let X (i : Fin n) : Set (V ⊕ St) :=
    { w | match w with
          | .inl v => σ v = i
          | .inr ⟨k, j⟩ => i.1 = l k + j.1 ∨ (0 < j.1 ∧ i.1 + 1 = l k + j.1) }
  rw [WeightedDigraph.pathwidth_eq, SimpleGraph.pathwidth_le_iff, SimpleGraph.hasPathwidthLe_iff]
  refine ⟨n, X, ?_⟩
  rw [SimpleGraph.isPathDecompositionOfWidthLe_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isPathDecomposition_iff]
    refine ⟨hn, ?_, ?_, ?_⟩
    · -- Every vertex belongs to at least one bag.
      ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases w with
      | inl v => exact ⟨σ v, rfl⟩
      | inr kj =>
        rcases kj with ⟨k, j⟩
        have hlen : (sortedSubset (A k) σ).length = (A k).card := length_sortedSubset (A k) σ
        have hlt : l k + j.1 < n := by have := hl_le k; have := j.2; omega
        exact ⟨⟨l k + j.1, hlt⟩, Or.inl rfl⟩
    · -- Every undirected edge of `gadgetUnion` is covered by some bag `X i`.
      intro p q hpq
      rw [WeightedDigraph.underlyingGraph_adj] at hpq
      have hdir : ∀ {a b : V ⊕ St}, (gadgetUnion G A σ x).Adj a b →
          ∃ i : Fin n, a ∈ X i ∧ b ∈ X i := by
        intro a b hab
        cases a with
        | inl u => cases b with
          | inl v => exact (gadgetUnion_adj_inl_inl G A σ x u v hab).elim
          | inr kj =>
            rcases kj with ⟨k, j⟩
            rw [gadgetUnion_adj_inl_inr, vertexGadgetOn_adj_inl_inr] at hab
            rcases hab with ⟨i, hj, hget, _⟩
            have hσu : (σ u).1 = l k + i.1 := by rw [← hget]; exact hpos k i
            refine ⟨σ u, rfl, Or.inr ⟨by omega, by omega⟩⟩
        | inr kj => cases b with
          | inl v =>
            rcases kj with ⟨k, i⟩
            rw [gadgetUnion_adj_inr_inl, vertexGadgetOn_adj_inr_inl] at hab
            refine ⟨σ v, Or.inl ?_, rfl⟩
            rw [← hab.1]
            exact hpos k i
          | inr kj' =>
            rcases kj with ⟨k₁, i⟩
            rcases kj' with ⟨k₂, j⟩
            rw [gadgetUnion_adj_inr_inr] at hab
            rcases hab with ⟨rfl, hadj_ij⟩
            have hj_eq : j.1 = i.1 + 1 :=
              (vertexGadgetOn_adj_inr_inr G (A k₁) σ (x k₁) i j).mp hadj_ij
            have hlen : (sortedSubset (A k₁) σ).length = (A k₁).card :=
              length_sortedSubset (A k₁) σ
            have hlt : l k₁ + i.1 < n := by have := hl_le k₁; have := i.2; omega
            refine ⟨⟨l k₁ + i.1, hlt⟩, Or.inl rfl, Or.inr ⟨by omega, ?_⟩⟩
            dsimp
            omega
      rcases hpq with h | h
      · exact hdir h
      · obtain ⟨i, hb, ha⟩ := hdir h
        exact ⟨i, ha, hb⟩
    · -- Running intersection (interval) property.
      intro i₁ i₂ i₃ h12 h23 w ⟨hw1, hw3⟩
      cases w with
      | inl v =>
        change σ v = i₁ at hw1
        change σ v = i₃ at hw3
        have h13 : i₁ = i₃ := hw1.symm.trans hw3
        have h2eq : i₂ = i₁ := le_antisymm (h13 ▸ h23) h12
        exact h2eq ▸ hw1
      | inr kj =>
        rcases kj with ⟨k, j⟩
        change i₁.1 = l k + j.1 ∨ (0 < j.1 ∧ i₁.1 + 1 = l k + j.1) at hw1
        change i₃.1 = l k + j.1 ∨ (0 < j.1 ∧ i₃.1 + 1 = l k + j.1) at hw3
        change i₂.1 = l k + j.1 ∨ (0 < j.1 ∧ i₂.1 + 1 = l k + j.1)
        have h12' : i₁.1 ≤ i₂.1 := h12
        have h23' : i₂.1 ≤ i₃.1 := h23
        omega
  · -- Bag size bound: `(X i).ncard ≤ 2 * B + 1`.
    intro i
    refine ⟨Set.toFinite _, ?_⟩
    let S_i : Finset (V ⊕ St) := (Set.toFinite (X i)).toFinset
    have hcard_eq : (X i).ncard = S_i.card := Set.ncard_eq_toFinset_card (X i) (Set.toFinite _)
    rw [hcard_eq]
    let K_i : Finset ι := Finset.univ.filter fun k : ι ↦ σ.symm i ∈ A k
    let Target : Finset (Unit ⊕ (ι × Bool)) :=
      Finset.disjSum {()} (K_i ×ˢ Finset.univ)
    let f : V ⊕ St → Unit ⊕ (ι × Bool)
      | .inl _ => .inl ()
      | .inr ⟨k, j⟩ => .inr (k, decide (i.1 = l k + j.1))
    have hle_target : S_i.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro w hw
        have hw' : w ∈ X i := (Set.toFinite (X i)).mem_toFinset.mp (Finset.mem_coe.mp hw)
        rw [Finset.mem_coe]
        cases w with
        | inl v =>
          simp [f, Target]
        | inr kj =>
          rcases kj with ⟨k, j⟩
          change i.1 = l k + j.1 ∨ (0 < j.1 ∧ i.1 + 1 = l k + j.1) at hw'
          have hlen : (sortedSubset (A k) σ).length = (A k).card := length_sortedSubset (A k) σ
          have hj_lt : j.1 < (A k).card := hlen ▸ j.2
          have hk_mem : σ.symm i ∈ A k := (hl_iff k i).mpr ⟨by omega, by omega⟩
          change Sum.inr (k, decide (i.1 = l k + j.1)) ∈ Target
          exact Finset.mem_disjSum.mpr
            (Or.inr ⟨(k, decide (i.1 = l k + j.1)),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mem⟩,
                Finset.mem_univ _⟩, rfl⟩)
      · intro w₁ hw₁ w₂ hw₂ hfeq
        have hw₁' : w₁ ∈ X i := (Set.toFinite (X i)).mem_toFinset.mp (Finset.mem_coe.mp hw₁)
        have hw₂' : w₂ ∈ X i := (Set.toFinite (X i)).mem_toFinset.mp (Finset.mem_coe.mp hw₂)
        cases w₁ with
        | inl v₁ => cases w₂ with
          | inl v₂ =>
            change σ v₁ = i at hw₁'
            change σ v₂ = i at hw₂'
            exact congrArg Sum.inl (σ.injective (hw₁'.trans hw₂'.symm))
          | inr _ => simp [f] at hfeq
        | inr kj₁ => cases w₂ with
          | inl _ => simp [f] at hfeq
          | inr kj₂ =>
            rcases kj₁ with ⟨k₁, j₁⟩
            rcases kj₂ with ⟨k₂, j₂⟩
            simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hfeq
            rcases hfeq with ⟨rfl, hb⟩
            change i.1 = l k₁ + j₁.1 ∨ (0 < j₁.1 ∧ i.1 + 1 = l k₁ + j₁.1) at hw₁'
            change i.1 = l k₁ + j₂.1 ∨ (0 < j₂.1 ∧ i.1 + 1 = l k₁ + j₂.1) at hw₂'
            have hj_eq : j₁.1 = j₂.1 := by
              by_cases h1 : i.1 = l k₁ + j₁.1
              · have h2 : i.1 = l k₁ + j₂.1 := by simpa [h1] using hb.symm
                omega
              · have h2 : i.1 ≠ l k₁ + j₂.1 := by simpa [h1] using hb.symm
                omega
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq)))
    have htarget_card : Target.card = 1 + 2 * K_i.card := by
      simp [Target, Finset.card_disjSum, Finset.card_product, mul_comm]
    have hKi_eq : K_i.card = ({k : ι | σ.symm i ∈ A k}).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext k; simp [K_i]
    have hKi_le : K_i.card ≤ B := hKi_eq ▸ hdeg (σ.symm i)
    omega

end ContiguousPathwidth

/-- **Theorem 3 (`thm:treewidth`)** (Section 4, `main.tex`,
lines 677–681):

Every `n`-vertex weighted digraph `G` of treewidth `tw = G.treewidth` admits an exact Steiner
`(1, 2, μ)`-DAG cover with:
- `μ ≤ 24 * n * tw * Nat.log 2 n` total edges across both DAGs, and
- both DAGs in the cover having pathwidth at most `8 * tw * Nat.log 2 n`. -/
theorem steiner_treewidth_upper_bound {V : Type u} [Fintype V] (G : WeightedDigraph V) :
    ∃ (S : Type u) (_ : Fintype S) (μ : ℕ) (D : Fin 2 → WeightedDigraph (V ⊕ S)),
      μ ≤ 24 * Fintype.card V * G.treewidth * Nat.log 2 (Fintype.card V) ∧
      G.IsSteinerDAGCover 1 2 μ D ∧
      ∀ i : Fin 2, (D i).pathwidth ≤ 8 * G.treewidth * Nat.log 2 (Fintype.card V) := by
  classical
  let n := Fintype.card V
  by_cases htriv : n ≤ 1 ∨ G.treewidth = 0
  · -- Degenerate case (`n ≤ 1` or `tw = 0`): `G` has no edges, so two empty DAGs suffice.
    have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      rcases htriv with hn1 | htw0
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
        exact G.loopless u (Subsingleton.elim v u ▸ huv)
      · rw [WeightedDigraph.treewidth_eq, SimpleGraph.treewidth_eq_zero_iff] at htw0
        have hu : G.underlyingGraph.Adj u v :=
          WeightedDigraph.underlyingGraph_adj.mpr (Or.inl huv)
        rw [htw0] at hu
        exact hu
    let D0 : WeightedDigraph (V ⊕ PEmpty.{u + 1}) := WeightedDigraph.empty (V ⊕ PEmpty.{u + 1})
    refine ⟨PEmpty.{u + 1}, inferInstance, 0, fun _ ↦ D0, Nat.zero_le _, ?_, ?_⟩
    · rw [WeightedDigraph.isSteinerDAGCover_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact WeightedDigraph.isDAG_empty _
      · intro _ u v
        by_cases huv : u = v
        · subst huv; simp
        · have hnot : ¬ D0.Reachable (.inl u) (.inl v) := by
            rw [WeightedDigraph.reachable_iff_reflTransGen]
            intro h
            cases h with
            | refl => exact huv rfl
            | tail _ hstep => exact (WeightedDigraph.empty_adj _ _).mp hstep
          rw [WeightedDigraph.dist_eq_top_iff.mpr hnot]
          exact le_top
      · intro u v hreach
        rw [WeightedDigraph.reachable_iff_reflTransGen] at hreach
        cases hreach with
        | refl => exact ⟨0, by simp⟩
        | tail _ hstep => exact (hno_edge _ _ hstep).elim
      · exact Set.toFinite _
      · have hempty : G.extraEdgeSet (fun _ : Fin 2 ↦ D0) = ∅ := by
          ext ⟨x, y⟩
          simp only [WeightedDigraph.mem_extraEdgeSet_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hi⟩, _⟩
          exact (WeightedDigraph.empty_adj _ _).mp hi
        rw [hempty, Set.ncard_empty]
    · intro _
      have hbot : D0.underlyingGraph = ⊥ := by
        ext x y
        simp [WeightedDigraph.underlyingGraph_adj, D0]
      rw [WeightedDigraph.pathwidth_eq, hbot, SimpleGraph.pathwidth_bot]
      exact Nat.zero_le _
  · push Not at htriv
    obtain ⟨hn2, htw_pos⟩ := htriv
    have hlog_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have huniv_ne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have : n = 0 := by
        dsimp [n]
        rw [← Finset.card_univ, h, Finset.card_empty]
      omega
    obtain ⟨T, hT_raw⟩ :=
      CentroidTree.exists_valid_centroidTree G.underlyingGraph Finset.univ huniv_ne
    have hT : T.IsValid G.underlyingGraph G.treewidth Finset.univ := by
      rwa [WeightedDigraph.treewidth_eq]
    have hheight : T.height ≤ Nat.log 2 n + 1 := by
      simpa [n] using hT.height_le huniv_ne
    have : Finite T.Node := CentroidTree.Node.finite_node T
    let _ : Fintype T.Node := Fintype.ofFinite T.Node
    let σ : V ≃ Fin n := hT.preorderEquiv
    let σ_rev : V ≃ Fin n := σ.trans Fin.revPerm
    -- Index all `(node, bag-vertex)` pairs.
    let ι := Σ p : T.Node, { x : V // x ∈ p.bag }
    let A (k : ι) : Finset V := k.1.verts
    let ctr (k : ι) : V := k.2.1
    let D₁ := gadgetUnion G A σ ctr
    let D₂ := gadgetUnion G A σ_rev ctr
    let S₁ := Σ k : ι, Fin (sortedSubset (A k) σ).length
    let S₂ := Σ k : ι, Fin (sortedSubset (A k) σ_rev).length
    let D : Fin 2 → WeightedDigraph (V ⊕ (S₁ ⊕ S₂))
      | ⟨0, _⟩ => embedSteinerLeft D₁ S₂
      | ⟨1, _⟩ => embedSteinerRight S₁ D₂
    -- Contiguous-interval property for `σ` and `σ_rev`.
    have hlen_pre : T.preorder.length = n := by simpa [n] using hT.length_preorder
    have hcont_fwd : ∀ k : ι, ∃ l : ℕ, l + (A k).card ≤ n ∧
        ∀ i : Fin n, σ.symm i ∈ A k ↔ l ≤ i.1 ∧ i.1 < l + (A k).card := by
      intro k
      obtain ⟨l, hl_le, hl_iff⟩ := hT.exists_contiguous_interval k.1
      refine ⟨l, by dsimp [A]; omega, fun i ↦ ?_⟩
      rw [hT.preorderEquiv_symm_apply i]
      exact hl_iff i.1 (by omega)
    have hcont_rev : ∀ k : ι, ∃ l : ℕ, l + (A k).card ≤ n ∧
        ∀ i : Fin n, σ_rev.symm i ∈ A k ↔ l ≤ i.1 ∧ i.1 < l + (A k).card := by
      intro k
      obtain ⟨l, hl_le, hl_iff⟩ := hcont_fwd k
      refine ⟨n - (l + (A k).card), by omega, fun i ↦ ?_⟩
      have hsym : σ_rev.symm i = σ.symm i.rev := by
        simp [σ_rev, Fin.revPerm]
      rw [hsym, hl_iff i.rev]
      have hrev_val : i.rev.1 = n - (i.1 + 1) := Fin.val_rev i
      omega
    -- Per-vertex degree bound: every vertex belongs to `≤ (tw + 1) * T.height` sets `A k`.
    have hdeg_fin : ∀ v : V, (Finset.univ.filter fun k : ι ↦ v ∈ A k).card ≤
        (G.treewidth + 1) * T.height := by
      intro v
      let P_v : Finset T.Node := Finset.univ.filter fun p : T.Node ↦ v ∈ p.verts
      have hcard_eq : (Finset.univ.filter fun k : ι ↦ v ∈ A k).card =
          ∑ p ∈ P_v, p.bag.card := by
        have h1 : (Finset.univ.filter fun k : ι ↦ v ∈ A k) =
            P_v.sigma fun p ↦ (Finset.univ : Finset {x : V // x ∈ p.bag}) := by
          ext ⟨p, x⟩
          rw [Finset.mem_filter, Finset.mem_sigma]
          simp [P_v, A]
        rw [h1, Finset.card_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp
      rw [hcard_eq]
      calc ∑ p ∈ P_v, p.bag.card
          ≤ ∑ _p ∈ P_v, (G.treewidth + 1) := Finset.sum_le_sum fun p _ ↦ hT.bag_card_le p
        _ = P_v.card * (G.treewidth + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ T.height * (G.treewidth + 1) := by
            refine Nat.mul_le_mul_right _ ?_
            have hnc := hT.card_nodes_containing_le v
            have hceq : P_v.card = ({p : T.Node | v ∈ p.verts}).ncard := by
              rw [← Set.ncard_coe_finset]
              congr 1; ext p; simp [P_v]
            omega
        _ = (G.treewidth + 1) * T.height := mul_comm _ _
    have hdeg : ∀ v : V, ({k : ι | v ∈ A k}).ncard ≤ (G.treewidth + 1) * T.height := by
      intro v
      have hceq : ({k : ι | v ∈ A k}).ncard = (Finset.univ.filter fun k : ι ↦ v ∈ A k).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext k; simp
      rw [hceq]
      exact hdeg_fin v
    -- Sum of `|A k|` bound.
    have hsumA : ∑ k : ι, (A k).card ≤ n * (G.treewidth + 1) * T.height := by
      calc ∑ k : ι, (A k).card
          = ∑ k : ι, ∑ v : V, if v ∈ A k then 1 else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
        _ = ∑ v : V, ∑ k : ι, if v ∈ A k then 1 else 0 := Finset.sum_comm
        _ = ∑ v : V, (Finset.univ.filter fun k : ι ↦ v ∈ A k).card := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp
        _ ≤ ∑ _v : V, ((G.treewidth + 1) * T.height) :=
            Finset.sum_le_sum fun v _ ↦ hdeg_fin v
        _ = n * (G.treewidth + 1) * T.height := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    have htw1 : G.treewidth + 1 ≤ 2 * G.treewidth := by omega
    have hh2 : T.height ≤ 2 * Nat.log 2 n := by omega
    have hpw_bound : 2 * ((G.treewidth + 1) * T.height) ≤ 8 * G.treewidth * Nat.log 2 n := by
      calc 2 * ((G.treewidth + 1) * T.height)
          ≤ 2 * ((2 * G.treewidth) * (2 * Nat.log 2 n)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul htw1 hh2)
        _ = 8 * G.treewidth * Nat.log 2 n := by ring
    have hmu_bound : 6 * (n * (G.treewidth + 1) * T.height) ≤
        24 * n * G.treewidth * Nat.log 2 n := by
      calc 6 * (n * (G.treewidth + 1) * T.height)
          ≤ 6 * (n * (2 * G.treewidth) * (2 * Nat.log 2 n)) := by
            refine Nat.mul_le_mul_left 6 ?_
            refine Nat.mul_le_mul ?_ hh2
            exact Nat.mul_le_mul_left n htw1
        _ = 24 * n * G.treewidth * Nat.log 2 n := by ring
    refine ⟨S₁ ⊕ S₂, inferInstance, 24 * n * G.treewidth * Nat.log 2 n, D, le_rfl, ?_, ?_⟩
    · rw [WeightedDigraph.isSteinerDAGCover_iff]
      refine ⟨?_, ?_, ?_, Set.toFinite _, ?_⟩
      · -- Both DAGs are acyclic.
        intro i
        fin_cases i
        · exact embedSteinerLeft_isDAG (gadgetUnion_isDAG G A σ ctr)
        · exact comapEquiv_isDAG _ (embedSteinerLeft_isDAG (gadgetUnion_isDAG G A σ_rev ctr))
      · -- Both DAGs dominate `G`.
        intro i u v
        fin_cases i
        · dsimp [D]
          rw [embedSteinerLeft_dist_inl]
          exact gadgetUnion_dominating G A σ ctr u v
        · dsimp [D, embedSteinerRight]
          rw [comapEquiv_dist]
          change G.dist u v ≤ (embedSteinerLeft D₂ S₁).dist (.inl u) (.inl v)
          rw [embedSteinerLeft_dist_inl]
          exact gadgetUnion_dominating G A σ_rev ctr u v
      · -- Exact stretch `1` for every reachable pair `(u, v)`.
        intro u v hreach
        rw [ENNReal.ofReal_one, one_mul]
        by_cases huv : u = v
        · subst huv
          exact ⟨0, by simp⟩
        · obtain ⟨w, _, hw_wt⟩ := G.exists_isPath_walkWeight_eq_dist hreach
          have hw_und : ∀ z ∈ w.toUnderlyingWalk.support, z ∈ (Finset.univ : Finset V) :=
            fun _ _ ↦ Finset.mem_univ _
          obtain ⟨p, hp_verts, z, hz_sup, hz_bag⟩ :=
            hT.exists_separator_node_of_walk w.toUnderlyingWalk hw_und
          rw [WeightedDigraph.DWalk.support_toUnderlyingWalk] at hp_verts hz_sup
          have hu_verts : u ∈ p.verts := hp_verts u w.start_mem_support
          have hv_verts : v ∈ p.verts := hp_verts v w.end_mem_support
          have hsum : G.dist u z + G.dist z v = G.dist u v :=
            G.dist_add_dist_eq_of_mem_shortest w hw_wt hz_sup
          let k : ι := ⟨p, ⟨z, hz_bag⟩⟩
          have hne_σ : σ u ≠ σ v := fun h ↦ huv (σ.injective h)
          rcases lt_or_gt_of_ne hne_σ with hlt | hgt
          · refine ⟨0, ?_⟩
            dsimp [D]
            rw [embedSteinerLeft_dist_inl]
            exact (gadgetUnion_dist_le G A σ ctr k hu_verts hv_verts hlt).trans (le_of_eq hsum)
          · refine ⟨1, ?_⟩
            dsimp [D, embedSteinerRight]
            rw [comapEquiv_dist]
            change (embedSteinerLeft D₂ S₁).dist (.inl u) (.inl v) ≤ G.dist u v
            rw [embedSteinerLeft_dist_inl]
            have hlt_rev : σ_rev u < σ_rev v := by
              change (σ u).rev < (σ v).rev
              exact Fin.rev_lt_rev.mpr hgt
            exact (gadgetUnion_dist_le G A σ_rev ctr k hu_verts hv_verts hlt_rev).trans
              (le_of_eq hsum)
      · -- Total edge count across `D 0` and `D 1`.
        let E₀ : Set ((V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂))) := {e | (D 0).Adj e.1 e.2}
        let E₁ : Set ((V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂))) := {e | (D 1).Adj e.1 e.2}
        have hsub : G.extraEdgeSet D ⊆ E₀ ∪ E₁ := by
          rintro ⟨x, y⟩ hxy
          rw [WeightedDigraph.mem_extraEdgeSet_iff] at hxy
          obtain ⟨⟨i, hi⟩, _⟩ := hxy
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        have he0 : E₀.ncard ≤ 3 * ∑ k : ι, (A k).card := by
          change ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) |
            (embedSteinerLeft D₁ S₂).Adj e.1 e.2}).ncard ≤ _
          rw [embedSteinerLeft_edgeCount]
          exact gadgetUnion_edge_ncard_le G A σ ctr
        have he1 : E₁.ncard ≤ 3 * ∑ k : ι, (A k).card := by
          change ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) |
            (embedSteinerRight S₁ D₂).Adj e.1 e.2}).ncard ≤ _
          dsimp [embedSteinerRight]
          rw [comapEquiv_edgeCount, embedSteinerLeft_edgeCount]
          exact gadgetUnion_edge_ncard_le G A σ_rev ctr
        calc (G.extraEdgeSet D).ncard
            ≤ (E₀ ∪ E₁).ncard :=
              Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
          _ ≤ E₀.ncard + E₁.ncard := Set.ncard_union_le _ _
          _ ≤ 3 * (∑ k : ι, (A k).card) + 3 * (∑ k : ι, (A k).card) := add_le_add he0 he1
          _ = 6 * ∑ k : ι, (A k).card := by ring
          _ ≤ 6 * (n * (G.treewidth + 1) * T.height) := Nat.mul_le_mul_left 6 hsumA
          _ ≤ 24 * n * G.treewidth * Nat.log 2 n := hmu_bound
    · -- Pathwidth bound for both DAGs.
      intro i
      fin_cases i
      · dsimp [D]
        rw [embedSteinerLeft_pathwidth]
        exact (gadgetUnion_pathwidth_le G A σ ctr ((G.treewidth + 1) * T.height)
          (by omega) hcont_fwd hdeg).trans hpw_bound
      · dsimp [D, embedSteinerRight]
        rw [comapEquiv_pathwidth, embedSteinerLeft_pathwidth]
        exact (gadgetUnion_pathwidth_le G A σ_rev ctr ((G.treewidth + 1) * T.height)
          (by omega) hcont_rev hdeg).trans hpw_bound

end Papers.arxiv_2604_04186
