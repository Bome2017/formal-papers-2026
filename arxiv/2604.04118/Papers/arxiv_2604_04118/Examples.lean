module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.Defs

/-!
# Linear and Max-Linear Structural Causal Model Examples

This module formalizes Section 3.2, items 1 and 2 of Routh and Bai (`arXiv:2604.04118`),
establishing directed-walk combinatorics on finite acyclic digraphs and proving that linear
structural causal models and max-linear models satisfy all structural axioms
(`IsLocalStructuralFn` and `IsCoordMono`) of a Heavy-Tailed Homogeneous Structural Causal Model
(`HTHSCM`) with closed-form path-sum and path-maximum Ancestral Impulse-Response (AIR) formulas.

## Main declarations

- `Papers.arxiv_2604_04118.finite_arrowWalk_of_isAcyclic`,
  `Papers.arxiv_2604_04118.fintypeArrowWalkOfIsAcyclic`,
  `Papers.arxiv_2604_04118.walkEdgeList`: finiteness and edge-sequence extraction for directed
  walks on finite acyclic digraphs.
- `Papers.arxiv_2604_04118.linearLocalFn`,
  `Papers.arxiv_2604_04118.isCoordMono_linearLocalFn`,
  `Papers.arxiv_2604_04118.isLocalStructuralFn_linearLocalFn`,
  `Papers.arxiv_2604_04118.ancestralAgg_linear_single_eq_sum_walks`,
  `Papers.arxiv_2604_04118.ancestralAgg_linear_single`: linear SCM local equations, structural
  axioms, and path-sum AIR representation.
- `Papers.arxiv_2604_04118.maxLinearLocalFn`,
  `Papers.arxiv_2604_04118.isCoordMono_maxLinearLocalFn`,
  `Papers.arxiv_2604_04118.isLocalStructuralFn_maxLinearLocalFn`,
  `Papers.arxiv_2604_04118.ancestralAgg_maxLinear_single_eq_sup_walks`,
  `Papers.arxiv_2604_04118.ancestralAgg_maxLinear_single`: max-linear local equations, structural
  axioms, and path-maximum AIR representation.

## Source correspondence

- `main.tex`:
  - Section 3.2, item 1: `linearLocalFn`,
    `isCoordMono_linearLocalFn`, `isLocalStructuralFn_linearLocalFn`,
    `ancestralAgg_linear_single`.
  - Section 3.2, item 2: `maxLinearLocalFn`, `isCoordMono_maxLinearLocalFn`,
    `isLocalStructuralFn_maxLinearLocalFn`, `ancestralAgg_maxLinear_single`.
-/

public section

open Filter Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Directed-Walk Combinatorics on Finite Acyclic Digraphs -/

section WalkCombinatorics

variable {V : Type*}

/-- Every directed walk in a finite acyclic digraph has vertex sequence of length at most
`Fintype.card V`, so the type of directed walks between any two vertices is finite. -/
theorem finite_arrowWalk_of_isAcyclic [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (h i : V) :
    Finite (TauCeti.ArrowWalk D.AdjHom h i) := by
  have := Fintype.ofFinite V
  have hlen : ∀ p : TauCeti.ArrowWalk D.AdjHom h i, p.vertices.length < Fintype.card V + 1 := by
    intro p
    have hnodup : p.vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)
    exact Nat.lt_succ_of_le hnodup.length_le_card
  let toSigma : TauCeti.ArrowWalk D.AdjHom h i →
      Σ n : Fin (Fintype.card V + 1), Fin n.1 → V :=
    fun p ↦ ⟨⟨p.vertices.length, hlen p⟩, fun k : Fin p.vertices.length ↦ p.vertices[k.1]⟩
  have hinj : Function.Injective toSigma := by
    intro p q hpq
    have hlist := congrArg
      (fun x : Σ n : Fin (Fintype.card V + 1), Fin n.1 → V ↦ List.ofFn x.2) hpq
    dsimp only [toSigma] at hlist
    rw [List.ofFn_getElem, List.ofFn_getElem] at hlist
    exact TauCeti.ArrowWalk.vertices_injective hlist
  exact Finite.of_injective toSigma hinj

/-- Noncomputable `Fintype` instance on directed walks between two vertices in a finite DAG. -/
@[instance_reducible]
noncomputable def fintypeArrowWalkOfIsAcyclic [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (h i : V) : Fintype (TauCeti.ArrowWalk D.AdjHom h i) :=
  @Fintype.ofFinite _ (finite_arrowWalk_of_isAcyclic hD h i)

/-- Ordered list of directed edges `(u, v)` traversed by a directed walk `p`. -/
def walkEdgeList {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    List (V × V) :=
  p.arrows.map fun e ↦ (e.1, e.2.1)

@[simp] lemma walkEdgeList_nil {D : Digraph V} (u : V) :
    walkEdgeList (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u) = [] := by
  unfold walkEdgeList; simp

@[simp] lemma walkEdgeList_cons {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    walkEdgeList (p.cons e) = walkEdgeList p ++ [(v, w)] := by
  unfold walkEdgeList; simp

private lemma prod_walkEdgeList_cons {D : Digraph V} (c : V → V → ℝ≥0) {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    ((walkEdgeList (p.cons e)).map fun a ↦ c a.1 a.2).prod =
      c v w * ((walkEdgeList p).map fun a ↦ c a.1 a.2).prod := by
  simp [walkEdgeList_cons, List.map_append, List.prod_append, mul_comm]

/-- Decomposition of non-trivial directed walks `h → i` (`h ≠ i`) by their penultimate vertex
`u ∈ pa(D, i)` with `h ∈ An(D, u)`. -/
private def walkConsEquiv {D : Digraph V} {h i : V} (hne : h ≠ i) :
    (Σ u : {u : pa D i // h ∈ An D u.1}, TauCeti.ArrowWalk D.AdjHom h u.1.1) ≃
      TauCeti.ArrowWalk D.AdjHom h i where
  toFun x := x.2.cons ⟨mem_pa_iff.mp x.1.1.2⟩
  invFun p := match h, i, p, hne with
    | _, _, @Quiver.Path.nil _ ⟨D.AdjHom⟩ _, hne => (hne rfl).elim
    | _, _, @Quiver.Path.cons _ ⟨D.AdjHom⟩ _ u _ q e, _ =>
      ⟨⟨⟨u, mem_pa_iff.mpr e.down⟩,
        mem_An_iff.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩)⟩, q⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv p := match h, i, p, hne with
    | _, _, @Quiver.Path.nil _ ⟨D.AdjHom⟩ _, hne => (hne rfl).elim
    | _, _, @Quiver.Path.cons _ ⟨D.AdjHom⟩ _ _ _ _ _, _ => rfl

private lemma not_mem_an_of_adj {D : Digraph V} (hD : D.IsAcyclic) {u i : V}
    (hui : D.Adj u i) : i ∉ An D u := by
  intro hiu
  exact hD.not_transGen_self i (TransGen.tail' (mem_An_iff.mp hiu) hui)

private lemma continuous_finset_sum_nnreal {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ≥0) (hg : ∀ u ∈ s, Continuous (g u)) :
    Continuous (fun a ↦ ∑ u ∈ s, g u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert u s hu ih =>
    have hfun : (fun a ↦ ∑ v ∈ insert u s, g v a) =
        fun a ↦ g u a + ∑ v ∈ s, g v a := by
      funext a; exact Finset.sum_insert hu
    rw [hfun]
    exact (hg u (Finset.mem_insert_self u s)).add
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

end WalkCombinatorics

/-! ### 2. Example 1: Linear Structural Causal Model -/

section LinearSCM

/-- Local structural function `f_{pa(i)}(x_{pa(i)}, z) = ∑_{u ∈ pa(i)} c_{ui} x_u + z`
for a linear SCM (`Section 3.2, item 1`). -/
def linearLocalFn {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) (x : ι → ℝ≥0) (z : ℝ≥0) : ℝ≥0 :=
  ∑ u : ι, c u * x u + z

/-- Definitional unfolding of `linearLocalFn`. -/
lemma linearLocalFn_def {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) :
    linearLocalFn c = fun x z ↦ ∑ u : ι, c u * x u + z := by
  unfold linearLocalFn; rfl

/-- Pointwise evaluation of `linearLocalFn`. -/
@[simp] lemma linearLocalFn_apply {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) (x : ι → ℝ≥0) (z : ℝ≥0) :
    linearLocalFn c x z = ∑ u : ι, c u * x u + z := by
  unfold linearLocalFn; rfl

/-- Coordinatewise monotonicity of the linear local structural function. -/
theorem isCoordMono_linearLocalFn {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) :
    IsCoordMono (linearLocalFn c) :=
  IsCoordMono.of_le fun _ _ _ _ hx hz ↦ by
    simp only [linearLocalFn_apply]
    exact add_le_add (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hx u) bot_le) hz

/-- Properties 1–5 (`IsLocalStructuralFn`) of the linear local structural function when all
edge coefficients are strictly positive (`Section 3.2, item 1`; strict positivity is required for
Property 2 `vanish_iff_zero`). -/
theorem isLocalStructuralFn_linearLocalFn {ι : Type*} [Fintype ι] {c : ι → ℝ≥0}
    (hc : ∀ u, 0 < c u) : IsLocalStructuralFn (linearLocalFn c) where
  vanish_iff_zero x z := by
    simp only [linearLocalFn_apply, add_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, mul_eq_zero, (hc _).ne', false_or, funext_iff, Pi.zero_apply]
  continuous := by
    have hfun : (fun p : (ι → ℝ≥0) × ℝ≥0 ↦ linearLocalFn c p.1 p.2) =
        fun p ↦ (∑ u : ι, c u * p.1 u) + p.2 := by
      funext p; exact linearLocalFn_apply c p.1 p.2
    rw [hfun]
    refine Continuous.add ?_ continuous_snd
    exact continuous_finset_sum_nnreal Finset.univ
      (fun u (p : (ι → ℝ≥0) × ℝ≥0) ↦ c u * p.1 u)
      (fun u _ ↦ continuous_const.mul ((continuous_apply u).comp continuous_fst))
  homogeneous a x z := by
    simp only [linearLocalFn_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  coordDeletionMono := (isCoordMono_linearLocalFn c).coordDeletionMono

private lemma ancestralAgg_linear_zero {V : Type*} [Finite V] {D : Digraph V}
    [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0) (i : V) :
    ancestralAgg hD (fun v x z ↦ linearLocalFn (fun u ↦ c u.1 v) x z) i 0 = 0 := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, linearLocalFn_apply, Pi.zero_apply, add_zero]
    exact Finset.sum_eq_zero fun u _ ↦ by
      have hu := ih u.1 (mem_an_iff.mp (mem_an_of_adj (mem_pa_iff.mp u.2)))
      change c u.1 v * ancestralAgg hD _ u.1 0 = 0
      rw [hu, mul_zero]

/-- Unified path-sum expansion of `ancestralAgg` at a unit impulse `e_h` for all `h ∈ An(D, i)`
in a linear SCM on a finite DAG. -/
theorem ancestralAgg_linear_single_eq_sum_walks {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0)
    {h i : V} (hh : h ∈ An D i) :
    let _ := fintypeArrowWalkOfIsAcyclic hD h i
    ancestralAgg hD (fun v x z ↦ linearLocalFn (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      ∑ p : TauCeti.ArrowWalk D.AdjHom h i,
        ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod := by
  classical
  induction i using (wellFounded_transGen_adj hD).induction generalizing h with
  | h v ih =>
    let _ := fintypeArrowWalkOfIsAcyclic hD h v
    rw [ancestralAgg_eq, linearLocalFn_apply]
    have hterm : ∀ u : pa D v,
        c u.1 v * ancestralAgg hD (fun w x z ↦ linearLocalFn (fun y ↦ c y.1 w) x z) u.1
          (fun k ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) =
        if hhu : h ∈ An D u.1 then
          let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
          c u.1 v * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1,
            ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
        else 0 := by
      intro u
      split_ifs with hhu
      · have heq : (fun k : An D u.1 ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) =
            (Pi.single (⟨h, hhu⟩ : An D u.1) (1 : ℝ≥0) : An D u.1 → ℝ≥0) := by
          funext k
          by_cases hk : k.1 = h
          · have hk1 : k = ⟨h, hhu⟩ := Subtype.ext hk
            simp [hk1]
          · have hk1 : k ≠ ⟨h, hhu⟩ := fun hsub ↦ hk (congrArg Subtype.val hsub)
            have hk2 : (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v) ≠ ⟨h, hh⟩ :=
              fun hsub ↦ hk (congrArg Subtype.val hsub)
            simp [hk1, hk2]
        rw [heq, ih u.1 (mem_an_iff.mp (mem_an_of_adj (mem_pa_iff.mp u.2))) hhu]
      · have heq0 : (fun k : An D u.1 ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) = 0 := by
          funext k
          have hk : (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v) ≠ ⟨h, hh⟩ := by
            intro hsub
            have hkh : k.1 = h := congrArg Subtype.val hsub
            exact hhu (hkh ▸ k.2)
          simp [hk]
        rw [heq0, ancestralAgg_linear_zero hD c u.1, mul_zero]
    simp_rw [hterm]
    by_cases hhv : h = v
    · subst hhv
      have hnoise :
          (Pi.single (⟨h, hh⟩ : An D h) (1 : ℝ≥0) : An D h → ℝ≥0) ⟨h, self_mem_An D h⟩ = 1 := by
        simp
      have hsum0 : (∑ u : pa D h,
          if hhu : h ∈ An D u.1 then
            let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
            c u.1 h * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1,
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        split_ifs with hhu
        · exact absurd hhu (not_mem_an_of_adj hD (mem_pa_iff.mp u.2))
        · rfl
      rw [hsum0, zero_add, hnoise]
      rw [Finset.sum_eq_single (TauCeti.ArrowWalk.nil h) (fun p _ hp ↦ ?_) (fun hnot ↦ ?_)]
      · simp
      · exfalso
        have hlen0 : p.length = 0 :=
          (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) h p
        cases p with
        | nil => exact hp rfl
        | cons _ _ => simp at hlen0
      · exact (hnot (Finset.mem_univ _)).elim
    · have hnoise :
          (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0) ⟨v, self_mem_An D v⟩ = 0 := by
        have hne_sub : (⟨v, self_mem_An D v⟩ : An D v) ≠ ⟨h, hh⟩ :=
          fun hsub ↦ hhv (congrArg Subtype.val hsub).symm
        simp [hne_sub]
      rw [hnoise, add_zero]
      let _ : ∀ u : {u : pa D v // h ∈ An D u.1}, Fintype (TauCeti.ArrowWalk D.AdjHom h u.1.1) :=
        fun u ↦ fintypeArrowWalkOfIsAcyclic hD h u.1.1
      have hsplit : (∑ u : pa D v,
          if hhu : h ∈ An D u.1 then
            let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
            c u.1 v * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1,
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
          else 0) =
          ∑ u : {u : pa D v // h ∈ An D u.1},
            c u.1.1 v * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1.1,
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun u : pa D v ↦ h ∈ An D u.1)
          (fun _ ↦ by simp)
          (fun u : pa D v ↦
            let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
            c u.1 v * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1,
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod)]
        rw [Finset.sum_filter]
        rfl
      rw [hsplit]
      have hsimp : (∑ u : {u : pa D v // h ∈ An D u.1},
          c u.1.1 v * ∑ q : TauCeti.ArrowWalk D.AdjHom h u.1.1,
            ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod) =
          ∑ x : Σ u : {u : pa D v // h ∈ An D u.1}, TauCeti.ArrowWalk D.AdjHom h u.1.1,
            ((walkEdgeList (walkConsEquiv hhv x)).map fun e ↦ c e.1 e.2).prod := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp [walkConsEquiv]
        rw [prod_walkEdgeList_cons]
      rw [hsimp]
      symm
      refine Fintype.sum_equiv (walkConsEquiv hhv).symm
        (fun p : TauCeti.ArrowWalk D.AdjHom h v ↦
          ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod)
        (fun x : Σ u : {u : pa D v // h ∈ An D u.1}, TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
          ((walkEdgeList (walkConsEquiv hhv x)).map fun e ↦ c e.1 e.2).prod)
        fun p ↦ ?_
      have hinv : walkConsEquiv hhv ((walkConsEquiv hhv).symm p) = p :=
        (walkConsEquiv hhv).apply_symm_apply p
      rw [hinv]

/-- Ancestral Impulse-Response (AIR) formula for a linear SCM:
`F_{hi} = 1` for `h = i` and `F_{hi} = ∑_{π ∈ P_{hi}} ∏_{(u, v) ∈ π} c_{uv}` for `h ∈ an(i)`. -/
theorem ancestralAgg_linear_single {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0)
    {h i : V} (hh : h ∈ An D i) :
    let _ := fintypeArrowWalkOfIsAcyclic hD h i
    ancestralAgg hD (fun v x z ↦ linearLocalFn (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      if h = i then 1
      else ∑ p : TauCeti.ArrowWalk D.AdjHom h i,
        ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod := by
  dsimp only
  let _ := fintypeArrowWalkOfIsAcyclic hD h i
  rw [ancestralAgg_linear_single_eq_sum_walks hD c hh]
  split_ifs with hhi
  · subst hhi
    rw [Finset.sum_eq_single (TauCeti.ArrowWalk.nil h) (fun p _ hp ↦ ?_) (fun hnot ↦ ?_)]
    · simp
    · exfalso
      have hlen0 : p.length = 0 :=
        (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) h p
      cases p with
      | nil => exact hp rfl
      | cons _ _ => simp at hlen0
    · exact (hnot (Finset.mem_univ _)).elim
  · rfl

end LinearSCM

/-! ### 3. Example 2: Max-Linear Model -/

section MaxLinearSCM

/-- Local structural function `f_{pa(i)}(x_{pa(i)}, z) = (⋁_{u ∈ pa(i)} c_{ui} x_u) ∨ z`
for a max-linear SCM (`Section 3.2, item 2`). -/
def maxLinearLocalFn {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) (x : ι → ℝ≥0) (z : ℝ≥0) : ℝ≥0 :=
  (Finset.univ.sup fun u : ι ↦ c u * x u) ⊔ z

/-- Definitional unfolding of `maxLinearLocalFn`. -/
lemma maxLinearLocalFn_def {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) :
    maxLinearLocalFn c = fun x z ↦ (Finset.univ.sup fun u : ι ↦ c u * x u) ⊔ z := by
  unfold maxLinearLocalFn; rfl

/-- Pointwise evaluation of `maxLinearLocalFn`. -/
@[simp] lemma maxLinearLocalFn_apply {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) (x : ι → ℝ≥0)
    (z : ℝ≥0) :
    maxLinearLocalFn c x z = (Finset.univ.sup fun u : ι ↦ c u * x u) ⊔ z := by
  unfold maxLinearLocalFn; rfl

private lemma continuous_finset_sup_nnreal {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ≥0) (hg : ∀ u ∈ s, Continuous (g u)) :
    Continuous (fun a ↦ s.sup fun u ↦ g u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, bot_eq_zero]
    exact continuous_const
  | @insert u s _ ih =>
    have hfun : (fun a ↦ (insert u s).sup fun v ↦ g v a) =
        fun a ↦ g u a ⊔ (s.sup fun v ↦ g v a) := by
      funext a; exact Finset.sup_insert
    rw [hfun]
    exact (hg u (Finset.mem_insert_self u s)).sup
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

private lemma mul_finset_sup_nnreal {ι : Type*} (a : ℝ≥0) (s : Finset ι) (g : ι → ℝ≥0) :
    a * (s.sup g) = s.sup fun u ↦ a * g u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    exact NNReal.coe_injective (mul_max_of_nonneg _ _ (NNReal.coe_nonneg a))

private lemma sup_sigma_univ {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (g : (Σ a, β a) → ℝ≥0) :
    (Finset.univ.sup g) = Finset.univ.sup fun a : α ↦ Finset.univ.sup fun b : β a ↦ g ⟨a, b⟩ := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ⟨a, b⟩ _ ↦ ?_
    exact (Finset.le_sup (f := fun b' : β a ↦ g ⟨a, b'⟩) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun a' : α ↦ Finset.univ.sup fun b' : β a' ↦ g ⟨a', b'⟩)
        (Finset.mem_univ a))
  · refine Finset.sup_le fun a _ ↦ Finset.sup_le fun b _ ↦ ?_
    exact Finset.le_sup (f := g) (Finset.mem_univ (⟨a, b⟩ : Σ a, β a))

/-- Coordinatewise monotonicity of the max-linear local structural function. -/
theorem isCoordMono_maxLinearLocalFn {ι : Type*} [Fintype ι] (c : ι → ℝ≥0) :
    IsCoordMono (maxLinearLocalFn c) :=
  IsCoordMono.of_le fun _ x₂ _ _ hx hz ↦ by
    simp only [maxLinearLocalFn_apply]
    refine sup_le_sup (Finset.sup_le fun u _ ↦ ?_) hz
    exact (mul_le_mul_of_nonneg_left (hx u) bot_le).trans
      (Finset.le_sup (f := fun v : ι ↦ c v * x₂ v) (Finset.mem_univ u))

/-- Properties 1–5 (`IsLocalStructuralFn`) of the max-linear local structural function when all
edge coefficients are strictly positive (`Section 3.2, item 2`; strict positivity is required for
Property 2 `vanish_iff_zero`). -/
theorem isLocalStructuralFn_maxLinearLocalFn {ι : Type*} [Fintype ι] {c : ι → ℝ≥0}
    (hc : ∀ u, 0 < c u) : IsLocalStructuralFn (maxLinearLocalFn c) where
  vanish_iff_zero x z := by
    simp only [maxLinearLocalFn_apply]
    rw [← bot_eq_zero, sup_eq_bot_iff, Finset.sup_eq_bot_iff]
    simp only [bot_eq_zero, Finset.mem_univ, forall_true_left, mul_eq_zero, (hc _).ne', false_or,
      funext_iff, Pi.zero_apply]
  continuous := by
    have hfun : (fun p : (ι → ℝ≥0) × ℝ≥0 ↦ maxLinearLocalFn c p.1 p.2) =
        fun p ↦ (Finset.univ.sup fun u : ι ↦ c u * p.1 u) ⊔ p.2 := by
      funext p; exact maxLinearLocalFn_apply c p.1 p.2
    rw [hfun]
    refine Continuous.sup ?_ continuous_snd
    exact continuous_finset_sup_nnreal Finset.univ
      (fun u (p : (ι → ℝ≥0) × ℝ≥0) ↦ c u * p.1 u)
      (fun u _ ↦ continuous_const.mul ((continuous_apply u).comp continuous_fst))
  homogeneous a x z := by
    simp only [maxLinearLocalFn_apply, Pi.smul_apply, smul_eq_mul]
    have hmax : a * ((Finset.univ.sup fun u : ι ↦ c u * x u) ⊔ z) =
        a * (Finset.univ.sup fun u : ι ↦ c u * x u) ⊔ a * z :=
      NNReal.coe_injective (mul_max_of_nonneg _ _ (NNReal.coe_nonneg a))
    rw [hmax, mul_finset_sup_nnreal]
    congr 1
    refine Finset.sup_congr rfl fun u _ ↦ by ring
  coordDeletionMono := (isCoordMono_maxLinearLocalFn c).coordDeletionMono

private lemma ancestralAgg_maxLinear_zero {V : Type*} [Finite V] {D : Digraph V}
    [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0) (i : V) :
    ancestralAgg hD (fun v x z ↦ maxLinearLocalFn (fun u ↦ c u.1 v) x z) i 0 = 0 := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, maxLinearLocalFn_apply, Pi.zero_apply]
    have hsup0 : ∀ a : ℝ≥0, a ⊔ 0 = a := fun a ↦ sup_bot_eq a
    rw [hsup0]
    refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) bot_le
    have hu := ih u.1 (mem_an_iff.mp (mem_an_of_adj (mem_pa_iff.mp u.2)))
    change c u.1 v * ancestralAgg hD _ u.1 0 ≤ 0
    rw [hu, mul_zero]

/-- Unified path-maximum expansion of `ancestralAgg` at a unit impulse `e_h` for all
`h ∈ An(D, i)` in a max-linear SCM on a finite DAG. -/
theorem ancestralAgg_maxLinear_single_eq_sup_walks {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0)
    {h i : V} (hh : h ∈ An D i) :
    let _ := fintypeArrowWalkOfIsAcyclic hD h i
    ancestralAgg hD (fun v x z ↦ maxLinearLocalFn (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      Finset.univ.sup fun p : TauCeti.ArrowWalk D.AdjHom h i ↦
        ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod := by
  classical
  induction i using (wellFounded_transGen_adj hD).induction generalizing h with
  | h v ih =>
    let _ := fintypeArrowWalkOfIsAcyclic hD h v
    rw [ancestralAgg_eq, maxLinearLocalFn_apply]
    have hterm : ∀ u : pa D v,
        c u.1 v * ancestralAgg hD (fun w x z ↦ maxLinearLocalFn (fun y ↦ c y.1 w) x z) u.1
          (fun k ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) =
        if hhu : h ∈ An D u.1 then
          let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
          c u.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
            ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
        else 0 := by
      intro u
      split_ifs with hhu
      · have heq : (fun k : An D u.1 ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) =
            (Pi.single (⟨h, hhu⟩ : An D u.1) (1 : ℝ≥0) : An D u.1 → ℝ≥0) := by
          funext k
          by_cases hk : k.1 = h
          · have hk1 : k = ⟨h, hhu⟩ := Subtype.ext hk
            simp [hk1]
          · have hk1 : k ≠ ⟨h, hhu⟩ := fun hsub ↦ hk (congrArg Subtype.val hsub)
            have hk2 : (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v) ≠ ⟨h, hh⟩ :=
              fun hsub ↦ hk (congrArg Subtype.val hsub)
            simp [hk1, hk2]
        rw [heq, ih u.1 (mem_an_iff.mp (mem_an_of_adj (mem_pa_iff.mp u.2))) hhu]
      · have heq0 : (fun k : An D u.1 ↦ (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0)
            (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v)) = 0 := by
          funext k
          have hk : (⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩ : An D v) ≠ ⟨h, hh⟩ := by
            intro hsub
            have hkh : k.1 = h := congrArg Subtype.val hsub
            exact hhu (hkh ▸ k.2)
          simp [hk]
        rw [heq0, ancestralAgg_maxLinear_zero hD c u.1, mul_zero]
    simp_rw [hterm]
    by_cases hhv : h = v
    · subst hhv
      have hnoise :
          (Pi.single (⟨h, hh⟩ : An D h) (1 : ℝ≥0) : An D h → ℝ≥0) ⟨h, self_mem_An D h⟩ = 1 := by
        simp
      have hsup0 : (Finset.univ.sup fun u : pa D h ↦
          if hhu : h ∈ An D u.1 then
            let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
            c u.1 h * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
          else 0) = 0 := by
        rw [← bot_eq_zero, Finset.sup_eq_bot_iff]
        intro u _
        split_ifs with hhu
        · exact absurd hhu (not_mem_an_of_adj hD (mem_pa_iff.mp u.2))
        · exact bot_eq_zero
      rw [hsup0, hnoise, ← bot_eq_zero, bot_sup_eq]
      symm
      refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) ?_
      · have hlen0 : p.length = 0 :=
          (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) h p
        cases p with
        | nil => simp
        | cons _ _ => simp at hlen0
      · simpa using (Finset.le_sup (f := fun p : TauCeti.ArrowWalk D.AdjHom h h ↦
          ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod)
          (Finset.mem_univ (TauCeti.ArrowWalk.nil h)))
    · have hnoise :
          (Pi.single (⟨h, hh⟩ : An D v) (1 : ℝ≥0) : An D v → ℝ≥0) ⟨v, self_mem_An D v⟩ = 0 := by
        have hne_sub : (⟨v, self_mem_An D v⟩ : An D v) ≠ ⟨h, hh⟩ :=
          fun hsub ↦ hhv (congrArg Subtype.val hsub).symm
        simp [hne_sub]
      have hsup_zero : ∀ a : ℝ≥0, a ⊔ 0 = a := fun a ↦ sup_bot_eq a
      rw [hnoise, hsup_zero]
      let _ : ∀ u : pa D v, Fintype (TauCeti.ArrowWalk D.AdjHom h u.1) :=
        fun u ↦ fintypeArrowWalkOfIsAcyclic hD h u.1
      let _ : ∀ u : {u : pa D v // h ∈ An D u.1}, Fintype (TauCeti.ArrowWalk D.AdjHom h u.1.1) :=
        fun u ↦ fintypeArrowWalkOfIsAcyclic hD h u.1.1
      have hsplit : (Finset.univ.sup fun u : pa D v ↦
          if hhu : h ∈ An D u.1 then
            let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
            c u.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
          else 0) =
          Finset.univ.sup fun u : {u : pa D v // h ∈ An D u.1} ↦
            c u.1.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
              ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod := by
        refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun u _ ↦ ?_)
        · by_cases hhu : h ∈ An D u.1
          · have hterm_u : (if hhu' : h ∈ An D u.1 then
                let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
                c u.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
                  ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
              else 0) =
                c u.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
                  ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod := by
              split_ifs; rfl
            rw [hterm_u]
            exact Finset.le_sup (f := fun u' : {u : pa D v // h ∈ An D u.1} ↦
              let _ := fintypeArrowWalkOfIsAcyclic hD h u'.1.1
              c u'.1.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u'.1.1 ↦
                ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod) (Finset.mem_univ ⟨u, hhu⟩)
          · have hterm_u : (if hhu' : h ∈ An D u.1 then
                let _ := fintypeArrowWalkOfIsAcyclic hD h u.1
                c u.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1 ↦
                  ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
              else 0) = 0 := by
              split_ifs; rfl
            rw [hterm_u, ← bot_eq_zero]
            exact bot_le
        · have hle := Finset.le_sup (f := fun u' : pa D v ↦
            if hhu : h ∈ An D u'.1 then
              let _ := fintypeArrowWalkOfIsAcyclic hD h u'.1
              c u'.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u'.1 ↦
                ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
            else 0) (Finset.mem_univ u.1)
          have hterm_u : (if hhu : h ∈ An D u.1.1 then
              let _ := fintypeArrowWalkOfIsAcyclic hD h u.1.1
              c u.1.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
                ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod
            else 0) =
              c u.1.1 v * Finset.univ.sup fun q : TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
                ((walkEdgeList q).map fun e ↦ c e.1 e.2).prod := by
            split_ifs with hnot
            · rfl
            · exact absurd u.2 hnot
          rwa [hterm_u] at hle
      rw [hsplit]
      symm
      have hbij : (Finset.univ.sup fun p : TauCeti.ArrowWalk D.AdjHom h v ↦
          ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod) =
          Finset.univ.sup fun x : Σ u : {u : pa D v // h ∈ An D u.1},
            TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
            ((walkEdgeList (walkConsEquiv hhv x)).map fun e ↦ c e.1 e.2).prod := by
        refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) (Finset.sup_le fun x _ ↦ ?_)
        · have hle := Finset.le_sup
            (f := fun x : Σ u : {u : pa D v // h ∈ An D u.1},
              TauCeti.ArrowWalk D.AdjHom h u.1.1 ↦
              ((walkEdgeList (walkConsEquiv hhv x)).map fun e ↦ c e.1 e.2).prod)
            (Finset.mem_univ ((walkConsEquiv hhv).symm p))
          rwa [(walkConsEquiv hhv).apply_symm_apply p] at hle
        · exact Finset.le_sup (f := fun p : TauCeti.ArrowWalk D.AdjHom h v ↦
            ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod)
            (Finset.mem_univ (walkConsEquiv hhv x))
      rw [hbij, sup_sigma_univ]
      refine Finset.sup_congr rfl fun u _ ↦ ?_
      rw [mul_finset_sup_nnreal]
      refine Finset.sup_congr rfl fun q _ ↦ ?_
      dsimp [walkConsEquiv]
      rw [prod_walkEdgeList_cons]

/-- Ancestral Impulse-Response (AIR) formula for a max-linear model (`Section 3.2, item 2`):
`F_{hi} = 1` for `h = i` and `F_{hi} = ⋁_{π ∈ P_{hi}} ∏_{(u, v) ∈ π} c_{uv}` for `h ∈ an(i)`. -/
theorem ancestralAgg_maxLinear_single {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0)
    {h i : V} (hh : h ∈ An D i) :
    let _ := fintypeArrowWalkOfIsAcyclic hD h i
    ancestralAgg hD (fun v x z ↦ maxLinearLocalFn (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      if h = i then 1
      else Finset.univ.sup fun p : TauCeti.ArrowWalk D.AdjHom h i ↦
        ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod := by
  dsimp only
  let _ := fintypeArrowWalkOfIsAcyclic hD h i
  rw [ancestralAgg_maxLinear_single_eq_sup_walks hD c hh]
  split_ifs with hhi
  · subst hhi
    refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) ?_
    · have hlen0 : p.length = 0 :=
        (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) h p
      cases p with
      | nil => simp
      | cons _ _ => simp at hlen0
    · simpa using (Finset.le_sup (f := fun p : TauCeti.ArrowWalk D.AdjHom h h ↦
        ((walkEdgeList p).map fun e ↦ c e.1 e.2).prod)
        (Finset.mem_univ (TauCeti.ArrowWalk.nil h)))
  · rfl

end MaxLinearSCM

end Papers.arxiv_2604_04118
