module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.VertexScaling
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Infinitely Triangulated Surfaces, Graph Exhaustions, and $L^\infty$ Spaces

Foundational surface-triangulation assumptions, combinatorial distance-ball exhaustions,
countability of the vertex set, and $L^\infty$ norm / continuity infrastructure for
combinatorial Calabi flows on infinitely triangulated connected surfaces without boundary.

## Main declarations

- `Papers.arxiv_2610_25745.IsInfiniteSurfaceTriangulation`: locally finite, connected, pure
  2-dimensional simplicial surface without boundary on an infinite vertex set with vertex
  degrees bounded by `D`.
- `Papers.arxiv_2610_25745.ballVertices`, `Papers.arxiv_2610_25745.ballFinset`,
  `Papers.arxiv_2610_25745.finite_ballVertices`,
  `Papers.arxiv_2610_25745.iUnion_ballVertices`,
  `Papers.arxiv_2610_25745.countable_of_infiniteSurface`,
  `Papers.arxiv_2610_25745.ballVertices_subset_innerVertices`: finite exhaustion of an infinite
  triangulated surface by combinatorial graph-distance balls.
- `Papers.arxiv_2610_25745.IsLInfBounded`, `Papers.arxiv_2610_25745.linfNorm`,
  `Papers.arxiv_2610_25745.ContinuousInLInf`,
  `Papers.arxiv_2610_25745.continuousOn_linfNorm_sub`,
  `Papers.arxiv_2610_25745.continuousInLInf_of_lipschitz`: $L^\infty(V)$ norm and time-continuity.

## Source correspondence

Corresponds to Section 1.2 of Yuerong Bian and Xu Xu,
*Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`),
together with the finite exhaustion construction in Sections 2.2 and 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

/-! ### 1. Infinitely Triangulated Surfaces Without Boundary -/

section SurfaceSetup

variable {V : Type*}

/-- An infinite, connected, locally finite combinatorial triangulated surface without boundary
whose vertex degrees are uniformly bounded by `D`. Every vertex link is a finite link cycle
(which gives local finiteness, absence of boundary, and degree at least `3`). -/
def IsInfiniteSurfaceTriangulation (T : AbstractSimplicialComplex V) (D : ℕ) : Prop :=
  Infinite V ∧ T.IsPure 2 ∧ (∀ i : V, (T.vertexLink i).IsLinkCycle) ∧
    T.oneSkeleton.Connected ∧ ∀ i : V, (T.vertexLink i).vertices.ncard ≤ D

/-- Defining equality for `IsInfiniteSurfaceTriangulation`. -/
theorem isInfiniteSurfaceTriangulation_def (T : AbstractSimplicialComplex V) (D : ℕ) :
    IsInfiniteSurfaceTriangulation T D = (Infinite V ∧ T.IsPure 2 ∧
      (∀ i : V, (T.vertexLink i).IsLinkCycle) ∧ T.oneSkeleton.Connected ∧
      ∀ i : V, (T.vertexLink i).vertices.ncard ≤ D) := by rfl

@[simp, grind =]
theorem isInfiniteSurfaceTriangulation_iff {T : AbstractSimplicialComplex V} {D : ℕ} :
    IsInfiniteSurfaceTriangulation T D ↔ Infinite V ∧ T.IsPure 2 ∧
      (∀ i : V, (T.vertexLink i).IsLinkCycle) ∧ T.oneSkeleton.Connected ∧
      ∀ i : V, (T.vertexLink i).vertices.ncard ≤ D := Iff.rfl

namespace IsInfiniteSurfaceTriangulation

theorem infinite {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : Infinite V := hT.1

theorem isPure {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : T.IsPure 2 := hT.2.1

theorem linkCycle {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    (T.vertexLink i).IsLinkCycle := hT.2.2.1 i

theorem connected {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : T.oneSkeleton.Connected := hT.2.2.2.1

theorem degree_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    (T.vertexLink i).vertices.ncard ≤ D := hT.2.2.2.2 i

theorem nonempty {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : Nonempty V := hT.connected.nonempty

theorem isLocallyFiniteSurface {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : IsLocallyFiniteSurface T :=
  ⟨hT.isPure, fun i ↦ Or.inl (hT.linkCycle i)⟩

/-- For every vertex `i`, the set of $1$-skeleton neighbors of `i` is finite. -/
theorem adj_finite {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    {j : V | T.oneSkeleton.Adj i j}.Finite := by
  have hsub : {j : V | T.oneSkeleton.Adj i j} = (T.vertexLink i).vertices := by
    ext j; simp [T.mem_vertices_vertexLink_iff]
  rw [hsub]
  exact (isLinkCycle_iff.mp (hT.linkCycle i)).1

/-- For every vertex `i`, the set of ordered neighbor pairs `(j, k)` forming a triangle `{i, j, k}`
is finite. -/
theorem tri_finite {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    {p : V × V | IsTriangle T i p.1 p.2}.Finite :=
  ((hT.adj_finite i).prod (hT.adj_finite i)).subset fun _ hp ↦ ⟨hp.adj_12, hp.adj_13⟩

/-- For every pair `(i, j)`, the set of opposite vertices `k` forming a triangle `{i, j, k}`
is finite. -/
theorem edge_tri_finite {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i j : V) :
    {k : V | IsTriangle T i j k}.Finite :=
  (hT.adj_finite i).subset fun _ hk ↦ hk.adj_13

/-- Every vertex degree is at least `3` because its link is a link cycle. -/
theorem three_le_vertexDegree {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    3 ≤ (T.vertexLink i).vertices.ncard :=
  (hT.linkCycle i).three_le_ncard_vertices

/-- The uniform degree bound `D` is at least `3` whenever `T` is an infinite triangulated
surface. -/
theorem three_le_degreeBound {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : 3 ≤ D := by
  obtain ⟨i₀⟩ := hT.nonempty
  exact (hT.three_le_vertexDegree i₀).trans (hT.degree_le i₀)

/-- Every vertex `i` is incident to at least one triangle. -/
theorem exists_triangle_at {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) :
    ∃ j k : V, IsTriangle T i j k := by
  obtain ⟨m, hm, c, _, _, _, _, htri⟩ := exists_cyclic_enum_triangles (hT.linkCycle i)
  exact ⟨c ⟨0, by omega⟩, c (cycNext (by omega) ⟨0, by omega⟩), htri ⟨0, by omega⟩⟩

/-- There exists at least one triangle in an infinite triangulated surface. -/
theorem exists_triangle {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) :
    ∃ i j k : V, IsTriangle T i j k := by
  obtain ⟨i⟩ := hT.nonempty
  obtain ⟨j, k, htri⟩ := hT.exists_triangle_at i
  exact ⟨i, j, k, htri⟩

/-- Every $1$-skeleton edge `{i, j}` lies in exactly two distinct triangles `i j k₁` and
`i j k₂`. -/
theorem exists_two_opp {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    ∃ k₁ k₂ : V, k₁ ≠ k₂ ∧ ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂ := by
  have hj : j ∈ (T.vertexLink i).vertices := T.mem_vertices_vertexLink_iff.mpr hadj
  have hdeg := (isLinkCycle_iff.mp (hT.linkCycle i)).2.2.2.2 j hj
  obtain ⟨k₁, k₂, hne, hset⟩ := Set.ncard_eq_two.mp hdeg
  refine ⟨k₁, k₂, hne, fun k ↦ ?_⟩
  rw [← vertexLink_oneSkeleton_adj_iff_isTriangle]
  have hk : k ∈ {w : V | (T.vertexLink i).oneSkeleton.Adj j w} ↔ k ∈ ({k₁, k₂} : Set V) := by
    rw [hset]
  simpa using hk

/-- For any vertex `i`, the number of $1$-skeleton neighbors of `i` is at most `D`. -/
theorem card_adj_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V)
    [Fintype {j : V // T.oneSkeleton.Adj i j}] :
    Fintype.card {j : V // T.oneSkeleton.Adj i j} ≤ D := by
  classical
  have hfin : {j : V | T.oneSkeleton.Adj i j}.Finite := hT.adj_finite i
  have heq : {j : V | T.oneSkeleton.Adj i j} = (T.vertexLink i).vertices := by
    ext j; simp [T.mem_vertices_vertexLink_iff]
  rw [Fintype.card_of_subtype hfin.toFinset (fun _ ↦ by simp), ← Set.ncard_coe_finset hfin.toFinset]
  have hnc : (hfin.toFinset : Set V) = (T.vertexLink i).vertices := by
    rw [← heq]; ext j; simp
  rw [hnc]
  exact hT.degree_le i

/-- Triangle-inequality and cardinality bound for `finsum` over the neighbors of a vertex `i`. -/
theorem abs_finsum_adj_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) (f : V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j : V, T.oneSkeleton.Adj i j → |f j| ≤ C) :
    |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, f j.1| ≤ (D : ℝ) * C := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  rw [finsum_eq_sum_of_fintype]
  have hcard : Fintype.card {j : V // T.oneSkeleton.Adj i j} ≤ D := hT.card_adj_le i
  calc
    |∑ j : {j : V // T.oneSkeleton.Adj i j}, f j.1|
        ≤ ∑ j : {j : V // T.oneSkeleton.Adj i j}, |f j.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : {j : V // T.oneSkeleton.Adj i j}, C := Finset.sum_le_sum fun j _ ↦ hf j.1 j.2
    _ = (Fintype.card {j : V // T.oneSkeleton.Adj i j} : ℝ) * C := by simp
    _ ≤ (D : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

/-- Nonnegative sum bound over the neighbors of a vertex `i`. -/
theorem finsum_adj_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i : V) (f : V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j : V, T.oneSkeleton.Adj i j → f j ≤ C)
    (hf_nn : ∀ j : V, T.oneSkeleton.Adj i j → 0 ≤ f j) :
    ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, f j.1 ≤ (D : ℝ) * C := by
  have hnn : 0 ≤ ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, f j.1 :=
    finsum_nonneg fun j ↦ hf_nn j.1 j.2
  rw [← abs_of_nonneg hnn]
  exact hT.abs_finsum_adj_le i f hC fun j hij ↦ by
    rw [abs_of_nonneg (hf_nn j hij)]; exact hf j hij

/-- Any `ε`-uniformly nondegenerate PL metric on an infinite triangulated surface satisfies
`ε ≤ π / 3`. -/
theorem epsilon_le_pi_div_three {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l : V → V → ℝ} (hl : IsPLMetric T l) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) : ε ≤ Real.pi / 3 := by
  obtain ⟨i, j, k, htri⟩ := hT.exists_triangle
  have hsum := triAngle_sum_eq_pi hl htri
  have h1 := hnd.2 i j k htri
  have h2 := hnd.2 j k i htri.rot
  have h3 := hnd.2 k i j htri.rot'
  linarith

end IsInfiniteSurfaceTriangulation

/-! ### 2. Elementary Trigonometric Bounds for `ε ∈ (0, π / 2)` -/

theorem cot_pos_of_pos_lt_pi_div_two {ε : ℝ} (h0 : 0 < ε) (hpi : ε < Real.pi / 2) :
    0 < Real.cot ε := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))

theorem abs_cot_le_cot_of_mem_Icc {ε θ : ℝ} (hε : 0 < ε) (hε_le : θ ≤ Real.pi - ε)
    (hθ : ε ≤ θ) : |Real.cot θ| ≤ Real.cot ε := by
  have hpi_le : ε ≤ Real.pi / 2 := by linarith
  by_cases hpi_eq : ε = Real.pi / 2
  · have hth : θ = Real.pi / 2 := by linarith
    subst hth hpi_eq
    simp [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
  · have hpi : ε < Real.pi / 2 := lt_of_le_of_ne hpi_le hpi_eq
    have hsin_eps : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
    have hsin_theta : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [abs_le]
    constructor
    · have hsin_ge : Real.sin ε ≤ Real.sin θ := by
        by_cases hhalf : θ ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ
        · push Not at hhalf
          rw [← Real.sin_pi_sub θ]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hcos_le : -Real.cos ε ≤ Real.cos θ := by
        rw [← Real.cos_pi_sub ε]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hε_le
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
      calc -(Real.cos ε / Real.sin ε)
          = (-Real.cos ε) / Real.sin ε := (neg_div _ _).symm
        _ ≤ (-Real.cos ε) / Real.sin θ := by
          have hce : 0 ≤ Real.cos ε :=
            (Real.cos_pos_of_mem_Ioo (x := ε) ⟨by linarith, hpi⟩).le
          have hneg : -Real.cos ε ≤ 0 := neg_nonpos.mpr hce
          rw [div_le_div_iff₀ hsin_eps hsin_theta]
          nlinarith
        _ ≤ Real.cos θ / Real.sin θ := div_le_div_of_nonneg_right hcos_le hsin_theta.le
    · rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsin_theta hsin_eps]
      have hsin_sub : 0 ≤ Real.sin (θ - ε) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub] at hsin_sub
      linarith

/-! ### 3. Combinatorial Distance-Ball Exhaustion and Countability -/

/-- Combinatorial distance ball `B_n(i₀) = {j ∈ V | dist(i₀, j) ≤ n}` in `T.oneSkeleton`. -/
def ballVertices (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) : Set V :=
  {j : V | T.oneSkeleton.dist i₀ j ≤ n}

theorem ballVertices_def (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    ballVertices T i₀ n = {j : V | T.oneSkeleton.dist i₀ j ≤ n} := by rfl

@[simp, grind =]
theorem mem_ballVertices_iff {T : AbstractSimplicialComplex V} {i₀ j : V} {n : ℕ} :
    j ∈ ballVertices T i₀ n ↔ T.oneSkeleton.dist i₀ j ≤ n := Iff.rfl

theorem ballVertices_mono {T : AbstractSimplicialComplex V} (i₀ : V) {m n : ℕ} (hmn : m ≤ n) :
    ballVertices T i₀ m ⊆ ballVertices T i₀ n := fun _ hj ↦ hj.trans hmn

theorem self_mem_ballVertices (T : AbstractSimplicialComplex V) (i₀ : V) (n : ℕ) :
    i₀ ∈ ballVertices T i₀ n := by
  simp [mem_ballVertices_iff]

theorem ballVertices_zero {T : AbstractSimplicialComplex V}
    (hconn : T.oneSkeleton.Connected) (i₀ : V) :
    ballVertices T i₀ 0 = {i₀} := by
  ext j
  simp only [mem_ballVertices_iff, Nat.le_zero, hconn.dist_eq_zero_iff, mem_singleton_iff,
    eq_comm]

theorem dist_le_add_one_of_adj {G : SimpleGraph V} (hconn : G.Connected)
    {i₀ v w : V} (hvw : G.Adj v w) : G.dist i₀ w ≤ G.dist i₀ v + 1 := by
  by_cases hiv : i₀ = v
  · subst hiv
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hvw]
  · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero
      (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hiv, hconn i₀ v⟩)
    let hwalk : G.Walk i₀ w := p.append hvw.toWalk
    have hlen : hwalk.length = p.length + 1 := by
      simp [hwalk, SimpleGraph.Walk.length_append]
    have hle := G.dist_le hwalk
    omega

theorem ballVertices_succ_subset {T : AbstractSimplicialComplex V}
    (i₀ : V) (n : ℕ) :
    ballVertices T i₀ (n + 1) ⊆
      ballVertices T i₀ n ∪ ⋃ v ∈ ballVertices T i₀ n, {w : V | T.oneSkeleton.Adj v w} := by
  intro j hj
  rw [mem_ballVertices_iff] at hj
  by_cases hj0 : T.oneSkeleton.dist i₀ j ≤ n
  · exact Or.inl hj0
  · have hne0 : T.oneSkeleton.dist i₀ j ≠ 0 := by omega
    obtain ⟨p, hp⟩ := T.oneSkeleton.exists_walk_of_dist_ne_zero hne0
    cases hp_rev : p.reverse with
    | nil =>
      have h0 : p.length = 0 := by
        simpa [hp_rev] using (SimpleGraph.Walk.length_reverse p).symm
      omega
    | @cons _ b _ hjb q =>
      have hlen_q : q.length + 1 = p.length := by
        have h1 : (p.reverse).length = p.length := SimpleGraph.Walk.length_reverse p
        rw [hp_rev, SimpleGraph.Walk.length_cons] at h1
        exact h1
      have hdist_b : T.oneSkeleton.dist i₀ b ≤ n := by
        have hle := T.oneSkeleton.dist_le q.reverse
        rw [SimpleGraph.Walk.length_reverse] at hle
        omega
      exact Or.inr (mem_iUnion₂.mpr ⟨b, hdist_b, hjb.symm⟩)

/-- Every combinatorial distance ball `B_n(i₀)` in an infinitely triangulated surface is finite. -/
theorem finite_ballVertices {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) :
    (ballVertices T i₀ n).Finite := by
  induction n with
  | zero =>
    rw [ballVertices_zero hT.connected i₀]
    exact finite_singleton i₀
  | succ n ih =>
    refine (ih.union (ih.biUnion fun v _ ↦ hT.adj_finite v)).subset ?_
    exact ballVertices_succ_subset i₀ n

/-- Finite `Finset V` view of the combinatorial distance ball `B_n(i₀)`. -/
noncomputable def ballFinset (T : AbstractSimplicialComplex V) {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) : Finset V :=
  (finite_ballVertices hT i₀ n).toFinset

theorem ballFinset_def (T : AbstractSimplicialComplex V) {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) :
    ballFinset T hT i₀ n = (finite_ballVertices hT i₀ n).toFinset := by rfl

@[simp, grind =]
theorem mem_ballFinset_iff {T : AbstractSimplicialComplex V} {D : ℕ}
    {hT : IsInfiniteSurfaceTriangulation T D} {i₀ j : V} {n : ℕ} :
    j ∈ ballFinset T hT i₀ n ↔ j ∈ ballVertices T i₀ n :=
  Set.Finite.mem_toFinset (finite_ballVertices hT i₀ n)

theorem self_mem_ballFinset (T : AbstractSimplicialComplex V) {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) :
    i₀ ∈ ballFinset T hT i₀ n :=
  mem_ballFinset_iff.mpr (self_mem_ballVertices T i₀ n)

/-- The distance balls `B_n(i₀)` exhaust `V`. -/
theorem iUnion_ballVertices (T : AbstractSimplicialComplex V) (i₀ : V) :
    (⋃ n : ℕ, ballVertices T i₀ n) = Set.univ := by
  ext j
  simp only [mem_iUnion, mem_ballVertices_iff, mem_univ, iff_true]
  exact ⟨T.oneSkeleton.dist i₀ j, le_rfl⟩

/-- The vertex set `V` of a connected locally finite triangulated surface is countable. -/
theorem countable_of_infiniteSurface {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) : Countable V := by
  obtain ⟨i₀⟩ := hT.nonempty
  have huniv : (Set.univ : Set V).Countable := by
    rw [← iUnion_ballVertices T i₀]
    exact countable_iUnion fun n ↦ (finite_ballVertices hT i₀ n).countable
  have hsub : Countable (Set.univ : Set V) := huniv.to_subtype
  exact Function.Injective.countable (f := fun x : V ↦ (⟨x, mem_univ x⟩ : (Set.univ : Set V)))
    (fun _ _ h ↦ congrArg Subtype.val h)

/-- Every vertex in `B_n(i₀)` is an inner vertex of `B_{n+1}(i₀)`. -/
theorem ballVertices_subset_innerVertices {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) :
    ballVertices T i₀ n ⊆ innerVertices T (ballVertices T i₀ (n + 1)) := by
  intro i hi
  refine ⟨ballVertices_mono i₀ (Nat.le_succ n) hi, hT.linkCycle i, fun j hij ↦ ?_⟩
  exact (dist_le_add_one_of_adj hT.connected hij).trans (Nat.add_le_add_right hi 1)

/-- For any vertex `i`, for all sufficiently large `n`, both `i` and all its $1$-skeleton
neighbors belong to `innerVertices T (ballVertices T i₀ n)` and the $2$-ball of `i` lies in
`ballFinset T hT i₀ n`. -/
theorem exists_ball_innerVertices_of_star {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ i : V) :
    ∃ N : ℕ, ∀ n ≥ N, i ∈ innerVertices T (ballVertices T i₀ n) ∧
      ∀ j : V, T.oneSkeleton.Adj i j → j ∈ innerVertices T (ballVertices T i₀ n) := by
  refine ⟨T.oneSkeleton.dist i₀ i + 2, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmem : ∀ v ∈ ballVertices T i₀ (T.oneSkeleton.dist i₀ i + 1 + k),
      v ∈ innerVertices T (ballVertices T i₀ (T.oneSkeleton.dist i₀ i + 2 + k)) := by
    have hsub := ballVertices_subset_innerVertices hT i₀ (T.oneSkeleton.dist i₀ i + 1 + k)
    rwa [show T.oneSkeleton.dist i₀ i + 1 + k + 1 = T.oneSkeleton.dist i₀ i + 2 + k by omega]
      at hsub
  refine ⟨hmem i (by rw [mem_ballVertices_iff]; omega), fun j hij ↦ ?_⟩
  exact hmem j (by
    rw [mem_ballVertices_iff]
    exact (dist_le_add_one_of_adj hT.connected hij).trans (by omega))

/-- For any `i ∈ ballFinset T hT i₀ n`, all $1$- and $2$-step neighbors of `i` lie in
`ballFinset T hT i₀ (n + 2)`. -/
theorem mem_ballFinset_two_ball {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {i₀ i : V} {n : ℕ}
    (hi : i ∈ ballFinset T hT i₀ n) :
    i ∈ ballFinset T hT i₀ (n + 2) ∧ ∀ j : V, T.oneSkeleton.Adj i j →
      j ∈ ballFinset T hT i₀ (n + 2) ∧ ∀ k : V, T.oneSkeleton.Adj j k →
        k ∈ ballFinset T hT i₀ (n + 2) := by
  rw [mem_ballFinset_iff, mem_ballVertices_iff] at hi
  refine ⟨mem_ballFinset_iff.mpr (by rw [mem_ballVertices_iff]; omega), fun j hij ↦ ?_⟩
  have hdj : T.oneSkeleton.dist i₀ j ≤ n + 1 :=
    (dist_le_add_one_of_adj hT.connected hij).trans (by omega)
  refine ⟨mem_ballFinset_iff.mpr (by rw [mem_ballVertices_iff]; omega), fun k hjk ↦ ?_⟩
  exact mem_ballFinset_iff.mpr (by
    rw [mem_ballVertices_iff]
    exact (dist_le_add_one_of_adj hT.connected hjk).trans (by omega))

/-! ### 4. $L^\infty(V)$ Norm and Time-Continuity -/

/-- A function `u : V → ℝ` is bounded in $L^\infty(V)$ if `{|u i| | i : V}` is bounded above. -/
def IsLInfBounded (u : V → ℝ) : Prop :=
  BddAbove (Set.range fun i : V ↦ |u i|)

theorem isLInfBounded_def (u : V → ℝ) :
    IsLInfBounded u = BddAbove (Set.range fun i : V ↦ |u i|) := by rfl

@[simp, grind =]
theorem isLInfBounded_iff {u : V → ℝ} :
    IsLInfBounded u ↔ BddAbove (Set.range fun i : V ↦ |u i|) := by rfl

theorem isLInfBounded_of_forall_abs_le {u : V → ℝ} {C : ℝ} (h : ∀ i : V, |u i| ≤ C) :
    IsLInfBounded u :=
  ⟨C, by rintro _ ⟨i, rfl⟩; exact h i⟩

theorem isLInfBounded_zero : IsLInfBounded (0 : V → ℝ) :=
  isLInfBounded_of_forall_abs_le (C := 0) fun _ ↦ by simp

theorem IsLInfBounded.neg {u : V → ℝ} (hu : IsLInfBounded u) :
    IsLInfBounded (fun i ↦ -u i) := by
  obtain ⟨Cu, hCu⟩ := hu
  exact isLInfBounded_of_forall_abs_le (C := Cu) fun i ↦ by rw [abs_neg]; exact hCu ⟨i, rfl⟩

theorem IsLInfBounded.sub {u v : V → ℝ} (hu : IsLInfBounded u) (hv : IsLInfBounded v) :
    IsLInfBounded (fun i ↦ u i - v i) := by
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cv, hCv⟩ := hv
  refine isLInfBounded_of_forall_abs_le (C := Cu + Cv) fun i ↦ ?_
  calc
    |u i - v i| ≤ |u i| + |v i| := abs_sub (u i) (v i)
    _ ≤ Cu + Cv := add_le_add (hCu ⟨i, rfl⟩) (hCv ⟨i, rfl⟩)

theorem IsLInfBounded.add {u v : V → ℝ} (hu : IsLInfBounded u) (hv : IsLInfBounded v) :
    IsLInfBounded (fun i ↦ u i + v i) := by
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cv, hCv⟩ := hv
  refine isLInfBounded_of_forall_abs_le (C := Cu + Cv) fun i ↦ ?_
  calc
    |u i + v i| ≤ |u i| + |v i| := abs_add_le (u i) (v i)
    _ ≤ Cu + Cv := add_le_add (hCu ⟨i, rfl⟩) (hCv ⟨i, rfl⟩)

theorem IsLInfBounded.smul {u : V → ℝ} (hu : IsLInfBounded u) (c : ℝ) :
    IsLInfBounded (fun i ↦ c * u i) := by
  obtain ⟨C, hC⟩ := hu
  refine isLInfBounded_of_forall_abs_le (C := |c| * C) fun i ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC ⟨i, rfl⟩) (abs_nonneg c)

/-- The $L^\infty(V)$ supremum norm `‖u‖_{L^∞} = sup_{i ∈ V} |u_i|`. -/
noncomputable def linfNorm (u : V → ℝ) : ℝ :=
  sSup (Set.range fun i : V ↦ |u i|)

theorem linfNorm_def (u : V → ℝ) :
    linfNorm u = sSup (Set.range fun i : V ↦ |u i|) := by rfl

theorem linfNorm_nonneg [Nonempty V] {u : V → ℝ} (hu : IsLInfBounded u) :
    0 ≤ linfNorm u := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (abs_nonneg (u i₀)).trans (le_csSup hu ⟨i₀, rfl⟩)

theorem abs_le_linfNorm {u : V → ℝ} (hu : IsLInfBounded u) (i : V) :
    |u i| ≤ linfNorm u :=
  le_csSup hu ⟨i, rfl⟩

theorem linfNorm_le_of_forall_abs_le [Nonempty V] {u : V → ℝ} {C : ℝ}
    (h : ∀ i : V, |u i| ≤ C) : linfNorm u ≤ C :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact h i)

@[simp]
theorem linfNorm_zero [Nonempty V] : linfNorm (0 : V → ℝ) = 0 :=
  le_antisymm (linfNorm_le_of_forall_abs_le fun _ ↦ by simp) (linfNorm_nonneg isLInfBounded_zero)

theorem linfNorm_eq_zero_iff [Nonempty V] {u : V → ℝ} (hu : IsLInfBounded u) :
    linfNorm u = 0 ↔ ∀ i : V, u i = 0 := by
  refine ⟨fun h i ↦ abs_eq_zero.mp (le_antisymm (h ▸ abs_le_linfNorm hu i) (abs_nonneg _)),
    fun h ↦ by simp [linfNorm, h]⟩

theorem linfNorm_sub_comm (u v : V → ℝ) :
    linfNorm (fun i ↦ u i - v i) = linfNorm (fun i ↦ v i - u i) := by
  simp only [linfNorm_def, abs_sub_comm]

theorem linfNorm_sub_triangle [Nonempty V] {u v w : V → ℝ}
    (huv : IsLInfBounded (fun i ↦ u i - v i)) (hvw : IsLInfBounded (fun i ↦ v i - w i)) :
    linfNorm (fun i ↦ u i - w i) ≤
      linfNorm (fun i ↦ u i - v i) + linfNorm (fun i ↦ v i - w i) := by
  refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
  calc
    |u i - w i| ≤ |u i - v i| + |v i - w i| := abs_sub_le (u i) (v i) (w i)
    _ ≤ linfNorm (fun i ↦ u i - v i) + linfNorm (fun i ↦ v i - w i) :=
        add_le_add (abs_le_linfNorm huv i) (abs_le_linfNorm hvw i)

theorem abs_linfNorm_sub_linfNorm_le [Nonempty V] {u v : V → ℝ}
    (hu : IsLInfBounded u) (hv : IsLInfBounded v) :
    |linfNorm u - linfNorm v| ≤ linfNorm (fun i ↦ u i - v i) := by
  have huv := hu.sub hv
  have h1 : linfNorm u ≤ linfNorm v + linfNorm (fun i ↦ u i - v i) := by
    refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
    calc
      |u i| ≤ |v i| + |u i - v i| := by
        simpa [add_comm] using abs_sub_le (u i) (v i) 0
      _ ≤ linfNorm v + linfNorm (fun i ↦ u i - v i) :=
          add_le_add (abs_le_linfNorm hv i) (abs_le_linfNorm huv i)
  have h2 : linfNorm v ≤ linfNorm u + linfNorm (fun i ↦ u i - v i) := by
    refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
    calc
      |v i| ≤ |u i| + |u i - v i| := by
        rw [abs_sub_comm (u i) (v i)]
        simpa [add_comm] using abs_sub_le (v i) (u i) 0
      _ ≤ linfNorm u + linfNorm (fun i ↦ u i - v i) :=
          add_le_add (abs_le_linfNorm hu i) (abs_le_linfNorm huv i)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem linfNorm_convex_combo_le [Nonempty V] {u v : V → ℝ}
    (hu : IsLInfBounded u) (hv : IsLInfBounded v) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    linfNorm (fun i ↦ (1 - s) * v i + s * u i) ≤ (1 - s) * linfNorm v + s * linfNorm u := by
  refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
  calc
    |(1 - s) * v i + s * u i| ≤ |(1 - s) * v i| + |s * u i| := abs_add_le _ _
    _ = (1 - s) * |v i| + s * |u i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
    _ ≤ (1 - s) * linfNorm v + s * linfNorm u :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_le_linfNorm hv i) (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left (abs_le_linfNorm hu i) hs0)

/-- Time-continuity of a family `u : ℝ → V → ℝ` on `[0, T]` with respect to `L^∞(V)`,
written `u ∈ C([0, T]; L^∞(V))`. -/
def ContinuousInLInf (u : ℝ → V → ℝ) (T_end : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T_end, IsLInfBounded (u t)) ∧
    ∀ t ∈ Icc 0 T_end, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T_end, |s - t| < δ →
      linfNorm (fun i ↦ u s i - u t i) < ε

theorem continuousInLInf_def (u : ℝ → V → ℝ) (T_end : ℝ) :
    ContinuousInLInf u T_end = ((∀ t ∈ Icc 0 T_end, IsLInfBounded (u t)) ∧
      ∀ t ∈ Icc 0 T_end, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T_end, |s - t| < δ →
        linfNorm (fun i ↦ u s i - u t i) < ε) := by rfl

@[simp, grind =]
theorem continuousInLInf_iff {u : ℝ → V → ℝ} {T_end : ℝ} :
    ContinuousInLInf u T_end ↔ (∀ t ∈ Icc 0 T_end, IsLInfBounded (u t)) ∧
      ∀ t ∈ Icc 0 T_end, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T_end, |s - t| < δ →
        linfNorm (fun i ↦ u s i - u t i) < ε := by rfl

/-- If `u` and `v` are continuous in `L^∞(V)` on `[0, T]`, then `t ↦ ‖u(t) - v(t)‖_{L^∞}` is
continuous on `[0, T]`. -/
theorem continuousOn_linfNorm_sub [Nonempty V] {u v : ℝ → V → ℝ} {T_end : ℝ}
    (hu : ContinuousInLInf u T_end) (hv : ContinuousInLInf v T_end) :
    ContinuousOn (fun t ↦ linfNorm (fun i ↦ u t i - v t i)) (Icc 0 T_end) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δu, hδu, hbu⟩ := hu.2 t ht (ε / 2) (half_pos hε)
  obtain ⟨δv, hδv, hbv⟩ := hv.2 t ht (ε / 2) (half_pos hε)
  refine ⟨min δu δv, lt_min hδu hδv, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hsu := (hu.1 s hs).sub (hv.1 s hs)
  have htu := (hu.1 t ht).sub (hv.1 t ht)
  have hdiff := abs_linfNorm_sub_linfNorm_le hsu htu
  have h1 : linfNorm (fun i ↦ u s i - v s i) - linfNorm (fun i ↦ u t i - v t i) ≤
      linfNorm (fun i ↦ (u s i - v s i) - (u t i - v t i)) :=
    (le_abs_self _).trans hdiff
  have h2 : linfNorm (fun i ↦ u t i - v t i) - linfNorm (fun i ↦ u s i - v s i) ≤
      linfNorm (fun i ↦ (u s i - v s i) - (u t i - v t i)) := by
    have := (neg_le_abs _).trans hdiff
    linarith
  have htri : linfNorm (fun i ↦ (u s i - v s i) - (u t i - v t i)) ≤
      linfNorm (fun i ↦ u s i - u t i) + linfNorm (fun i ↦ v s i - v t i) := by
    refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
    calc
      |(u s i - v s i) - (u t i - v t i)|
          = |(u s i - u t i) - (v s i - v t i)| := by ring_nf
      _ ≤ |u s i - u t i| + |v s i - v t i| := abs_sub _ _
      _ ≤ linfNorm (fun i ↦ u s i - u t i) + linfNorm (fun i ↦ v s i - v t i) :=
          add_le_add (abs_le_linfNorm ((hu.1 s hs).sub (hu.1 t ht)) i)
            (abs_le_linfNorm ((hv.1 s hs).sub (hv.1 t ht)) i)
  have hbu' := hbu s hs (hst.trans_le (min_le_left _ _))
  have hbv' := hbv s hs (hst.trans_le (min_le_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- If `u` is continuous in `L^∞(V)` on `[0, T]`, then `t ↦ ‖u(t)‖_{L^∞}` is continuous on
`[0, T]`. -/
theorem continuousOn_linfNorm [Nonempty V] {u : ℝ → V → ℝ} {T_end : ℝ}
    (hu : ContinuousInLInf u T_end) :
    ContinuousOn (fun t ↦ linfNorm (u t)) (Icc 0 T_end) := by
  have hz : ContinuousInLInf (fun _ _ ↦ (0 : ℝ)) T_end :=
    ⟨fun _ _ ↦ isLInfBounded_zero, fun _ _ ε hε ↦ ⟨1, one_pos, fun _ _ _ ↦ by
      rw [show (fun i : V ↦ (0 : ℝ) - 0) = (0 : V → ℝ) from funext fun _ ↦ sub_zero 0,
        linfNorm_zero]
      exact hε⟩⟩
  simpa only [sub_zero] using continuousOn_linfNorm_sub hu hz

/-- Uniform Lipschitz continuity in time with bounded initial data implies `ContinuousInLInf`. -/
theorem continuousInLInf_of_lipschitz [Nonempty V] {u : ℝ → V → ℝ} {T_end : ℝ} (hT : 0 ≤ T_end)
    (hu0 : IsLInfBounded (u 0))
    (hlip : ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |u s i - u t i| ≤ C * |s - t|) :
    ContinuousInLInf u T_end := by
  obtain ⟨C, hC, hbound⟩ := hlip
  refine ⟨fun t ht ↦ ?_, fun t ht ε hε ↦ ?_⟩
  · obtain ⟨M₀, hM₀⟩ := hu0
    refine isLInfBounded_of_forall_abs_le (C := M₀ + C * T_end) fun i ↦ ?_
    have h0 : |u 0 i| ≤ M₀ := hM₀ ⟨i, rfl⟩
    have ht0 : |u t i - u 0 i| ≤ C * |t - 0| := hbound t ht 0 ⟨le_rfl, hT⟩ i
    have htabs : |t - 0| ≤ T_end := by
      rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    calc
      |u t i| ≤ |u t i - u 0 i| + |u 0 i| := by
        simpa [add_comm] using abs_sub_le (u t i) (u 0 i) 0
      _ ≤ C * T_end + M₀ := add_le_add (ht0.trans (mul_le_mul_of_nonneg_left htabs hC)) h0
      _ = M₀ + C * T_end := add_comm _ _
  · refine ⟨ε / (C + 1), div_pos hε (by linarith), fun s hs hst ↦ ?_⟩
    have hle : linfNorm (fun i ↦ u s i - u t i) ≤ C * |s - t| :=
      linfNorm_le_of_forall_abs_le fun i ↦ hbound s hs t ht i
    have hlt : C * |s - t| ≤ C * (ε / (C + 1)) := by
      exact mul_le_mul_of_nonneg_left hst.le hC
    have hlt2 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact hle.trans_lt (hlt.trans_lt hlt2)

end SurfaceSetup

end Papers.arxiv_2610_25745
