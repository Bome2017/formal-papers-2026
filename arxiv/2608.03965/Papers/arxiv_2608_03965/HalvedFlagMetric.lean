module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.HalvedGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2608_03965.FlagRouting

/-!
# The Halved Flag Graph, Regularity, and Exact Diameter

This module formalizes the halved flag graph construction, its regularity and neighbor-count upper
bound, and its exact diameter from Section 3 ("The halved flag construction") of Wouter Cames van
Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`), in
standard Lean axioms:

1. **Halved flag graph and bipartite compatibility graph**: for any division ring $K$, natural
   number $k$, and $K$-vector space $V$, `SimpleGraph.halvedFlagGraph K k V` has vertex type
   `Module.EvenSubflag K (2 * k + 1) V` ($\mathcal{P}_{\mathrm{even}}(V)$) with distinct vertices
   adjacent when they admit a common compatible odd-rank subflag in
   `Module.OddSubflag K (2 * k + 1) V` ($\mathcal{P}_{\mathrm{odd}}(V)$). Alongside it,
   `SimpleGraph.subflagCompatibilityGraph K k V` is the bipartite compatibility graph on
   $\mathcal{P}_{\mathrm{even}}(V) \oplus \mathcal{P}_{\mathrm{odd}}(V)$, and
   `SimpleGraph.halvedFlagGraphIsoHalvedCompatibility` identifies `halvedFlagGraph K k V` with the
   halved graph of `subflagCompatibilityGraph K k V` on `Set.range Sum.inl`.
2. **Linear-equivalence automorphisms, regularity, and neighbor-count inequality**: $K$-linear
   equivalences induce graph isomorphisms (`SimpleGraph.halvedFlagGraphIsoOfLinearEquiv`),
   transitive $\mathrm{GL}_K(V)$-action yields vertex-transitivity
   (`SimpleGraph.exists_halvedFlagGraph_aut_apply_eq`), constant vertex degrees
   (`SimpleGraph.degree_halvedFlagGraph_eq`), regularity
   (`SimpleGraph.isRegularOfDegree_halvedFlagGraph`), and the fiber-surjection neighbor bound
   `SimpleGraph.natCard_neighborSet_halvedFlagGraph_le` ($|N(P)| \le M(M - 1)$ when every vertex
   has $M$ compatible odd subflags and each such odd subflag has $M$ compatible even subflags).
3. **Connectedness and exact diameter $k$**: odd-even alternating flag routing bounds every
   extended distance in `halvedFlagGraph K k V` by $k$ (`SimpleGraph.edist_halvedFlagGraph_le`),
   implying connectedness when $\dim_K V = 2k + 1$ (`SimpleGraph.connected_halvedFlagGraph`), while
   the basis jump-rank functional separating the standard and opposite complete flags establishes
   `SimpleGraph.ediam_halvedFlagGraph` and `SimpleGraph.diam_halvedFlagGraph`
   ($\mathrm{diam}(H) = k$ for $k \ge 1$).

## Main declarations

- **Halved flag graph and bipartite compatibility**:
  - `SimpleGraph.halvedFlagGraph`, `SimpleGraph.halvedFlagGraph_def`,
    `SimpleGraph.halvedFlagGraph_adj`.
  - `SimpleGraph.subflagCompatibilityGraph`, `SimpleGraph.subflagCompatibilityGraph_def`,
    `SimpleGraph.subflagCompatibilityGraph_adj_inl_inr`,
    `SimpleGraph.subflagCompatibilityGraph_adj_inr_inl`,
    `SimpleGraph.not_subflagCompatibilityGraph_adj_inl_inl`,
    `SimpleGraph.not_subflagCompatibilityGraph_adj_inr_inr`,
    `SimpleGraph.isBipartite_subflagCompatibilityGraph`.
  - `SimpleGraph.halvedFlagGraphIsoHalvedCompatibility`,
    `SimpleGraph.halvedFlagGraphIsoHalvedCompatibility_apply`,
    `SimpleGraph.halvedFlagGraphIsoHalvedCompatibility_symm_apply`.
- **Automorphisms, regularity, and degree bound**:
  - `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv`,
    `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv_apply`,
    `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv_symm`,
    `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv_refl`,
    `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv_trans`.
  - `SimpleGraph.exists_halvedFlagGraph_aut_apply_eq`,
    `SimpleGraph.degree_halvedFlagGraph_eq`,
    `SimpleGraph.isRegularOfDegree_halvedFlagGraph`,
    `SimpleGraph.natCard_neighborSet_halvedFlagGraph_le`.
- **Jump-rank invariant, connectedness, and exact diameter**:
  - `SimpleGraph.evenJumpRank`, `SimpleGraph.evenJumpRank_def`,
    `SimpleGraph.oddJumpRank`, `SimpleGraph.oddJumpRank_def`,
    `SimpleGraph.abs_evenJumpRank_sub_oddJumpRank_le_one`,
    `SimpleGraph.abs_evenJumpRank_sub_le_two_of_adj`,
    `SimpleGraph.abs_evenJumpRank_sub_le_two_mul_walk_length`,
    `SimpleGraph.evenJumpRank_ofBasis_eq_zero`,
    `SimpleGraph.evenJumpRank_ofBasis_revPerm_eq_two_mul`.
  - `SimpleGraph.edist_halvedFlagGraph_le`,
    `SimpleGraph.edist_halvedFlagGraph_ofBasis_revPerm`,
    `SimpleGraph.connected_halvedFlagGraph`,
    `SimpleGraph.ediam_halvedFlagGraph`,
    `SimpleGraph.diam_halvedFlagGraph`.

## Source correspondence

`degree_diameter_CamesvanBatenburg_Korsky_version4august2026.tex`
(`arXiv:2608.03965v1`, Section 3):
- Section 3, construction of $H_{k,q}$ and bipartite compatibility square (`lines 248–250`):
  `SimpleGraph.halvedFlagGraph`, `SimpleGraph.subflagCompatibilityGraph`,
  `SimpleGraph.isBipartite_subflagCompatibilityGraph`,
  `SimpleGraph.halvedFlagGraphIsoHalvedCompatibility`.
- Section 3, `\label{prop:H}` regularity and `\eqref{eq:H-degree}` (`lines 253–260`, `283–284`):
  `SimpleGraph.halvedFlagGraphIsoOfLinearEquiv`,
  `SimpleGraph.exists_halvedFlagGraph_aut_apply_eq`,
  `SimpleGraph.degree_halvedFlagGraph_eq`,
  `SimpleGraph.isRegularOfDegree_halvedFlagGraph`,
  `SimpleGraph.natCard_neighborSet_halvedFlagGraph_le`.
- Section 3, `\label{prop:H}` diameter `\eqref{eq:H-diameter}` (`lines 261–264`, `286–320`):
  `SimpleGraph.edist_halvedFlagGraph_le`,
  `SimpleGraph.evenJumpRank`, `SimpleGraph.oddJumpRank`,
  `SimpleGraph.abs_evenJumpRank_sub_oddJumpRank_le_one`,
  `SimpleGraph.abs_evenJumpRank_sub_le_two_mul_walk_length`,
  `SimpleGraph.edist_halvedFlagGraph_ofBasis_revPerm`,
  `SimpleGraph.connected_halvedFlagGraph`,
  `SimpleGraph.ediam_halvedFlagGraph`,
  `SimpleGraph.diam_halvedFlagGraph`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2608_03965

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Halved Flag Graph and Bipartite Compatibility Graph -/

section Construction

/-- The **halved flag graph** on even-rank partial subflags
$\mathcal{P}_{\mathrm{even}}(V) = \mathrm{EvenSubflag}\,K\,(2k + 1)\,V$: two distinct even-rank
partial subflags are adjacent if and only if they share a common compatible odd-rank partial
subflag in $\mathcal{P}_{\mathrm{odd}}(V) = \mathrm{OddSubflag}\,K\,(2k + 1)\,V$. -/
def halvedFlagGraph (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    SimpleGraph (Module.EvenSubflag K (2 * k + 1) V) where
  Adj P P' := P ≠ P' ∧
    ∃ Q : Module.OddSubflag K (2 * k + 1) V,
      Module.SubflagCompatible Q P ∧ Module.SubflagCompatible Q P'
  symm := ⟨fun _ _ ⟨hne, Q, hQP, hQP'⟩ ↦ ⟨hne.symm, Q, hQP', hQP⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.halvedFlagGraph` adjacency. -/
theorem halvedFlagGraph_def (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    (halvedFlagGraph K k V).Adj = fun P P' ↦ P ≠ P' ∧
      ∃ Q : Module.OddSubflag K (2 * k + 1) V,
        Module.SubflagCompatible Q P ∧ Module.SubflagCompatible Q P' :=
  rfl

@[simp, grind =]
theorem halvedFlagGraph_adj {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (P P' : Module.EvenSubflag K (2 * k + 1) V) :
    (halvedFlagGraph K k V).Adj P P' ↔
      P ≠ P' ∧ ∃ Q : Module.OddSubflag K (2 * k + 1) V,
        Module.SubflagCompatible Q P ∧ Module.SubflagCompatible Q P' :=
  Iff.rfl

/-- The **bipartite compatibility graph** between $\mathcal{P}_{\mathrm{even}}(V)$ and
$\mathcal{P}_{\mathrm{odd}}(V)$, joining `.inl P` and `.inr Q` whenever
`Module.SubflagCompatible Q P` holds, with no edges within either summand. -/
def subflagCompatibilityGraph (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    SimpleGraph
      (Module.EvenSubflag K (2 * k + 1) V ⊕ Module.OddSubflag K (2 * k + 1) V) where
  Adj
  | .inl P, .inr Q => Module.SubflagCompatible Q P
  | .inr Q, .inl P => Module.SubflagCompatible Q P
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False
  symm := ⟨by rintro (P | Q) (P' | Q') h <;> exact h⟩
  loopless := ⟨by rintro (P | Q) h <;> exact h⟩

/-- Adjacency characterization of `SimpleGraph.subflagCompatibilityGraph` across both summands. -/
theorem subflagCompatibilityGraph_def (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V]
    (u v : Module.EvenSubflag K (2 * k + 1) V ⊕ Module.OddSubflag K (2 * k + 1) V) :
    (subflagCompatibilityGraph K k V).Adj u v ↔
      match u, v with
      | .inl P, .inr Q => Module.SubflagCompatible Q P
      | .inr Q, .inl P => Module.SubflagCompatible Q P
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by
  cases u <;> cases v <;> rfl

@[simp, grind =]
theorem subflagCompatibilityGraph_adj_inl_inr {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V]
    (P : Module.EvenSubflag K (2 * k + 1) V) (Q : Module.OddSubflag K (2 * k + 1) V) :
    (subflagCompatibilityGraph K k V).Adj (.inl P) (.inr Q) ↔ Module.SubflagCompatible Q P :=
  Iff.rfl

@[simp, grind =]
theorem subflagCompatibilityGraph_adj_inr_inl {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V]
    (Q : Module.OddSubflag K (2 * k + 1) V) (P : Module.EvenSubflag K (2 * k + 1) V) :
    (subflagCompatibilityGraph K k V).Adj (.inr Q) (.inl P) ↔ Module.SubflagCompatible Q P :=
  Iff.rfl

@[simp, grind .]
theorem not_subflagCompatibilityGraph_adj_inl_inl {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (P P' : Module.EvenSubflag K (2 * k + 1) V) :
    ¬ (subflagCompatibilityGraph K k V).Adj (.inl P) (.inl P') :=
  id

@[simp, grind .]
theorem not_subflagCompatibilityGraph_adj_inr_inr {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (Q Q' : Module.OddSubflag K (2 * k + 1) V) :
    ¬ (subflagCompatibilityGraph K k V).Adj (.inr Q) (.inr Q') :=
  id

private lemma isBipartiteWith_subflagCompatibilityGraph (K : Type*) [DivisionRing K] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] :
    (subflagCompatibilityGraph K k V).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr <| by rintro _ ⟨P, rfl⟩ ⟨Q, hQ⟩; cases hQ
  mem_of_adj := by rintro (P | Q) (P' | Q') h <;> simp at h ⊢

/-- The compatibility graph `subflagCompatibilityGraph K k V` between even-rank and odd-rank
partial subflags is bipartite. -/
theorem isBipartite_subflagCompatibilityGraph (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    (subflagCompatibilityGraph K k V).IsBipartite :=
  (isBipartiteWith_subflagCompatibilityGraph K k V).isBipartite

/-- Canonical graph isomorphism identifying `halvedFlagGraph K k V` with the halved graph of
`subflagCompatibilityGraph K k V` on the even-subflag bipartition class `Set.range Sum.inl`. -/
noncomputable def halvedFlagGraphIsoHalvedCompatibility (K : Type*) [DivisionRing K] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] :
    halvedFlagGraph K k V ≃g
      (subflagCompatibilityGraph K k V).halvedGraph (Set.range Sum.inl) where
  toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
  map_rel_iff' {P P'} := by
    rw [halvedGraph_adj, edist_eq_two_iff, halvedFlagGraph_adj]
    simp only [Equiv.ofInjective_apply, ne_eq, Sum.inl.injEq,
      not_subflagCompatibilityGraph_adj_inl_inl, not_false_eq_true, true_and]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨w, hw1, hw2⟩
      cases w with
      | inl R => exact (not_subflagCompatibilityGraph_adj_inl_inl P R hw1).elim
      | inr Q => exact ⟨Q, hw1, hw2⟩
    · rintro ⟨Q, hQP, hQP'⟩
      exact ⟨.inr Q, hQP, hQP'⟩

@[simp]
theorem halvedFlagGraphIsoHalvedCompatibility_apply (K : Type*) [DivisionRing K] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] (P : Module.EvenSubflag K (2 * k + 1) V) :
    halvedFlagGraphIsoHalvedCompatibility K k V P = ⟨.inl P, P, rfl⟩ :=
  rfl

@[simp]
theorem halvedFlagGraphIsoHalvedCompatibility_symm_apply (K : Type*) [DivisionRing K] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V]
    (u : (Set.range (Sum.inl : Module.EvenSubflag K (2 * k + 1) V →
      Module.EvenSubflag K (2 * k + 1) V ⊕ Module.OddSubflag K (2 * k + 1) V)))
    (P : Module.EvenSubflag K (2 * k + 1) V) (hu : u.1 = .inl P) :
    (halvedFlagGraphIsoHalvedCompatibility K k V).symm u = P := by
  apply (halvedFlagGraphIsoHalvedCompatibility K k V).injective
  rw [RelIso.apply_symm_apply]
  exact Subtype.ext hu

end Construction

/-! ### 2. Automorphisms, Vertex-Transitivity, Regularity, and Neighbor-Count Bound -/

section RegularityAndDegree

/-- A $K$-linear equivalence `e : V ≃ₗ[K] W` induces a graph isomorphism between
`halvedFlagGraph K k V` and `halvedFlagGraph K k W` via `Module.EvenSubflag.mapEquiv e`. -/
def halvedFlagGraphIsoOfLinearEquiv {K : Type*} [DivisionRing K] (k : ℕ) {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    halvedFlagGraph K k V ≃g halvedFlagGraph K k W where
  toEquiv := Module.EvenSubflag.mapEquiv e
  map_rel_iff' {P P'} := by
    simp only [halvedFlagGraph_adj, ne_eq, (Module.EvenSubflag.mapEquiv e).injective.eq_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨Q', hQ'P, hQ'P'⟩
      refine ⟨Module.OddSubflag.mapEquiv e.symm Q', ?_, ?_⟩
      · have h := (Module.subflagCompatible_mapEquiv_iff e
          (Q := Module.OddSubflag.mapEquiv e.symm Q') (P := P)).mp
        rw [← Module.OddSubflag.mapEquiv_symm, Equiv.apply_symm_apply] at h
        exact h hQ'P
      · have h := (Module.subflagCompatible_mapEquiv_iff e
          (Q := Module.OddSubflag.mapEquiv e.symm Q') (P := P')).mp
        rw [← Module.OddSubflag.mapEquiv_symm, Equiv.apply_symm_apply] at h
        exact h hQ'P'
    · rintro ⟨Q, hQP, hQP'⟩
      exact ⟨Module.OddSubflag.mapEquiv e Q,
        (Module.subflagCompatible_mapEquiv_iff e).mpr hQP,
        (Module.subflagCompatible_mapEquiv_iff e).mpr hQP'⟩

@[simp]
theorem halvedFlagGraphIsoOfLinearEquiv_apply {K : Type*} [DivisionRing K] (k : ℕ) {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (P : Module.EvenSubflag K (2 * k + 1) V) :
    halvedFlagGraphIsoOfLinearEquiv k e P = Module.EvenSubflag.mapEquiv e P :=
  rfl

@[simp]
theorem halvedFlagGraphIsoOfLinearEquiv_symm {K : Type*} [DivisionRing K] (k : ℕ) {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (halvedFlagGraphIsoOfLinearEquiv k e).symm = halvedFlagGraphIsoOfLinearEquiv k e.symm :=
  rfl

@[simp]
theorem halvedFlagGraphIsoOfLinearEquiv_refl {K : Type*} [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    halvedFlagGraphIsoOfLinearEquiv k (LinearEquiv.refl K V) = Iso.refl := by
  ext P j x
  simp

@[simp]
theorem halvedFlagGraphIsoOfLinearEquiv_trans {K : Type*} [DivisionRing K] (k : ℕ)
    {V W U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    halvedFlagGraphIsoOfLinearEquiv k (e₁.trans e₂) =
      (halvedFlagGraphIsoOfLinearEquiv k e₁).trans (halvedFlagGraphIsoOfLinearEquiv k e₂) := by
  ext P j x
  simp

/-- Vertex-transitivity of `halvedFlagGraph K k V`: for any two vertices `P` and `P'`, there exists
a graph automorphism of `halvedFlagGraph K k V` carrying `P` to `P'`. -/
theorem exists_halvedFlagGraph_aut_apply_eq {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (P P' : Module.EvenSubflag K (2 * k + 1) V) :
    ∃ φ : halvedFlagGraph K k V ≃g halvedFlagGraph K k V, φ P = P' := by
  obtain ⟨e, he⟩ := Module.EvenSubflag.exists_linearEquiv_eq P P'
  exact ⟨halvedFlagGraphIsoOfLinearEquiv k e, he⟩

/-- In a locally finite halved flag graph `halvedFlagGraph K k V`, all vertices have the same
degree. -/
theorem degree_halvedFlagGraph_eq {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [(halvedFlagGraph K k V).LocallyFinite]
    (P P' : Module.EvenSubflag K (2 * k + 1) V) :
    (halvedFlagGraph K k V).degree P = (halvedFlagGraph K k V).degree P' := by
  obtain ⟨φ, rfl⟩ := exists_halvedFlagGraph_aut_apply_eq P P'
  exact (φ.degree_eq P).symm

/-- When `Module.EvenSubflag K (2 * k + 1) V` is finite, `halvedFlagGraph K k V` is regular of
degree `(halvedFlagGraph K k V).maxDegree`. -/
theorem isRegularOfDegree_halvedFlagGraph {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [Fintype (Module.EvenSubflag K (2 * k + 1) V)]
    [DecidableRel (halvedFlagGraph K k V).Adj] :
    (halvedFlagGraph K k V).IsRegularOfDegree (halvedFlagGraph K k V).maxDegree := by
  cases isEmpty_or_nonempty (Module.EvenSubflag K (2 * k + 1) V) with
  | inl _ => exact IsRegularOfDegree.of_isEmpty
  | inr _ =>
    obtain ⟨P₀, hP₀⟩ := (halvedFlagGraph K k V).exists_maximal_degree_vertex
    intro P
    rw [hP₀]
    exact degree_halvedFlagGraph_eq P P₀

/-- Fiber-surjection upper bound on the neighbor set of any vertex `P` in `halvedFlagGraph K k V`:
if `P` is compatible with `M` odd-rank partial subflags and each such odd-rank partial subflag is
compatible with `M` even-rank partial subflags, then `P` has at most `M * (M - 1)` neighbors in
`halvedFlagGraph K k V`. -/
theorem natCard_neighborSet_halvedFlagGraph_le {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [Finite (Module.OddSubflag K (2 * k + 1) V)]
    [Finite (Module.EvenSubflag K (2 * k + 1) V)]
    {P : Module.EvenSubflag K (2 * k + 1) V} {M : ℕ}
    (hOdd : Nat.card {Q : Module.OddSubflag K (2 * k + 1) V // Module.SubflagCompatible Q P} = M)
    (hEven : ∀ Q : Module.OddSubflag K (2 * k + 1) V, Module.SubflagCompatible Q P →
      Nat.card {P' : Module.EvenSubflag K (2 * k + 1) V // Module.SubflagCompatible Q P'} = M) :
    Nat.card ((halvedFlagGraph K k V).neighborSet P) ≤ M * (M - 1) := by
  classical
  let Base := {Q : Module.OddSubflag K (2 * k + 1) V // Module.SubflagCompatible Q P}
  let Fiber (q : Base) :=
    {P' : Module.EvenSubflag K (2 * k + 1) V // Module.SubflagCompatible q.1 P' ∧ P' ≠ P}
  let _ : Fintype Base := Fintype.ofFinite Base
  let f : Sigma Fiber → (halvedFlagGraph K k V).neighborSet P := fun x ↦
    ⟨x.2.1, x.2.2.2.symm, x.1.1, x.1.2, x.2.2.1⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨P', hne, Q, hQP, hQP'⟩
    exact ⟨⟨⟨Q, hQP⟩, ⟨P', hQP', hne.symm⟩⟩, rfl⟩
  have hcard_fiber : ∀ q : Base, Nat.card (Fiber q) = M - 1 := fun q ↦ by
    let Full := {P' : Module.EvenSubflag K (2 * k + 1) V // Module.SubflagCompatible q.1 P'}
    let _ : Fintype Full := Fintype.ofFinite Full
    let p₀ : Full := ⟨P, q.2⟩
    let eqv : Fiber q ≃ ↑(Finset.univ.erase p₀) :=
      { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ y.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
        invFun := fun z ↦ ⟨z.1.1, z.1.2,
          fun h ↦ (Finset.mem_erase.mp z.2).1 (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfull : Fintype.card Full = M := by
      rw [Fintype.card_eq_nat_card]
      exact hEven q.1 q.2
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hfull]
  calc Nat.card ((halvedFlagGraph K k V).neighborSet P)
    _ ≤ Nat.card (Sigma Fiber) := Nat.card_le_card_of_surjective f hf_surj
    _ = ∑ q : Base, Nat.card (Fiber q) := Nat.card_sigma
    _ = ∑ _q : Base, (M - 1) := Finset.sum_congr rfl fun q _ ↦ hcard_fiber q
    _ = M * (M - 1) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hOdd, smul_eq_mul]

end RegularityAndDegree

/-! ### 3. Exact Diameter of the Halved Flag Graph -/

section Diameter

/-- Upper bound on distances in `halvedFlagGraph K k V`: any two even-rank partial subflags lie at
extended distance at most `k`. -/
theorem edist_halvedFlagGraph_le {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (P P' : Module.EvenSubflag K (2 * k + 1) V) :
    (halvedFlagGraph K k V).edist P P' ≤ k := by
  obtain ⟨F, hFP⟩ := P.2
  obtain ⟨F', hFP'⟩ := P'.2
  obtain ⟨G, hG0, hGlast, hOdd, hEven⟩ :=
    Module.CompleteFlag.exists_alternating_subflag_route F F'
  let Pseq : Fin (k + 1) → Module.EvenSubflag K (2 * k + 1) V :=
    fun j ↦ ⟨Module.CompleteFlag.evenSubflag (G ⟨2 * j.val + 1, by omega⟩),
      ⟨G ⟨2 * j.val + 1, by omega⟩, rfl⟩⟩
  have hP0 : Pseq 0 = P := Subtype.ext (by
    have h0 : Module.CompleteFlag.evenSubflag (G 0) =
        Module.CompleteFlag.evenSubflag (G ⟨1, by omega⟩) :=
      hOdd ⟨0, by omega⟩ ⟨0, rfl⟩
    change Module.CompleteFlag.evenSubflag (G ⟨1, by omega⟩) = P.1
    rw [← h0, hG0, hFP])
  have hPk : Pseq (Fin.last k) = P' := Subtype.ext (by
    have hidx : (⟨2 * (Fin.last k).val + 1, by simp⟩ : Fin (2 * k + 1 + 1)) =
        Fin.last (2 * k + 1) := by
      ext; simp
    change Module.CompleteFlag.evenSubflag (G ⟨2 * (Fin.last k).val + 1, _⟩) = P'.1
    rw [hidx, hGlast, hFP'])
  have hstep : ∀ j : Fin k,
      (halvedFlagGraph K k V).edist (Pseq j.castSucc) (Pseq j.succ) ≤ 1 := fun j ↦ by
    let sEven : Fin (2 * k + 1) := ⟨2 * j.val + 1, by omega⟩
    let sOdd : Fin (2 * k + 1) := ⟨2 * j.val + 2, by omega⟩
    have hsEven : Even (sEven.val + 1) := ⟨j.val + 1, by dsimp [sEven]; omega⟩
    have hsOdd : Odd (sOdd.val + 1) := ⟨j.val + 1, by dsimp [sOdd]; omega⟩
    have hodd_eq := hEven sEven hsEven
    have hev_eq := hOdd sOdd hsOdd
    have hcast_eq : sEven.succ = sOdd.castSucc := by ext; simp [sEven, sOdd]
    let Gmid := G sEven.castSucc
    let Gnext := G sEven.succ
    let Qj : Module.OddSubflag K (2 * k + 1) V := ⟨Module.CompleteFlag.oddSubflag Gmid, ⟨Gmid, rfl⟩⟩
    have hP_prev : Pseq j.castSucc = ⟨Module.CompleteFlag.evenSubflag Gmid, ⟨Gmid, rfl⟩⟩ := rfl
    have hP_next : Pseq j.succ = ⟨Module.CompleteFlag.evenSubflag Gnext, ⟨Gnext, rfl⟩⟩ := by
      apply Subtype.ext
      have hidx : (⟨2 * j.succ.val + 1, by omega⟩ : Fin (2 * k + 1 + 1)) = sOdd.succ := by
        ext; simp [sOdd]; omega
      change Module.CompleteFlag.evenSubflag (G ⟨2 * j.succ.val + 1, _⟩) =
        Module.CompleteFlag.evenSubflag Gnext
      rw [hidx, ← hev_eq, ← hcast_eq]
    have hQP_prev : Module.SubflagCompatible Qj (Pseq j.castSucc) := by
      rw [hP_prev]
      exact Module.CompleteFlag.subflagCompatible Gmid
    have hQP_next : Module.SubflagCompatible Qj (Pseq j.succ) := by
      have hQj_next : Qj = ⟨Module.CompleteFlag.oddSubflag Gnext, ⟨Gnext, rfl⟩⟩ :=
        Subtype.ext hodd_eq
      rw [hQj_next, hP_next]
      exact Module.CompleteFlag.subflagCompatible Gnext
    rw [edist_le_one_iff_adj_or_eq]
    by_cases hne : Pseq j.castSucc = Pseq j.succ
    · exact Or.inr hne
    · exact Or.inl ⟨hne, Qj, hQP_prev, hQP_next⟩
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      (halvedFlagGraph K k V).edist (Pseq 0) (Pseq ⟨m, Nat.lt_succ_of_le hm⟩) ≤ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < k := hm
      let jm : Fin k := ⟨m, hm'⟩
      have hcast : jm.castSucc = ⟨m, Nat.lt_succ_of_le hm'.le⟩ := rfl
      have hsucc : jm.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      calc (halvedFlagGraph K k V).edist (Pseq 0) (Pseq ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        _ ≤ (halvedFlagGraph K k V).edist (Pseq 0) (Pseq jm.castSucc) +
              (halvedFlagGraph K k V).edist (Pseq jm.castSucc) (Pseq jm.succ) := by
            rw [← hsucc]
            exact (halvedFlagGraph K k V).edist_triangle
        _ ≤ (m : ℕ∞) + 1 := add_le_add (hcast ▸ ih hm'.le) (hstep jm)
        _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [← hP0, ← hPk]
  exact hprefix k le_rfl

/-- Given a basis `b` of a `(2 * k + 1)`-dimensional $K$-vector space `V` and an even-rank partial
subflag `P`, `evenJumpRank b P` is the largest recorded even rank `2 * (j + 1)` (`j : Fin k`) whose
subspace omits `b 0`, or `0` if `b 0` belongs to all recorded even-rank subspaces of `P`. -/
noncomputable def evenJumpRank {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    (P : Module.EvenSubflag K (2 * k + 1) V) : ℕ := by
  classical
  exact (insert 0 ((Finset.univ.filter fun j : Fin k ↦
    b 0 ∉ P.1.subspace ⟨j.val, by omega⟩).image fun j : Fin k ↦ 2 * (j.val + 1))).max'
    (Finset.insert_nonempty 0 _)

/-- Definitional unfolding of `SimpleGraph.evenJumpRank`. -/
theorem evenJumpRank_def {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    (P : Module.EvenSubflag K (2 * k + 1) V) :
    evenJumpRank b P = by
      classical
      exact (insert 0 ((Finset.univ.filter fun j : Fin k ↦
        b 0 ∉ P.1.subspace ⟨j.val, by omega⟩).image fun j : Fin k ↦ 2 * (j.val + 1))).max'
        (Finset.insert_nonempty 0 _) :=
  rfl

/-- Given a basis `b` of a `(2 * k + 1)`-dimensional $K$-vector space `V` and an odd-rank partial
subflag `Q`, `oddJumpRank b Q` is the largest recorded odd rank `2 * j + 1` (`j : Fin k`) whose
subspace omits `b 0`, or `0` if `b 0` belongs to all recorded odd-rank subspaces of `Q`. -/
noncomputable def oddJumpRank {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    (Q : Module.OddSubflag K (2 * k + 1) V) : ℕ := by
  classical
  exact (insert 0 ((Finset.univ.filter fun j : Fin k ↦
    b 0 ∉ Q.1.subspace ⟨j.val, by omega⟩).image fun j : Fin k ↦ 2 * j.val + 1)).max'
    (Finset.insert_nonempty 0 _)

/-- Definitional unfolding of `SimpleGraph.oddJumpRank`. -/
theorem oddJumpRank_def {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    (Q : Module.OddSubflag K (2 * k + 1) V) :
    oddJumpRank b Q = by
      classical
      exact (insert 0 ((Finset.univ.filter fun j : Fin k ↦
        b 0 ∉ Q.1.subspace ⟨j.val, by omega⟩).image fun j : Fin k ↦ 2 * j.val + 1)).max'
        (Finset.insert_nonempty 0 _) :=
  rfl

private lemma evenJumpRank_eq_of_completeFlag {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    {P : Module.EvenSubflag K (2 * k + 1) V} {F : Module.CompleteFlag K (2 * k + 1) V}
    (hFP : Module.CompleteFlag.evenSubflag F = P.1) {r : Fin (2 * k + 1 + 1)}
    (hr_mem : b 0 ∈ F.subspace r) (hr_not : ∀ i : Fin (2 * k + 1 + 1), i < r → b 0 ∉ F.subspace i) :
    evenJumpRank b P = 2 * ((r.val - 1) / 2) := by
  classical
  rw [evenJumpRank_def]
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.zero_le _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
      have hj_not : b 0 ∉ P.1.subspace ⟨j.val, by omega⟩ := (Finset.mem_filter.mp hj).2
      rw [← hFP, Module.CompleteFlag.evenSubflag_subspace] at hj_not
      have hlt : Module.evenRankIndex (2 * k + 1) ⟨j.val, by omega⟩ < r := by
        by_contra hge
        exact hj_not (F.mono (not_lt.mp hge) hr_mem)
      rw [Fin.lt_def, Module.val_evenRankIndex] at hlt
      dsimp only at hlt
      omega
  · rcases Nat.eq_zero_or_pos ((r.val - 1) / 2) with h0 | hpos
    · rw [h0, mul_zero]
      exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)
    · have hr_le : r.val ≤ 2 * k + 1 := Nat.le_of_lt_succ r.isLt
      let j : Fin k := ⟨(r.val - 1) / 2 - 1, by omega⟩
      have hj_val : 2 * (j.val + 1) = 2 * ((r.val - 1) / 2) := by dsimp [j]; omega
      rw [← hj_val]
      refine Finset.le_max' _ (2 * (j.val + 1))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [← hFP, Module.CompleteFlag.evenSubflag_subspace]
      refine hr_not _ ?_
      rw [Fin.lt_def, Module.val_evenRankIndex]
      dsimp [j]
      omega

private lemma oddJumpRank_eq_of_completeFlag {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    {Q : Module.OddSubflag K (2 * k + 1) V} {F : Module.CompleteFlag K (2 * k + 1) V}
    (hFQ : Module.CompleteFlag.oddSubflag F = Q.1) {r : Fin (2 * k + 1 + 1)}
    (hr_mem : b 0 ∈ F.subspace r) (hr_not : ∀ i : Fin (2 * k + 1 + 1), i < r → b 0 ∉ F.subspace i) :
    oddJumpRank b Q = if r.val ≤ 1 then 0 else 2 * (r.val / 2) - 1 := by
  classical
  rw [oddJumpRank_def]
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.zero_le _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
      have hj_not : b 0 ∉ Q.1.subspace ⟨j.val, by omega⟩ := (Finset.mem_filter.mp hj).2
      rw [← hFQ, Module.CompleteFlag.oddSubflag_subspace] at hj_not
      have hlt : Module.oddRankIndex (2 * k + 1) ⟨j.val, by omega⟩ < r := by
        by_contra hge
        exact hj_not (F.mono (not_lt.mp hge) hr_mem)
      rw [Fin.lt_def, Module.val_oddRankIndex] at hlt
      dsimp only at hlt
      split_ifs <;> omega
  · split_ifs with hr1
    · exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)
    · have hr_le : r.val ≤ 2 * k + 1 := Nat.le_of_lt_succ r.isLt
      let j : Fin k := ⟨r.val / 2 - 1, by omega⟩
      have hj_val : 2 * j.val + 1 = 2 * (r.val / 2) - 1 := by dsimp [j]; omega
      rw [← hj_val]
      refine Finset.le_max' _ (2 * j.val + 1)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [← hFQ, Module.CompleteFlag.oddSubflag_subspace]
      refine hr_not _ ?_
      rw [Fin.lt_def, Module.val_oddRankIndex]
      dsimp [j]
      omega

/-- If an odd-rank partial subflag `Q` and an even-rank partial subflag `P` are compatible, their
jump ranks with respect to any basis `b` differ by at most `1`. -/
theorem abs_evenJumpRank_sub_oddJumpRank_le_one {K : Type*} [DivisionRing K] {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    {Q : Module.OddSubflag K (2 * k + 1) V} {P : Module.EvenSubflag K (2 * k + 1) V}
    (hQP : Module.SubflagCompatible Q P) :
    |(evenJumpRank b P : ℤ) - (oddJumpRank b Q : ℤ)| ≤ 1 := by
  classical
  obtain ⟨F, hFQ, hFP⟩ := Module.subflagCompatible_iff_exists_completeFlag.mp hQP
  have hb0_ne : b 0 ≠ 0 := b.ne_zero 0
  have hex : ∃ n : ℕ, ∃ hn : n < 2 * k + 1 + 1, b 0 ∈ F.subspace ⟨n, hn⟩ :=
    ⟨2 * k + 1, Nat.lt_succ_self _, by
      change b 0 ∈ F.subspace (Fin.last (2 * k + 1))
      rw [F.subspace_last]
      trivial⟩
  let rNat : ℕ := Nat.find hex
  have hr_lt : rNat < 2 * k + 1 + 1 := (Nat.find_spec hex).1
  let r : Fin (2 * k + 1 + 1) := ⟨rNat, hr_lt⟩
  have hr_mem : b 0 ∈ F.subspace r := (Nat.find_spec hex).2
  have hr_not : ∀ i : Fin (2 * k + 1 + 1), i < r → b 0 ∉ F.subspace i := fun i hir hm ↦
    Nat.find_min hex hir ⟨i.isLt, hm⟩
  have hr_pos : 1 ≤ r.val := by
    by_contra hr0
    have hr_val0 : rNat = 0 := by change ¬ 1 ≤ rNat at hr0; omega
    have hr_eq : r = 0 := Fin.ext hr_val0
    rw [hr_eq, F.subspace_zero, Submodule.mem_bot] at hr_mem
    exact hb0_ne hr_mem
  rw [evenJumpRank_eq_of_completeFlag b hFP hr_mem hr_not,
    oddJumpRank_eq_of_completeFlag b hFQ hr_mem hr_not]
  split_ifs with hr1
  · have hr_val : r.val = 1 := by omega
    simp [hr_val]
  · rw [abs_le]
    omega

/-- Adjacent vertices in `halvedFlagGraph K k V` have `evenJumpRank` values differing by at most
`2`. -/
theorem abs_evenJumpRank_sub_le_two_of_adj {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    {P P' : Module.EvenSubflag K (2 * k + 1) V}
    (hadj : (halvedFlagGraph K k V).Adj P P') :
    |(evenJumpRank b P : ℤ) - (evenJumpRank b P' : ℤ)| ≤ 2 := by
  obtain ⟨_, Q, hQP, hQP'⟩ := hadj
  have h1 := abs_evenJumpRank_sub_oddJumpRank_le_one b hQP
  have h2 := abs_evenJumpRank_sub_oddJumpRank_le_one b hQP'
  rw [abs_le] at h1 h2 ⊢
  omega

/-- Along any walk `w` in `halvedFlagGraph K k V` from `P` to `P'`, the jump-rank difference
`|(evenJumpRank b P : ℤ) - (evenJumpRank b P' : ℤ)|` is at most `2 * w.length`. -/
theorem abs_evenJumpRank_sub_le_two_mul_walk_length {K : Type*} [DivisionRing K] {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V)
    {P P' : Module.EvenSubflag K (2 * k + 1) V}
    (w : (halvedFlagGraph K k V).Walk P P') :
    |(evenJumpRank b P : ℤ) - (evenJumpRank b P' : ℤ)| ≤ 2 * (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hstep := abs_evenJumpRank_sub_le_two_of_adj b hxy
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at hstep ih ⊢
    omega

/-- The even-rank partial subflag of the standard complete flag `Module.CompleteFlag.ofBasis b` has
`evenJumpRank` equal to `0`. -/
theorem evenJumpRank_ofBasis_eq_zero {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V) :
    evenJumpRank b ⟨Module.CompleteFlag.evenSubflag (Module.CompleteFlag.ofBasis b),
      ⟨Module.CompleteFlag.ofBasis b, rfl⟩⟩ = 0 := by
  have hmem : b 0 ∈ (Module.CompleteFlag.ofBasis b).subspace 1 := by
    rw [Module.CompleteFlag.ofBasis_subspace]
    exact b.self_mem_flag (by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one]
      exact Nat.zero_lt_one)
  have hnot : ∀ i : Fin (2 * k + 1 + 1), i < 1 →
      b 0 ∉ (Module.CompleteFlag.ofBasis b).subspace i := by
    intro i hi
    have hi0 : i = 0 := Fin.ext (by
      rw [Fin.lt_def, Fin.val_one] at hi
      rw [Fin.val_zero]
      omega)
    rw [hi0, (Module.CompleteFlag.ofBasis b).subspace_zero, Submodule.mem_bot]
    exact b.ne_zero 0
  simpa using evenJumpRank_eq_of_completeFlag b rfl hmem hnot

/-- The even-rank partial subflag of the opposite complete flag
`Module.CompleteFlag.ofBasis (b.reindex Fin.revPerm)` has `evenJumpRank` equal to `2 * k`. -/
theorem evenJumpRank_ofBasis_revPerm_eq_two_mul {K : Type*} [DivisionRing K] {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V) :
    evenJumpRank b ⟨Module.CompleteFlag.evenSubflag
        (Module.CompleteFlag.ofBasis (b.reindex Fin.revPerm)),
      ⟨Module.CompleteFlag.ofBasis (b.reindex Fin.revPerm), rfl⟩⟩ = 2 * k := by
  let b' := b.reindex Fin.revPerm
  let C := Module.CompleteFlag.ofBasis b'
  have hb0 : b 0 = b' (Fin.last (2 * k)) := by
    simp only [b', Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_last]
  have hmem : b 0 ∈ C.subspace (Fin.last (2 * k + 1)) := by
    rw [C.subspace_last]
    trivial
  have hnot : ∀ i : Fin (2 * k + 1 + 1), i < Fin.last (2 * k + 1) → b 0 ∉ C.subspace i := by
    intro i hi
    rw [hb0, Module.CompleteFlag.ofBasis_subspace, b'.self_mem_flag_iff]
    rw [Fin.lt_def, Fin.val_last] at hi
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    omega
  have heq := evenJumpRank_eq_of_completeFlag b
    (P := ⟨Module.CompleteFlag.evenSubflag C, ⟨C, rfl⟩⟩) rfl hmem hnot
  rw [Fin.val_last] at heq
  simpa using heq

/-- Extended shortest-path distance in `halvedFlagGraph K k V` between the even-rank partial
subflags of the standard and opposite complete flags of a basis `b` equals `k`. -/
theorem edist_halvedFlagGraph_ofBasis_revPerm {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin (2 * k + 1)) K V) :
    (halvedFlagGraph K k V).edist
      ⟨Module.CompleteFlag.evenSubflag (Module.CompleteFlag.ofBasis b),
        ⟨Module.CompleteFlag.ofBasis b, rfl⟩⟩
      ⟨Module.CompleteFlag.evenSubflag (Module.CompleteFlag.ofBasis (b.reindex Fin.revPerm)),
        ⟨Module.CompleteFlag.ofBasis (b.reindex Fin.revPerm), rfl⟩⟩ = k := by
  refine le_antisymm (edist_halvedFlagGraph_le _ _) (le_iInf fun w ↦ Nat.cast_le.mpr ?_)
  have hw := abs_evenJumpRank_sub_le_two_mul_walk_length b w
  rw [evenJumpRank_ofBasis_eq_zero b, evenJumpRank_ofBasis_revPerm_eq_two_mul b] at hw
  rw [abs_le] at hw
  omega

/-- When $V$ is finite-dimensional over $K$ of dimension `2 * k + 1`, the halved flag graph
`halvedFlagGraph K k V` is connected. -/
theorem connected_halvedFlagGraph {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Module.finrank K V = 2 * k + 1) :
    (halvedFlagGraph K k V).Connected := by
  let b := Module.finBasisOfFinrankEq K V hV
  let F := Module.CompleteFlag.ofBasis b
  have : Nonempty (Module.EvenSubflag K (2 * k + 1) V) :=
    ⟨⟨Module.CompleteFlag.evenSubflag F, ⟨F, rfl⟩⟩⟩
  refine (halvedFlagGraph K k V).connected_of_ediam_ne_top ?_
  have hle : (halvedFlagGraph K k V).ediam ≤ k :=
    ediam_le_of_edist_le fun P P' ↦ edist_halvedFlagGraph_le P P'
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle

/-- Exact extended diameter of the halved flag graph: for `k ≥ 1` and a `(2 * k + 1)`-dimensional
vector space `V` over a division ring `K`, `(halvedFlagGraph K k V).ediam = k`. -/
theorem ediam_halvedFlagGraph {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hk : 1 ≤ k)
    (hV : Module.finrank K V = 2 * k + 1) :
    (halvedFlagGraph K k V).ediam = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  refine le_antisymm (ediam_le_of_edist_le fun P P' ↦ edist_halvedFlagGraph_le P P') ?_
  let b := Module.finBasisOfFinrankEq K V hV
  rw [← edist_halvedFlagGraph_ofBasis_revPerm b]
  exact edist_le_ediam

/-- Exact diameter of the halved flag graph: for `k ≥ 1` and a `(2 * k + 1)`-dimensional vector
space `V` over a division ring `K`, `(halvedFlagGraph K k V).diam = k`. -/
theorem diam_halvedFlagGraph {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hk : 1 ≤ k)
    (hV : Module.finrank K V = 2 * k + 1) :
    (halvedFlagGraph K k V).diam = k := by
  rw [SimpleGraph.diam, ediam_halvedFlagGraph hk hV, ENat.toNat_natCast]

end Diameter

end SimpleGraph

end Papers.arxiv_2608_03965
