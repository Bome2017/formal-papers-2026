module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.DirectedClique.Conjectures
public import PaperLib.Combinatorics.Digraph.Tournament

import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Sigma
import Mathlib.Tactic

/-!
# Introduction: Directed Clique Number, Dichromatic Number, and Complexity Landscape

This module formalizes Section 1 ("Introduction") of Grzegorz Gutowski and Mikołaj Rams,
*"A Note on the Complexity of Directed Clique"* (`arXiv:2602.11773v1`), under standard Lean axioms,
with open conjectures passed explicitly as canonical `Prop` hypotheses from
`PaperLib.Computability.Complexity.DirectedClique.Conjectures`:

1. **Transitive tournament $TT_n$ and uniqueness up to isomorphism**:
   defines `transitiveTournament n` on `Fin n`, proves it is an acyclic tournament, proves any two
   acyclic finite tournaments of equal vertex cardinality are isomorphic as digraphs
   (`transitive_tournament_unique_iso`, `isAcyclic_tournament_iso_transitiveTournament`), and
   evaluates `(transitiveTournament n).directedCliqueNum = 1` for `1 ≤ n`
   (`directedCliqueNum_transitiveTournament`).
2. **Complete directed graph $Q_n$**:
   defines `completeDigraph n` on `Fin n` with all `n * (n - 1)` off-diagonal arcs
   (`card_arcs_completeDigraph`, `arcCount_completeDigraph`) and proves
   `(completeDigraph n).directedCliqueNum = n` (`directedCliqueNum_completeDigraph`) and
   `(completeDigraph n).chromaticNumber = n` (`chromaticNumber_completeDigraph`).
3. **Boundary regimes and polynomial-time decidability at $t = 1$**:
   characterizes `G.directedCliqueNum = 0 ↔ IsEmpty V` (`directedCliqueNum_eq_zero_iff_isEmpty`)
   and `G.directedCliqueNum = 1 ↔ G.IsAcyclic` on nonempty finite loopless digraphs
   (`directedCliqueNum_eq_one_iff_isAcyclic`), and establishes polynomial-time decidability of
   `1-DirectedClique` and `1-TournamentClique` (`one_directedClique_inP`,
   `one_tournamentClique_inP`).
4. **Neumann-Lara dichromatic number via backedge graphs**:
   proves that on any loopless digraph, `k`-acyclic colorability is equivalent to `k`-colorability
   of `G.backedgeGraph l` for some linear ordering `l`
   (`acyclicColorable_iff_exists_linearOrder_colorable_backedgeGraph`), deduces that on finite
   loopless digraphs `G.chromaticNumber` equals the minimum chromatic number of `G.backedgeGraph l`
   over all linear orders `l` (`chromaticNumber_eq_iInf_backedgeGraph`,
   `chromaticNumber_eq_iInf_backedgeGraph_toNat`,
   `exists_linearOrder_backedgeGraph_chromaticNumber_eq`), and bounds
   `G.directedCliqueNum ≤ G.chromaticNumber` (`directedCliqueNum_le_chromaticNumber`).
5. **$\Sigma_2^{\mathrm{P}}$ quantifier characterization and membership**:
   proves the $\exists \ll \forall A$ $(t + 1)$-clique-free characterization of `DirectedClique`
   (`directedCliqueNum_le_iff_exists_linearOrder_forall_not_clique`,
   `mem_directedClique_iff_exists_linearOrder_forall_not_clique`) and unconditional
   $\Sigma_2^{\mathrm{P}}$ membership of `DirectedClique` and `TournamentClique`
   (`directedClique_inSigma2P`, `tournamentClique_inSigma2P`).
6. **Consequences of the tournament conjectures and boundary witnesses**:
   analyzes the complexity consequences of `TournamentCliqueSigma2PCompleteConjecture` (polynomial
   hierarchy collapses for `P`, `NP`, and `co-NP`, plus hardness transfer to `DirectedClique`),
   connects `ExplicitTournamentPolyDirectedCliqueConjecture` to polynomial directed-clique growth
   while showing `transitiveTournament n` fails the $\Omega(n^{1/100})$ lower bound, and packages
   concrete finite witnesses (`introduction_witnesses`).

## Main declarations

- `Papers.arxiv_2602_11773.transitiveTournament`
- `Papers.arxiv_2602_11773.transitive_tournament_unique_iso`
- `Papers.arxiv_2602_11773.isAcyclic_tournament_iso_transitiveTournament`
- `Papers.arxiv_2602_11773.directedCliqueNum_transitiveTournament`
- `Papers.arxiv_2602_11773.completeDigraph`
- `Papers.arxiv_2602_11773.card_arcs_completeDigraph`
- `Papers.arxiv_2602_11773.directedCliqueNum_completeDigraph`
- `Papers.arxiv_2602_11773.directedCliqueNum_eq_zero_iff_isEmpty`
- `Papers.arxiv_2602_11773.directedCliqueNum_eq_one_iff_isAcyclic`
- `Papers.arxiv_2602_11773.one_directedClique_inP`
- `Papers.arxiv_2602_11773.one_tournamentClique_inP`
- `Papers.arxiv_2602_11773.chromaticNumber_eq_iInf_backedgeGraph`
- `Papers.arxiv_2602_11773.chromaticNumber_eq_iInf_backedgeGraph_toNat`
- `Papers.arxiv_2602_11773.exists_linearOrder_backedgeGraph_chromaticNumber_eq`
- `Papers.arxiv_2602_11773.directedCliqueNum_le_chromaticNumber`
- `Papers.arxiv_2602_11773.mem_directedClique_iff_exists_linearOrder_forall_not_clique`
- `Papers.arxiv_2602_11773.directedClique_inSigma2P`
- `Papers.arxiv_2602_11773.tournamentClique_inSigma2P`
- `Papers.arxiv_2602_11773.conjecture_main_consequences`
- `Papers.arxiv_2602_11773.conjecture_lower_bound_consequences`
- `Papers.arxiv_2602_11773.transitiveTournament_not_poly_lowerBound`
- `Papers.arxiv_2602_11773.introduction_witnesses`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 1,
  lines 133–228):
  - Transitive tournament $TT_n$, uniqueness up to isomorphism, and $\overrightarrow{\omega}(TT_n)
    = 1$ (L146–147, L214): `transitiveTournament`, `transitiveTournament_isTournament`,
    `transitiveTournament_isAcyclic`, `transitive_tournament_unique_iso`,
    `isAcyclic_tournament_iso_transitiveTournament`, `directedCliqueNum_transitiveTournament`.
  - Complete directed graph $Q_n$, $n(n - 1)$ arcs, and $\overrightarrow{\omega}(Q_n) = n$
    (L149, L222): `completeDigraph`, `card_arcs_completeDigraph`, `arcCount_completeDigraph`,
    `directedCliqueNum_completeDigraph`, `chromaticNumber_completeDigraph`.
  - Boundary characterizations $\overrightarrow{\omega}(G) = 0$, $\overrightarrow{\omega}(G) = 1$,
    and $t = 1$ polynomial-time algorithms (L173–174): `directedCliqueNum_eq_zero_iff_isEmpty`,
    `directedCliqueNum_eq_one_iff_isAcyclic`, `one_directedClique_inP`, `one_tournamentClique_inP`.
  - Dichromatic number as minimum backedge chromatic number and relation to directed clique number
    (L180–182): `acyclicColorable_iff_exists_linearOrder_colorable_backedgeGraph`,
    `chromaticNumber_eq_iInf_backedgeGraph`, `chromaticNumber_eq_iInf_backedgeGraph_toNat`,
    `exists_linearOrder_backedgeGraph_chromaticNumber_eq`, `directedCliqueNum_le_chromaticNumber`.
  - Quantifier formulation of `DirectedClique` and $\Sigma_2^{\mathrm{P}}$ membership (L187–191):
    `directedCliqueNum_le_iff_exists_linearOrder_forall_not_clique`,
    `mem_directedClique_iff_exists_linearOrder_forall_not_clique`, `directedClique_inSigma2P`,
    `tournamentClique_inSigma2P`.
  - `\label{con:main}` (Conjecture 1, L203–205) and Nguyen–Scott–Seymour / Aubian complexity
    transfers (L166–176, L184–186): `twoTournamentClique_npComplete_imp_twoDirectedClique`,
    `tournamentClique_inCoNP_iff_sigma2P_subset_coNP_of_conjecture_main`,
    `conjecture_main_consequences`.
  - `\label{con:lower_bound}` (Conjecture 2, L216–218) and failure of $TT_n$ to achieve
    $\Omega(n^{1/100})$ (L210–218): `conjecture_lower_bound_consequences`,
    `computableInPolyTime_transitiveTournamentFin`, `transitiveTournament_not_poly_lowerBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11773

/-! ### 1. Transitive tournament $TT_n$ and uniqueness up to digraph isomorphism -/

/-- The canonical transitive tournament on `Fin n`, with an arc `(u, v)` whenever `u < v`. -/
def transitiveTournament (n : ℕ) : Digraph (Fin n) :=
  Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))

/-- Definitional unfolding of `transitiveTournament`. -/
lemma transitiveTournament_def (n : ℕ) :
    transitiveTournament n = Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n)) := by
  rfl

/-- Adjacency in `transitiveTournament n` holds if and only if `u < v` in `Fin n`. -/
@[simp] theorem transitiveTournament_adj (n : ℕ) (u v : Fin n) :
    (transitiveTournament n).Adj u v ↔ u < v :=
  Digraph.ofLinearOrder_adj (inferInstance : LinearOrder (Fin n)) u v

/-- For every `n : ℕ`, `transitiveTournament n` is a tournament. -/
theorem transitiveTournament_isTournament (n : ℕ) :
    (transitiveTournament n).IsTournament :=
  Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin n))

/-- For every `n : ℕ`, the adjacency relation of `transitiveTournament n` is transitive. -/
theorem transitiveTournament_isTrans (n : ℕ) :
    IsTrans (Fin n) (transitiveTournament n).Adj :=
  Digraph.isTrans_ofLinearOrder (inferInstance : LinearOrder (Fin n))

/-- For every `n : ℕ`, `transitiveTournament n` is acyclic (contains no directed cycle). -/
theorem transitiveTournament_isAcyclic (n : ℕ) :
    (transitiveTournament n).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_quiverIsAcyclic,
    ← (transitiveTournament_isTournament n).isTrans_iff_quiverIsAcyclic]
  exact transitiveTournament_isTrans n

private noncomputable def isoTransitiveTournamentCard {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hA : T.IsAcyclic) :
    T.Iso (transitiveTournament (Fintype.card V)) := by
  have hex := Digraph.isAcyclic_iff_exists_equiv_fin.mp hA
  let σ : V ≃ Fin (Fintype.card V) := hex.choose
  have hσ : ∀ ⦃u v : V⦄, T.Adj u v → σ u < σ v := hex.choose_spec
  refine ⟨σ, ?_⟩
  intro u v
  rw [transitiveTournament_adj]
  refine ⟨fun hlt ↦ ?_, fun h ↦ hσ h⟩
  have hne : u ≠ v := fun heq ↦ lt_irrefl (σ u) (heq ▸ hlt)
  rcases hT.adj_or_adj hne with huv | hvu
  · exact huv
  · exact (lt_asymm hlt (hσ hvu)).elim

private def transitiveTournamentCongr {m n : ℕ} (h : m = n) :
    (transitiveTournament m).Iso (transitiveTournament n) where
  toEquiv := finCongr h
  map_rel_iff' := by
    intro u v
    subst h
    rfl

/-- Every finite acyclic tournament on `n` vertices is isomorphic to `transitiveTournament n`. -/
theorem isAcyclic_tournament_iso_transitiveTournament {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hA : T.IsAcyclic) {n : ℕ}
    (hcard : Fintype.card V = n) :
    Nonempty (T.Iso (transitiveTournament n)) :=
  ⟨(isoTransitiveTournamentCard hT hA).trans (transitiveTournamentCongr hcard)⟩

/-- Any two finite acyclic tournaments with the same number of vertices are isomorphic as
digraphs. -/
theorem transitive_tournament_unique_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : Digraph V₁} {T₂ : Digraph V₂}
    (hT₁ : T₁.IsTournament) (hT₂ : T₂.IsTournament)
    (hA₁ : T₁.IsAcyclic) (hA₂ : T₂.IsAcyclic)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    Nonempty (T₁.Iso T₂) :=
  ⟨((isoTransitiveTournamentCard hT₁ hA₁).trans (transitiveTournamentCongr hcard)).trans
    (isoTransitiveTournamentCard hT₂ hA₂).symm⟩

/-- For every `n ≥ 1`, `transitiveTournament n` has directed clique number `1`. -/
theorem directedCliqueNum_transitiveTournament {n : ℕ} (hn : 1 ≤ n) :
    (transitiveTournament n).directedCliqueNum = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Digraph.directedCliqueNum_ofLinearOrder (inferInstance : LinearOrder (Fin n))

/-- On `0` vertices, `transitiveTournament 0` has directed clique number `0`. -/
theorem directedCliqueNum_transitiveTournament_zero :
    (transitiveTournament 0).directedCliqueNum = 0 :=
  Digraph.directedCliqueNum_of_isEmpty (transitiveTournament 0)

/-! ### 2. Complete directed graph $Q_n$ -/

/-- The complete loopless bidirected graph on `Fin n`, containing both arcs `(u, v)` and `(v, u)`
for every pair of distinct vertices `u ≠ v`. -/
def completeDigraph (n : ℕ) : Digraph (Fin n) :=
  (⊤ : SimpleGraph (Fin n)).toDigraph

/-- Definitional unfolding of `completeDigraph`. -/
lemma completeDigraph_def (n : ℕ) :
    completeDigraph n = (⊤ : SimpleGraph (Fin n)).toDigraph := by
  rfl

/-- Adjacency in `completeDigraph n` holds if and only if `u ≠ v`. -/
@[simp] theorem completeDigraph_adj (n : ℕ) (u v : Fin n) :
    (completeDigraph n).Adj u v ↔ u ≠ v := by
  rw [completeDigraph_def, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]

/-- Decidability of adjacency in `completeDigraph n`. -/
instance instDecidableRelCompleteDigraphAdj (n : ℕ) :
    DecidableRel (completeDigraph n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (completeDigraph_adj n u v).symm

/-- For every `n : ℕ`, `completeDigraph n` is loopless. -/
theorem completeDigraph_isLoopless (n : ℕ) :
    (completeDigraph n).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph (⊤ : SimpleGraph (Fin n))

/-- The number of ordered vertex pairs `(u, v) : Fin n × Fin n` forming an arc of
`completeDigraph n` equals `n * (n - 1)`. -/
theorem card_arcs_completeDigraph (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ (completeDigraph n).Adj p.1 p.2).card = n * (n - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n)))
    (fun p : Fin n × Fin n ↦ (completeDigraph n).Adj p.1 p.2)
  have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ ¬ (completeDigraph n).Adj p.1 p.2) =
      (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ (i, i)) := by
    ext ⟨u, v⟩
    simp [eq_comm]
  have hdiag_card : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ ¬ (completeDigraph n).Adj p.1 p.2).card = n := by
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
      Finset.card_fin]
  have huniv : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp
  rw [hdiag_card, huniv] at hpart
  have hmul : n * (n - 1) = n * n - n := Nat.mul_sub_one n n
  omega

/-- The arc count `(completeDigraph n).arcCount` equals `n * (n - 1)`. -/
theorem arcCount_completeDigraph (n : ℕ) :
    (completeDigraph n).arcCount = n * (n - 1) := by
  rw [Digraph.arcCount_eq_card_filter, card_arcs_completeDigraph]

/-- For every `n : ℕ`, `completeDigraph n` has directed clique number `n`. -/
@[simp] theorem directedCliqueNum_completeDigraph (n : ℕ) :
    (completeDigraph n).directedCliqueNum = n :=
  Digraph.directedCliqueNum_top_toDigraph_fin n

/-- For every `n : ℕ`, `completeDigraph n` has dichromatic number `n`. -/
@[simp] theorem chromaticNumber_completeDigraph (n : ℕ) :
    (completeDigraph n).chromaticNumber = n := by
  apply le_antisymm
  · rw [Digraph.chromaticNumber_le_iff_acyclicColorable (completeDigraph_isLoopless n)]
    simpa [Nat.card_fin] using
      Digraph.acyclicColorable_of_finite (completeDigraph_isLoopless n)
  · simpa [directedCliqueNum_completeDigraph] using
      Digraph.directedCliqueNum_le_chromaticNumber (completeDigraph_isLoopless n)

/-! ### 3. Boundary characterizations and polynomial-time decidability at $t = 1$ -/

/-- A finite digraph `G` has directed clique number `0` if and only if its vertex type is empty. -/
theorem directedCliqueNum_eq_zero_iff_isEmpty {V : Type*} [Finite V] (G : Digraph V) :
    G.directedCliqueNum = 0 ↔ IsEmpty V :=
  Digraph.directedCliqueNum_eq_zero_iff

/-- A nonempty finite loopless digraph `G` has directed clique number `1` if and only if `G` is
acyclic. -/
theorem directedCliqueNum_eq_one_iff_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {G : Digraph V} (hG : G.IsLoopless) :
    G.directedCliqueNum = 1 ↔ G.IsAcyclic :=
  Digraph.directedCliqueNum_eq_one_iff hG

/-- Deciding whether a finite loopless digraph has directed clique number at most `1` belongs to
deterministic polynomial time `Computability.InP`. -/
theorem one_directedClique_inP :
    Computability.InP Digraph.encodeFinDigraph (Computability.fixedDirectedCliqueLanguage 1) :=
  Computability.fixedDirectedCliqueLanguage_one_inP

/-- Deciding whether a finite tournament has directed clique number at most `1` belongs to
deterministic polynomial time `Computability.InP`. -/
theorem one_tournamentClique_inP :
    Computability.InP Digraph.encodeTournamentFinDigraph
      (Computability.fixedTournamentCliqueLanguage 1) :=
  Computability.fixedTournamentCliqueLanguage_one_inP

/-! ### 4. Dichromatic number via backedge graphs and directed clique inequality -/

/-- Every proper `k`-coloring of `G.backedgeGraph l` for a loopless digraph `G` is an acyclic
`k`-coloring of `G`. -/
theorem acyclicColorable_of_colorable_backedgeGraph {V : Type*} {G : Digraph V}
    (hG : G.IsLoopless) (l : LinearOrder V) {k : ℕ}
    (hcol : (G.backedgeGraph l).Colorable k) :
    G.AcyclicColorable k := by
  obtain ⟨C⟩ := hcol
  refine ⟨C, Digraph.isAcyclicColoring_iff.mpr fun a ↦ ?_⟩
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨@Subtype.instLinearOrder V l (· ∈ (C : V → Fin k) ⁻¹' {a}), ?_⟩
  intro x y hxy
  have hadj : G.Adj x.1 y.1 := Digraph.induce_adj.mp hxy
  have hne : x.1 ≠ y.1 := hG.ne_of_adj hadj
  rcases @lt_or_gt_of_ne V l x.1 y.1 hne with hlt | hgt
  · exact hlt
  · have hback : (G.backedgeGraph l).Adj x.1 y.1 :=
      (Digraph.backedgeGraph_adj G l x.1 y.1).mpr (.inr ⟨hgt, hadj⟩)
    exact (C.valid hback (x.2.trans y.2.symm)).elim

/-- Every acyclic `k`-coloring of a digraph `G` admits a linear ordering `l` of `V` under which it
becomes a proper `k`-coloring of `G.backedgeGraph l`. -/
theorem exists_linearOrder_colorable_backedgeGraph {V : Type*} {G : Digraph V} {k : ℕ}
    (hcol : G.AcyclicColorable k) :
    ∃ l : LinearOrder V, (G.backedgeGraph l).Colorable k := by
  classical
  obtain ⟨c, hc⟩ := hcol
  have hex : ∀ a : Fin k, ∃ l : LinearOrder (c ⁻¹' {a}),
      ∀ ⦃x y : c ⁻¹' {a}⦄, (G.induce (c ⁻¹' {a})).Adj x y → @LT.lt _ l.toLT x y :=
    fun a ↦ Digraph.isAcyclic_iff_exists_linearOrder.mp (Digraph.isAcyclicColoring_iff.mp hc a)
  let lfib : ∀ a : Fin k, LinearOrder (c ⁻¹' {a}) := fun a ↦ (hex a).choose
  have hfib : ∀ (a : Fin k) ⦃x y : c ⁻¹' {a}⦄,
      (G.induce (c ⁻¹' {a})).Adj x y → @LT.lt _ (lfib a).toLT x y :=
    fun a ↦ (hex a).choose_spec
  let lsigma : LinearOrder (Σₗ a : Fin k, (c ⁻¹' {a})) :=
    @Sigma.Lex.linearOrder (Fin k) (fun a ↦ (c ⁻¹' {a})) _ lfib
  let f : V → Σₗ a : Fin k, (c ⁻¹' {a}) := fun v ↦ toLex ⟨c v, ⟨v, rfl⟩⟩
  have hfinj : Function.Injective f := fun u v huv ↦ by
    have h2 : (⟨c u, ⟨u, rfl⟩⟩ : Σ a : Fin k, (c ⁻¹' {a})) = ⟨c v, ⟨v, rfl⟩⟩ := huv
    exact congrArg (fun p : Σ a : Fin k, (c ⁻¹' {a}) ↦ p.2.1) h2
  let l : LinearOrder V := @LinearOrder.lift' V (Σₗ a : Fin k, (c ⁻¹' {a})) lsigma f hfinj
  have hstep : ∀ {x y : V} {a b : Fin k} (hab : a = b) (hx : c x = a) (hy : c y = b),
      @LT.lt _ (lfib a).toLT ⟨x, hx⟩ ⟨y, hab ▸ hy⟩ →
        @LT.lt (Σₗ i : Fin k, (c ⁻¹' {i})) lsigma.toLT
          (toLex ⟨a, ⟨x, hx⟩⟩) (toLex ⟨b, ⟨y, hy⟩⟩) := by
    rintro _ _ a _ rfl hx hy hlt
    exact Sigma.Lex.right _ _ hlt
  have hmono : ∀ {x y : V}, G.Adj x y → c x = c y → @LT.lt V l.toLT x y := by
    intro x y hxy hce
    exact hstep hce rfl rfl
      (hfib (c x) (x := ⟨x, rfl⟩) (y := ⟨y, hce.symm⟩) (Digraph.induce_adj.mpr hxy))
  refine ⟨l, ⟨SimpleGraph.Coloring.mk c fun {u v} huv hEq ↦ ?_⟩⟩
  rw [Digraph.backedgeGraph_adj] at huv
  rcases huv with ⟨hlt, hvu⟩ | ⟨hlt, huv⟩
  · exact @lt_asymm V l.toPreorder u v hlt (hmono hvu hEq.symm)
  · exact @lt_asymm V l.toPreorder v u hlt (hmono huv hEq)

/-- A loopless digraph `G` is `k`-acyclic-colorable if and only if some linear ordering `l` makes
`G.backedgeGraph l` properly `k`-colorable. -/
theorem acyclicColorable_iff_exists_linearOrder_colorable_backedgeGraph {V : Type*}
    {G : Digraph V} (hG : G.IsLoopless) {k : ℕ} :
    G.AcyclicColorable k ↔ ∃ l : LinearOrder V, (G.backedgeGraph l).Colorable k :=
  ⟨exists_linearOrder_colorable_backedgeGraph,
    fun ⟨l, hl⟩ ↦ acyclicColorable_of_colorable_backedgeGraph hG l hl⟩

/-- For any finite loopless digraph `G`, some linear ordering `l` of `V` attains
`(G.backedgeGraph l).chromaticNumber = G.chromaticNumber` (and in `ℕ`,
`(G.backedgeGraph l).chromaticNumber.toNat = G.chromaticNumber`). -/
theorem exists_linearOrder_backedgeGraph_chromaticNumber_eq {V : Type*} [Finite V]
    {G : Digraph V} (hG : G.IsLoopless) :
    ∃ l : LinearOrder V,
      (G.backedgeGraph l).chromaticNumber = (G.chromaticNumber : ℕ∞) ∧
        (G.backedgeGraph l).chromaticNumber.toNat = G.chromaticNumber := by
  have hcolG : G.AcyclicColorable G.chromaticNumber :=
    Digraph.acyclicColorable_chromaticNumber_of_ne_top (Digraph.echromaticNumber_ne_top hG)
  obtain ⟨l, hl⟩ := exists_linearOrder_colorable_backedgeGraph hcolG
  have hle : (G.backedgeGraph l).chromaticNumber ≤ (G.chromaticNumber : ℕ∞) :=
    hl.chromaticNumber_le
  have htop : (G.backedgeGraph l).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top G.chromaticNumber) hle
  have hcol_back : (G.backedgeGraph l).Colorable (G.backedgeGraph l).chromaticNumber.toNat :=
    SimpleGraph.colorable_of_chromaticNumber_ne_top htop
  have hge_nat : G.chromaticNumber ≤ (G.backedgeGraph l).chromaticNumber.toNat :=
    (Digraph.chromaticNumber_le_iff_acyclicColorable hG).mpr
      (acyclicColorable_of_colorable_backedgeGraph hG l hcol_back)
  have hle_nat : (G.backedgeGraph l).chromaticNumber.toNat ≤ G.chromaticNumber := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top G.chromaticNumber)
    simpa using this
  have heq_nat : (G.backedgeGraph l).chromaticNumber.toNat = G.chromaticNumber :=
    le_antisymm hle_nat hge_nat
  refine ⟨l, ?_, heq_nat⟩
  rw [← heq_nat, ENat.natCast_toNat htop]

/-- For any finite loopless digraph `G`, Neumann-Lara's dichromatic number
`(G.chromaticNumber : ℕ∞)` equals the infimum of `(G.backedgeGraph l).chromaticNumber` over all
linear orders `l` on `V`. -/
theorem chromaticNumber_eq_iInf_backedgeGraph {V : Type*} [Finite V]
    {G : Digraph V} (hG : G.IsLoopless) :
    (G.chromaticNumber : ℕ∞) = ⨅ l : LinearOrder V, (G.backedgeGraph l).chromaticNumber := by
  apply le_antisymm
  · refine le_iInf fun l ↦ ?_
    have := Fintype.ofFinite V
    have hcol : (G.backedgeGraph l).Colorable (G.backedgeGraph l).chromaticNumber.toNat :=
      (G.backedgeGraph l).colorable_chromaticNumber_of_fintype
    have hle : G.chromaticNumber ≤ (G.backedgeGraph l).chromaticNumber.toNat :=
      (Digraph.chromaticNumber_le_iff_acyclicColorable hG).mpr
        (acyclicColorable_of_colorable_backedgeGraph hG l hcol)
    have htop : (G.backedgeGraph l).chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V))
        (G.backedgeGraph l).colorable_of_fintype.chromaticNumber_le
    calc
      (G.chromaticNumber : ℕ∞) ≤ ((G.backedgeGraph l).chromaticNumber.toNat : ℕ∞) :=
        Nat.cast_le.mpr hle
      _ = (G.backedgeGraph l).chromaticNumber := ENat.natCast_toNat htop
  · obtain ⟨l, hl, -⟩ := exists_linearOrder_backedgeGraph_chromaticNumber_eq hG
    exact (iInf_le (fun l' : LinearOrder V ↦ (G.backedgeGraph l').chromaticNumber) l).trans hl.le

/-- `ℕ`-valued backedge-chromatic characterization of the dichromatic number `G.chromaticNumber` on
finite loopless digraphs. -/
theorem chromaticNumber_eq_iInf_backedgeGraph_toNat {V : Type*} [Finite V]
    {G : Digraph V} (hG : G.IsLoopless) :
    G.chromaticNumber = ⨅ l : LinearOrder V, (G.backedgeGraph l).chromaticNumber.toNat := by
  obtain ⟨l₀, -, hl₀⟩ := exists_linearOrder_backedgeGraph_chromaticNumber_eq hG
  apply le_antisymm
  · have hne : (Set.range fun l : LinearOrder V ↦
        (G.backedgeGraph l).chromaticNumber.toNat).Nonempty := ⟨_, ⟨l₀, rfl⟩⟩
    obtain ⟨l₁, hl₁⟩ := Nat.sInf_mem hne
    have := Fintype.ofFinite V
    have hcol : (G.backedgeGraph l₁).Colorable (G.backedgeGraph l₁).chromaticNumber.toNat :=
      (G.backedgeGraph l₁).colorable_chromaticNumber_of_fintype
    have hle : G.chromaticNumber ≤ (G.backedgeGraph l₁).chromaticNumber.toNat :=
      (Digraph.chromaticNumber_le_iff_acyclicColorable hG).mpr
        (acyclicColorable_of_colorable_backedgeGraph hG l₁ hcol)
    change G.chromaticNumber ≤ sInf _
    exact hle.trans hl₁.le
  · change sInf (Set.range fun l : LinearOrder V ↦ (G.backedgeGraph l).chromaticNumber.toNat) ≤ _
    exact (Nat.sInf_le
      (s := Set.range fun l : LinearOrder V ↦ (G.backedgeGraph l).chromaticNumber.toNat)
      ⟨l₀, rfl⟩).trans hl₀.le

/-- Every finite loopless digraph `G` satisfies `G.directedCliqueNum ≤ G.chromaticNumber`. -/
theorem directedCliqueNum_le_chromaticNumber {V : Type*} [Finite V]
    {G : Digraph V} (hG : G.IsLoopless) :
    G.directedCliqueNum ≤ G.chromaticNumber :=
  Digraph.directedCliqueNum_le_chromaticNumber hG

/-! ### 5. $\Sigma_2^{\mathrm{P}}$ quantifier characterization and membership -/

/-- On a finite vertex type `V`, `G.directedCliqueNum ≤ t` holds if and only if there exists a
linear order `l` on `V` such that no `(t + 1)`-element subset `A : Finset V` induces a clique in
`G.backedgeGraph l`. -/
theorem directedCliqueNum_le_iff_exists_linearOrder_forall_not_clique {V : Type*} [Finite V]
    (G : Digraph V) (t : ℕ) :
    G.directedCliqueNum ≤ t ↔
      ∃ l : LinearOrder V, ∀ A : Finset V,
        A.card = t + 1 → ¬ (G.backedgeGraph l).IsClique (A : Set V) := by
  rw [Digraph.directedCliqueNum_le_iff]
  refine exists_congr fun l ↦ ⟨fun hcf A hcard hcliq ↦ hcf A ⟨hcliq, hcard⟩,
    fun hall A hA ↦ hall A hA.card_eq hA.isClique⟩

/-- For any loopless finite digraph instance `I` with positive threshold `0 < I.2`, membership in
`Computability.directedCliqueLanguage` is equivalent to the $\exists \ll \forall A$ quantifier
condition excluding `(I.2 + 1)`-cliques in `I.1.2.backedgeGraph l`. -/
theorem mem_directedClique_iff_exists_linearOrder_forall_not_clique
    {I : Computability.DirectedCliqueInstance} (hG : I.1.2.IsLoopless) (ht : 0 < I.2) :
    I ∈ Computability.directedCliqueLanguage ↔
      ∃ l : LinearOrder (Fin I.1.1), ∀ A : Finset (Fin I.1.1),
        A.card = I.2 + 1 → ¬ (I.1.2.backedgeGraph l).IsClique (A : Set (Fin I.1.1)) := by
  rw [Computability.mem_directedCliqueLanguage_iff,
    directedCliqueNum_le_iff_exists_linearOrder_forall_not_clique]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hG, ht, h⟩⟩

/-- Variable-threshold `DirectedClique` belongs unconditionally to the second level of the
polynomial hierarchy `Computability.InSigma2P`. -/
theorem directedClique_inSigma2P :
    Computability.InSigma2P Computability.encodeDirectedClique
      Computability.directedCliqueLanguage :=
  Computability.directedCliqueLanguage_inSigma2P

/-- Variable-threshold `TournamentClique` belongs unconditionally to the second level of the
polynomial hierarchy `Computability.InSigma2P`. -/
theorem tournamentClique_inSigma2P :
    Computability.InSigma2P Computability.encodeTournamentClique
      Computability.tournamentCliqueLanguage :=
  Computability.tournamentCliqueLanguage_inSigma2P

/-- For every fixed `t : ℕ`, `t-DirectedClique` and `t-TournamentClique` belong unconditionally to
`Computability.InNP`. -/
theorem fixed_directed_and_tournament_clique_inNP (t : ℕ) :
    Computability.InNP Digraph.encodeFinDigraph (Computability.fixedDirectedCliqueLanguage t) ∧
      Computability.InNP Digraph.encodeTournamentFinDigraph
        (Computability.fixedTournamentCliqueLanguage t) :=
  ⟨Computability.fixedDirectedCliqueLanguage_inNP t,
    Computability.fixedTournamentCliqueLanguage_inNP t⟩

/-! ### 6. Consequences of the open tournament conjectures and boundary witnesses -/

/-- If `2-TournamentClique` is $\mathrm{NP}$-complete, then `2-DirectedClique` is also
$\mathrm{NP}$-complete. -/
theorem twoTournamentClique_npComplete_imp_twoDirectedClique
    (h : Computability.TwoTournamentCliqueNPCompleteConjecture) :
    Computability.TwoDirectedCliqueNPCompleteConjecture :=
  Computability.twoTournamentCliqueNPCompleteConjecture_imp_twoDirectedClique h

/-- Under `TournamentCliqueSigma2PCompleteConjecture`, membership of `TournamentClique` in
`co-NP` (`TournamentCliqueInCoNPConjecture`) is equivalent to `Σ₂ᴾ ⊆ co-NP` (and implies the
second-level collapse `Σ₂ᴾ = Π₂ᴾ`). -/
theorem tournamentClique_inCoNP_iff_sigma2P_subset_coNP_of_conjecture_main
    (h : Computability.TournamentCliqueSigma2PCompleteConjecture) :
    (Computability.TournamentCliqueInCoNPConjecture ↔
      {S : Set Computability.TournamentCliqueInstance |
          Computability.InSigma2P Computability.encodeTournamentClique S} ⊆
        {S : Set Computability.TournamentCliqueInstance |
          Computability.InCoNP Computability.encodeTournamentClique S}) ∧
    (Computability.TournamentCliqueInCoNPConjecture →
      {S : Set Computability.TournamentCliqueInstance |
          Computability.InSigma2P Computability.encodeTournamentClique S} =
        {S : Set Computability.TournamentCliqueInstance |
          Computability.InPi2P Computability.encodeTournamentClique S}) := by
  have hcomp := Computability.tournamentCliqueSigma2PCompleteConjecture_iff.mp h
  rcases Computability.isSigma2PComplete_iff.mp hcomp with ⟨hin, hhard⟩
  have hiff : Computability.TournamentCliqueInCoNPConjecture ↔
      {S : Set Computability.TournamentCliqueInstance |
          Computability.InSigma2P Computability.encodeTournamentClique S} ⊆
        {S : Set Computability.TournamentCliqueInstance |
          Computability.InCoNP Computability.encodeTournamentClique S} := by
    rw [Computability.tournamentCliqueInCoNPConjecture_iff]
    refine ⟨fun hco S hS ↦ ?_, fun hsub ↦ hsub hin⟩
    have hred := (Computability.isSigma2PHard_iff.mp hhard) S hS
    exact Computability.InCoNP.of_manyOneReducible hred hco
  refine ⟨hiff, fun hco ↦ ?_⟩
  have hsub := hiff.mp hco
  ext S
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hS ↦ (hsub hS).inPi2P, fun hS ↦ ?_⟩
  have hcSigma : Computability.InSigma2P Computability.encodeTournamentClique Sᶜ :=
    Computability.inPi2P_iff_compl_inSigma2P.mp hS
  have hcCoNP : Computability.InCoNP Computability.encodeTournamentClique Sᶜ := hsub hcSigma
  have hNP : Computability.InNP Computability.encodeTournamentClique S := by
    have := Computability.inCoNP_iff_compl_inNP.mp hcCoNP
    rwa [compl_compl] at this
  exact hNP.inSigma2P

/-- Summary of complexity consequences assuming `TournamentCliqueSigma2PCompleteConjecture`:
`TournamentClique` is $\Sigma_2^{\mathrm{P}}$-complete, `DirectedClique` inherits
$\Sigma_2^{\mathrm{P}}$-completeness by retract reduction, and membership of `TournamentClique` in
`P`, `NP`, or `co-NP` is equivalent to the corresponding collapse of `Σ₂ᴾ`. -/
theorem conjecture_main_consequences
    (h : Computability.TournamentCliqueSigma2PCompleteConjecture) :
    Computability.IsSigma2PComplete Computability.encodeTournamentClique
        Computability.tournamentCliqueLanguage ∧
      Computability.IsSigma2PComplete Computability.encodeDirectedClique
        Computability.directedCliqueLanguage ∧
      (Computability.TournamentCliqueInPConjecture ↔
        {S : Set Computability.TournamentCliqueInstance |
            Computability.InSigma2P Computability.encodeTournamentClique S} =
          {S : Set Computability.TournamentCliqueInstance |
            Computability.InP Computability.encodeTournamentClique S}) ∧
      (Computability.InNP Computability.encodeTournamentClique
          Computability.tournamentCliqueLanguage ↔
        {S : Set Computability.TournamentCliqueInstance |
            Computability.InSigma2P Computability.encodeTournamentClique S} =
          {S : Set Computability.TournamentCliqueInstance |
            Computability.InNP Computability.encodeTournamentClique S}) :=
  ⟨Computability.tournamentCliqueSigma2PCompleteConjecture_iff.mp h,
    Computability.isSigma2PComplete_directedCliqueLanguage_of_tournamentCliqueSigma2PComplete h,
    Computability.tournamentCliqueSigma2PCompleteConjecture_inP_iff_eq h,
    Computability.tournamentCliqueSigma2PCompleteConjecture_inNP_iff_eq h⟩

/-- Under `ExplicitTournamentPolyDirectedCliqueConjecture`, there exists a polynomial-time
constructible sequence `T : ℕ → Digraph.TournamentFinDigraph` of linear vertex size `Θ(n)` whose
directed clique numbers grow as `Ω(n ^ (1 / 100))`, implying polynomial directed-clique growth
`TournamentPolyDirectedCliqueConjecture`. -/
theorem conjecture_lower_bound_consequences
    (h : Computability.ExplicitTournamentPolyDirectedCliqueConjecture) :
    (∃ T : ℕ → Digraph.TournamentFinDigraph,
      Computability.ComputableInPolyTime Computability.unaryUnit
        Digraph.encodeTournamentFinDigraph T ∧
      ∃ c₁ c₂ c : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          c₁ * (n : ℝ) ≤ ((T n).1.1 : ℝ) ∧ ((T n).1.1 : ℝ) ≤ c₂ * (n : ℝ) ∧
            c * (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((T n).1.2.directedCliqueNum : ℝ)) ∧
    Computability.TournamentPolyDirectedCliqueConjecture :=
  ⟨Computability.explicitTournamentPolyDirectedCliqueConjecture_iff.mp h,
    Computability.explicitTournamentPolyDirectedCliqueConjecture_imp h⟩

/-- Packaging `transitiveTournament n` as a `Digraph.TournamentFinDigraph`. -/
def transitiveTournamentFin (n : ℕ) : Digraph.TournamentFinDigraph :=
  ⟨⟨n, transitiveTournament n⟩, transitiveTournament_isTournament n⟩

/-- Definitional unfolding of `transitiveTournamentFin`. -/
lemma transitiveTournamentFin_def (n : ℕ) :
    transitiveTournamentFin n =
      ⟨⟨n, transitiveTournament n⟩, transitiveTournament_isTournament n⟩ := by
  rfl

private lemma transitiveTournamentFin_eq_linearOrder (n : ℕ) :
    transitiveTournamentFin n = Digraph.linearOrderTournamentFinDigraph n := by
  apply Digraph.TournamentFinDigraph.ext
  rw [Digraph.linearOrderTournamentFinDigraph_def]
  rfl

/-- The explicit transitive tournament family `transitiveTournamentFin` is computable in
polynomial time from unary `n`. -/
theorem computableInPolyTime_transitiveTournamentFin :
    Computability.ComputableInPolyTime Computability.unaryUnit
      Digraph.encodeTournamentFinDigraph transitiveTournamentFin := by
  have heq : transitiveTournamentFin = Digraph.linearOrderTournamentFinDigraph :=
    funext transitiveTournamentFin_eq_linearOrder
  rw [heq]
  exact Computability.computableInPolyTime_linearOrderTournamentFinDigraph

/-- Although `transitiveTournamentFin n` has `n` vertices and is polynomial-time constructible,
`(transitiveTournament n).directedCliqueNum = 1` for `n ≥ 1`, so `transitiveTournament n` fails
every `Ω(n ^ (1 / 100))` lower bound. -/
theorem transitiveTournament_not_poly_lowerBound :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      (((transitiveTournament n).directedCliqueNum : ℝ) <
        c * (n : ℝ) ^ ((1 : ℝ) / 100)) := by
  intro c hc N₀
  obtain ⟨n, hn, hlt⟩ := Computability.linearOrderTournamentFinDigraph_not_poly_lowerBound c hc N₀
  refine ⟨n, hn, ?_⟩
  have h1 : (Digraph.linearOrderTournamentFinDigraph n).1.2.directedCliqueNum =
      (transitiveTournament n).directedCliqueNum :=
    congrArg (fun T : Digraph.TournamentFinDigraph ↦ T.1.2.directedCliqueNum)
      (transitiveTournamentFin_eq_linearOrder n).symm
  rwa [h1] at hlt

/-- Concrete finite witnesses verifying the boundary regimes and invariants formalized in
`Introduction.lean`. -/
theorem introduction_witnesses :
    (transitiveTournament 0).directedCliqueNum = 0 ∧
      (transitiveTournament 3).directedCliqueNum = 1 ∧
      (transitiveTournament 3).chromaticNumber = 1 ∧
      Digraph.cycTournamentFinThree.directedCliqueNum = 2 ∧
      Digraph.cycTournamentFinThree.chromaticNumber = 2 ∧
      (completeDigraph 4).arcCount = 12 ∧
      (completeDigraph 4).directedCliqueNum = 4 ∧
      (completeDigraph 4).chromaticNumber = 4 := by
  refine ⟨directedCliqueNum_transitiveTournament_zero,
    directedCliqueNum_transitiveTournament (by decide),
    (transitiveTournament_isAcyclic 3).chromaticNumber_eq_one,
    Digraph.directedCliqueNum_cycTournamentFinThree,
    Digraph.chromaticNumber_cycTournamentFinThree,
    ?_,
    directedCliqueNum_completeDigraph 4,
    chromaticNumber_completeDigraph 4⟩
  rw [arcCount_completeDigraph]

end Papers.arxiv_2602_11773
