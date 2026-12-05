module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19145.ExplorationConcentration
public import Papers.arxiv_2608_19145.SpectralWeights
public import Papers.arxiv_2608_19145.DeferredIteration
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Sequential Edge Exploration Process and Component Tail Estimates

This module formalizes the breadth-first edge exploration process
(`definition:exploration_process`), its boundary-exposure and distributional coupling properties
(`Observation`), and the three vertex component tail inequalities (`lemma:component_of_a_vertex`)
from Section 3 of Christoph–Morawski–Wigderson (`arXiv:2608.19145`, `alternative.tex`) under
standard Lean axioms.

## Main declarations

- **Exploration state machine (`definition:exploration_process`)**: `ExploreState`,
  `outsideEndpoint`, `exploreInit`, `IsCrossingEdge`, `crossingIndices`, `exploreStep`,
  `exploreRun`, `exploreCluster`, `exploreExposed`, `exploreQueriedEdge`, `exploreQueriedVertex`.
- **Exposed-edge characterization and coupling (`Observation`)**:
  `mem_exploreExposed_of_crossing`, `exists_mem_cluster_of_mem_exploreExposed`,
  `observation_exposed_edges`, `coupledRun`, `coupledY`, `exploreCoord`,
  `exploreCoord_injective`, `coupledY_eq_iff_precomp_exploreCoord`,
  `exploreCluster_coupledY_eq_clusterFinset`, `map_coupledY_bernoulliHomMeasure`,
  `explore_cluster_measureReal_eq`.
- **Component tail bounds (`lemma:component_of_a_vertex`)**: `exploreWeightQuery`,
  `subcritical_cluster_weight_tail`, `supercritical_cluster_weight_tail`,
  `cluster_degree_sum_tail`, `component_of_a_vertex`.
-/

public section

namespace Papers.arxiv_2608_19145

open MeasureTheory ProbabilityTheory unitInterval

/-! ### 1. Endpoint Uniqueness and the Exploration State Machine -/

section ExplorationDefinition

/-- Uniqueness of endpoints for an undirected edge crossing between `S` and `Sᶜ`. -/
theorem eq_of_crossing_eq {V : Type*} {S : Finset V} {ed : Sym2 V}
    {x₁ x₂ y₁ y₂ : V} (hy₁ : y₁ ∉ S) (h₁ : ed = s(x₁, y₁))
    (hx₂ : x₂ ∈ S) (h₂ : ed = s(x₂, y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have heq : s(x₁, y₁) = s(x₂, y₂) := h₁.symm.trans h₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hx, hy⟩ | ⟨_, hyx⟩
  · exact ⟨hx, hy⟩
  · exact False.elim (hy₁ (hyx ▸ hx₂))

/-- For an edge `ed : Sym2 V` crossing between `S` and `Sᶜ`, returns the endpoint outside `S`. -/
noncomputable def outsideEndpoint {V : Type*} (S : Finset V) (ed : Sym2 V) : V :=
  let p := Quot.out ed
  @ite V (p.1 ∈ S) (Classical.propDecidable _) p.2 p.1

/-- Definitional expansion of `outsideEndpoint`. -/
theorem outsideEndpoint_def {V : Type*} (S : Finset V) (ed : Sym2 V) :
    outsideEndpoint S ed =
      let p := Quot.out ed
      @ite V (p.1 ∈ S) (Classical.propDecidable _) p.2 p.1 :=
  (rfl)

/-- If `ed = s(x, y)` with `x ∈ S` and `y ∉ S`, then `outsideEndpoint S ed = y`. -/
theorem outsideEndpoint_eq_of_eq {V : Type*} {S : Finset V} {ed : Sym2 V}
    {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hed : ed = s(x, y)) :
    outsideEndpoint S ed = y := by
  classical
  have hout : s((Quot.out ed).1, (Quot.out ed).2) = s(x, y) := (Quot.out_eq ed).trans hed
  rw [Sym2.eq_iff] at hout
  rw [outsideEndpoint_def]
  dsimp only
  split_ifs with hm
  · rcases hout with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact False.elim (hy (h1 ▸ hm))
  · rcases hout with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (hm (h1 ▸ hx))
    · exact h1

/-- If `ed` crosses from `S` to `Sᶜ`, then there exists `x ∈ S` such that
`outsideEndpoint S ed ∉ S` and `ed = s(x, outsideEndpoint S ed)`. -/
theorem exists_insideEndpoint_of_crossing {V : Type*} {S : Finset V} {ed : Sym2 V}
    (h : ∃ x ∈ S, ∃ y ∉ S, ed = s(x, y)) :
    ∃ x ∈ S, outsideEndpoint S ed ∉ S ∧ ed = s(x, outsideEndpoint S ed) := by
  rcases h with ⟨x, hx, y, hy, hed⟩
  rw [outsideEndpoint_eq_of_eq hx hy hed]
  exact ⟨x, hx, hy, hed⟩

/-- State of the sequential edge exploration process on `G`: the discovered vertex set `cluster`
and the set `exposed` of queried edges. -/
@[ext]
structure ExploreState (V : Type*) (G : SimpleGraph V) where
  /-- Currently discovered vertices in the component. -/
  cluster : Finset V
  /-- Graph edges queried so far during exploration. -/
  exposed : Finset G.edgeSet

/-- Initial state `{v}` with no exposed edges (`definition:exploration_process`). -/
def exploreInit {V : Type*} (G : SimpleGraph V) (v : V) : ExploreState V G :=
  ⟨{v}, ∅⟩

/-- Definitional expansion of `exploreInit`. -/
theorem exploreInit_def {V : Type*} (G : SimpleGraph V) (v : V) :
    exploreInit G v = ⟨{v}, ∅⟩ :=
  (rfl)

/-- Initial cluster is `{v}`. -/
@[simp]
theorem exploreInit_cluster {V : Type*} (G : SimpleGraph V) (v : V) :
    (exploreInit G v).cluster = {v} :=
  (rfl)

/-- Initial exposed edge set is empty. -/
@[simp]
theorem exploreInit_exposed {V : Type*} (G : SimpleGraph V) (v : V) :
    (exploreInit G v).exposed = ∅ :=
  (rfl)

/-- An edge `ed` is an unexposed crossing edge at state `st` if `ed ∉ st.exposed` and `ed` has
one endpoint in `st.cluster` and one endpoint outside `st.cluster`. -/
def IsCrossingEdge {V : Type*} (G : SimpleGraph V) (st : ExploreState V G)
    (ed : G.edgeSet) : Prop :=
  ed ∉ st.exposed ∧ ∃ x ∈ st.cluster, ∃ y ∉ st.cluster, (ed : Sym2 V) = s(x, y)

/-- Definitional expansion of `IsCrossingEdge`. -/
theorem isCrossingEdge_def {V : Type*} (G : SimpleGraph V) (st : ExploreState V G)
    (ed : G.edgeSet) :
    IsCrossingEdge G st ed =
      (ed ∉ st.exposed ∧ ∃ x ∈ st.cluster, ∃ y ∉ st.cluster, (ed : Sym2 V) = s(x, y)) :=
  (rfl)

/-- Finset of indices `j : Fin m` whose edge `e j` is an unexposed crossing edge at `st`. -/
noncomputable def crossingIndices {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (st : ExploreState V G) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ IsCrossingEdge G st (e j))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional expansion of `crossingIndices`. -/
theorem crossingIndices_def {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (st : ExploreState V G) :
    crossingIndices G e st =
      @Finset.filter (Fin m) (fun j ↦ IsCrossingEdge G st (e j))
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  (rfl)

/-- Membership characterization for `crossingIndices`. -/
@[simp]
theorem mem_crossingIndices {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (st : ExploreState V G) (j : Fin m) :
    j ∈ crossingIndices G e st ↔ IsCrossingEdge G st (e j) := by
  classical
  rw [crossingIndices_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ j)

/-- One step of the exploration process on query outcome `b : Bool`: if an unexposed crossing
edge exists, picks the `e`-smallest one `ed`, marks it exposed, and inserts its outside endpoint
into `cluster` when `b = true`. -/
noncomputable def exploreStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) (st : ExploreState V G) : ExploreState V G :=
  @dite (ExploreState V G) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
    (fun h ↦
      let ed := e ((crossingIndices G e st).min' h)
      let y := outsideEndpoint st.cluster (ed : Sym2 V)
      { cluster := if b then insert y st.cluster else st.cluster
        exposed := insert ed st.exposed })
    (fun _ ↦ st)

/-- Definitional expansion of `exploreStep`. -/
theorem exploreStep_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) (st : ExploreState V G) :
    exploreStep G e b st =
      @dite (ExploreState V G) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
        (fun h ↦
          let ed := e ((crossingIndices G e st).min' h)
          let y := outsideEndpoint st.cluster (ed : Sym2 V)
          { cluster := if b then insert y st.cluster else st.cluster
            exposed := insert ed st.exposed })
        (fun _ ↦ st) :=
  (rfl)

/-- When no unexposed crossing edge exists, `exploreStep` leaves `st` unchanged. -/
theorem exploreStep_of_not_nonempty {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) {st : ExploreState V G}
    (h : ¬ (crossingIndices G e st).Nonempty) :
    exploreStep G e b st = st := by
  classical
  rw [exploreStep_def, dite_eq_right h]

/-- Explicit transition of `exploreStep` when an unexposed crossing edge exists. -/
theorem exploreStep_of_nonempty {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) {st : ExploreState V G}
    (h : (crossingIndices G e st).Nonempty) :
    exploreStep G e b st =
      let ed := e ((crossingIndices G e st).min' h)
      let y := outsideEndpoint st.cluster (ed : Sym2 V)
      { cluster := if b then insert y st.cluster else st.cluster
        exposed := insert ed st.exposed } := by
  classical
  rw [exploreStep_def, dite_eq_left h]

/-- State of the exploration process after `k` steps (`k ≤ m`) driven by `Y : Fin m → Bool`. -/
noncomputable def exploreRun {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) : ℕ → ExploreState V G
  | 0 => exploreInit G v
  | k + 1 =>
      if hk : k < m then
        exploreStep G e (Y ⟨k, hk⟩) (exploreRun G v e Y k)
      else
        exploreRun G v e Y k

/-- At step `0`, `exploreRun` equals `exploreInit G v`. -/
@[simp]
theorem exploreRun_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    exploreRun G v e Y 0 = exploreInit G v :=
  (rfl)

/-- Step transition of `exploreRun` for `k < m`. -/
theorem exploreRun_succ_of_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {k : ℕ} (hk : k < m) :
    exploreRun G v e Y (k + 1) = exploreStep G e (Y ⟨k, hk⟩) (exploreRun G v e Y k) := by
  simp only [exploreRun, dite_eq_left hk]

/-- After step `m`, `exploreRun` stays constant. -/
theorem exploreRun_succ_of_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {k : ℕ} (hk : m ≤ k) :
    exploreRun G v e Y (k + 1) = exploreRun G v e Y k := by
  simp only [exploreRun, dite_eq_right (not_lt.mpr hk)]

/-- Final cluster `C_m` produced by the exploration process (`definition:exploration_process`). -/
noncomputable def exploreCluster {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) : Finset V :=
  (exploreRun G v e Y m).cluster

/-- Definitional expansion of `exploreCluster`. -/
theorem exploreCluster_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    exploreCluster G v e Y = (exploreRun G v e Y m).cluster :=
  (rfl)

/-- Final set of exposed edges after `m` steps of the exploration process. -/
noncomputable def exploreExposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) : Finset G.edgeSet :=
  (exploreRun G v e Y m).exposed

/-- Definitional expansion of `exploreExposed`. -/
theorem exploreExposed_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    exploreExposed G v e Y = (exploreRun G v e Y m).exposed :=
  (rfl)

/-- Edge queried at step `i : Fin m`, or `none` if no unexposed crossing edge remains. -/
noncomputable def exploreQueriedEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) : Option G.edgeSet :=
  let st := exploreRun G v e Y i.val
  @dite (Option G.edgeSet) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
    (fun h ↦ some (e ((crossingIndices G e st).min' h)))
    (fun _ ↦ none)

/-- Definitional expansion of `exploreQueriedEdge`. -/
theorem exploreQueriedEdge_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) :
    exploreQueriedEdge G v e Y i =
      let st := exploreRun G v e Y i.val
      @dite (Option G.edgeSet) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
        (fun h ↦ some (e ((crossingIndices G e st).min' h)))
        (fun _ ↦ none) :=
  (rfl)

/-- Newly queried outside endpoint `y_i` at step `i : Fin m`, or `none` if step `i` is inactive. -/
noncomputable def exploreQueriedVertex {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) : Option V :=
  match exploreQueriedEdge G v e Y i with
  | some ed => some (outsideEndpoint (exploreRun G v e Y i.val).cluster (ed : Sym2 V))
  | none => none

/-- Definitional expansion of `exploreQueriedVertex`. -/
theorem exploreQueriedVertex_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) :
    exploreQueriedVertex G v e Y i =
      match exploreQueriedEdge G v e Y i with
      | some ed => some (outsideEndpoint (exploreRun G v e Y i.val).cluster (ed : Sym2 V))
      | none => none :=
  (rfl)

/-- If `exploreQueriedEdge` returns `some ed`, then `ed` is an unexposed crossing edge at step
`i.val`. -/
theorem isCrossingEdge_of_exploreQueriedEdge_eq_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool)
    {i : Fin m} {ed : G.edgeSet} (hed : exploreQueriedEdge G v e Y i = some ed) :
    IsCrossingEdge G (exploreRun G v e Y i.val) ed := by
  classical
  rw [exploreQueriedEdge_def] at hed
  dsimp only at hed
  by_cases h : (crossingIndices G e (exploreRun G v e Y i.val)).Nonempty
  · rw [dite_eq_left h] at hed
    cases hed
    exact (mem_crossingIndices G e _ _).mp (Finset.min'_mem _ h)
  · rw [dite_eq_right h] at hed
    cases hed

/-- Step `i` is inactive iff `crossingIndices` is empty at step `i.val`. -/
theorem exploreQueriedEdge_eq_none_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) :
    exploreQueriedEdge G v e Y i = none ↔
      ¬ (crossingIndices G e (exploreRun G v e Y i.val)).Nonempty := by
  classical
  rw [exploreQueriedEdge_def]
  dsimp only
  by_cases h : (crossingIndices G e (exploreRun G v e Y i.val)).Nonempty
  · simp [h]
  · simp [h]

/-- At an active step `i`, `exploreRun ... (i.val + 1)` updates state with the queried edge `ed`. -/
theorem exploreRun_succ_of_queriedEdge_eq_some {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {i : Fin m} {ed : G.edgeSet}
    (hed : exploreQueriedEdge G v e Y i = some ed) :
    exploreRun G v e Y (i.val + 1) =
      { cluster := if Y i then
          insert (outsideEndpoint (exploreRun G v e Y i.val).cluster (ed : Sym2 V))
            (exploreRun G v e Y i.val).cluster
          else (exploreRun G v e Y i.val).cluster
        exposed := insert ed (exploreRun G v e Y i.val).exposed } := by
  classical
  rw [exploreRun_succ_of_lt G v e Y i.isLt]
  rw [exploreQueriedEdge_def] at hed
  dsimp only at hed
  by_cases h : (crossingIndices G e (exploreRun G v e Y i.val)).Nonempty
  · rw [dite_eq_left h] at hed
    cases hed
    exact exploreStep_of_nonempty G e (Y i) h
  · rw [dite_eq_right h] at hed
    cases hed

/-- At an inactive step `i`, `exploreRun ... (i.val + 1) = exploreRun ... i.val`. -/
theorem exploreRun_succ_of_queriedEdge_eq_none {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {i : Fin m}
    (hed : exploreQueriedEdge G v e Y i = none) :
    exploreRun G v e Y (i.val + 1) = exploreRun G v e Y i.val := by
  rw [exploreRun_succ_of_lt G v e Y i.isLt]
  exact exploreStep_of_not_nonempty G e (Y i) ((exploreQueriedEdge_eq_none_iff G v e Y i).mp hed)

private lemma exploreStep_cluster_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) (st : ExploreState V G) :
    st.cluster ⊆ (exploreStep G e b st).cluster := by
  by_cases h : (crossingIndices G e st).Nonempty
  · rw [exploreStep_of_nonempty G e b h]
    dsimp only
    split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.rfl]
  · rw [exploreStep_of_not_nonempty G e b h]

private lemma exploreStep_exposed_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (b : Bool) (st : ExploreState V G) :
    st.exposed ⊆ (exploreStep G e b st).exposed := by
  by_cases h : (crossingIndices G e st).Nonempty
  · rw [exploreStep_of_nonempty G e b h]
    exact Finset.subset_insert _ _
  · rw [exploreStep_of_not_nonempty G e b h]

/-- The discovered cluster grows monotonically with the step index `k`. -/
theorem exploreRun_cluster_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (exploreRun G v e Y k₁).cluster ⊆ (exploreRun G v e Y k₂).cluster := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hk
    exact Finset.Subset.rfl
  | succ k₂ ih =>
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · refine (ih hle).trans ?_
      by_cases hkm : k₂ < m
      · rw [exploreRun_succ_of_lt G v e Y hkm]; exact exploreStep_cluster_subset G e _ _
      · rw [exploreRun_succ_of_le G v e Y (not_lt.mp hkm)]
    · exact Finset.Subset.rfl

/-- The exposed edge set grows monotonically with the step index `k`. -/
theorem exploreRun_exposed_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (exploreRun G v e Y k₁).exposed ⊆ (exploreRun G v e Y k₂).exposed := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hk
    exact Finset.Subset.rfl
  | succ k₂ ih =>
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · refine (ih hle).trans ?_
      by_cases hkm : k₂ < m
      · rw [exploreRun_succ_of_lt G v e Y hkm]; exact exploreStep_exposed_subset G e _ _
      · rw [exploreRun_succ_of_le G v e Y (not_lt.mp hkm)]
    · exact Finset.Subset.rfl

/-- The starting vertex `v` belongs to `(exploreRun G v e Y k).cluster` for every `k`. -/
theorem self_mem_exploreRun_cluster {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (k : ℕ) :
    v ∈ (exploreRun G v e Y k).cluster :=
  exploreRun_cluster_mono G v e Y (Nat.zero_le k) (Finset.mem_singleton_self v)

/-- The starting vertex `v` belongs to `exploreCluster G v e Y`. -/
theorem self_mem_exploreCluster {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    v ∈ exploreCluster G v e Y :=
  self_mem_exploreRun_cluster G v e Y m

/-- State `exploreRun G v e Y k` depends only on the prefix `Y j` for `j.val < k`. -/
theorem exploreRun_congr_prefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) {Y₁ Y₂ : Fin m → Bool} {k : ℕ}
    (h : ∀ j : Fin m, j.val < k → Y₁ j = Y₂ j) :
    exploreRun G v e Y₁ k = exploreRun G v e Y₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    by_cases hkm : k < m
    · rw [exploreRun_succ_of_lt G v e Y₁ hkm, exploreRun_succ_of_lt G v e Y₂ hkm, ih',
        h ⟨k, hkm⟩ (Nat.lt_succ_self k)]
    · rw [exploreRun_succ_of_le G v e Y₁ (not_lt.mp hkm),
        exploreRun_succ_of_le G v e Y₂ (not_lt.mp hkm), ih']

/-- `exploreQueriedEdge` at step `i` depends only on `Y j` for `j.val < i.val`. -/
theorem exploreQueriedEdge_congr_prefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) {Y₁ Y₂ : Fin m → Bool} {i : Fin m}
    (h : ∀ j : Fin m, j.val < i.val → Y₁ j = Y₂ j) :
    exploreQueriedEdge G v e Y₁ i = exploreQueriedEdge G v e Y₂ i := by
  have hst := exploreRun_congr_prefix G v e h
  rw [exploreQueriedEdge_def, exploreQueriedEdge_def]
  dsimp only
  generalize exploreRun G v e Y₁ i.val = st₁ at hst ⊢
  subst hst
  rfl

/-- `exploreQueriedVertex` at step `i` depends only on `Y j` for `j.val < i.val`. -/
theorem exploreQueriedVertex_congr_prefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) {Y₁ Y₂ : Fin m → Bool} {i : Fin m}
    (h : ∀ j : Fin m, j.val < i.val → Y₁ j = Y₂ j) :
    exploreQueriedVertex G v e Y₁ i = exploreQueriedVertex G v e Y₂ i := by
  rw [exploreQueriedVertex_def, exploreQueriedVertex_def,
    exploreQueriedEdge_congr_prefix G v e h, exploreRun_congr_prefix G v e h]

/-- Distinct active steps query distinct edges. -/
theorem exploreQueriedEdge_injOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {i₁ i₂ : Fin m} {ed : G.edgeSet}
    (h₁ : exploreQueriedEdge G v e Y i₁ = some ed)
    (h₂ : exploreQueriedEdge G v e Y i₂ = some ed) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · have hed₂ := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y h₂
    have hin : ed ∈ (exploreRun G v e Y (i₁.val + 1)).exposed := by
      rw [exploreRun_succ_of_queriedEdge_eq_some G v e Y h₁]
      exact Finset.mem_insert_self _ _
    exact False.elim (hed₂.1 (exploreRun_exposed_mono G v e Y hlt hin))
  · exact Fin.ext heq
  · have hed₁ := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y h₁
    have hin : ed ∈ (exploreRun G v e Y (i₂.val + 1)).exposed := by
      rw [exploreRun_succ_of_queriedEdge_eq_some G v e Y h₂]
      exact Finset.mem_insert_self _ _
    exact False.elim (hed₁.1 (exploreRun_exposed_mono G v e Y hgt hin))

/-- Characterization of `(exploreRun G v e Y k).exposed` as the edges queried before step `k`. -/
theorem mem_exploreRun_exposed_iff_exists_step {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {k : ℕ} (hk : k ≤ m)
    (ed : G.edgeSet) :
    ed ∈ (exploreRun G v e Y k).exposed ↔
      ∃ i : Fin m, i.val < k ∧ exploreQueriedEdge G v e Y i = some ed := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    let i₀ : Fin m := ⟨k, hkm⟩
    have ih' := ih (Nat.le_of_lt hkm)
    cases hq : exploreQueriedEdge G v e Y i₀ with
    | none =>
      rw [exploreRun_succ_of_queriedEdge_eq_none G v e Y hq, ih']
      refine ⟨fun ⟨i, hi, hid⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hid⟩, fun ⟨i, hi, hid⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact ⟨i, hilt, hid⟩
      · have hi0 : i = i₀ := Fin.ext rfl
        rw [hi0, hq] at hid; cases hid
    | some ed₀ =>
      rw [exploreRun_succ_of_queriedEdge_eq_some G v e Y hq]
      dsimp only
      rw [Finset.mem_insert, ih']
      constructor
      · rintro (rfl | ⟨i, hi, hid⟩)
        · exact ⟨i₀, Nat.lt_succ_self k, hq⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, hid⟩
      · rintro ⟨i, hi, hid⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact Or.inr ⟨i, hilt, hid⟩
        · have hi0 : i = i₀ := Fin.ext rfl
          rw [hi0, hq] at hid; cases hid; exact Or.inl rfl

private lemma exploreQueriedEdge_some_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {i : Fin m} {ed : G.edgeSet}
    (hqi : exploreQueriedEdge G v e Y i = some ed) :
    ∃ x ∈ (exploreRun G v e Y i.val).cluster,
      ∃ y, y ∉ (exploreRun G v e Y i.val).cluster ∧
        exploreQueriedVertex G v e Y i = some y ∧
        (ed : Sym2 V) = s(x, y) ∧ G.Adj x y := by
  have hcross := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y hqi
  obtain ⟨x, hx, hy, hed⟩ := exists_insideEndpoint_of_crossing hcross.2
  let y := outsideEndpoint (exploreRun G v e Y i.val).cluster (ed : Sym2 V)
  have hadj : G.Adj x y := by rw [← G.mem_edgeSet, ← hed]; exact ed.2
  refine ⟨x, hx, y, hy, ?_, hed, hadj⟩
  rw [exploreQueriedVertex_def, hqi]

end ExplorationDefinition

/-! ### 2. Exposed-Edge Invariants and Coupling (`Observation`) -/

section ExplorationObservation

private lemma exploreRun_exposed_card_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    ∀ k : ℕ, k ≤ m →
      (∀ i : Fin m, i.val < k → (exploreQueriedEdge G v e Y i).isSome) →
        (exploreRun G v e Y k).exposed.card = k := by
  intro k hk hact
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨ed, hed⟩ := Option.isSome_iff_exists.mp (hact ⟨k, hkm⟩ (Nat.lt_succ_self k))
    have hcross := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y hed
    rw [exploreRun_succ_of_queriedEdge_eq_some G v e Y hed]
    dsimp only
    rw [Finset.card_insert_of_notMem hcross.1,
      ih (Nat.le_of_lt hkm) fun i hi ↦ hact i (Nat.lt_succ_of_lt hi)]

/-- If step `i` is inactive, `exploreRun` stays constant for all `k ≥ i.val`. -/
theorem exploreRun_eq_of_queriedEdge_eq_none {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {i : Fin m}
    (hed : exploreQueriedEdge G v e Y i = none) :
    ∀ k : ℕ, i.val ≤ k → exploreRun G v e Y k = exploreRun G v e Y i.val := by
  intro k hk
  induction k with
  | zero => rw [Nat.le_zero.mp hk]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hk with hle | heq
    · have ih' := ih hle
      by_cases hkm : k < m
      · rw [exploreRun_succ_of_lt G v e Y hkm, ih']
        exact exploreStep_of_not_nonempty G e _
          ((exploreQueriedEdge_eq_none_iff G v e Y i).mp hed)
      · rw [exploreRun_succ_of_le G v e Y (not_lt.mp hkm), ih']
    · rw [heq]

/-- At the end of the exploration process (`k = m`), no unexposed crossing edge remains. -/
theorem crossingIndices_exploreRun_eq_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    crossingIndices G e (exploreRun G v e Y m) = ∅ := by
  by_cases hall : ∀ i : Fin m, (exploreQueriedEdge G v e Y i).isSome
  · have hcard := exploreRun_exposed_card_eq G v e Y m le_rfl fun i _ ↦ hall i
    let U : Finset G.edgeSet := (Finset.univ : Finset (Fin m)).image e
    have hU : U.card = m := by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
    have hsub : (exploreRun G v e Y m).exposed ⊆ U := fun ed _ ↦
      Finset.mem_image.mpr ⟨e.symm ed, Finset.mem_univ _, e.apply_symm_apply ed⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hU])
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact ((mem_crossingIndices G e _ _).mp hj).1
      (heq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hnone : exploreQueriedEdge G v e Y i = none := by
      cases hq : exploreQueriedEdge G v e Y i
      · rfl
      · simp [hq] at hi
    rw [exploreRun_eq_of_queriedEdge_eq_none G v e Y hnone m (Nat.le_of_lt i.isLt)]
    exact Finset.not_nonempty_iff_eq_empty.mp ((exploreQueriedEdge_eq_none_iff G v e Y i).mp hnone)

/-- **Observation (Part 1a)**: Every edge crossing between `C_m` and `V \ C_m` is exposed. -/
theorem mem_exploreExposed_of_crossing {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {ed : G.edgeSet}
    (hcross : ∃ x ∈ exploreCluster G v e Y, ∃ y ∉ exploreCluster G v e Y,
      (ed : Sym2 V) = s(x, y)) :
    ed ∈ exploreExposed G v e Y := by
  by_contra hnot
  have hj : e.symm ed ∈ crossingIndices G e (exploreRun G v e Y m) := by
    rw [mem_crossingIndices, isCrossingEdge_def, e.apply_symm_apply]
    exact ⟨hnot, hcross⟩
  rw [crossingIndices_exploreRun_eq_empty G v e Y] at hj
  exact Finset.notMem_empty _ hj

/-- **Observation (Part 1b)**: Every edge in `exploreExposed G v e Y` has an endpoint in
`exploreCluster G v e Y`. -/
theorem exists_mem_cluster_of_mem_exploreExposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) {ed : G.edgeSet}
    (hed : ed ∈ exploreExposed G v e Y) :
    ∃ x ∈ exploreCluster G v e Y, x ∈ (ed : Sym2 V) := by
  obtain ⟨i, hi, hqi⟩ := (mem_exploreRun_exposed_iff_exists_step G v e Y le_rfl ed).mp hed
  rcases (isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y hqi).2 with ⟨x, hx, y, -, hxy⟩
  refine ⟨x, exploreRun_cluster_mono G v e Y hi.le hx, ?_⟩
  rw [hxy]
  exact Sym2.mem_mk_left x y

/-- **Observation (Part 1)**: All edges in `E(C_m, V \ C_m)` are exposed, and no edge in
`E(V \ C_m)` is exposed. -/
theorem observation_exposed_edges {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    (∀ ⦃x y : V⦄ (h : G.Adj x y), x ∈ exploreCluster G v e Y → y ∉ exploreCluster G v e Y →
      ⟨s(x, y), G.mem_edgeSet.mpr h⟩ ∈ exploreExposed G v e Y) ∧
    (∀ ⦃x y : V⦄ (h : G.Adj x y), x ∉ exploreCluster G v e Y → y ∉ exploreCluster G v e Y →
      ⟨s(x, y), G.mem_edgeSet.mpr h⟩ ∉ exploreExposed G v e Y) := by
  refine ⟨fun _ _ _ hx hy ↦ mem_exploreExposed_of_crossing G v e Y ⟨_, hx, _, hy, rfl⟩, ?_⟩
  intro x y _ hx hy hed
  obtain ⟨z, hzC, hzmem⟩ := exists_mem_cluster_of_mem_exploreExposed G v e Y hed
  rcases Sym2.mem_iff.mp hzmem with rfl | rfl
  · exact hx hzC
  · exact hy hzC

/-- Coupled exploration trajectory on `(G.edgeSet ⊕ Fin m) → Bool`: at active step `k`, reveals
the edge status `η (Sum.inl ed)` of the `e`-smallest unexposed crossing edge `ed`. -/
noncomputable def coupledRun {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) : ℕ → ExploreState V G
  | 0 => exploreInit G v
  | k + 1 =>
      if k < m then
        let st := coupledRun G v e η k
        @dite (ExploreState V G) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
          (fun h ↦ exploreStep G e (η (Sum.inl (e ((crossingIndices G e st).min' h)))) st)
          (fun _ ↦ st)
      else
        coupledRun G v e η k

/-- Coupled query sequence `coupledY G v e η : Fin m → Bool` reading `η (Sum.inl ed_i)` at each
active step `i` and `η (Sum.inr i)` at each inactive step `i` (`Observation`, Part 2). -/
noncomputable def coupledY {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) (i : Fin m) : Bool :=
  let st := coupledRun G v e η i.val
  @dite Bool (crossingIndices G e st).Nonempty (Classical.propDecidable _)
    (fun h ↦ η (Sum.inl (e ((crossingIndices G e st).min' h))))
    (fun _ ↦ η (Sum.inr i))

/-- Definitional expansion of `coupledY`. -/
theorem coupledY_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) (i : Fin m) :
    coupledY G v e η i =
      let st := coupledRun G v e η i.val
      @dite Bool (crossingIndices G e st).Nonempty (Classical.propDecidable _)
        (fun h ↦ η (Sum.inl (e ((crossingIndices G e st).min' h))))
        (fun _ ↦ η (Sum.inr i)) :=
  (rfl)

/-- Running `exploreRun` on `coupledY G v e η` reproduces `coupledRun G v e η` at every step. -/
theorem exploreRun_coupledY_eq_coupledRun {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) (k : ℕ) :
    exploreRun G v e (coupledY G v e η) k = coupledRun G v e η k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hkm : k < m
    · rw [exploreRun_succ_of_lt G v e (coupledY G v e η) hkm, ih]
      simp only [coupledRun, ite_eq_left hkm]
      by_cases h : (crossingIndices G e (coupledRun G v e η k)).Nonempty
      · simp only [dite_eq_left h, coupledY_def]
      · simp only [dite_eq_right h]
        exact exploreStep_of_not_nonempty G e _ h
    · rw [exploreRun_succ_of_le G v e (coupledY G v e η) (not_lt.mp hkm), ih]
      simp only [coupledRun, ite_eq_right hkm]

private lemma coupledY_eq_inl_of_queriedEdge_eq_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet)
    (η : (G.edgeSet ⊕ Fin m) → Bool) {i : Fin m} {ed : G.edgeSet}
    (hed : exploreQueriedEdge G v e (coupledY G v e η) i = some ed) :
    coupledY G v e η i = η (Sum.inl ed) := by
  classical
  rw [exploreQueriedEdge_def, exploreRun_coupledY_eq_coupledRun] at hed
  dsimp only at hed
  rw [coupledY_def]
  dsimp only
  by_cases h : (crossingIndices G e (coupledRun G v e η i.val)).Nonempty
  · rw [dite_eq_left h] at hed
    cases hed
    rw [dite_eq_left h]
  · rw [dite_eq_right h] at hed
    cases hed

private lemma exploreRun_cluster_walk_in {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) :
    ∀ k : ℕ, k ≤ m → ∀ u ∈ (exploreRun G v e (coupledY G v e η) k).cluster,
      ∃ p : (G.bondOpenGraph (η ∘ Sum.inl)).Walk v u,
        ∀ z ∈ p.support, z ∈ (exploreRun G v e (coupledY G v e η) k).cluster := by
  intro k hk
  induction k with
  | zero =>
    intro u hu
    rw [exploreRun_zero, exploreInit_cluster, Finset.mem_singleton] at hu
    subst hu
    refine ⟨.nil, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz, exploreRun_zero, exploreInit_cluster]
    exact Finset.mem_singleton_self _
  | succ k ih =>
    have hkm : k < m := hk
    let i₀ : Fin m := ⟨k, hkm⟩
    have ih' := ih (Nat.le_of_lt hkm)
    cases hq : exploreQueriedEdge G v e (coupledY G v e η) i₀ with
    | none =>
      rw [exploreRun_succ_of_queriedEdge_eq_none G v e (coupledY G v e η) hq]
      exact ih'
    | some ed =>
      obtain ⟨x, hx, y, _, hqv, hxy, hGadj⟩ :=
        exploreQueriedEdge_some_spec G v e (coupledY G v e η) hq
      have hy_out : outsideEndpoint (exploreRun G v e (coupledY G v e η) k).cluster
          (ed : Sym2 V) = y := by
        rw [exploreQueriedVertex_def, hq] at hqv
        exact Option.some.inj hqv
      have hsucc := exploreRun_succ_of_queriedEdge_eq_some G v e (coupledY G v e η) hq
      rw [hy_out] at hsucc
      cases hb : coupledY G v e η i₀
      · intro u hu
        rw [hsucc] at hu ⊢
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        exact ih' u hu
      · intro u hu
        rw [hsucc] at hu ⊢
        simp only [hb, ↓reduceIte] at hu ⊢
        rcases Finset.mem_insert.mp hu with hu_eq | huC
        · subst u
          obtain ⟨p, hp⟩ := ih' x hx
          have hω : (η ∘ Sum.inl) ⟨s(x, y), G.mem_edgeSet.mpr hGadj⟩ = true := by
            have hed_eq : (⟨s(x, y), G.mem_edgeSet.mpr hGadj⟩ : G.edgeSet) = ed :=
              Subtype.ext hxy.symm
            rw [hed_eq, Function.comp_apply,
              ← coupledY_eq_inl_of_queriedEdge_eq_some G v e η hq]
            exact hb
          refine ⟨p.concat ⟨hGadj, hω⟩, fun z hz ↦ ?_⟩
          rw [SimpleGraph.Walk.support_concat p ⟨hGadj, hω⟩, List.mem_append,
            List.mem_singleton] at hz
          rcases hz with hzp | rfl
          · exact Finset.mem_insert_of_mem (hp z hzp)
          · exact Finset.mem_insert_self _ _
        · obtain ⟨p, hp⟩ := ih' u huC
          exact ⟨p, fun z hz ↦ Finset.mem_insert_of_mem (hp z hz)⟩

/-- **Observation (Part 2a)**: Under `coupledY G v e η`, the explored cluster equals
`clusterFinset G (η ∘ Sum.inl) v` identically. -/
theorem exploreCluster_coupledY_eq_clusterFinset {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet)
    (η : (G.edgeSet ⊕ Fin m) → Bool) :
    exploreCluster G v e (coupledY G v e η) = clusterFinset G (η ∘ Sum.inl) v := by
  symm
  rw [clusterFinset_eq_iff]
  refine ⟨self_mem_exploreCluster G v e _, exploreRun_cluster_walk_in G v e η m le_rfl, ?_⟩
  intro x y hadj hx hy
  let ed : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  have hed_exp := (observation_exposed_edges G v e (coupledY G v e η)).1 hadj hx hy
  obtain ⟨i, -, hqi⟩ :=
    (mem_exploreRun_exposed_iff_exists_step G v e (coupledY G v e η) le_rfl ed).mp hed_exp
  have hcross := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e (coupledY G v e η) hqi
  have hy_not_i : y ∉ (exploreRun G v e (coupledY G v e η) i.val).cluster := fun hyi ↦
    hy (exploreRun_cluster_mono G v e (coupledY G v e η) i.isLt.le hyi)
  have hx_i : x ∈ (exploreRun G v e (coupledY G v e η) i.val).cluster := by
    rcases hcross.2 with ⟨a, ha, b, _, hab⟩
    have heq : (s(x, y) : Sym2 V) = s(a, b) := hab
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact ha
    · exact False.elim (hy_not_i ha)
  have hout := outsideEndpoint_eq_of_eq hx_i hy_not_i rfl
  have hfalse : coupledY G v e η i = false := by
    cases hval : coupledY G v e η i
    · rfl
    · exfalso
      have hsucc := exploreRun_succ_of_queriedEdge_eq_some G v e (coupledY G v e η) hqi
      have hy_succ : y ∈ (exploreRun G v e (coupledY G v e η) (i.val + 1)).cluster := by
        rw [hsucc]
        dsimp only
        rw [ite_eq_left hval]
        dsimp only [ed]
        rw [hout]
        exact Finset.mem_insert_self _ _
      exact hy (exploreRun_cluster_mono G v e (coupledY G v e η) i.isLt hy_succ)
  change (η ∘ Sum.inl) ed = false
  rw [Function.comp_apply, ← coupledY_eq_inl_of_queriedEdge_eq_some G v e η hqi]
  exact hfalse

/-- Deterministic coordinate map for a fixed `y : Fin m → Bool`, mapping step `i` to
`Sum.inl ed` if step `i` queries edge `ed`, and to `Sum.inr i` if step `i` is inactive. -/
noncomputable def exploreCoord {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (y : Fin m → Bool) (i : Fin m) : G.edgeSet ⊕ Fin m :=
  let st := exploreRun G v e y i.val
  @dite (G.edgeSet ⊕ Fin m) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
    (fun h ↦ Sum.inl (e ((crossingIndices G e st).min' h)))
    (fun _ ↦ Sum.inr i)

/-- Definitional expansion of `exploreCoord`. -/
theorem exploreCoord_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (y : Fin m → Bool) (i : Fin m) :
    exploreCoord G v e y i =
      let st := exploreRun G v e y i.val
      @dite (G.edgeSet ⊕ Fin m) (crossingIndices G e st).Nonempty (Classical.propDecidable _)
        (fun h ↦ Sum.inl (e ((crossingIndices G e st).min' h)))
        (fun _ ↦ Sum.inr i) :=
  (rfl)

/-- For every fixed `y : Fin m → Bool`, `exploreCoord G v e y` is injective. -/
theorem exploreCoord_injective {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (y : Fin m → Bool) :
    Function.Injective (exploreCoord G v e y) := by
  classical
  intro i₁ i₂ heq
  rw [exploreCoord_def, exploreCoord_def] at heq
  dsimp only at heq
  by_cases h₁ : (crossingIndices G e (exploreRun G v e y i₁.val)).Nonempty <;>
    by_cases h₂ : (crossingIndices G e (exploreRun G v e y i₂.val)).Nonempty
  · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have hq₁ : exploreQueriedEdge G v e y i₁ =
        some (e ((crossingIndices G e (exploreRun G v e y i₁.val)).min' h₁)) := by
      rw [exploreQueriedEdge_def]; dsimp only; rw [dite_eq_left h₁]
    have hq₂ : exploreQueriedEdge G v e y i₂ =
        some (e ((crossingIndices G e (exploreRun G v e y i₂.val)).min' h₂)) := by
      rw [exploreQueriedEdge_def]; dsimp only; rw [dite_eq_left h₂]
    rw [Sum.inl.inj heq] at hq₁
    exact exploreQueriedEdge_injOn G v e y hq₁ hq₂
  · rw [dite_eq_left h₁, dite_eq_right h₂] at heq; cases heq
  · rw [dite_eq_right h₁, dite_eq_left h₂] at heq; cases heq
  · rw [dite_eq_right h₁, dite_eq_right h₂] at heq; exact Sum.inr.inj heq

/-- Pointwise fiber characterization: `coupledY G v e η = y` iff `η` pulled back along
`exploreCoord G v e y` equals `y`. -/
theorem coupledY_eq_iff_precomp_exploreCoord {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (η : (G.edgeSet ⊕ Fin m) → Bool) (y : Fin m → Bool) :
    coupledY G v e η = y ↔ (fun i ↦ η (exploreCoord G v e y i)) = y := by
  classical
  constructor
  · intro h
    funext i
    have hrun : coupledRun G v e η i.val = exploreRun G v e y i.val := by
      rw [← exploreRun_coupledY_eq_coupledRun, h]
    have hpt : coupledY G v e η i = η (exploreCoord G v e y i) := by
      rw [coupledY_def, exploreCoord_def, hrun]; dsimp only; split_ifs <;> rfl
    rw [← hpt, h]
  · intro h
    have hrun : ∀ k : ℕ, k ≤ m → coupledRun G v e η k = exploreRun G v e y k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkm : k < m := hk
        have ih' := ih (Nat.le_of_lt hkm)
        let i₀ : Fin m := ⟨k, hkm⟩
        simp only [coupledRun, ite_eq_left hkm, exploreRun_succ_of_lt G v e y hkm, ih']
        by_cases hne : (crossingIndices G e (exploreRun G v e y k)).Nonempty
        · simp only [dite_eq_left hne]
          have hi_eq := congrFun h i₀
          rw [exploreCoord_def] at hi_eq
          dsimp only [i₀] at hi_eq
          rw [dite_eq_left hne] at hi_eq
          rw [hi_eq]
        · simp only [dite_eq_right hne]
          exact (exploreStep_of_not_nonempty G e (y i₀) hne).symm
    funext i
    have hpt : coupledY G v e η i = η (exploreCoord G v e y i) := by
      rw [coupledY_def, exploreCoord_def, hrun i.val (Nat.le_of_lt i.isLt)]
      dsimp only; split_ifs <;> rfl
    rw [hpt]
    exact congrFun h i

/-- `coupledY G v e` is measurable on `(G.edgeSet ⊕ Fin m) → Bool`. -/
theorem measurable_coupledY {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) :
    Measurable (coupledY G v e) := by
  have : Finite G.edgeSet := Finite.of_equiv (Fin m) e
  rw [measurableSpace_pi_bool_eq_top]
  exact measurable_from_top

/-- **Observation (Part 2b)**: Pushing `bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p` forward along
`coupledY G v e` yields `bernoulliHomMeasure (Fin m) p`. -/
theorem map_coupledY_bernoulliHomMeasure {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {m : ℕ} (e : Fin m ≃ G.edgeSet) (p : unitInterval) :
    (bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).map (coupledY G v e) =
      bernoulliHomMeasure (Fin m) p := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_coupledY G v e) (measurableSet_singleton y)]
  have hpre : coupledY G v e ⁻¹' {y} = (fun η i ↦ η (exploreCoord G v e y i)) ⁻¹' {y} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff, coupledY_eq_iff_precomp_exploreCoord]
  have hmeas : Measurable
      (fun η : (G.edgeSet ⊕ Fin m) → Bool ↦ fun i : Fin m ↦ η (exploreCoord G v e y i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (exploreCoord G v e y i)
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton y),
    SimpleGraph.map_precomp_bernoulliHomMeasure (exploreCoord_injective G v e y) p]

/-- **Observation (Part 2c)**: Every predicate `Q : Finset V → Prop` has the same probability on
`clusterFinset G ω v` under `G.bondMeasure p` and on `exploreCluster G v e Y` under
`bernoulliHomMeasure (Fin m) p`. -/
theorem explore_cluster_measureReal_eq {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (p : unitInterval) (Q : Finset V → Prop) :
    (G.bondMeasure p).real {ω | Q (clusterFinset G ω v)} =
      (bernoulliHomMeasure (Fin m) p).real {Y | Q (exploreCluster G v e Y)} := by
  have : Finite G.edgeSet := Finite.of_equiv (Fin m) e
  have hmeas_inl : Measurable (fun η : (G.edgeSet ⊕ Fin m) → Bool ↦ η ∘ Sum.inl) :=
    Measurable.of_eval fun ed ↦ measurable_pi_apply (Sum.inl ed)
  have hmap_inl :
      (bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).map (fun η ↦ η ∘ Sum.inl) = G.bondMeasure p := by
    rw [G.bondMeasure_def]
    exact SimpleGraph.map_precomp_bernoulliHomMeasure Sum.inl_injective p
  have hmQ_bond : MeasurableSet {ω : G.edgeSet → Bool | Q (clusterFinset G ω v)} := by
    rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
  have hmQ_exp : MeasurableSet {Y : Fin m → Bool | Q (exploreCluster G v e Y)} := by
    rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
  calc (G.bondMeasure p).real {ω | Q (clusterFinset G ω v)}
      = ((bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).map (fun η ↦ η ∘ Sum.inl)).real
          {ω | Q (clusterFinset G ω v)} := by rw [hmap_inl]
    _ = (bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).real
          {η | Q (clusterFinset G (η ∘ Sum.inl) v)} := by
          rw [map_measureReal_apply hmeas_inl hmQ_bond]; rfl
    _ = (bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).real
          {η | Q (exploreCluster G v e (coupledY G v e η))} := by
          congr 1; ext η
          simp only [Set.mem_ofPred_eq, exploreCluster_coupledY_eq_clusterFinset]
    _ = ((bernoulliHomMeasure (G.edgeSet ⊕ Fin m) p).map (coupledY G v e)).real
          {Y | Q (exploreCluster G v e Y)} := by
          rw [map_measureReal_apply (measurable_coupledY G v e) hmQ_exp]; rfl
    _ = (bernoulliHomMeasure (Fin m) p).real {Y | Q (exploreCluster G v e Y)} := by
          rw [map_coupledY_bernoulliHomMeasure G v e p]

end ExplorationObservation

/-! ### 3. Query Weight Sums and Component Tail Bounds (`lemma:component_of_a_vertex`) -/

section ComponentTailBounds

/-- Query weight `q_i(Y)` at step `i : Fin m`: equals `w y_i` if step `i` queries an unexposed
crossing edge with outside endpoint `y_i`, and `0` otherwise. -/
noncomputable def exploreWeightQuery {V : Type*} [DecidableEq V] (w : V → ℝ)
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool)
    (i : Fin m) : ℝ :=
  match exploreQueriedVertex G v e Y i with
  | some y => w y
  | none => 0

/-- Definitional expansion of `exploreWeightQuery`. -/
theorem exploreWeightQuery_def {V : Type*} [DecidableEq V] (w : V → ℝ) (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) :
    exploreWeightQuery w G v e Y i =
      match exploreQueriedVertex G v e Y i with
      | some y => w y
      | none => 0 :=
  (rfl)

/-- If `w` takes values in `[0, 1]`, then `exploreWeightQuery w G v e Y i ∈ [0, 1]`. -/
theorem exploreWeightQuery_mem_Icc {V : Type*} [DecidableEq V] {w : V → ℝ}
    (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) (G : SimpleGraph V) (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) (i : Fin m) :
    exploreWeightQuery w G v e Y i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exploreWeightQuery_def]
  cases exploreQueriedVertex G v e Y i
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hw _

/-- Query weight `exploreWeightQuery w G v e Y i` depends only on `Y j` for `j.val < i.val`. -/
theorem exploreWeightQuery_congr_prefix {V : Type*} [DecidableEq V] (w : V → ℝ)
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) {Y₁ Y₂ : Fin m → Bool}
    {i : Fin m} (h : ∀ j : Fin m, j.val < i.val → Y₁ j = Y₂ j) :
    exploreWeightQuery w G v e Y₁ i = exploreWeightQuery w G v e Y₂ i := by
  rw [exploreWeightQuery_def, exploreWeightQuery_def, exploreQueriedVertex_congr_prefix G v e h]

private lemma weightSum_exploreRun_eq {V : Type*} [DecidableEq V] (w : V → ℝ) (G : SimpleGraph V)
    (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    ∀ k : ℕ, k ≤ m →
      weightSum w (exploreRun G v e Y k).cluster =
        w v + ∑ i : Fin m, if i.val < k then
          (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    let i₀ : Fin m := ⟨k, hkm⟩
    have hsplit :
        (∑ i : Fin m, if i.val < k + 1 then
          (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) =
          (∑ i : Fin m, if i.val < k then
            (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) +
            (if Y i₀ then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i₀ := by
      have hpt : ∀ i : Fin m,
          (if i.val < k + 1 then
            (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) =
            (if i.val < k then
              (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) +
              (if i = i₀ then
                (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : i.val ≠ k := fun heq ↦ hi (Fin.ext heq)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [hi, hiff]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit]
    have ih' := ih (Nat.le_of_lt hkm)
    cases hq : exploreQueriedEdge G v e Y i₀ with
    | none =>
      have hqv : exploreQueriedVertex G v e Y i₀ = none := by simp [exploreQueriedVertex_def, hq]
      have hqw : exploreWeightQuery w G v e Y i₀ = 0 := by simp [exploreWeightQuery_def, hqv]
      rw [exploreRun_succ_of_queriedEdge_eq_none G v e Y hq, ih', hqw, mul_zero, add_zero]
    | some ed =>
      obtain ⟨_, _, y, hy_not, hqv, _, _⟩ := exploreQueriedEdge_some_spec G v e Y hq
      have hqw : exploreWeightQuery w G v e Y i₀ = w y := by rw [exploreWeightQuery_def, hqv]
      have hy_out : outsideEndpoint (exploreRun G v e Y k).cluster (ed : Sym2 V) = y := by
        rw [exploreQueriedVertex_def, hq] at hqv; exact Option.some.inj hqv
      have hsucc := exploreRun_succ_of_queriedEdge_eq_some G v e Y hq
      rw [hy_out] at hsucc
      rw [hsucc, hqw]
      cases hyi : Y i₀ <;> dsimp only [i₀] at *
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        exact ih'
      · simp only [↓reduceIte, one_mul, weightSum_insert w hy_not, ih']
        ring

/-- Exact weight of the `yes`-queries: `∑ i, Y_i * q_i = w(C_m) - w(v)`. -/
theorem sum_ite_mul_exploreWeightQuery {V : Type*} [DecidableEq V] (w : V → ℝ)
    (G : SimpleGraph V) (v : V) {m : ℕ} (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    ∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i =
      weightSum w (exploreCluster G v e Y) - w v := by
  have h := weightSum_exploreRun_eq w G v e Y m le_rfl
  have hfull :
      (∑ i : Fin m, if i.val < m then
        (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i else 0) =
        ∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * exploreWeightQuery w G v e Y i :=
    Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.isLt
  rw [hfull] at h
  rw [exploreCluster_def]
  linarith

/-- Total queried weight is at most `∑ x ∈ C_m, ∑ y ∈ N(x), w(y)`. -/
theorem sum_exploreWeightQuery_le_sum_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    ∑ i : Fin m, exploreWeightQuery w G v e Y i ≤
      ∑ x ∈ exploreCluster G v e Y, ∑ y ∈ G.neighborFinset x, w y := by
  classical
  let C_m := exploreCluster G v e Y
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ (exploreQueriedEdge G v e Y i).isSome
  have hsub_sum :
      ∑ i : Fin m, exploreWeightQuery w G v e Y i = ∑ i ∈ A, exploreWeightQuery w G v e Y i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ (exploreQueriedEdge G v e Y i).isSome)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (exploreQueriedEdge G v e Y i).isSome),
          exploreWeightQuery w G v e Y i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne := (Finset.mem_filter.mp hi).2
      have hnone : exploreQueriedEdge G v e Y i = none := by
        cases hq : exploreQueriedEdge G v e Y i
        · rfl
        · simp [hq] at hne
      simp [exploreWeightQuery_def, exploreQueriedVertex_def, hnone]
    rw [hzero, add_zero]
  let ψ : Fin m → Σ _ : V, V := fun i ↦
    if hi : (exploreQueriedEdge G v e Y i).isSome then
      let ed := (exploreQueriedEdge G v e Y i).get hi
      let hsp := exploreQueriedEdge_some_spec G v e Y (Option.some_get hi).symm
      ⟨Classical.choose hsp, outsideEndpoint (exploreRun G v e Y i.val).cluster (ed : Sym2 V)⟩
    else ⟨v, v⟩
  have hψ_mem : ∀ i ∈ A, ψ i ∈ C_m.sigma fun x ↦ G.neighborFinset x := by
    intro i hi
    have his : (exploreQueriedEdge G v e Y i).isSome := (Finset.mem_filter.mp hi).2
    simp only [ψ, dite_eq_left his]
    have hsp := Classical.choose_spec
      (exploreQueriedEdge_some_spec G v e Y (Option.some_get his).symm)
    obtain ⟨y, _, hqv, hed, hadj⟩ := hsp.2
    have hy_eq : outsideEndpoint (exploreRun G v e Y i.val).cluster
        ((exploreQueriedEdge G v e Y i).get his : Sym2 V) = y := by
      rw [exploreQueriedVertex_def, ← Option.some_get his] at hqv; exact Option.some.inj hqv
    rw [hy_eq]
    exact Finset.mem_sigma.mpr
      ⟨exploreRun_cluster_mono G v e Y i.isLt.le hsp.1, (G.mem_neighborFinset _ _).mpr hadj⟩
  have hψ_inj : Set.InjOn ψ A := by
    intro i₁ hi₁ i₂ hi₂ hpeq
    have his₁ : (exploreQueriedEdge G v e Y i₁).isSome := (Finset.mem_filter.mp hi₁).2
    have his₂ : (exploreQueriedEdge G v e Y i₂).isSome := (Finset.mem_filter.mp hi₂).2
    have hsp₁ := Classical.choose_spec
      (exploreQueriedEdge_some_spec G v e Y (Option.some_get his₁).symm)
    have hsp₂ := Classical.choose_spec
      (exploreQueriedEdge_some_spec G v e Y (Option.some_get his₂).symm)
    obtain ⟨y₁, _, hqv₁, hed₁, _⟩ := hsp₁.2
    obtain ⟨y₂, _, hqv₂, hed₂, _⟩ := hsp₂.2
    have hy₁ : outsideEndpoint (exploreRun G v e Y i₁.val).cluster
        ((exploreQueriedEdge G v e Y i₁).get his₁ : Sym2 V) = y₁ := by
      rw [exploreQueriedVertex_def, ← Option.some_get his₁] at hqv₁; exact Option.some.inj hqv₁
    have hy₂ : outsideEndpoint (exploreRun G v e Y i₂.val).cluster
        ((exploreQueriedEdge G v e Y i₂).get his₂ : Sym2 V) = y₂ := by
      rw [exploreQueriedVertex_def, ← Option.some_get his₂] at hqv₂; exact Option.some.inj hqv₂
    simp only [ψ, dite_eq_left his₁, dite_eq_left his₂] at hpeq
    have hfst := congrArg Sigma.fst hpeq
    have hsnd : y₁ = y₂ := by have := congrArg Sigma.snd hpeq; simpa only [hy₁, hy₂] using this
    have hed_eq : (exploreQueriedEdge G v e Y i₁).get his₁ =
        (exploreQueriedEdge G v e Y i₂).get his₂ := by
      apply Subtype.ext; rw [hed₁, hed₂]; dsimp only at hfst; rw [hfst, hsnd]
    exact exploreQueriedEdge_injOn G v e Y (Option.some_get his₁).symm
      (hed_eq ▸ (Option.some_get his₂).symm)
  have hψ_val : ∀ i ∈ A, exploreWeightQuery w G v e Y i = w (ψ i).2 := by
    intro i hi
    have his : (exploreQueriedEdge G v e Y i).isSome := (Finset.mem_filter.mp hi).2
    have hqv : exploreQueriedVertex G v e Y i = some (ψ i).2 := by
      rw [exploreQueriedVertex_def, ← Option.some_get his]
      simp only [ψ, dite_eq_left his]
    rw [exploreWeightQuery_def, hqv]
  calc ∑ i : Fin m, exploreWeightQuery w G v e Y i
      = ∑ i ∈ A, exploreWeightQuery w G v e Y i := hsub_sum
    _ = ∑ i ∈ A, w (ψ i).2 := Finset.sum_congr rfl hψ_val
    _ = ∑ p ∈ A.image ψ, w p.2 :=
          (Finset.sum_image (f := fun p : Σ _ : V, V ↦ w p.2) hψ_inj).symm
    _ ≤ ∑ p ∈ C_m.sigma (fun x ↦ G.neighborFinset x), w p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact hψ_mem i hi)
            (fun p _ _ ↦ hw p.2)
    _ = ∑ x ∈ C_m, ∑ y ∈ G.neighborFinset x, w y :=
          (Finset.sum_sigma' C_m (fun x ↦ G.neighborFinset x) (fun _ y ↦ w y)).symm

/-- Total weight on boundary edges `E(C_m, V \ C_m)` is at most the total queried weight. -/
theorem sum_boundary_le_sum_exploreWeightQuery {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (Y : Fin m → Bool) :
    ∑ x ∈ exploreCluster G v e Y, ∑ y ∈ G.neighborFinset x with y ∉ exploreCluster G v e Y, w y ≤
      ∑ i : Fin m, exploreWeightQuery w G v e Y i := by
  classical
  by_cases hm : 0 < m
  · let C_m := exploreCluster G v e Y
    let B_pairs : Finset (Σ _ : V, V) :=
      C_m.sigma fun x ↦ (G.neighborFinset x).filter fun y ↦ y ∉ C_m
    let φ : (Σ _ : V, V) → Fin m := fun p ↦
      if hp : p ∈ B_pairs then
        let hxC := (Finset.mem_sigma.mp hp).1
        let hyf := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        let hadj := (G.mem_neighborFinset p.1 p.2).mp hyf.1
        let ed : G.edgeSet := ⟨s(p.1, p.2), G.mem_edgeSet.mpr hadj⟩
        let hexp := (observation_exposed_edges G v e Y).1 hadj hxC hyf.2
        Classical.choose ((mem_exploreRun_exposed_iff_exists_step G v e Y le_rfl ed).mp hexp)
      else ⟨0, hm⟩
    have hstep : ∀ p (hp : p ∈ B_pairs),
        exploreQueriedEdge G v e Y (φ p) =
          some ⟨s(p.1, p.2), G.mem_edgeSet.mpr
            ((G.mem_neighborFinset p.1 p.2).mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1)⟩ := fun p hp ↦ by
      simp only [φ, dite_eq_left hp]
      exact (Classical.choose_spec ((mem_exploreRun_exposed_iff_exists_step G v e Y le_rfl _).mp
        ((observation_exposed_edges G v e Y).1
          ((G.mem_neighborFinset p.1 p.2).mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1)
          (Finset.mem_sigma.mp hp).1
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2))).2
    have hφ_inj : Set.InjOn φ B_pairs := by
      intro p₁ hp₁ p₂ hp₂ hfeq
      have h₁ := hstep p₁ hp₁
      have h₂ := hstep p₂ hp₂
      rw [hfeq] at h₁
      rw [h₁] at h₂
      have hed_sym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val (Option.some.inj h₂)
      obtain ⟨h1, h2⟩ := eq_of_crossing_eq
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2 hed_sym.symm
        (Finset.mem_sigma.mp hp₂).1 rfl
      cases p₁; cases p₂; simp only at h1 h2; subst h1 h2; rfl
    have hφ_val : ∀ p ∈ B_pairs, w p.2 = exploreWeightQuery w G v e Y (φ p) := by
      intro p hp
      have hp_mem := Finset.mem_sigma.mp hp
      have hy_not_m : p.2 ∉ C_m := (Finset.mem_filter.mp hp_mem.2).2
      have hq := hstep p hp
      let ed : G.edgeSet := ⟨s(p.1, p.2), G.mem_edgeSet.mpr
        ((G.mem_neighborFinset p.1 p.2).mp (Finset.mem_filter.mp hp_mem.2).1)⟩
      have hcross := isCrossingEdge_of_exploreQueriedEdge_eq_some G v e Y hq
      have hy_not_i : p.2 ∉ (exploreRun G v e Y (φ p).val).cluster := fun hyi ↦
        hy_not_m (exploreRun_cluster_mono G v e Y (φ p).isLt.le hyi)
      have hx_i : p.1 ∈ (exploreRun G v e Y (φ p).val).cluster := by
        rcases hcross.2 with ⟨a, ha, b, _, hab⟩
        have heq : (s(p.1, p.2) : Sym2 V) = s(a, b) := hab
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact ha
        · exact False.elim (hy_not_i ha)
      have hout := outsideEndpoint_eq_of_eq hx_i hy_not_i (rfl : (ed : Sym2 V) = s(p.1, p.2))
      have hqv : exploreQueriedVertex G v e Y (φ p) = some p.2 := by
        rw [exploreQueriedVertex_def, hq]; exact congrArg some hout
      rw [exploreWeightQuery_def, hqv]
    have hqw_nn : ∀ i : Fin m, 0 ≤ exploreWeightQuery w G v e Y i := fun i ↦ by
      rw [exploreWeightQuery_def]
      cases exploreQueriedVertex G v e Y i
      · exact le_rfl
      · exact hw _
    calc ∑ x ∈ C_m, ∑ y ∈ G.neighborFinset x with y ∉ C_m, w y
        = ∑ p ∈ B_pairs, w p.2 :=
            Finset.sum_sigma' C_m (fun x ↦ (G.neighborFinset x).filter fun y ↦ y ∉ C_m)
              (fun _ y ↦ w y)
      _ = ∑ p ∈ B_pairs, exploreWeightQuery w G v e Y (φ p) := Finset.sum_congr rfl hφ_val
      _ = ∑ i ∈ B_pairs.image φ, exploreWeightQuery w G v e Y i := (Finset.sum_image hφ_inj).symm
      _ ≤ ∑ i : Fin m, exploreWeightQuery w G v e Y i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hqw_nn i
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    have hempty : ∀ x : V, G.neighborFinset x = ∅ := fun x ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact Fin.elim0 (e.symm ⟨s(x, y), G.mem_edgeSet.mpr ((G.mem_neighborFinset x y).mp hy)⟩)
    simp [hempty]

/-- **Lemma (`lemma:component_of_a_vertex`, Part (a))**: Subcritical weight-tail estimate. -/
theorem subcritical_cluster_weight_tail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlam : 0 < lam) {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    {p : unitInterval} (hp : (p : ℝ) ≤ (1 - ε) / lam)
    (heig : ∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ lam * w x) (v : V) (C : ℝ) :
    (G.bondMeasure p).real {ω | C ≤ weightSum w (clusterFinset G ω v)} ≤
      Real.exp (1 - ε ^ 2 * C / 4) := by
  classical
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  let e : Fin m ≃ G.edgeSet := e₀.symm
  rw [explore_cluster_measureReal_eq G v e p (fun S ↦ C ≤ weightSum w S)]
  let q : Fin m → (Fin m → Bool) → ℝ := fun i Y ↦ exploreWeightQuery w G v e Y i
  let a : ℝ := ε / 2
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 2 := by dsimp only [a]; linarith
  have htail := bernoulliHomMeasure_tail_bound_upper (m := m) (p := p) (a := a) (q := q)
    ha0 ha1 (fun _ _ _ h ↦ exploreWeightQuery_congr_prefix w G v e h)
    (fun i Y ↦ exploreWeightQuery_mem_Icc hw G v e Y i) (ε ^ 2 * C / 4 - 1)
  have hsub : {Y : Fin m → Bool | C ≤ weightSum w (exploreCluster G v e Y)} ⊆
      {Y : Fin m → Bool | ε ^ 2 * C / 4 - 1 ≤
        ∑ i : Fin m, (a * (if Y i then (1 : ℝ) else 0) * q i Y -
          (p : ℝ) * a * (1 + a) * q i Y)} := by
    intro Y hY
    dsimp only [Set.mem_ofPred_eq] at hY ⊢
    let C_m := exploreCluster G v e Y
    have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).1
    have hyes : weightSum w C_m - 1 ≤ ∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y := by
      rw [sum_ite_mul_exploreWeightQuery]; linarith [(hw v).2]
    have htot : ∑ i : Fin m, q i Y ≤ lam * weightSum w C_m := calc
      ∑ i : Fin m, q i Y ≤ ∑ x ∈ C_m, ∑ y ∈ G.neighborFinset x, w y :=
        sum_exploreWeightQuery_le_sum_neighbor hw_nn G v e Y
      _ ≤ ∑ x ∈ C_m, lam * w x := Finset.sum_le_sum fun x _ ↦ heig x
      _ = lam * weightSum w C_m := by rw [← Finset.mul_sum, weightSum_def]
    have hsum_eq :
        ∑ i : Fin m, (a * (if Y i then (1 : ℝ) else 0) * q i Y -
          (p : ℝ) * a * (1 + a) * q i Y) =
          a * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y) -
            (p : ℝ) * a * (1 + a) * (∑ i : Fin m, q i Y) := by
      simp_rw [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hpa_nn : 0 ≤ (p : ℝ) * a * (1 + a) := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1; positivity
    have hplam : (p : ℝ) * lam ≤ 1 - ε := by
      have hmul := mul_le_mul_of_nonneg_right hp hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
    have hwC_nn : 0 ≤ weightSum w C_m := weightSum_nonneg fun x _ ↦ hw_nn x
    have hcoef_le : ε ^ 2 / 4 ≤ a - (p : ℝ) * lam * a * (1 + a) := by
      have h1 : (p : ℝ) * lam * (a * (1 + a)) ≤ (1 - ε) * (a * (1 + a)) :=
        mul_le_mul_of_nonneg_right hplam (by positivity)
      have h2 : a - (1 - ε) * (a * (1 + a)) = ε ^ 2 / 4 + ε ^ 3 / 4 := by simp only [a]; ring
      have h3 : 0 ≤ ε ^ 3 / 4 := by positivity
      linarith [show (p : ℝ) * lam * a * (1 + a) = (p : ℝ) * lam * (a * (1 + a)) by ring]
    have hC_mul : ε ^ 2 * C / 4 ≤ ε ^ 2 / 4 * weightSum w C_m := by
      have := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ ε ^ 2 / 4 by positivity)
      linarith
    have hcoef_mul := mul_le_mul_of_nonneg_right hcoef_le hwC_nn
    have ha_le : a ≤ 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hyes ha0
    have h2 := mul_le_mul_of_nonneg_left htot hpa_nn
    calc ε ^ 2 * C / 4 - 1
        ≤ ε ^ 2 / 4 * weightSum w C_m - a := by linarith
      _ ≤ (a - (p : ℝ) * lam * a * (1 + a)) * weightSum w C_m - a := by linarith
      _ = a * (weightSum w C_m - 1) - (p : ℝ) * a * (1 + a) * (lam * weightSum w C_m) := by ring
      _ ≤ a * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y) -
            (p : ℝ) * a * (1 + a) * (∑ i : Fin m, q i Y) := by linarith
      _ = ∑ i : Fin m, (a * (if Y i then (1 : ℝ) else 0) * q i Y -
            (p : ℝ) * a * (1 + a) * q i Y) := hsum_eq.symm
  have hmono := (measureReal_mono hsub).trans htail
  rwa [show -(ε ^ 2 * C / 4 - 1) = 1 - ε ^ 2 * C / 4 by ring] at hmono

/-- **Lemma (`lemma:component_of_a_vertex`, Part (b))**: Supercritical weight-tail estimate with
`γ = ε / 6`. -/
theorem supercritical_cluster_weight_tail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlam : 0 < lam) {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    {p : unitInterval} (hp : (1 + ε) / lam ≤ (p : ℝ))
    (heig : ∀ x, lam * w x ≤ ∑ y ∈ G.neighborFinset x, w y) (v : V) (C : ℝ) :
    (G.bondMeasure p).real
        {ω | ((clusterFinset G ω v).card : ℝ) ≤ (ε / 6) * lam ∧
          C ≤ weightSum w (clusterFinset G ω v)} ≤
      Real.exp (-ε ^ 2 * C / 18) := by
  classical
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  let e : Fin m ≃ G.edgeSet := e₀.symm
  rw [explore_cluster_measureReal_eq G v e p
    (fun S ↦ (S.card : ℝ) ≤ (ε / 6) * lam ∧ C ≤ weightSum w S)]
  let q : Fin m → (Fin m → Bool) → ℝ := fun i Y ↦ exploreWeightQuery w G v e Y i
  let γ : ℝ := ε / 6
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; linarith
  have htail := bernoulliHomMeasure_tail_bound_lower (m := m) (p := p) (a := γ) (q := q)
    hγ0.le (fun _ _ _ h ↦ exploreWeightQuery_congr_prefix w G v e h)
    (fun i Y ↦ exploreWeightQuery_mem_Icc hw G v e Y i) (ε ^ 2 * C / 18)
  have hsub :
      {Y : Fin m → Bool | ((exploreCluster G v e Y).card : ℝ) ≤ γ * lam ∧
          C ≤ weightSum w (exploreCluster G v e Y)} ⊆
        {Y : Fin m → Bool |
          ∑ i : Fin m, (γ * (if Y i then (1 : ℝ) else 0) * q i Y -
            (p : ℝ) * γ * (1 - γ) * q i Y) ≤ -(ε ^ 2 * C / 18)} := by
    intro Y ⟨hcard, hwt⟩
    dsimp only [Set.mem_ofPred_eq] at hcard hwt ⊢
    let C_m := exploreCluster G v e Y
    have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).1
    have hyes : ∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y ≤ weightSum w C_m := by
      rw [sum_ite_mul_exploreWeightQuery]; linarith [hw_nn v]
    have htot : (1 - γ) * lam * weightSum w C_m ≤ ∑ i : Fin m, q i Y :=
      (small_sets_expand_weight G hγ0 hγ1 hlam hw heig hcard).trans
        (sum_boundary_le_sum_exploreWeightQuery hw_nn G v e Y)
    have hsum_eq :
        ∑ i : Fin m, (γ * (if Y i then (1 : ℝ) else 0) * q i Y -
          (p : ℝ) * γ * (1 - γ) * q i Y) =
          γ * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y) -
            (p : ℝ) * γ * (1 - γ) * (∑ i : Fin m, q i Y) := by
      simp_rw [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hpγ_nn : 0 ≤ (p : ℝ) * γ * (1 - γ) := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have h1γ : 0 ≤ 1 - γ := by linarith
      positivity
    have hplam : 1 + ε ≤ (p : ℝ) * lam := by
      have hmul := mul_le_mul_of_nonneg_right hp hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
    have hwC_nn : 0 ≤ weightSum w C_m := weightSum_nonneg fun x _ ↦ hw_nn x
    have hplam_term : (1 + ε) * (1 - γ) ^ 2 ≤ (p : ℝ) * lam * (1 - γ) ^ 2 :=
      mul_le_mul_of_nonneg_right hplam (sq_nonneg _)
    have hpoly : 1 - (1 + ε) * (1 - γ) ^ 2 ≤ -ε / 3 := by
      have hid : 1 - (1 + ε) * (1 - γ) ^ 2 + ε / 3 = -(ε * (12 - 11 * ε + ε ^ 2) / 36) := by
        simp only [γ]; ring
      have hlin : 0 ≤ 12 - 11 * ε + ε ^ 2 := by linarith [sq_nonneg ε]
      have hnn : 0 ≤ ε * (12 - 11 * ε + ε ^ 2) / 36 := by positivity
      linarith
    have hcoef_le : γ * (1 - (p : ℝ) * lam * (1 - γ) ^ 2) ≤ -(ε ^ 2 / 18) := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - (p : ℝ) * lam * (1 - γ) ^ 2 ≤ -ε / 3 by
        linarith) hγ0.le
      have h3 : γ * (-ε / 3) = -(ε ^ 2 / 18) := by simp only [γ]; ring
      linarith
    have hC_mul : -(ε ^ 2 / 18) * weightSum w C_m ≤ -(ε ^ 2 * C / 18) := by
      have hmul := mul_le_mul_of_nonneg_left hwt (show (0 : ℝ) ≤ ε ^ 2 / 18 by positivity)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hyes hγ0.le
    have h2 := mul_le_mul_of_nonneg_left htot hpγ_nn
    calc ∑ i : Fin m, (γ * (if Y i then (1 : ℝ) else 0) * q i Y -
            (p : ℝ) * γ * (1 - γ) * q i Y)
        = γ * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q i Y) -
            (p : ℝ) * γ * (1 - γ) * (∑ i : Fin m, q i Y) := hsum_eq
      _ ≤ γ * weightSum w C_m - (p : ℝ) * γ * (1 - γ) * ((1 - γ) * lam * weightSum w C_m) := by
            linarith
      _ = γ * (1 - (p : ℝ) * lam * (1 - γ) ^ 2) * weightSum w C_m := by ring
      _ ≤ -(ε ^ 2 / 18) * weightSum w C_m := mul_le_mul_of_nonneg_right hcoef_le hwC_nn
      _ ≤ -(ε ^ 2 * C / 18) := hC_mul
  have hmono := (measureReal_mono hsub).trans htail
  rwa [show -(ε ^ 2 * C / 18) = -ε ^ 2 * C / 18 by ring] at hmono

/-- **Lemma (`lemma:component_of_a_vertex`, Part (c))**: Degree-sum tail estimate on small clusters.
-/
theorem cluster_degree_sum_tail {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (v : V) {k : ℝ} (hk : 6 ≤ k) :
    (G.bondMeasure p).real
        {ω | ((clusterFinset G ω v).card : ℝ) ≤ (p : ℝ)⁻¹ ∧
          k * (p : ℝ)⁻¹ ^ 2 ≤ ∑ x ∈ clusterFinset G ω v, (G.degree x : ℝ)} ≤
      Real.exp (-k / (8 * (p : ℝ))) := by
  classical
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  let e : Fin m ≃ G.edgeSet := e₀.symm
  rw [explore_cluster_measureReal_eq G v e p
    (fun S ↦ (S.card : ℝ) ≤ (p : ℝ)⁻¹ ∧ k * (p : ℝ)⁻¹ ^ 2 ≤ ∑ x ∈ S, (G.degree x : ℝ))]
  let w₁ : V → ℝ := fun _ ↦ 1
  let q' : Fin m → (Fin m → Bool) → ℝ := fun i Y ↦ exploreWeightQuery w₁ G v e Y i
  have htail := bernoulliHomMeasure_tail_bound_lower (m := m) (p := p) (a := 1 / 2) (q := q')
    (by norm_num) (fun _ _ _ h ↦ exploreWeightQuery_congr_prefix w₁ G v e h)
    (fun i Y ↦ exploreWeightQuery_mem_Icc (w := w₁) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) G v e Y i)
    (k / (8 * (p : ℝ)))
  have hsub :
      {Y : Fin m → Bool | ((exploreCluster G v e Y).card : ℝ) ≤ (p : ℝ)⁻¹ ∧
          k * (p : ℝ)⁻¹ ^ 2 ≤ ∑ x ∈ exploreCluster G v e Y, (G.degree x : ℝ)} ⊆
        {Y : Fin m → Bool |
          ∑ i : Fin m, ((1 / 2 : ℝ) * (if Y i then (1 : ℝ) else 0) * q' i Y -
            (p : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * q' i Y) ≤ -(k / (8 * (p : ℝ)))} := by
    intro Y ⟨hcard, hdeg⟩
    dsimp only [Set.mem_ofPred_eq] at hcard hdeg ⊢
    let C_m := exploreCluster G v e Y
    have hw_nn : ∀ x : V, 0 ≤ w₁ x := fun _ ↦ zero_le_one
    have hyes : ∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q' i Y ≤ (C_m.card : ℝ) := by
      rw [sum_ite_mul_exploreWeightQuery]
      have hwc : weightSum w₁ C_m = (C_m.card : ℝ) := by simp [weightSum_def, w₁]
      linarith [hwc]
    have hpt_bd : ∀ x ∈ C_m, (G.degree x : ℝ) - (C_m.card : ℝ) ≤
        ∑ y ∈ G.neighborFinset x with y ∉ C_m, w₁ y := by
      intro x _
      have hsplit :
          ((G.neighborFinset x).filter (fun y ↦ y ∉ C_m)).card +
            ((G.neighborFinset x).filter (fun y ↦ y ∈ C_m)).card = (G.neighborFinset x).card := by
        simpa [not_not] using Finset.card_filter_add_card_filter_not
          (s := G.neighborFinset x) (fun y ↦ y ∉ C_m)
      have hcap : ((G.neighborFinset x).filter (fun y ↦ y ∈ C_m)).card ≤ C_m.card :=
        Finset.card_le_card fun y hy ↦ (Finset.mem_filter.mp hy).2
      have hnat : G.degree x ≤ ((G.neighborFinset x).filter (fun y ↦ y ∉ C_m)).card + C_m.card := by
        rw [← G.card_neighborFinset_eq_degree, ← hsplit]
        exact Nat.add_le_add_left hcap _
      have hreal : (G.degree x : ℝ) ≤
          (((G.neighborFinset x).filter (fun y ↦ y ∉ C_m)).card : ℝ) + (C_m.card : ℝ) := by
        exact_mod_cast hnat
      simpa [w₁] using sub_le_iff_le_add.mpr hreal
    have hbd_sum : (∑ x ∈ C_m, (G.degree x : ℝ)) - (C_m.card : ℝ) ^ 2 ≤ ∑ i : Fin m, q' i Y := by
      have h1 : (∑ x ∈ C_m, (G.degree x : ℝ)) - (C_m.card : ℝ) ^ 2 =
          ∑ x ∈ C_m, ((G.degree x : ℝ) - (C_m.card : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sq]
      calc (∑ x ∈ C_m, (G.degree x : ℝ)) - (C_m.card : ℝ) ^ 2
          = ∑ x ∈ C_m, ((G.degree x : ℝ) - (C_m.card : ℝ)) := h1
        _ ≤ ∑ x ∈ C_m, ∑ y ∈ G.neighborFinset x with y ∉ C_m, w₁ y := Finset.sum_le_sum hpt_bd
        _ ≤ ∑ i : Fin m, q' i Y := sum_boundary_le_sum_exploreWeightQuery hw_nn G v e Y
    have hcard_sq : (C_m.card : ℝ) ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    have htot : (k - 1) * (p : ℝ)⁻¹ ^ 2 ≤ ∑ i : Fin m, q' i Y := by linarith
    have hsum_eq :
        ∑ i : Fin m, ((1 / 2 : ℝ) * (if Y i then (1 : ℝ) else 0) * q' i Y -
          (p : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * q' i Y) =
          (1 / 2 : ℝ) * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q' i Y) -
            ((p : ℝ) / 4) * (∑ i : Fin m, q' i Y) := by
      have hsimp : ∀ i : Fin m,
          (1 / 2 : ℝ) * (if Y i then (1 : ℝ) else 0) * q' i Y -
            (p : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * q' i Y =
            (1 / 2 : ℝ) * ((if Y i then (1 : ℝ) else 0) * q' i Y) - ((p : ℝ) / 4) * q' i Y :=
        fun i ↦ by ring
      simp_rw [hsimp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
    have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := (inv_pos.mpr hp0).le
    have hp_cancel : ((p : ℝ) / 4) * ((k - 1) * (p : ℝ)⁻¹ ^ 2) = (k - 1) / 4 * (p : ℝ)⁻¹ := by
      field_simp
    have hfinal : (1 / 2 : ℝ) * (p : ℝ)⁻¹ - (k - 1) / 4 * (p : ℝ)⁻¹ ≤ -(k / (8 * (p : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) - (k - 1) / 4 ≤ -(k / 8) by
        linarith) hp_inv_nn
      have hlhs : ((1 / 2 : ℝ) - (k - 1) / 4) * (p : ℝ)⁻¹ =
          (1 / 2 : ℝ) * (p : ℝ)⁻¹ - (k - 1) / 4 * (p : ℝ)⁻¹ := by ring
      have hrhs : (-(k / 8)) * (p : ℝ)⁻¹ = -(k / (8 * (p : ℝ))) := by field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_left (hyes.trans hcard) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ (p : ℝ) / 4 by positivity)
    calc ∑ i : Fin m, ((1 / 2 : ℝ) * (if Y i then (1 : ℝ) else 0) * q' i Y -
            (p : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * q' i Y)
        = (1 / 2 : ℝ) * (∑ i : Fin m, (if Y i then (1 : ℝ) else 0) * q' i Y) -
            ((p : ℝ) / 4) * (∑ i : Fin m, q' i Y) := hsum_eq
      _ ≤ (1 / 2 : ℝ) * (p : ℝ)⁻¹ - ((p : ℝ) / 4) * ((k - 1) * (p : ℝ)⁻¹ ^ 2) := by linarith
      _ = (1 / 2 : ℝ) * (p : ℝ)⁻¹ - (k - 1) / 4 * (p : ℝ)⁻¹ := by rw [hp_cancel]
      _ ≤ -(k / (8 * (p : ℝ))) := hfinal
  have hmono := (measureReal_mono hsub).trans htail
  rwa [show -(k / (8 * (p : ℝ))) = -k / (8 * (p : ℝ)) by ring] at hmono

/-- **Lemma (`lemma:component_of_a_vertex`)**: For every `0 < ε ≤ 1`, there exists `γ > 0`
(specifically `γ = ε / 6`) bundling the subcritical weight tail (a), supercritical weight tail
(b), and small-cluster degree-sum tail (c). -/
theorem component_of_a_vertex.{u} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ γ > 0, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {lam : ℝ} (_hlam : 0 < lam) {w : V → ℝ}
      (_hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) {p : unitInterval} (_hp0 : 0 < (p : ℝ)) (v : V),
      (((p : ℝ) ≤ (1 - ε) / lam) →
        (∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ lam * w x) →
        ∀ {C : ℝ}, 0 ≤ C →
          (G.bondMeasure p).real {ω | C ≤ weightSum w (clusterFinset G ω v)} ≤
            Real.exp (1 - ε ^ 2 * C / 4)) ∧
      (((1 + ε) / lam ≤ (p : ℝ)) →
        (∀ x, lam * w x ≤ ∑ y ∈ G.neighborFinset x, w y) →
        ∀ {C : ℝ}, 0 ≤ C →
          (G.bondMeasure p).real
              {ω | ((clusterFinset G ω v).card : ℝ) ≤ γ * lam ∧
                C ≤ weightSum w (clusterFinset G ω v)} ≤
            Real.exp (-ε ^ 2 * C / 18)) ∧
      (∀ {k : ℝ}, 6 ≤ k →
        (G.bondMeasure p).real
            {ω | ((clusterFinset G ω v).card : ℝ) ≤ (p : ℝ)⁻¹ ∧
              k * (p : ℝ)⁻¹ ^ 2 ≤ ∑ x ∈ clusterFinset G ω v, (G.degree x : ℝ)} ≤
          Real.exp (-k / (8 * (p : ℝ)))) :=
  ⟨ε / 6, by positivity, fun {V} [Fintype V] G _ {lam} hlam {w} hw {p} hp0 v ↦
    ⟨fun hp heig C _ ↦ subcritical_cluster_weight_tail G hε0 hε1 hlam hw hp heig v C,
     fun hp heig C _ ↦ supercritical_cluster_weight_tail G hε0 hε1 hlam hw hp heig v C,
     fun hk ↦ cluster_degree_sum_tail G hp0 v hk⟩⟩

end ComponentTailBounds

end Papers.arxiv_2608_19145
