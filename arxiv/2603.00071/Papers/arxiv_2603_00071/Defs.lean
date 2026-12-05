module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Generalized Heron–Waist Problem: Core Types and Problem Definitions

Core definitions, accessors, objective functional, nondegeneracy, interaction graph,
connectivity terminology (I)–(IV), and general position for the Generalized Heron–Waist Problem
(GHWP) from `Heron_Waist_Final.tex` (`arXiv:2603.00071`).

## Main declarations

- **Composite space**: `GHWPChain`, `GHWPPoint`, `ghwpMk` (`_def`, `_fst_apply`,
  `_withLp_fst_apply`, `_snd`, `_withLp_snd`, `_ext`, `_surjective`).
- **Feasible set & objective**: `ghwpFeasible`, `ghwpWaist`, `ghwpHeron`, `ghwpObj`, `edgeLength`,
  `ghwpOptVal`, `IsGHWPOptimal`, `IsNondegenerateWeights`.
- **Connectivity**: `ghwpGraph`, `IsPolygonalChainWithHub`, `IsPolygonalChainWithoutHub`,
  `IsHubConnectedComponent`, `IsChainConnectedComponent`.
- **General position**: `exclConvexHull`, `IsGeneralPosition`, `IsSymmetricGeneralPosition`.
-/

public section

namespace Papers.arxiv_2603_00071

open scoped InnerProductSpace

/-! ### Composite Euclidean space and accessors -/

section CompositeSpace

/-- Chain configuration space `(E)^m` endowed with the Euclidean `L²` norm. -/
public abbrev GHWPChain (m : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin m ↦ E)

/-- Composite decision space `((E)^m × E)` endowed with the Euclidean `L²` norm. -/
public abbrev GHWPPoint (m : ℕ) (E : Type*) := WithLp 2 (GHWPChain m E × E)

/-- Construct a composite vector `GHWPPoint m E` from chain `a : Fin m → E` and hub `x : E`. -/
@[expose] def ghwpMk {m : ℕ} {E : Type*} (a : Fin m → E) (x : E) : GHWPPoint m E :=
  WithLp.toLp 2 (WithLp.toLp 2 a, x)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpMk`. -/
theorem ghwpMk_def {m : ℕ} {E : Type*} (a : Fin m → E) (x : E) :
    ghwpMk a x = WithLp.toLp 2 (WithLp.toLp 2 a, x) := rfl

/-- Evaluating the `i`-th chain coordinate of `ghwpMk a x`. -/
@[simp, grind =] theorem ghwpMk_fst_apply {m : ℕ} {E : Type*} (a : Fin m → E) (x : E)
    (i : Fin m) : (ghwpMk a x).ofLp.1 i = a i := rfl

/-- Evaluating the `i`-th chain coordinate of `ghwpMk a x` via `WithLp.fst`. -/
@[simp, grind =] theorem ghwpMk_withLp_fst_apply {m : ℕ} {E : Type*}
    (a : Fin m → E) (x : E) (i : Fin m) : (WithLp.fst (ghwpMk a x)) i = a i := rfl

/-- Evaluating the hub coordinate of `ghwpMk a x`. -/
@[simp, grind =] theorem ghwpMk_snd {m : ℕ} {E : Type*} (a : Fin m → E) (x : E) :
    (ghwpMk a x).ofLp.2 = x := rfl

/-- Evaluating the hub coordinate of `ghwpMk a x` via `WithLp.snd`. -/
@[simp, grind =] theorem ghwpMk_withLp_snd {m : ℕ} {E : Type*}
    (a : Fin m → E) (x : E) : WithLp.snd (ghwpMk a x) = x := rfl

/-- Extensionality for `GHWPPoint m E` in terms of chain and hub coordinates. -/
theorem ghwpMk_ext {m : ℕ} {E : Type*} {u v : GHWPPoint m E}
    (h₁ : ∀ i : Fin m, u.ofLp.1 i = v.ofLp.1 i) (h₂ : u.ofLp.2 = v.ofLp.2) : u = v := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (PiLp.ext h₁) h₂

/-- Every `u : GHWPPoint m E` is of the form `ghwpMk a x`. -/
theorem ghwpMk_surjective {m : ℕ} {E : Type*} (u : GHWPPoint m E) :
    ∃ (a : Fin m → E) (x : E), ghwpMk a x = u :=
  ⟨fun i ↦ u.ofLp.1 i, u.ofLp.2, ghwpMk_ext (fun _ ↦ rfl) rfl⟩

end CompositeSpace

/-! ### Feasible region, objective functional, and nondegeneracy -/

section FeasibleAndObjective

/-- Feasible set `C₁ × ⋯ × Cₘ × S` inside `GHWPPoint m E`. -/
@[expose] def ghwpFeasible {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E) :
    Set (GHWPPoint m E) :=
  {u | (∀ i, u.ofLp.1 i ∈ C i) ∧ u.ofLp.2 ∈ S}

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpFeasible`. -/
theorem ghwpFeasible_def {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E) :
    ghwpFeasible C S = {u : GHWPPoint m E | (∀ i, u.ofLp.1 i ∈ C i) ∧ u.ofLp.2 ∈ S} := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.ghwpFeasible`. -/
@[simp, grind =] theorem mem_ghwpFeasible_iff {m : ℕ} {E : Type*} {C : Fin m → Set E}
    {S : Set E} {u : GHWPPoint m E} :
    u ∈ ghwpFeasible C S ↔ (∀ i, u.ofLp.1 i ∈ C i) ∧ u.ofLp.2 ∈ S := Iff.rfl

/-- Waist perimeter objective term `∑ i, ρ i * ‖a_i - a_{i+1}‖` with cyclic indexing. -/
@[expose] def ghwpWaist {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ : Fin m → ℝ) (u : GHWPPoint m E) : ℝ :=
  ∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpWaist`. -/
theorem ghwpWaist_def {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E] (ρ : Fin m → ℝ) :
    ghwpWaist (E := E) ρ = fun u ↦ ∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpWaist`. -/
@[simp, grind =] theorem ghwpWaist_apply {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] (ρ : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpWaist ρ u = ∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ := rfl

/-- Heron radial objective term `∑ i, ω i * ‖a_i - x‖`. -/
@[expose] def ghwpHeron {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] (ω : Fin m → ℝ)
    (u : GHWPPoint m E) : ℝ :=
  ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpHeron`. -/
theorem ghwpHeron_def {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] (ω : Fin m → ℝ) :
    ghwpHeron (E := E) ω = fun u ↦ ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpHeron`. -/
@[simp, grind =] theorem ghwpHeron_apply {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpHeron ω u = ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ := rfl

/-- Full GHWP objective functional `J(u) = W(a) + H(a, x)`. -/
@[expose] def ghwpObj {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) : ℝ :=
  ghwpWaist ρ u + ghwpHeron ω u

/-- Definitional decomposition of `Papers.arxiv_2603_00071.ghwpObj`. -/
theorem ghwpObj_def {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E] (ρ ω : Fin m → ℝ)
    (u : GHWPPoint m E) : ghwpObj ρ ω u = ghwpWaist ρ u + ghwpHeron ω u := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ghwpObj`. -/
@[simp, grind =] theorem ghwpObj_apply {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (u : GHWPPoint m E) :
    ghwpObj ρ ω u =
      (∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖) +
        ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ := rfl

/-- Edge length `‖a_j - a_{j+1}‖` between adjacent chain variables `a_j` and `a_{j+1}`. -/
@[expose] def edgeLength {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (u : GHWPPoint m E) (j : Fin m) : ℝ :=
  ‖u.ofLp.1 j - u.ofLp.1 (j + 1)‖

/-- Definitional unfolding of `Papers.arxiv_2603_00071.edgeLength`. -/
theorem edgeLength_def {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (u : GHWPPoint m E) (j : Fin m) :
    edgeLength u j = ‖u.ofLp.1 j - u.ofLp.1 (j + 1)‖ := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.edgeLength`. -/
@[simp, grind =] theorem edgeLength_apply {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] (a : Fin m → E) (x : E) (j : Fin m) :
    edgeLength (ghwpMk a x) j = ‖a j - a (j + 1)‖ := rfl

/-- The edge length `edgeLength u j` equals `dist (u.ofLp.1 j) (u.ofLp.1 (j + 1))`. -/
theorem edgeLength_eq {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (u : GHWPPoint m E) (j : Fin m) :
    edgeLength u j = dist (u.ofLp.1 j) (u.ofLp.1 (j + 1)) := by
  rw [edgeLength_def, dist_eq_norm]

/-- Optimal value `inf_{u ∈ Ω} J(u)` of the Generalized Heron–Waist Problem. -/
@[expose] noncomputable def ghwpOptVal {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (C : Fin m → Set E) (S : Set E) : ℝ :=
  sInf (ghwpObj ρ ω '' ghwpFeasible C S)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpOptVal`. -/
theorem ghwpOptVal_def {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (C : Fin m → Set E) (S : Set E) :
    ghwpOptVal ρ ω C S = sInf (ghwpObj ρ ω '' ghwpFeasible C S) := rfl

/-- Global optimality predicate for the Generalized Heron–Waist Problem. -/
@[expose] def IsGHWPOptimal {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (C : Fin m → Set E) (S : Set E) (u : GHWPPoint m E) : Prop :=
  u ∈ ghwpFeasible C S ∧ ∀ v ∈ ghwpFeasible C S, ghwpObj ρ ω u ≤ ghwpObj ρ ω v

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsGHWPOptimal`. -/
theorem isGHWPOptimal_def {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) (C : Fin m → Set E) (S : Set E) (u : GHWPPoint m E) :
    IsGHWPOptimal ρ ω C S u =
      (u ∈ ghwpFeasible C S ∧ ∀ v ∈ ghwpFeasible C S, ghwpObj ρ ω u ≤ ghwpObj ρ ω v) := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsGHWPOptimal`. -/
@[simp, grind =] theorem isGHWPOptimal_iff {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} {C : Fin m → Set E} {S : Set E}
    {u : GHWPPoint m E} :
    IsGHWPOptimal ρ ω C S u ↔
      u ∈ ghwpFeasible C S ∧ ∀ v ∈ ghwpFeasible C S, ghwpObj ρ ω u ≤ ghwpObj ρ ω v := Iff.rfl

/-- Weight nondegeneracy: every vertex `k` has positive incident weight sum
`ρ (k - 1) + ρ k + ω k > 0`. -/
@[expose] def IsNondegenerateWeights {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, 0 < ρ (k - 1) + ρ k + ω k

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsNondegenerateWeights`. -/
theorem isNondegenerateWeights_def {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    IsNondegenerateWeights ρ ω = ∀ k : Fin m, 0 < ρ (k - 1) + ρ k + ω k := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsNondegenerateWeights`. -/
@[simp, grind =] theorem isNondegenerateWeights_iff {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    IsNondegenerateWeights ρ ω ↔ ∀ k : Fin m, 0 < ρ (k - 1) + ρ k + ω k := Iff.rfl

end FeasibleAndObjective

/-! ### Connectivity structure (Terminology (I)–(IV)) -/

section Connectivity

/-- Interaction graph of the GHWP on vertices `Fin m ⊕ Unit`, where `Sum.inl i` represents
chain set `C_i` and `Sum.inr ()` represents the hub set `S`. -/
@[expose] def ghwpGraph {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) : SimpleGraph (Fin m ⊕ Unit) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j ∧ ((j = i + 1 ∧ 0 < ρ i) ∨ (i = j + 1 ∧ 0 < ρ j))
    | Sum.inl i, Sum.inr () => 0 < ω i
    | Sum.inr (), Sum.inl j => 0 < ω j
    | Sum.inr (), Sum.inr () => False
  symm := ⟨by rintro (i | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩) h; exacts [⟨h.1.symm, h.2.symm⟩, h, h, h]⟩
  loopless := ⟨by rintro (i | ⟨⟨⟩⟩) h; exacts [h.1 rfl, h]⟩

/-- Definitional unfolding of `(ghwpGraph ρ ω).Adj`. -/
theorem ghwpGraph_adj_def {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) (u v : Fin m ⊕ Unit) :
    (ghwpGraph ρ ω).Adj u v = match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j ∧ ((j = i + 1 ∧ 0 < ρ i) ∨ (i = j + 1 ∧ 0 < ρ j))
      | Sum.inl i, Sum.inr () => 0 < ω i
      | Sum.inr (), Sum.inl j => 0 < ω j
      | Sum.inr (), Sum.inr () => False := rfl

/-- Adjacency between chain vertices in `ghwpGraph ρ ω`. -/
@[simp, grind =] theorem ghwpGraph_adj_inl_inl {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (i j : Fin m) :
    (ghwpGraph ρ ω).Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ ((j = i + 1 ∧ 0 < ρ i) ∨ (i = j + 1 ∧ 0 < ρ j)) := Iff.rfl

/-- Adjacency from a chain vertex to the hub in `ghwpGraph ρ ω`. -/
@[simp, grind =] theorem ghwpGraph_adj_inl_inr {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (i : Fin m) : (ghwpGraph ρ ω).Adj (Sum.inl i) (Sum.inr ()) ↔ 0 < ω i := Iff.rfl

/-- Adjacency from the hub to a chain vertex in `ghwpGraph ρ ω`. -/
@[simp, grind =] theorem ghwpGraph_adj_inr_inl {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (i : Fin m) : (ghwpGraph ρ ω).Adj (Sum.inr ()) (Sum.inl i) ↔ 0 < ω i := Iff.rfl

/-- The hub has no self-loop in `ghwpGraph ρ ω`. -/
@[grind =] theorem ghwpGraph_adj_inr_inr {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    (ghwpGraph ρ ω).Adj (Sum.inr ()) (Sum.inr ()) ↔ False := Iff.rfl

/-- Adjacency in `ghwpGraph ρ ω` is symmetric. -/
theorem ghwpGraph_symm {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    Std.Symm (ghwpGraph ρ ω).Adj := (ghwpGraph ρ ω).symm

/-- Adjacency in `ghwpGraph ρ ω` is irreflexive. -/
theorem ghwpGraph_irrefl {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) :
    Std.Irrefl (ghwpGraph ρ ω).Adj := (ghwpGraph ρ ω).loopless

/-- Terminology (I): polygonal chain of sets with hub (`ρ_i > 0` and `ω_i > 0` for all `i`). -/
@[expose] def IsPolygonalChainWithHub {m : ℕ} (ρ ω : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, 0 < ρ i ∧ 0 < ω i

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsPolygonalChainWithHub`. -/
theorem isPolygonalChainWithHub_def {m : ℕ} (ρ ω : Fin m → ℝ) :
    IsPolygonalChainWithHub ρ ω = ∀ i : Fin m, 0 < ρ i ∧ 0 < ω i := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsPolygonalChainWithHub`. -/
@[simp, grind =] theorem isPolygonalChainWithHub_iff {m : ℕ} (ρ ω : Fin m → ℝ) :
    IsPolygonalChainWithHub ρ ω ↔ ∀ i : Fin m, 0 < ρ i ∧ 0 < ω i := Iff.rfl

/-- Terminology (II): polygonal chain of sets without hub (`ω_i = 0` and `ρ_i > 0` for all `i`). -/
@[expose] def IsPolygonalChainWithoutHub {m : ℕ} (ρ ω : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ω i = 0 ∧ 0 < ρ i

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsPolygonalChainWithoutHub`. -/
theorem isPolygonalChainWithoutHub_def {m : ℕ} (ρ ω : Fin m → ℝ) :
    IsPolygonalChainWithoutHub ρ ω = ∀ i : Fin m, ω i = 0 ∧ 0 < ρ i := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsPolygonalChainWithoutHub`. -/
@[simp, grind =] theorem isPolygonalChainWithoutHub_iff {m : ℕ} (ρ ω : Fin m → ℝ) :
    IsPolygonalChainWithoutHub ρ ω ↔ ∀ i : Fin m, ω i = 0 ∧ 0 < ρ i := Iff.rfl

/-- Terminology (III): `K : Set (Fin m)` forms the connected component with hub `S` when at
least one `ω_k > 0`, every `k ∈ K` connects via active chain links in `K` to some `j ∈ K`
with `0 < ω j`, and `K` is maximal under active couplings. -/
@[expose] def IsHubConnectedComponent {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) (K : Set (Fin m)) :
    Prop :=
  (∃ k ∈ K, 0 < ω k) ∧
  (∀ k ∈ K, ∃ j ∈ K, 0 < ω j ∧
    Relation.ReflTransGen
      (fun u v ↦ u ∈ K ∧ v ∈ K ∧ ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v))) k j) ∧
  (∀ u ∈ K, ∀ v : Fin m, ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K) ∧
  (∀ v : Fin m, 0 < ω v → v ∈ K)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsHubConnectedComponent`. -/
theorem isHubConnectedComponent_def {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) (K : Set (Fin m)) :
    IsHubConnectedComponent ρ ω K =
      ((∃ k ∈ K, 0 < ω k) ∧ (∀ k ∈ K, ∃ j ∈ K, 0 < ω j ∧
        Relation.ReflTransGen (fun u v ↦ u ∈ K ∧ v ∈ K ∧
          ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v))) k j) ∧
        (∀ u ∈ K, ∀ v : Fin m, ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K) ∧
        (∀ v : Fin m, 0 < ω v → v ∈ K)) := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsHubConnectedComponent`. -/
@[simp, grind =] theorem isHubConnectedComponent_iff {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (K : Set (Fin m)) :
    IsHubConnectedComponent ρ ω K ↔
      (∃ k ∈ K, 0 < ω k) ∧ (∀ k ∈ K, ∃ j ∈ K, 0 < ω j ∧
        Relation.ReflTransGen (fun u v ↦ u ∈ K ∧ v ∈ K ∧
          ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v))) k j) ∧
      (∀ u ∈ K, ∀ v : Fin m, ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K) ∧
      (∀ v : Fin m, 0 < ω v → v ∈ K) := Iff.rfl

/-- Terminology (IV): `K : Set (Fin m)` forms a connected component without hub when `K` has at
least two indices, zero hub weights on `K`, active chain connectivity on `K`, and maximality
under active chain links. -/
@[expose] def IsChainConnectedComponent {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) (K : Set (Fin m)) :
    Prop :=
  (∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ ≠ k₂) ∧
  (∀ k ∈ K, ω k = 0) ∧
  (∀ u ∈ K, ∀ v ∈ K,
    Relation.ReflTransGen
      (fun x y ↦ x ∈ K ∧ y ∈ K ∧ ((y = x + 1 ∧ 0 < ρ x) ∨ (x = y + 1 ∧ 0 < ρ y))) u v) ∧
  (∀ u ∈ K, ∀ v : Fin m, ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsChainConnectedComponent`. -/
theorem isChainConnectedComponent_def {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ) (K : Set (Fin m)) :
    IsChainConnectedComponent ρ ω K =
      ((∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ ≠ k₂) ∧ (∀ k ∈ K, ω k = 0) ∧
        (∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (fun x y ↦ x ∈ K ∧ y ∈ K ∧
          ((y = x + 1 ∧ 0 < ρ x) ∨ (x = y + 1 ∧ 0 < ρ y))) u v) ∧
        (∀ u ∈ K, ∀ v : Fin m,
          ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K)) := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsChainConnectedComponent`. -/
@[simp, grind =] theorem isChainConnectedComponent_iff {m : ℕ} [NeZero m] (ρ ω : Fin m → ℝ)
    (K : Set (Fin m)) :
    IsChainConnectedComponent ρ ω K ↔
      (∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ ≠ k₂) ∧ (∀ k ∈ K, ω k = 0) ∧
      (∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (fun x y ↦ x ∈ K ∧ y ∈ K ∧
        ((y = x + 1 ∧ 0 < ρ x) ∨ (x = y + 1 ∧ 0 < ρ y))) u v) ∧
      (∀ u ∈ K, ∀ v : Fin m, ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v)) → v ∈ K) :=
  Iff.rfl

end Connectivity

/-! ### General position (Definition 3.1) -/

section GeneralPosition

/-- Excluded convex hull `conv((⋃_{j ≠ i} C_j) ∪ S)` associated with index `i`. -/
@[expose] def exclConvexHull {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) (i : Fin m) : Set E :=
  convexHull ℝ ((⋃ j ∈ ({j : Fin m | j ≠ i}), C j) ∪ S)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.exclConvexHull`. -/
theorem exclConvexHull_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) (i : Fin m) :
    exclConvexHull C S i = convexHull ℝ ((⋃ j ∈ ({j : Fin m | j ≠ i}), C j) ∪ S) := rfl

/-- Characterization of membership in `Papers.arxiv_2603_00071.exclConvexHull`. -/
@[simp, grind =] theorem mem_exclConvexHull_iff {m : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {C : Fin m → Set E} {S : Set E} {i : Fin m} {x : E} :
    x ∈ exclConvexHull C S i ↔
      x ∈ convexHull ℝ ((⋃ j ∈ ({j : Fin m | j ≠ i}), C j) ∪ S) := Iff.rfl

/-- General position of `{C_i}` with respect to `S`: each `C_i` is disjoint from the convex hull
of `(⋃_{j ≠ i} C_j) ∪ S`. -/
@[expose] def IsGeneralPosition {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) : Prop :=
  ∀ i : Fin m, Disjoint (C i) (exclConvexHull C S i)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsGeneralPosition`. -/
theorem isGeneralPosition_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) :
    IsGeneralPosition C S = ∀ i : Fin m, Disjoint (C i) (exclConvexHull C S i) := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsGeneralPosition`. -/
@[simp, grind =] theorem isGeneralPosition_iff {m : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (C : Fin m → Set E) (S : Set E) :
    IsGeneralPosition C S ↔ ∀ i : Fin m, Disjoint (C i) (exclConvexHull C S i) := Iff.rfl

/-- Symmetric general position: `IsGeneralPosition C S` together with disjointness of `S` from
the convex hull of `⋃ i, C_i`. -/
@[expose] def IsSymmetricGeneralPosition {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) : Prop :=
  IsGeneralPosition C S ∧ Disjoint S (convexHull ℝ (⋃ i : Fin m, C i))

/-- Definitional unfolding of `Papers.arxiv_2603_00071.IsSymmetricGeneralPosition`. -/
theorem isSymmetricGeneralPosition_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin m → Set E) (S : Set E) :
    IsSymmetricGeneralPosition C S =
      (IsGeneralPosition C S ∧ Disjoint S (convexHull ℝ (⋃ i : Fin m, C i))) := rfl

/-- Characterization of `Papers.arxiv_2603_00071.IsSymmetricGeneralPosition`. -/
@[simp, grind =] theorem isSymmetricGeneralPosition_iff {m : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (C : Fin m → Set E) (S : Set E) :
    IsSymmetricGeneralPosition C S ↔
      IsGeneralPosition C S ∧ Disjoint S (convexHull ℝ (⋃ i : Fin m, C i)) := Iff.rfl

end GeneralPosition

end Papers.arxiv_2603_00071
