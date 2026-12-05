module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Polarity Product Graphs `G[H, q]`

This module formalizes the projective-plane polarity product graph `G[H, q]` over finite fields
and proves its degree, edge-count, Kronecker adjacency-matrix, and line-graph diameter properties
used to construct infinite families of graphs whose line-graph cubes are complete.

Given a field `K` and the projective plane `PG(2, K) = ℙ K (Fin 3 → K)` equipped with the
standard symmetric bilinear form `⟨x, y⟩ = x₀ y₀ + x₁ y₁ + x₂ y₂`, each projective point `α`
determines its orthogonal projective line `α^⊥ = {β ∈ PG(2, K) | ⟨α, β⟩ = 0}`. For any simple
graph `H`, the polarity product `G[H, K]` has vertex set `V(H) × PG(2, K)` with `(u, α)` adjacent
to `(v, β)` if and only if `u` is adjacent to `v` in `H` and `β ∈ α^⊥`.

All proofs rely solely on standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2607.02698».projOrthogonal`: orthogonality of projective points in
  `ℙ K (Fin 3 → K)` with respect to the standard dot product on `Fin 3 → K`.
* `Papers.«arxiv-2607.02698».projPerpLine`: the orthogonal projective line `α^⊥` in
  `ℙ K (Fin 3 → K)`.
* `Papers.«arxiv-2607.02698».polarityProductGraph`: the polarity product graph `G[H, K]` on
  `V × ℙ K (Fin 3 → K)`.
* `Papers.«arxiv-2607.02698».loopedPolarityMatrix`: the `(0, 1)` matrix of the looped polarity
  relation `β ∈ α^⊥` on `ℙ K (Fin 3 → K)`.
* `Papers.«arxiv-2607.02698».PrimePowField` and `Papers.«arxiv-2607.02698».polarityProductPrimePow`:
  specialization of `G[H, K]` to the finite field `𝔽_q` for any prime power `q`.

## Main Results

* `Papers.«arxiv-2607.02698».card_projPlane`, `Papers.«arxiv-2607.02698».ncard_projPerpLine`, and
  `Papers.«arxiv-2607.02698».projPerpLine_inter_nonempty`: `|PG(2, q)| = q^2 + q + 1`,
  `|α^⊥| = q + 1`, and `α^⊥ ∩ β^⊥ ≠ ∅` for all `α, β ∈ PG(2, K)`.
* `Papers.«arxiv-2607.02698».adjMatrix_polarityProductGraph`: Kronecker factorization
  `A(G[H, K]) = A(H) ⊗ₖ M` in terms of `loopedPolarityMatrix`.
* `Papers.«arxiv-2607.02698».ediam_le_iff_graphPower_eq_top` and
  `Papers.«arxiv-2607.02698».lineGraph_edist_le_three_iff`: equivalence between `ediam(L(G)) ≤ 3`,
  completeness of `L(G)^3`, and common-neighbor reachability between edge endpoints.
* `Papers.«arxiv-2607.02698».polarityProductGraph_properties` and
  `Papers.«arxiv-2607.02698».polarityProductPrimePow_properties`: if `H` is `Δ(H)`-regular with
  `ediam(L(H)) ≤ 3`, then `G[H, q]` is `Δ(H)(q + 1)`-regular with `Δ(G[H, q]) = Δ(H)(q + 1)`,
  `|E(G[H, q])| = |E(H)|(q + 1)(q^2 + q + 1)`, and `ediam(L(G[H, q])) ≤ 3`.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* Section 3.2 (`line_graph.tex`, lines 476–519): `card_projPlane`, `projOrthogonal`,
  `projPerpLine`, `ncard_projPerpLine`, `projPerpLine_inter_nonempty`, `polarityProductGraph`,
  `loopedPolarityMatrix`, `adjMatrix_polarityProductGraph`.
* `\label{lemma:G[H,q]}` (`line_graph.tex`, lines 520–559): `degree_polarityProductGraph`,
  `isRegularOfDegree_polarityProductGraph`, `maxDegree_polarityProductGraph`,
  `card_edgeFinset_polarityProductGraph`, `ediam_lineGraph_polarityProductGraph_le_three`,
  `polarityProductGraph_properties`, `polarityProductPrimePow_properties`,
  `polarityProductZMod_properties`.
-/

public section

namespace Papers.arxiv_2607_02698

open scoped LinearAlgebra.Projectivization Matrix Kronecker

/-! ### Projective Plane `PG(2, K)` and Orthogonal Projective Lines `α^⊥` -/

/-- Scoped `Fintype` instance on the projective plane `ℙ K (Fin 3 → K)` over a finite division
ring `K`. -/
noncomputable scoped instance instFintypeProjPlane (K : Type*) [DivisionRing K] [Finite K] :
    Fintype (ℙ K (Fin 3 → K)) :=
  Fintype.ofFinite (ℙ K (Fin 3 → K))

/-- Point count `Nat.card (ℙ K (Fin 3 → K)) = q^2 + q + 1` for a finite field `K` of order
`q = Nat.card K`. -/
theorem natCard_projPlane (K : Type*) [Field K] [Finite K] :
    Nat.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  have hfin : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
  rw [Projectivization.card_of_finrank K (Fin 3 → K) hfin]
  simp [Finset.sum_range_succ]
  ring

/-- Point count `Fintype.card (ℙ K (Fin 3 → K)) = q^2 + q + 1` for a finite field `K` of order
`q = Fintype.card K`. -/
theorem card_projPlane (K : Type*) [Field K] [Fintype K] :
    Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Fintype.card_eq_nat_card, natCard_projPlane, Nat.card_eq_fintype_card]

/-- Projective orthogonality `β ∈ α^⊥` in `ℙ K (Fin 3 → K)` with respect to the standard
symmetric bilinear dot product `x₀ y₀ + x₁ y₁ + x₂ y₂` on `Fin 3 → K`. -/
def projOrthogonal (K : Type*) [Field K] (α β : ℙ K (Fin 3 → K)) : Prop :=
  dotProduct α.rep β.rep = 0

/-- Definitional expansion of `projOrthogonal`. -/
theorem projOrthogonal_def (K : Type*) [Field K] (α β : ℙ K (Fin 3 → K)) :
    projOrthogonal K α β = (dotProduct α.rep β.rep = 0) := by
  unfold projOrthogonal
  rfl

/-- Decidability of `projOrthogonal K` when equality in `K` is decidable. -/
noncomputable instance instDecidableRelProjOrthogonal (K : Type*) [Field K] [DecidableEq K] :
    DecidableRel (projOrthogonal K) := fun α β ↦
  decidable_of_iff (dotProduct α.rep β.rep = 0) (by rw [projOrthogonal_def])

/-- Coordinate characterization of `projOrthogonal` on homogeneous representatives:
`projOrthogonal K [x] [y] ↔ x ⬝ᵥ y = 0`. -/
@[simp]
theorem projOrthogonal_mk_iff {K : Type*} [Field K] {x y : Fin 3 → K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    projOrthogonal K (Projectivization.mk K x hx) (Projectivization.mk K y hy) ↔
      dotProduct x y = 0 := by
  rw [projOrthogonal_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K y hy
  rw [← ha, ← hb]
  change ((a : K) • x) ⬝ᵥ ((b : K) • y) = 0 ↔ x ⬝ᵥ y = 0
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero]
  simp [Units.ne_zero]

/-- Symmetry of projective orthogonality: `β ∈ α^⊥ ↔ α ∈ β^⊥`. -/
theorem projOrthogonal_comm {K : Type*} [Field K] (α β : ℙ K (Fin 3 → K)) :
    projOrthogonal K α β ↔ projOrthogonal K β α := by
  rw [projOrthogonal_def, projOrthogonal_def, dotProduct_comm]

/-- Symmetric implication for `projOrthogonal`. -/
theorem projOrthogonal.symm {K : Type*} [Field K] {α β : ℙ K (Fin 3 → K)}
    (h : projOrthogonal K α β) : projOrthogonal K β α :=
  (projOrthogonal_comm α β).mp h

/-- The orthogonal projective line `α^⊥ = {β ∈ ℙ K (Fin 3 → K) | projOrthogonal K α β}`. -/
def projPerpLine (K : Type*) [Field K] (α : ℙ K (Fin 3 → K)) : Set (ℙ K (Fin 3 → K)) :=
  {β | projOrthogonal K α β}

/-- Definitional expansion of `projPerpLine`. -/
theorem projPerpLine_def (K : Type*) [Field K] (α : ℙ K (Fin 3 → K)) :
    projPerpLine K α = {β | projOrthogonal K α β} := by
  unfold projPerpLine
  rfl

/-- Membership in `projPerpLine K α` is equivalent to `projOrthogonal K α β`. -/
@[simp]
theorem mem_projPerpLine_iff {K : Type*} [Field K] {α β : ℙ K (Fin 3 → K)} :
    β ∈ projPerpLine K α ↔ projOrthogonal K α β := by
  rw [projPerpLine_def]
  rfl

/-- The linear functional `y ↦ x ⬝ᵥ y` on `Fin 3 → K`. -/
private def dotLinearForm (K : Type*) [Field K] (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K where
  toFun y := dotProduct x y
  map_add' y z := dotProduct_add x y z
  map_smul' c y := by simp [dotProduct_smul]

private theorem dotLinearForm_apply (K : Type*) [Field K] (x y : Fin 3 → K) :
    dotLinearForm K x y = dotProduct x y := rfl

private theorem finrank_ker_dotLinearForm (K : Type*) [Field K] {x : Fin 3 → K} (hx : x ≠ 0) :
    Module.finrank K (LinearMap.ker (dotLinearForm K x)) = 2 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ≠ 0 := Function.ne_iff.mp hx
  have hsurj : Function.Surjective (dotLinearForm K x) := by
    intro c
    refine ⟨Pi.single i ((x i)⁻¹ * c), ?_⟩
    rw [dotLinearForm_apply, dotProduct_single, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  have hrange : LinearMap.range (dotLinearForm K x) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr_range : Module.finrank K (LinearMap.range (dotLinearForm K x)) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hdim := LinearMap.finrank_range_add_finrank_ker (dotLinearForm K x)
  have hfin3 : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
  omega

private noncomputable def projPerpLineEquiv (K : Type*) [Field K] (α : ℙ K (Fin 3 → K)) :
    ℙ K (LinearMap.ker (dotLinearForm K α.rep)) ≃ projPerpLine K α := by
  let W := LinearMap.ker (dotLinearForm K α.rep)
  have hmem : ∀ γ : ℙ K W, Projectivization.map W.subtype W.injective_subtype γ ∈
      projPerpLine K α := by
    intro γ
    induction γ using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.map_mk, mem_projPerpLine_iff, ← α.mk_rep,
        projOrthogonal_mk_iff α.rep_ne_zero (map_zero W.subtype ▸ W.injective_subtype.ne hw)]
      exact LinearMap.mem_ker.mp w.2
  refine Equiv.ofBijective
    (fun γ ↦ ⟨Projectivization.map W.subtype W.injective_subtype γ, hmem γ⟩) ⟨?_, ?_⟩
  · intro γ₁ γ₂ h
    exact Projectivization.map_injective W.subtype W.injective_subtype (Subtype.ext_iff.mp h)
  · rintro ⟨β, hβ⟩
    have hw : β.rep ∈ W := by
      rw [mem_projPerpLine_iff, projOrthogonal_def] at hβ
      exact LinearMap.mem_ker.mpr hβ
    have hw_ne : (⟨β.rep, hw⟩ : W) ≠ 0 := fun h0 ↦ β.rep_ne_zero (congrArg Subtype.val h0)
    refine ⟨Projectivization.mk K (⟨β.rep, hw⟩ : W) hw_ne, Subtype.ext ?_⟩
    dsimp only
    rw [Projectivization.map_mk]
    exact β.mk_rep

/-- Every orthogonal projective line `α^⊥` in `ℙ K (Fin 3 → K)` over a finite field `K` has
cardinality `Nat.card K + 1`. -/
theorem ncard_projPerpLine_nat (K : Type*) [Field K] [Finite K] (α : ℙ K (Fin 3 → K)) :
    (projPerpLine K α).ncard = Nat.card K + 1 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (projPerpLineEquiv K α)]
  exact Projectivization.card_of_finrank_two K _ (finrank_ker_dotLinearForm K α.rep_ne_zero)

/-- Every orthogonal projective line `α^⊥` in `ℙ K (Fin 3 → K)` over a finite field `K` has
cardinality `Fintype.card K + 1`. -/
theorem ncard_projPerpLine (K : Type*) [Field K] [Fintype K] (α : ℙ K (Fin 3 → K)) :
    (projPerpLine K α).ncard = Fintype.card K + 1 := by
  rw [ncard_projPerpLine_nat, Nat.card_eq_fintype_card]

/-- Any two orthogonal projective lines `α^⊥` and `β^⊥` in `ℙ K (Fin 3 → K)` intersect:
`(α^⊥ ∩ β^⊥).Nonempty`. -/
theorem projPerpLine_inter_nonempty (K : Type*) [Field K] (α β : ℙ K (Fin 3 → K)) :
    (projPerpLine K α ∩ projPerpLine K β).Nonempty := by
  let W₁ := LinearMap.ker (dotLinearForm K α.rep)
  let W₂ := LinearMap.ker (dotLinearForm K β.rep)
  have h1 : Module.finrank K W₁ = 2 := finrank_ker_dotLinearForm K α.rep_ne_zero
  have h2 : Module.finrank K W₂ = 2 := finrank_ker_dotLinearForm K β.rep_ne_zero
  have hsup_le : Module.finrank K ↥(W₁ ⊔ W₂) ≤ 3 := by
    have hfin3 : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
    exact (Submodule.finrank_le (W₁ ⊔ W₂)).trans_eq hfin3
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hinf_pos : 0 < Module.finrank K ↥(W₁ ⊓ W₂) := by omega
  obtain ⟨⟨z, hz⟩, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hz0 : z ≠ 0 := fun h0 ↦ hz_ne (Subtype.ext h0)
  refine ⟨Projectivization.mk K z hz0, ?_⟩
  rcases hz with ⟨hz1, hz2⟩
  constructor
  · rw [mem_projPerpLine_iff, ← α.mk_rep, projOrthogonal_mk_iff α.rep_ne_zero hz0]
    exact LinearMap.mem_ker.mp hz1
  · rw [mem_projPerpLine_iff, ← β.mk_rep, projOrthogonal_mk_iff β.rep_ne_zero hz0]
    exact LinearMap.mem_ker.mp hz2

/-! ### Polarity Product Graph `G[H, K]` and Kronecker Adjacency Matrix -/

/-- The polarity product graph `G[H, K]` on `V × ℙ K (Fin 3 → K)`, in which `(u, α)` and `(v, β)`
are adjacent if and only if `H.Adj u v` and `projOrthogonal K α β`. -/
def polarityProductGraph (K : Type*) [Field K] {V : Type*} (H : SimpleGraph V) :
    SimpleGraph (V × ℙ K (Fin 3 → K)) where
  Adj p q := H.Adj p.1 q.1 ∧ projOrthogonal K p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ H.loopless.irrefl p.1 h.1⟩

/-- Definitional expansion of `polarityProductGraph`. -/
theorem polarityProductGraph_def (K : Type*) [Field K] {V : Type*} (H : SimpleGraph V) :
    polarityProductGraph K H =
      { Adj := fun p q ↦ H.Adj p.1 q.1 ∧ projOrthogonal K p.2 q.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun p h ↦ H.loopless.irrefl p.1 h.1⟩ } := by
  unfold polarityProductGraph
  rfl

/-- Adjacency characterization in `polarityProductGraph K H`. -/
@[simp]
theorem polarityProductGraph_adj {K : Type*} [Field K] {V : Type*} {H : SimpleGraph V}
    {p q : V × ℙ K (Fin 3 → K)} :
    (polarityProductGraph K H).Adj p q ↔ H.Adj p.1 q.1 ∧ projOrthogonal K p.2 q.2 := by
  unfold polarityProductGraph
  rfl

/-- Decidability of adjacency in `polarityProductGraph K H`. -/
noncomputable instance instDecidableRelPolarityProductAdj (K : Type*) [Field K] [DecidableEq K]
    {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (polarityProductGraph K H).Adj := fun p q ↦
  decidable_of_iff (H.Adj p.1 q.1 ∧ projOrthogonal K p.2 q.2) polarityProductGraph_adj.symm

/-- The neighbor set of `(u, α)` in `polarityProductGraph K H` is `N_H(u) ×ˢ α^⊥`. -/
theorem neighborSet_polarityProductGraph (K : Type*) [Field K] {V : Type*} (H : SimpleGraph V)
    (u : V) (α : ℙ K (Fin 3 → K)) :
    (polarityProductGraph K H).neighborSet (u, α) = H.neighborSet u ×ˢ projPerpLine K α := by
  ext ⟨v, β⟩
  simp [SimpleGraph.mem_neighborSet]

/-- The `(0, 1)` adjacency matrix `M` of the looped polarity graph on `ℙ K (Fin 3 → K)`, with
`M α β = 1` when `β ∈ α^⊥` and `0` otherwise. -/
noncomputable def loopedPolarityMatrix (K : Type*) [Field K] [DecidableEq K]
    (R : Type*) [Zero R] [One R] :
    Matrix (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) R :=
  Matrix.of fun α β ↦ if projOrthogonal K α β then 1 else 0

/-- Definitional expansion of `loopedPolarityMatrix`. -/
theorem loopedPolarityMatrix_def (K : Type*) [Field K] [DecidableEq K]
    (R : Type*) [Zero R] [One R] :
    loopedPolarityMatrix K R = Matrix.of fun α β ↦ if projOrthogonal K α β then 1 else 0 := by
  unfold loopedPolarityMatrix
  rfl

/-- Entrywise evaluation of `loopedPolarityMatrix`. -/
@[simp]
theorem loopedPolarityMatrix_apply (K : Type*) [Field K] [DecidableEq K]
    (R : Type*) [Zero R] [One R] (α β : ℙ K (Fin 3 → K)) :
    loopedPolarityMatrix K R α β = if projOrthogonal K α β then 1 else 0 := by
  rw [loopedPolarityMatrix_def, Matrix.of_apply]

/-- Symmetry of `loopedPolarityMatrix`. -/
theorem isSymm_loopedPolarityMatrix (K : Type*) [Field K] [DecidableEq K]
    (R : Type*) [Zero R] [One R] :
    (loopedPolarityMatrix K R).IsSymm := by
  ext α β
  simp [Matrix.transpose_apply, projOrthogonal_comm]

/-- Kronecker-product factorization `A(G[H, K]) = A(H) ⊗ₖ M` of the adjacency matrix of
`polarityProductGraph K H`. -/
theorem adjMatrix_polarityProductGraph (K : Type*) [Field K] [DecidableEq K]
    {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Type*) [MulZeroOneClass R] :
    (polarityProductGraph K H).adjMatrix R = H.adjMatrix R ⊗ₖ loopedPolarityMatrix K R := by
  ext ⟨u, α⟩ ⟨v, β⟩
  simp only [SimpleGraph.adjMatrix_apply, polarityProductGraph_adj, Matrix.kroneckerMap_apply,
    loopedPolarityMatrix_apply]
  split_ifs with hboth hu hα <;> simp_all

/-- Concrete self-orthogonal witness in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` showing that
`loopedPolarityMatrix` can have nonzero diagonal entries (`α ∈ α^⊥`). -/
theorem exists_self_projOrthogonal_zmod_two :
    ∃ α : ℙ (ZMod 2) (Fin 3 → ZMod 2),
      projOrthogonal (ZMod 2) α α ∧ loopedPolarityMatrix (ZMod 2) ℕ α α = 1 := by
  have hv : (![(1 : ZMod 2), 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  refine ⟨Projectivization.mk (ZMod 2) ![1, 1, 0] hv, ?_⟩
  have horth : projOrthogonal (ZMod 2)
      (Projectivization.mk (ZMod 2) ![1, 1, 0] hv)
      (Projectivization.mk (ZMod 2) ![1, 1, 0] hv) := by
    rw [projOrthogonal_mk_iff]
    decide
  exact ⟨horth, by simp [horth]⟩

/-! ### Line-Graph Diameter `≤ 3` and Common-Neighbor Endpoint Characterization -/

/-- Extended diameter at most `k` is equivalent to completeness of the `k`-th distance power
`G.graphPower k = ⊤`. -/
theorem ediam_le_iff_graphPower_eq_top {α : Type*} (G : SimpleGraph α) (k : ℕ) :
    G.ediam ≤ k ↔ G.graphPower k = ⊤ := by
  rw [SimpleGraph.ediam_le_iff]
  constructor
  · intro h
    ext u v
    simp only [SimpleGraph.graphPower_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro _
    exact h u v
  · intro htop u v
    by_cases huv : u = v
    · subst huv
      simp
    · have hadj : (G.graphPower k).Adj u v := by
        rw [htop]
        exact huv
      exact (SimpleGraph.graphPower_adj.mp hadj).2

/-- `G.lineGraph.ediam ≤ 3` holds if and only if `G.lineGraph.graphPower 3 = ⊤`. -/
theorem lineGraph_ediam_le_three_iff_graphPower_eq_top {V : Type*} (G : SimpleGraph V) :
    G.lineGraph.ediam ≤ 3 ↔ G.lineGraph.graphPower 3 = ⊤ :=
  ediam_le_iff_graphPower_eq_top G.lineGraph 3

private theorem lineGraph_edist_le_one_of_mem {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {x : V} (hx₁ : x ∈ (e₁ : Sym2 V)) (hx₂ : x ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases hne : e₁ = e₂
  · subst hne
    simp
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      (Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, x, hx₁, hx₂⟩))

private theorem adj_of_mem_edgeSet_of_ne {V : Type*} {G : SimpleGraph V}
    {e : G.edgeSet} {x y : V} (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) (hne : x ≠ y) :
    G.Adj x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact he
    · exact he.symm
    · exact (hne rfl).elim

private theorem exists_other_endpoint_adj {V : Type*} {G : SimpleGraph V}
    {e : G.edgeSet} {x : V} (hx : x ∈ (e : Sym2 V)) :
    ∃ x' ∈ (e : Sym2 V), G.Adj x' x := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    simp only [Sym2.mem_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨b, Or.inr rfl, he.symm⟩
    · exact ⟨a, Or.inl rfl, he⟩

/-- If two edges `e₁, e₂` have distance at most `3` in `G.lineGraph`, then there exist endpoints
`r ∈ e₁` and `s ∈ e₂` such that either `r = s` or `r` and `s` have a common neighbor in `G`. -/
theorem exists_endpoints_eq_or_common_neighbor_of_lineGraph_edist_le_three
    {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hd : G.lineGraph.edist e₁ e₂ ≤ 3) :
    ∃ r ∈ (e₁ : Sym2 V), ∃ s ∈ (e₂ : Sym2 V),
      r = s ∨ ∃ p : V, G.Adj r p ∧ G.Adj p s := by
  have hne_top : G.lineGraph.edist e₁ e₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide : (3 : ℕ∞) ≠ ⊤) hd
  obtain ⟨w, hwlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hlen : w.length ≤ 3 := by
    rw [← ENat.natCast_le_natCast]
    exact hwlen ▸ hd
  rcases w with _ | ⟨h₁, w₁⟩
  · obtain ⟨r, hr, _⟩ := exists_other_endpoint_adj (Sym2.out_fst_mem (e₁ : Sym2 V))
    exact ⟨r, hr, r, hr, Or.inl rfl⟩
  · rcases w₁ with _ | ⟨h₂, w₂⟩
    · obtain ⟨_, r, hr₁, hr₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₁
      exact ⟨r, hr₁, r, hr₂, Or.inl rfl⟩
    · rcases w₂ with _ | ⟨h₃, w₃⟩
      · obtain ⟨_, x, hx₁, hxg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₁
        obtain ⟨_, y, hyg, hy₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₂
        by_cases hxy : x = y
        · subst hxy
          exact ⟨x, hx₁, x, hy₂, Or.inl rfl⟩
        · have hxy_adj : G.Adj x y := adj_of_mem_edgeSet_of_ne hxg hyg hxy
          obtain ⟨x', hx'₁, hx'x⟩ := exists_other_endpoint_adj hx₁
          exact ⟨x', hx'₁, y, hy₂, Or.inr ⟨x, hx'x, hxy_adj⟩⟩
      · rcases w₃ with _ | ⟨_, _⟩
        · obtain ⟨_, x, hx₁, hxg₁⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₁
          obtain ⟨_, p, hpg₁, hpg₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₂
          obtain ⟨_, y, hyg₂, hy₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₃
          by_cases hxp : x = p
          · subst hxp
            by_cases hxy : x = y
            · subst hxy
              exact ⟨x, hx₁, x, hy₂, Or.inl rfl⟩
            · have hxy_adj : G.Adj x y := adj_of_mem_edgeSet_of_ne hpg₂ hyg₂ hxy
              obtain ⟨x', hx'₁, hx'x⟩ := exists_other_endpoint_adj hx₁
              exact ⟨x', hx'₁, y, hy₂, Or.inr ⟨x, hx'x, hxy_adj⟩⟩
          · by_cases hpy : p = y
            · subst hpy
              have hxp_adj : G.Adj x p := adj_of_mem_edgeSet_of_ne hxg₁ hpg₁ hxp
              obtain ⟨y', hy'₂, hy'p⟩ := exists_other_endpoint_adj hy₂
              exact ⟨x, hx₁, y', hy'₂, Or.inr ⟨p, hxp_adj, hy'p.symm⟩⟩
            · exact ⟨x, hx₁, y, hy₂, Or.inr
                ⟨p, adj_of_mem_edgeSet_of_ne hxg₁ hpg₁ hxp,
                  adj_of_mem_edgeSet_of_ne hpg₂ hyg₂ hpy⟩⟩
        · simp only [SimpleGraph.Walk.length_cons] at hlen
          omega

/-- Two edges `e₁, e₂` of `G` lie at distance at most `3` in `G.lineGraph` if and only if there
exist endpoints `r ∈ e₁`, `s ∈ e₂`, and a vertex `p` adjacent to both `r` and `s` in `G`. -/
theorem lineGraph_edist_le_three_iff {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.lineGraph.edist e₁ e₂ ≤ 3 ↔
      ∃ r ∈ (e₁ : Sym2 V), ∃ s ∈ (e₂ : Sym2 V), ∃ p : V, G.Adj r p ∧ G.Adj p s := by
  constructor
  · intro hd
    obtain ⟨r, hr, s, hs, rfl | ⟨p, hrp, hps⟩⟩ :=
      exists_endpoints_eq_or_common_neighbor_of_lineGraph_edist_le_three hd
    · obtain ⟨p, _, hpr⟩ := exists_other_endpoint_adj hr
      exact ⟨r, hr, r, hs, p, hpr.symm, hpr⟩
    · exact ⟨r, hr, s, hs, p, hrp, hps⟩
  · rintro ⟨r, hr, s, hs, p, hrp, hps⟩
    let g₁ : G.edgeSet := ⟨s(r, p), G.mem_edgeSet.mpr hrp⟩
    let g₂ : G.edgeSet := ⟨s(p, s), G.mem_edgeSet.mpr hps⟩
    have hd₁ : G.lineGraph.edist e₁ g₁ ≤ 1 :=
      lineGraph_edist_le_one_of_mem hr (Sym2.mem_mk_left r p)
    have hd₂ : G.lineGraph.edist g₁ g₂ ≤ 1 :=
      lineGraph_edist_le_one_of_mem (Sym2.mem_mk_right r p) (Sym2.mem_mk_left p s)
    have hd₃ : G.lineGraph.edist g₂ e₂ ≤ 1 :=
      lineGraph_edist_le_one_of_mem (Sym2.mem_mk_right p s) hs
    calc
      G.lineGraph.edist e₁ e₂
        ≤ G.lineGraph.edist e₁ g₂ + G.lineGraph.edist g₂ e₂ :=
          SimpleGraph.edist_triangle
      _ ≤ (G.lineGraph.edist e₁ g₁ + G.lineGraph.edist g₁ g₂) + G.lineGraph.edist g₂ e₂ :=
          add_le_add SimpleGraph.edist_triangle le_rfl
      _ ≤ (1 + 1) + 1 := add_le_add (add_le_add hd₁ hd₂) hd₃
      _ = 3 := rfl

/-! ### Degree, Size, and Line-Graph Diameter of `G[H, q]` -/

/-- Every vertex `(u, α)` of `polarityProductGraph K H` has degree
`H.degree u * (Fintype.card K + 1)`. -/
theorem degree_polarityProductGraph (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V × ℙ K (Fin 3 → K)) :
    (polarityProductGraph K H).degree x = H.degree x.1 * (Fintype.card K + 1) := by
  rcases x with ⟨u, α⟩
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_polarityProductGraph, Set.ncard_prod,
    SimpleGraph.ncard_neighborSet, ncard_projPerpLine]

/-- If `H` is `d`-regular, then `polarityProductGraph K H` is `(d * (q + 1))`-regular. -/
theorem isRegularOfDegree_polarityProductGraph (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) :
    (polarityProductGraph K H).IsRegularOfDegree (d * (Fintype.card K + 1)) := by
  intro x
  rw [degree_polarityProductGraph, hreg x.1]

/-- Maximum degree identity `Δ(G[H, K]) = Δ(H) * (q + 1)` for any finite graph `H`. -/
theorem maxDegree_polarityProductGraph (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (polarityProductGraph K H).maxDegree = H.maxDegree * (Fintype.card K + 1) := by
  cases isEmpty_or_nonempty V
  · simp
  · refine le_antisymm ?_ ?_
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
      rw [degree_polarityProductGraph]
      exact Nat.mul_le_mul_right _ (H.degree_le_maxDegree x.1)
    · obtain ⟨u, hu⟩ := H.exists_maximal_degree_vertex
      obtain ⟨α⟩ := (inferInstance : Nonempty (ℙ K (Fin 3 → K)))
      have hle := (polarityProductGraph K H).degree_le_maxDegree (u, α)
      rwa [degree_polarityProductGraph, ← hu] at hle

/-- Edge count `|E(G[H, K])| = |E(H)| * (q + 1) * (q^2 + q + 1)` for any finite graph `H`. -/
theorem card_edgeFinset_polarityProductGraph (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (polarityProductGraph K H).edgeFinset.card =
      H.edgeFinset.card * (Fintype.card K + 1) * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  refine Nat.mul_left_cancel zero_lt_two ?_
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_polarityProductGraph]
  rw [Fintype.sum_prod_type]
  have hinner :
      (∑ x : V, ∑ _y : ℙ K (Fin 3 → K), H.degree (x, _y).1 * (Fintype.card K + 1)) =
        ∑ x : V, (Fintype.card K ^ 2 + Fintype.card K + 1) *
          (H.degree x * (Fintype.card K + 1)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ∑ _y : ℙ K (Fin 3 → K), H.degree x * (Fintype.card K + 1) = _
    rw [Finset.sum_const, Finset.card_univ, card_projPlane, smul_eq_mul]
  rw [hinner]
  have hsum :
      (∑ x : V, (Fintype.card K ^ 2 + Fintype.card K + 1) *
          (H.degree x * (Fintype.card K + 1))) =
        (∑ x : V, H.degree x) * (Fintype.card K + 1) *
          (Fintype.card K ^ 2 + Fintype.card K + 1) := by
    calc
      (∑ x : V, (Fintype.card K ^ 2 + Fintype.card K + 1) *
          (H.degree x * (Fintype.card K + 1)))
        = ∑ x : V, H.degree x *
            ((Fintype.card K + 1) * (Fintype.card K ^ 2 + Fintype.card K + 1)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = (∑ x : V, H.degree x) *
            ((Fintype.card K + 1) * (Fintype.card K ^ 2 + Fintype.card K + 1)) := by
            rw [Finset.sum_mul]
      _ = (∑ x : V, H.degree x) * (Fintype.card K + 1) *
            (Fintype.card K ^ 2 + Fintype.card K + 1) := by
            ring
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  ring

/-- If `ediam(L(H)) ≤ 3`, then `ediam(L(G[H, K])) ≤ 3` for every field `K`. -/
theorem ediam_lineGraph_polarityProductGraph_le_three (K : Type*) [Field K]
    {V : Type*} (H : SimpleGraph V) (hdiam : H.lineGraph.ediam ≤ 3) :
    (polarityProductGraph K H).lineGraph.ediam ≤ 3 := by
  rw [SimpleGraph.ediam_le_iff] at hdiam ⊢
  intro e f
  rcases e with ⟨e_sym, he⟩
  rcases f with ⟨f_sym, hf⟩
  induction e_sym using Sym2.ind with
  | _ ua vb =>
    induction f_sym using Sym2.ind with
    | _ zc wd =>
      rcases ua with ⟨u, a⟩
      rcases vb with ⟨v, b⟩
      rcases zc with ⟨z, c⟩
      rcases wd with ⟨w, d⟩
      have he' : H.Adj u v ∧ projOrthogonal K a b := by
        simpa [SimpleGraph.mem_edgeSet] using he
      have hf' : H.Adj z w ∧ projOrthogonal K c d := by
        simpa [SimpleGraph.mem_edgeSet] using hf
      let eH : H.edgeSet := ⟨s(u, v), H.mem_edgeSet.mpr he'.1⟩
      let fH : H.edgeSet := ⟨s(z, w), H.mem_edgeSet.mpr hf'.1⟩
      obtain ⟨r, hr, s, hs, hcond⟩ :=
        exists_endpoints_eq_or_common_neighbor_of_lineGraph_edist_le_three (hdiam eH fH)
      have hr' : ∃ α : ℙ K (Fin 3 → K), (r, α) ∈ (s((u, a), (v, b)) : Sym2 _) := by
        simp only [eH, Sym2.mem_iff] at hr
        rcases hr with rfl | rfl
        · exact ⟨a, Sym2.mem_mk_left _ _⟩
        · exact ⟨b, Sym2.mem_mk_right _ _⟩
      have hs' : ∃ β : ℙ K (Fin 3 → K), (s, β) ∈ (s((z, c), (w, d)) : Sym2 _) := by
        simp only [fH, Sym2.mem_iff] at hs
        rcases hs with rfl | rfl
        · exact ⟨c, Sym2.mem_mk_left _ _⟩
        · exact ⟨d, Sym2.mem_mk_right _ _⟩
      obtain ⟨α, hα⟩ := hr'
      obtain ⟨β, hβ⟩ := hs'
      obtain ⟨γ, hγ⟩ := projPerpLine_inter_nonempty K α β
      have hαγ : projOrthogonal K α γ := mem_projPerpLine_iff.mp hγ.1
      have hγβ : projOrthogonal K γ β := (mem_projPerpLine_iff.mp hγ.2).symm
      have hp : ∃ p : V, H.Adj r p ∧ H.Adj p s := by
        rcases hcond with rfl | hp
        · simp only [eH, Sym2.mem_iff] at hr
          rcases hr with rfl | rfl
          · exact ⟨v, he'.1, he'.1.symm⟩
          · exact ⟨u, he'.1.symm, he'.1⟩
        · exact hp
      obtain ⟨p, hrp, hps⟩ := hp
      exact lineGraph_edist_le_three_iff.mpr
        ⟨(r, α), hα, (s, β), hβ, (p, γ),
          polarityProductGraph_adj.mpr ⟨hrp, hαγ⟩,
          polarityProductGraph_adj.mpr ⟨hps, hγβ⟩⟩

/-- Completeness of `L(G[H, K])^3` whenever `L(H)^3` is complete. -/
theorem graphPower_three_lineGraph_polarityProductGraph_eq_top (K : Type*) [Field K]
    {V : Type*} (H : SimpleGraph V) (hcomp : H.lineGraph.graphPower 3 = ⊤) :
    (polarityProductGraph K H).lineGraph.graphPower 3 = ⊤ := by
  rw [← lineGraph_ediam_le_three_iff_graphPower_eq_top] at hcomp ⊢
  exact ediam_lineGraph_polarityProductGraph_le_three K H hcomp

/-- Combined properties of `polarityProductGraph K H` for a `Δ(H)`-regular graph `H` with
`ediam(L(H)) ≤ 3` over a finite field `K` of order `q = Fintype.card K`:
1. `G[H, K]` is regular of degree `Δ(G[H, K]) = Δ(H) * (q + 1)`.
2. `|E(G[H, K])| = |E(H)| * (q + 1) * (q^2 + q + 1)`.
3. `ediam(L(G[H, K])) ≤ 3`. -/
theorem polarityProductGraph_properties (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3) :
    ((polarityProductGraph K H).IsRegularOfDegree
        (H.maxDegree * (Fintype.card K + 1)) ∧
      (polarityProductGraph K H).maxDegree = H.maxDegree * (Fintype.card K + 1)) ∧
    (polarityProductGraph K H).edgeFinset.card =
      H.edgeFinset.card * (Fintype.card K + 1) * (Fintype.card K ^ 2 + Fintype.card K + 1) ∧
    (polarityProductGraph K H).lineGraph.ediam ≤ 3 :=
  ⟨⟨isRegularOfDegree_polarityProductGraph K hreg, maxDegree_polarityProductGraph K H⟩,
    card_edgeFinset_polarityProductGraph K H,
    ediam_lineGraph_polarityProductGraph_le_three K H hdiam⟩

/-! ### Specialization to Prime Powers `q = p^k` and Prime Orders `p` -/

/-- Canonical finite field `𝔽_q` of prime-power order `q`, constructed as
`GaloisField q.minFac (Nat.log q.minFac q)`. -/
def PrimePowField (q : ℕ) (hq : IsPrimePow q) : Type :=
  @GaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (Nat.log q.minFac q)

/-- `Field` instance on `PrimePowField q hq`. -/
noncomputable instance instFieldPrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Field (PrimePowField q hq) :=
  let _ : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  inferInstanceAs (Field (GaloisField q.minFac (Nat.log q.minFac q)))

/-- `Finite` instance on `PrimePowField q hq`. -/
instance instFinitePrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Finite (PrimePowField q hq) :=
  let _ : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  inferInstanceAs (Finite (GaloisField q.minFac (Nat.log q.minFac q)))

/-- `Fintype` instance on `PrimePowField q hq`. -/
noncomputable instance instFintypePrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Fintype (PrimePowField q hq) :=
  Fintype.ofFinite (PrimePowField q hq)

/-- Classical `DecidableEq` instance on `PrimePowField q hq`. -/
noncomputable instance instDecidableEqPrimePowField (q : ℕ) (hq : IsPrimePow q) :
    DecidableEq (PrimePowField q hq) :=
  Classical.decEq (PrimePowField q hq)

/-- `Nat.card (PrimePowField q hq) = q` for every prime power `q`. -/
theorem natCard_primePowField (q : ℕ) (hq : IsPrimePow q) :
    Nat.card (PrimePowField q hq) = q := by
  obtain ⟨k, _, hk_pos, hq_eq⟩ := (isPrimePow_nat_iff_bounded_log_minFac q).mp hq
  have hp : q.minFac.Prime := Nat.minFac_prime hq.ne_one
  set p := q.minFac
  have hlog : Nat.log p q = k := by
    rw [hq_eq, Nat.log_pow hp.one_lt k]
  have hk_ne : Nat.log p q ≠ 0 := by omega
  unfold PrimePowField
  let _ : Fact p.Prime := ⟨hp⟩
  rw [GaloisField.card p (Nat.log p q) hk_ne, hlog, ← hq_eq]

/-- `Fintype.card (PrimePowField q hq) = q` for every prime power `q`. -/
@[simp]
theorem card_primePowField (q : ℕ) (hq : IsPrimePow q) :
    Fintype.card (PrimePowField q hq) = q := by
  rw [Fintype.card_eq_nat_card, natCard_primePowField]

/-- The polarity product graph `G[H, q]` for a prime power `q`, realized over
`PrimePowField q hq`. -/
noncomputable abbrev polarityProductPrimePow {V : Type*} (H : SimpleGraph V)
    {q : ℕ} (hq : IsPrimePow q) :
    SimpleGraph (V × ℙ (PrimePowField q hq) (Fin 3 → PrimePowField q hq)) :=
  polarityProductGraph (PrimePowField q hq) H

/-- For any `Δ(H)`-regular graph `H` with `ediam(L(H)) ≤ 3` and every prime power `q`:
1. `G[H, q]` is regular with `Δ(G[H, q]) = Δ(H) * (q + 1)`.
2. `|E(G[H, q])| = |E(H)| * (q + 1) * (q^2 + q + 1)`.
3. `ediam(L(G[H, q])) ≤ 3`. -/
theorem polarityProductPrimePow_properties {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3)
    {q : ℕ} (hq : IsPrimePow q) :
    ((polarityProductPrimePow H hq).IsRegularOfDegree (H.maxDegree * (q + 1)) ∧
      (polarityProductPrimePow H hq).maxDegree = H.maxDegree * (q + 1)) ∧
    (polarityProductPrimePow H hq).edgeFinset.card =
      H.edgeFinset.card * (q + 1) * (q ^ 2 + q + 1) ∧
    (polarityProductPrimePow H hq).lineGraph.ediam ≤ 3 := by
  simpa [card_primePowField] using
    polarityProductGraph_properties (PrimePowField q hq) H hreg hdiam

/-- Prime-order specialization of `polarityProductGraph_properties` to `K = ZMod p` for a
prime `p`. -/
theorem polarityProductZMod_properties (p : ℕ) [Fact p.Prime]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3) :
    ((polarityProductGraph (ZMod p) H).IsRegularOfDegree (H.maxDegree * (p + 1)) ∧
      (polarityProductGraph (ZMod p) H).maxDegree = H.maxDegree * (p + 1)) ∧
    (polarityProductGraph (ZMod p) H).edgeFinset.card =
      H.edgeFinset.card * (p + 1) * (p ^ 2 + p + 1) ∧
    (polarityProductGraph (ZMod p) H).lineGraph.ediam ≤ 3 := by
  simpa [ZMod.card] using
    polarityProductGraph_properties (ZMod p) H hreg hdiam

end Papers.arxiv_2607_02698
