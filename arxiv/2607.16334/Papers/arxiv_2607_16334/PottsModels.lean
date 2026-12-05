module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.AssociatedPolymatroid
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-!
# Hypergraph Potts and Random Cluster Partition Functions

This module formalizes Section 5.1 and the algebraic equivalences and uniform specializations of
Section 5.2 of Berrekkal, Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`) under standard Lean
axioms:

## Main declarations
- `weightedClusterSum`, `multivariateRankGenFun`: general edge-weighted cluster expansion
  `∑ A ⊆ E(H), q^κ(A) ∏_{e ∈ A} v_e` and multivariate rank generating function `Z̃(q, v; r)`.
- `grimmettPotts`, `hyperPotts`, `hyperRC`: Grimmett hypergraph Potts partition function
  `Z_Gr(H; q, w)`, degree-dependent hypergraph Potts partition function `Z_P(H; q, w)`, and
  degree-dependent hypergraph random cluster partition function `Z_RC(H; q, v)`.
- `Hypergraph.IsMonochromatic`, `spinSum_eq_weightedClusterSum`, `eval₂_grimmettPotts_nat`,
  `eval₂_hyperPotts_nat`: Fortuin–Kasteleyn spin-sum representations over colorings
  `φ : V(H) → Fin q` for `q : ℕ`.
- `hyperPotts_delete_contract`, `grimmettPotts_delete_contract`, `hyperRC_delete_contract`:
  deletion-contraction recurrences (`thm:dc-ZP`).
- `mul_hyperTuttePoly_eq_eval₂_hyperRC`, `eval₂_hyperTuttePoly_eq_hyperRC`,
  `eval₂_hyperRC_eq_hyperTuttePoly`: equivalence between `T_HG` and `Z_RC` (`prop: RCTutteEquiv`,
  `eq:TasZ`, `eq: ZasT`).
- `eval₂_hyperPotts_eq_hyperTuttePoly_of_isUniform`,
  `eval₂_grimmettPotts_eq_hyperTuttePoly_of_isUniform`: `(k + 1)`-uniform specializations of
  `Z_P` and `Z_Gr` to `T_HG`, together with root-existence corollaries over algebraically closed
  fields.

## Source correspondence
- `def:HyperPottsGrim` (Section 5.1, lines 1641–1663): `grimmettPotts`, `eval₂_grimmettPotts`,
  `eval₂_grimmettPotts_add_one`, `eval₂_grimmettPotts_nat`.
- `def:HyperPotts` (Section 5.1, lines 1677–1691): `hyperPotts`, `eval₂_hyperPotts`,
  `eval₂_hyperPotts_nat`.
- `def: HyperRC` (Section 5.1, lines 1701–1706): `hyperRC`, `eval₂_hyperRC`,
  `hyperRC_eq_sum_subDeg`.
- Maximum-entropy remark (Section 5.1, lines 1771–1802): `weightedClusterSum`,
  `multivariateRankGenFun`, `weightedClusterSum_eq_mul_multivariateRankGenFun`, and univariate
  specialization lemmas.
- `thm:dc-ZP` (Section 5.1, lines 1831–1873): `hyperPotts_delete_contract`,
  `grimmettPotts_delete_contract`, `hyperRC_delete_contract`.
- `prop: RCTutteEquiv` (Section 5.2, lines 1891–1924): `mul_hyperTuttePoly_eq_eval₂_hyperRC`,
  `eval₂_hyperTuttePoly_eq_hyperRC`, `eval₂_hyperRC_eq_hyperTuttePoly`.
- Uniform specializations (Section 5.2, lines 2125–2158):
  `eval₂_hyperPotts_eq_hyperTuttePoly_of_isUniform`,
  `eval₂_grimmettPotts_eq_hyperTuttePoly_of_isUniform`,
  `exists_root_eval₂_hyperPotts_of_isUniform`, `exists_root_eval₂_grimmettPotts_of_isUniform`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Partition Functions and Edge-Weighted Cluster Expansion -/

section PartitionFunctions

universe u v
variable {V : Type u} {E : Type v}

/-- General edge-weighted Fortuin–Kasteleyn cluster expansion
`∑ A ⊆ E(H), q ^ κ_H(A) * ∏ e ∈ A, v(e)` of a hypergraph `H` over a commutative ring `R`. -/
noncomputable def weightedClusterSum {R : Type*} [CommRing R] (H : Hypergraph V E) (q : R)
    (v : E → R) : R :=
  ∑ A ∈ H.edges.powerset, q ^ H.compCount A * ∏ e ∈ A, v e

lemma weightedClusterSum_def {R : Type*} [CommRing R] (H : Hypergraph V E) (q : R)
    (v : E → R) :
    weightedClusterSum H q v =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * ∏ e ∈ A, v e := by rfl

lemma weightedClusterSum_of_edges_eq_empty {R : Type*} [CommRing R] {H : Hypergraph V E}
    (hE : H.edges = ∅) (q : R) (v : E → R) :
    weightedClusterSum H q v = q ^ H.order := by
  rw [weightedClusterSum_def, hE]
  simp

/-- The multivariate rank generating function
`Z̃(q, v; r) = ∑ A ⊆ E(H), q^{-(v(H) - κ_H(A))} * ∏ e ∈ A, v(e)` over a field `K`. -/
noncomputable def multivariateRankGenFun {K : Type*} [Field K] (H : Hypergraph V E) (q : K)
    (v : E → K) : K :=
  ∑ A ∈ H.edges.powerset, (q ^ (H.order - H.compCount A))⁻¹ * ∏ e ∈ A, v e

lemma multivariateRankGenFun_def {K : Type*} [Field K] (H : Hypergraph V E) (q : K)
    (v : E → K) :
    multivariateRankGenFun H q v =
      ∑ A ∈ H.edges.powerset, (q ^ (H.order - H.compCount A))⁻¹ * ∏ e ∈ A, v e := by rfl

/-- Factoring out `q ^ v(H)` relates `weightedClusterSum` to `multivariateRankGenFun` whenever
`q ≠ 0`. -/
theorem weightedClusterSum_eq_mul_multivariateRankGenFun {K : Type*} [Field K]
    (H : Hypergraph V E) {q : K} (hq : q ≠ 0) (v : E → K) :
    weightedClusterSum H q v = q ^ H.order * multivariateRankGenFun H q v := by
  rw [weightedClusterSum_def, multivariateRankGenFun_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hle : H.compCount A ≤ H.order := H.compCount_le_order A
  have hexp : H.order = H.compCount A + (H.order - H.compCount A) := (Nat.add_sub_of_le hle).symm
  have hpow_ne : q ^ (H.order - H.compCount A) ≠ 0 := pow_ne_zero _ hq
  have hord : q ^ H.order = q ^ H.compCount A * q ^ (H.order - H.compCount A) := by
    rw [← pow_add, ← hexp]
  calc
    q ^ H.compCount A * ∏ e ∈ A, v e
        = q ^ H.compCount A * (q ^ (H.order - H.compCount A) *
            (q ^ (H.order - H.compCount A))⁻¹) * ∏ e ∈ A, v e := by
          rw [mul_inv_cancel₀ hpow_ne, mul_one]
    _ = q ^ H.order * ((q ^ (H.order - H.compCount A))⁻¹ * ∏ e ∈ A, v e) := by
          rw [hord]; ring

/-- Grimmett's many-body hypergraph Potts partition function
`Z_Gr(H; q, w) = ∑ A ⊆ E(H), q ^ κ_H(A) * (w - 1) ^ |A|` in `ℤ[q, w]`. -/
noncomputable def grimmettPotts (H : Hypergraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * (Y₂ - 1) ^ A.card

lemma grimmettPotts_def (H : Hypergraph V E) :
    grimmettPotts H = ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * (Y₂ - 1) ^ A.card := by rfl

/-- On an edgeless hypergraph, `Z_Gr(H; q, w) = q ^ v(H)`. -/
lemma grimmettPotts_of_edges_eq_empty {H : Hypergraph V E} (hE : H.edges = ∅) :
    grimmettPotts H = X₂ ^ H.order := by
  rw [grimmettPotts_def, hE]
  simp

/-- Evaluation of `Z_Gr(H; q, w)` in any commutative ring `R` at `(q, w)`. -/
lemma eval₂_grimmettPotts {R : Type*} [CommRing R] (H : Hypergraph V E) (q w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, w] (grimmettPotts H) =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * (w - 1) ^ A.card := by
  rw [grimmettPotts_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, w]) (∑ A ∈ H.edges.powerset, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by simp

/-- Univariate specialization of `weightedClusterSum` to `Z_Gr` via `v_e = w - 1`. -/
lemma eval₂_grimmettPotts_eq_weightedClusterSum {R : Type*} [CommRing R] (H : Hypergraph V E)
    (q w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, w] (grimmettPotts H) =
      weightedClusterSum H q (fun _ ↦ w - 1) := by
  rw [eval₂_grimmettPotts, weightedClusterSum_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.prod_const]

/-- Evaluating `Z_Gr(H; q, w)` at `w = v + 1` recovers the edge-degree-independent random cluster
sum `∑ A ⊆ E(H), q ^ κ_H(A) * v ^ |A|`. -/
lemma eval₂_grimmettPotts_add_one {R : Type*} [CommRing R] (H : Hypergraph V E) (q v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, v + 1] (grimmettPotts H) =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * v ^ A.card := by
  rw [eval₂_grimmettPotts, add_sub_cancel_right]

/-- The degree-dependent hypergraph Potts partition function
`Z_P(H; q, w) = ∑ A ⊆ E(H), q ^ κ_H(A) * ∏ e ∈ A, (w ^ (d(e) - 1) - 1)` in `ℤ[q, w]`. -/
noncomputable def hyperPotts (H : Hypergraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * ∏ e ∈ A, (Y₂ ^ (H.edgeDeg e - 1) - 1)

lemma hyperPotts_def (H : Hypergraph V E) :
    hyperPotts H =
      ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * ∏ e ∈ A, (Y₂ ^ (H.edgeDeg e - 1) - 1) := by rfl

/-- On an edgeless hypergraph, `Z_P(H; q, w) = q ^ v(H)`. -/
lemma hyperPotts_of_edges_eq_empty {H : Hypergraph V E} (hE : H.edges = ∅) :
    hyperPotts H = X₂ ^ H.order := by
  rw [hyperPotts_def, hE]
  simp

/-- Evaluation of `Z_P(H; q, w)` in any commutative ring `R` at `(q, w)`. -/
lemma eval₂_hyperPotts {R : Type*} [CommRing R] (H : Hypergraph V E) (q w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, w] (hyperPotts H) =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * ∏ e ∈ A, (w ^ (H.edgeDeg e - 1) - 1) := by
  rw [hyperPotts_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, w]) (∑ A ∈ H.edges.powerset, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_mul, map_pow]
  simp

/-- Univariate specialization of `weightedClusterSum` to `Z_P` via `v_e = w^(d(e) - 1) - 1`. -/
lemma eval₂_hyperPotts_eq_weightedClusterSum {R : Type*} [CommRing R] (H : Hypergraph V E)
    (q w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, w] (hyperPotts H) =
      weightedClusterSum H q (fun e ↦ w ^ (H.edgeDeg e - 1) - 1) := by
  rw [eval₂_hyperPotts, weightedClusterSum_def]

/-- On `2`-uniform hypergraphs (multigraphs), `Z_P` and `Z_Gr` coincide. -/
theorem hyperPotts_eq_grimmettPotts_of_isUniform_two {H : Hypergraph V E} (hH : H.IsUniform 2) :
    hyperPotts H = grimmettPotts H := by
  rw [hyperPotts_def, grimmettPotts_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hprod : (∏ e ∈ A, (Y₂ ^ (H.edgeDeg e - 1) - 1)) = (Y₂ - 1) ^ A.card := by
    calc
      (∏ e ∈ A, (Y₂ ^ (H.edgeDeg e - 1) - 1)) = ∏ _e ∈ A, (Y₂ - 1) :=
        Finset.prod_congr rfl fun e he ↦ by rw [hH e (hAE he)]; simp
      _ = (Y₂ - 1) ^ A.card := Finset.prod_const _
  rw [hprod]

/-- The degree-dependent hypergraph random cluster partition function
`Z_RC(H; q, v) = ∑ A ⊆ E(H), q ^ κ_H(A) * ∏ e ∈ A, v ^ (d(e) - 1)` in `ℤ[q, v]`. -/
noncomputable def hyperRC (H : Hypergraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * ∏ e ∈ A, Y₂ ^ (H.edgeDeg e - 1)

lemma hyperRC_def (H : Hypergraph V E) :
    hyperRC H = ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * ∏ e ∈ A, Y₂ ^ (H.edgeDeg e - 1) := by
  rfl

/-- On an edgeless hypergraph, `Z_RC(H; q, v) = q ^ v(H)`. -/
lemma hyperRC_of_edges_eq_empty {H : Hypergraph V E} (hE : H.edges = ∅) :
    hyperRC H = X₂ ^ H.order := by
  rw [hyperRC_def, hE]
  simp

/-- Evaluation of `Z_RC(H; q, v)` in any commutative ring `R` at `(q, v)`. -/
lemma eval₂_hyperRC {R : Type*} [CommRing R] (H : Hypergraph V E) (q v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, v] (hyperRC H) =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * ∏ e ∈ A, v ^ (H.edgeDeg e - 1) := by
  rw [hyperRC_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, v]) (∑ A ∈ H.edges.powerset, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_mul, map_pow]
  simp

/-- Univariate specialization of `weightedClusterSum` to `Z_RC` via `v_e = v^(d(e) - 1)`. -/
lemma eval₂_hyperRC_eq_weightedClusterSum {R : Type*} [CommRing R] (H : Hypergraph V E)
    (q v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, v] (hyperRC H) =
      weightedClusterSum H q (fun e ↦ v ^ (H.edgeDeg e - 1)) := by
  rw [eval₂_hyperRC, weightedClusterSum_def]

lemma sum_edgeDeg_sub_one {H : Hypergraph V E} {A : Finset E}
    (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) :
    ∑ e ∈ A, (H.edgeDeg e - 1) = H.subDeg A - A.card := by
  have hadd : (∑ e ∈ A, (H.edgeDeg e - 1)) + A.card = H.subDeg A := by
    calc
      (∑ e ∈ A, (H.edgeDeg e - 1)) + A.card
          = (∑ e ∈ A, (H.edgeDeg e - 1)) + ∑ _e ∈ A, 1 := by simp
      _ = ∑ e ∈ A, (H.edgeDeg e - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ e ∈ A, H.edgeDeg e :=
            Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hne e he)
      _ = H.subDeg A := H.subDeg_def A |>.symm
  omega

/-- When every hyperedge of `H` is nonempty (`1 ≤ d(e)`), the edge product in `Z_RC` collapses to
`v ^ (d(A) - |A|)`. -/
lemma hyperRC_eq_sum_subDeg {H : Hypergraph V E} (hH : H.HasNonemptyEdges) :
    hyperRC H = ∑ A ∈ H.edges.powerset, X₂ ^ H.compCount A * Y₂ ^ (H.subDeg A - A.card) := by
  rw [hyperRC_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  rw [Finset.prod_pow_eq_pow_sum, sum_edgeDeg_sub_one fun e he ↦ hH e (hAE he)]

lemma eval₂_hyperRC_eq_sum_subDeg {R : Type*} [CommRing R] {H : Hypergraph V E}
    (hH : H.HasNonemptyEdges) (q v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, v] (hyperRC H) =
      ∑ A ∈ H.edges.powerset, q ^ H.compCount A * v ^ (H.subDeg A - A.card) := by
  rw [eval₂_hyperRC]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  rw [Finset.prod_pow_eq_pow_sum, sum_edgeDeg_sub_one fun e he ↦ hH e (hAE he)]

end PartitionFunctions

/-! ### 2. Fortuin–Kasteleyn Spin-Sum Representations for `q : ℕ` -/

namespace Hypergraph

section Monochromatic

universe u v
variable {V : Type u} {E : Type v}

/-- Every vertex appearing in `H.inc e` belongs to `H.verts` (since inactive edge indices have
`H.inc e = 0`). -/
lemma mem_verts_of_mem_inc {H : Hypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    v ∈ H.verts := by
  by_cases he : e ∈ H.edges
  · exact H.inc_subset_verts he hv
  · rw [H.inc_eq_zero_of_notMem he] at hv
    exact (Multiset.notMem_zero v hv).elim

/-- A hyperedge `e` of `H` is monochromatic under a vertex coloring `φ : H.verts → C` if every
pair of vertices in `H.inc e` receives the same color. -/
def IsMonochromatic {C : Type*} (H : Hypergraph V E) (φ : H.verts → C) (e : E) : Prop :=
  ∀ ⦃a⦄ (ha : a ∈ H.inc e) ⦃b⦄ (hb : b ∈ H.inc e),
    φ ⟨a, H.mem_verts_of_mem_inc ha⟩ = φ ⟨b, H.mem_verts_of_mem_inc hb⟩

lemma isMonochromatic_iff {C : Type*} (H : Hypergraph V E) (φ : H.verts → C) (e : E) :
    H.IsMonochromatic φ e ↔
      ∀ ⦃a⦄ (ha : a ∈ H.inc e) ⦃b⦄ (hb : b ∈ H.inc e),
        φ ⟨a, H.mem_verts_of_mem_inc ha⟩ = φ ⟨b, H.mem_verts_of_mem_inc hb⟩ := by rfl

/-- The subset of active hyperedges of `H` that are monochromatic under `φ : H.verts → C`. -/
noncomputable def monochromaticEdges {C : Type*} (H : Hypergraph V E)
    (φ : H.verts → C) : Finset E :=
  @Finset.filter E (H.IsMonochromatic φ) (Classical.decPred _) H.edges

@[simp] lemma mem_monochromaticEdges_iff {C : Type*} {H : Hypergraph V E} {φ : H.verts → C}
    {e : E} : e ∈ H.monochromaticEdges φ ↔ e ∈ H.edges ∧ H.IsMonochromatic φ e := by
  exact @Finset.mem_filter E (H.IsMonochromatic φ) (Classical.decPred _) H.edges e

/-- Colorings `φ : H.verts → C` that make every hyperedge in `A ⊆ E(H)` monochromatic correspond
bijectively to component colorings `(H.toMultiHypergraph.edgeSub A).components → C`. -/
noncomputable def monochromaticEquiv {C : Type*} (H : Hypergraph V E) {A : Finset E}
    (hA : A ⊆ H.edges) :
    {φ : H.verts → C // ∀ e ∈ A, H.IsMonochromatic φ e} ≃
      ((H.toMultiHypergraph.edgeSub (A : Set E)).components → C) := by
  let G := H.toMultiHypergraph.edgeSub (A : Set E)
  have hV_eq : G.vertexSet = (H.verts : Set V) :=
    MultiHypergraph.edgeSub_vertexSet H.toMultiHypergraph (A : Set E)
  have hE_eq : G.edgeSet = (fun e : E ↦ (H.support e : Set V)) '' (A : Set E) := by
    rw [MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges,
      Set.inter_eq_left.mpr (Finset.coe_subset.mpr hA)]
    rfl
  have hconst : ∀ (φ : H.verts → C), (∀ e ∈ A, H.IsMonochromatic φ e) →
      ∀ {u w : V}, G.VertReachable u w →
        ∀ (hu : u ∈ H.verts) (hw : w ∈ H.verts), φ ⟨u, hu⟩ = φ ⟨w, hw⟩ := by
    intro φ hmono u w hreach
    rcases hreach with ⟨-, -, hrel⟩
    induction hrel with
    | refl => intro _ _; rfl
    | @tail b c _ hadj ih =>
      intro hu hcV
      rw [_root_.Hypergraph.Adj, hE_eq] at hadj
      obtain ⟨_, ⟨e, heA, rfl⟩, hb, hc⟩ := hadj
      have hb_inc : b ∈ H.inc e := (H.mem_support_iff e b).mp hb
      have hc_inc : c ∈ H.inc e := (H.mem_support_iff e c).mp hc
      have hbV : b ∈ H.verts := H.mem_verts_of_mem_inc hb_inc
      exact (ih hu hbV).trans ((hmono e heA) hb_inc hc_inc)
  refine
    { toFun := fun φ K ↦
        let hne := G.nonempty_of_mem_components K.2
        have hxG : hne.choose ∈ G.vertexSet :=
          G.subset_vertexSet_of_mem_components K.2 hne.choose_spec
        have hxV : hne.choose ∈ H.verts := Finset.mem_coe.mp (hV_eq ▸ hxG)
        φ.1 ⟨hne.choose, hxV⟩
      invFun := fun ψ ↦
        ⟨fun v ↦ ψ ⟨G.componentOf v.1,
            G.componentOf_mem_components (hV_eq.symm ▸ Finset.mem_coe.mpr v.2)⟩,
          fun e heA a ha b hb ↦ by
            have haV : a ∈ H.verts := H.mem_verts_of_mem_inc ha
            have heG : (H.support e : Set V) ∈ G.edgeSet := by
              rw [hE_eq]; exact ⟨e, heA, rfl⟩
            have hreach : G.VertReachable a b :=
              _root_.Hypergraph.VertReachable.of_mem_edgeSet heG
                ((H.mem_support_iff e a).mpr ha) ((H.mem_support_iff e b).mpr hb)
            have hcomp : G.componentOf a = G.componentOf b :=
              (G.componentOf_eq_componentOf_iff (hV_eq.symm ▸ Finset.mem_coe.mpr haV)).mpr hreach
            exact congrArg ψ (Subtype.ext hcomp)⟩
      left_inv := fun φ ↦ by
        ext v
        dsimp only
        set K : G.components :=
          ⟨G.componentOf v.1,
            G.componentOf_mem_components (hV_eq.symm ▸ Finset.mem_coe.mpr v.2)⟩
        let hne := G.nonempty_of_mem_components K.2
        have hxK : hne.choose ∈ G.componentOf v.1 := hne.choose_spec
        have hxG : hne.choose ∈ G.vertexSet :=
          G.subset_vertexSet_of_mem_components K.2 hne.choose_spec
        have hxV : hne.choose ∈ H.verts := Finset.mem_coe.mp (hV_eq ▸ hxG)
        have hreach : G.VertReachable v.1 hne.choose := G.mem_componentOf_iff.mp hxK
        exact (hconst φ.1 φ.2 hreach v.2 hxV).symm
      right_inv := fun ψ ↦ by
        ext K
        dsimp only
        let hne := G.nonempty_of_mem_components K.2
        have hcomp : G.componentOf hne.choose = K.1 :=
          G.componentOf_eq_of_mem_components K.2 hne.choose_spec
        exact congrArg ψ (Subtype.ext hcomp) }

/-- The number of `q`-colorings `φ : H.verts → Fin q` making every hyperedge in `A ⊆ E(H)`
monochromatic is `q ^ κ_H(A)`. -/
theorem card_monochromatic_eq_pow_compCount (H : Hypergraph V E) {A : Finset E}
    (hA : A ⊆ H.edges) (q : ℕ) :
    Nat.card {φ : H.verts → Fin q // ∀ e ∈ A, H.IsMonochromatic φ e} = q ^ H.compCount A := by
  let G := H.toMultiHypergraph.edgeSub (A : Set E)
  have hV_fin : G.vertexSet.Finite := by
    rw [MultiHypergraph.edgeSub_vertexSet]
    exact H.verts.finite_toSet
  have hG_fin : Finite G.components := (G.finite_components hV_fin).to_subtype
  have hcard_G : Nat.card G.components = H.compCount A := by
    rw [Nat.card_coe_set_eq, ← _root_.Hypergraph.componentCount_def,
      ← MultiHypergraph.edgeCompCount_def, ← H.compCount_def]
  calc
    Nat.card {φ : H.verts → Fin q // ∀ e ∈ A, H.IsMonochromatic φ e}
        = Nat.card (G.components → Fin q) := Nat.card_congr (H.monochromaticEquiv hA)
    _ = (Nat.card (Fin q)) ^ (Nat.card G.components) := @Nat.card_fun G.components (Fin q) hG_fin
    _ = q ^ H.compCount A := by rw [Nat.card_eq_fintype_card, Fintype.card_fin, hcard_G]

end Monochromatic

end Hypergraph

section SpinSum

universe u v
variable {V : Type u} {E : Type v}

/-- General Fortuin–Kasteleyn identity relating the spin sum over `q`-colorings `H.verts → Fin q`
with monochromatic edge weights `u : E → R` to the subset cluster expansion with weights
`u e - 1`. -/
theorem spinSum_eq_weightedClusterSum {R : Type*} [CommRing R] [DecidableEq V]
    (H : Hypergraph V E) (q : ℕ) (u : E → R) :
    (∑ φ : H.verts → Fin q, ∏ e ∈ H.monochromaticEdges φ, u e) =
      weightedClusterSum H (q : R) (fun e ↦ u e - 1) := by
  classical
  have hprod_expand : ∀ φ : H.verts → Fin q,
      (∏ e ∈ H.monochromaticEdges φ, u e) =
        ∑ A ∈ H.edges.powerset,
          if (∀ e ∈ A, H.IsMonochromatic φ e) then ∏ e ∈ A, (u e - 1) else 0 := by
    intro φ
    have hfilt : H.monochromaticEdges φ = H.edges.filter (H.IsMonochromatic φ) := by
      ext e; simp
    rw [hfilt, Finset.prod_filter]
    have hrew : (∏ e ∈ H.edges, if H.IsMonochromatic φ e then u e else 1) =
        ∏ e ∈ H.edges, ((if H.IsMonochromatic φ e then u e - 1 else 0) + 1) := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [hrew, Finset.prod_add_one]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hmono : ∀ e ∈ A, H.IsMonochromatic φ e
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hmono).elim]
      exact Finset.prod_congr rfl fun e he ↦
        ite_eq_left_iff.mpr fun h ↦ (h (hmono e he)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmono h).elim]
      push Not at hmono
      obtain ⟨e, heA, hne⟩ := hmono
      exact Finset.prod_eq_zero heA (ite_eq_right_iff.mpr fun h ↦ (hne h).elim)
  simp_rw [hprod_expand]
  rw [Finset.sum_comm, weightedClusterSum_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hcard : #(Finset.univ.filter (fun φ : H.verts → Fin q ↦ ∀ e ∈ A, H.IsMonochromatic φ e)) =
      q ^ H.compCount A := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      H.card_monochromatic_eq_pow_compCount hAE q]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]

/-- Spin-sum representation of Grimmett's hypergraph Potts partition function `Z_Gr(H; q, w)` for
`q : ℕ`. -/
theorem eval₂_grimmettPotts_nat {R : Type*} [CommRing R] [DecidableEq V] (H : Hypergraph V E)
    (q : ℕ) (w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![(q : R), w] (grimmettPotts H) =
      ∑ φ : H.verts → Fin q, ∏ _e ∈ H.monochromaticEdges φ, w := by
  rw [eval₂_grimmettPotts_eq_weightedClusterSum, spinSum_eq_weightedClusterSum]

/-- Spin-sum representation of the degree-dependent hypergraph Potts partition function
`Z_P(H; q, w)` for `q : ℕ`. -/
theorem eval₂_hyperPotts_nat {R : Type*} [CommRing R] [DecidableEq V] (H : Hypergraph V E)
    (q : ℕ) (w : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![(q : R), w] (hyperPotts H) =
      ∑ φ : H.verts → Fin q,
        ∏ e ∈ H.monochromaticEdges φ, w ^ (H.edgeDeg e - 1) := by
  rw [eval₂_hyperPotts_eq_weightedClusterSum, spinSum_eq_weightedClusterSum]

end SpinSum

/-! ### 3. Deletion-Contraction Recurrences for Partition Functions -/

section DeletionContraction

universe u v
variable {V : Type u} {E : Type v}

/-- General deletion-contraction recurrence for the edge-weighted cluster sum on any hypergraph
`H` and active hyperedge `e ∈ E(H)`. -/
theorem weightedClusterSum_delete_contract {R : Type*} [CommRing R] (H : Hypergraph V E)
    (q : R) (v : E → R) {e : E} (he : e ∈ H.edges) :
    weightedClusterSum H q v =
      weightedClusterSum (H.deleteEdge e) q v +
        v e * weightedClusterSum (H.contractEdge e) q v := by
  classical
  have hdel_edges : (H.deleteEdge e).edges = H.edges.erase e := by
    ext f; simp [Hypergraph.mem_deleteEdge_edges_iff]
  have hcon_edges : (H.contractEdge e).edges = H.edges.erase e := by
    ext f; simp [Hypergraph.mem_contractEdge_edges_iff]
  have hpow : H.edges.powerset =
      (H.edges.erase e).powerset ∪ ((H.edges.erase e).powerset.image (insert e)) := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · by_cases heA : e ∈ A
      · exact Or.inr ⟨A.erase e, fun x hx ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hA (Finset.mem_erase.mp hx).2⟩, Finset.insert_erase heA⟩
      · exact Or.inl fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ heA (h ▸ hx), hA hx⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e H.edges)
      · exact Finset.insert_subset_iff.mpr ⟨he, hB.trans (Finset.erase_subset e H.edges)⟩
  have hdisj : Disjoint (H.edges.erase e).powerset
      ((H.edges.erase e).powerset.image (insert e)) := Finset.disjoint_left.mpr fun A hA hAim ↦ by
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAim
    exact (Finset.notMem_erase e H.edges) (Finset.mem_powerset.mp hA (Finset.mem_insert_self e B))
  have hinj : Set.InjOn (insert e) ((H.edges.erase e).powerset : Set (Finset E)) := by
    rintro B₁ hB₁ B₂ hB₂ hEq
    have he₁ : e ∉ B₁ := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB₁ h)
    have he₂ : e ∉ B₂ := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB₂ h)
    simpa [Finset.erase_insert he₁, Finset.erase_insert he₂] using
      congrArg (fun S : Finset E ↦ S.erase e) hEq
  rw [weightedClusterSum_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  · rw [weightedClusterSum_def, hdel_edges]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have heA : e ∉ A := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hA h)
    rw [H.deleteEdge_compCount heA]
  · rw [weightedClusterSum_def, hcon_edges, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have heB : e ∉ B := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB h)
    rw [H.contractEdge_compCount_insert heB, Finset.prod_insert heB]
    ring

/-- Deletion-contraction recurrence for the degree-dependent hypergraph Potts partition function
`Z_P`: for any hypergraph `H` and `e ∈ E(H)`,
`Z_P(H; q, w) = Z_P(H \ e; q, w) + (w^(d(e) - 1) - 1) * Z_P(H / e; q, w)`. -/
theorem hyperPotts_delete_contract (H : Hypergraph V E) {e : E} (he : e ∈ H.edges) :
    hyperPotts H =
      hyperPotts (H.deleteEdge e) +
        (Y₂ ^ (H.edgeDeg e - 1) - 1) * hyperPotts (H.contractEdge e) := by
  let v : E → MvPolynomial (Fin 2) ℤ := fun f ↦ Y₂ ^ (H.edgeDeg f - 1) - 1
  have hH : hyperPotts H = weightedClusterSum H X₂ v := by
    rw [hyperPotts_def, weightedClusterSum_def]
  have hdel : hyperPotts (H.deleteEdge e) = weightedClusterSum (H.deleteEdge e) X₂ v := by
    rw [hyperPotts_def, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    congr 1
    exact Finset.prod_congr rfl fun f hf ↦ by
      rw [H.deleteEdge_edgeDeg_of_ne (Hypergraph.mem_deleteEdge_edges_iff.mp (hAE hf)).1]
  have hcon : hyperPotts (H.contractEdge e) = weightedClusterSum (H.contractEdge e) X₂ v := by
    rw [hyperPotts_def, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    congr 1
    exact Finset.prod_congr rfl fun f hf ↦ by
      rw [H.contractEdge_edgeDeg_of_ne (Hypergraph.mem_contractEdge_edges_iff.mp (hAE hf)).1]
  rw [hH, hdel, hcon]
  exact weightedClusterSum_delete_contract H X₂ v he

/-- Deletion-contraction recurrence for Grimmett's hypergraph Potts partition function `Z_Gr`:
for any hypergraph `H` and `e ∈ E(H)`,
`Z_Gr(H; q, w) = Z_Gr(H \ e; q, w) + (w - 1) * Z_Gr(H / e; q, w)`. -/
theorem grimmettPotts_delete_contract (H : Hypergraph V E) {e : E} (he : e ∈ H.edges) :
    grimmettPotts H =
      grimmettPotts (H.deleteEdge e) + (Y₂ - 1) * grimmettPotts (H.contractEdge e) := by
  have h_eq : ∀ {W : Type u} (G : Hypergraph W E),
      grimmettPotts G = weightedClusterSum G X₂ (fun _ ↦ Y₂ - 1) := by
    intro W G
    rw [grimmettPotts_def, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.prod_const]
  rw [h_eq H, h_eq (H.deleteEdge e), h_eq (H.contractEdge e)]
  exact weightedClusterSum_delete_contract H X₂ (fun _ ↦ Y₂ - 1) he

/-- Deletion-contraction recurrence for the degree-dependent hypergraph random cluster partition
function `Z_RC`: for any hypergraph `H` and `e ∈ E(H)`,
`Z_RC(H; q, v) = Z_RC(H \ e; q, v) + v^(d(e) - 1) * Z_RC(H / e; q, v)`. -/
theorem hyperRC_delete_contract (H : Hypergraph V E) {e : E} (he : e ∈ H.edges) :
    hyperRC H =
      hyperRC (H.deleteEdge e) + Y₂ ^ (H.edgeDeg e - 1) * hyperRC (H.contractEdge e) := by
  let v : E → MvPolynomial (Fin 2) ℤ := fun f ↦ Y₂ ^ (H.edgeDeg f - 1)
  have hH : hyperRC H = weightedClusterSum H X₂ v := by
    rw [hyperRC_def, weightedClusterSum_def]
  have hdel : hyperRC (H.deleteEdge e) = weightedClusterSum (H.deleteEdge e) X₂ v := by
    rw [hyperRC_def, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    congr 1
    exact Finset.prod_congr rfl fun f hf ↦ by
      rw [H.deleteEdge_edgeDeg_of_ne (Hypergraph.mem_deleteEdge_edges_iff.mp (hAE hf)).1]
  have hcon : hyperRC (H.contractEdge e) = weightedClusterSum (H.contractEdge e) X₂ v := by
    rw [hyperRC_def, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    congr 1
    exact Finset.prod_congr rfl fun f hf ↦ by
      rw [H.contractEdge_edgeDeg_of_ne (Hypergraph.mem_contractEdge_edges_iff.mp (hAE hf)).1]
  rw [hH, hdel, hcon]
  exact weightedClusterSum_delete_contract H X₂ v he

end DeletionContraction

/-! ### 4. Equivalence of `T_HG` and `Z_RC` -/

section RCTutteEquivalence

universe u v
variable {V : Type u} {E : Type v}

/-- Cleared-denominator ring relation between `T_HG(H; x, y)` and
`Z_RC(H; (x - 1)(y - 1), y - 1)` over any commutative ring `R`. -/
theorem mul_eval₂_hyperTuttePoly_eq_hyperRC {R : Type*} [CommRing R] {H : Hypergraph V E}
    (hH : H.HasNonemptyEdges) (x y : R) :
    (x - 1) ^ H.totalCompCount * (y - 1) ^ H.order *
        MvPolynomial.eval₂ (Int.castRingHom R) ![x, y] (hyperTuttePoly H) =
      MvPolynomial.eval₂ (Int.castRingHom R) ![(x - 1) * (y - 1), y - 1] (hyperRC H) := by
  rw [eval₂_hyperTuttePoly, eval₂_hyperRC_eq_sum_subDeg hH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hkA : H.totalCompCount ≤ H.compCount A := H.totalCompCount_le_compCount hAE
  have hnonneg : H.order + A.card ≤ H.subDeg A + H.compCount A :=
    H.order_add_card_le_subDeg_add_compCount hH hAE
  have hcard : A.card ≤ H.subDeg A := H.card_le_subDeg_of_forall fun e he ↦ hH e (hAE he)
  have hx : H.totalCompCount + (H.compCount A - H.totalCompCount) = H.compCount A := by omega
  have hy : H.order + (H.subDeg A + H.compCount A - (H.order + A.card)) =
      H.compCount A + (H.subDeg A - A.card) := by omega
  calc
    (x - 1) ^ H.totalCompCount * (y - 1) ^ H.order *
        ((x - 1) ^ (H.compCount A - H.totalCompCount) *
          (y - 1) ^ (H.subDeg A + H.compCount A - (H.order + A.card)))
        = ((x - 1) ^ H.totalCompCount * (x - 1) ^ (H.compCount A - H.totalCompCount)) *
            ((y - 1) ^ H.order *
              (y - 1) ^ (H.subDeg A + H.compCount A - (H.order + A.card))) := by ring
    _ = (x - 1) ^ H.compCount A * (y - 1) ^ (H.compCount A + (H.subDeg A - A.card)) := by
          rw [← pow_add, ← pow_add, hx, hy]
    _ = ((x - 1) * (y - 1)) ^ H.compCount A * (y - 1) ^ (H.subDeg A - A.card) := by
          rw [pow_add, mul_pow]; ring

/-- Cleared-denominator polynomial identity in `MvPolynomial (Fin 2) ℤ`:
`(x - 1)^κ(H) * (y - 1)^v(H) * T_HG(H; x, y) = Z_RC(H; (x - 1)(y - 1), y - 1)`. -/
theorem mul_hyperTuttePoly_eq_eval₂_hyperRC {H : Hypergraph V E} (hH : H.HasNonemptyEdges) :
    (X₂ - 1) ^ H.totalCompCount * (Y₂ - 1) ^ H.order * hyperTuttePoly H =
      MvPolynomial.eval₂ MvPolynomial.C ![(X₂ - 1) * (Y₂ - 1), Y₂ - 1] (hyperRC H) := by
  have heval_id : ∀ P : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X₂, Y₂] P = P := by
    intro P
    have hc : Int.castRingHom (MvPolynomial (Fin 2) ℤ) = MvPolynomial.C := by
      ext n; simp
    have hvars : (![X₂, Y₂] : Fin 2 → MvPolynomial (Fin 2) ℤ) = MvPolynomial.X := by
      ext i; fin_cases i <;> rfl
    rw [hc, hvars, MvPolynomial.eval₂_eta]
  have hc : Int.castRingHom (MvPolynomial (Fin 2) ℤ) = MvPolynomial.C := by ext n; simp
  rw [← heval_id (hyperTuttePoly H), ← hc]
  exact mul_eval₂_hyperTuttePoly_eq_hyperRC hH X₂ Y₂

/-- Realizing `T_HG` as an evaluation of `Z_RC` over any field `K` (`x ≠ 1`, `y ≠ 1`):
`T_HG(H; x, y) = (x - 1)^(-κ(H)) * (y - 1)^(-v(H)) * Z_RC(H; (x - 1)(y - 1), y - 1)`. -/
theorem eval₂_hyperTuttePoly_eq_hyperRC {K : Type*} [Field K] {H : Hypergraph V E}
    (hH : H.HasNonemptyEdges) {x y : K} (hx : x ≠ 1) (hy : y ≠ 1) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (hyperTuttePoly H) =
      (x - 1)⁻¹ ^ H.totalCompCount * (y - 1)⁻¹ ^ H.order *
        MvPolynomial.eval₂ (Int.castRingHom K) ![(x - 1) * (y - 1), y - 1] (hyperRC H) := by
  have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  rw [← mul_eval₂_hyperTuttePoly_eq_hyperRC hH x y]
  have h1 : (x - 1)⁻¹ ^ H.totalCompCount * (x - 1) ^ H.totalCompCount = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hx0)]
  have h2 : (y - 1)⁻¹ ^ H.order * (y - 1) ^ H.order = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hy0)]
  calc
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (hyperTuttePoly H)
        = ((x - 1)⁻¹ ^ H.totalCompCount * (x - 1) ^ H.totalCompCount) *
            ((y - 1)⁻¹ ^ H.order * (y - 1) ^ H.order) *
              MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (hyperTuttePoly H) := by
          rw [h1, h2, one_mul, one_mul]
    _ = (x - 1)⁻¹ ^ H.totalCompCount * (y - 1)⁻¹ ^ H.order *
          ((x - 1) ^ H.totalCompCount * (y - 1) ^ H.order *
            MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (hyperTuttePoly H)) := by ring

/-- Realizing `Z_RC` as an evaluation of `T_HG` over any field `K` for `v ≠ 0`:
`Z_RC(H; q, v) = q^κ(H) * v^(v(H) - κ(H)) * T_HG(H; 1 + q / v, 1 + v)`. -/
theorem eval₂_hyperRC_eq_hyperTuttePoly {K : Type*} [Field K] {H : Hypergraph V E}
    (hH : H.HasNonemptyEdges) (q : K) {v : K} (hv : v ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![q, v] (hyperRC H) =
      q ^ H.totalCompCount * v ^ (H.order - H.totalCompCount) *
        MvPolynomial.eval₂ (Int.castRingHom K) ![1 + q / v, 1 + v] (hyperTuttePoly H) := by
  rw [eval₂_hyperRC_eq_sum_subDeg hH, eval₂_hyperTuttePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hkA : H.totalCompCount ≤ H.compCount A := H.totalCompCount_le_compCount hAE
  have hordA : H.compCount A ≤ H.order := H.compCount_le_order A
  have hnonneg : H.order + A.card ≤ H.subDeg A + H.compCount A :=
    H.order_add_card_le_subDeg_add_compCount hH hAE
  have hcard : A.card ≤ H.subDeg A := H.card_le_subDeg_of_forall fun e he ↦ hH e (hAE he)
  rw [add_sub_cancel_left, add_sub_cancel_left, div_eq_mul_inv, mul_pow]
  have hq_exp : H.totalCompCount + (H.compCount A - H.totalCompCount) = H.compCount A := by omega
  have hv_split : H.order - H.totalCompCount =
      (H.order - H.compCount A) + (H.compCount A - H.totalCompCount) := by omega
  have hv_cancel : v ^ (H.compCount A - H.totalCompCount) *
      v⁻¹ ^ (H.compCount A - H.totalCompCount) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hv)]
  have hv_exp : (H.order - H.compCount A) +
      (H.subDeg A + H.compCount A - (H.order + A.card)) = H.subDeg A - A.card := by omega
  calc
    q ^ H.compCount A * v ^ (H.subDeg A - A.card)
        = (q ^ H.totalCompCount * q ^ (H.compCount A - H.totalCompCount)) *
            (v ^ (H.order - H.compCount A) *
              (v ^ (H.compCount A - H.totalCompCount) *
                v⁻¹ ^ (H.compCount A - H.totalCompCount)) *
              v ^ (H.subDeg A + H.compCount A - (H.order + A.card))) := by
          rw [← pow_add, hq_exp, hv_cancel, mul_one, ← pow_add, hv_exp]
    _ = q ^ H.totalCompCount *
          (v ^ (H.order - H.compCount A) * v ^ (H.compCount A - H.totalCompCount)) *
          ((q ^ (H.compCount A - H.totalCompCount) *
              v⁻¹ ^ (H.compCount A - H.totalCompCount)) *
            v ^ (H.subDeg A + H.compCount A - (H.order + A.card))) := by ring
    _ = q ^ H.totalCompCount * v ^ (H.order - H.totalCompCount) *
          (q ^ (H.compCount A - H.totalCompCount) *
              v⁻¹ ^ (H.compCount A - H.totalCompCount) *
            v ^ (H.subDeg A + H.compCount A - (H.order + A.card))) := by
          rw [← pow_add, ← hv_split]

end RCTutteEquivalence

/-! ### 5. Uniform `(k + 1)`-Hypergraph Specializations -/

section UniformSpecializations

universe u v
variable {V : Type u} {E : Type v}

private lemma weightedClusterSum_const_eq_hyperTuttePoly_aux {K : Type*} [Field K] {k : ℕ}
    (hk : 1 ≤ k) (q : K) {b : K} (hb : b ≠ 0) :
    ∀ (n : ℕ) {W : Type u} (H : Hypergraph W E),
      H.size = n → H.IsUniform (k + 1) →
      weightedClusterSum H q (fun _ ↦ b ^ k) =
        q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
          MvPolynomial.eval₂ (Int.castRingHom K) ![q / b + 1, b + 1] (hyperTuttePoly H)
  | 0, _, H, hn, _ => by
      have hE : H.edges = ∅ := Finset.card_eq_zero.mp hn
      have htot : H.totalCompCount = H.order := by
        rw [Hypergraph.totalCompCount_def, hE, Hypergraph.compCount_empty]
      rw [weightedClusterSum_of_edges_eq_empty hE, hyperTuttePoly_of_edges_eq_empty hE, htot,
        Nat.sub_self, pow_zero, mul_one, MvPolynomial.eval₂_one, mul_one]
  | n + 1, _, H, hn, hH => by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [← H.size_def, hn]; omega)
      have hsz_del : (H.deleteEdge e).size = n := by have := H.deleteEdge_size he; omega
      have hsz_con : (H.contractEdge e).size = n := by have := H.contractEdge_size he; omega
      have hH_ne : H.HasNonemptyEdges := fun f hf ↦ by rw [hH f hf]; omega
      have ih_del := weightedClusterSum_const_eq_hyperTuttePoly_aux hk q hb n (H.deleteEdge e)
        hsz_del (H.deleteEdge_isUniform hH e)
      have ih_con := weightedClusterSum_const_eq_hyperTuttePoly_aux hk q hb n (H.contractEdge e)
        hsz_con (H.contractEdge_isUniform hH e)
      rw [weightedClusterSum_delete_contract H q (fun _ ↦ b ^ k) he, ih_del, ih_con,
        hyperTuttePoly_delete_contract hH_ne he]
      change _ = q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
        (MvPolynomial.eval₂Hom (Int.castRingHom K) ![q / b + 1, b + 1] _)
      rw [map_add, map_mul, map_mul, map_pow, map_pow]
      have hx_eval : (MvPolynomial.eval₂Hom (Int.castRingHom K) ![q / b + 1, b + 1]) (X₂ - 1) =
          q / b := by simp
      have hy_eval : (MvPolynomial.eval₂Hom (Int.castRingHom K) ![q / b + 1, b + 1]) (Y₂ - 1) =
          b := by simp
      rw [hx_eval, hy_eval, mul_add]
      congr 1
      · let Tdel := (MvPolynomial.eval₂Hom (Int.castRingHom K) ![q / b + 1, b + 1])
          (hyperTuttePoly (H.deleteEdge e))
        change q ^ (H.deleteEdge e).totalCompCount *
            b ^ ((H.deleteEdge e).order - (H.deleteEdge e).totalCompCount) * Tdel =
          q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) * ((q / b) ^ H.delta e * Tdel)
        have hdel_ord : (H.deleteEdge e).order = H.order := H.deleteEdge_order e
        have hdel_tot : H.delta e + H.totalCompCount = (H.deleteEdge e).totalCompCount :=
          H.delta_add_totalCompCount e
        have hdel_le : (H.deleteEdge e).totalCompCount ≤ (H.deleteEdge e).order :=
          (H.deleteEdge e).compCount_le_order _
        have hb_split : H.order - H.totalCompCount =
            ((H.deleteEdge e).order - (H.deleteEdge e).totalCompCount) + H.delta e := by omega
        have hq_sum : H.totalCompCount + H.delta e = (H.deleteEdge e).totalCompCount := by omega
        have hdiv : b ^ H.delta e * (q / b) ^ H.delta e = q ^ H.delta e := by
          rw [div_eq_mul_inv, mul_pow]
          have hbc : b ^ H.delta e * b⁻¹ ^ H.delta e = 1 := by
            rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb)]
          calc
            b ^ H.delta e * (q ^ H.delta e * b⁻¹ ^ H.delta e)
                = (b ^ H.delta e * b⁻¹ ^ H.delta e) * q ^ H.delta e := by ring
            _ = q ^ H.delta e := by rw [hbc, one_mul]
        calc
          q ^ (H.deleteEdge e).totalCompCount *
              b ^ ((H.deleteEdge e).order - (H.deleteEdge e).totalCompCount) * Tdel
              = (q ^ H.totalCompCount * q ^ H.delta e) *
                  b ^ ((H.deleteEdge e).order - (H.deleteEdge e).totalCompCount) * Tdel := by
                rw [← pow_add, hq_sum]
          _ = q ^ H.totalCompCount * (b ^ ((H.deleteEdge e).order -
                (H.deleteEdge e).totalCompCount) * (b ^ H.delta e * (q / b) ^ H.delta e)) *
                Tdel := by rw [hdiv]; ring
          _ = q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
                ((q / b) ^ H.delta e * Tdel) := by rw [hb_split, pow_add]; ring
      · let Tcon := (MvPolynomial.eval₂Hom (Int.castRingHom K) ![q / b + 1, b + 1])
          (hyperTuttePoly (H.contractEdge e))
        change b ^ k * (q ^ (H.contractEdge e).totalCompCount *
            b ^ ((H.contractEdge e).order - (H.contractEdge e).totalCompCount) * Tcon) =
          q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
            (b ^ H.multiplicity e * Tcon)
        have hcon_tot : (H.contractEdge e).totalCompCount = H.totalCompCount :=
          H.contractEdge_totalCompCount he
        have hcon_le : (H.contractEdge e).totalCompCount ≤ (H.contractEdge e).order :=
          (H.contractEdge e).compCount_le_order _
        have htot_le : H.totalCompCount ≤ H.order := H.compCount_le_order _
        have hv1 : 1 ≤ H.distinctDeg e :=
          H.one_le_distinctDeg_of_one_le_edgeDeg (hH_ne e he)
        have hord_add : (H.contractEdge e).order + H.distinctDeg e = H.order + 1 :=
          H.contractEdge_order_add_distinctDeg he hv1
        have hmult_add : H.multiplicity e + H.distinctDeg e = H.edgeDeg e :=
          H.multiplicity_add_distinctDeg e
        have hdeg_e : H.edgeDeg e = k + 1 := hH e he
        have hb_exp : k + ((H.contractEdge e).order - (H.contractEdge e).totalCompCount) =
            (H.order - H.totalCompCount) + H.multiplicity e := by omega
        calc
          b ^ k * (q ^ (H.contractEdge e).totalCompCount *
              b ^ ((H.contractEdge e).order - (H.contractEdge e).totalCompCount) * Tcon)
              = q ^ H.totalCompCount *
                  (b ^ k * b ^ ((H.contractEdge e).order - (H.contractEdge e).totalCompCount)) *
                  Tcon := by rw [hcon_tot]; ring
          _ = q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
                (b ^ H.multiplicity e * Tcon) := by rw [← pow_add, hb_exp, pow_add]; ring

/-- Uniform `(k + 1)`-hypergraph specialization of the degree-dependent Potts partition function
`Z_P`: for `k ≥ 1`, `H ∈ 𝓗_{k+1}`, `w ^ k ≠ 1`, and any `k`-th root `b` satisfying
`b ^ k = w ^ k - 1`,
`Z_P(H; q, w) = q^κ(H) * b^(v(H) - κ(H)) * T_HG(H; q / b + 1, b + 1)`. -/
theorem eval₂_hyperPotts_eq_hyperTuttePoly_of_isUniform {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {K : Type*} [Field K] (q : K) {w b : K}
    (hw : w ^ k ≠ 1) (hb : b ^ k = w ^ k - 1) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (hyperPotts H) =
      q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
        MvPolynomial.eval₂ (Int.castRingHom K) ![q / b + 1, b + 1] (hyperTuttePoly H) := by
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hb
    exact hw (sub_eq_zero.mp hb.symm)
  have hconst : MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (hyperPotts H) =
      weightedClusterSum H q (fun _ ↦ b ^ k) := by
    rw [eval₂_hyperPotts, weightedClusterSum_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [hH e (hAE he), Nat.add_sub_cancel, hb]
  rw [hconst]
  exact weightedClusterSum_const_eq_hyperTuttePoly_aux hk q hb_ne H.size H rfl hH

/-- Over an algebraically closed field `K` (such as `ℂ`), a `k`-th root `b` with
`b ^ k = w ^ k - 1` exists whenever `k ≥ 1`, realizing the `(k + 1)`-uniform `Z_P` specialization
to `T_HG`. -/
theorem exists_root_eval₂_hyperPotts_of_isUniform {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {K : Type*} [Field K] [IsAlgClosed K] (q : K) {w : K}
    (hw : w ^ k ≠ 1) :
    ∃ b : K, b ^ k = w ^ k - 1 ∧ b ≠ 0 ∧
      MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (hyperPotts H) =
        q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
          MvPolynomial.eval₂ (Int.castRingHom K) ![q / b + 1, b + 1] (hyperTuttePoly H) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ k - 1) (by omega : 0 < k)
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hb
    exact hw (sub_eq_zero.mp hb.symm)
  exact ⟨b, hb, hb_ne, eval₂_hyperPotts_eq_hyperTuttePoly_of_isUniform hk hH q hw hb⟩

/-- Uniform `(k + 1)`-hypergraph specialization of Grimmett's Potts partition function `Z_Gr`:
for `k ≥ 1`, `H ∈ 𝓗_{k+1}`, `w ≠ 1`, and any `k`-th root `b` satisfying `b ^ k = w - 1`,
`Z_Gr(H; q, w) = q^κ(H) * b^(v(H) - κ(H)) * T_HG(H; q / b + 1, b + 1)`. -/
theorem eval₂_grimmettPotts_eq_hyperTuttePoly_of_isUniform {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V E} (hH : H.IsUniform (k + 1)) {K : Type*} [Field K] (q : K) {w b : K}
    (hw : w ≠ 1) (hb : b ^ k = w - 1) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (grimmettPotts H) =
      q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
        MvPolynomial.eval₂ (Int.castRingHom K) ![q / b + 1, b + 1] (hyperTuttePoly H) := by
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hb
    exact hw (sub_eq_zero.mp hb.symm)
  have hconst : MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (grimmettPotts H) =
      weightedClusterSum H q (fun _ ↦ b ^ k) := by
    rw [eval₂_grimmettPotts_eq_weightedClusterSum, ← hb]
  rw [hconst]
  exact weightedClusterSum_const_eq_hyperTuttePoly_aux hk q hb_ne H.size H rfl hH

/-- Over an algebraically closed field `K` (such as `ℂ`), a `k`-th root `b` with `b ^ k = w - 1`
exists whenever `k ≥ 1`, realizing the `(k + 1)`-uniform `Z_Gr` specialization to `T_HG`. -/
theorem exists_root_eval₂_grimmettPotts_of_isUniform {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {K : Type*} [Field K] [IsAlgClosed K] (q : K) {w : K}
    (hw : w ≠ 1) :
    ∃ b : K, b ^ k = w - 1 ∧ b ≠ 0 ∧
      MvPolynomial.eval₂ (Int.castRingHom K) ![q, w] (grimmettPotts H) =
        q ^ H.totalCompCount * b ^ (H.order - H.totalCompCount) *
          MvPolynomial.eval₂ (Int.castRingHom K) ![q / b + 1, b + 1] (hyperTuttePoly H) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (w - 1) (by omega : 0 < k)
  have hb_ne : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : k ≠ 0)] at hb
    exact hw (sub_eq_zero.mp hb.symm)
  exact ⟨b, hb, hb_ne, eval₂_grimmettPotts_eq_hyperTuttePoly_of_isUniform hk hH q hw hb⟩

end UniformSpecializations

end Papers.arxiv_2607_16334
