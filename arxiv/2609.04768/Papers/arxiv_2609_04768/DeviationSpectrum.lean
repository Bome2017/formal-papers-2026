module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2609_04768.CanonicalDecomposition

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Spectrum and Secular Equation of the Resistance Deviation Operator

Formalizes the complete spectral resolution of the resistance deviation operator `T` on any finite
graph `G`, including the ordered distinct resistance deviations `α_1 < ⋯ < α_k`, level sets `I_i`
and multiplicities `m_i`, the level-set eigenspaces `E_i` of dimension `m_i - 1`, the secular
function `f(λ) = ∑ j, (δ_j - λ)⁻¹`, strict monotonicity and boundary blow-up on each open interval
`(α_r, α_{r+1})`, existence and uniqueness of simple secular roots, and the complete eigenvalue
multiset of `T` with multiplicities, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.distinctDeviationFinset`,
  `Papers.arxiv_2609_04768.numDistinctDeviations`,
  `Papers.arxiv_2609_04768.distinctDeviation`,
  `Papers.arxiv_2609_04768.deviationLevelSet`,
  `Papers.arxiv_2609_04768.deviationMultiplicity`:
  ordered distinct resistance deviations `α_1 < ⋯ < α_k`, level sets `I_i = {j : δ_j = α_i}`,
  and multiplicities `m_i = |I_i|` summing to `|V|`.
- `Papers.arxiv_2609_04768.deviationLevelSubspace`,
  `Papers.arxiv_2609_04768.mem_deviationLevelSubspace_iff_eigenvector`,
  `Papers.arxiv_2609_04768.finrank_deviationLevelSubspace_distinctDeviation`:
  level-set subspace `E_i = {x ∈ 1⊥ : supp(x) ⊆ I_i}`, its exact identification with the
  `α_i`-eigenspace of `T` in `1⊥`, and `dim E_i = m_i - 1`.
- `Papers.arxiv_2609_04768.deviationSecularFun`,
  `Papers.arxiv_2609_04768.deviationSecularVec`,
  `Papers.arxiv_2609_04768.existsUnique_deviationSecularFun_root_Ioo`,
  `Papers.arxiv_2609_04768.secularRoot`:
  the secular function `f(λ)`, secular eigenvectors, derivative and pole limits, and the unique
  root `secularRoot G r ∈ (α_r, α_{r+1})`.
- `Papers.arxiv_2609_04768.exists_eigenvector_oneOrthogonal_iff`,
  `Papers.arxiv_2609_04768.exists_eigenvector_resistanceDeviationOp_iff`,
  `Papers.arxiv_2609_04768.eigenvalues_resistanceDeviationOp_multiset`:
  complete characterization of the eigenvalues and eigenvalue multiset of `T`.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2.1, Theorem 2.5
(`thm:spectrumT`, lines 506–698).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph

/-! ### 1. Distinct Resistance Deviations, Level Sets, and Multiplicities -/

section DistinctDeviations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set `{δ_j : j ∈ V}` of distinct resistance deviations of `G`. -/
noncomputable def distinctDeviationFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℝ :=
  Finset.univ.image (resistanceDeviation G)

theorem distinctDeviationFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctDeviationFinset G = Finset.univ.image (resistanceDeviation G) := by rfl

@[simp, grind =]
theorem mem_distinctDeviationFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} :
    α ∈ distinctDeviationFinset G ↔ ∃ j : V, resistanceDeviation G j = α := by
  simp [distinctDeviationFinset]

/-- Every vertex resistance deviation belongs to `distinctDeviationFinset G`. -/
theorem resistanceDeviation_mem_distinctDeviationFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    resistanceDeviation G j ∈ distinctDeviationFinset G :=
  mem_distinctDeviationFinset_iff.mpr ⟨j, rfl⟩

/-- On a nonempty vertex set, `distinctDeviationFinset G` is nonempty. -/
theorem distinctDeviationFinset_nonempty [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (distinctDeviationFinset G).Nonempty :=
  Finset.univ_nonempty.image _

/-- Number `k` of distinct resistance deviations of `G`. -/
noncomputable def numDistinctDeviations (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (distinctDeviationFinset G).card

theorem numDistinctDeviations_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctDeviations G = (distinctDeviationFinset G).card := by rfl

/-- On a nonempty vertex set, `0 < numDistinctDeviations G`. -/
theorem numDistinctDeviations_pos [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < numDistinctDeviations G :=
  Finset.card_pos.mpr (distinctDeviationFinset_nonempty G)

/-- The number of distinct resistance deviations is at most `|V|`. -/
theorem numDistinctDeviations_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctDeviations G ≤ Fintype.card V := by
  simpa [numDistinctDeviations, distinctDeviationFinset] using
    Finset.card_image_le (s := (Finset.univ : Finset V)) (f := resistanceDeviation G)

/-- Strictly increasing enumeration `α_0 < α_1 < ⋯ < α_{k-1}` of the distinct resistance
deviations of `G`. -/
noncomputable def distinctDeviation (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (numDistinctDeviations G) → ℝ :=
  fun i ↦ (distinctDeviationFinset G).orderEmbOfFin (numDistinctDeviations_def G).symm i

theorem distinctDeviation_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctDeviation G =
      fun i ↦ (distinctDeviationFinset G).orderEmbOfFin (numDistinctDeviations_def G).symm i := by
  rfl

/-- Each `distinctDeviation G i` belongs to `distinctDeviationFinset G`. -/
theorem distinctDeviation_mem_distinctDeviationFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) :
    distinctDeviation G i ∈ distinctDeviationFinset G :=
  Finset.orderEmbOfFin_mem (distinctDeviationFinset G) (numDistinctDeviations_def G).symm i

/-- `distinctDeviation G` is strictly monotone (`α_0 < α_1 < ⋯ < α_{k-1}`). -/
theorem strictMono_distinctDeviation (G : SimpleGraph V) [DecidableRel G.Adj] :
    StrictMono (distinctDeviation G) :=
  ((distinctDeviationFinset G).orderEmbOfFin (numDistinctDeviations_def G).symm).strictMono

/-- `distinctDeviation G` is injective. -/
theorem injective_distinctDeviation (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (distinctDeviation G) :=
  (strictMono_distinctDeviation G).injective

/-- The range of `distinctDeviation G` equals `distinctDeviationFinset G`. -/
theorem range_distinctDeviation (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.range (distinctDeviation G) = (distinctDeviationFinset G : Set ℝ) :=
  Finset.range_orderEmbOfFin (distinctDeviationFinset G) (numDistinctDeviations_def G).symm

/-- Every vertex resistance deviation `δ_j` occurs as `distinctDeviation G i` for some `i`. -/
theorem exists_distinctDeviation_eq (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ∃ i : Fin (numDistinctDeviations G), distinctDeviation G i = resistanceDeviation G j := by
  rw [← Set.mem_range, range_distinctDeviation]
  exact resistanceDeviation_mem_distinctDeviationFinset G j

/-- The level set `I(α) = {j ∈ V : δ_j = α}` of vertices with resistance deviation `α`. -/
noncomputable def deviationLevelSet (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Finset V :=
  Finset.univ.filter fun j ↦ resistanceDeviation G j = α

theorem deviationLevelSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    deviationLevelSet G α = Finset.univ.filter fun j ↦ resistanceDeviation G j = α := by rfl

@[simp, grind =]
theorem mem_deviationLevelSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} {j : V} :
    j ∈ deviationLevelSet G α ↔ resistanceDeviation G j = α := by
  simp [deviationLevelSet]

/-- Distinct deviation values have disjoint vertex level sets. -/
theorem disjoint_deviationLevelSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β : ℝ} (h : α ≠ β) :
    Disjoint (deviationLevelSet G α) (deviationLevelSet G β) :=
  Finset.disjoint_left.mpr fun _ hjα hjβ ↦
    h ((mem_deviationLevelSet_iff.mp hjα).symm.trans (mem_deviationLevelSet_iff.mp hjβ))

/-- Each level set `deviationLevelSet G (distinctDeviation G i)` is nonempty. -/
theorem deviationLevelSet_distinctDeviation_nonempty
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) :
    (deviationLevelSet G (distinctDeviation G i)).Nonempty := by
  obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
    (distinctDeviation_mem_distinctDeviationFinset G i)
  exact ⟨j, mem_deviationLevelSet_iff.mpr hj⟩

private lemma univ_eq_biUnion_deviationLevelSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ : Finset V) =
      Finset.univ.biUnion fun i : Fin (numDistinctDeviations G) ↦
        deviationLevelSet G (distinctDeviation G i) := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_biUnion, mem_deviationLevelSet_iff, true_and, true_iff]
  obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G j
  exact ⟨i, hi.symm⟩

private lemma pairwiseDisjoint_deviationLevelSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (Fin (numDistinctDeviations G))) : Set _).PairwiseDisjoint
      fun i ↦ deviationLevelSet G (distinctDeviation G i) :=
  fun _ _ _ _ hij ↦ disjoint_deviationLevelSet ((injective_distinctDeviation G).ne hij)

/-- The multiplicity `m(α) = |{j ∈ V : δ_j = α}|` of `α` as a resistance deviation of `G`. -/
noncomputable def deviationMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℕ :=
  (deviationLevelSet G α).card

theorem deviationMultiplicity_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    deviationMultiplicity G α = (deviationLevelSet G α).card := by rfl

/-- Every distinct resistance deviation `α_i` has strictly positive multiplicity `m_i ≥ 1`. -/
theorem deviationMultiplicity_distinctDeviation_pos
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) :
    0 < deviationMultiplicity G (distinctDeviation G i) :=
  Finset.card_pos.mpr (deviationLevelSet_distinctDeviation_nonempty G i)

/-- The multiplicities of the distinct resistance deviations sum to `|V|`. -/
theorem sum_deviationMultiplicity_distinctDeviation
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (numDistinctDeviations G),
        deviationMultiplicity G (distinctDeviation G i) = Fintype.card V := by
  simp_rw [deviationMultiplicity_def]
  rw [← Finset.card_biUnion (pairwiseDisjoint_deviationLevelSet G),
    ← univ_eq_biUnion_deviationLevelSet G, Finset.card_univ]

end DistinctDeviations

/-! ### 2. Level-Set Eigenspaces `E_i` and Their Dimension -/

section LevelSubspaces

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The level-set subspace `E(α) = {x : V → ℝ | supp(x) ⊆ I(α) ∧ x ∈ 1⊥}` of mean-zero vectors
supported on `deviationLevelSet G α`. -/
noncomputable def deviationLevelSubspace (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | (∀ j : V, j ∉ deviationLevelSet G α → x j = 0) ∧ x ∈ oneOrthogonal V}
  add_mem' {x y} hx hy :=
    ⟨fun j hj ↦ by simp [hx.1 j hj, hy.1 j hj], (oneOrthogonal V).add_mem hx.2 hy.2⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, (oneOrthogonal V).zero_mem⟩
  smul_mem' c {x} hx :=
    ⟨fun j hj ↦ by simp [hx.1 j hj], (oneOrthogonal V).smul_mem c hx.2⟩

theorem deviationLevelSubspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (deviationLevelSubspace G α : Set (V → ℝ)) =
      {x : V → ℝ | (∀ j : V, j ∉ deviationLevelSet G α → x j = 0) ∧
        x ∈ oneOrthogonal V} := by rfl

@[simp, grind =]
theorem mem_deviationLevelSubspace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} {x : V → ℝ} :
    x ∈ deviationLevelSubspace G α ↔
      (∀ j : V, j ∉ deviationLevelSet G α → x j = 0) ∧ x ∈ oneOrthogonal V := by rfl

/-- Every level-set subspace lies inside `oneOrthogonal V`. -/
theorem deviationLevelSubspace_le_oneOrthogonal
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    deviationLevelSubspace G α ≤ oneOrthogonal V :=
  fun _ hx ↦ hx.2

/-- **Coordinatewise eigenvalue reduction on `1⊥`.** For `x ∈ oneOrthogonal V`, `T *ᵥ x = λ • x`
holds if and only if `(δ_j - λ) * x_j = |V|⁻¹ * ∑ k, δ_k * x_k` for every vertex `j`. -/
theorem resistanceDeviationOp_mulVec_eq_smul_iff_of_mem_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ oneOrthogonal V) (lam : ℝ) :
    resistanceDeviationOp G *ᵥ x = lam • x ↔
      ∀ j : V, (resistanceDeviation G j - lam) * x j =
        (Fintype.card V : ℝ)⁻¹ * ∑ k : V, resistanceDeviation G k * x k := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [resistanceDeviationOp_mulVec_apply_of_mem_oneOrthogonal G hx j, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- **Exact level-set eigenspace characterization.** For every distinct resistance deviation
`α_i`, `deviationLevelSubspace G α_i` is precisely the set of vectors in `oneOrthogonal V`
satisfying `T *ᵥ x = α_i • x` (for all multiplicities `m_i ≥ 1`, including `m_i = 1`). -/
theorem mem_deviationLevelSubspace_iff_eigenvector [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) {x : V → ℝ} :
    x ∈ deviationLevelSubspace G (distinctDeviation G i) ↔
      x ∈ oneOrthogonal V ∧
        resistanceDeviationOp G *ᵥ x = distinctDeviation G i • x := by
  set α := distinctDeviation G i
  refine ⟨fun hx ↦ ?_, fun ⟨hx1, hTx⟩ ↦ ?_⟩
  · rcases mem_deviationLevelSubspace_iff.mp hx with ⟨hsupp, hx1⟩
    refine ⟨hx1, (resistanceDeviationOp_mulVec_eq_smul_iff_of_mem_oneOrthogonal G hx1 α).mpr ?_⟩
    have hterm : ∀ k : V, (resistanceDeviation G k - α) * x k = 0 := fun k ↦ by
      by_cases hk : k ∈ deviationLevelSet G α
      · rw [mem_deviationLevelSet_iff.mp hk, sub_self, zero_mul]
      · rw [hsupp k hk, mul_zero]
    have hsum : ∑ k : V, resistanceDeviation G k * x k = 0 := by
      have hsplit : ∀ k : V, resistanceDeviation G k * x k =
          (resistanceDeviation G k - α) * x k + α * x k := fun k ↦ by ring
      simp_rw [hsplit, hterm, zero_add, ← Finset.mul_sum, mem_oneOrthogonal_iff.mp hx1, mul_zero]
    intro j
    rw [hterm j, hsum, mul_zero]
  · rw [mem_deviationLevelSubspace_iff]
    refine ⟨fun j hj ↦ ?_, hx1⟩
    have heq := (resistanceDeviationOp_mulVec_eq_smul_iff_of_mem_oneOrthogonal G hx1 α).mp hTx
    obtain ⟨j₀, hj₀⟩ := deviationLevelSet_distinctDeviation_nonempty G i
    have hc0 : (Fintype.card V : ℝ)⁻¹ * ∑ k : V, resistanceDeviation G k * x k = 0 := by
      have hj₀_eq := heq j₀
      rw [mem_deviationLevelSet_iff.mp hj₀, sub_self, zero_mul] at hj₀_eq
      exact hj₀_eq.symm
    have hj_eq := heq j
    rw [hc0] at hj_eq
    exact (mul_eq_zero.mp hj_eq).resolve_left
      (sub_ne_zero.mpr (mt mem_deviationLevelSet_iff.mpr hj))

/-- Submodule form of `mem_deviationLevelSubspace_iff_eigenvector`: `E_i` equals the intersection
of `oneOrthogonal V` with the `α_i`-eigenspace of `T`. -/
theorem deviationLevelSubspace_eq_eigenspace_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) :
    deviationLevelSubspace G (distinctDeviation G i) =
      oneOrthogonal V ⊓
        Module.End.eigenspace (resistanceDeviationOp G).mulVecLin (distinctDeviation G i) := by
  ext x
  rw [mem_deviationLevelSubspace_iff_eigenvector, Submodule.mem_inf,
    Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

private noncomputable def levelSetSumLinearMap (S : Finset V) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ j : S, y j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

private noncomputable def deviationLevelSubspaceEquivKer
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    deviationLevelSubspace G α ≃ₗ[ℝ]
      LinearMap.ker (levelSetSumLinearMap (deviationLevelSet G α)) where
  toFun x :=
    ⟨fun j ↦ x.1 j.1, by
      change ∑ j : deviationLevelSet G α, x.1 j.1 = 0
      rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun j ↦ x.1 j),
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ x.2.1 j hj),
        mem_oneOrthogonal_iff.mp x.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨fun j ↦ if hj : j ∈ deviationLevelSet G α then y.1 ⟨j, hj⟩ else 0, by
      refine ⟨fun j hj ↦ by simp [hj], ?_⟩
      rw [mem_oneOrthogonal_iff,
        ← Finset.sum_subset (Finset.subset_univ (deviationLevelSet G α))
          (fun j _ hj ↦ by simp [hj]),
        ← Finset.sum_attach (deviationLevelSet G α)]
      have hcongr : (∑ x ∈ (deviationLevelSet G α).attach,
          if hj : x.1 ∈ deviationLevelSet G α then y.1 ⟨x.1, hj⟩ else 0) =
          ∑ x : deviationLevelSet G α, y.1 x := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
      exact hcongr.trans y.2⟩
  left_inv x := by
    ext j
    by_cases hj : j ∈ deviationLevelSet G α <;> simp [hj, x.2.1 j]
  right_inv y := by
    ext ⟨j, hj⟩
    simp [hj]

/-- **Dimension of the level-set eigenspaces**: for every `i : Fin (numDistinctDeviations G)`,
`finrank ℝ (deviationLevelSubspace G (distinctDeviation G i)) = m_i - 1`. -/
theorem finrank_deviationLevelSubspace_distinctDeviation
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (numDistinctDeviations G)) :
    Module.finrank ℝ (deviationLevelSubspace G (distinctDeviation G i)) =
      deviationMultiplicity G (distinctDeviation G i) - 1 := by
  rw [(deviationLevelSubspaceEquivKer G (distinctDeviation G i)).finrank_eq,
    deviationMultiplicity_def]
  obtain ⟨j₀, hj₀⟩ := deviationLevelSet_distinctDeviation_nonempty G i
  let φ := levelSetSumLinearMap (deviationLevelSet G (distinctDeviation G i))
  have hsurj : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦
      ⟨Pi.single ⟨j₀, hj₀⟩ c, by simp [φ, levelSetSumLinearMap]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_coe] at hrk
  dsimp only [φ] at hrk
  omega

end LevelSubspaces

/-! ### 3. Secular Function, Derivative, Pole Limits, and Secular Roots -/

section SecularEquation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **secular function** `f(λ) = ∑ j : V, (δ_j - λ)⁻¹` of the resistance deviation operator
`T`. -/
noncomputable def deviationSecularFun (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ j : V, (resistanceDeviation G j - lam)⁻¹

theorem deviationSecularFun_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    deviationSecularFun G = fun lam ↦ ∑ j : V, (resistanceDeviation G j - lam)⁻¹ := by rfl

/-- Pointwise evaluation of `deviationSecularFun G` at `lam`. -/
theorem deviationSecularFun_apply (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    deviationSecularFun G lam = ∑ j : V, (resistanceDeviation G j - lam)⁻¹ := by rfl

/-- Value of the secular function at `0`: `f(0) = ∑ j, δ_j⁻¹`. -/
theorem deviationSecularFun_zero_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    deviationSecularFun G 0 = ∑ j : V, (resistanceDeviation G j)⁻¹ := by
  simp [deviationSecularFun_apply]

/-- Grouped multiplicity expression `f(λ) = ∑ i, m_i / (α_i - λ)` of the secular function. -/
theorem deviationSecularFun_eq_sum_distinct (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    deviationSecularFun G lam =
      ∑ i : Fin (numDistinctDeviations G),
        (deviationMultiplicity G (distinctDeviation G i) : ℝ) /
          (distinctDeviation G i - lam) := by
  rw [deviationSecularFun_apply, univ_eq_biUnion_deviationLevelSet G,
    Finset.sum_biUnion (pairwiseDisjoint_deviationLevelSet G)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [mem_deviationLevelSet_iff.mp hj],
    Finset.sum_const, nsmul_eq_mul, ← deviationMultiplicity_def, div_eq_mul_inv]

/-- Candidate secular eigenvector `(δ_j - λ)⁻¹` associated with a non-deviation scalar `λ`. -/
noncomputable def deviationSecularVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : V → ℝ :=
  fun j ↦ (resistanceDeviation G j - lam)⁻¹

theorem deviationSecularVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    deviationSecularVec G lam = fun j ↦ (resistanceDeviation G j - lam)⁻¹ := by rfl

@[simp, grind =]
theorem deviationSecularVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (j : V) :
    deviationSecularVec G lam j = (resistanceDeviation G j - lam)⁻¹ := by rfl

/-- `deviationSecularVec G lam` belongs to `oneOrthogonal V` iff `deviationSecularFun G lam = 0`.
-/
theorem deviationSecularVec_mem_oneOrthogonal_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    deviationSecularVec G lam ∈ oneOrthogonal V ↔ deviationSecularFun G lam = 0 := by
  simp [mem_oneOrthogonal_iff, deviationSecularFun_apply]

/-- Away from the poles `δ_j`, `deviationSecularVec G lam` is nonzero on any nonempty graph. -/
theorem deviationSecularVec_ne_zero [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hlam : ∀ j : V, resistanceDeviation G j ≠ lam) :
    deviationSecularVec G lam ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h0
  have hv := congrFun h0 v₀
  simp only [deviationSecularVec_apply, Pi.zero_apply, inv_eq_zero, sub_eq_zero] at hv
  exact hlam v₀ hv

/-- When `λ` is not a resistance deviation and `f(λ) = 0`, `deviationSecularVec G lam` is an
eigenvector of `T` in `oneOrthogonal V` with eigenvalue `λ`. -/
theorem resistanceDeviationOp_mulVec_deviationSecularVec [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam)
    (hf : deviationSecularFun G lam = 0) :
    resistanceDeviationOp G *ᵥ deviationSecularVec G lam =
      lam • deviationSecularVec G lam := by
  have hx1 : deviationSecularVec G lam ∈ oneOrthogonal V :=
    (deviationSecularVec_mem_oneOrthogonal_iff G lam).mpr hf
  rw [resistanceDeviationOp_mulVec_eq_smul_iff_of_mem_oneOrthogonal G hx1 lam]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ k : V, resistanceDeviation G k * (resistanceDeviation G k - lam)⁻¹ =
      1 + lam * (resistanceDeviation G k - lam)⁻¹ := fun k ↦ by
    have hk : resistanceDeviation G k - lam ≠ 0 := sub_ne_zero.mpr (hlam k)
    field_simp [hk]; ring
  have hsum : (Fintype.card V : ℝ)⁻¹ *
      ∑ k : V, resistanceDeviation G k * deviationSecularVec G lam k = 1 := by
    simp_rw [deviationSecularVec_apply, hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← deviationSecularFun_apply, hf, mul_zero, add_zero, inv_mul_cancel₀ hn]
  intro j
  rw [hsum, deviationSecularVec_apply, mul_inv_cancel₀ (sub_ne_zero.mpr (hlam j))]

/-- **Characterization of solutions to `T x = λ x` in `1⊥` away from the deviations `δ_j`.** -/
theorem eigenvector_oneOrthogonal_of_not_mem_iff [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam) {x : V → ℝ} :
    (x ∈ oneOrthogonal V ∧ resistanceDeviationOp G *ᵥ x = lam • x) ↔
      ∃ c : ℝ, (c ≠ 0 → deviationSecularFun G lam = 0) ∧
        x = c • deviationSecularVec G lam := by
  refine ⟨fun ⟨hx1, hTx⟩ ↦ ?_, ?_⟩
  · set c := (Fintype.card V : ℝ)⁻¹ * ∑ k : V, resistanceDeviation G k * x k
    have heq := (resistanceDeviationOp_mulVec_eq_smul_iff_of_mem_oneOrthogonal G hx1 lam).mp hTx
    have hxc : x = c • deviationSecularVec G lam := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, deviationSecularVec_apply]
      exact (eq_mul_inv_iff_mul_eq₀ (sub_ne_zero.mpr (hlam j))).mpr (by linarith [heq j])
    refine ⟨c, fun hc ↦ ?_, hxc⟩
    have hsum := mem_oneOrthogonal_iff.mp hx1
    rw [hxc] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, deviationSecularVec_apply,
      ← deviationSecularFun_apply] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hc
  · rintro ⟨c, hc, rfl⟩
    by_cases hc0 : c = 0
    · subst hc0; simp [(oneOrthogonal V).zero_mem]
    · have hf := hc hc0
      refine ⟨(oneOrthogonal V).smul_mem c
        ((deviationSecularVec_mem_oneOrthogonal_iff G lam).mpr hf), ?_⟩
      rw [Matrix.mulVec_smul, resistanceDeviationOp_mulVec_deviationSecularVec hlam hf, smul_comm]

/-- A scalar `λ ∉ {δ_j : j ∈ V}` is an eigenvalue of `T|_{1⊥}` if and only if `f(λ) = 0`. -/
theorem exists_eigenvector_oneOrthogonal_of_not_mem_iff [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam) :
    (∃ x ∈ oneOrthogonal V, x ≠ 0 ∧ resistanceDeviationOp G *ᵥ x = lam • x) ↔
      deviationSecularFun G lam = 0 := by
  refine ⟨fun ⟨x, hx1, hxne, hTx⟩ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (eigenvector_oneOrthogonal_of_not_mem_iff hlam).mp ⟨hx1, hTx⟩
    exact hc fun hc0 ↦ hxne (by simp [hc0])
  · exact ⟨deviationSecularVec G lam,
      (deviationSecularVec_mem_oneOrthogonal_iff G lam).mpr hf,
      deviationSecularVec_ne_zero hlam,
      resistanceDeviationOp_mulVec_deviationSecularVec hlam hf⟩

/-- When `λ ∉ {δ_j}` and `f(λ) = 0`, the `λ`-eigenspace of `T` in `oneOrthogonal V` is spanned
by `deviationSecularVec G lam`. -/
theorem eigenspace_oneOrthogonal_eq_span_of_secular_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam)
    (hf : deviationSecularFun G lam = 0) :
    oneOrthogonal V ⊓
        Module.End.eigenspace (resistanceDeviationOp G).mulVecLin lam =
      ℝ ∙ deviationSecularVec G lam := by
  ext x
  rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
    eigenvector_oneOrthogonal_of_not_mem_iff hlam, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, _, hx⟩ ↦ ⟨c, hx.symm⟩, fun ⟨c, hx⟩ ↦ ⟨c, fun _ ↦ hf, hx.symm⟩⟩

/-- Set form of `eigenspace_oneOrthogonal_eq_span_of_secular_eq_zero`. -/
theorem eigenspace_oneOrthogonal_set_eq_span_of_secular_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam)
    (hf : deviationSecularFun G lam = 0) :
    {x : V → ℝ | x ∈ oneOrthogonal V ∧ resistanceDeviationOp G *ᵥ x = lam • x} =
      (ℝ ∙ deviationSecularVec G lam : Set (V → ℝ)) := by
  rw [← eigenspace_oneOrthogonal_eq_span_of_secular_eq_zero hlam hf]
  ext x; simp

/-- Every secular root `λ` (`f(λ) = 0`, `λ ∉ {δ_j}`) has geometric multiplicity `1` in
`oneOrthogonal V`. -/
theorem finrank_eigenspace_oneOrthogonal_of_secular_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam)
    (hf : deviationSecularFun G lam = 0) :
    Module.finrank ℝ
        ↥(oneOrthogonal V ⊓
          Module.End.eigenspace (resistanceDeviationOp G).mulVecLin lam) = 1 := by
  rw [eigenspace_oneOrthogonal_eq_span_of_secular_eq_zero hlam hf,
    finrank_span_singleton (deviationSecularVec_ne_zero hlam)]

/-- **Derivative of the secular function**: away from the poles `δ_j`,
`f'(λ) = ∑ j : V, ((δ_j - λ) ^ 2)⁻¹`. -/
theorem hasDerivAt_deviationSecularFun {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hlam : ∀ j : V, resistanceDeviation G j ≠ lam) :
    HasDerivAt (deviationSecularFun G)
      (∑ j : V, ((resistanceDeviation G j - lam) ^ 2)⁻¹) lam := by
  rw [deviationSecularFun_def]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hsub : HasDerivAt (fun y : ℝ ↦ resistanceDeviation G j - y) (0 - 1) lam :=
    (hasDerivAt_const lam (resistanceDeviation G j)).fun_sub (hasDerivAt_id lam)
  convert hsub.fun_inv (sub_ne_zero.mpr (hlam j)) using 1
  rw [inv_eq_one_div]; ring

/-- Strict positivity of the secular derivative `f'(λ) > 0` away from the poles on any nonempty
graph. -/
theorem deriv_deviationSecularFun_pos [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hlam : ∀ j : V, resistanceDeviation G j ≠ lam) :
    0 < deriv (deviationSecularFun G) lam := by
  rw [(hasDerivAt_deviationSecularFun hlam).deriv]
  exact Finset.sum_pos
    (fun j _ ↦ inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam j))))
    Finset.univ_nonempty

/-- On `(-∞, α_0)`, the secular function is strictly positive (`0 < f(λ)`). -/
theorem deviationSecularFun_pos_of_lt_first [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ}
    (hlam : lam < distinctDeviation G ⟨0, numDistinctDeviations_pos G⟩) :
    0 < deviationSecularFun G lam := by
  rw [deviationSecularFun_apply]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G j
  have hle : distinctDeviation G ⟨0, numDistinctDeviations_pos G⟩ ≤ distinctDeviation G i :=
    (strictMono_distinctDeviation G).monotone (Nat.zero_le i.1)
  exact inv_pos.mpr (sub_pos.mpr (lt_of_lt_of_le hlam (hi ▸ hle)))

/-- On `(α_{k-1}, ∞)`, the secular function is strictly negative (`f(λ) < 0`). -/
theorem deviationSecularFun_neg_of_last_lt [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ}
    (hlam : distinctDeviation G
        ⟨numDistinctDeviations G - 1, Nat.sub_lt (numDistinctDeviations_pos G) zero_lt_one⟩ <
      lam) :
    deviationSecularFun G lam < 0 := by
  rw [deviationSecularFun_apply]
  refine Finset.sum_neg (fun j _ ↦ ?_) Finset.univ_nonempty
  obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G j
  have hle : distinctDeviation G i ≤ distinctDeviation G
      ⟨numDistinctDeviations G - 1, Nat.sub_lt (numDistinctDeviations_pos G) zero_lt_one⟩ :=
    (strictMono_distinctDeviation G).monotone (Nat.le_sub_one_of_lt i.2)
  exact inv_lt_zero.mpr (sub_neg.mpr (lt_of_le_of_lt (hi ▸ hle) hlam))

private lemma resistanceDeviation_le_or_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) (j : V) :
    resistanceDeviation G j ≤ distinctDeviation G ⟨r.1, by omega⟩ ∨
      distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤ resistanceDeviation G j := by
  obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G j
  rw [← hi]
  by_cases hir : i.1 ≤ r.1
  · exact Or.inl ((strictMono_distinctDeviation G).monotone hir)
  · exact Or.inr ((strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ i.1))

/-- Every `λ ∈ (α_r, α_{r+1})` is distinct from all vertex resistance deviations `δ_j`. -/
theorem resistanceDeviation_ne_of_mem_Ioo {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
      (distinctDeviation G ⟨r.1 + 1, by omega⟩))
    (j : V) :
    resistanceDeviation G j ≠ lam := by
  rcases resistanceDeviation_le_or_le r j with hle | hge <;> linarith [hlam.1, hlam.2]

/-- `deviationSecularFun G` is strictly increasing on each open interval `(α_r, α_{r+1})`. -/
theorem strictMonoOn_deviationSecularFun_Ioo (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    StrictMonoOn (deviationSecularFun G)
      (Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
        (distinctDeviation G ⟨r.1 + 1, by omega⟩)) := by
  have hk : 0 < numDistinctDeviations G := by have := r.2; omega
  have hneV : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have hc := numDistinctDeviations_le_card G
    rw [Fintype.card_eq_zero] at hc; omega
  intro a ha b hb hab
  rw [deviationSecularFun_apply, deviationSecularFun_apply]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  rcases resistanceDeviation_le_or_le r j with hle | hge
  · have hinv : (b - resistanceDeviation G j)⁻¹ < (a - resistanceDeviation G j)⁻¹ :=
      inv_strictAnti₀ (by linarith [ha.1]) (by linarith)
    have ha_neg : (resistanceDeviation G j - a)⁻¹ = -(a - resistanceDeviation G j)⁻¹ := by
      rw [← neg_sub, inv_neg]
    have hb_neg : (resistanceDeviation G j - b)⁻¹ = -(b - resistanceDeviation G j)⁻¹ := by
      rw [← neg_sub, inv_neg]
    linarith
  · exact inv_strictAnti₀ (by linarith [hb.2]) (by linarith)

private lemma tendsto_atBot_of_le_neg_inv {f : ℝ → ℝ} {a d C : ℝ} (hd : a < d)
    (hle : ∀ x ∈ Set.Ioo a d, f x ≤ -(x - a)⁻¹ + C) :
    Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  let M := max 1 (C - B + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε := min (d - a) M⁻¹
  have hε : 0 < ε := lt_min (sub_pos.mpr hd) (inv_pos.mpr hM)
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right a hε)) fun x hx ↦ ?_
  have hε_le : ε ≤ d - a := min_le_left _ _
  have hx_Ioo : x ∈ Set.Ioo a d := ⟨hx.1, by linarith [hx.2]⟩
  have hinv : M < (x - a)⁻¹ := by
    simpa [inv_inv] using inv_strictAnti₀ (sub_pos.mpr hx.1)
      (lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hx.2) (min_le_right _ _))
  calc f x ≤ -(x - a)⁻¹ + C := hle x hx_Ioo
    _ ≤ -M + C := add_le_add_left (neg_le_neg hinv.le) C
    _ ≤ -(C - B + 1) + C := add_le_add_left (neg_le_neg (le_max_right _ _)) C
    _ ≤ B := by linarith

private lemma tendsto_atTop_of_inv_sub_le {f : ℝ → ℝ} {d b C : ℝ} (hd : d < b)
    (hge : ∀ x ∈ Set.Ioo d b, (b - x)⁻¹ - C ≤ f x) :
    Filter.Tendsto f (nhdsWithin b (Set.Iio b)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M := max 1 (B + C + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε := min (b - d) M⁻¹
  have hε : 0 < ε := lt_min (sub_pos.mpr hd) (inv_pos.mpr hM)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self b hε)) fun x hx ↦ ?_
  have hε_le : ε ≤ b - d := min_le_left _ _
  have hx_Ioo : x ∈ Set.Ioo d b := ⟨by linarith [hx.1], hx.2⟩
  have hinv : M < (b - x)⁻¹ := by
    simpa [inv_inv] using inv_strictAnti₀ (sub_pos.mpr hx.2)
      (lt_of_lt_of_le (sub_lt_comm.mp hx.1) (min_le_right _ _))
  calc B ≤ (B + C + 1) - C := by linarith
    _ ≤ M - C := sub_le_sub_right (le_max_right _ _) C
    _ ≤ (b - x)⁻¹ - C := sub_le_sub_right hinv.le C
    _ ≤ f x := hge x hx_Ioo

/-- Right-hand pole blow-up `lim_{λ → α_r⁺} f(λ) = -∞`. -/
theorem tendsto_deviationSecularFun_nhdsGT (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    Filter.Tendsto (deviationSecularFun G)
      (nhdsWithin (distinctDeviation G ⟨r.1, by omega⟩)
        (Set.Ioi (distinctDeviation G ⟨r.1, by omega⟩)))
      Filter.atBot := by
  classical
  set α₀ := distinctDeviation G ⟨r.1, by omega⟩ with hα₀
  set α₁ := distinctDeviation G ⟨r.1 + 1, by omega⟩ with hα₁
  have hα : α₀ < α₁ :=
    strictMono_distinctDeviation G (by simp : (⟨r.1, by omega⟩ : Fin _) < ⟨r.1 + 1, by omega⟩)
  set mid := (α₀ + α₁) / 2 with hmid
  have hmid₀ : α₀ < mid := by linarith
  have hmid₁ : mid < α₁ := by linarith
  obtain ⟨j₀, hj₀⟩ := deviationLevelSet_distinctDeviation_nonempty G ⟨r.1, by omega⟩
  refine tendsto_atBot_of_le_neg_inv hmid₀ (C := (Fintype.card V : ℝ) * (α₁ - mid)⁻¹)
    fun lam hlam ↦ ?_
  rw [deviationSecularFun_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    mem_deviationLevelSet_iff.mp hj₀, ← hα₀]
  have hj₀_inv : (α₀ - lam)⁻¹ = -(lam - α₀)⁻¹ := by rw [← neg_sub, inv_neg]
  have hbound : ∀ j ∈ Finset.univ.erase j₀,
      (resistanceDeviation G j - lam)⁻¹ ≤ (α₁ - mid)⁻¹ := fun j _ ↦ by
    rcases resistanceDeviation_le_or_le r j with hle | hge
    · exact le_trans (inv_lt_zero.mpr (by linarith [hlam.1])).le
        (inv_nonneg.mpr (sub_nonneg.mpr hmid₁.le))
    · exact inv_anti₀ (sub_pos.mpr hmid₁) (by linarith [hlam.2])
  have herase : ∑ j ∈ Finset.univ.erase j₀, (resistanceDeviation G j - lam)⁻¹ ≤
      (Fintype.card V : ℝ) * (α₁ - mid)⁻¹ := by
    calc ∑ j ∈ Finset.univ.erase j₀, (resistanceDeviation G j - lam)⁻¹
        ≤ ∑ _j ∈ Finset.univ.erase j₀, (α₁ - mid)⁻¹ := Finset.sum_le_sum hbound
      _ = ((Finset.univ.erase j₀).card : ℝ) * (α₁ - mid)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (α₁ - mid)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_erase_le.trans (by simp))
            (inv_nonneg.mpr (sub_nonneg.mpr hmid₁.le))
  rw [hj₀_inv]
  exact add_le_add_right herase _

/-- Left-hand pole blow-up `lim_{λ → α_{r+1}⁻} f(λ) = +∞`. -/
theorem tendsto_deviationSecularFun_nhdsLT (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    Filter.Tendsto (deviationSecularFun G)
      (nhdsWithin (distinctDeviation G ⟨r.1 + 1, by omega⟩)
        (Set.Iio (distinctDeviation G ⟨r.1 + 1, by omega⟩)))
      Filter.atTop := by
  classical
  set α₀ := distinctDeviation G ⟨r.1, by omega⟩ with hα₀
  set α₁ := distinctDeviation G ⟨r.1 + 1, by omega⟩ with hα₁
  have hα : α₀ < α₁ :=
    strictMono_distinctDeviation G (by simp : (⟨r.1, by omega⟩ : Fin _) < ⟨r.1 + 1, by omega⟩)
  set mid := (α₀ + α₁) / 2 with hmid
  have hmid₀ : α₀ < mid := by linarith
  have hmid₁ : mid < α₁ := by linarith
  obtain ⟨j₁, hj₁⟩ := deviationLevelSet_distinctDeviation_nonempty G ⟨r.1 + 1, by omega⟩
  refine tendsto_atTop_of_inv_sub_le hmid₁ (C := (Fintype.card V : ℝ) * (mid - α₀)⁻¹)
    fun lam hlam ↦ ?_
  rw [deviationSecularFun_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
    mem_deviationLevelSet_iff.mp hj₁, ← hα₁]
  have hbound : ∀ j ∈ Finset.univ.erase j₁,
      -(mid - α₀)⁻¹ ≤ (resistanceDeviation G j - lam)⁻¹ := fun j _ ↦ by
    rcases resistanceDeviation_le_or_le r j with hle | hge
    · have hle_inv : (lam - resistanceDeviation G j)⁻¹ ≤ (mid - α₀)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hmid₀) (by linarith [hlam.1])
      have hneg : (resistanceDeviation G j - lam)⁻¹ = -(lam - resistanceDeviation G j)⁻¹ := by
        rw [← neg_sub, inv_neg]
      rw [hneg]
      exact neg_le_neg hle_inv
    · exact le_trans (neg_nonpos.mpr (inv_nonneg.mpr (sub_nonneg.mpr hmid₀.le)))
        (inv_pos.mpr (by linarith [hlam.2])).le
  have herase : -((Fintype.card V : ℝ) * (mid - α₀)⁻¹) ≤
      ∑ j ∈ Finset.univ.erase j₁, (resistanceDeviation G j - lam)⁻¹ := by
    calc -((Fintype.card V : ℝ) * (mid - α₀)⁻¹)
        ≤ -(((Finset.univ.erase j₁).card : ℝ) * (mid - α₀)⁻¹) :=
          neg_le_neg (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_erase_le.trans (by simp))
            (inv_nonneg.mpr (sub_nonneg.mpr hmid₀.le)))
      _ = ∑ _j ∈ Finset.univ.erase j₁, -(mid - α₀)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase j₁, (resistanceDeviation G j - lam)⁻¹ :=
          Finset.sum_le_sum hbound
  rw [sub_eq_add_neg]
  exact add_le_add_right herase _

/-- **Existence and uniqueness of a secular root in each interval `(α_r, α_{r+1})`.** -/
theorem existsUnique_deviationSecularFun_root_Ioo
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    ∃! lam : ℝ,
      lam ∈ Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
        (distinctDeviation G ⟨r.1 + 1, by omega⟩) ∧
        deviationSecularFun G lam = 0 := by
  set α₀ := distinctDeviation G ⟨r.1, by omega⟩
  set α₁ := distinctDeviation G ⟨r.1 + 1, by omega⟩
  have hα : α₀ < α₁ :=
    strictMono_distinctDeviation G (by simp : (⟨r.1, by omega⟩ : Fin _) < ⟨r.1 + 1, by omega⟩)
  have hnhds₀ : (nhdsWithin α₀ (Set.Ioi α₀)).NeBot := nhdsGT_neBot α₀
  have hIoo₀ : ∀ᶠ lam in nhdsWithin α₀ (Set.Ioi α₀), lam ∈ Set.Ioo α₀ α₁ :=
    Ioo_mem_nhdsGT hα
  have hneg₀ : ∀ᶠ lam in nhdsWithin α₀ (Set.Ioi α₀), deviationSecularFun G lam < 0 :=
    (Filter.tendsto_atBot.mp (tendsto_deviationSecularFun_nhdsGT G r) (-1)).mono
      fun _ h ↦ by linarith
  obtain ⟨a, haIoo, hfa⟩ := (hIoo₀.and hneg₀).exists
  have hnhds₁ : (nhdsWithin α₁ (Set.Iio α₁)).NeBot := nhdsLT_neBot α₁
  have hIoo₁ : ∀ᶠ lam in nhdsWithin α₁ (Set.Iio α₁), lam ∈ Set.Ioo a α₁ :=
    Ioo_mem_nhdsLT haIoo.2
  have hpos₁ : ∀ᶠ lam in nhdsWithin α₁ (Set.Iio α₁), 0 < deviationSecularFun G lam :=
    (Filter.tendsto_atTop.mp (tendsto_deviationSecularFun_nhdsLT G r) 1).mono
      fun _ h ↦ by linarith
  obtain ⟨b, hbIoo, hfb⟩ := (hIoo₁.and hpos₁).exists
  have hsub : Set.Icc a b ⊆ Set.Ioo α₀ α₁ :=
    fun x hx ↦ ⟨lt_of_lt_of_le haIoo.1 hx.1, lt_of_le_of_lt hx.2 hbIoo.2⟩
  have hcont : ContinuousOn (deviationSecularFun G) (Set.Icc a b) :=
    fun x hx ↦ (hasDerivAt_deviationSecularFun
      (resistanceDeviation_ne_of_mem_Ioo r (hsub hx))).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_ab, hflam⟩ :=
    intermediate_value_Icc hbIoo.1.le hcont ⟨hfa.le, hfb.le⟩
  refine ⟨lam, ⟨hsub hlam_ab, hflam⟩, fun μ ⟨hμIoo, hfμ⟩ ↦ ?_⟩
  exact (strictMonoOn_deviationSecularFun_Ioo G r).injOn hμIoo (hsub hlam_ab)
    (hfμ.trans hflam.symm)

/-- The `r`-th **secular root** of `G`, defined as the unique root of `deviationSecularFun G` in
`(α_r, α_{r+1})`. -/
noncomputable def secularRoot (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) : ℝ :=
  (existsUnique_deviationSecularFun_root_Ioo G r).exists.choose

/-- `secularRoot G r` lies strictly between `α_r` and `α_{r+1}`. -/
theorem secularRoot_mem_Ioo (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    secularRoot G r ∈ Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
      (distinctDeviation G ⟨r.1 + 1, by omega⟩) :=
  (existsUnique_deviationSecularFun_root_Ioo G r).exists.choose_spec.1

/-- `secularRoot G r` is a zero of `deviationSecularFun G`. -/
@[simp, grind =]
theorem deviationSecularFun_secularRoot (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) :
    deviationSecularFun G (secularRoot G r) = 0 :=
  (existsUnique_deviationSecularFun_root_Ioo G r).exists.choose_spec.2

/-- Uniqueness characterization of `secularRoot G r`. -/
theorem secularRoot_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) {lam : ℝ} :
    secularRoot G r = lam ↔
      lam ∈ Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
        (distinctDeviation G ⟨r.1 + 1, by omega⟩) ∧
        deviationSecularFun G lam = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨secularRoot_mem_Ioo G r, deviationSecularFun_secularRoot G r⟩,
    fun h ↦ ?_⟩
  exact (existsUnique_deviationSecularFun_root_Ioo G r).unique
    ⟨secularRoot_mem_Ioo G r, deviationSecularFun_secularRoot G r⟩ h

/-- `secularRoot G` is strictly monotone in `r`. -/
theorem strictMono_secularRoot (G : SimpleGraph V) [DecidableRel G.Adj] :
    StrictMono (secularRoot G) := fun r s hrs ↦ by
  have hle : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤ distinctDeviation G ⟨s.1, by omega⟩ :=
    (strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ s.1)
  linarith [(secularRoot_mem_Ioo G r).2, (secularRoot_mem_Ioo G s).1]

/-- No vertex resistance deviation `δ_j` equals any `secularRoot G r`. -/
theorem resistanceDeviation_ne_secularRoot (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Fin (numDistinctDeviations G - 1)) (j : V) :
    resistanceDeviation G j ≠ secularRoot G r :=
  resistanceDeviation_ne_of_mem_Ioo r (secularRoot_mem_Ioo G r) j

/-- **Exhaustiveness of the secular roots**: every root `λ` of `deviationSecularFun G` away from
`{δ_j : j ∈ V}` coincides with `secularRoot G r` for some `r : Fin (numDistinctDeviations G - 1)`.
-/
theorem eq_secularRoot_of_deviationSecularFun_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (hlam : ∀ j : V, resistanceDeviation G j ≠ lam)
    (hf : deviationSecularFun G lam = 0) :
    ∃ r : Fin (numDistinctDeviations G - 1), lam = secularRoot G r := by
  classical
  have hk_pos : 0 < numDistinctDeviations G := numDistinctDeviations_pos G
  have hne_α : ∀ i : Fin (numDistinctDeviations G), distinctDeviation G i ≠ lam := fun i ↦ by
    obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
      (distinctDeviation_mem_distinctDeviationFinset G i)
    exact hj ▸ hlam j
  have hgt_first : distinctDeviation G ⟨0, hk_pos⟩ < lam := by
    by_contra hle; push Not at hle
    linarith [deviationSecularFun_pos_of_lt_first
      (lt_of_le_of_ne hle (hne_α ⟨0, hk_pos⟩).symm)]
  let lastIdx : Fin (numDistinctDeviations G) :=
    ⟨numDistinctDeviations G - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  have hlt_last : lam < distinctDeviation G lastIdx := by
    by_contra hge; push Not at hge
    linarith [deviationSecularFun_neg_of_last_lt (lt_of_le_of_ne hge (hne_α lastIdx))]
  set S : Finset (Fin (numDistinctDeviations G)) :=
    Finset.univ.filter fun i ↦ distinctDeviation G i < lam
  have hS_ne : S.Nonempty := ⟨⟨0, hk_pos⟩, by simp [S, hgt_first]⟩
  set i₀ := S.max' hS_ne
  have hi₀_lt : distinctDeviation G i₀ < lam := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hi₀_ne_last : i₀ ≠ lastIdx := fun heq ↦ by linarith [heq ▸ hi₀_lt]
  have hi₀_bound : i₀.1 + 1 < numDistinctDeviations G := by
    have : i₀.1 ≠ numDistinctDeviations G - 1 := fun h ↦ hi₀_ne_last (Fin.ext h)
    omega
  let i₁ : Fin (numDistinctDeviations G) := ⟨i₀.1 + 1, hi₀_bound⟩
  have hi₁_not_mem : i₁ ∉ S := fun hmem ↦
    Nat.not_succ_le_self i₀.1 (Finset.le_max' S i₁ hmem)
  have hle_i₁ : lam ≤ distinctDeviation G i₁ := by
    simpa [S] using hi₁_not_mem
  let r : Fin (numDistinctDeviations G - 1) := ⟨i₀.1, by omega⟩
  exact ⟨r, ((secularRoot_eq_iff r).mpr
    ⟨⟨hi₀_lt, lt_of_le_of_ne hle_i₁ (hne_α i₁).symm⟩, hf⟩).symm⟩

end SecularEquation

/-! ### 4. Complete Spectrum and Eigenvalue Multiset of `T` -/

section CompleteSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Eigenvalues of `T` restricted to `1⊥`**: a real number `λ` admits a nonzero eigenvector of
`T` in `oneOrthogonal V` if and only if either `λ = α_i` for some deviation of multiplicity
`m_i ≥ 2`, or `λ = secularRoot G r` for some `r`. -/
theorem exists_eigenvector_oneOrthogonal_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (∃ x ∈ oneOrthogonal V, x ≠ 0 ∧ resistanceDeviationOp G *ᵥ x = lam • x) ↔
      (∃ i : Fin (numDistinctDeviations G),
        2 ≤ deviationMultiplicity G (distinctDeviation G i) ∧
          lam = distinctDeviation G i) ∨
        ∃ r : Fin (numDistinctDeviations G - 1), lam = secularRoot G r := by
  by_cases hmem : ∃ j : V, resistanceDeviation G j = lam
  · obtain ⟨j₀, hj₀⟩ := hmem
    obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G j₀
    have hlam_eq : lam = distinctDeviation G i := hj₀.symm.trans hi.symm
    subst hlam_eq
    have hno_sec : ¬ ∃ r : Fin (numDistinctDeviations G - 1),
        distinctDeviation G i = secularRoot G r :=
      fun ⟨r, hr⟩ ↦ resistanceDeviation_ne_secularRoot G r j₀ (hi.symm.trans hr)
    rw [or_iff_left hno_sec]
    refine ⟨fun ⟨x, hx1, hxne, hTx⟩ ↦ ?_, fun ⟨i', hm, heq⟩ ↦ ?_⟩
    · have hxE : x ∈ deviationLevelSubspace G (distinctDeviation G i) :=
        (mem_deviationLevelSubspace_iff_eigenvector G i).mpr ⟨hx1, hTx⟩
      have hnt : Nontrivial (deviationLevelSubspace G (distinctDeviation G i)) :=
        ⟨⟨0, (deviationLevelSubspace G _).zero_mem⟩, ⟨x, hxE⟩,
          fun h0 ↦ hxne (congrArg Subtype.val h0).symm⟩
      have hpos : 0 < Module.finrank ℝ (deviationLevelSubspace G (distinctDeviation G i)) :=
        Module.finrank_pos_iff.mpr hnt
      rw [finrank_deviationLevelSubspace_distinctDeviation] at hpos
      exact ⟨i, by omega, rfl⟩
    · obtain rfl : i = i' := injective_distinctDeviation G heq
      have hpos : 0 < Module.finrank ℝ (deviationLevelSubspace G (distinctDeviation G i)) := by
        rw [finrank_deviationLevelSubspace_distinctDeviation]; omega
      have : Nontrivial (deviationLevelSubspace G (distinctDeviation G i)) :=
        Module.finrank_pos_iff.mp hpos
      obtain ⟨⟨x, hxE⟩, hxne⟩ := exists_ne (0 : deviationLevelSubspace G (distinctDeviation G i))
      obtain ⟨hx1, hTx⟩ := (mem_deviationLevelSubspace_iff_eigenvector G i).mp hxE
      exact ⟨x, hx1, fun h0 ↦ hxne (Subtype.ext h0), hTx⟩
  · push Not at hmem
    have hno_dev : ¬ ∃ i : Fin (numDistinctDeviations G),
        2 ≤ deviationMultiplicity G (distinctDeviation G i) ∧ lam = distinctDeviation G i := by
      rintro ⟨i, _, rfl⟩
      obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
        (distinctDeviation_mem_distinctDeviationFinset G i)
      exact hmem j hj
    rw [or_iff_right hno_dev, exists_eigenvector_oneOrthogonal_of_not_mem_iff hmem]
    exact ⟨eq_secularRoot_of_deviationSecularFun_eq_zero hmem,
      fun ⟨r, hr⟩ ↦ hr ▸ deviationSecularFun_secularRoot G r⟩

/-- **Eigenvalues of `T` on `V → ℝ`**: the spectrum of `T` consists of `0` (associated with `1`)
together with the eigenvalues of `T|_{1⊥}`. -/
theorem exists_eigenvector_resistanceDeviationOp_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (∃ x : V → ℝ, x ≠ 0 ∧ resistanceDeviationOp G *ᵥ x = lam • x) ↔
      lam = 0 ∨
        (∃ i : Fin (numDistinctDeviations G),
          2 ≤ deviationMultiplicity G (distinctDeviation G i) ∧
            lam = distinctDeviation G i) ∨
          ∃ r : Fin (numDistinctDeviations G - 1), lam = secularRoot G r := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, fun h0 ↦ one_ne_zero (congrFun h0 v₀), by simp⟩⟩
  · simp only [hlam0, false_or, ← exists_eigenvector_oneOrthogonal_iff G lam]
    refine ⟨fun ⟨x, hxne, hTx⟩ ↦ ⟨x, ?_, hxne, hTx⟩,
      fun ⟨x, _, hxne, hTx⟩ ↦ ⟨x, hxne, hTx⟩⟩
    have hmem : lam • x ∈ oneOrthogonal V :=
      hTx ▸ resistanceDeviationOp_mulVec_mem_oneOrthogonal G x
    simpa [inv_smul_smul₀ hlam0] using (oneOrthogonal V).smul_mem lam⁻¹ hmem

private abbrev eigenBasisIdx (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Unit ⊕
    (Σ i : Fin (numDistinctDeviations G),
      Fin (deviationMultiplicity G (distinctDeviation G i) - 1)) ⊕
    Fin (numDistinctDeviations G - 1)

private noncomputable def eigenBasisVal (G : SimpleGraph V) [DecidableRel G.Adj] :
    eigenBasisIdx G → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl p) => distinctDeviation G p.1
  | Sum.inr (Sum.inr r) => secularRoot G r

private noncomputable def levelSubspaceFinBasis (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctDeviations G)) :
    Module.Basis (Fin (deviationMultiplicity G (distinctDeviation G i) - 1)) ℝ
      (deviationLevelSubspace G (distinctDeviation G i)) :=
  Module.finBasisOfFinrankEq ℝ _ (finrank_deviationLevelSubspace_distinctDeviation G i)

private noncomputable def eigenBasisVec (G : SimpleGraph V) [DecidableRel G.Adj] :
    eigenBasisIdx G → (V → ℝ)
  | Sum.inl () => 1
  | Sum.inr (Sum.inl p) => (levelSubspaceFinBasis G p.1 p.2 : V → ℝ)
  | Sum.inr (Sum.inr r) => deviationSecularVec G (secularRoot G r)

private lemma mulVec_eigenBasisVec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : eigenBasisIdx G) :
    resistanceDeviationOp G *ᵥ eigenBasisVec G b =
      eigenBasisVal G b • eigenBasisVec G b := by
  rcases b with ⟨⟩ | (⟨i, l⟩ | r)
  · simp [eigenBasisVec, eigenBasisVal]
  · exact ((mem_deviationLevelSubspace_iff_eigenvector G i).mp
      (levelSubspaceFinBasis G i l).2).2
  · exact resistanceDeviationOp_mulVec_deviationSecularVec
      (resistanceDeviation_ne_secularRoot G r) (deviationSecularFun_secularRoot G r)

private lemma dotProduct_eq_zero_of_eigenvector_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V → ℝ} {μ ν : ℝ} (hμν : μ ≠ ν)
    (hx : resistanceDeviationOp G *ᵥ x = μ • x)
    (hy : resistanceDeviationOp G *ᵥ y = ν • y) :
    x ⬝ᵥ y = 0 := by
  have hsym : x ⬝ᵥ (resistanceDeviationOp G *ᵥ y) =
      y ⬝ᵥ (resistanceDeviationOp G *ᵥ x) :=
    (isSymm_resistanceDeviationOp G).dotProduct_mulVec_comm
  rw [hx, hy, dotProduct_smul, dotProduct_smul, dotProduct_comm y x,
    smul_eq_mul, smul_eq_mul] at hsym
  have hsub : (μ - ν) * (x ⬝ᵥ y) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμν)

private lemma dotProduct_levelSubspace_eq_zero_of_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : Fin (numDistinctDeviations G)}
    (hij : i ≠ j) {x y : V → ℝ}
    (hx : x ∈ deviationLevelSubspace G (distinctDeviation G i))
    (hy : y ∈ deviationLevelSubspace G (distinctDeviation G j)) :
    x ⬝ᵥ y = 0 := by
  have hdisj := disjoint_deviationLevelSet (G := G) ((injective_distinctDeviation G).ne hij)
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hvi : v ∈ deviationLevelSet G (distinctDeviation G i)
  · rw [hy.1 v (Finset.disjoint_left.mp hdisj hvi), mul_zero]
  · rw [hx.1 v hvi, zero_mul]

private lemma linearIndependent_eigenBasisVec [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearIndependent ℝ (eigenBasisVec G) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg_split :
      g (Sum.inl ()) • (1 : V → ℝ) +
        (∑ i : Fin (numDistinctDeviations G),
          ∑ l : Fin (deviationMultiplicity G (distinctDeviation G i) - 1),
            g (Sum.inr (Sum.inl ⟨i, l⟩)) • (levelSubspaceFinBasis G i l : V → ℝ)) +
        (∑ r : Fin (numDistinctDeviations G - 1),
          g (Sum.inr (Sum.inr r)) • deviationSecularVec G (secularRoot G r)) = 0 := by
    simpa [Fintype.sum_sum_type, Fintype.sum_sigma, eigenBasisVec, add_assoc] using hg
  set y : Fin (numDistinctDeviations G) → (V → ℝ) := fun i ↦
    ∑ l : Fin (deviationMultiplicity G (distinctDeviation G i) - 1),
      g (Sum.inr (Sum.inl ⟨i, l⟩)) • (levelSubspaceFinBasis G i l : V → ℝ)
  have hy_mem : ∀ i, y i ∈ deviationLevelSubspace G (distinctDeviation G i) := fun i ↦
    Submodule.sum_mem _ fun l _ ↦
      (deviationLevelSubspace G _).smul_mem _ (levelSubspaceFinBasis G i l).2
  have hy_one : ∀ i, (1 : V → ℝ) ⬝ᵥ y i = 0 := fun i ↦
    mem_oneOrthogonal_iff_dotProduct_one.mp (hy_mem i).2
  have hu_one : ∀ r, (1 : V → ℝ) ⬝ᵥ deviationSecularVec G (secularRoot G r) = 0 := fun r ↦
    mem_oneOrthogonal_iff_dotProduct_one.mp
      ((deviationSecularVec_mem_oneOrthogonal_iff G (secularRoot G r)).mpr
        (deviationSecularFun_secularRoot G r))
  have hg0 : g (Sum.inl ()) = 0 := by
    have hdot := congrArg ((1 : V → ℝ) ⬝ᵥ ·) hg_split
    simp only [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hy_one, hu_one, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero] at hdot
    have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
    rw [h11] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hg_rest : (∑ i, y i) +
      ∑ r, g (Sum.inr (Sum.inr r)) • deviationSecularVec G (secularRoot G r) = 0 := by
    simpa [y, hg0] using hg_split
  have hy_u_orth : ∀ i r, y i ⬝ᵥ deviationSecularVec G (secularRoot G r) = 0 := fun i r ↦ by
    obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
      (distinctDeviation_mem_distinctDeviationFinset G i)
    exact dotProduct_eq_zero_of_eigenvector_ne G (hj ▸ resistanceDeviation_ne_secularRoot G r j)
      ((mem_deviationLevelSubspace_iff_eigenvector G i).mp (hy_mem i)).2
      (resistanceDeviationOp_mulVec_deviationSecularVec
        (resistanceDeviation_ne_secularRoot G r) (deviationSecularFun_secularRoot G r))
  have hy_zero : ∀ i₀, y i₀ = 0 := fun i₀ ↦ by
    have hdot := congrArg (· ⬝ᵥ y i₀) hg_rest
    rw [zero_dotProduct, add_dotProduct, sum_dotProduct, sum_dotProduct,
      Finset.sum_eq_single i₀
        (fun i _ hi ↦ dotProduct_levelSubspace_eq_zero_of_ne G hi (hy_mem i) (hy_mem i₀))
        (fun h ↦ absurd (Finset.mem_univ i₀) h),
      Finset.sum_eq_zero (fun r _ ↦ by
        rw [smul_dotProduct, dotProduct_comm, hy_u_orth i₀ r, smul_eq_mul, mul_zero]),
      add_zero] at hdot
    exact dotProduct_self_eq_zero.mp hdot
  have hgl : ∀ i l, g (Sum.inr (Sum.inl ⟨i, l⟩)) = 0 := fun i l ↦ by
    have hy_sub : (∑ m : Fin (deviationMultiplicity G (distinctDeviation G i) - 1),
        g (Sum.inr (Sum.inl ⟨i, m⟩)) • levelSubspaceFinBasis G i m) = 0 :=
      Subtype.ext (by simpa [y] using hy_zero i)
    exact Fintype.linearIndependent_iff.mp
      (levelSubspaceFinBasis G i).linearIndependent _ hy_sub l
  have hgr : ∀ r₀, g (Sum.inr (Sum.inr r₀)) = 0 := fun r₀ ↦ by
    have hu_sum : ∑ r, g (Sum.inr (Sum.inr r)) •
        deviationSecularVec G (secularRoot G r) = 0 := by simpa [hy_zero] using hg_rest
    have hdot := congrArg (· ⬝ᵥ deviationSecularVec G (secularRoot G r₀)) hu_sum
    rw [zero_dotProduct, sum_dotProduct, Finset.sum_eq_single r₀
      (fun r _ hr ↦ by
        have horth := dotProduct_eq_zero_of_eigenvector_ne G
          ((strictMono_secularRoot G).injective.ne hr)
          (resistanceDeviationOp_mulVec_deviationSecularVec
            (resistanceDeviation_ne_secularRoot G r) (deviationSecularFun_secularRoot G r))
          (resistanceDeviationOp_mulVec_deviationSecularVec
            (resistanceDeviation_ne_secularRoot G r₀) (deviationSecularFun_secularRoot G r₀))
        rw [smul_dotProduct, horth, smul_eq_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ r₀) h),
      smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right
      (dotProduct_self_eq_zero.not.mpr
        (deviationSecularVec_ne_zero (resistanceDeviation_ne_secularRoot G r₀)))
  rintro (⟨⟩ | ⟨i, l⟩ | r)
  · exact hg0
  · exact hgl i l
  · exact hgr r

private lemma card_eigenBasisIdx [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (eigenBasisIdx G) = Fintype.card V := by
  simp only [eigenBasisIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma,
    Fintype.card_fin]
  have hk : 1 ≤ numDistinctDeviations G := numDistinctDeviations_pos G
  have hsum : (∑ i : Fin (numDistinctDeviations G),
      (deviationMultiplicity G (distinctDeviation G i) - 1)) + numDistinctDeviations G =
      Fintype.card V := by
    have hadd : (∑ i : Fin (numDistinctDeviations G),
        (deviationMultiplicity G (distinctDeviation G i) - 1)) +
        ∑ _i : Fin (numDistinctDeviations G), 1 =
        ∑ i : Fin (numDistinctDeviations G),
          deviationMultiplicity G (distinctDeviation G i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := deviationMultiplicity_distinctDeviation_pos G i
      omega
    simpa [sum_deviationMultiplicity_distinctDeviation G] using hadd
  omega

/-- **Complete eigenvalue multiset of `T` with multiplicities.** On any nonempty graph `G`, the
eigenvalue multiset of `resistanceDeviationOp G` consists of `0` (from `1`), each `α_i` with
multiplicity `m_i - 1`, and the `k - 1` simple secular roots `secularRoot G r`. -/
theorem eigenvalues_resistanceDeviationOp_multiset [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multiset.map (isHermitian_resistanceDeviationOp G).eigenvalues Finset.univ.val =
      {0} +
        (Finset.univ.val.bind fun i : Fin (numDistinctDeviations G) ↦
          Multiset.replicate
            (deviationMultiplicity G (distinctDeviation G i) - 1)
            (distinctDeviation G i)) +
        Multiset.map (secularRoot G) Finset.univ.val := by
  have : Nonempty (eigenBasisIdx G) := ⟨Sum.inl ()⟩
  have hcard : Fintype.card (eigenBasisIdx G) = Module.finrank ℝ (V → ℝ) := by
    rw [Module.finrank_pi, card_eigenBasisIdx G]
  let B : Module.Basis (eigenBasisIdx G) ℝ (V → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_eigenBasisVec G) hcard
  have hB_apply : ∀ b, B b = eigenBasisVec G b := fun b ↦ by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  let L := (resistanceDeviationOp G).mulVecLin
  have hL_std : LinearMap.toMatrix (Pi.basisFun ℝ V) (Pi.basisFun ℝ V) L =
      resistanceDeviationOp G := by
    ext i j; simp [L]
  have hL_B : LinearMap.toMatrix B B L = Matrix.diagonal (eigenBasisVal G) := by
    ext a b
    rw [LinearMap.toMatrix_apply]
    have hLb : L (B b) = eigenBasisVal G b • B b := by
      change resistanceDeviationOp G *ᵥ B b = eigenBasisVal G b • B b
      rw [hB_apply, mulVec_eigenBasisVec G b]
    rw [hLb, map_smul, Finsupp.smul_apply, B.repr_self, smul_eq_mul, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hchar : (resistanceDeviationOp G).charpoly =
      ∏ b : eigenBasisIdx G, (Polynomial.X - Polynomial.C (eigenBasisVal G b)) := by
    have h1 : (resistanceDeviationOp G).charpoly = L.charpoly := by
      rw [← hL_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (eigenBasisVal G)).charpoly = L.charpoly := by
      rw [← hL_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  have hroots_lhs : (resistanceDeviationOp G).charpoly.roots =
      Multiset.map (isHermitian_resistanceDeviationOp G).eigenvalues Finset.univ.val := by
    simpa using (isHermitian_resistanceDeviationOp G).roots_charpoly_eq_eigenvalues
  have hroots_rhs : (resistanceDeviationOp G).charpoly.roots =
      Multiset.map (eigenBasisVal G) (Finset.univ : Finset (eigenBasisIdx G)).val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [← hroots_lhs, hroots_rhs]
  have huniv_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ),
      Multiset.map f (Finset.univ : Finset (α ⊕ β)).val =
        Multiset.map (f ∘ Sum.inl) Finset.univ.val +
          Multiset.map (f ∘ Sum.inr) Finset.univ.val := by
    intro α β _ _ f
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum,
      Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have h_unit : Multiset.map (eigenBasisVal G ∘ Sum.inl)
      (Finset.univ : Finset Unit).val = {0} := by
    have hu : (Finset.univ : Finset Unit).val = {()} := rfl
    rw [hu, Multiset.map_singleton, Function.comp_apply, eigenBasisVal]
  have h_sigma : Multiset.map ((eigenBasisVal G ∘ Sum.inr) ∘ Sum.inl) Finset.univ.val =
      (Finset.univ.val.bind fun i : Fin (numDistinctDeviations G) ↦
        Multiset.replicate
          (deviationMultiplicity G (distinctDeviation G i) - 1)
          (distinctDeviation G i)) := by
    rw [← Finset.univ_sigma_univ]
    have hs : (Finset.univ.sigma fun i : Fin (numDistinctDeviations G) ↦
        (Finset.univ : Finset (Fin (deviationMultiplicity G (distinctDeviation G i) - 1)))).val =
        Finset.univ.val.bind fun i ↦ Multiset.map (Sigma.mk i) Finset.univ.val := rfl
    rw [hs, Multiset.map_bind]
    congr 1
    funext i
    have hf : (((eigenBasisVal G ∘ Sum.inr) ∘ Sum.inl) ∘ Sigma.mk i) =
        Function.const (Fin (deviationMultiplicity G (distinctDeviation G i) - 1))
          (distinctDeviation G i) := funext fun _ ↦ rfl
    rw [Multiset.map_map, hf, Multiset.map_const, Finset.card_val,
      Finset.card_univ, Fintype.card_fin]
  have h_sec : ((eigenBasisVal G ∘ Sum.inr) ∘ Sum.inr) = secularRoot G :=
    funext fun _ ↦ rfl
  have h1 := huniv_sum (α := Unit)
    (β := (Σ i : Fin (numDistinctDeviations G),
      Fin (deviationMultiplicity G (distinctDeviation G i) - 1)) ⊕
      Fin (numDistinctDeviations G - 1)) (eigenBasisVal G)
  have h2 := huniv_sum
    (α := Σ i : Fin (numDistinctDeviations G),
      Fin (deviationMultiplicity G (distinctDeviation G i) - 1))
    (β := Fin (numDistinctDeviations G - 1)) (eigenBasisVal G ∘ Sum.inr)
  exact h1.trans (by rw [h_unit, h2, h_sigma, h_sec, ← add_assoc])

end CompleteSpectrum

end Papers.arxiv_2609_04768
