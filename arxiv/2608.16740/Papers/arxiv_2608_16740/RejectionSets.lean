module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.Defs
public import Papers.arxiv_2608_16740.WeightedContainers
public import Papers.arxiv_2608_16740.WeightedGraphs

import Mathlib.Data.Finset.Powerset

/-!
# Valid Fingerprint Tuples, Rejection Vertex Sets, and Restricted Prefix Counts

This module develops under standard Lean axioms the deterministic container-tuple reductions,
clique excess bounds, large rejection vertex sets, prefix index selection, and restricted
fingerprint tuple counting estimates used in the equal-part codegree threshold upper bound:

- **Valid fingerprint and container tuples**: valid fingerprint tuples (`IsValidFingerprintTuple`),
  associated container tuples (`containerTuple`), coordinatewise prefix restrictions
  (`restrictTuple`), vertex rejection (`IsRejectedAt`), and the reduction from proper list
  colorings to non-rejected valid container tuples
  (`exists_valid_not_isRejectedAt_of_hasListColoring`).
- **Clique excess bounds and large rejection set**: pool container and avoidance densities
  $a_i(u), b_i(u)$ (`containerDensity`, `avoidDensity`), clique excess $\xi_i(K)$ (`cliqueExcess`),
  pointwise and summed clique excess bounds (`cliqueExcess_le_sum_choose_two`,
  `sum_cliqueExcess_le`), the rejection vertex set $R(\mathbf{C})$ (`rejectionSet`), and the
  normalized degree measure bound $\mu_w(R(\mathbf{C})) \ge (1 - \gamma) / (q + 1)$
  (`setMeasure_rejectionSet_ge`).
- **Local prefix selection and restricted tuple counting**: selection of the smallest prefix index
  $h(\mathbf{T})$ (`IsGoodPrefixIndex`, `prefixIndex`, `prefixIndex_spec`, `prefixIndex_le`) and
  the exponential upper bound on restricted fingerprint tuples (`restrictedTupleFinset`,
  `card_restrictedTupleFinset_le_exp`).

## Main declarations

- `Papers.arxiv_2608_16740.IsValidFingerprintTuple`,
  `Papers.arxiv_2608_16740.containerTuple`,
  `Papers.arxiv_2608_16740.restrictTuple`,
  `Papers.arxiv_2608_16740.IsRejectedAt`,
  `Papers.arxiv_2608_16740.exists_valid_not_isRejectedAt_of_hasListColoring`.
- `Papers.arxiv_2608_16740.containerDensity`,
  `Papers.arxiv_2608_16740.avoidDensity`,
  `Papers.arxiv_2608_16740.cliqueExcess`,
  `Papers.arxiv_2608_16740.cliqueExcess_le_sum_choose_two`,
  `Papers.arxiv_2608_16740.sum_cliqueExcess_le`,
  `Papers.arxiv_2608_16740.rejectionSet`,
  `Papers.arxiv_2608_16740.card_cliqueFinset_sum_cliqueExcess_le_ge`,
  `Papers.arxiv_2608_16740.setMeasure_rejectionSet_ge`.
- `Papers.arxiv_2608_16740.IsGoodPrefixIndex`,
  `Papers.arxiv_2608_16740.prefixIndex`,
  `Papers.arxiv_2608_16740.prefixIndex_spec`,
  `Papers.arxiv_2608_16740.prefixIndex_le`,
  `Papers.arxiv_2608_16740.restrictedTupleFinset`,
  `Papers.arxiv_2608_16740.card_restrictedTupleFinset_le_exp`.

## Source correspondence

- `20260818.tex`:
  - Section 4.3 (lines 1572–1628) and Section 4.3.1 (lines 1629–1803): valid fingerprint tuples,
    container tuples, rejection at a vertex, Inequalities `\eqref{eq:xi-bound}`,
    `\eqref{eq:excess}`, rejection set $R(\mathbf{C})$ measure bound, prefix selection
    `\eqref{eq:local-restrictions}`, and restricted tuple bound `\eqref{eq:tuple-count}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Function Real

/-! ### Fingerprint tuples, container tuples, and list-coloring rejection -/

/-- A fingerprint tuple `T : Fin q → Fin t → Finset V` is valid for `(G, q)` along ordering `v`
with parameter `ζ` if every `T i j` is produced by `pruneFingerprint` on
`(cliqueAuxGraph G q, cliqueEdgeWeight G q)` from an independent set of `cliqueAuxGraph G q`. -/
def IsValidFingerprintTuple {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) : Prop :=
  ∀ (i : Fin q) (j : Fin t), ∃ I : Finset V,
    (cliqueAuxGraph G q).IsIndepSet (I : Set V) ∧
    T i j = pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I

theorem isValidFingerprintTuple_def {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) :
    IsValidFingerprintTuple G v ζ T =
      ∀ (i : Fin q) (j : Fin t), ∃ I : Finset V,
        (cliqueAuxGraph G q).IsIndepSet (I : Set V) ∧
        T i j = pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I := by
  unfold IsValidFingerprintTuple; rfl

@[simp, grind =]
theorem isValidFingerprintTuple_iff {V : Type*} [Fintype V] {n q t : ℕ} {G : SimpleGraph V}
    {v : Fin n ≃ V} {ζ : ℝ} {T : Fin q → Fin t → Finset V} :
    IsValidFingerprintTuple G v ζ T ↔
      ∀ (i : Fin q) (j : Fin t), ∃ I : Finset V,
        (cliqueAuxGraph G q).IsIndepSet (I : Set V) ∧
        T i j = pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I := by
  unfold IsValidFingerprintTuple; rfl

/-- Independent sets of `G` induce valid fingerprint tuples via `pruneFingerprint`. -/
theorem IsValidFingerprintTuple.of_isIndepSet {V : Type*} [Fintype V] {n q t : ℕ}
    {G : SimpleGraph V} {v : Fin n ≃ V} {ζ : ℝ} {T : Fin q → Fin t → Finset V}
    (hT : ∀ (i : Fin q) (j : Fin t), ∃ I : Finset V,
      G.IsIndepSet (I : Set V) ∧
      T i j = pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I) :
    IsValidFingerprintTuple G v ζ T :=
  fun i j ↦
    let ⟨I, hI, heq⟩ := hT i j
    ⟨I, isIndepSet_cliqueAuxGraph_of_isIndepSet hI, heq⟩

/-- Associated container tuple `C_{i, j} = C(T_{i, j})` produced by `buildContainer` on
`(cliqueAuxGraph G q, cliqueEdgeWeight G q)`. -/
noncomputable def containerTuple {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) : Fin q → Fin t → Finset V :=
  fun i j ↦ buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ (T i j)

theorem containerTuple_def {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) :
    containerTuple G v ζ T =
      fun i j ↦ buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ (T i j) := by
  unfold containerTuple; rfl

@[simp, grind =]
theorem containerTuple_apply {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V)
    (v : Fin n ≃ V) (ζ : ℝ) (T : Fin q → Fin t → Finset V) (i : Fin q) (j : Fin t) :
    containerTuple G v ζ T i j =
      buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ (T i j) := by
  unfold containerTuple; rfl

/-- Coordinatewise restriction `(T ∩ U)_{i, j} = T_{i, j} ∩ U` of a set tuple `T` to `U`. -/
noncomputable def restrictTuple {V : Type*} {q t : ℕ} (T : Fin q → Fin t → Finset V)
    (U : Finset V) : Fin q → Fin t → Finset V :=
  fun i j ↦ by classical exact T i j ∩ U

theorem restrictTuple_def {V : Type*} {q t : ℕ} (T : Fin q → Fin t → Finset V) (U : Finset V) :
    restrictTuple T U = fun i j ↦ by classical exact T i j ∩ U := by
  unfold restrictTuple; rfl

@[simp, grind =]
theorem restrictTuple_apply {V : Type*} {q t : ℕ} (T : Fin q → Fin t → Finset V) (U : Finset V)
    (i : Fin q) (j : Fin t) :
    restrictTuple T U i j = by classical exact T i j ∩ U := by
  unfold restrictTuple; rfl

/-- A container tuple `C` is rejected at vertex `u` under list assignment `L` if `u ∉ C i j` for
every color `(i, j) ∈ L u`. -/
def IsRejectedAt {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (L : V → Finset (Fin q × Fin t)) (u : V) : Prop :=
  ∀ p ∈ L u, u ∉ C p.1 p.2

theorem isRejectedAt_def {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (L : V → Finset (Fin q × Fin t)) (u : V) :
    IsRejectedAt C L u = ∀ p ∈ L u, u ∉ C p.1 p.2 := by
  unfold IsRejectedAt; rfl

@[simp, grind =]
theorem isRejectedAt_iff {V : Type*} {q t : ℕ} {C : Fin q → Fin t → Finset V}
    {L : V → Finset (Fin q × Fin t)} {u : V} :
    IsRejectedAt C L u ↔ ∀ p ∈ L u, u ∉ C p.1 p.2 := by
  unfold IsRejectedAt; rfl

/-- Every proper `L`-coloring of `G` on color set `Fin q × Fin t` yields a valid fingerprint tuple
whose associated container tuple is not rejected at any vertex. -/
theorem exists_valid_not_isRejectedAt_of_hasListColoring {V : Type*} [Fintype V] {n q t : ℕ}
    {G : SimpleGraph V} (v : Fin n ≃ V) (ζ : ℝ) {L : V → Finset (Fin q × Fin t)}
    (hcol : G.HasListColoring L) :
    ∃ T : Fin q → Fin t → Finset V,
      IsValidFingerprintTuple G v ζ T ∧
      ∀ u : V, ¬ IsRejectedAt (containerTuple G v ζ T) L u := by
  classical
  obtain ⟨ϕ, hϕ⟩ := hcol
  let I : Fin q → Fin t → Finset V := fun i j ↦ Finset.univ.filter (fun u ↦ ϕ u = (i, j))
  have hI_indep : ∀ i j, G.IsIndepSet (I i j : Set V) := by
    intro i j x hx y hy _ hadj
    simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact ϕ.valid hadj (hx.trans hy.symm)
  let T : Fin q → Fin t → Finset V :=
    fun i j ↦ pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ (I i j)
  refine ⟨T, IsValidFingerprintTuple.of_isIndepSet (fun i j ↦ ⟨I i j, hI_indep i j, rfl⟩), ?_⟩
  intro u hrej
  let i : Fin q := (ϕ u).1
  let j : Fin t := (ϕ u).2
  have huI : u ∈ I i j := by simp [I, i, j]
  have hIH : (cliqueAuxGraph G q).IsIndepSet (I i j : Set V) :=
    isIndepSet_cliqueAuxGraph_of_isIndepSet (hI_indep i j)
  have huC : u ∈ containerTuple G v ζ T i j :=
    subset_buildContainer_pruneFingerprint (cliqueEdgeWeight G q) v ζ hIH huI
  have hmemL : (i, j) ∈ L u := by simpa [i, j] using hϕ u
  exact hrej (i, j) hmemL huC

/-! ### Container densities, clique excess bounds, and large rejection set -/

/-- Fraction $a_i(u) = \frac{1}{t} |\{j \in \mathrm{Fin}\,t : u \in C_{i, j}\}|$ of containers in
pool `i` containing vertex `u`. -/
noncomputable def containerDensity {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : ℝ :=
  (((by classical exact (Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card : ℕ) : ℝ)) / (t : ℝ)

theorem containerDensity_def {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) :
    containerDensity C i u =
      (((by classical exact (Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card : ℕ) : ℝ)) /
        (t : ℝ) := by
  unfold containerDensity; rfl

/-- Complementary fraction $b_i(u) = 1 - a_i(u)$ of containers in pool `i` avoiding `u`. -/
noncomputable def avoidDensity {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : ℝ :=
  1 - containerDensity C i u

theorem avoidDensity_def {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) :
    avoidDensity C i u = 1 - containerDensity C i u := by
  unfold avoidDensity; rfl

theorem containerDensity_nonneg {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : 0 ≤ containerDensity C i u := by
  rw [containerDensity_def]
  positivity

theorem containerDensity_le_one {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : containerDensity C i u ≤ 1 := by
  classical
  rw [containerDensity_def]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [div_le_one ht_pos]
    have hcard : (Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card ≤ t := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j))
    exact_mod_cast hcard

theorem avoidDensity_nonneg {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : 0 ≤ avoidDensity C i u := by
  rw [avoidDensity_def]
  linarith [containerDensity_le_one C i u]

theorem avoidDensity_le_one {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (u : V) : avoidDensity C i u ≤ 1 := by
  rw [avoidDensity_def]
  linarith [containerDensity_nonneg C i u]

theorem avoidDensity_eq_card_div {V : Type*} {q t : ℕ} (ht : 1 ≤ t)
    (C : Fin q → Fin t → Finset V) (i : Fin q) (u : V) :
    avoidDensity C i u =
      (((by classical exact (Finset.univ.filter (fun j : Fin t ↦ u ∉ C i j)).card : ℕ) : ℝ)) /
        (t : ℝ) := by
  classical
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hsum_nat :
      (Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card +
        (Finset.univ.filter (fun j : Fin t ↦ u ∉ C i j)).card = t := by
    simpa using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin t ↦ u ∈ C i j)
  have hsum_real :
      (((Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card : ℕ) : ℝ) +
        (((Finset.univ.filter (fun j : Fin t ↦ u ∉ C i j)).card : ℕ) : ℝ) = (t : ℝ) := by
    exact_mod_cast hsum_nat
  rw [avoidDensity_def, containerDensity_def]
  field_simp [ht_ne]
  linarith

/-- Clique excess $\xi_i(K) = \max(\sum_{u \in K} a_i(u) - 1, 0)$ of container tuple `C` in pool
`i` on `K`. -/
noncomputable def cliqueExcess {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (K : Finset V) : ℝ :=
  max ((∑ u ∈ K, containerDensity C i u) - 1) 0

theorem cliqueExcess_def {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (K : Finset V) :
    cliqueExcess C i K = max ((∑ u ∈ K, containerDensity C i u) - 1) 0 := by
  unfold cliqueExcess; rfl

theorem cliqueExcess_nonneg {V : Type*} {q t : ℕ} (C : Fin q → Fin t → Finset V)
    (i : Fin q) (K : Finset V) : 0 ≤ cliqueExcess C i K :=
  le_max_right _ _

theorem sum_containerDensity_le_one_add_cliqueExcess {V : Type*} {q t : ℕ}
    (C : Fin q → Fin t → Finset V) (i : Fin q) (K : Finset V) :
    (∑ u ∈ K, containerDensity C i u) ≤ 1 + cliqueExcess C i K := by
  rw [cliqueExcess_def]
  linarith [le_max_left ((∑ u ∈ K, containerDensity C i u) - 1) 0]

/-- Elementary integer binomial bound $\max(z - 1, 0) \le \binom{z}{2}$ for every
$z \in \mathbb{N}$. -/
theorem max_sub_one_le_choose_two (z : ℕ) :
    max ((z : ℝ) - 1) 0 ≤ (Nat.choose z 2 : ℝ) := by
  rcases z with _ | _ | m
  · simp
  · simp
  · have hnat : m + 1 ≤ (m + 2).choose 2 := by
      have hmul : 2 * (m + 1) ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [Nat.choose_two_right, hsub]
      omega
    have hreal : ((m : ℝ) + 1) ≤ (Nat.choose (m + 2) 2 : ℝ) := by exact_mod_cast hnat
    refine max_le ?_ (by positivity)
    push_cast
    linarith

/-- Pointwise clique excess bound: for $t \ge 1$,
$\xi_i(K) \le \frac{1}{t} \sum_{j = 1}^t \binom{|K \cap C_{i, j}|}{2}$. -/
theorem cliqueExcess_le_sum_choose_two {V : Type*} {q t : ℕ} (ht : 1 ≤ t)
    (C : Fin q → Fin t → Finset V) (i : Fin q) (K : Finset V) :
    cliqueExcess C i K ≤
      (1 / (t : ℝ)) *
        ∑ j : Fin t, (Nat.choose (by classical exact (K ∩ C i j).card) 2 : ℝ) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsum_eq :
      (∑ u ∈ K, containerDensity C i u) =
        (1 / (t : ℝ)) * ∑ j : Fin t, ((K ∩ C i j).card : ℝ) := by
    simp_rw [containerDensity_def, div_eq_inv_mul, ← Finset.mul_sum]
    rw [mul_one]
    congr 1
    have hcard_u : ∀ u ∈ K,
        (((Finset.univ.filter (fun j : Fin t ↦ u ∈ C i j)).card : ℕ) : ℝ) =
          ∑ j : Fin t, if u ∈ C i j then (1 : ℝ) else 0 := by
      intro u _
      simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl hcard_u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
    rfl
  rw [cliqueExcess_def, hsum_eq]
  refine max_le ?_ (by positivity)
  have hone : (1 : ℝ) = (1 / (t : ℝ)) * ∑ _j : Fin t, (1 : ℝ) := by
    simp [ht_pos.ne']
  have hdiff :
      (1 / (t : ℝ)) * (∑ j : Fin t, ((K ∩ C i j).card : ℝ)) - 1 =
        (1 / (t : ℝ)) * ∑ j : Fin t, (((K ∩ C i j).card : ℝ) - 1) := by
    conv_lhs => rhs; rw [hone]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact (le_max_left _ 0).trans (max_sub_one_le_choose_two (K ∩ C i j).card)

/-- Total clique excess bound across all $(q + 1)$-cliques: for $t \ge 1$ and $\zeta \ge 0$,
$\sum_{K \in \mathcal{Q}} \xi_i(K) \le 2 \zeta \binom{q + 1}{2} |\mathcal{Q}|$. -/
theorem sum_cliqueExcess_le {V : Type*} [Fintype V] [DecidableEq V] {n q t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 1 ≤ t) (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (T : Fin q → Fin t → Finset V) (i : Fin q) :
    (∑ K ∈ G.cliqueFinset (q + 1), cliqueExcess (containerTuple G v ζ T) i K) ≤
      2 * ζ * (Nat.choose (q + 1) 2 : ℝ) * ((G.cliqueFinset (q + 1)).card : ℝ) := by
  let C := containerTuple G v ζ T
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  calc
    (∑ K ∈ G.cliqueFinset (q + 1), cliqueExcess C i K)
      ≤ ∑ K ∈ G.cliqueFinset (q + 1),
          (1 / (t : ℝ)) * ∑ j : Fin t, (Nat.choose (K ∩ C i j).card 2 : ℝ) := by
        refine Finset.sum_le_sum fun K _ ↦ (cliqueExcess_le_sum_choose_two ht C i K).trans_eq ?_
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congr_arg (fun n : ℕ ↦ (Nat.choose n 2 : ℝ))
          (congr_arg Finset.card (by ext x; simp))
    _ = (1 / (t : ℝ)) *
          ∑ j : Fin t, ∑ K ∈ G.cliqueFinset (q + 1), (Nat.choose (K ∩ C i j).card 2 : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (1 / (t : ℝ)) *
          ∑ j : Fin t, weightedEdgeSum (cliqueAuxGraph G q) (cliqueEdgeWeight G q) (C i j) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact sum_choose_two_inter_cliqueFinset_eq_weightedEdgeSum G q (C i j)
    _ ≤ (1 / (t : ℝ)) *
          ∑ _j : Fin t,
            2 * ζ * totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        exact weightedEdgeSum_buildContainer_le
          (fun e _ ↦ cliqueEdgeWeight_nonneg G q e) v hζ (T i j)
    _ = 2 * ζ * totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [ht_pos.ne']
    _ = 2 * ζ * (Nat.choose (q + 1) 2 : ℝ) * ((G.cliqueFinset (q + 1)).card : ℝ) := by
        rw [totalEdgeWeight_cliqueAuxGraph]
        ring

/-- Rejection vertex set $R(\mathbf{C}) = \{u \in V : \prod_{i = 1}^q b_i(u) \ge \rho_q - \gamma\}$
at excess threshold parameter `γ`. -/
noncomputable def rejectionSet {V : Type*} [Fintype V] {q t : ℕ}
    (C : Fin q → Fin t → Finset V) (γ : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun u : V ↦ rho q - γ ≤ ∏ i : Fin q, avoidDensity C i u)

theorem rejectionSet_def {V : Type*} [Fintype V] {q t : ℕ}
    (C : Fin q → Fin t → Finset V) (γ : ℝ) :
    rejectionSet C γ =
      by classical exact
        Finset.univ.filter (fun u : V ↦ rho q - γ ≤ ∏ i : Fin q, avoidDensity C i u) := by
  unfold rejectionSet; rfl

@[simp, grind =]
theorem mem_rejectionSet {V : Type*} [Fintype V] {q t : ℕ} {C : Fin q → Fin t → Finset V}
    {γ : ℝ} {u : V} :
    u ∈ rejectionSet C γ ↔ rho q - γ ≤ ∏ i : Fin q, avoidDensity C i u := by
  classical
  simp [rejectionSet]

/-- For $\gamma = \sqrt{2 q \binom{q + 1}{2} \zeta}$, at least $(1 - \gamma) |\mathcal{Q}|$
$(q + 1)$-cliques $K \in \mathcal{Q}$ satisfy $\sum_{i = 1}^q \xi_i(K) \le \gamma$. -/
theorem card_cliqueFinset_sum_cliqueExcess_le_ge {V : Type*} [Fintype V] [DecidableEq V]
    {n q t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hq : 1 ≤ q) (ht : 1 ≤ t)
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) (T : Fin q → Fin t → Finset V) :
    let γ := Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)
    let C := containerTuple G v ζ T
    (1 - γ) * ((G.cliqueFinset (q + 1)).card : ℝ) ≤
      (((by classical exact
          ((G.cliqueFinset (q + 1)).filter
            (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)).card : ℕ) : ℝ)) := by
  intro γ C
  let _ : DecidablePred (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ) := Classical.decPred _
  let Q := G.cliqueFinset (q + 1)
  let Q_good := Q.filter (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)
  let Q_bad := Q.filter (fun K ↦ ¬ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)
  have hQgood_eq : (by classical exact ((G.cliqueFinset (q + 1)).filter
      (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)).card) = Q_good.card :=
    congr_arg Finset.card (by ext K; simp [Q_good, Q, SimpleGraph.mem_cliqueFinset_iff])
  rw [hQgood_eq]
  have hchoose_pos : 1 ≤ Nat.choose (q + 1) 2 := by
    have h2 : 2 ≤ q + 1 := by omega
    simpa using Nat.choose_le_choose 2 h2
  have hrad_pos : 0 < 2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hc_pos : (0 : ℝ) < (Nat.choose (q + 1) 2 : ℝ) := Nat.cast_pos.mpr hchoose_pos
    positivity
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hγ_sq : γ ^ 2 = 2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ :=
    Real.sq_sqrt hrad_pos.le
  have hsum_total :
      (∑ K ∈ Q, ∑ i : Fin q, cliqueExcess C i K) ≤ γ ^ 2 * (Q.card : ℝ) := by
    rw [Finset.sum_comm]
    calc
      (∑ i : Fin q, ∑ K ∈ Q, cliqueExcess C i K)
        ≤ ∑ _i : Fin q, 2 * ζ * (Nat.choose (q + 1) 2 : ℝ) * (Q.card : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ sum_cliqueExcess_le ht v hζ.le T i
      _ = (q : ℝ) * (2 * ζ * (Nat.choose (q + 1) 2 : ℝ) * (Q.card : ℝ)) := by
          simp
      _ = γ ^ 2 * (Q.card : ℝ) := by
          rw [hγ_sq]
          ring
  have hbad_sum : γ * (Q_bad.card : ℝ) ≤ γ ^ 2 * (Q.card : ℝ) := by
    calc
      γ * (Q_bad.card : ℝ) = ∑ _K ∈ Q_bad, γ := by simp [mul_comm]
      _ ≤ ∑ K ∈ Q_bad, ∑ i : Fin q, cliqueExcess C i K := by
          refine Finset.sum_le_sum fun K hK ↦ ?_
          have hgt : γ < ∑ i : Fin q, cliqueExcess C i K :=
            lt_of_not_ge (Finset.mem_filter.mp hK).2
          exact hgt.le
      _ ≤ ∑ K ∈ Q, ∑ i : Fin q, cliqueExcess C i K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q) fun _ _ _ ↦
            Finset.sum_nonneg fun i _ ↦ cliqueExcess_nonneg C i _
      _ ≤ γ ^ 2 * (Q.card : ℝ) := hsum_total
  have hbad_le : (Q_bad.card : ℝ) ≤ γ * (Q.card : ℝ) := by
    nlinarith
  have hpart_nat : Q_good.card + Q_bad.card = Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) _
  have hpart : (Q_good.card : ℝ) + (Q_bad.card : ℝ) = (Q.card : ℝ) := by
    exact_mod_cast hpart_nat
  linarith

/-- Lower bound on the normalized degree measure of the rejection set $R(\mathbf{C})$:
$\mu_w(R(\mathbf{C})) \ge (1 - \gamma) / (q + 1)$. -/
theorem setMeasure_rejectionSet_ge {V : Type*} [Fintype V] {n q t d : ℕ} {G : SimpleGraph V}
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hd_le : d ≤ minCodegree G q) (hd : 1 < d) (v : Fin n ≃ V)
    {ζ : ℝ} (hζ : 0 < ζ) (T : Fin q → Fin t → Finset V) :
    let γ := Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)
    (1 - γ) / ((q : ℝ) + 1) ≤
      setMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q)
        (rejectionSet (containerTuple G v ζ T) γ) := by
  classical
  intro γ
  let C := containerTuple G v ζ T
  let R := rejectionSet C γ
  let Q := G.cliqueFinset (q + 1)
  let Q_good := Q.filter (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)
  have hQ_ne : Q.Nonempty := cliqueFinset_nonempty hd_le hd
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ_ne.card_pos
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hgood_inter : ∀ K ∈ Q_good, 1 ≤ (K ∩ R).card := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKQ, hK_sum⟩
    have hK_clq : G.IsNClique (q + 1) K := SimpleGraph.mem_cliqueFinset_iff.mp hKQ
    have hcard_K : Fintype.card K = Fintype.card (Fin (q + 1)) := by simp [hK_clq.card_eq]
    let eK : Fin (q + 1) ≃ K := (Fintype.equivOfCardEq hcard_K).symm
    let X : Fin (q + 1) → Fin q → ℝ := fun r j ↦ containerDensity C j (eK r).val
    have hcol : ∀ j : Fin q, (∑ r : Fin (q + 1), X r j) ≤ 1 + cliqueExcess C j K := by
      intro j
      have hsum_K : (∑ r : Fin (q + 1), X r j) = ∑ u ∈ K, containerDensity C j u := by
        calc
          (∑ r : Fin (q + 1), X r j)
            = ∑ x : K, containerDensity C j x.val :=
              Equiv.sum_comp eK (fun x : K ↦ containerDensity C j x.val)
          _ = ∑ u ∈ K, containerDensity C j u := Finset.sum_coe_sort K _
      rw [hsum_K]
      exact sum_containerDensity_le_one_add_cliqueExcess C j K
    obtain ⟨r₀, hr₀⟩ := exists_row_prod_one_sub_ge_rho_sub_sum hq
      (fun r j ↦ containerDensity_nonneg C j (eK r).val)
      (fun r j ↦ containerDensity_le_one C j (eK r).val)
      (fun j ↦ cliqueExcess_nonneg C j K)
      hcol
    have huR : (eK r₀).val ∈ R := by
      rw [mem_rejectionSet]
      have hprod_eq :
          (∏ j : Fin q, (1 - X r₀ j)) = ∏ j : Fin q, avoidDensity C j (eK r₀).val := rfl
      linarith [hr₀, hprod_eq]
    exact Finset.card_pos.mpr ⟨(eK r₀).val, Finset.mem_inter.mpr ⟨(eK r₀).property, huR⟩⟩
  have hdouble :
      (1 - γ) * (Q.card : ℝ) ≤ ∑ u ∈ R, ((vertexCliqueFinset G (q + 1) u).card : ℝ) := by
    have hincid :
        (∑ u ∈ R, ((vertexCliqueFinset G (q + 1) u).card : ℝ)) =
          ∑ K ∈ Q, ((K ∩ R).card : ℝ) := by
      exact_mod_cast sum_card_vertexCliqueFinset_eq_sum_card_inter G (q + 1) R
    rw [hincid]
    have hcard_good := card_cliqueFinset_sum_cliqueExcess_le_ge (G := G) hq ht v hζ T
    have hQgood_eq : (by classical exact ((G.cliqueFinset (q + 1)).filter
        (fun K ↦ (∑ i : Fin q, cliqueExcess C i K) ≤ γ)).card) = Q_good.card :=
      congr_arg Finset.card (by ext K; simp [Q_good, Q, SimpleGraph.mem_cliqueFinset_iff])
    dsimp only at hcard_good
    rw [hQgood_eq] at hcard_good
    calc
      (1 - γ) * (Q.card : ℝ) ≤ (Q_good.card : ℝ) := hcard_good
      _ = ∑ _K ∈ Q_good, (1 : ℝ) := by simp
      _ ≤ ∑ K ∈ Q_good, ((K ∩ R).card : ℝ) :=
          Finset.sum_le_sum fun K hK ↦ by exact_mod_cast hgood_inter K hK
      _ ≤ ∑ K ∈ Q, ((K ∩ R).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q) fun _ _ _ ↦ by
            positivity
  rw [setMeasure_cliqueAuxGraph G hq R]
  calc
    (1 - γ) / ((q : ℝ) + 1)
      = ((1 - γ) * (Q.card : ℝ)) / (((q : ℝ) + 1) * (Q.card : ℝ)) := by
          field_simp [hq1_pos.ne', hQ_pos.ne']
    _ ≤ (∑ u ∈ R, ((vertexCliqueFinset G (q + 1) u).card : ℝ)) /
          (((q : ℝ) + 1) * (Q.card : ℝ)) :=
        div_le_div_of_nonneg_right hdouble (by positivity)

/-! ### Prefix index selection and counting restricted fingerprint tuples -/

/-- Predicate expressing that prefix length `h` satisfies the simultaneous local bounds
for fingerprint tuple `T`. -/
def IsGoodPrefixIndex {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V) (d : ℕ)
    (v : Fin n ≃ V) (ζ γ β θ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ) : Prop :=
  Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β))) < h ∧
  h ≤ n ∧
  β * (h : ℝ) / 2 ≤
    (((by classical exact
        (rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h).card : ℕ) : ℝ)) ∧
  (∑ i : Fin q, ∑ j : Fin t,
    (((by classical exact (T i j ∩ initialSegment v h).card : ℕ) : ℝ))) < θ * (h : ℝ)

theorem isGoodPrefixIndex_def {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V) (d : ℕ)
    (v : Fin n ≃ V) (ζ γ β θ : ℝ) (T : Fin q → Fin t → Finset V) (h : ℕ) :
    IsGoodPrefixIndex G d v ζ γ β θ T h =
      (Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β))) < h ∧
      h ≤ n ∧
      β * (h : ℝ) / 2 ≤
        (((by classical exact
            (rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h).card : ℕ) : ℝ)) ∧
      (∑ i : Fin q, ∑ j : Fin t,
        (((by classical exact (T i j ∩ initialSegment v h).card : ℕ) : ℝ))) < θ * (h : ℝ)) := by
  unfold IsGoodPrefixIndex; rfl

@[simp, grind =]
theorem isGoodPrefixIndex_iff {V : Type*} [Fintype V] {n q t : ℕ} {G : SimpleGraph V} {d : ℕ}
    {v : Fin n ≃ V} {ζ γ β θ : ℝ} {T : Fin q → Fin t → Finset V} {h : ℕ} :
    IsGoodPrefixIndex G d v ζ γ β θ T h ↔
      Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β))) < h ∧
      h ≤ n ∧
      β * (h : ℝ) / 2 ≤
        (((by classical exact
            (rejectionSet (containerTuple G v ζ T) γ ∩ initialSegment v h).card : ℕ) : ℝ)) ∧
      (∑ i : Fin q, ∑ j : Fin t,
        (((by classical exact (T i j ∩ initialSegment v h).card : ℕ) : ℝ))) < θ * (h : ℝ) := by
  unfold IsGoodPrefixIndex; rfl

/-- Smallest prefix index $h(\mathbf{T})$ satisfying `IsGoodPrefixIndex`. -/
noncomputable def prefixIndex {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V) (d : ℕ)
    (v : Fin n ≃ V) (ζ γ β θ : ℝ) (T : Fin q → Fin t → Finset V) : ℕ :=
  sInf {h : ℕ | IsGoodPrefixIndex G d v ζ γ β θ T h}

theorem prefixIndex_def {V : Type*} [Fintype V] {n q t : ℕ} (G : SimpleGraph V) (d : ℕ)
    (v : Fin n ≃ V) (ζ γ β θ : ℝ) (T : Fin q → Fin t → Finset V) :
    prefixIndex G d v ζ γ β θ T = sInf {h : ℕ | IsGoodPrefixIndex G d v ζ γ β θ T h} := by
  unfold prefixIndex; rfl

theorem prefixIndex_le {V : Type*} [Fintype V] {n q t : ℕ} {G : SimpleGraph V} {d : ℕ}
    {v : Fin n ≃ V} {ζ γ β θ : ℝ} {T : Fin q → Fin t → Finset V} {h : ℕ}
    (hh : IsGoodPrefixIndex G d v ζ γ β θ T h) :
    prefixIndex G d v ζ γ β θ T ≤ h := by
  rw [prefixIndex_def]
  exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hh

/-- Existence and specification of the prefix index $h(\mathbf{T})$ for any valid fingerprint
tuple `T` when $\kappa \ge 1$ and $\gamma < 1$. -/
theorem prefixIndex_spec {V : Type*} [Fintype V] {n q t d : ℕ} {G : SimpleGraph V}
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hd_le : d ≤ minCodegree G q) (hd : 1 < d)
    {v : Fin n ≃ V}
    (hv : Antitone (fun i : Fin n ↦
      weightedDeg (cliqueAuxGraph G q) (cliqueEdgeWeight G q) (v i)))
    {ζ : ℝ} (hζ : 0 < ζ)
    {T : Fin q → Fin t → Finset V} (hT : IsValidFingerprintTuple G v ζ T)
    (hγ_lt : Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ) < 1)
    (hκ :
      1 ≤ Nat.floor (((1 - Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)) /
            ((q : ℝ) + 1)) * ((d : ℝ) - 1) /
          (4 * (2 - (1 - Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)) /
            ((q : ℝ) + 1))))) :
    let γ := Real.sqrt (2 * (q : ℝ) * (Nat.choose (q + 1) 2 : ℝ) * ζ)
    let β := (1 - γ) / ((q : ℝ) + 1)
    let θ := 4 * (q : ℝ) * (t : ℝ) * (2 - β) / (β * ζ * ((d : ℝ) - 1))
    IsGoodPrefixIndex G d v ζ γ β θ T (prefixIndex G d v ζ γ β θ T) := by
  classical
  intro γ β θ
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : 0 < (d : ℝ) - 1 := by linarith
  have hγ_nonneg : 0 ≤ γ := Real.sqrt_nonneg _
  have hβ_pos : 0 < β := div_pos (by linarith) (by positivity)
  have hβ_le_one : β ≤ 1 := by
    have h1 : 1 - γ ≤ 1 := by linarith
    have h2 : (1 : ℝ) ≤ (q : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    exact (div_le_one (by positivity)).mpr (h1.trans h2)
  let e_qt : Fin (q * t) ≃ Fin q × Fin t := finProdFinEquiv.symm
  let T_flat : Fin (q * t) → Finset V := fun idx ↦ T (e_qt idx).1 (e_qt idx).2
  have hs : 1 ≤ q * t := Nat.mul_pos hq ht
  have he_pos : 0 < totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) :=
    totalEdgeWeight_cliqueAuxGraph_pos hq hd_le hd
  have hw_nn : ∀ e ∈ (cliqueAuxGraph G q).edgeSet, 0 ≤ cliqueEdgeWeight G q e :=
    fun e _ ↦ cliqueEdgeWeight_nonneg G q e
  have hT_meas : ∀ idx : Fin (q * t),
      setMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) (T_flat idx) ≤
        1 / (ζ * ((d : ℝ) - 1)) := by
    intro idx
    obtain ⟨I, _, hTI⟩ := hT (e_qt idx).1 (e_qt idx).2
    dsimp only [T_flat]
    rw [hTI]
    exact setMeasure_pruneFingerprint_le he_pos hw_nn hd_real
      (fun _ _ hadj ↦ weightedDeg_cliqueAuxGraph_ge_sub_one_mul hd_le hadj) v hζ I
  obtain ⟨h₀, hh₀_gt, hh₀_le, hh₀_R, hh₀_T⟩ :=
    exists_initialSegment_large_and_small
      (H := cliqueAuxGraph G q) (w := cliqueEdgeWeight G q) (v := v)
      (s := q * t) (r := (d : ℝ) - 1) (τ := 1 / (ζ * ((d : ℝ) - 1))) (β := β)
      (R := rejectionSet (containerTuple G v ζ T) γ) (T := T_flat)
      he_pos hw_nn hv hs hr_pos (by positivity) hβ_pos hβ_le_one
      (fun i ↦ vertexMeasure_cliqueAuxGraph_le hq hd_le hd (v i))
      (setMeasure_rejectionSet_ge hq ht hd_le hd v hζ T)
      hT_meas hκ
  have hsum_flat :
      (∑ idx : Fin (q * t), ((T_flat idx ∩ initialSegment v h₀).card : ℝ)) =
        ∑ i : Fin q, ∑ j : Fin t, ((T i j ∩ initialSegment v h₀).card : ℝ) := by
    calc
      (∑ idx : Fin (q * t), ((T_flat idx ∩ initialSegment v h₀).card : ℝ))
        = ∑ p : Fin q × Fin t,
            ((T p.1 p.2 ∩ initialSegment v h₀).card : ℝ) :=
          Equiv.sum_comp e_qt
            (fun p : Fin q × Fin t ↦ ((T p.1 p.2 ∩ initialSegment v h₀).card : ℝ))
      _ = ∑ i : Fin q, ∑ j : Fin t, ((T i j ∩ initialSegment v h₀).card : ℝ) :=
          Fintype.sum_prod_type _
  have hθ_eq :
      4 * ((q * t : ℕ) : ℝ) * (1 / (ζ * ((d : ℝ) - 1))) * (2 - β) / β = θ := by
    dsimp only [θ]
    push_cast
    field_simp [hβ_pos.ne', hζ.ne', hr_pos.ne']
  rw [hsum_flat, hθ_eq] at hh₀_T
  rw [prefixIndex_def]
  exact Nat.sInf_mem (s := {h : ℕ | IsGoodPrefixIndex G d v ζ γ β θ T h})
    ⟨h₀, hh₀_gt, hh₀_le, hh₀_R, hh₀_T⟩

/-- Finite family of restricted tuples `R_tup : Fin q → Fin t → Finset V` supported inside
`initialSegment v h` with total size strictly less than `θ * h`. -/
noncomputable def restrictedTupleFinset {V : Type*} {n : ℕ} (v : Fin n ≃ V) (q t h : ℕ)
    (θ : ℝ) : Finset (Fin q → Fin t → Finset V) := by
  classical
  let U : Finset (Fin q × Fin t × V) :=
    (Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ initialSegment v h
  exact (U.powerset.filter (fun S ↦ (S.card : ℝ) < θ * (h : ℝ))).image
    (fun S i j ↦ (initialSegment v h).filter (fun u ↦ (i, j, u) ∈ S))

theorem restrictedTupleFinset_def {V : Type*} {n : ℕ} (v : Fin n ≃ V) (q t h : ℕ)
    (θ : ℝ) :
    restrictedTupleFinset v q t h θ =
      by
        classical
        let U : Finset (Fin q × Fin t × V) :=
          (Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ initialSegment v h
        exact (U.powerset.filter (fun S ↦ (S.card : ℝ) < θ * (h : ℝ))).image
          (fun S i j ↦ (initialSegment v h).filter (fun u ↦ (i, j, u) ∈ S)) := by
  unfold restrictedTupleFinset; rfl

@[simp, grind =]
theorem mem_restrictedTupleFinset {V : Type*} {n : ℕ} {v : Fin n ≃ V} {q t h : ℕ} {θ : ℝ}
    {R_tup : Fin q → Fin t → Finset V} :
    R_tup ∈ restrictedTupleFinset v q t h θ ↔
      (∀ i j, R_tup i j ⊆ initialSegment v h) ∧
      (∑ i : Fin q, ∑ j : Fin t,
        (((by classical exact (R_tup i j).card : ℕ) : ℝ))) < θ * (h : ℝ) := by
  classical
  let U : Finset (Fin q × Fin t × V) :=
    (Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ initialSegment v h
  let φ : Finset (Fin q × Fin t × V) → (Fin q → Fin t → Finset V) :=
    fun S i j ↦ (initialSegment v h).filter (fun u ↦ (i, j, u) ∈ S)
  have hsum_card : ∀ S ⊆ U,
      (∑ i : Fin q, ∑ j : Fin t, ((φ S i j).card : ℝ)) = (S.card : ℝ) := by
    intro S hSU
    have hnat : (∑ i : Fin q, ∑ j : Fin t, (φ S i j).card) = S.card := by
      have hterm : ∀ (i : Fin q) (j : Fin t),
          (φ S i j).card = ∑ p ∈ S, if p.1 = i ∧ p.2.1 = j then 1 else 0 := by
        intro i j
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun u _ ↦ (i, j, u))
          (fun u hu ↦ ?_) (fun _ _ _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).2)
          (fun ⟨i', j', u⟩ hp ↦ ?_)
        · have huS : (i, j, u) ∈ S := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨huS, rfl, rfl⟩
        · rcases Finset.mem_filter.mp hp with ⟨hpS, rfl, rfl⟩
          have hpU := hSU hpS
          simp only [U, Finset.mem_product, Finset.mem_univ, true_and] at hpU
          exact ⟨u, Finset.mem_filter.mpr ⟨hpU, hpS⟩, rfl⟩
      simp_rw [hterm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have h1 : ∀ p ∈ S,
          (∑ j : Fin t, ∑ i : Fin q, if p.1 = i ∧ p.2.1 = j then 1 else 0) = 1 := by
        intro ⟨i₀, j₀, u₀⟩ _
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi
            simp [hi.symm]
          · intro hi₀
            exact False.elim (hi₀ (Finset.mem_univ i₀))
        · intro j _ hj
          simp [hj.symm]
        · intro hj₀
          exact False.elim (hj₀ (Finset.mem_univ j₀))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  simp only [restrictedTupleFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hSU, hScard⟩, rfl⟩
    refine ⟨fun i j ↦ Finset.filter_subset _ _, ?_⟩
    rwa [hsum_card S hSU]
  · rintro ⟨hsub, hsum⟩
    let S : Finset (Fin q × Fin t × V) := U.filter (fun p ↦ p.2.2 ∈ R_tup p.1 p.2.1)
    have hSU : S ⊆ U := Finset.filter_subset _ U
    have hφS : φ S = R_tup := by
      ext i j u
      simp only [φ, S, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨hsub i j hu, hsub i j hu, hu⟩⟩
    refine ⟨S, ⟨hSU, ?_⟩, hφS⟩
    rw [← hsum_card S hSU, hφS]
    exact hsum

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : -(1 / 2 : ℝ) + 1 ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith
  have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc
    Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul hhalf_le hhalf_le hpos.le (by norm_num)
    _ = 4 := by norm_num

/-- Restricted fingerprint tuple upper bound: for any prefix length `κ < h ≤ n`, when
`θ ≤ q * t / 2`, the number of restricted tuples in `restrictedTupleFinset v q t h θ` is at most
$\exp(c_{q, \zeta} h t \ln(d - 1) / (d - 1))$ where
$c_{q, \zeta} = 8 q (2 - \beta) / (\beta \zeta)$. -/
theorem card_restrictedTupleFinset_le_exp {V : Type*} {n q t d h : ℕ} (v : Fin n ≃ V)
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hd : 1 < d) {ζ β : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hθ_le : 4 * (q : ℝ) * (t : ℝ) * (2 - β) / (β * ζ * ((d : ℝ) - 1)) ≤
      (q : ℝ) * (t : ℝ) / 2)
    (hh_gt : Nat.floor (β * ((d : ℝ) - 1) / (4 * (2 - β))) < h) (hh_le : h ≤ n) :
    let θ := 4 * (q : ℝ) * (t : ℝ) * (2 - β) / (β * ζ * ((d : ℝ) - 1))
    let c := 8 * (q : ℝ) * (2 - β) / (β * ζ)
    ((restrictedTupleFinset v q t h θ).card : ℝ) ≤
      Real.exp (c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1))) := by
  classical
  intro θ c
  let U : Finset (Fin q × Fin t × V) :=
    (Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ initialSegment v h
  have hU_card : U.card = q * t * h := by
    simp only [U, Finset.card_product, Finset.card_fin, card_initialSegment v hh_le]
    ring
  have hcard_le_sum :
      (restrictedTupleFinset v q t h θ).card ≤
        ∑ z ∈ (Finset.range (q * t * h + 1)).filter (fun z : ℕ ↦ (z : ℝ) < θ * (h : ℝ)),
          Nat.choose (q * t * h) z := by
    rw [restrictedTupleFinset_def]
    calc
      ((U.powerset.filter (fun S ↦ (S.card : ℝ) < θ * (h : ℝ))).image
          (fun S i j ↦ (initialSegment v h).filter (fun u ↦ (i, j, u) ∈ S))).card
        ≤ (U.powerset.filter (fun S ↦ (S.card : ℝ) < θ * (h : ℝ))).card :=
          Finset.card_image_le
      _ = ∑ z ∈ (Finset.range (U.card + 1)).filter (fun z : ℕ ↦ (z : ℝ) < θ * (h : ℝ)),
            Nat.choose U.card z := by
          let Z := (Finset.range (U.card + 1)).filter (fun z : ℕ ↦ (z : ℝ) < θ * (h : ℝ))
          have hbiU :
              U.powerset.filter (fun S ↦ (S.card : ℝ) < θ * (h : ℝ)) =
                Z.biUnion (fun z ↦ U.powersetCard z) := by
            ext S
            simp only [Z, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_range, Finset.mem_powersetCard]
            refine ⟨fun ⟨hSU, hlt⟩ ↦ ⟨S.card, ⟨Nat.lt_succ_of_le (Finset.card_le_card hSU), hlt⟩,
              hSU, rfl⟩, ?_⟩
            rintro ⟨z, ⟨_, hlt⟩, hSU, rfl⟩
            exact ⟨hSU, hlt⟩
          have hdisj : (Z : Set ℕ).PairwiseDisjoint (fun z ↦ U.powersetCard z) := by
            intro z₁ _ z₂ _ hne
            exact Finset.disjoint_left.mpr fun S h1 h2 ↦
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
          rw [hbiU, Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.card_powersetCard z U
      _ = ∑ z ∈ (Finset.range (q * t * h + 1)).filter (fun z : ℕ ↦ (z : ℝ) < θ * (h : ℝ)),
            Nat.choose (q * t * h) z := by rw [hU_card]
  have hd_ge_two : 2 ≤ d := hd
  have hd_sub_ge_one : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_two
    linarith
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have h2β_pos : 0 < 2 - β := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hh_pos : (0 : ℝ) < (h : ℝ) := by
    have : 1 ≤ h := by omega
    exact_mod_cast this
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    positivity
  have hx_pos : 0 < θ * (h : ℝ) := mul_pos hθ_pos hh_pos
  have hx_le_M : θ * (h : ℝ) ≤ ((q * t * h : ℕ) : ℝ) := by
    calc
      θ * (h : ℝ) ≤ ((q : ℝ) * (t : ℝ) / 2) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right hθ_le hh_pos.le
      _ ≤ (q : ℝ) * (t : ℝ) * (h : ℝ) := by nlinarith
      _ = ((q * t * h : ℕ) : ℝ) := by push_cast; ring
  have hbinom := sum_choose_lt_le_exp_mul_div_rpow (M := q * t * h) (x := θ * (h : ℝ))
    hx_pos hx_le_M
  have hbase_eq :
      Real.exp 1 * ((q * t * h : ℕ) : ℝ) / (θ * (h : ℝ)) =
        Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β)) := by
    dsimp only [θ]
    push_cast
    field_simp [hq_pos.ne', ht_pos.ne', hh_pos.ne', hβ₀.ne', hζ₀.ne', hd_sub_pos.ne', h2β_pos.ne']
  have hbase_pos : 0 < Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β)) := by positivity
  have hcoeff_le_one : Real.exp 1 * β * ζ / (4 * (2 - β)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hexp4 : Real.exp 1 ≤ 4 := exp_one_le_four
    have hβζ : β * ζ ≤ 1 := by nlinarith
    calc
      Real.exp 1 * β * ζ = Real.exp 1 * (β * ζ) := by ring
      _ ≤ 4 * 1 := mul_le_mul hexp4 hβζ (by positivity) (by norm_num)
      _ ≤ 4 * (2 - β) := by linarith
  have hbase_le_d :
      Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β)) ≤ (d : ℝ) - 1 := by
    calc
      Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β))
        = (Real.exp 1 * β * ζ / (4 * (2 - β))) * ((d : ℝ) - 1) := by ring
      _ ≤ 1 * ((d : ℝ) - 1) := mul_le_mul_of_nonneg_right hcoeff_le_one hd_sub_pos.le
      _ = (d : ℝ) - 1 := one_mul _
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) - 1) := Real.log_nonneg hd_sub_ge_one
  have hlog_le :
      Real.log (Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β))) ≤
        2 * Real.log ((d : ℝ) - 1) :=
    (Real.log_le_log hbase_pos hbase_le_d).trans (by linarith)
  calc
    ((restrictedTupleFinset v q t h θ).card : ℝ)
      ≤ ∑ z ∈ (Finset.range (q * t * h + 1)).filter (fun z : ℕ ↦ (z : ℝ) < θ * (h : ℝ)),
          (Nat.choose (q * t * h) z : ℝ) := by
        exact_mod_cast hcard_le_sum
    _ ≤ (Real.exp 1 * ((q * t * h : ℕ) : ℝ) / (θ * (h : ℝ))) ^ (θ * (h : ℝ)) := hbinom
    _ = (Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β))) ^ (θ * (h : ℝ)) := by
        rw [hbase_eq]
    _ = Real.exp (Real.log (Real.exp 1 * β * ζ * ((d : ℝ) - 1) / (4 * (2 - β))) *
          (θ * (h : ℝ))) := Real.rpow_def_of_pos hbase_pos _
    _ ≤ Real.exp ((2 * Real.log ((d : ℝ) - 1)) * (θ * (h : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog_le hx_pos.le)
    _ = Real.exp (c * ((h : ℝ) * (t : ℝ) * Real.log ((d : ℝ) - 1) / ((d : ℝ) - 1))) := by
        congr 1
        dsimp only [θ, c]
        field_simp [hβ₀.ne', hζ₀.ne', hd_sub_pos.ne']
        ring

end Papers.arxiv_2608_16740
