module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Narayanan, Tamon Stephen, "A note
   on the exact partition polytope of Frieze and Teng", arXiv:2605.26505,
   https://arxiv.org/abs/2605.26505. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26505.Simplicity

import Mathlib.Tactic.NormNum

/-!
# Necessary and Sufficient Conditions for Degeneracy in $P_R$

Formalization of Section 3.2 (`Lemma 3.1`, `Lemma \ref{epv}`, `Observation \ref{obs}`,
`Theorem 3.4`, Footnote 1, and minimality of $2m = 4$) of Narayanan and Stephen:

1. **Support lower bound on $V_1 \cup V_2$ and Lemma 3.1**: every vertex $\mathbf{v} \in V_1 \cup
   V_2$ satisfies $|I_1(\mathbf{v})| \ge m - 1$, and no vertex $\mathbf{v} \in V_1$ with
   $|I_1(\mathbf{v})| = m - 1$ can be degenerate.
2. **Integer vertices with $m$ ones (`Lemma \ref{epv}` & `Observation \ref{obs}`)**: any vertex
   $\mathbf{v} \in V_0$ with $|I_1(\mathbf{v})| = m$ encodes a valid `Exact Partition` subset and
   leaves exact slack $\epsilon = \frac{1}{2M}$ in both `(K1)` and `(K2)`.
3. **Constructive degeneracy & irredundancy (`Theorem 3.4`)**: any valid `Exact Partition` subset
   $I_1$ ($|I_1| = m$) together with an index $j \notin I_1$ satisfying $s_j = s_{\max}/2$ produces
   a degenerate vertex $\mathbf{v}^* \in V_1$ with fractional coordinate
   $v^*_j = \frac{2\epsilon}{2M + s_{\max}}$ lying on $2m + 1$ active facets, all irredundant
   when weights are positive.
4. **Exact characterization, Footnote 1 bijection, and minimality of $2m = 4$**: $P_R$ is
   degenerate if and only if the instance admits an exact partition and some element equals
   $s_{\max}/2$; degenerate vertices biject with pairs $(I_1, j)$ where $I_1$ is an exact partition
   and $j \notin I_1$ satisfies $s_j = s_{\max}/2$; and for positive weights this forces $m \ge 2$
   ($2m \ge 4$).

## Main declarations

- `alphaParam`: weight deficit
  $\alpha_{\mathbf{v}} = \frac{S}{2} - \sum_{i \in I_1(\mathbf{v})} s_i$.
- `card_oneSupport_ge_sub_one_of_mem_vertexClass1`,
  `card_oneSupport_ge_sub_one_of_mem_vertexClass2`: $|I_1(\mathbf{v})| \ge m - 1$ on $V_1 \cup V_2$.
- `not_isDegenerateVertex_of_card_oneSupport_eq_sub_one`: non-degeneracy on $V_1$ when
  $|I_1(\mathbf{v})| = m - 1$.
- `exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport`,
  `zero_one_mem_friezeTengPolytope_sum_le_and_eq_iff`,
  `hasExactPartition_iff_exists_zero_one_mem_friezeTengPolytope`,
  `exactPartitionSet_of_mem_vertexClass0`, `knapsack_slack_of_mem_vertexClass0`: `0/1` `ILP2`
  formulation equivalence, exact partition characterization on $V_0$, and slack $\epsilon$.
- `degenerateVertexPoint`, `isDegenerateVertex_degenerateVertexPoint`,
  `isDegenerateVertex_of_mem_vertexClass1_of_half_max`,
  `isIrredundantFacet_of_mem_activeFacets_degenerateVertexPoint`: constructive and universal $V_1$
  vertex degeneracy theorems and irredundancy of all $2m + 1$ active facets.
- `exists_isDegenerateVertex_iff`, `degenerateVertexEquiv`, `two_le_of_exists_isDegenerateVertex`:
  complete degeneracy characterization, Footnote 1 bijection, and $m \ge 2$ minimality.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2 (lines 170--179),
  Section 3.2 (`\label{epv}`, lines 673--814), and Footnote 1 (line 728).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_26505

section DegeneracyConditions

/-- Weight deficit `α_v = S / 2 - ∑ i ∈ I₁(v), s_i` at a point `v`. -/
@[expose]
noncomputable def alphaParam {m : ℕ} (s : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) : ℝ :=
  (instanceTotal s : ℝ) / 2 - ∑ i ∈ oneSupport v, (s i : ℝ)

lemma alphaParam_def {m : ℕ} (s : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    alphaParam s v = (instanceTotal s : ℝ) / 2 - ∑ i ∈ oneSupport v, (s i : ℝ) := by rfl

/-- For every vertex `v ∈ V₁`, the `1`-support has size at least `m - 1`. -/
theorem card_oneSupport_ge_sub_one_of_mem_vertexClass1 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv1 : v ∈ vertexClass1 s) :
    m - 1 ≤ (oneSupport v).card := by
  by_contra! hlt
  have hm2 : 2 ≤ m := by omega
  have hvP := (mem_polytopeVertices_iff.mp hv1.1).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  obtain ⟨j, hfrac⟩ := exists_fracSupport_eq_singleton_of_mem_vertexClass1 hm hv1
  have hj_mem_frac : j ∈ fracSupport v := hfrac ▸ Finset.mem_singleton_self j
  have hj_lt : v j < 1 := (mem_fracSupport_iff.mp hj_mem_frac).2
  have hj_not_one : j ∉ oneSupport v :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_oneSupport_fracSupport v) h hj_mem_frac
  let K : Finset (Fin (2 * m)) := insert j (oneSupport v)
  have hK_card : K.card = (oneSupport v).card + 1 := Finset.card_insert_of_notMem hj_not_one
  have hK_le : K.card ≤ m - 1 := by omega
  have hK_real : (K.card : ℝ) ≤ (m : ℝ) - 1 := by
    have hnat : (K.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hK_le
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hnat
  have hM_pos : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
  have hS_nn : (0 : ℝ) ≤ instanceTotal s := by exact_mod_cast instanceTotal_nonneg hs
  have hmax_nn : (0 : ℝ) ≤ instanceMax s := by exact_mod_cast instanceMax_nonneg hm hs
  have heps_pos : 0 < epsParam s := epsParam_pos hs
  have hM_eq : (bigM s : ℝ) = (instanceTotal s : ℝ) + 1 := by rw [bigM_def]; push_cast; ring
  have hk1_not : FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v := by
    rw [knapsack1_mem_activeFacets_iff]
    have hcoef_j : (0 : ℝ) < ((bigM s + s j : ℤ) : ℝ) := by
      have hsj : (0 : ℝ) ≤ s j := by exact_mod_cast hs j
      push_cast; linarith
    have hsum1 : ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i =
        ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) +
          ((bigM s + s j : ℤ) : ℝ) * v j := by
      rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
    have hlt1 : ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) +
        ((bigM s + s j : ℤ) : ℝ) * v j <
        ∑ i ∈ K, ((bigM s + s i : ℤ) : ℝ) := by
      rw [Finset.sum_insert hj_not_one, add_comm ((bigM s + s j : ℤ) : ℝ)]
      linarith [mul_lt_of_lt_one_right hcoef_j hj_lt]
    have hsumK : ∑ i ∈ K, ((bigM s + s i : ℤ) : ℝ) =
        (K.card : ℝ) * (bigM s : ℝ) + ((∑ i ∈ K, s i : ℤ) : ℝ) := by
      simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Int.cast_sum]
    have hsK_le : ((∑ i ∈ K, s i : ℤ) : ℝ) ≤ (instanceTotal s : ℝ) := by
      rw [instanceTotal_def]
      exact_mod_cast Finset.sum_le_univ_sum_of_nonneg hs (s := K)
    have hKM_le : (K.card : ℝ) * (bigM s : ℝ) ≤ ((m : ℝ) - 1) * (bigM s : ℝ) :=
      mul_le_mul_of_nonneg_right hK_real hM_pos.le
    linarith
  have hk2_not : FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v := by
    rw [knapsack2_mem_activeFacets_iff]
    have hd_nn : ∀ i, 0 ≤ complementWeight s i := fun i ↦ complementWeight_nonneg hm s i
    have hcoef_j : (0 : ℝ) < ((bigM s + complementWeight s j : ℤ) : ℝ) := by
      have hdj : (0 : ℝ) ≤ complementWeight s j := by exact_mod_cast hd_nn j
      push_cast; linarith
    have hsum2 : ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i =
        ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) +
          ((bigM s + complementWeight s j : ℤ) : ℝ) * v j := by
      rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
    have hlt2 : ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) +
        ((bigM s + complementWeight s j : ℤ) : ℝ) * v j <
        ∑ i ∈ K, ((bigM s + complementWeight s i : ℤ) : ℝ) := by
      rw [Finset.sum_insert hj_not_one,
        add_comm ((bigM s + complementWeight s j : ℤ) : ℝ)]
      linarith [mul_lt_of_lt_one_right hcoef_j hj_lt]
    have hsumK : ∑ i ∈ K, ((bigM s + complementWeight s i : ℤ) : ℝ) =
        (K.card : ℝ) * ((bigM s : ℝ) + (instanceMax s : ℝ)) - ((∑ i ∈ K, s i : ℤ) : ℝ) := by
      simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Int.cast_sum]
      ring
    have hsK_nn : (0 : ℝ) ≤ ((∑ i ∈ K, s i : ℤ) : ℝ) := by
      exact_mod_cast Finset.sum_nonneg fun i _ ↦ hs i
    have hKM_le : (K.card : ℝ) * ((bigM s : ℝ) + (instanceMax s : ℝ)) ≤
        ((m : ℝ) - 1) * ((bigM s : ℝ) + (instanceMax s : ℝ)) :=
      mul_le_mul_of_nonneg_right hK_real (by linarith)
    have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
        2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
      exact_mod_cast sum_complementWeight m s
    linarith
  rcases knapsack1_or_knapsack2_of_mem_vertexClass1 hm hv1 with hk1 | hk2
  · exact hk1_not hk1
  · exact hk2_not hk2

/-- For every vertex `v ∈ V₂`, the `1`-support has size at least `m - 1`. -/
theorem card_oneSupport_ge_sub_one_of_mem_vertexClass2 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv2 : v ∈ vertexClass2 s) :
    m - 1 ≤ (oneSupport v).card := by
  obtain ⟨hk1, hk2, _⟩ := not_isDegenerateVertex_of_mem_vertexClass2 hm hs hv2
  have hlt := lt_sum_of_knapsack1_and_knapsack2 hs hk1 hk2
  have hbox := (mem_friezeTengPolytope_iff.mp (mem_polytopeVertices_iff.mp hv2.1).1).1
  rw [sum_eq_card_oneSupport_add_fracSupport hbox] at hlt
  have hfrac_lt : ∑ i ∈ fracSupport v, v i < ((fracSupport v).card : ℝ) := by
    have hne : (fracSupport v).Nonempty :=
      Finset.card_pos.mp (by rw [card_fracSupport_eq_two_of_mem_vertexClass2 hm hv2]; omega)
    have hlt_each : ∀ i ∈ fracSupport v, v i < 1 := fun i hi ↦ (mem_fracSupport_iff.mp hi).2
    simpa using Finset.sum_lt_sum_of_nonempty hne hlt_each
  rw [card_fracSupport_eq_two_of_mem_vertexClass2 hm hv2, Nat.cast_ofNat] at hfrac_lt
  have hint : (m : ℝ) < ((oneSupport v).card : ℝ) + 2 := by linarith
  have hint2 : ((m : ℤ) : ℝ) < (((oneSupport v).card + 2 : ℕ) : ℝ) := by
    push_cast; exact hint
  have hint3 : (m : ℤ) < ((oneSupport v).card + 2 : ℕ) := by exact_mod_cast hint2
  omega

/-- For nonnegative weights, a vertex `v ∈ V₁` with `|I₁(v)| = m - 1` cannot be degenerate. -/
theorem not_isDegenerateVertex_of_card_oneSupport_eq_sub_one {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv1 : v ∈ vertexClass1 s) (hcard : (oneSupport v).card = m - 1) :
    ¬ IsDegenerateVertex (friezeTengPolytope s) v := by
  intro hdeg
  have hm : 0 < m := by
    obtain ⟨j₀, _⟩ :=
      exists_two_mul_weight_eq_instanceMax_of_exists_isDegenerateVertex hs ⟨v, hdeg⟩
    have := j₀.isLt
    omega
  obtain ⟨_, hcard_lt⟩ := isDegenerateVertex_iff.mp hdeg
  rw [polytopeDim_friezeTengPolytope hs, card_activeFacets_friezeTengPolytope, hv1.2] at hcard_lt
  have h1 :
      (if FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have h2 :
      (if FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk1
    simp only [hk1, ↓reduceIte] at hcard_lt
    omega
  have hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk2
    simp only [hk2, ↓reduceIte] at hcard_lt
    omega
  have hvP := (mem_polytopeVertices_iff.mp hv1.1).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  obtain ⟨j, hfrac⟩ := exists_fracSupport_eq_singleton_of_mem_vertexClass1 hm hv1
  have hj_lt : v j < 1 := (mem_fracSupport_iff.mp (hfrac ▸ Finset.mem_singleton_self j)).2
  have hhalf : 2 * s j = instanceMax s :=
    two_mul_weight_eq_instanceMax_of_knapsack1_and_knapsack2 hm hs hvP hfrac hk1 hk2
  have hcard_real : ((oneSupport v).card : ℝ) = (m : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hk1_eq := knapsack1_mem_activeFacets_iff.mp hk1
  have hk2_eq := knapsack2_mem_activeFacets_iff.mp hk2
  have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
      2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
    exact_mod_cast sum_complementWeight m s
  rw [hsumD] at hk2_eq
  have hsum1 : ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i =
      ((m : ℝ) - 1) * (bigM s : ℝ) + ∑ i ∈ oneSupport v, (s i : ℝ) +
        ((bigM s : ℝ) + (s j : ℝ)) * v j := by
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
    simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_real]
  have hsum2 : ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i =
      ((m : ℝ) - 1) * ((bigM s : ℝ) + (instanceMax s : ℝ)) - ∑ i ∈ oneSupport v, (s i : ℝ) +
        ((bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ)) * v j := by
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
    simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_real]
    ring
  have hhalf_real : 2 * (s j : ℝ) = (instanceMax s : ℝ) := by exact_mod_cast hhalf
  have hcoef_eq : (bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ) =
      (bigM s : ℝ) + (s j : ℝ) := by
    linarith
  rw [hsum1] at hk1_eq
  rw [hsum2, hcoef_eq] at hk2_eq
  have eq1 : ((bigM s : ℝ) + (s j : ℝ)) * v j =
      alphaParam s v + (bigM s : ℝ) + epsParam s := by
    rw [alphaParam_def]
    linarith
  have eq2 : ((bigM s : ℝ) + (s j : ℝ)) * v j =
      2 * (s j : ℝ) + (bigM s : ℝ) - alphaParam s v + epsParam s := by
    rw [alphaParam_def]
    linarith
  have halpha : alphaParam s v = (s j : ℝ) := by linarith
  have heq_vj : ((bigM s : ℝ) + (s j : ℝ)) * v j = (bigM s : ℝ) + (s j : ℝ) + epsParam s := by
    linarith
  have hcoef_pos : (0 : ℝ) < (bigM s : ℝ) + (s j : ℝ) := by
    have hM : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
    have hsj : (0 : ℝ) ≤ s j := by exact_mod_cast hs j
    linarith
  have heps_pos : 0 < epsParam s := epsParam_pos hs
  have hmul_lt : ((bigM s : ℝ) + (s j : ℝ)) * v j < (bigM s : ℝ) + (s j : ℝ) := by
    nlinarith
  linarith

/-- Any point `v ∈ P_R` with `|I₁(v)| = m` (when `∀ i, 0 ≤ s i`) has `I₁(v)` as an exact
partition subset (`α_v = 0`). -/
theorem exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hvP : v ∈ (friezeTengPolytope s).carrier) (hcard : (oneSupport v).card = m) :
    IsExactPartitionSet s (oneSupport v) := by
  rw [isExactPartitionSet_iff]
  refine ⟨hcard, (sum_eq_complement_iff_two_mul_eq s (oneSupport v)).mpr ?_⟩
  by_cases hS0 : instanceTotal s = 0
  · have hs0 : ∀ i, s i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hs j).mp
        (by simpa [instanceTotal_def] using hS0) i (Finset.mem_univ i)
    simp [hS0, hs0]
  · have hm : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      exact hS0 (by simp [instanceTotal_def])
    have hS_pos : 0 < instanceTotal s := lt_of_le_of_ne (instanceTotal_nonneg hs) (Ne.symm hS0)
    have hM_ge : 2 ≤ bigM s := by rw [bigM_def]; omega
    have heps_lt : epsParam s < 1 / 2 := by
      have hM : (2 : ℝ) ≤ bigM s := by exact_mod_cast hM_ge
      rw [epsParam_def, one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    obtain ⟨hbox, hk1, hk2⟩ := mem_friezeTengPolytope_iff.mp hvP
    have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
        2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
      exact_mod_cast sum_complementWeight m s
    rw [hsumD] at hk2
    have hk1_le : ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) ≤
        (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
      have hterm : ∀ i : Fin (2 * m), 0 ≤ ((bigM s + s i : ℤ) : ℝ) * v i := fun i ↦ by
        have hM : (0 : ℝ) ≤ bigM s := by exact_mod_cast (bigM_pos hs).le
        have hsi : (0 : ℝ) ≤ s i := by exact_mod_cast hs i
        have h1 : (0 : ℝ) ≤ ((bigM s + s i : ℤ) : ℝ) := by push_cast; linarith
        exact mul_nonneg h1 (hbox i).1
      have hsub : ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) =
          ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) * v i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [mem_oneSupport_iff.mp hi, mul_one]
      have huniv := Finset.sum_le_univ_sum_of_nonneg hterm (s := oneSupport v)
      linarith
    have hk1_lhs : ∑ i ∈ oneSupport v, ((bigM s + s i : ℤ) : ℝ) =
        (m : ℝ) * (bigM s : ℝ) + ∑ i ∈ oneSupport v, (s i : ℝ) := by
      simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hk2_le : ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) ≤
        (2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ)) / 2 +
          (m : ℝ) * (bigM s : ℝ) + epsParam s := by
      have hterm : ∀ i : Fin (2 * m), 0 ≤ ((bigM s + complementWeight s i : ℤ) : ℝ) * v i :=
        fun i ↦ by
          have hM : (0 : ℝ) ≤ bigM s := by exact_mod_cast (bigM_pos hs).le
          have hdi : (0 : ℝ) ≤ complementWeight s i := by
            exact_mod_cast complementWeight_nonneg hm s i
          have h1 : (0 : ℝ) ≤ ((bigM s + complementWeight s i : ℤ) : ℝ) := by
            push_cast; linarith
          exact mul_nonneg h1 (hbox i).1
      have hsub : ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) =
          ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [mem_oneSupport_iff.mp hi, mul_one]
      have huniv := Finset.sum_le_univ_sum_of_nonneg hterm (s := oneSupport v)
      linarith
    have hk2_lhs : ∑ i ∈ oneSupport v, ((bigM s + complementWeight s i : ℤ) : ℝ) =
        (m : ℝ) * (bigM s : ℝ) + (m : ℝ) * (instanceMax s : ℝ) -
          ∑ i ∈ oneSupport v, (s i : ℝ) := by
      simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    let k : ℤ := 2 * ∑ i ∈ oneSupport v, s i - instanceTotal s
    have hk_upper : (k : ℝ) < 1 := by
      dsimp only [k]; push_cast; linarith
    have hk_lower : (-1 : ℝ) < (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    have hk_lt_int : k < 1 := by exact_mod_cast hk_upper
    have hk_gt_int : -1 < k := by exact_mod_cast hk_lower
    omega

/-- Every `0/1` point `x ∈ P_R` (with nonnegative weights) has coordinate sum `∑ i, x i ≤ m`,
and achieves equality `∑ i, x i = m` if and only if `oneSupport x` is an `Exact Partition`
solution (`IsExactPartitionSet s (oneSupport x)`). -/
theorem zero_one_mem_friezeTengPolytope_sum_le_and_eq_iff {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) {x : Fin (2 * m) → ℝ}
    (hx01 : ∀ i, x i = 0 ∨ x i = 1) :
    (x ∈ (friezeTengPolytope s).carrier → ∑ i, x i ≤ (m : ℝ)) ∧
      ((x ∈ (friezeTengPolytope s).carrier ∧ ∑ i, x i = (m : ℝ)) ↔
        IsExactPartitionSet s (oneSupport x)) := by
  have hbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i ↦ by
    rcases hx01 i with h | h <;> simp [h]
  have hfrac_empty : fracSupport x = ∅ := by
    ext i
    simp only [mem_fracSupport_iff, Finset.notMem_empty, iff_false]
    rcases hx01 i with h | h <;> simp [h]
  have hsum_x : ∑ i, x i = ((oneSupport x).card : ℝ) := by
    rw [sum_eq_card_oneSupport_add_fracSupport hbox, hfrac_empty, Finset.sum_empty, add_zero]
  refine ⟨fun hx ↦ ?_, ⟨fun ⟨hx, hsum_eq⟩ ↦ ?_, fun hpart ↦ ?_⟩⟩
  · rw [hsum_x]
    exact Nat.cast_le.mpr (card_oneSupport_le_of_mem_friezeTengPolytope hs hx)
  · rw [hsum_x] at hsum_eq
    exact exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport hs hx
      (by exact_mod_cast hsum_eq)
  · obtain ⟨hcard, hsum_comp⟩ := isExactPartitionSet_iff.mp hpart
    have hsum_I1 : 2 * ∑ i ∈ oneSupport x, s i = instanceTotal s :=
      (sum_eq_complement_iff_two_mul_eq s (oneSupport x)).mp hsum_comp
    have hsum_real : (∑ i ∈ oneSupport x, (s i : ℝ)) = (instanceTotal s : ℝ) / 2 := by
      have h2 : ((2 * ∑ i ∈ oneSupport x, s i : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
        exact_mod_cast hsum_I1
      push_cast at h2
      linarith
    have heps : 0 < epsParam s := epsParam_pos hs
    refine ⟨mem_friezeTengPolytope_iff.mpr ⟨hbox, ?_, ?_⟩, by rw [hsum_x, hcard]⟩
    · rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ x hbox, hfrac_empty, Finset.sum_empty,
        add_zero]
      simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      linarith
    · have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
          2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
        exact_mod_cast sum_complementWeight m s
      rw [hsumD, sum_mul_eq_sum_oneSupport_add_fracSupport _ x hbox, hfrac_empty,
        Finset.sum_empty, add_zero]
      simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      linarith

/-- Frieze and Teng's `0/1` integer program `ILP2` attains objective value `m` if and only if
`HasExactPartition s` holds. -/
theorem hasExactPartition_iff_exists_zero_one_mem_friezeTengPolytope {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    HasExactPartition s ↔
      ∃ x ∈ (friezeTengPolytope s).carrier, (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = (m : ℝ) := by
  constructor
  · intro h
    obtain ⟨I, hpart⟩ := hasExactPartition_iff.mp h
    let x : Fin (2 * m) → ℝ := fun i ↦ if i ∈ I then 1 else 0
    have hx01 : ∀ i, x i = 0 ∨ x i = 1 := fun i ↦ by
      dsimp only [x]; split_ifs <;> simp
    have hone : oneSupport x = I := by
      ext i
      simp only [mem_oneSupport_iff, x]
      split_ifs with hi <;> simp [hi]
    have hx_part : IsExactPartitionSet s (oneSupport x) := by rwa [hone]
    obtain ⟨hxP, hsum⟩ :=
      (zero_one_mem_friezeTengPolytope_sum_le_and_eq_iff hs hx01).2.mpr hx_part
    exact ⟨x, hxP, hx01, hsum⟩
  · rintro ⟨x, hxP, hx01, hsum⟩
    exact hasExactPartition_iff.mpr ⟨oneSupport x,
      (zero_one_mem_friezeTengPolytope_sum_le_and_eq_iff hs hx01).2.mp ⟨hxP, hsum⟩⟩

/-- For nonnegative weights, at any vertex `v ∈ V₀` with `|I₁(v)| = m`, the indices `I₁(v)`
form a valid `Exact Partition` subset. -/
theorem exactPartitionSet_of_mem_vertexClass0 {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv0 : v ∈ vertexClass0 s) (hcard : (oneSupport v).card = m) :
    IsExactPartitionSet s (oneSupport v) :=
  exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport hs
    (mem_polytopeVertices_iff.mp hv0.1).1 hcard

/-- For nonnegative weights, at any vertex `v ∈ V₀` with `|I₁(v)| = m`, the slack in both `(K1)`
and `(K2)` equals `ε = 1 / (2M)`. -/
theorem knapsack_slack_of_mem_vertexClass0 {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv0 : v ∈ vertexClass0 s) (hcard : (oneSupport v).card = m) :
    (friezeTengPolytope s).bound .knapsack1 -
        (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ v = epsParam s ∧
      (friezeTengPolytope s).bound .knapsack2 -
        (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ v = epsParam s := by
  have hpart := isExactPartitionSet_iff.mp (exactPartitionSet_of_mem_vertexClass0 hs hv0 hcard)
  have hsum_eq : 2 * ∑ i ∈ oneSupport v, s i = instanceTotal s :=
    (sum_eq_complement_iff_two_mul_eq s (oneSupport v)).mp hpart.2
  have hbox := (mem_friezeTengPolytope_iff.mp (mem_polytopeVertices_iff.mp hv0.1).1).1
  have hfrac_empty : fracSupport v = ∅ :=
    Finset.card_eq_zero.mp (card_fracSupport_eq_zero_of_mem_vertexClass0 hv0)
  have hdot1 : (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ v =
      (m : ℝ) * (bigM s : ℝ) + (instanceTotal s : ℝ) / 2 := by
    simp only [dotProduct, friezeTengPolytope_normal_knapsack1]
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
      add_zero]
    simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have h1 : (∑ x ∈ oneSupport v, (s x : ℝ)) = (instanceTotal s : ℝ) / 2 := by
      have h2 : ((2 * ∑ x ∈ oneSupport v, s x : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
        exact_mod_cast hsum_eq
      push_cast at h2
      linarith
    linarith
  have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
      2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
    exact_mod_cast sum_complementWeight m s
  have hdot2 : (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ v =
      (2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ)) / 2 +
        (m : ℝ) * (bigM s : ℝ) := by
    simp only [dotProduct, friezeTengPolytope_normal_knapsack2]
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
      add_zero]
    simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have h1 : (∑ x ∈ oneSupport v, (s x : ℝ)) = (instanceTotal s : ℝ) / 2 := by
      have h2 : ((2 * ∑ x ∈ oneSupport v, s x : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
        exact_mod_cast hsum_eq
      push_cast at h2
      linarith
    linarith
  rw [friezeTengPolytope_bound_knapsack1, friezeTengPolytope_bound_knapsack2, hdot1, hdot2, hsumD]
  constructor <;> ring

/-- Canonical degenerate vertex `v*` associated with an exact partition subset `I₁` (`|I₁| = m`)
and a complement index `j ∉ I₁` satisfying `2 * s j = s_max`. -/
@[expose]
noncomputable def degenerateVertexPoint {m : ℕ} (s : Fin (2 * m) → ℤ)
    (I₁ : Finset (Fin (2 * m))) (j : Fin (2 * m)) : Fin (2 * m) → ℝ :=
  fun k ↦
    if k ∈ I₁ then 1
    else if k = j then 2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ))
    else 0

lemma degenerateVertexPoint_apply_mem {m : ℕ} (s : Fin (2 * m) → ℤ)
    {I₁ : Finset (Fin (2 * m))} {j k : Fin (2 * m)} (hk : k ∈ I₁) :
    degenerateVertexPoint s I₁ j k = 1 := by
  simp [degenerateVertexPoint, hk]

lemma degenerateVertexPoint_apply_self {m : ℕ} (s : Fin (2 * m) → ℤ)
    {I₁ : Finset (Fin (2 * m))} {j : Fin (2 * m)} (hj : j ∉ I₁) :
    degenerateVertexPoint s I₁ j j =
      2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by
  simp [degenerateVertexPoint, hj]

lemma degenerateVertexPoint_apply_zero {m : ℕ} (s : Fin (2 * m) → ℤ)
    {I₁ : Finset (Fin (2 * m))} {j k : Fin (2 * m)} (hk1 : k ∉ I₁) (hkj : k ≠ j) :
    degenerateVertexPoint s I₁ j k = 0 := by
  simp [degenerateVertexPoint, hk1, hkj]

private lemma degenerateVertexPoint_frac_bounds {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    0 < 2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) ∧
      2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) < 1 := by
  have heps : 0 < epsParam s := epsParam_pos hs
  have hM : (1 : ℝ) ≤ bigM s := by exact_mod_cast (by have := bigM_pos hs; omega : 1 ≤ bigM s)
  have hmax : (0 : ℝ) ≤ instanceMax s := by exact_mod_cast instanceMax_nonneg hm hs
  have hden_pos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
  have hnum_lt_one : 2 * epsParam s ≤ 1 := by
    rw [epsParam_def]
    calc 2 * (1 / (2 * (bigM s : ℝ)))
        = 1 / (bigM s : ℝ) := by field_simp
      _ ≤ 1 := div_le_one_of_le₀ hM (by linarith)
  refine ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  linarith

private lemma degenerateVertexPoint_supports {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    {I₁ : Finset (Fin (2 * m))} {j : Fin (2 * m)} (hj : j ∉ I₁) :
    oneSupport (degenerateVertexPoint s I₁ j) = I₁ ∧
      fracSupport (degenerateVertexPoint s I₁ j) = {j} ∧
      zeroSupport (degenerateVertexPoint s I₁ j) = Finset.univ \ insert j I₁ := by
  obtain ⟨hpos, hlt1⟩ := degenerateVertexPoint_frac_bounds hm hs
  have h1 : oneSupport (degenerateVertexPoint s I₁ j) = I₁ := by
    ext k
    simp only [mem_oneSupport_iff, degenerateVertexPoint]
    split_ifs with hk hkj
    · simp [hk]
    · simp [hk, hlt1.ne]
    · simp [hk]
  have hf : fracSupport (degenerateVertexPoint s I₁ j) = {j} := by
    ext k
    simp only [mem_fracSupport_iff, Finset.mem_singleton, degenerateVertexPoint]
    split_ifs with hk hkj
    · refine ⟨fun h ↦ False.elim (h.2.ne rfl), fun heq ↦ ?_⟩
      subst heq; exact absurd hk hj
    · simp [hkj, hpos, hlt1]
    · simp [hkj]
  have h0 : zeroSupport (degenerateVertexPoint s I₁ j) = Finset.univ \ insert j I₁ := by
    ext k
    simp only [mem_zeroSupport_iff, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      not_or, true_and, degenerateVertexPoint]
    split_ifs with hk hkj
    · simp [hk]
    · simp [hkj, hpos.ne']
    · simp [hk, hkj]
  exact ⟨h1, hf, h0⟩

/-- At `v* = degenerateVertexPoint s I₁ j` (when `IsExactPartitionSet s I₁`, `j ∉ I₁`, and
`2 * s j = s_max`), both `(K1)` and `(K2)` hold with equality, `v* ∈ P_R`, and `v*` has `2m + 1`
active constraints. -/
theorem degenerateVertexPoint_activeFacets_and_card {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    {I₁ : Finset (Fin (2 * m))} (hpart : IsExactPartitionSet s I₁)
    {j : Fin (2 * m)} (hj_not : j ∉ I₁) (hj_half : 2 * s j = instanceMax s) :
    degenerateVertexPoint s I₁ j ∈ (friezeTengPolytope s).carrier ∧
      FriezeTengFacet.knapsack1 ∈
        (friezeTengPolytope s).activeFacets (degenerateVertexPoint s I₁ j) ∧
      FriezeTengFacet.knapsack2 ∈
        (friezeTengPolytope s).activeFacets (degenerateVertexPoint s I₁ j) ∧
      ((friezeTengPolytope s).activeFacets (degenerateVertexPoint s I₁ j)).card = 2 * m + 1 := by
  have hm : 0 < m := by have := j.isLt; omega
  have hpart' := isExactPartitionSet_iff.mp hpart
  let v := degenerateVertexPoint s I₁ j
  obtain ⟨hpos, hlt1⟩ := degenerateVertexPoint_frac_bounds hm hs
  obtain ⟨h1, hf, _⟩ := degenerateVertexPoint_supports hm hs hj_not
  have hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := fun i ↦ by
    dsimp only [v, degenerateVertexPoint]
    split_ifs
    · norm_num
    · exact ⟨hpos.le, hlt1.le⟩
    · norm_num
  have hsum_I1 : 2 * ∑ i ∈ I₁, s i = instanceTotal s :=
    (sum_eq_complement_iff_two_mul_eq s I₁).mp hpart'.2
  have hden_pos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
    have hM : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
    have hmax : (0 : ℝ) ≤ instanceMax s := by exact_mod_cast instanceMax_nonneg hm hs
    linarith
  have hhalf_real : 2 * (s j : ℝ) = (instanceMax s : ℝ) := by exact_mod_cast hj_half
  have hvj : v j = 2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) :=
    degenerateVertexPoint_apply_self s hj_not
  have hdot1 : ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i =
      (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, h1, hf, Finset.sum_singleton, hvj]
    simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, hpart'.1, nsmul_eq_mul]
    have hsum1 : (∑ x ∈ I₁, (s x : ℝ)) = (instanceTotal s : ℝ) / 2 := by
      have h2 : ((2 * ∑ x ∈ I₁, s x : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
        exact_mod_cast hsum_I1
      push_cast at h2; linarith
    have hterm_j : ((bigM s : ℝ) + (s j : ℝ)) *
        (2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ))) = epsParam s := by
      have h2 : 2 * ((bigM s : ℝ) + (s j : ℝ)) = 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
        linarith
      calc ((bigM s : ℝ) + (s j : ℝ)) *
            (2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)))
          = (2 * ((bigM s : ℝ) + (s j : ℝ))) * epsParam s /
              (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by ring
        _ = (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * epsParam s /
              (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by rw [h2]
        _ = epsParam s := by field_simp [hden_pos.ne']
    linarith
  have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
      2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
    exact_mod_cast sum_complementWeight m s
  have hdot2 : ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i =
      ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, h1, hf, Finset.sum_singleton, hvj,
      hsumD]
    have hsum_I1_d : ∑ i ∈ I₁, ((bigM s + complementWeight s i : ℤ) : ℝ) =
        (m : ℝ) * (bigM s : ℝ) + (m : ℝ) * (instanceMax s : ℝ) -
          ∑ x ∈ I₁, (s x : ℝ) := by
      simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, hpart'.1, nsmul_eq_mul]
      ring
    have hsum1 : (∑ x ∈ I₁, (s x : ℝ)) = (instanceTotal s : ℝ) / 2 := by
      have h2 : ((2 * ∑ x ∈ I₁, s x : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
        exact_mod_cast hsum_I1
      push_cast at h2; linarith
    have hterm_j : ((bigM s + complementWeight s j : ℤ) : ℝ) *
        (2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ))) = epsParam s := by
      have h2 : 2 * ((bigM s + complementWeight s j : ℤ) : ℝ) =
          2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
        rw [complementWeight_def]; push_cast; linarith
      calc ((bigM s + complementWeight s j : ℤ) : ℝ) *
            (2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)))
          = (2 * ((bigM s + complementWeight s j : ℤ) : ℝ)) * epsParam s /
              (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by ring
        _ = (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * epsParam s /
              (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by rw [h2]
        _ = epsParam s := by field_simp [hden_pos.ne']
    rw [hsum_I1_d, hterm_j, hsum1]
    ring
  have hvP : v ∈ (friezeTengPolytope s).carrier :=
    mem_friezeTengPolytope_iff.mpr ⟨hbox, hdot1.le, hdot2.le⟩
  have hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v :=
    knapsack1_mem_activeFacets_iff.mpr hdot1
  have hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v :=
    knapsack2_mem_activeFacets_iff.mpr hdot2
  have hcard : ((friezeTengPolytope s).activeFacets v).card = 2 * m + 1 := by
    rw [card_activeFacets_friezeTengPolytope]
    simp only [hk1, hk2, ↓reduceIte]
    have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
    dsimp only [v] at htotal ⊢
    rw [hf, Finset.card_singleton] at htotal
    omega
  exact ⟨hvP, hk1, hk2, hcard⟩

/-- Constructive degeneracy criterion: if all weights are nonnegative, `I₁` is a valid
`Exact Partition` subset (`|I₁| = m`), and `j ∉ I₁` satisfies `2 * s j = s_max`, then
`v* = degenerateVertexPoint s I₁ j` is a degenerate vertex of `P_R` in `V₁` with `2m + 1` active
constraints. -/
theorem isDegenerateVertex_degenerateVertexPoint {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    {I₁ : Finset (Fin (2 * m))} (hpart : IsExactPartitionSet s I₁)
    {j : Fin (2 * m)} (hj_not : j ∉ I₁) (hj_half : 2 * s j = instanceMax s) :
    degenerateVertexPoint s I₁ j ∈ vertexClass1 s ∧
      ((friezeTengPolytope s).activeFacets (degenerateVertexPoint s I₁ j)).card = 2 * m + 1 ∧
      IsDegenerateVertex (friezeTengPolytope s) (degenerateVertexPoint s I₁ j) := by
  have hm : 0 < m := by have := j.isLt; omega
  let v := degenerateVertexPoint s I₁ j
  obtain ⟨hvP, hk1, _, hcard⟩ :=
    degenerateVertexPoint_activeFacets_and_card hs hpart hj_not hj_half
  obtain ⟨_, hf, _⟩ := degenerateVertexPoint_supports hm hs hj_not
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have hv_vert : v ∈ polytopeVertices (friezeTengPolytope s) := by
    refine mem_polytopeVertices_iff.mpr ⟨hvP, fun w hw ↦ ?_⟩
    have hw_not_j : ∀ k ≠ j, w k = 0 := fun k hkj ↦ by
      by_cases hk1_mem : k ∈ I₁
      · have hact : FriezeTengFacet.boxUpper k ∈ (friezeTengPolytope s).activeFacets v :=
          boxUpper_mem_activeFacets_iff.mpr (degenerateVertexPoint_apply_mem s hk1_mem)
        have hdot := hw _ hact
        simpa [dotProduct] using hdot
      · have hact : FriezeTengFacet.boxLower k ∈ (friezeTengPolytope s).activeFacets v :=
          boxLower_mem_activeFacets_iff.mpr (degenerateVertexPoint_apply_zero s hk1_mem hkj)
        have hdot := hw _ hact
        simpa [dotProduct] using hdot
    have hdot_k1 := hw _ hk1
    simp only [dotProduct, friezeTengPolytope_normal_knapsack1] at hdot_k1
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hw_not_j k hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hdot_k1
    have hcoef_ne : ((bigM s + s j : ℤ) : ℝ) ≠ 0 := by
      have hM : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
      have hsj : (0 : ℝ) ≤ s j := by exact_mod_cast hs j
      push_cast; linarith
    ext k
    by_cases hkj : k = j
    · subst hkj
      exact (mul_eq_zero.mp hdot_k1).resolve_left hcoef_ne
    · exact hw_not_j k hkj
  have hv1 : v ∈ vertexClass1 s := by
    refine ⟨hv_vert, ?_⟩
    have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
    dsimp only [v] at htotal ⊢
    rw [hf, Finset.card_singleton] at htotal
    omega
  refine ⟨hv1, hcard, isDegenerateVertex_iff.mpr ⟨hv1.1, ?_⟩⟩
  rw [polytopeDim_friezeTengPolytope hs, hcard]
  omega

/-- Direct `V₁` vertex degeneracy theorem: if `v ∈ V₁` has `|I₁(v)| = m` and its fractional
index `j ∈ I_f(v)` satisfies `2 * s j = s_max` (with nonnegative weights), then
`v = degenerateVertexPoint s (oneSupport v) j` and `v` is a degenerate vertex of `P_R`. -/
theorem isDegenerateVertex_of_mem_vertexClass1_of_half_max {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv1 : v ∈ vertexClass1 s) (hcard : (oneSupport v).card = m)
    {j : Fin (2 * m)} (hj : j ∈ fracSupport v) (hhalf : 2 * s j = instanceMax s) :
    v = degenerateVertexPoint s (oneSupport v) j ∧
      IsDegenerateVertex (friezeTengPolytope s) v := by
  have hm : 0 < m := by have := j.isLt; omega
  have hvP := (mem_polytopeVertices_iff.mp hv1.1).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have hpart : IsExactPartitionSet s (oneSupport v) :=
    exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport hs hvP hcard
  have hsum_I1 : 2 * ∑ i ∈ oneSupport v, s i = instanceTotal s :=
    (sum_eq_complement_iff_two_mul_eq s (oneSupport v)).mp (isExactPartitionSet_iff.mp hpart).2
  have hsum_real : (∑ i ∈ oneSupport v, (s i : ℝ)) = (instanceTotal s : ℝ) / 2 := by
    have h2 : ((2 * ∑ i ∈ oneSupport v, s i : ℤ) : ℝ) = (instanceTotal s : ℝ) := by
      exact_mod_cast hsum_I1
    push_cast at h2
    linarith
  have hj_not : j ∉ oneSupport v :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_oneSupport_fracSupport v) h hj
  have hfrac : fracSupport v = {j} := by
    obtain ⟨j', hfrac'⟩ := exists_fracSupport_eq_singleton_of_mem_vertexClass1 hm hv1
    have hj_eq : j = j' := Finset.mem_singleton.mp (hfrac' ▸ hj)
    subst hj_eq
    exact hfrac'
  have hM_pos : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
  have hmax_nn : (0 : ℝ) ≤ instanceMax s := by exact_mod_cast instanceMax_nonneg hm hs
  have hden_pos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
  have hhalf_real : 2 * (s j : ℝ) = (instanceMax s : ℝ) := by exact_mod_cast hhalf
  have hvj_eq : v j = 2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by
    have hmul : (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * v j = 2 * epsParam s := by
      rcases knapsack1_or_knapsack2_of_mem_vertexClass1 hm hv1 with hk1 | hk2
      · have hk1_eq := knapsack1_mem_activeFacets_iff.mp hk1
        rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
          at hk1_eq
        simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
          at hk1_eq
        have h1 : ((bigM s : ℝ) + (s j : ℝ)) * v j = epsParam s := by linarith
        have h2 : 2 * ((bigM s : ℝ) + (s j : ℝ)) =
            2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
        calc (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * v j
            = 2 * (((bigM s : ℝ) + (s j : ℝ)) * v j) := by rw [← h2]; ring
          _ = 2 * epsParam s := by rw [h1]
      · have hk2_eq := knapsack2_mem_activeFacets_iff.mp hk2
        have hsumD : ((∑ i, complementWeight s i : ℤ) : ℝ) =
            2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
          exact_mod_cast sum_complementWeight m s
        rw [hsumD, sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton]
          at hk2_eq
        simp only [complementWeight_def, Int.cast_add, Int.cast_sub, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at hk2_eq
        have h1 : ((bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ)) * v j = epsParam s := by
          linarith
        have h2 : 2 * ((bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ)) =
            2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
        calc (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * v j
            = 2 * (((bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ)) * v j) := by rw [← h2]; ring
          _ = 2 * epsParam s := by rw [h1]
    field_simp [hden_pos.ne']
    linarith
  have hv_eq : v = degenerateVertexPoint s (oneSupport v) j := by
    ext k
    dsimp only [degenerateVertexPoint]
    split_ifs with hk1' hkj
    · exact mem_oneSupport_iff.mp hk1'
    · subst hkj; exact hvj_eq
    · have huniv := union_oneSupport_zeroSupport_fracSupport hbox
      have hmem : k ∈ oneSupport v ∪ (zeroSupport v ∪ fracSupport v) :=
        huniv ▸ Finset.mem_univ k
      rcases Finset.mem_union.mp hmem with h1' | h23
      · exact absurd h1' hk1'
      · rcases Finset.mem_union.mp h23 with h0' | hf'
        · exact mem_zeroSupport_iff.mp h0'
        · rw [hfrac, Finset.mem_singleton] at hf'
          exact absurd hf' hkj
  exact ⟨hv_eq, hv_eq ▸ (isDegenerateVertex_degenerateVertexPoint hs hpart hj_not hhalf).2.2⟩

private lemma exists_irredundant_witness_from_tangent {m : ℕ}
    {s : Fin (2 * m) → ℤ} (v u : Fin (2 * m) → ℝ)
    (hvP : v ∈ (friezeTengPolytope s).carrier)
    (f : FriezeTengFacet m) (hf : f ∈ (friezeTengPolytope s).activeFacets v)
    (hfu : (friezeTengPolytope s).normal f ⬝ᵥ u = 0)
    (hother : ∀ g ∈ (friezeTengPolytope s).activeFacets v, g ≠ f →
      (friezeTengPolytope s).normal g ⬝ᵥ u < 0) :
    IsIrredundantFacet (friezeTengPolytope s) f := by
  have hslack : ∀ g ∉ (friezeTengPolytope s).activeFacets v,
      (friezeTengPolytope s).normal g ⬝ᵥ v < (friezeTengPolytope s).bound g := fun g hg ↦
    (GeomHPolytope.mem_carrier_iff.mp hvP g).lt_of_ne fun heq ↦
      hg (GeomHPolytope.mem_activeFacets_iff.mpr heq)
  obtain ⟨t, ht, hslack'⟩ :=
    exists_slack_step (friezeTengPolytope s) v (-u) ((friezeTengPolytope s).activeFacets v) hslack
  have hv_mem : v + t • u ∈ (friezeTengPolytope s).carrier := by
    rw [GeomHPolytope.mem_carrier_iff]
    intro g
    by_cases hgact : g ∈ (friezeTengPolytope s).activeFacets v
    · have hgv : (friezeTengPolytope s).normal g ⬝ᵥ v = (friezeTengPolytope s).bound g :=
        GeomHPolytope.mem_activeFacets_iff.mp hgact
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hgv]
      by_cases hgf : g = f
      · subst hgf; rw [hfu, mul_zero, add_zero]
      · nlinarith [hother g hgact hgf]
    · have hs' := hslack' g hgact
      rw [smul_neg, sub_neg_eq_add] at hs'
      exact hs'.le
  rw [isIrredundantFacet_iff]
  refine ⟨v + t • u, hv_mem, Finset.ext fun g ↦ ?_⟩
  rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
  refine ⟨fun hact ↦ ?_, fun hgf ↦ ?_⟩
  · have hgact : g ∈ (friezeTengPolytope s).activeFacets v := by
      by_contra hn
      have hs' := hslack' g hn
      rw [smul_neg, sub_neg_eq_add] at hs'
      exact hs'.ne hact
    have hgv : (friezeTengPolytope s).normal g ⬝ᵥ v = (friezeTengPolytope s).bound g :=
      GeomHPolytope.mem_activeFacets_iff.mp hgact
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hgv] at hact
    by_contra hgf
    nlinarith [hother g hgact hgf]
  · subst hgf
    have hfv : (friezeTengPolytope s).normal g ⬝ᵥ v = (friezeTengPolytope s).bound g :=
      GeomHPolytope.mem_activeFacets_iff.mp hf
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hfv, hfu, mul_zero, add_zero]

/-- All `2m + 1` active constraints at the degenerate vertex `v* = degenerateVertexPoint s I₁ j`
are irredundant facets of `P_R` when all weights are positive. -/
theorem isIrredundantFacet_of_mem_activeFacets_degenerateVertexPoint {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i)
    {I₁ : Finset (Fin (2 * m))} (hpart : IsExactPartitionSet s I₁)
    {j : Fin (2 * m)} (hj_not : j ∉ I₁) (hj_half : 2 * s j = instanceMax s)
    {f : FriezeTengFacet m}
    (hf : f ∈ (friezeTengPolytope s).activeFacets (degenerateVertexPoint s I₁ j)) :
    IsIrredundantFacet (friezeTengPolytope s) f := by
  have hm : 0 < m := by have := j.isLt; omega
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ (hs i).le
  have hpart' := isExactPartitionSet_iff.mp hpart
  let v := degenerateVertexPoint s I₁ j
  obtain ⟨hvP, hk1, hk2, _⟩ :=
    degenerateVertexPoint_activeFacets_and_card hs_nn hpart hj_not hj_half
  obtain ⟨hpos, hlt1⟩ := degenerateVertexPoint_frac_bounds hm hs_nn
  let I₀ : Finset (Fin (2 * m)) := Finset.univ \ insert j I₁
  have hj_not_I0 : j ∉ I₀ := by simp [I₀]
  have hdisj : Disjoint I₁ I₀ := by
    rw [Finset.disjoint_left]
    intro k hk1' hk0'
    exact (Finset.mem_sdiff.mp hk0').2 (Finset.mem_insert_of_mem hk1')
  have hj_not_union : j ∉ I₁ ∪ I₀ := Finset.notMem_union.mpr ⟨hj_not, hj_not_I0⟩
  have huniv_eq : Finset.univ = insert j (I₁ ∪ I₀) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, I₀, Finset.mem_sdiff,
      not_or, true_and, true_iff]
    tauto
  let w : Fin (2 * m) → ℤ := fun k ↦
    if k ∈ I₁ then instanceMax s - 2 * s k
    else if k ∈ I₀ then 2 * s k - instanceMax s
    else 0
  have hsum_w : ∑ k ∈ I₁ ∪ I₀, w k = 0 := by
    rw [Finset.sum_union hdisj]
    have h1 : ∑ k ∈ I₁, w k = (m : ℤ) * instanceMax s - 2 * ∑ k ∈ I₁, s k := by
      have hcongr : ∑ k ∈ I₁, w k = ∑ k ∈ I₁, (instanceMax s - 2 * s k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [w, hk]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, hpart'.1, ← Finset.mul_sum,
        nsmul_eq_mul]
    have hI0_card : (I₀.card : ℤ) = (m : ℤ) - 1 := by
      have hnat : I₀.card = m - 1 := by
        dsimp only [I₀]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hj_not, hpart'.1]
        omega
      rw [hnat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have h0 : ∑ k ∈ I₀, w k =
        2 * ∑ k ∈ I₀, s k - ((m : ℤ) * instanceMax s - instanceMax s) := by
      have hcongr : ∑ k ∈ I₀, w k = ∑ k ∈ I₀, (2 * s k - instanceMax s) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1' : k ∉ I₁ := Finset.disjoint_right.mp hdisj hk
          simp [w, hk1', hk]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul,
        hI0_card]
      ring
    have hsdiff_eq : Finset.univ \ I₁ = insert j I₀ := by
      ext k
      by_cases hkj : k = j <;> simp [I₀, hkj, hj_not]
    have hsum_comp : ∑ k ∈ I₁, s k = s j + ∑ k ∈ I₀, s k := by
      rw [hpart'.2, hsdiff_eq, Finset.sum_insert hj_not_I0]
    omega
  obtain ⟨kmax, hkmax⟩ := exists_eq_instanceMax hm s
  have hkmax_ne_j : kmax ≠ j := by
    intro heq
    have h1 : 2 * s j = s j := by rw [hj_half, ← hkmax, heq]
    have h2 : 0 < s j := hs j
    omega
  have hkmax_mem : kmax ∈ I₁ ∪ I₀ := by
    have hu : kmax ∈ insert j (I₁ ∪ I₀) := huniv_eq ▸ Finset.mem_univ kmax
    exact (Finset.mem_insert.mp hu).resolve_left hkmax_ne_j
  have hwkmax_ne : w kmax ≠ 0 := by
    have hpos_max : 0 < instanceMax s := instanceMax_pos hm hs
    by_cases hk1' : kmax ∈ I₁
    · simp only [w, hk1', ↓reduceIte, hkmax]
      omega
    · have hk0' : kmax ∈ I₀ := (Finset.mem_union.mp hkmax_mem).resolve_left hk1'
      simp only [w, hk1', hk0', ↓reduceIte, hkmax]
      omega
  have hex_pos : ∃ p ∈ I₁ ∪ I₀, 0 < w p := by
    by_contra! hle
    rcases lt_or_gt_of_ne hwkmax_ne with hlt | hgt
    · have hle_sum : -w kmax ≤ ∑ k ∈ I₁ ∪ I₀, (-w k) :=
        Finset.single_le_sum (fun k hk ↦ Int.neg_nonneg.mpr (hle k hk)) hkmax_mem
      have hsum_neg : ∑ k ∈ I₁ ∪ I₀, (-w k) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_w, neg_zero]
      omega
    · have := hle kmax hkmax_mem
      omega
  have hex_neg : ∃ q ∈ I₁ ∪ I₀, w q < 0 := by
    by_contra! hge
    rcases lt_or_gt_of_ne hwkmax_ne with hlt | hgt
    · have := hge kmax hkmax_mem
      omega
    · have hge_sum : w kmax ≤ ∑ k ∈ I₁ ∪ I₀, w k :=
        Finset.single_le_sum (fun k hk ↦ hge k hk) hkmax_mem
      omega
  have hM_pos : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs_nn
  have hmax_pos : (0 : ℝ) < instanceMax s := by exact_mod_cast instanceMax_pos hm hs
  have hden_pos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
  have hhalf_real : 2 * (s j : ℝ) = (instanceMax s : ℝ) := by exact_mod_cast hj_half
  let makeU : (Fin (2 * m) → ℝ) → ℝ → (Fin (2 * m) → ℝ) := fun z δ k ↦
    if k ∈ I₁ then -z k
    else if k = j then -(∑ i ∈ I₁ ∪ I₀, (if i ∈ I₁ then -z i else z i)) - δ
    else z k
  have hdot_calc : ∀ (z : Fin (2 * m) → ℝ) (δ : ℝ),
      (∀ k ∈ I₁, (friezeTengPolytope s).normal (.boxUpper k) ⬝ᵥ makeU z δ = -z k) ∧
      (∀ k ∈ I₀, (friezeTengPolytope s).normal (.boxLower k) ⬝ᵥ makeU z δ = -z k) ∧
      2 * ((friezeTengPolytope s).normal .knapsack1 ⬝ᵥ makeU z δ) =
        ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k - (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * δ ∧
      2 * ((friezeTengPolytope s).normal .knapsack2 ⬝ᵥ makeU z δ) =
        -(∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k) - (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * δ := by
    intro z δ
    have huU : ∀ k ∈ I₁, (friezeTengPolytope s).normal (.boxUpper k) ⬝ᵥ makeU z δ = -z k := by
      intro k hk
      simp only [dotProduct, friezeTengPolytope_normal_boxUpper]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
      simp [makeU, hk]
    have huL : ∀ k ∈ I₀, (friezeTengPolytope s).normal (.boxLower k) ⬝ᵥ makeU z δ = -z k := by
      intro k hk
      have hk1' : k ∉ I₁ := Finset.disjoint_right.mp hdisj hk
      have hkj : k ≠ j := fun h ↦ hj_not_I0 (h ▸ hk)
      simp only [dotProduct, friezeTengPolytope_normal_boxLower]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
      simp [makeU, hk1', hkj]
    let S₁ : ℝ := ∑ i ∈ I₁, z i
    let S₀ : ℝ := ∑ i ∈ I₀, z i
    let T₁ : ℝ := ∑ i ∈ I₁, (s i : ℝ) * z i
    let T₀ : ℝ := ∑ i ∈ I₀, (s i : ℝ) * z i
    let S_u : ℝ := ∑ i ∈ I₁ ∪ I₀, (if i ∈ I₁ then -z i else z i)
    have hSu_eq : S_u = -S₁ + S₀ := by
      dsimp only [S_u, S₁, S₀]
      rw [Finset.sum_union hdisj]
      have h1 : ∑ i ∈ I₁, (if i ∈ I₁ then -z i else z i) = -∑ i ∈ I₁, z i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      have h0 : ∑ i ∈ I₀, (if i ∈ I₁ then -z i else z i) = ∑ i ∈ I₀, z i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.mp hdisj hi]
      rw [h1, h0]
    have hu_j : makeU z δ j = S₁ - S₀ - δ := by
      simp only [makeU, hj_not, ↓reduceIte]
      change -S_u - δ = S₁ - S₀ - δ
      rw [hSu_eq]
      ring
    have hw_sum : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k =
        ((instanceMax s : ℝ) * S₁ - 2 * T₁) + (2 * T₀ - (instanceMax s : ℝ) * S₀) := by
      rw [Finset.sum_union hdisj]
      have hw1 : ∑ k ∈ I₁, (w k : ℝ) * z k = (instanceMax s : ℝ) * S₁ - 2 * T₁ := by
        have hcongr : ∑ k ∈ I₁, (w k : ℝ) * z k =
            ∑ k ∈ I₁, ((instanceMax s : ℝ) * z k - 2 * ((s k : ℝ) * z k)) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [w, hk]; ring
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hw0 : ∑ k ∈ I₀, (w k : ℝ) * z k = 2 * T₀ - (instanceMax s : ℝ) * S₀ := by
        have hcongr : ∑ k ∈ I₀, (w k : ℝ) * z k =
            ∑ k ∈ I₀, (2 * ((s k : ℝ) * z k) - (instanceMax s : ℝ) * z k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk1' : k ∉ I₁ := Finset.disjoint_right.mp hdisj hk
            simp [w, hk1', hk]; ring
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hw1, hw0]
    have hk1_dot : 2 * ((friezeTengPolytope s).normal .knapsack1 ⬝ᵥ makeU z δ) =
        ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k - (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * δ := by
      simp only [dotProduct, friezeTengPolytope_normal_knapsack1]
      rw [huniv_eq, Finset.sum_insert hj_not_union, Finset.sum_union hdisj, hu_j]
      have h1 : ∑ x ∈ I₁, ((bigM s + s x : ℤ) : ℝ) * makeU z δ x =
          -((bigM s : ℝ) * S₁ + T₁) := by
        have hcongr : ∑ x ∈ I₁, ((bigM s + s x : ℤ) : ℝ) * makeU z δ x =
            ∑ x ∈ I₁, -((bigM s : ℝ) * z x + (s x : ℝ) * z x) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [makeU, hx]; ring
        rw [hcongr, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ x ∈ I₀, ((bigM s + s x : ℤ) : ℝ) * makeU z δ x =
          (bigM s : ℝ) * S₀ + T₀ := by
        have hcongr : ∑ x ∈ I₀, ((bigM s + s x : ℤ) : ℝ) * makeU z δ x =
            ∑ x ∈ I₀, ((bigM s : ℝ) * z x + (s x : ℝ) * z x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hx1 : x ∉ I₁ := Finset.disjoint_right.mp hdisj hx
            have hxj : x ≠ j := fun h ↦ hj_not_I0 (h ▸ hx)
            simp [makeU, hx1, hxj]; ring
        rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h0, hw_sum]
      have hj_coef : ((bigM s + s j : ℤ) : ℝ) = (bigM s : ℝ) + (s j : ℝ) := by push_cast; ring
      rw [hj_coef]
      linear_combination (S₁ - S₀ - δ) * hhalf_real
    have hk2_dot : 2 * ((friezeTengPolytope s).normal .knapsack2 ⬝ᵥ makeU z δ) =
        -(∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k) - (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * δ := by
      simp only [dotProduct, friezeTengPolytope_normal_knapsack2]
      rw [huniv_eq, Finset.sum_insert hj_not_union, Finset.sum_union hdisj, hu_j]
      have h1 : ∑ x ∈ I₁, ((bigM s + complementWeight s x : ℤ) : ℝ) * makeU z δ x =
          -(((bigM s : ℝ) + (instanceMax s : ℝ)) * S₁ - T₁) := by
        have hcongr : ∑ x ∈ I₁, ((bigM s + complementWeight s x : ℤ) : ℝ) * makeU z δ x =
            ∑ x ∈ I₁, -(((bigM s : ℝ) + (instanceMax s : ℝ)) * z x - (s x : ℝ) * z x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp [makeU, hx, complementWeight_def]; ring
        rw [hcongr, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : ∑ x ∈ I₀, ((bigM s + complementWeight s x : ℤ) : ℝ) * makeU z δ x =
          ((bigM s : ℝ) + (instanceMax s : ℝ)) * S₀ - T₀ := by
        have hcongr : ∑ x ∈ I₀, ((bigM s + complementWeight s x : ℤ) : ℝ) * makeU z δ x =
            ∑ x ∈ I₀, (((bigM s : ℝ) + (instanceMax s : ℝ)) * z x - (s x : ℝ) * z x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hx1 : x ∉ I₁ := Finset.disjoint_right.mp hdisj hx
            have hxj : x ≠ j := fun h ↦ hj_not_I0 (h ▸ hx)
            simp [makeU, hx1, hxj, complementWeight_def]; ring
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h0, hw_sum]
      have hj_coef : ((bigM s + complementWeight s j : ℤ) : ℝ) =
          (bigM s : ℝ) + (instanceMax s : ℝ) - (s j : ℝ) := by
        rw [complementWeight_def]; push_cast; ring
      rw [hj_coef]
      linear_combination -(S₁ - S₀ - δ) * hhalf_real
    exact ⟨huU, huL, hk1_dot, hk2_dot⟩
  have hact_mem : ∀ g ∈ (friezeTengPolytope s).activeFacets v,
      (∃ k ∈ I₁, g = .boxUpper k) ∨ (∃ k ∈ I₀, g = .boxLower k) ∨
        g = .knapsack1 ∨ g = .knapsack2 := by
    intro g hg
    cases g with
    | boxLower k =>
        have hvk : degenerateVertexPoint s I₁ j k = 0 := boxLower_mem_activeFacets_iff.mp hg
        have hk1' : k ∉ I₁ := fun h ↦ by
          have h1 := degenerateVertexPoint_apply_mem s (j := j) h
          linarith
        have hkj : k ≠ j := fun h ↦ by
          subst h
          have h1 := degenerateVertexPoint_apply_self s hj_not
          linarith
        exact Or.inr (Or.inl ⟨k, by simp [I₀, hkj, hk1'], rfl⟩)
    | boxUpper k =>
        have hvk : degenerateVertexPoint s I₁ j k = 1 := boxUpper_mem_activeFacets_iff.mp hg
        by_cases hk1' : k ∈ I₁
        · exact Or.inl ⟨k, hk1', rfl⟩
        · by_cases hkj : k = j
          · subst hkj
            have h1 := degenerateVertexPoint_apply_self s hj_not
            linarith
          · have h1 := degenerateVertexPoint_apply_zero s (j := j) hk1' hkj
            linarith
    | knapsack1 => exact Or.inr (Or.inr (Or.inl rfl))
    | knapsack2 => exact Or.inr (Or.inr (Or.inr rfl))
  have hbox_irred : ∀ k₀ ∈ I₁ ∪ I₀, ∀ g : FriezeTengFacet m,
      (g = .boxUpper k₀ ∧ k₀ ∈ I₁) ∨ (g = .boxLower k₀ ∧ k₀ ∈ I₀) →
      g ∈ (friezeTengPolytope s).activeFacets v →
      IsIrredundantFacet (friezeTengPolytope s) g := by
    intro k₀ _ g hspec hgact
    let z : Fin (2 * m) → ℝ := fun k ↦ if k = k₀ then 0 else 1
    let S_wz : ℝ := ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k
    let δ : ℝ := (|S_wz| + 1) / (2 * (bigM s : ℝ) + (instanceMax s : ℝ))
    have hδ_pos : 0 < δ := div_pos (by positivity) hden_pos
    have hδ_mul : (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * δ = |S_wz| + 1 := by
      dsimp only [δ]; field_simp [hden_pos.ne']
    obtain ⟨huU, huL, hk1_dot, hk2_dot⟩ := hdot_calc z δ
    have hk1_neg : (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ makeU z δ < 0 := by
      linarith [le_abs_self S_wz]
    have hk2_neg : (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ makeU z δ < 0 := by
      linarith [neg_le_abs S_wz]
    refine exists_irredundant_witness_from_tangent v (makeU z δ) hvP g hgact ?_ ?_
    · rcases hspec with ⟨rfl, hk01⟩ | ⟨rfl, hk00⟩
      · rw [huU k₀ hk01]; simp [z]
      · rw [huL k₀ hk00]; simp [z]
    · intro g' hg' hne
      rcases hact_mem g' hg' with ⟨k, hk1', rfl⟩ | ⟨k, hk0', rfl⟩ | rfl | rfl
      · have hkne : k ≠ k₀ := fun h ↦ by
          subst h
          rcases hspec with ⟨rfl, _⟩ | ⟨hcon, hk00⟩
          · exact hne rfl
          · exact Finset.disjoint_right.mp hdisj hk00 hk1'
        rw [huU k hk1']
        simp [z, hkne]
      · have hkne : k ≠ k₀ := fun h ↦ by
          subst h
          rcases hspec with ⟨hcon, hk01⟩ | ⟨rfl, _⟩
          · exact Finset.disjoint_left.mp hdisj hk01 hk0'
          · exact hne rfl
        rw [huL k hk0']
        simp [z, hkne]
      · exact hk1_neg
      · exact hk2_neg
  rcases hact_mem f hf with ⟨k₀, hk01, rfl⟩ | ⟨k₀, hk00, rfl⟩ | rfl | rfl
  · exact hbox_irred k₀ (Finset.mem_union_left _ hk01) (.boxUpper k₀) (Or.inl ⟨rfl, hk01⟩) hf
  · exact hbox_irred k₀ (Finset.mem_union_right _ hk00) (.boxLower k₀) (Or.inr ⟨rfl, hk00⟩) hf
  · obtain ⟨p, hp, hwp⟩ := hex_pos
    have hwp_pos : (0 : ℝ) < w p := by exact_mod_cast hwp
    let den : ℝ := 2 * (bigM s : ℝ) + (instanceMax s : ℝ)
    let z : Fin (2 * m) → ℝ := fun k ↦ if k = p then 1 + den / (w p : ℝ) else 1
    obtain ⟨huU, huL, hk1_dot, hk2_dot⟩ := hdot_calc z 1
    have hz_pos : ∀ k, 0 < z k := fun k ↦ by
      dsimp only [z]
      split_ifs
      · have : 0 < den / (w p : ℝ) := div_pos hden_pos hwp_pos
        linarith
      · norm_num
    have hsum_wz : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k = den := by
      have hcongr : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k =
          ∑ k ∈ I₁ ∪ I₀, ((w k : ℝ) + if k = p then den else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [z]
        split_ifs with hkp
        · subst hkp; field_simp [hwp_pos.ne']
        · ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' (I₁ ∪ I₀) p (fun _ ↦ den)]
      simp only [hp, ↓reduceIte]
      have h0 : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) = 0 := by exact_mod_cast hsum_w
      linarith
    have hk1_zero : (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ makeU z 1 = 0 := by
      dsimp only [den] at hsum_wz; linarith
    have hk2_neg : (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ makeU z 1 < 0 := by
      dsimp only [den] at hsum_wz; linarith
    refine exists_irredundant_witness_from_tangent v (makeU z 1) hvP .knapsack1 hk1 hk1_zero ?_
    intro g' hg' hne
    rcases hact_mem g' hg' with ⟨k, hk1', rfl⟩ | ⟨k, hk0', rfl⟩ | rfl | rfl
    · rw [huU k hk1']; linarith [hz_pos k]
    · rw [huL k hk0']; linarith [hz_pos k]
    · exact absurd rfl hne
    · exact hk2_neg
  · obtain ⟨q, hq, hwq⟩ := hex_neg
    have hwq_neg : (w q : ℝ) < 0 := by exact_mod_cast hwq
    let den : ℝ := 2 * (bigM s : ℝ) + (instanceMax s : ℝ)
    let z : Fin (2 * m) → ℝ := fun k ↦ if k = q then 1 + den / (-(w q : ℝ)) else 1
    obtain ⟨huU, huL, hk1_dot, hk2_dot⟩ := hdot_calc z 1
    have hz_pos : ∀ k, 0 < z k := fun k ↦ by
      dsimp only [z]
      split_ifs
      · have : 0 < den / (-(w q : ℝ)) := div_pos hden_pos (by linarith)
        linarith
      · norm_num
    have hsum_wz : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k = -den := by
      have hcongr : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) * z k =
          ∑ k ∈ I₁ ∪ I₀, ((w k : ℝ) + if k = q then -den else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [z]
        split_ifs with hkq
        · subst hkq; field_simp [hwq_neg.ne]
        · ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' (I₁ ∪ I₀) q (fun _ ↦ -den)]
      simp only [hq, ↓reduceIte]
      have h0 : ∑ k ∈ I₁ ∪ I₀, (w k : ℝ) = 0 := by exact_mod_cast hsum_w
      linarith
    have hk2_zero : (friezeTengPolytope s).normal .knapsack2 ⬝ᵥ makeU z 1 = 0 := by
      dsimp only [den] at hsum_wz; linarith
    have hk1_neg : (friezeTengPolytope s).normal .knapsack1 ⬝ᵥ makeU z 1 < 0 := by
      dsimp only [den] at hsum_wz; linarith
    refine exists_irredundant_witness_from_tangent v (makeU z 1) hvP .knapsack2 hk2 hk2_zero ?_
    intro g' hg' hne
    rcases hact_mem g' hg' with ⟨k, hk1', rfl⟩ | ⟨k, hk0', rfl⟩ | rfl | rfl
    · rw [huU k hk1']; linarith [hz_pos k]
    · rw [huL k hk0']; linarith [hz_pos k]
    · exact hk1_neg
    · exact absurd rfl hne

/-- Converse degeneracy characterization: when all weights are nonnegative, every degenerate
vertex `v` of `P_R` belongs to `V₁` with `I₁(v)` an exact partition subset (`|I₁(v)| = m`),
`I_f(v) = {j}` satisfying `2 * s j = s_max`, and `v = degenerateVertexPoint s (oneSupport v) j`. -/
theorem exists_degenerateVertexPoint_eq_of_isDegenerateVertex {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hdeg : IsDegenerateVertex (friezeTengPolytope s) v) :
    ∃ (I₁ : Finset (Fin (2 * m))) (j : Fin (2 * m)),
      IsExactPartitionSet s I₁ ∧ j ∉ I₁ ∧ 2 * s j = instanceMax s ∧
        v = degenerateVertexPoint s I₁ j := by
  have hm : 0 < m := by
    obtain ⟨j₀, _⟩ :=
      exists_two_mul_weight_eq_instanceMax_of_exists_isDegenerateVertex hs ⟨v, hdeg⟩
    have := j₀.isLt
    omega
  obtain ⟨hv_vert, hcard_lt⟩ := isDegenerateVertex_iff.mp hdeg
  have hvP := (mem_polytopeVertices_iff.mp hv_vert).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have hv1 : v ∈ vertexClass1 s := by
    rcases mem_vertexClass0_or_vertexClass1_or_vertexClass2 hv_vert with hv0 | hv1 | hv2
    · obtain ⟨hk1, hk2⟩ := not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg hs hvP hv0.2
      rw [polytopeDim_friezeTengPolytope hs, card_activeFacets_friezeTengPolytope, hv0.2]
        at hcard_lt
      simp only [hk1, hk2, ↓reduceIte] at hcard_lt
      omega
    · exact hv1
    · exact absurd hdeg (not_isDegenerateVertex_of_mem_vertexClass2 hm hs hv2).2.2.2
  rw [polytopeDim_friezeTengPolytope hs, card_activeFacets_friezeTengPolytope, hv1.2] at hcard_lt
  have h1 :
      (if FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have h2 :
      (if FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk1
    simp only [hk1, ↓reduceIte] at hcard_lt
    omega
  have hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk2
    simp only [hk2, ↓reduceIte] at hcard_lt
    omega
  obtain ⟨j, hfrac⟩ := exists_fracSupport_eq_singleton_of_mem_vertexClass1 hm hv1
  have hj_mem_frac : j ∈ fracSupport v := hfrac ▸ Finset.mem_singleton_self j
  obtain ⟨hj_pos, hj_lt⟩ := mem_fracSupport_iff.mp hj_mem_frac
  have hj_not : j ∉ oneSupport v :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_oneSupport_fracSupport v) h hj_mem_frac
  have hhalf : 2 * s j = instanceMax s :=
    two_mul_weight_eq_instanceMax_of_knapsack1_and_knapsack2 hm hs hvP hfrac hk1 hk2
  have hge : m - 1 ≤ (oneSupport v).card :=
    card_oneSupport_ge_sub_one_of_mem_vertexClass1 hm hs hv1
  have hne : (oneSupport v).card ≠ m - 1 := fun heq ↦
    not_isDegenerateVertex_of_card_oneSupport_eq_sub_one hs hv1 heq hdeg
  have hcomb := sum_mul_eq_of_knapsack1_and_knapsack2 hk1 hk2
  rw [sum_eq_card_oneSupport_add_fracSupport hbox, hfrac, Finset.sum_singleton] at hcomb
  have hM_ge : (1 : ℝ) ≤ bigM s := by exact_mod_cast (by have := bigM_pos hs; omega : 1 ≤ bigM s)
  have hmax_nn : (0 : ℝ) ≤ instanceMax s := by exact_mod_cast instanceMax_nonneg hm hs
  have hden_pos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by linarith
  have heps_pos : 0 < epsParam s := epsParam_pos hs
  have h2eps_lt : 2 * epsParam s < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
    rw [epsParam_def]
    have h1 : 2 * (1 / (2 * (bigM s : ℝ))) = 1 / (bigM s : ℝ) := by field_simp
    have h2 : 1 / (bigM s : ℝ) ≤ 1 := div_le_one_of_le₀ hM_ge (by linarith)
    linarith
  have hsum_lt_m1 : ((oneSupport v).card : ℝ) < (m : ℝ) + 1 := by nlinarith
  have hle : (oneSupport v).card ≤ m := by
    have h1 : (((oneSupport v).card : ℤ) : ℝ) < (((m + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; exact hsum_lt_m1
    have h2 : ((oneSupport v).card : ℤ) < (m + 1 : ℕ) := by exact_mod_cast h1
    omega
  have hcard_eq : (oneSupport v).card = m := by omega
  have hpart : IsExactPartitionSet s (oneSupport v) :=
    exactPartitionSet_of_mem_friezeTengPolytope_of_card_oneSupport hs hvP hcard_eq
  have hvj_eq : v j = 2 * epsParam s / (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) := by
    have h1 : (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * v j = 2 * epsParam s := by
      rw [hcard_eq] at hcomb
      linarith
    field_simp [hden_pos.ne']
    linarith
  refine ⟨oneSupport v, j, hpart, hj_not, hhalf, ?_⟩
  ext k
  dsimp only [degenerateVertexPoint]
  split_ifs with hk1' hkj
  · exact mem_oneSupport_iff.mp hk1'
  · subst hkj; exact hvj_eq
  · have huniv := union_oneSupport_zeroSupport_fracSupport hbox
    have hmem : k ∈ oneSupport v ∪ (zeroSupport v ∪ fracSupport v) :=
      huniv ▸ Finset.mem_univ k
    rcases Finset.mem_union.mp hmem with h1' | h23
    · exact absurd h1' hk1'
    · rcases Finset.mem_union.mp h23 with h0' | hf'
      · exact mem_zeroSupport_iff.mp h0'
      · rw [hfrac, Finset.mem_singleton] at hf'
        exact absurd hf' hkj

/-- Extraction of the unique fractional index `j ∉ oneSupport v` with `2 * s j = s_max` at any
degenerate vertex `v` of `P_R` (for nonnegative weights). -/
lemma exists_fracIdx_of_isDegenerateVertex {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hdeg : IsDegenerateVertex (friezeTengPolytope s) v) :
    ∃ j : Fin (2 * m),
      IsExactPartitionSet s (oneSupport v) ∧ j ∉ oneSupport v ∧ 2 * s j = instanceMax s ∧
        v = degenerateVertexPoint s (oneSupport v) j := by
  obtain ⟨I₁, j, hpart, hj_not, hhalf, hv_eq⟩ :=
    exists_degenerateVertexPoint_eq_of_isDegenerateVertex hs hdeg
  have hm : 0 < m := by have := j.isLt; omega
  have hI1 : I₁ = oneSupport v := by
    rw [hv_eq, (degenerateVertexPoint_supports hm hs hj_not).1]
  subst hI1
  exact ⟨j, hpart, hj_not, hhalf, hv_eq⟩

private lemma isExactPartitionSet_compl {m : ℕ} {s : Fin (2 * m) → ℤ}
    {I₁ : Finset (Fin (2 * m))} (hpart : IsExactPartitionSet s I₁) :
    IsExactPartitionSet s (Finset.univ \ I₁) := by
  obtain ⟨hcard, hsum⟩ := isExactPartitionSet_iff.mp hpart
  rw [isExactPartitionSet_iff]
  refine ⟨?_, ?_⟩
  · have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hcs
    omega
  · rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I₁)]
    exact hsum.symm

/-- Complete characterization of degeneracy in `P_R`: for nonnegative weights, `P_R` has a
degenerate vertex if and only if the `Exact Partition` instance is a YES-instance and some
element satisfies `2 * s j = s_max`. -/
theorem exists_isDegenerateVertex_iff {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    (∃ v, IsDegenerateVertex (friezeTengPolytope s) v) ↔
      HasExactPartition s ∧ ∃ j : Fin (2 * m), 2 * s j = instanceMax s := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨I₁, j, hpart, _, hhalf, _⟩ :=
      exists_degenerateVertexPoint_eq_of_isDegenerateVertex hs hv
    exact ⟨hasExactPartition_iff.mpr ⟨I₁, hpart⟩, ⟨j, hhalf⟩⟩
  · rintro ⟨hpart_ex, ⟨j, hhalf⟩⟩
    obtain ⟨I₁, hpart⟩ := hasExactPartition_iff.mp hpart_ex
    by_cases hj_not : j ∉ I₁
    · exact ⟨degenerateVertexPoint s I₁ j,
        (isDegenerateVertex_degenerateVertexPoint hs hpart hj_not hhalf).2.2⟩
    · rw [not_not] at hj_not
      have hj_comp : j ∉ Finset.univ \ I₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hj_not
      exact ⟨degenerateVertexPoint s (Finset.univ \ I₁) j,
        (isDegenerateVertex_degenerateVertexPoint hs (isExactPartitionSet_compl hpart)
          hj_comp hhalf).2.2⟩

/-- Explicit bijection between pairs `(I₁, j)`, where `I₁` is an exact partition subset
(`|I₁| = m`) and `j ∉ I₁` satisfies `2 * s j = s_max`, and degenerate vertices of `P_R`
(when all weights are nonnegative). -/
@[expose]
noncomputable def degenerateVertexEquiv {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    {p : Finset (Fin (2 * m)) × Fin (2 * m) //
        IsExactPartitionSet s p.1 ∧ p.2 ∉ p.1 ∧ 2 * s p.2 = instanceMax s} ≃
      {v : Fin (2 * m) → ℝ // IsDegenerateVertex (friezeTengPolytope s) v} where
  toFun p := ⟨degenerateVertexPoint s p.1.1 p.1.2,
    (isDegenerateVertex_degenerateVertexPoint hs p.2.1 p.2.2.1 p.2.2.2).2.2⟩
  invFun v :=
    ⟨⟨oneSupport v.1, Classical.choose (exists_fracIdx_of_isDegenerateVertex hs v.2)⟩,
      by
        have hspec := Classical.choose_spec (exists_fracIdx_of_isDegenerateVertex hs v.2)
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩⟩
  left_inv p := by
    ext1
    have hm : 0 < m := by have := p.1.2.isLt; omega
    have hdeg := (isDegenerateVertex_degenerateVertexPoint hs p.2.1 p.2.2.1 p.2.2.2).2.2
    have hspec := Classical.choose_spec (exists_fracIdx_of_isDegenerateVertex hs hdeg)
    set j' := Classical.choose (exists_fracIdx_of_isDegenerateVertex hs hdeg)
    have hsup1 : oneSupport (degenerateVertexPoint s p.1.1 p.1.2) = p.1.1 :=
      (degenerateVertexPoint_supports hm hs p.2.2.1).1
    have hsupf : fracSupport (degenerateVertexPoint s p.1.1 p.1.2) = {p.1.2} :=
      (degenerateVertexPoint_supports hm hs p.2.2.1).2.1
    have hj'_not : j' ∉ p.1.1 := by
      have := hspec.2.1
      rwa [hsup1] at this
    have hpt : degenerateVertexPoint s p.1.1 p.1.2 = degenerateVertexPoint s p.1.1 j' := by
      have := hspec.2.2.2
      rwa [hsup1] at this
    have hsupf' : fracSupport (degenerateVertexPoint s p.1.1 j') = {j'} :=
      (degenerateVertexPoint_supports hm hs hj'_not).2.1
    have hj_eq : p.1.2 = j' := by
      have hsing : ({p.1.2} : Finset (Fin (2 * m))) = {j'} := by
        rw [← hsupf, ← hsupf', hpt]
      exact Finset.singleton_injective hsing
    ext1
    · exact hsup1
    · exact hj_eq.symm
  right_inv v := by
    ext1
    exact (Classical.choose_spec (exists_fracIdx_of_isDegenerateVertex hs v.2)).2.2.2.symm

/-- Minimality of `2m = 4`: for any positive `Exact Partition` instance with a degenerate
vertex, `2 ≤ m` (and hence `4 ≤ 2 * m`). -/
theorem two_le_of_exists_isDegenerateVertex {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i)
    (hdeg : ∃ v, IsDegenerateVertex (friezeTengPolytope s) v) :
    2 ≤ m := by
  obtain ⟨v, hv⟩ := hdeg
  obtain ⟨I₁, j, hpart, hj_not, hhalf, _⟩ :=
    exists_degenerateVertexPoint_eq_of_isDegenerateVertex (fun i ↦ (hs i).le) hv
  have hm : 0 < m := by have := j.isLt; omega
  by_contra! hm_lt
  have hm1 : m = 1 := by omega
  subst hm1
  have hpart' := isExactPartitionSet_iff.mp hpart
  have hcomp_card : (Finset.univ \ I₁).card = 1 := by
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)
    rw [Finset.card_univ, Fintype.card_fin, hpart'.1] at hcs
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hpart'.1
  have hj_mem : j ∈ Finset.univ \ I₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩
  have hcomp_eq : Finset.univ \ I₁ = {j} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcomp_card
    rw [hb, Finset.mem_singleton] at hj_mem
    subst hj_mem
    exact hb
  have hsa : s a = s j := by
    have hsum := hpart'.2
    rw [hcomp_eq, ha] at hsum
    simpa using hsum
  obtain ⟨kmax, hkmax⟩ := exists_eq_instanceMax Nat.one_pos s
  have hkmax_eq : kmax = a ∨ kmax = j := by
    have hu : kmax ∈ I₁ ∪ (Finset.univ \ I₁) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ I₁)).symm ▸ Finset.mem_univ kmax
    rw [hcomp_eq, ha] at hu
    simpa using hu
  have hmax_eq : instanceMax s = s j := by
    rcases hkmax_eq with rfl | rfl
    · rw [← hkmax, hsa]
    · exact hkmax.symm
  have hsj_pos : 0 < s j := hs j
  omega

end DegeneracyConditions

end Papers.arxiv_2605_26505
