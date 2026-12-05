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

public import Papers.arxiv_2605_26505.FriezeTeng

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# Simplicity Criterion and Translation Preprocessing for $P_R$

Formalization of Section 2 (`Lemma \ref{new}`) and Section 2.1 of Narayanan and Stephen:

1. **Combined knapsack identity**: summing the active constraints `(K1)` and `(K2)` cancels
   $s_i$ and $S$, yielding $(2M + s_{\max}) \sum_{i=1}^{2m} v_i = m(2M + s_{\max}) + 2\epsilon$.
2. **Elimination on $V_1$ (`Lemma \ref{new}`)**: if a vertex $\mathbf{v} \in V_1$ lies on
   both `(K1)` and `(K2)`, its unique fractional coordinate $j \in I_f(\mathbf{v})$ must
   satisfy $2s_j = s_{\max}$. Consequently, if no element equals $s_{\max}/2$, $P_R$ is simple.
3. **Even-$s_{\max}$ necessity & translation preprocessing**: any degenerate vertex requires
   $s_{\max}$ to be even, and translating $s_i \mapsto s_i + 1$ preserves `Exact Partition`
   solutions while making $(s + 1)_{\max} = s_{\max} + 1$ odd and hence $P_R$ simple.

## Main declarations

- `sum_mul_eq_of_knapsack1_and_knapsack2`, `lt_sum_of_knapsack1_and_knapsack2`: combined
  knapsack constraint identity and strict coordinate sum lower bound $\sum v_i > m$.
- `two_mul_weight_eq_instanceMax_of_knapsack1_and_knapsack2`: elimination theorem showing that
  any $\mathbf{v} \in V_1$ with both `(K1)` and `(K2)` active has $2s_j = s_{\max}$ at its
  fractional index $j$.
- `isSimpleHPolytope_of_no_half_max`, `not_isDegenerateHPolytope_of_no_half_max`: simplicity and
  non-degeneracy of $P_R$ when no element equals $s_{\max}/2$.
- `even_instanceMax_of_exists_isDegenerateVertex`: necessity of even $s_{\max}$ for degeneracy.
- `hasExactPartition_add_one`, `isSimpleHPolytope_add_one_of_even_max`,
  `not_isDegenerateHPolytope_add_one_of_even_max`,
  `exists_shift_hasExactPartition_and_isSimpleHPolytope`: Section 2.1 translation
  preprocessing $s_i \mapsto s_i + 1$.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2 (`\label{new}`,
  lines 214--299).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26505

section SimplicityAndPreprocessing

/-- Adding the active knapsack constraints `(K1)` and `(K2)` eliminates individual weights and
gives `(2M + s_max) * ∑ v_i = m * (2M + s_max) + 2ε`. -/
lemma sum_mul_eq_of_knapsack1_and_knapsack2 {m : ℕ} {s : Fin (2 * m) → ℤ}
    {v : Fin (2 * m) → ℝ}
    (hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v)
    (hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v) :
    (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) * ∑ i, v i =
      (m : ℝ) * (2 * (bigM s : ℝ) + (instanceMax s : ℝ)) + 2 * epsParam s := by
  rw [knapsack1_mem_activeFacets_iff] at hk1
  rw [knapsack2_mem_activeFacets_iff] at hk2
  have hsum_d : ((∑ i, complementWeight s i : ℤ) : ℝ) =
      2 * (m : ℝ) * (instanceMax s : ℝ) - (instanceTotal s : ℝ) := by
    exact_mod_cast sum_complementWeight m s
  have hcoef : ∀ i : Fin (2 * m),
      ((bigM s + s i : ℤ) : ℝ) + ((bigM s + complementWeight s i : ℤ) : ℝ) =
        2 * (bigM s : ℝ) + (instanceMax s : ℝ) := fun i ↦ by
    exact_mod_cast weight_add_complementWeight s i
  have hcomb : ∑ i, (((bigM s + s i : ℤ) : ℝ) +
      ((bigM s + complementWeight s i : ℤ) : ℝ)) * v i =
      ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i +
        ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hcoef, ← Finset.mul_sum] at hcomb
  rw [hk1, hk2, hsum_d] at hcomb
  linarith

/-- Whenever both `(K1)` and `(K2)` are active at a point `v` (with nonnegative input weights),
the coordinate sum strictly exceeds `m`. -/
lemma lt_sum_of_knapsack1_and_knapsack2 {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v)
    (hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v) :
    (m : ℝ) < ∑ i, v i := by
  have heq := sum_mul_eq_of_knapsack1_and_knapsack2 hk1 hk2
  have heps : 0 < epsParam s := epsParam_pos hs
  have hpos : (0 : ℝ) < 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
    have hM : (0 : ℝ) < bigM s := by exact_mod_cast bigM_pos hs
    have hmax : (0 : ℝ) ≤ instanceMax s := by
      by_cases hm : 0 < m
      · exact_mod_cast instanceMax_nonneg hm hs
      · simp [instanceMax_def, hm]
    linarith
  nlinarith

/-- Elimination theorem on `V₁`: if `v ∈ P_R` has a unique fractional coordinate `j`
(`I_f(v) = {j}`) and both `(K1)` and `(K2)` are active at `v`, then `2 * s j = instanceMax s`
(so `s_j = s_max / 2`). -/
theorem two_mul_weight_eq_instanceMax_of_knapsack1_and_knapsack2 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hvP : v ∈ (friezeTengPolytope s).carrier)
    {j : Fin (2 * m)} (hfrac : fracSupport v = {j})
    (hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v)
    (hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v) :
    2 * s j = instanceMax s := by
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have hsum_v : ∑ i, v i = ((oneSupport v).card : ℝ) + v j := by
    rw [sum_eq_card_oneSupport_add_fracSupport hbox, hfrac, Finset.sum_singleton]
  have hsum_k1 : ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i =
      ((∑ i ∈ oneSupport v, (bigM s + s i) : ℤ) : ℝ) + ((bigM s + s j : ℤ) : ℝ) * v j := by
    rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac, Finset.sum_singleton,
      Int.cast_sum]
  have hk1_eq := knapsack1_mem_activeFacets_iff.mp hk1
  rw [hsum_k1] at hk1_eq
  have hcomb := sum_mul_eq_of_knapsack1_and_knapsack2 hk1 hk2
  rw [hsum_v] at hcomb
  set A : ℤ := bigM s + s j
  set B : ℤ := 2 * bigM s + instanceMax s
  set I : ℤ := ∑ i ∈ oneSupport v, (bigM s + s i)
  set N : ℤ := ((oneSupport v).card : ℤ)
  let c3 : ℤ :=
    2 * A * ((m : ℤ) * B - B * N) - B * (instanceTotal s + 2 * (m : ℤ) * bigM s - 2 * I)
  have hM_ne : (bigM s : ℝ) ≠ 0 := by exact_mod_cast (bigM_pos hs).ne'
  have hB_def : (B : ℝ) = 2 * (bigM s : ℝ) + (instanceMax s : ℝ) := by
    simp [B]
  have hA_def : (A : ℝ) = (bigM s : ℝ) + (s j : ℝ) := by
    simp [A]
  have hk1' : 2 * ((I : ℝ) + (A : ℝ) * v j) -
      ((instanceTotal s : ℝ) + 2 * (m : ℝ) * (bigM s : ℝ)) - 2 * epsParam s = 0 := by
    have hk1'' : (I : ℝ) + (A : ℝ) * v j =
        (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
      simpa [I, A] using hk1_eq
    linarith
  have hcomb' : (B : ℝ) * ((N : ℝ) + v j) - (m : ℝ) * (B : ℝ) - 2 * epsParam s = 0 := by
    have hcomb'' : (B : ℝ) * ((N : ℝ) + v j) = (m : ℝ) * (B : ℝ) + 2 * epsParam s := by
      simpa [B, N] using hcomb
    linarith
  have heps_mul : 2 * (bigM s : ℝ) * epsParam s = 1 := by
    rw [epsParam_def]
    field_simp
  have hdiff_sub : ((instanceMax s - 2 * s j : ℤ) : ℝ) * (2 * epsParam s) = ((c3 : ℤ) : ℝ) := by
    set X : ℝ := 2 * ((I : ℝ) + (A : ℝ) * v j) -
      ((instanceTotal s : ℝ) + 2 * (m : ℝ) * (bigM s : ℝ)) - 2 * epsParam s
    set Y : ℝ := (B : ℝ) * ((N : ℝ) + v j) - (m : ℝ) * (B : ℝ) - 2 * epsParam s
    have halg : ((instanceMax s - 2 * s j : ℤ) : ℝ) * (2 * epsParam s) =
        ((c3 : ℤ) : ℝ) - (B : ℝ) * X + 2 * (A : ℝ) * Y := by
      dsimp only [X, Y, c3]
      push_cast
      rw [hB_def, hA_def]
      ring
    rw [halg, hk1', hcomb']
    ring
  have hpoly_real : ((instanceMax s - 2 * s j : ℤ) : ℝ) = ((c3 * bigM s : ℤ) : ℝ) := by
    push_cast
    calc ((instanceMax s : ℝ) - 2 * (s j : ℝ))
        = ((instanceMax s : ℝ) - 2 * (s j : ℝ)) * (2 * (bigM s : ℝ) * epsParam s) := by
            rw [heps_mul, mul_one]
      _ = (((instanceMax s - 2 * s j : ℤ) : ℝ) * (2 * epsParam s)) * (bigM s : ℝ) := by
            push_cast; ring
      _ = (c3 : ℝ) * (bigM s : ℝ) := by rw [hdiff_sub]
  have hpoly : instanceMax s - 2 * s j = c3 * bigM s := by exact_mod_cast hpoly_real
  have hM_pos : 0 < bigM s := bigM_pos hs
  have hmax_le_M : instanceMax s < bigM s := by
    have h1 := instanceMax_le_instanceTotal hm hs
    rw [bigM_def]
    omega
  have hsj_nn : 0 ≤ s j := hs j
  have hsj_le_max : s j ≤ instanceMax s := le_instanceMax hm s j
  have hlower : -bigM s < instanceMax s - 2 * s j := by omega
  have hupper : instanceMax s - 2 * s j < bigM s := by omega
  rcases (by omega : c3 ≤ -1 ∨ c3 = 0 ∨ 1 ≤ c3) with hc3 | hc3 | hc3
  · have : c3 * bigM s ≤ -bigM s := by nlinarith
    omega
  · rw [hc3, zero_mul] at hpoly
    omega
  · have : bigM s ≤ c3 * bigM s := by nlinarith
    omega

/-- In `V₀`, neither `(K1)` nor `(K2)` is active whenever all input weights are nonnegative. -/
theorem not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hvP : v ∈ (friezeTengPolytope s).carrier)
    (hv0 : (oneSupport v).card + (zeroSupport v).card = 2 * m) :
    FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v := by
  by_cases hM : 2 ≤ bigM s
  · exact not_knapsack1_not_knapsack2_of_mem_vertexClass0 hM hvP hv0
  · have hM_pos : 0 < bigM s := bigM_pos hs
    have hM_eq : bigM s = 1 := by omega
    have hS0 : instanceTotal s = 0 := by rw [bigM_def] at hM_eq; omega
    have hs0 : ∀ i, s i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hs j).mp
        (by simpa [instanceTotal_def] using hS0) i (Finset.mem_univ i)
    have hmax0 : instanceMax s = 0 := by
      by_cases hm : 0 < m
      · obtain ⟨i, hi⟩ := exists_eq_instanceMax hm s
        rw [← hi, hs0 i]
      · simp [instanceMax_def, hm]
    have hd0 : ∀ i, complementWeight s i = 0 := fun i ↦ by
      rw [complementWeight_def, hmax0, hs0 i, sub_zero]
    have heps : epsParam s = 1 / 2 := by rw [epsParam_def, hM_eq]; norm_num
    have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
    have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
    have hfrac_empty : fracSupport v = ∅ := Finset.card_eq_zero.mp (by omega)
    constructor
    · rw [knapsack1_mem_activeFacets_iff, heps, hS0, hM_eq]
      intro heq
      have hsum : ∑ i, ((1 + s i : ℤ) : ℝ) * v i = ((oneSupport v).card : ℝ) := by
        rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
          add_zero]
        simp [hs0]
      rw [hsum] at heq
      have hint2 : ((2 * ((oneSupport v).card : ℤ) : ℤ) : ℝ) = ((2 * (m : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hint3 : 2 * ((oneSupport v).card : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hint2
      omega
    · rw [knapsack2_mem_activeFacets_iff, heps, hM_eq]
      intro heq
      have hsumD : (∑ i, complementWeight s i : ℤ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hd0 i
      have hsum : ∑ i, ((1 + complementWeight s i : ℤ) : ℝ) * v i = ((oneSupport v).card : ℝ) := by
        rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
          add_zero]
        simp [hd0]
      rw [hsum, hsumD] at heq
      have hint2 : ((2 * ((oneSupport v).card : ℤ) : ℤ) : ℝ) = ((2 * (m : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hint3 : 2 * ((oneSupport v).card : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hint2
      omega

/-- When `0 < m`, all weights are nonnegative, and no input element satisfies
`2 * s i = s_max`, no vertex in `V₁` can lie on both `(K1)` and `(K2)`. -/
theorem not_both_knapsack_of_mem_vertexClass1_of_no_half_max {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    (hno : ∀ i : Fin (2 * m), 2 * s i ≠ instanceMax s)
    {v : Fin (2 * m) → ℝ} (hv1 : v ∈ vertexClass1 s) :
    ¬ (FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∧
        FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v) := by
  rintro ⟨hk1, hk2⟩
  obtain ⟨j, hfrac⟩ := exists_fracSupport_eq_singleton_of_mem_vertexClass1 hm hv1
  have hvP := (mem_polytopeVertices_iff.mp hv1.1).1
  exact hno j (two_mul_weight_eq_instanceMax_of_knapsack1_and_knapsack2 hm hs hvP hfrac hk1 hk2)

/-- Simplicity criterion for `P_R`: when `ε = 1 / (2M)`, all weights are nonnegative, and no input
element satisfies `2 * s i = s_max`, the LP relaxation polytope `P_R` is simple. -/
theorem isSimpleHPolytope_of_no_half_max {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) (hno : ∀ i : Fin (2 * m), 2 * s i ≠ instanceMax s) :
    IsSimpleHPolytope (friezeTengPolytope s) := by
  rw [isSimpleHPolytope_iff, polytopeDim_friezeTengPolytope hs]
  intro v hv
  rcases mem_vertexClass0_or_vertexClass1_or_vertexClass2 hv with hv0 | hv1 | hv2
  · have hvP := (mem_polytopeVertices_iff.mp hv).1
    obtain ⟨hk1, hk2⟩ := not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg hs hvP hv0.2
    rw [card_activeFacets_friezeTengPolytope, hv0.2]
    simp only [hk1, hk2, ↓reduceIte]
    rfl
  · by_cases hm : 0 < m
    · have hnot := not_both_knapsack_of_mem_vertexClass1_of_no_half_max hm hs hno hv1
      have hor := knapsack1_or_knapsack2_of_mem_vertexClass1 hm hv1
      rw [card_activeFacets_friezeTengPolytope, hv1.2]
      rcases hor with hk1 | hk2
      · have hk2 : FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v :=
          fun h ↦ hnot ⟨hk1, h⟩
        simp only [hk1, hk2, ↓reduceIte]
        omega
      · have hk1 : FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v :=
          fun h ↦ hnot ⟨h, hk2⟩
        simp only [hk1, hk2, ↓reduceIte]
        omega
    · have hm0 : m = 0 := by omega
      subst hm0
      have hvP := (mem_polytopeVertices_iff.mp hv).1
      have hv0 : (oneSupport v).card + (zeroSupport v).card = 2 * 0 := by
        simpa using hv1.2
      obtain ⟨hk1, hk2⟩ := not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg hs hvP hv0
      rw [card_activeFacets_friezeTengPolytope, hv0]
      simp only [hk1, hk2, ↓reduceIte]
  · by_cases hm : 0 < m
    · exact (not_isDegenerateVertex_of_mem_vertexClass2 hm hs hv2).2.2.1
    · have hm0 : m = 0 := by omega
      subst hm0
      have hvP := (mem_polytopeVertices_iff.mp hv).1
      have hv0 : (oneSupport v).card + (zeroSupport v).card = 2 * 0 := by
        simpa using hv2.2
      obtain ⟨hk1, hk2⟩ := not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg hs hvP hv0
      rw [card_activeFacets_friezeTengPolytope, hv0]
      simp only [hk1, hk2, ↓reduceIte]

/-- When `ε = 1 / (2M)`, all weights are nonnegative, and no input element satisfies
`2 * s i = s_max`, the LP relaxation polytope `P_R` is non-degenerate (contains no degenerate
vertices). -/
theorem not_isDegenerateHPolytope_of_no_half_max {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) (hno : ∀ i, 2 * s i ≠ instanceMax s) :
    ¬ IsDegenerateHPolytope (friezeTengPolytope s) := by
  rw [isDegenerateHPolytope_iff_not_isSimpleHPolytope, not_not]
  exact isSimpleHPolytope_of_no_half_max hs hno

/-- When `0 < m`, all weights are nonnegative, and no input element satisfies
`2 * s i = s_max`, the three vertex classes `V₀`, `V₁`, `V₂` are characterized by lying on
neither `(K1)` nor `(K2)`, on strictly one of `(K1)` or `(K2)`, or on both `(K1)` and `(K2)`. -/
theorem vertexClass_knapsack_characterization {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    (hno : ∀ i : Fin (2 * m), 2 * s i ≠ instanceMax s)
    {v : Fin (2 * m) → ℝ} (hv : v ∈ polytopeVertices (friezeTengPolytope s)) :
    (v ∈ vertexClass0 s ↔
        FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v ∧
        FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v) ∧
      (v ∈ vertexClass1 s ↔
        Xor (FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v)
          (FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v)) ∧
      (v ∈ vertexClass2 s ↔
        FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∧
        FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v) := by
  have hvP := (mem_polytopeVertices_iff.mp hv).1
  have hcard_eq : ((friezeTengPolytope s).activeFacets v).card = 2 * m := by
    have hsimp := isSimpleHPolytope_iff.mp (isSimpleHPolytope_of_no_half_max hs hno) v hv
    rwa [polytopeDim_friezeTengPolytope hs] at hsimp
  rw [card_activeFacets_friezeTengPolytope] at hcard_eq
  have h0 : v ∈ vertexClass0 s ↔
      FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v := by
    refine ⟨fun hv0 ↦ not_knapsack1_not_knapsack2_of_mem_vertexClass0_nonneg hs hvP hv0.2,
      fun ⟨hk1, hk2⟩ ↦ ⟨hv, ?_⟩⟩
    simp only [hk1, hk2, ↓reduceIte] at hcard_eq
    omega
  have h2 : v ∈ vertexClass2 s ↔
      FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
    refine ⟨fun hv2 ↦ ⟨(not_isDegenerateVertex_of_mem_vertexClass2 hm hs hv2).1,
        (not_isDegenerateVertex_of_mem_vertexClass2 hm hs hv2).2.1⟩,
      fun ⟨hk1, hk2⟩ ↦ ⟨hv, ?_⟩⟩
    simp only [hk1, hk2, ↓reduceIte] at hcard_eq
    omega
  refine ⟨h0, ⟨fun hv1 ↦ ?_, fun hxor ↦ ?_⟩, h2⟩
  · have hnot := not_both_knapsack_of_mem_vertexClass1_of_no_half_max hm hs hno hv1
    rcases knapsack1_or_knapsack2_of_mem_vertexClass1 hm hv1 with hk1 | hk2
    · exact Or.inl ⟨hk1, fun hk2 ↦ hnot ⟨hk1, hk2⟩⟩
    · exact Or.inr ⟨hk2, fun hk1 ↦ hnot ⟨hk1, hk2⟩⟩
  · rcases hxor with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
    · refine ⟨hv, ?_⟩
      simp only [hk1, hk2, ↓reduceIte] at hcard_eq
      omega
    · refine ⟨hv, ?_⟩
      simp only [hk1, hk2, ↓reduceIte] at hcard_eq
      omega

/-- Any degenerate vertex of `P_R` requires `s_max` to be even (and some `j` with `2 * s j =
s_max`). -/
theorem exists_two_mul_weight_eq_instanceMax_of_exists_isDegenerateVertex {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    (hdeg : ∃ v, IsDegenerateVertex (friezeTengPolytope s) v) :
    ∃ j : Fin (2 * m), 2 * s j = instanceMax s := by
  by_contra! hno
  exact (not_isSimpleHPolytope_iff_exists_isDegenerateVertex (friezeTengPolytope s)).mpr hdeg
    (isSimpleHPolytope_of_no_half_max hs hno)

/-- Necessity of even `s_max` for degeneracy of `P_R` (when all weights are nonnegative). -/
theorem even_instanceMax_of_exists_isDegenerateVertex {m : ℕ}
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i)
    (hdeg : ∃ v, IsDegenerateVertex (friezeTengPolytope s) v) :
    Even (instanceMax s) := by
  obtain ⟨j, hj⟩ := exists_two_mul_weight_eq_instanceMax_of_exists_isDegenerateVertex hs hdeg
  exact ⟨s j, by omega⟩

/-- Adding any integer constant `c` to every weight preserves `IsExactPartitionSet`. -/
theorem isExactPartitionSet_add_const {m : ℕ} (s : Fin (2 * m) → ℤ) (c : ℤ)
    (I : Finset (Fin (2 * m))) :
    IsExactPartitionSet (fun i ↦ s i + c) I ↔ IsExactPartitionSet s I := by
  simp only [isExactPartitionSet_iff]
  refine and_congr_right fun hcard ↦ ?_
  have hcomp_card : (Finset.univ \ I).card = m := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hsum
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    hcard, hcomp_card]
  simp only [nsmul_eq_mul]
  omega

/-- Adding any integer constant `c` to every weight preserves `HasExactPartition`. -/
theorem hasExactPartition_add_const {m : ℕ} (s : Fin (2 * m) → ℤ) (c : ℤ) :
    HasExactPartition (fun i ↦ s i + c) ↔ HasExactPartition s := by
  simp only [hasExactPartition_iff, isExactPartitionSet_add_const]

/-- Translation preprocessing: adding `1` to every weight preserves `Exact Partition` solutions. -/
theorem hasExactPartition_add_one {m : ℕ} (s : Fin (2 * m) → ℤ) :
    HasExactPartition (fun i ↦ s i + 1) ↔ HasExactPartition s :=
  hasExactPartition_add_const s 1

/-- Adding a constant `c` shifts `instanceMax` by `c` when `0 < m`. -/
lemma instanceMax_add_const {m : ℕ} (hm : 0 < m) (s : Fin (2 * m) → ℤ) (c : ℤ) :
    instanceMax (fun i ↦ s i + c) = instanceMax s + c := by
  obtain ⟨i, hi⟩ := exists_eq_instanceMax hm s
  apply le_antisymm
  · obtain ⟨k, hk⟩ := exists_eq_instanceMax hm (fun j ↦ s j + c)
    rw [← hk]
    linarith [le_instanceMax hm s k]
  · rw [← hi]
    exact le_instanceMax hm (fun j ↦ s j + c) i

/-- If `instanceMax s` is even and `0 < m`, adding `1` to every weight makes `instanceMax` odd. -/
lemma not_even_instanceMax_add_one {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ}
    (heven : Even (instanceMax s)) :
    ¬ Even (instanceMax (fun i ↦ s i + 1)) := by
  rw [instanceMax_add_const hm s 1]
  rcases heven with ⟨k, hk⟩
  rintro ⟨r, hr⟩
  omega

/-- If `instanceMax s` is odd (`¬ Even (instanceMax s)`), no element satisfies
`2 * s i = instanceMax s`. -/
lemma no_half_max_of_not_even {m : ℕ} {s : Fin (2 * m) → ℤ} (hodd : ¬ Even (instanceMax s))
    (i : Fin (2 * m)) :
    2 * s i ≠ instanceMax s := by
  intro heq
  exact hodd ⟨s i, by omega⟩

/-- Translation preprocessing when `s_max` is even and `0 < m`: adding `1` to every nonnegative
element produces a strictly positive instance whose polytope `P_R` is simple while preserving
`Exact Partition` solvability. -/
theorem isSimpleHPolytope_add_one_of_even_max {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) (heven : Even (instanceMax s)) :
    (∀ i, 0 < s i + 1) ∧
      (HasExactPartition (fun i ↦ s i + 1) ↔ HasExactPartition s) ∧
      IsSimpleHPolytope (friezeTengPolytope (fun i ↦ s i + 1)) := by
  have hs1 : ∀ i, 0 < s i + 1 := fun i ↦ by linarith [hs i]
  have hno : ∀ i : Fin (2 * m), 2 * (s i + 1) ≠ instanceMax (fun j ↦ s j + 1) :=
    no_half_max_of_not_even (not_even_instanceMax_add_one hm heven)
  exact ⟨hs1, hasExactPartition_add_one s,
    isSimpleHPolytope_of_no_half_max (fun i ↦ (hs1 i).le) hno⟩

/-- Translation preprocessing non-degeneracy: when `0 < m`, all weights are nonnegative, and
`s_max` is even, adding `1` to every weight guarantees that the resulting exact partition polytope
`P_R` contains no degenerate vertices. -/
theorem not_isDegenerateHPolytope_add_one_of_even_max {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) (heven : Even (instanceMax s)) :
    ¬ IsDegenerateHPolytope (friezeTengPolytope (fun i ↦ s i + 1)) := by
  rw [isDegenerateHPolytope_iff_not_isSimpleHPolytope, not_not]
  exact (isSimpleHPolytope_add_one_of_even_max hm hs heven).2.2

/-- General translation preprocessing for arbitrary integer instances (possibly with negative
entries): there exists an integer shift `c` making all weights strictly positive and yielding a
simple polytope `P_R` while preserving `Exact Partition` solutions. -/
theorem exists_shift_hasExactPartition_and_isSimpleHPolytope {m : ℕ}
    (s : Fin (2 * m) → ℤ) :
    ∃ c : ℤ,
      (∀ i, 0 < s i + c) ∧
      (HasExactPartition (fun i ↦ s i + c) ↔ HasExactPartition s) ∧
      IsSimpleHPolytope (friezeTengPolytope (fun i ↦ s i + c)) := by
  by_cases hm : 0 < m
  · let minVal : ℤ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ s
    let c₀ : ℤ := 1 - minVal
    have hpos₀ : ∀ i, 0 < s i + c₀ := fun i ↦ by
      have hmin : minVal ≤ s i := Finset.inf'_le s (Finset.mem_univ i)
      dsimp only [c₀]
      omega
    by_cases heven : Even (instanceMax (fun i ↦ s i + c₀))
    · obtain ⟨hpos₁, _, hsimp₁⟩ :=
        isSimpleHPolytope_add_one_of_even_max hm (fun i ↦ (hpos₀ i).le) heven
      refine ⟨c₀ + 1, fun i ↦ ?_, hasExactPartition_add_const s (c₀ + 1), ?_⟩
      · simpa [add_assoc] using hpos₁ i
      · simpa [add_assoc] using hsimp₁
    · refine ⟨c₀, hpos₀, hasExactPartition_add_const s c₀, ?_⟩
      exact isSimpleHPolytope_of_no_half_max (fun i ↦ (hpos₀ i).le)
        (no_half_max_of_not_even heven)
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨1, fun i ↦ Fin.elim0 i, hasExactPartition_add_const s 1, ?_⟩
    exact isSimpleHPolytope_of_no_half_max (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

end SimplicityAndPreprocessing

end Papers.arxiv_2605_26505
