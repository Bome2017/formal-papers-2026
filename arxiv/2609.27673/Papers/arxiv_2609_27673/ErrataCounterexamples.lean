module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang, Lilu Zhao, "A converse to
   the Erdős-Fuchs theorem", arXiv:2609.27673v1, https://arxiv.org/abs/2609.27673v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27673.BoundedDifferencesEst

/-!
# Counterexamples and Repaired Bounds for Source Discrepancies

This module formalizes compiling counterexamples and repaired bounds for the two compiled-source
statement/proof discrepancies documented in `README.md#formalization-notes` for Quan-Hui Yang
and Lilu Zhao, *A converse to the Erdős-Fuchs theorem* (`arXiv:2609.27673`):

1. **Omitted negation in `\label{lem:coordinatechange}` (`not_literal_lem_coordinatechange`)**:
   the preprint literally states `"If 2k ≥ √N, then changing U_k does change S(N)"` (omitting
   `"not"`). We exhibit an explicit witness (`N = 1`, `k = 1`, `u ≡ 1/4`, `u' = update u 1 (3/4)`)
   satisfying all hypotheses (`u l, u' l ∈ (0, 1)`, `u l = u' l` for `l ≠ 1`, `u 1 ≠ u' 1`,
   `√1 ≤ 2 · 1`) for which `S_u(1) = S_{u'}(1)`.
2. **Factor-of-2 range bound in the proof of `\label{lem:oscillation}`
   (`not_pairHeightSum_le_three_sqrt_sqrt`, `pairHeightSum_mem_Icc_two_sqrt_six`)**:
   for `R = √N > 3` and `R - 3 < 2k < R`, the proof asserts that `G_{k,N}` takes values in
   `[0, 3 √R]`. We exhibit `N = 24`, `k = 1`, `u = 1 / 10` where `G_{1,24}(1/10) > 3 · 24^{1/4}`,
   and verify the sharp range `[0, 2 √(6 R)] ⊆ [0, 6 √R]` establishing `Δ_{G_{k,N}} ≤ 6 N^{1/4}`.

## Main declarations

- `Papers.«arxiv-2609.27673».counterexample_lem_coordinatechange_witness`
- `Papers.«arxiv-2609.27673».not_literal_lem_coordinatechange`
- `Papers.«arxiv-2609.27673».counterexample_lem_oscillation_range`
- `Papers.«arxiv-2609.27673».not_pairHeightSum_le_three_sqrt_sqrt`
- `Papers.«arxiv-2609.27673».pairHeightSum_mem_Icc_two_sqrt_six`

## Source correspondence

- `\label{lem:coordinatechange}` (lines 271–272, 301–302):
  `counterexample_lem_coordinatechange_witness`, `not_literal_lem_coordinatechange`
- `\label{lem:oscillation}` proof (line 354):
  `counterexample_lem_oscillation_range`, `not_pairHeightSum_le_three_sqrt_sqrt`,
  `pairHeightSum_mem_Icc_two_sqrt_six`
-/

@[expose] public section

namespace Papers.arxiv_2609_27673

/-! ### 1. Disproof of the Literal Second Claim of `\label{lem:coordinatechange}` -/

section CoordinateChangeErratum

/-- Concrete intended-domain witness showing that changing `U_1` from `1/4` to `3/4` when `N = 1`
and `k = 1` (`2k = 2 ≥ √1`) leaves `S(1)` unchanged. -/
theorem counterexample_lem_coordinatechange_witness :
    let u : ℕ → ℝ := fun _ ↦ 1 / 4
    let u' : ℕ → ℝ := Function.update u 1 (3 / 4)
    (∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ l : ℕ, l ≠ 1 → u l = u' l) ∧
      u 1 ≠ u' 1 ∧
      Real.sqrt 1 ≤ 2 * ((1 : ℕ) : ℝ) ∧
      pairSquareCount (pairedSeq u) 1 = pairSquareCount (pairedSeq u') 1 := by
  intro u u'
  have hu : ∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hu' : ∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1 := fun l ↦ by
    by_cases hl : l = 1
    · subst hl
      simp only [u', Function.update_self]
      norm_num
    · dsimp only [u']
      rw [Function.update_of_ne hl]
      exact hu l
  have heq : ∀ l : ℕ, l ≠ 1 → u l = u' l := fun l hl ↦ (Function.update_of_ne hl (3 / 4) u).symm
  have hne : u 1 ≠ u' 1 := by
    simp only [u, u', Function.update_self]
    norm_num
  have hk : Real.sqrt 1 ≤ 2 * ((1 : ℕ) : ℝ) := by
    rw [Real.sqrt_one]
    norm_num
  exact ⟨hu, hu', heq, hne, hk,
    pairSquareCount_eq_of_eq_ne_of_le hu hu' heq zero_le_one hk⟩

/-- Negation of the literal second statement of `\label{lem:coordinatechange}` (`"If 2k ≥ √N,
then changing U_k does change S(N)"`, omitting `"not"`). -/
theorem not_literal_lem_coordinatechange :
    ¬ ∀ (u u' : ℕ → ℝ),
      (∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ k : ℕ, (∀ l : ℕ, l ≠ k → u l = u' l) → u k ≠ u' k →
      ∀ N : ℝ, 0 ≤ N → Real.sqrt N ≤ 2 * (k : ℝ) →
      pairSquareCount (pairedSeq u) N ≠ pairSquareCount (pairedSeq u') N := by
  intro h
  obtain ⟨hu, hu', heq, hne, hk, hcnt⟩ := counterexample_lem_coordinatechange_witness
  exact (h (fun _ ↦ 1 / 4) (Function.update (fun _ ↦ 1 / 4) 1 (3 / 4))
    hu hu' 1 heq hne 1 zero_le_one hk) hcnt

end CoordinateChangeErratum

/-! ### 2. Disproof of the `[0, 3√R]` Range Claim in `\label{lem:oscillation}` -/

section OscillationRangeErratum

/-- Concrete intended-domain counterexample (`N = 24`, `k = 1`, `u = 1/10`) showing that `G_{k,N}`
can strictly exceed `3 √R = 3 N^{1/4}` even when `R = √N > 3` and `R - 3 < 2k < R`. -/
theorem counterexample_lem_oscillation_range :
    3 < Real.sqrt 24 ∧
      Real.sqrt 24 - 3 < 2 * ((1 : ℕ) : ℝ) ∧
      2 * ((1 : ℕ) : ℝ) < Real.sqrt 24 ∧
      (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      3 * Real.sqrt (Real.sqrt 24) < pairHeightSum 1 24 (1 / 10) := by
  have hR_lo : 3 < Real.sqrt 24 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hR_gt2 : (2 : ℝ) < Real.sqrt 24 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hR_lt5 : Real.sqrt 24 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmem : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hterm1 : (44 / 10 : ℝ) < circHeight 24 (2 * ((1 : ℕ) : ℝ) + 1 / 10) := by
    rw [circHeight_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hval : 24 - (2 * ((1 : ℕ) : ℝ) + 1 / 10) ^ 2 = 1959 / 100 := by push_cast; norm_num
    rw [hval, lt_max_iff]
    left
    norm_num
  have hterm2 : (29 / 10 : ℝ) < circHeight 24 (2 * ((1 : ℕ) : ℝ) + 2 - 1 / 10) := by
    rw [circHeight_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hval : 24 - (2 * ((1 : ℕ) : ℝ) + 2 - 1 / 10) ^ 2 = 879 / 100 := by push_cast; norm_num
    rw [hval, lt_max_iff]
    left
    norm_num
  have hsum_gt : (73 / 10 : ℝ) < pairHeightSum 1 24 (1 / 10) := by
    rw [pairHeightSum_def]
    linarith
  have hrhs_lt : 3 * Real.sqrt (Real.sqrt 24) < (73 / 10 : ℝ) := by
    have hsq_rt : Real.sqrt (Real.sqrt 24) < (73 / 30 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      calc Real.sqrt 24 < 5 := hR_lt5
        _ < (73 / 30 : ℝ) ^ 2 := by norm_num
    linarith
  refine ⟨hR_lo, by push_cast; linarith, by push_cast; linarith, hmem, hrhs_lt.trans hsum_gt⟩

/-- Negation of the proof claim in `\label{lem:oscillation}` (line 354) that `G_{k,N}` takes
values in `[0, 3√R]` for `R = √N > 3` and `R - 3 < 2k < R`. -/
theorem not_pairHeightSum_le_three_sqrt_sqrt :
    ¬ ∀ (k : ℕ) (N : ℝ), 0 ≤ N → 3 < Real.sqrt N →
      Real.sqrt N - 3 < 2 * (k : ℝ) → 2 * (k : ℝ) < Real.sqrt N →
      ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        pairHeightSum k N u ∈ Set.Icc (0 : ℝ) (3 * Real.sqrt (Real.sqrt N)) := by
  intro h
  obtain ⟨hR3, hk1, hk2, hu, hgt⟩ := counterexample_lem_oscillation_range
  have hmem := h 1 24 (by norm_num) hR3 hk1 hk2 (1 / 10) hu
  linarith [hmem.2]

/-- Repaired sharp range bound for the proof of `\label{lem:oscillation}`: when `R = √N > 3` and
`R - 3 < 2k < R`, `G_{k,N}(u) ∈ [0, 2 √(6 R)] ⊆ [0, 6 √R]` for all `u ∈ (0, 1)`. -/
theorem pairHeightSum_mem_Icc_two_sqrt_six {k : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hR3 : 3 < Real.sqrt N) (hk₁ : Real.sqrt N - 3 < 2 * (k : ℝ)) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pairHeightSum k N u ∈ Set.Icc (0 : ℝ) (2 * Real.sqrt (6 * Real.sqrt N)) ∧
      pairHeightSum k N u ∈ Set.Icc (0 : ℝ) (6 * Real.sqrt (Real.sqrt N)) := by
  let R : ℝ := Real.sqrt N
  have hN_sq : N = R ^ 2 := (Real.sq_sqrt hN).symm
  have hcirc : ∀ x : ℝ, R - 3 < x → circHeight N x ≤ Real.sqrt (6 * R) := by
    intro x hx
    rw [circHeight_def]
    have hx2 : (R - 3) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.le
    have hsub : N - x ^ 2 ≤ 6 * R := by
      have hexp : R ^ 2 - (R - 3) ^ 2 = 6 * R - 9 := by ring
      linarith
    exact Real.sqrt_le_sqrt (max_le hsub (mul_nonneg (by norm_num) (Real.sqrt_nonneg N)))
  have h1 := hcirc (2 * (k : ℝ) + u) (by linarith [hu.1])
  have h2 := hcirc (2 * (k : ℝ) + 2 - u) (by linarith [hu.2])
  have hG_le : pairHeightSum k N u ≤ 2 * Real.sqrt (6 * R) := by
    rw [pairHeightSum_def]
    linarith
  have hsqrt6 : Real.sqrt (6 * R) ≤ 3 * Real.sqrt R := by
    have h69 : 6 * R ≤ 9 * R := by linarith [Real.sqrt_nonneg N]
    calc Real.sqrt (6 * R) ≤ Real.sqrt (9 * R) := Real.sqrt_le_sqrt h69
      _ = Real.sqrt (3 ^ 2 * R) := by norm_num
      _ = 3 * Real.sqrt R := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact ⟨⟨pairHeightSum_nonneg k N u, hG_le⟩,
    ⟨pairHeightSum_nonneg k N u, hG_le.trans (by linarith)⟩⟩

end OscillationRangeErratum

end Papers.arxiv_2609_27673
