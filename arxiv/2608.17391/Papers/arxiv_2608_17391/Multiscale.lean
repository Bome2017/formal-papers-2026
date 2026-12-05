module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abd AlRahman R. AlMomani,
"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale
Structure", arXiv:2608.17391 (v1), https://arxiv.org/abs/2608.17391.
Original paper copyright (c) 2026 Abd AlRahman R. AlMomani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_17391.Partition
public import Papers.arxiv_2608_17391.Transition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Homogeneous Unresolved Scales, Finite-Size Raw-Ratio Separation from `e`, and Multiscale Strata

Structural consequences and exact finite-system witnesses for incremental nested entropy scale
partitioning:
1. Any strictly positive constant measure produces a strictly increasing nested entropy profile
   `E_n = log₂ n`, an empty candidate boundary set, and a single unresolved object stratum
   `{Finset.univ}`.
2. An adjacent raw sorted-measure ratio strictly exceeding `e` (`3 / 1 > e` at prefix size `2` in
   `superEulerSubcriticalBenchmark`) need not induce a candidate scale transition because the
   finite-size threshold `criticalRatio 2 > 4` exceeds `3`.
3. A genuinely multiscale three-level measure (`threeScaleBenchmark` on `Fin 11` with values
   `1` eight times, `8` twice, and `20` once) resolves exact candidate boundaries `{8, 10}` and
   three object strata `{i | i < 8}`, `{8, 9}`, `{10}`, where the second boundary occurs across an
   adjacent raw ratio `20 / 8 = 5 / 2 < e` because the heterogeneous lower prefix has effective
   scale `entropyEffectiveScale = 4 < 8 = m_{(10)}`.

## Main declarations

- **Homogeneous positive scale profile and unresolved single stratum**:
  `InformationTheory.nestedEntropy_of_const_pos`,
  `InformationTheory.strictMono_nestedEntropy_of_const_pos`,
  `InformationTheory.candidateSet_const_pos`,
  `InformationTheory.spinePartition_const_pos`.
- **Subcritical super-Euler raw gap (`3 > e` with zero candidate boundaries)**:
  `InformationTheory.superEulerSubcriticalBenchmark`,
  `InformationTheory.superEulerSubcriticalBenchmark_nonneg`,
  `InformationTheory.monotone_superEulerSubcriticalBenchmark`,
  `InformationTheory.exp_one_lt_adjacentRatio_superEulerSubcriticalBenchmark`,
  `InformationTheory.nestedEntropy_two_lt_three_superEulerSubcriticalBenchmark`,
  `InformationTheory.candidateSet_superEulerSubcriticalBenchmark`,
  `InformationTheory.spinePartition_superEulerSubcriticalBenchmark`,
  `InformationTheory.superEulerSubcriticalBenchmark_summary`.
- **Three-stratum heterogeneous multiscale system and sub-Euler boundary (`5 / 2 < e`)**:
  `InformationTheory.threeScaleBenchmark`,
  `InformationTheory.threeScaleBenchmark_nonneg`,
  `InformationTheory.monotone_threeScaleBenchmark`,
  `InformationTheory.nestedEntropy_threeScaleBenchmark_of_le_eight`,
  `InformationTheory.entropyEffectiveSize_eight_threeScaleBenchmark`,
  `InformationTheory.entropyEffectiveScale_eight_threeScaleBenchmark`,
  `InformationTheory.nestedEntropy_nine_threeScaleBenchmark`,
  `InformationTheory.nestedEntropy_ten_threeScaleBenchmark`,
  `InformationTheory.entropyEffectiveSize_ten_threeScaleBenchmark`,
  `InformationTheory.entropyEffectiveScale_ten_threeScaleBenchmark`,
  `InformationTheory.nestedEntropy_nine_lt_ten_threeScaleBenchmark`,
  `InformationTheory.nestedEntropy_eleven_lt_ten_threeScaleBenchmark`,
  `InformationTheory.candidateSet_threeScaleBenchmark`,
  `InformationTheory.card_parts_spinePartition_threeScaleBenchmark`,
  `InformationTheory.parts_spinePartition_threeScaleBenchmark`,
  `InformationTheory.heterogeneous_second_boundary_threeScaleBenchmark`.

## Source correspondence

In `main.tex` (`arXiv:2608.17391v1`):
-  (line 103) and  (line 316), homogeneous measure scale
  with strictly increasing nested entropy profile `E_n = log₂ n` and single unresolved stratum:
  `nestedEntropy_of_const_pos`, `strictMono_nestedEntropy_of_const_pos`,
  `candidateSet_const_pos`, `spinePartition_const_pos`.
-  (line 268), finite-size non-universality of raw adjacent `e` cutoffs in both
  directions (`m_{(n+1)} / m_{(n)} > e` without a transition, and `m_{(n+1)} / m_{(n)} < e` with a
  transition): `superEulerSubcriticalBenchmark`, `superEulerSubcriticalBenchmark_def`,
  `superEulerSubcriticalBenchmark_nonneg`, `monotone_superEulerSubcriticalBenchmark`,
  `exp_one_lt_adjacentRatio_superEulerSubcriticalBenchmark`,
  `nestedEntropy_two_lt_three_superEulerSubcriticalBenchmark`,
  `candidateSet_superEulerSubcriticalBenchmark`, `spinePartition_superEulerSubcriticalBenchmark`,
  `superEulerSubcriticalBenchmark_summary`, `heterogeneous_second_boundary_threeScaleBenchmark`.
-  (lines 316–319),  (line 378), and
   /  (lines 416–434), composition of
  successive local transitions into three strata with `a_b < m_{(b)}` at a later heterogeneous
  boundary: `threeScaleBenchmark`, `threeScaleBenchmark_def`, `threeScaleBenchmark_nonneg`,
  `monotone_threeScaleBenchmark`, `nestedEntropy_threeScaleBenchmark_of_le_eight`,
  `entropyEffectiveSize_eight_threeScaleBenchmark`,
  `entropyEffectiveScale_eight_threeScaleBenchmark`,
  `nestedEntropy_nine_threeScaleBenchmark`, `nestedEntropy_ten_threeScaleBenchmark`,
  `entropyEffectiveSize_ten_threeScaleBenchmark`, `entropyEffectiveScale_ten_threeScaleBenchmark`,
  `nestedEntropy_nine_lt_ten_threeScaleBenchmark`,
  `nestedEntropy_eleven_lt_ten_threeScaleBenchmark`, `candidateSet_threeScaleBenchmark`,
  `card_parts_spinePartition_threeScaleBenchmark`, `parts_spinePartition_threeScaleBenchmark`,
  `heterogeneous_second_boundary_threeScaleBenchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace InformationTheory

/-! ### Homogeneous positive scale profile and unresolved single stratum -/

private lemma prefixSum_of_uniform_prefix {N n : ℕ} {μ : Fin N → ℝ} {c : ℝ}
    (hnN : n ≤ N) (hunif : ∀ j ∈ prefixIndices N n, sortedMeasure μ j = c) :
    prefixSum μ n = n * c := by
  rw [prefixSum_def, Finset.sum_congr rfl fun j hj ↦ hunif j hj, Finset.sum_const,
    card_prefixIndices_of_le hnN, nsmul_eq_mul]

private lemma nestedEntropy_of_uniform_prefix {N n : ℕ} {μ : Fin N → ℝ} {c : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hc : 0 < c) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hunif : ∀ j ∈ prefixIndices N n, sortedMeasure μ j = c) :
    nestedEntropy μ n = Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hS : prefixSum μ n = n * c := prefixSum_of_uniform_prefix hnN hunif
  have hS_pos : 0 < prefixSum μ n := by
    rw [hS]
    positivity
  refine (nestedEntropy_eq_logb_two_iff hμ hn1 hnN hS_pos).mpr fun j hj ↦ ?_
  rw [hunif j hj, hS, mul_div_cancel_left₀ c hn_pos.ne']

/-- For a strictly positive constant measure `c > 0` on `Fin N` and `1 ≤ n ≤ N`, the `n`-th nested
Shannon entropy equals `log₂ n`. -/
theorem nestedEntropy_of_const_pos {N n : ℕ} {c : ℝ} (hc : 0 < c) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    nestedEntropy (fun _ : Fin N ↦ c) n = Real.logb 2 n :=
  nestedEntropy_of_uniform_prefix (fun _ ↦ hc.le) hc hn1 hnN (fun j _ ↦ by rw [sortedMeasure_def])

/-- A strictly positive homogeneous measure `fun _ : Fin N ↦ c` (`c > 0`) produces a strictly
increasing nested entropy profile across all ranks `1, ..., N`. -/
theorem strictMono_nestedEntropy_of_const_pos {N : ℕ} {c : ℝ} (hc : 0 < c) :
    StrictMono (fun k : Fin N ↦ nestedEntropy (fun _ : Fin N ↦ c) (k.val + 1)) := by
  intro k₁ k₂ hk
  dsimp only
  rw [nestedEntropy_of_const_pos hc (by omega) (by omega),
    nestedEntropy_of_const_pos hc (by omega) (by omega)]
  have hlt : ((k₁.val + 1 : ℕ) : ℝ) < ((k₂.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right (Fin.lt_def.mp hk) 1
  simpa using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt

/-- A strictly positive homogeneous measure `fun _ : Fin N ↦ c` (`c > 0`) admits no candidate scale
boundaries. -/
@[simp]
theorem candidateSet_const_pos {N : ℕ} {c : ℝ} (hc : 0 < c) :
    candidateSet (fun _ : Fin N ↦ c) = ∅ := by
  ext i
  simp only [mem_candidateSet, isCandidateBoundary_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hi2, hiN, _, hdrop, _⟩
  have hinc : nestedEntropy (fun _ : Fin N ↦ c) i <
      nestedEntropy (fun _ : Fin N ↦ c) (i + 1) := by
    have hlt := strictMono_nestedEntropy_of_const_pos (N := N) hc
      (show (⟨i - 1, by omega⟩ : Fin N) < ⟨i, hiN⟩ from Fin.mk_lt_mk.mpr (by omega))
    simpa [show i - 1 + 1 = i by omega] using hlt
  linarith

/-- On a nonempty object set `Fin N`, SPINE-C maps any strictly positive constant measure
`fun _ : Fin N ↦ c` (`c > 0`) to the indiscrete single-stratum partition `{Finset.univ}`. -/
theorem spinePartition_const_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) :
    (spinePartition (fun _ : Fin N ↦ c)).parts = {Finset.univ} :=
  spinePartition_of_candidateSet_eq_empty (candidateSet_const_pos hc)

/-! ### Subcritical super-Euler raw gap (`3 / 1 > e` without candidate transition) -/

/-- Three-object ordered positive measure `(1, 1, 3)` on `Fin 3` whose terminal adjacent raw ratio
`3 / 1 = 3` strictly exceeds `e`, yet remains below the finite-size critical ratio
`criticalRatio 2 > 4`. -/
def superEulerSubcriticalBenchmark : Fin 3 → ℝ :=
  fun i ↦ if i.val < 2 then 1 else 3

/-- Definitional unfolding of `superEulerSubcriticalBenchmark`. -/
lemma superEulerSubcriticalBenchmark_def (i : Fin 3) :
    superEulerSubcriticalBenchmark i = if i.val < 2 then 1 else 3 :=
  rfl

/-- Every entry of `superEulerSubcriticalBenchmark` is nonnegative. -/
theorem superEulerSubcriticalBenchmark_nonneg (i : Fin 3) :
    0 ≤ superEulerSubcriticalBenchmark i := by
  rw [superEulerSubcriticalBenchmark_def]
  split_ifs <;> norm_num

/-- `superEulerSubcriticalBenchmark` is monotone on `Fin 3`. -/
theorem monotone_superEulerSubcriticalBenchmark :
    Monotone superEulerSubcriticalBenchmark := by
  intro i j hij
  rw [superEulerSubcriticalBenchmark_def, superEulerSubcriticalBenchmark_def]
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · exfalso
    exact hi (lt_of_le_of_lt hij hj)
  · exact le_rfl

/-- In `superEulerSubcriticalBenchmark`, the adjacent raw sorted-measure ratio between ranks `3`
and `2` equals `3 > Real.exp 1`. -/
theorem exp_one_lt_adjacentRatio_superEulerSubcriticalBenchmark :
    Real.exp 1 <
      sortedMeasure superEulerSubcriticalBenchmark ⟨2, by omega⟩ /
        sortedMeasure superEulerSubcriticalBenchmark ⟨1, by omega⟩ := by
  have hsort := sortedMeasure_eq_self_of_monotone monotone_superEulerSubcriticalBenchmark
  rw [hsort]
  have h2 : superEulerSubcriticalBenchmark ⟨2, by omega⟩ = 3 := by
    simp [superEulerSubcriticalBenchmark_def]
  have h1 : superEulerSubcriticalBenchmark ⟨1, by omega⟩ = 1 := by
    simp [superEulerSubcriticalBenchmark_def]
  rw [h2, h1, div_one]
  linarith [Real.exp_one_lt_d9]

/-- Despite the super-Euler jump `3 / 1 > e`, admitting the third value of
`superEulerSubcriticalBenchmark` strictly increases nested entropy (`E₂ < E₃`) because
`3 < 4 = criticalRatio 4 < criticalRatio 2`. -/
theorem nestedEntropy_two_lt_three_superEulerSubcriticalBenchmark :
    nestedEntropy superEulerSubcriticalBenchmark 2 <
      nestedEntropy superEulerSubcriticalBenchmark 3 := by
  have hsort := sortedMeasure_eq_self_of_monotone monotone_superEulerSubcriticalBenchmark
  have hunif : ∀ j ∈ prefixIndices 3 2,
      sortedMeasure superEulerSubcriticalBenchmark j = 1 := fun j hj ↦ by
    rw [hsort, superEulerSubcriticalBenchmark_def, ite_eq_left (mem_prefixIndices.mp hj)]
  have hS2 : prefixSum superEulerSubcriticalBenchmark 2 = 2 := by
    simpa using prefixSum_of_uniform_prefix (by decide : 2 ≤ 3) hunif
  have hE2 : nestedEntropy superEulerSubcriticalBenchmark 2 = 1 := by
    rw [nestedEntropy_of_uniform_prefix superEulerSubcriticalBenchmark_nonneg zero_lt_one
      (by decide) (by decide) hunif]
    simp
  have hNeff2 : entropyEffectiveSize superEulerSubcriticalBenchmark 2 = 2 := by
    rw [entropyEffectiveSize_def, hE2, Real.rpow_one]
  have haeff2 : entropyEffectiveScale superEulerSubcriticalBenchmark 2 = 1 := by
    rw [entropyEffectiveScale_def, hS2, hNeff2, div_self (by norm_num)]
  have hm2 : sortedMeasure superEulerSubcriticalBenchmark ⟨2, by omega⟩ = 3 := by
    rw [hsort, superEulerSubcriticalBenchmark_def]
    simp
  have hx : 1 < entropyEffectiveSize superEulerSubcriticalBenchmark 2 := by
    rw [hNeff2]
    norm_num
  have hc : 0 < sortedMeasure superEulerSubcriticalBenchmark ⟨2, by omega⟩ := by
    rw [hm2]
    norm_num
  refine (nestedEntropy_succ_gt_iff superEulerSubcriticalBenchmark_nonneg (by decide : 2 < 3)
    hx hc).mpr ?_
  rw [hm2, haeff2, hNeff2, div_one]
  have h4_lt_c2 : 4 < criticalRatio 2 := by
    have h := strictAntiOn_criticalRatio (by norm_num : (2 : ℝ) ∈ Set.Ioi 1)
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 1) (by norm_num : (2 : ℝ) < 4)
    rwa [criticalRatio_four] at h
  linarith

/-- `superEulerSubcriticalBenchmark` has no entropy-supported candidate scale boundaries. -/
@[simp]
theorem candidateSet_superEulerSubcriticalBenchmark :
    candidateSet superEulerSubcriticalBenchmark = ∅ := by
  ext i
  simp only [mem_candidateSet, isCandidateBoundary_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hi2, hi3, _, hdrop, _⟩
  have hi_eq : i = 2 := by omega
  subst hi_eq
  exact not_lt_of_gt nestedEntropy_two_lt_three_superEulerSubcriticalBenchmark hdrop

/-- `superEulerSubcriticalBenchmark` resolves to a single unresolved stratum `{Finset.univ}`. -/
theorem spinePartition_superEulerSubcriticalBenchmark :
    (spinePartition superEulerSubcriticalBenchmark).parts = {Finset.univ} :=
  spinePartition_of_candidateSet_eq_empty candidateSet_superEulerSubcriticalBenchmark

/-- Combined summary for `superEulerSubcriticalBenchmark`: nonnegativity, monotonicity, adjacent
raw ratio `> e`, strictly increasing entropy across the jump, empty candidate set, and single
unresolved SPINE-C stratum. -/
theorem superEulerSubcriticalBenchmark_summary :
    (∀ i, 0 ≤ superEulerSubcriticalBenchmark i) ∧
      Monotone superEulerSubcriticalBenchmark ∧
      Real.exp 1 <
        sortedMeasure superEulerSubcriticalBenchmark ⟨2, by omega⟩ /
          sortedMeasure superEulerSubcriticalBenchmark ⟨1, by omega⟩ ∧
      nestedEntropy superEulerSubcriticalBenchmark 2 <
        nestedEntropy superEulerSubcriticalBenchmark 3 ∧
      candidateSet superEulerSubcriticalBenchmark = ∅ ∧
      (spinePartition superEulerSubcriticalBenchmark).parts = {Finset.univ} :=
  ⟨superEulerSubcriticalBenchmark_nonneg,
    monotone_superEulerSubcriticalBenchmark,
    exp_one_lt_adjacentRatio_superEulerSubcriticalBenchmark,
    nestedEntropy_two_lt_three_superEulerSubcriticalBenchmark,
    candidateSet_superEulerSubcriticalBenchmark,
    spinePartition_superEulerSubcriticalBenchmark⟩

/-! ### Three-stratum heterogeneous multiscale system and sub-Euler boundary (`5 / 2 < e`) -/

/-- Eleven-object three-level ordered positive measure `(1, ..., 1, 8, 8, 20)` on `Fin 11`
consisting of eight entries `1`, two entries `8`, and one entry `20`. -/
def threeScaleBenchmark : Fin 11 → ℝ :=
  fun i ↦ if i.val < 8 then 1 else if i.val < 10 then 8 else 20

/-- Definitional unfolding of `threeScaleBenchmark`. -/
lemma threeScaleBenchmark_def (i : Fin 11) :
    threeScaleBenchmark i = if i.val < 8 then 1 else if i.val < 10 then 8 else 20 :=
  rfl

/-- Every entry of `threeScaleBenchmark` is nonnegative. -/
theorem threeScaleBenchmark_nonneg : ∀ i, 0 ≤ threeScaleBenchmark i := fun i ↦ by
  rw [threeScaleBenchmark_def]
  split_ifs <;> norm_num

/-- `threeScaleBenchmark` is monotone on `Fin 11`. -/
theorem monotone_threeScaleBenchmark : Monotone threeScaleBenchmark := by
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  by_cases hi8 : i.val < 8 <;> by_cases hj8 : j.val < 8 <;>
    by_cases hi10 : i.val < 10 <;> by_cases hj10 : j.val < 10 <;>
    simp only [threeScaleBenchmark_def, hi8, hj8, hi10, hj10, ↓reduceIte]
  all_goals first | (norm_num; done) | omega

private lemma sortedMeasure_threeScaleBenchmark :
    sortedMeasure threeScaleBenchmark = threeScaleBenchmark :=
  sortedMeasure_eq_self_of_monotone monotone_threeScaleBenchmark

private lemma unif_eight_threeScaleBenchmark {n : ℕ} (hn8 : n ≤ 8) :
    ∀ j ∈ prefixIndices 11 n, sortedMeasure threeScaleBenchmark j = 1 := fun j hj ↦ by
  have hj8 : j.val < 8 := lt_of_lt_of_le (mem_prefixIndices.mp hj) hn8
  rw [sortedMeasure_threeScaleBenchmark, threeScaleBenchmark_def, ite_eq_left hj8]

/-- Along the homogeneous initial plateau `1 ≤ n ≤ 8` of `threeScaleBenchmark`, the nested entropy
equals `log₂ n`. -/
theorem nestedEntropy_threeScaleBenchmark_of_le_eight {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    nestedEntropy threeScaleBenchmark n = Real.logb 2 n :=
  nestedEntropy_of_uniform_prefix threeScaleBenchmark_nonneg zero_lt_one hn1 (by omega)
    (unif_eight_threeScaleBenchmark hn8)

private lemma prefixSum_eight_threeScaleBenchmark : prefixSum threeScaleBenchmark 8 = 8 := by
  simpa using prefixSum_of_uniform_prefix (by decide : 8 ≤ 11)
    (unif_eight_threeScaleBenchmark le_rfl)

private lemma nestedEntropy_eight_threeScaleBenchmark :
    nestedEntropy threeScaleBenchmark 8 = 3 := by
  rw [nestedEntropy_threeScaleBenchmark_of_le_eight (by decide) le_rfl]
  have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]

/-- At rank `8`, `threeScaleBenchmark` has entropy-effective size `8`. -/
theorem entropyEffectiveSize_eight_threeScaleBenchmark :
    entropyEffectiveSize threeScaleBenchmark 8 = 8 := by
  rw [entropyEffectiveSize_def, nestedEntropy_eight_threeScaleBenchmark]
  norm_num

/-- At rank `8`, `threeScaleBenchmark` has entropy-effective scale `1`. -/
theorem entropyEffectiveScale_eight_threeScaleBenchmark :
    entropyEffectiveScale threeScaleBenchmark 8 = 1 := by
  rw [entropyEffectiveScale_def, prefixSum_eight_threeScaleBenchmark,
    entropyEffectiveSize_eight_threeScaleBenchmark, div_self (by norm_num)]

private lemma prefixSum_nine_threeScaleBenchmark : prefixSum threeScaleBenchmark 9 = 16 := by
  rw [prefixSum_succ threeScaleBenchmark (by decide : 8 < 11), prefixSum_eight_threeScaleBenchmark,
    sortedMeasure_threeScaleBenchmark, threeScaleBenchmark_def]
  norm_num

/-- At rank `9` (eight `1`s and one `8`, total sum `16`), `threeScaleBenchmark` has exact nested
entropy `5 / 2` bits. -/
theorem nestedEntropy_nine_threeScaleBenchmark :
    nestedEntropy threeScaleBenchmark 9 = 5 / 2 := by
  have hS9_pos : 0 < prefixSum threeScaleBenchmark 9 := by
    rw [prefixSum_nine_threeScaleBenchmark]
    norm_num
  have hq9 : incomingMassFrac threeScaleBenchmark 9 = 2⁻¹ := by
    rw [incomingMassFrac_of_pos (by decide) (by decide) hS9_pos,
      prefixSum_nine_threeScaleBenchmark, sortedMeasure_threeScaleBenchmark,
      threeScaleBenchmark_def]
    norm_num
  rw [nestedEntropy_eq_recurrence threeScaleBenchmark_nonneg (by decide) (by decide) hS9_pos,
    hq9, show 9 - 1 = 8 from rfl, nestedEntropy_eight_threeScaleBenchmark, binEntropyBits_two_inv]
  norm_num

private lemma prefixSum_ten_threeScaleBenchmark : prefixSum threeScaleBenchmark 10 = 24 := by
  rw [prefixSum_succ threeScaleBenchmark (by decide : 9 < 11), prefixSum_nine_threeScaleBenchmark,
    sortedMeasure_threeScaleBenchmark, threeScaleBenchmark_def]
  norm_num

/-- At rank `10` (eight `1`s and two `8`s, total sum `24`), `threeScaleBenchmark` has exact nested
entropy `log₂ 6` bits. -/
theorem nestedEntropy_ten_threeScaleBenchmark :
    nestedEntropy threeScaleBenchmark 10 = Real.logb 2 6 := by
  have hS10_pos : 0 < prefixSum threeScaleBenchmark 10 := by
    rw [prefixSum_ten_threeScaleBenchmark]
    norm_num
  have hq10 : incomingMassFrac threeScaleBenchmark 10 = 1 / 3 := by
    rw [incomingMassFrac_of_pos (by decide) (by decide) hS10_pos,
      prefixSum_ten_threeScaleBenchmark, sortedMeasure_threeScaleBenchmark,
      threeScaleBenchmark_def]
    norm_num
  rw [nestedEntropy_eq_recurrence threeScaleBenchmark_nonneg (by decide) (by decide) hS10_pos,
    hq10, show 10 - 1 = 9 from rfl, nestedEntropy_nine_threeScaleBenchmark,
    binEntropyBits_eq_neg_mul_logb_two]
  have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  rw [hsub, one_div, Real.logb_inv, Real.logb_div (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), h6,
    Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- At rank `10`, `threeScaleBenchmark` has entropy-effective size `6`. -/
theorem entropyEffectiveSize_ten_threeScaleBenchmark :
    entropyEffectiveSize threeScaleBenchmark 10 = 6 := by
  rw [entropyEffectiveSize_def, nestedEntropy_ten_threeScaleBenchmark,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- At rank `10`, `threeScaleBenchmark` has entropy-effective scale `4` (`< 8 = m_{(10)}`). -/
theorem entropyEffectiveScale_ten_threeScaleBenchmark :
    entropyEffectiveScale threeScaleBenchmark 10 = 4 := by
  rw [entropyEffectiveScale_def, prefixSum_ten_threeScaleBenchmark,
    entropyEffectiveSize_ten_threeScaleBenchmark]
  norm_num

/-- Admitting the second `8` at rank `10` in `threeScaleBenchmark` strictly increases nested
entropy (`5 / 2 < log₂ 6`, since `2 ^ 5 = 32 < 36 = 6 ^ 2`). -/
theorem nestedEntropy_nine_lt_ten_threeScaleBenchmark :
    nestedEntropy threeScaleBenchmark 9 < nestedEntropy threeScaleBenchmark 10 := by
  rw [nestedEntropy_nine_threeScaleBenchmark, nestedEntropy_ten_threeScaleBenchmark,
    Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)]
  have hpos : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith

/-- Admitting `20` at rank `11` in `threeScaleBenchmark` strictly decreases nested entropy
(`E₁₁ < E₁₀`), because `20 / 4 = 5 > 4 = criticalRatio 4 > criticalRatio 6`. -/
theorem nestedEntropy_eleven_lt_ten_threeScaleBenchmark :
    nestedEntropy threeScaleBenchmark 11 < nestedEntropy threeScaleBenchmark 10 := by
  have hx : 1 < entropyEffectiveSize threeScaleBenchmark 10 := by
    rw [entropyEffectiveSize_ten_threeScaleBenchmark]
    norm_num
  have hm10 : sortedMeasure threeScaleBenchmark ⟨10, by omega⟩ = 20 := by
    rw [sortedMeasure_threeScaleBenchmark, threeScaleBenchmark_def]
    norm_num
  have hc : 0 < sortedMeasure threeScaleBenchmark ⟨10, by omega⟩ := by
    rw [hm10]
    norm_num
  refine (nestedEntropy_succ_lt_iff threeScaleBenchmark_nonneg (by decide : 10 < 11) hx hc).mpr ?_
  rw [hm10, entropyEffectiveScale_ten_threeScaleBenchmark,
    entropyEffectiveSize_ten_threeScaleBenchmark]
  have hc6_lt_4 : criticalRatio 6 < 4 := by
    have h := strictAntiOn_criticalRatio (by norm_num : (4 : ℝ) ∈ Set.Ioi 1)
      (by norm_num : (6 : ℝ) ∈ Set.Ioi 1) (by norm_num : (4 : ℝ) < 6)
    rwa [criticalRatio_four] at h
  linarith

/-- The exact SPINE-C candidate boundary set of `threeScaleBenchmark` is `{8, 10}`. -/
theorem candidateSet_threeScaleBenchmark :
    candidateSet threeScaleBenchmark = {8, 10} := by
  ext i
  simp only [mem_candidateSet, isCandidateBoundary_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hi2, hi11, _, _, hgap⟩
    rw [sortedMeasure_threeScaleBenchmark] at hgap
    rcases (by omega : i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10) with hlt8 | rfl | rfl | rfl
    · have h1 : threeScaleBenchmark ⟨i - 1, by omega⟩ = 1 := by
        rw [threeScaleBenchmark_def, ite_eq_left (by dsimp; omega)]
      have h2 : threeScaleBenchmark ⟨i, by omega⟩ = 1 := by
        rw [threeScaleBenchmark_def, ite_eq_left hlt8]
      linarith
    · exact Or.inl rfl
    · norm_num [threeScaleBenchmark_def] at hgap
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨by decide, by decide, ?_, ?_, ?_⟩
      · rw [show 8 - 1 = 7 from rfl,
          nestedEntropy_threeScaleBenchmark_of_le_eight (by decide) (by decide),
          nestedEntropy_threeScaleBenchmark_of_le_eight (by decide) le_rfl]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      · rw [nestedEntropy_nine_threeScaleBenchmark, nestedEntropy_eight_threeScaleBenchmark]
        norm_num
      · rw [sortedMeasure_threeScaleBenchmark]
        norm_num [threeScaleBenchmark_def]
    · refine ⟨by decide, by decide, nestedEntropy_nine_lt_ten_threeScaleBenchmark.le,
        nestedEntropy_eleven_lt_ten_threeScaleBenchmark, ?_⟩
      rw [sortedMeasure_threeScaleBenchmark]
      norm_num [threeScaleBenchmark_def]

/-- SPINE-C partitions `threeScaleBenchmark` into exactly `3` scale strata. -/
theorem card_parts_spinePartition_threeScaleBenchmark :
    (spinePartition threeScaleBenchmark).parts.card = 3 := by
  rw [card_parts_spinePartition, candidateSet_threeScaleBenchmark]
  decide

private lemma boundaryEndpoints_eight_ten :
    boundaryEndpoint 11 ({8, 10} : Finset ℕ) 0 = 0 ∧
      boundaryEndpoint 11 ({8, 10} : Finset ℕ) 1 = 8 ∧
      boundaryEndpoint 11 ({8, 10} : Finset ℕ) 2 = 10 ∧
      boundaryEndpoint 11 ({8, 10} : Finset ℕ) 3 = 11 := by
  have hcard : ({8, 10} : Finset ℕ).card = 2 := by decide
  have hlen : (({8, 10} : Finset ℕ).sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort, hcard]
  have h0_lt : 0 < (({8, 10} : Finset ℕ).sort (· ≤ ·)).length := by omega
  have h1_lt : 1 < (({8, 10} : Finset ℕ).sort (· ≤ ·)).length := by omega
  have h0_mem : (({8, 10} : Finset ℕ).sort (· ≤ ·))[0]'h0_lt ∈ ({8, 10} : Finset ℕ) :=
    (({8, 10} : Finset ℕ).mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt)
  have h1_mem : (({8, 10} : Finset ℕ).sort (· ≤ ·))[1]'h1_lt ∈ ({8, 10} : Finset ℕ) :=
    (({8, 10} : Finset ℕ).mem_sort (· ≤ ·)).mp (List.getElem_mem h1_lt)
  have h01_lt : (({8, 10} : Finset ℕ).sort (· ≤ ·))[0]'h0_lt <
      (({8, 10} : Finset ℕ).sort (· ≤ ·))[1]'h1_lt :=
    List.pairwise_iff_getElem.mp ({8, 10} : Finset ℕ).sortedLT_sort.pairwise 0 1
      h0_lt h1_lt (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  have h0_eq : (({8, 10} : Finset ℕ).sort (· ≤ ·))[0]'h0_lt = 8 := by omega
  have h1_eq : (({8, 10} : Finset ℕ).sort (· ≤ ·))[1]'h1_lt = 10 := by omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [boundaryEndpoint_def, ite_eq_right (by decide), dite_eq_left h0_lt]
    exact h0_eq
  · rw [boundaryEndpoint_def, ite_eq_right (by decide), dite_eq_left h1_lt]
    exact h1_eq
  · simpa [hcard] using boundaryEndpoint_card_add_one 11 ({8, 10} : Finset ℕ)

/-- Explicit decomposition of `(spinePartition threeScaleBenchmark).parts` into the three strata
`{i | i.val < 8}`, `{8, 9}`, and `{10}` in `Fin 11`. -/
theorem parts_spinePartition_threeScaleBenchmark :
    (spinePartition threeScaleBenchmark).parts =
      {Finset.univ.filter (fun i : Fin 11 ↦ i.val < 8),
        {⟨8, by omega⟩, ⟨9, by omega⟩},
        {⟨10, by omega⟩}} := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := boundaryEndpoints_eight_ten
  have hsort_refl : Tuple.sort threeScaleBenchmark = Equiv.refl (Fin 11) :=
    Tuple.sort_eq_refl_iff_monotone.mpr monotone_threeScaleBenchmark
  have hcard : (candidateSet threeScaleBenchmark).card = 2 := by
    rw [candidateSet_threeScaleBenchmark]
    decide
  have hstratum : ∀ (k : Fin ((candidateSet threeScaleBenchmark).card + 1)),
      objectStratum threeScaleBenchmark (candidateSet threeScaleBenchmark) k =
        Finset.univ.filter (fun i : Fin 11 ↦
          boundaryEndpoint 11 ({8, 10} : Finset ℕ) k.val ≤ i.val ∧
            i.val < boundaryEndpoint 11 ({8, 10} : Finset ℕ) (k.val + 1)) := by
    intro k
    ext i
    rw [objectStratum_def, Finset.mem_map_equiv, hsort_refl, Equiv.refl_symm, Equiv.refl_apply,
      mem_rankStratum]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, candidateSet_threeScaleBenchmark]
  ext S
  rw [spinePartition_def, mem_parts_objectFinpartition]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    rw [hstratum k]
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with hk0 | hk1 | hk2
    · left
      ext i
      simp [hk0, hb0, hb1]
    · right
      left
      ext i
      simp only [hk1, hb1, hb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    · right
      right
      ext i
      simp only [hk2, hb2, hb3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hstratum]
      ext i
      simp [hb0, hb1]
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hstratum]
      ext i
      simp only [hb1, hb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    · refine ⟨⟨2, by omega⟩, ?_⟩
      rw [hstratum]
      ext i
      simp only [hb2, hb3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega

/-- At the later multiscale candidate boundary `b = 10` of `threeScaleBenchmark`, the
entropy-effective scale strictly lags behind the terminal lower-prefix value (`4 < 8`) and the
transition occurs across an adjacent raw sorted-measure ratio strictly smaller than `e`
(`20 / 8 = 5 / 2 < e`). -/
theorem heterogeneous_second_boundary_threeScaleBenchmark :
    10 ∈ candidateSet threeScaleBenchmark ∧
      entropyEffectiveScale threeScaleBenchmark 10 <
        sortedMeasure threeScaleBenchmark ⟨9, by omega⟩ ∧
      sortedMeasure threeScaleBenchmark ⟨10, by omega⟩ /
        sortedMeasure threeScaleBenchmark ⟨9, by omega⟩ < Real.exp 1 := by
  refine ⟨by rw [candidateSet_threeScaleBenchmark]; simp, ?_, ?_⟩
  · rw [entropyEffectiveScale_ten_threeScaleBenchmark, sortedMeasure_threeScaleBenchmark,
      threeScaleBenchmark_def]
    norm_num
  · rw [sortedMeasure_threeScaleBenchmark, threeScaleBenchmark_def, threeScaleBenchmark_def]
    norm_num
    linarith [Real.exp_one_gt_d9]

end InformationTheory

end
