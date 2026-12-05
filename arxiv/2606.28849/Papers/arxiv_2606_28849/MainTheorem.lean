module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Csaba Sándor and Quan-Hui Yang,
"On the Monotonicity of Higher-Fold Representation Functions", arXiv:2606.28849,
https://arxiv.org/abs/2606.28849 (2026-06-27).
Original paper copyright © 2026 Csaba Sándor, Quan-Hui Yang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2606_28849.ThreeFoldBounds
public import Papers.arxiv_2606_28849.SparseComplement

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Fold Convolution Lift, Two-Sided Difference Bounds, and Main Theorems

This module completes the formalization of Sándor and Yang (`arXiv:2606.28849`, Sections 1 and 4),
lifting the linear three-fold bounds for `baseFourSet` to polynomial-order bounds
`c_h n^(h - 2) ≤ R_{B,h}(n + 1) - R_{B,h}(n) ≤ C_h n^(h - 2)` and strict monotonicity for every
`h ≥ 3`, together with the full-`ℕ` scale comparison and Introduction corollaries:

1. **Convolution lift and positivity propagation**:
   `repB_add`, `diffB_add`, `diffB_pos_of_lt`, and `diffB_three_eq_alphaSeq`.
2. **Elementary binomial upper bounds**:
   `sum_repB_le_choose` and `repB_succ_le_choose`.
3. **Two-sided polynomial bounds and strict monotonicity for `baseFourSet`**:
   `diffB_pos`, `strictMono_orderedRep_baseFourSet`,
   `exists_bounds_orderedRep_diff_baseFourSet_three`,
   `exists_bounds_orderedRep_diff_baseFourSet_ge_four`, and the main theorem
   `exists_bounds_orderedRep_diff_baseFourSet`.
4. **Full-`ℕ` scale comparison and Introduction theorems**:
   `orderedRep_univ_diff_asymp` (matching `n^(h - 2)` scale on `Set.univ`), `shallit_theoremC`,
   `not_dombi_conjectureD`, the two-fold drop results `orderedRep_baseFourSet_two_drop`,
   `orderedRep_baseFourSet_two_drop_at_two`, `not_eventually_mono_orderedRep_baseFourSet_two`,
   and comparison theorems `baseFourSet_separates_two_from_three` and
   `baseFourSet_and_powTwoSparseCompl_comparison` (incorporating
   `Set.strictMono_eventually_orderedRep_two_of_cofinite` and `powTwoSparseCompl`).
5. **Concrete intended-domain witnesses**:
   `orderedRep_baseFourSet_three_step_witness` and `orderedRep_baseFourSet_four_step_witness`.

## Main declarations

- `Papers.arxiv_2606_28849.repB_add`,
  `Papers.arxiv_2606_28849.diffB_add`,
  `Papers.arxiv_2606_28849.diffB_pos_of_lt`,
  `Papers.arxiv_2606_28849.diffB_three_eq_alphaSeq`:
  convolution identity, forward-difference convolution identity, positivity propagation, and
  three-fold difference identification.
- `Papers.arxiv_2606_28849.sum_repB_le_choose`,
  `Papers.arxiv_2606_28849.repB_succ_le_choose`:
  elementary binomial upper bounds on `repB` partial sums and single terms.
- `Papers.arxiv_2606_28849.diffB_pos`,
  `Papers.arxiv_2606_28849.strictMono_orderedRep_baseFourSet`,
  `Papers.arxiv_2606_28849.exists_bounds_orderedRep_diff_baseFourSet_three`,
  `Papers.arxiv_2606_28849.exists_bounds_orderedRep_diff_baseFourSet_ge_four`,
  `Papers.arxiv_2606_28849.exists_bounds_orderedRep_diff_baseFourSet`:
  strict monotonicity and two-sided polynomial-order bounds `Θ_h(n^(h - 2))` for `h ≥ 3`.
- `Papers.arxiv_2606_28849.orderedRep_univ_diff_asymp`,
  `Papers.arxiv_2606_28849.shallit_theoremC`,
  `Papers.arxiv_2606_28849.not_dombi_conjectureD`,
  `Papers.arxiv_2606_28849.orderedRep_baseFourSet_two_drop`,
  `Papers.arxiv_2606_28849.orderedRep_baseFourSet_two_drop_at_two`,
  `Papers.arxiv_2606_28849.not_eventually_mono_orderedRep_baseFourSet_two`,
  `Papers.arxiv_2606_28849.baseFourSet_separates_two_from_three`,
  `Papers.arxiv_2606_28849.baseFourSet_and_powTwoSparseCompl_comparison`:
  full-`ℕ` scale benchmark, Shallit's counterexample to Dombi's conjecture, two-fold failure of
  eventual monotonicity on `baseFourSet`, and synthesis with cofinite and density-`1` results.
- `Papers.arxiv_2606_28849.orderedRep_baseFourSet_three_step_witness`,
  `Papers.arxiv_2606_28849.orderedRep_baseFourSet_four_step_witness`:
  concrete step-increase witnesses at `h = 3` and `h = 4`.

## Source correspondence

Corresponds to Sections 1 and 4 of
`CsabaYang-FinalVersion.tex` (`arXiv:2606.28849`):

- `\label{lem:convolution}`: `repB_add`
- `\label{eq:diff-convolution}`: `diffB_add`
- Section 4 remark (line 458): `diffB_pos_of_lt`, `diffB_three_eq_alphaSeq`
- `\label{lem:upper-elementary}`: `sum_repB_le_choose`, `repB_succ_le_choose`
- `\label{thm:main}` (proof in Section 4, lines 475–540):
  `diffB_pos`, `strictMono_orderedRep_baseFourSet`,
  `exists_bounds_orderedRep_diff_baseFourSet_three`,
  `exists_bounds_orderedRep_diff_baseFourSet_ge_four`,
  `exists_bounds_orderedRep_diff_baseFourSet`
- Section 1 Remark (lines 139–150): `orderedRep_univ_diff_asymp`
- `Theorem C` (`theoremC`) and `Dombi's Conjecture` (`conjectureD`), lines 106–123:
  `shallit_theoremC`, `not_dombi_conjectureD`
- `Theorem A` (`theoremA`) illustration on `baseFourSet` vs cofinite sets:
  `orderedRep_baseFourSet_two_drop`, `orderedRep_baseFourSet_two_drop_at_two`,
  `not_eventually_mono_orderedRep_baseFourSet_two`, `baseFourSet_separates_two_from_three`
- Section 1 synthesis (`thm:main` and `thm:main2`):
  `baseFourSet_and_powTwoSparseCompl_comparison`
-/

@[expose] public section

namespace Papers.arxiv_2606_28849

/-! ### 1. Convolution lift and positivity propagation -/

section Convolution

/-- Convolution identity for `repB`: for `1 ≤ p`, `1 ≤ q`, and `n : ℕ`,
`repB (p + q) n = ∑ u ∈ Finset.range (n + 1), repB p (n - u) * repB q u`. -/
theorem repB_add {p q : ℕ} :
    1 ≤ p → 1 ≤ q → ∀ n : ℕ,
      repB (p + q) n = ∑ u ∈ Finset.range (n + 1), repB p (n - u) * repB q u := by
  intro _ _ n
  rw [repB_natCast, Set.orderedRep_add baseFourSet p q n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  have hsub : (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) := by omega
  rw [Nat.cast_mul, hsub, repB_natCast, repB_natCast]

/-- First forward-difference convolution identity for `repB`: for `1 ≤ p`, `1 ≤ q`, and `n : ℕ`,
`diffB (p + q) n =
  ∑ u ∈ Finset.range (n + 1), diffB p (n - u) * repB q u + repB p 0 * repB q (n + 1)`. -/
theorem diffB_add {p q : ℕ} :
    1 ≤ p → 1 ≤ q → ∀ n : ℕ,
      diffB (p + q) n =
        ∑ u ∈ Finset.range (n + 1), diffB p (n - u) * repB q u + repB p 0 * repB q (n + 1) := by
  intro _ _ n
  rw [diffB_natCast, Set.orderedRep_add_succ_sub baseFourSet p q n,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from rfl,
    repB_natCast p 0, repB_natCast q (n + 1)]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  have hsub : (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) := by omega
  rw [hsub, diffB_natCast, repB_natCast, show (n - u) + 1 = n + 1 - u by omega]

/-- If `diffB p n > 0` for all `n : ℕ` (with `1 ≤ p`), then `diffB p' n > 0` for all `n : ℕ`
and every `p' > p`. -/
theorem diffB_pos_of_lt {p p' : ℕ} (hp : 1 ≤ p) (hpp' : p < p')
    (hpos : ∀ n : ℕ, 0 < diffB p n) (n : ℕ) : 0 < diffB p' n := by
  let q : ℕ := p' - p
  have hq : 1 ≤ q := by omega
  have hp' : p' = p + q := by omega
  rw [hp', diffB_add hp hq n]
  have hterm_nonneg :
      ∀ u ∈ Finset.range (n + 1), 0 ≤ diffB p ((n : ℤ) - u) * repB q u := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hsub : (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) := by omega
    rw [hsub]
    exact mul_nonneg (hpos (n - u)).le (repB_nonneg q (u : ℤ))
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have h0_pos : 0 < diffB p ((n : ℤ) - (0 : ℕ)) * repB q (0 : ℕ) := by
    rw [Nat.cast_zero, sub_zero, repB_zero_right, mul_one]
    exact hpos n
  have hsum_pos : 0 < ∑ u ∈ Finset.range (n + 1), diffB p ((n : ℤ) - u) * repB q u :=
    lt_of_lt_of_le h0_pos (Finset.single_le_sum hterm_nonneg h0_mem)
  have htail_nonneg : 0 ≤ repB p 0 * repB q ((n : ℤ) + 1) :=
    mul_nonneg (repB_nonneg p 0) (repB_nonneg q ((n : ℤ) + 1))
  linarith

/-- Identification `diffB 3 n = alphaSeq n` for all `n : ℤ`. -/
theorem diffB_three_eq_alphaSeq (n : ℤ) : diffB 3 n = alphaSeq n :=
  (alphaSeq_eq_diffB n).symm

end Convolution

/-! ### 2. Elementary binomial upper bounds -/

section UpperElementary

/-- Elementary partial-sum binomial upper bound: for `1 ≤ h` and `N : ℕ`,
`∑ u ∈ Finset.range (N + 1), repB h u ≤ ((N + h).choose h : ℤ)`. -/
theorem sum_repB_le_choose {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    ∑ u ∈ Finset.range (N + 1), repB h u ≤ ((N + h).choose h : ℤ) := by
  have hcast : ∑ u ∈ Finset.range (N + 1), repB h u =
      ((∑ u ∈ Finset.range (N + 1), Set.orderedRep baseFourSet h u : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [repB_natCast]
  rw [hcast]
  exact_mod_cast Set.sum_orderedRep_le_choose baseFourSet hh N

/-- Elementary single-term binomial upper bound: for `1 ≤ h` and `N : ℕ`,
`repB h (N + 1) ≤ ((N + h).choose (h - 1) : ℤ)`. -/
theorem repB_succ_le_choose {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    repB h (N + 1) ≤ ((N + h).choose (h - 1) : ℤ) := by
  rw [show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) from rfl, repB_natCast]
  exact_mod_cast Set.orderedRep_succ_le_choose baseFourSet hh N

end UpperElementary

/-! ### 3. Two-sided polynomial bounds and strict monotonicity -/

section MainBounds

/-- Strict positivity `0 < diffB h n` for all `h ≥ 3` and `n : ℕ`. -/
theorem diffB_pos {h : ℕ} (hh : 3 ≤ h) (n : ℕ) : 0 < diffB h n := by
  rcases eq_or_lt_of_le hh with rfl | hgt
  · rw [diffB_three_eq_alphaSeq]
    exact alphaSeq_pos n
  · refine diffB_pos_of_lt (p := 3) (by decide) hgt (fun m ↦ ?_) n
    rw [diffB_three_eq_alphaSeq]
    exact alphaSeq_pos m

/-- For every `h ≥ 3`, `Set.orderedRep baseFourSet h` is strictly increasing on `ℕ`. -/
theorem strictMono_orderedRep_baseFourSet {h : ℕ} (hh : 3 ≤ h) :
    StrictMono (Set.orderedRep baseFourSet h) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos := diffB_pos hh n
  rw [diffB_natCast] at hpos
  omega

/-- Explicit two-sided linear difference bounds for `baseFourSet` at `h = 3`. -/
theorem exists_bounds_orderedRep_diff_baseFourSet_three :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ≤
          (Set.orderedRep baseFourSet 3 (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet 3 n : ℝ) ∧
        (Set.orderedRep baseFourSet 3 (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet 3 n : ℝ) ≤
          C * (n : ℝ) := by
  let s : Finset ℕ := Finset.Ico 1 78
  have hs : s.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩⟩
  let m : ℝ := s.inf' hs fun n ↦ (alphaSeq n : ℝ) / (n : ℝ)
  let c : ℝ := min (1 / 5) m
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff hs]
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hapos : (0 : ℝ) < (alphaSeq n : ℝ) := by exact_mod_cast alphaSeq_pos n
    exact div_pos hapos hnpos
  have hc_pos : 0 < c := lt_min (by norm_num) hm_pos
  refine ⟨c, 5, hc_pos, by norm_num, fun n hn ↦ ?_⟩
  have hdiff_eq :
      (Set.orderedRep baseFourSet 3 (n + 1) : ℝ) - (Set.orderedRep baseFourSet 3 n : ℝ) =
        (alphaSeq n : ℝ) := by
    have h := diffB_three_eq_alphaSeq n
    rw [diffB_natCast] at h
    exact_mod_cast h
  rw [hdiff_eq]
  constructor
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rcases lt_or_ge n 78 with hlt | hge
    · have hn_mem : n ∈ s := Finset.mem_Ico.mpr ⟨hn, hlt⟩
      have hcle : c ≤ (alphaSeq n : ℝ) / (n : ℝ) :=
        (min_le_right _ _).trans (Finset.inf'_le _ hn_mem)
      exact (le_div_iff₀ hnpos).mp hcle
    · have hge_alpha := alphaSeq_ge_div_five_add_four n hge
      have hcle : c ≤ 1 / 5 := min_le_left _ _
      have hmul : c * (n : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcle hnpos.le
      linarith
  · have hup : (alphaSeq n : ℝ) ≤ 3 * (n : ℝ) + 2 := by
      exact_mod_cast alphaSeq_le_three_mul_add_two n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

private lemma diffB_three_add_ge_conv {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u ≤ diffB (3 + k) n := by
  rw [diffB_add (by decide : 1 ≤ 3) hk n]
  have hsum :
      ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u =
        ∑ u ∈ Finset.range (n + 1), diffB 3 ((n : ℤ) - u) * repB k u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hsub : (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) := by omega
    rw [hsub, diffB_three_eq_alphaSeq]
  rw [hsum]
  have htail : 0 ≤ repB 3 0 * repB k ((n : ℤ) + 1) :=
    mul_nonneg (repB_nonneg 3 0) (repB_nonneg k ((n : ℤ) + 1))
  linarith

private lemma diffB_ge_four_lower_tail {h : ℕ} (hh : 4 ≤ h) {n : ℕ}
    (hn : max 156 (4 * (h - 3)) ≤ n) :
    (1 / 10 : ℝ) * (1 / (24 * ((h - 3 : ℕ) : ℝ))) ^ (h - 3) * (n : ℝ) ^ (h - 2) ≤
      (diffB h n : ℝ) := by
  set k : ℕ := h - 3
  have hk : 1 ≤ k := by omega
  have hh_eq : 3 + k = h := by omega
  have hh2_eq : k + 1 = h - 2 := by omega
  have hn156 : 156 ≤ n := (le_max_left 156 (4 * k)).trans hn
  have hn4k : 4 * k ≤ n := (le_max_right 156 (4 * k)).trans hn
  set M : ℕ := n / (2 * k)
  have h2k_pos : 0 < 2 * k := by omega
  have hM_ge2 : 2 ≤ M := (Nat.le_div_iff_mul_le h2k_pos).mpr (by omega)
  have hM_ge1 : 1 ≤ M := by omega
  have hn_lt : n < M * (2 * k) + 2 * k := Nat.lt_div_mul_add h2k_pos
  have hn_le_4kM : n ≤ 4 * k * M := by nlinarith
  have hkM_le : k * M ≤ n / 2 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
    have hdiv : 2 * k * M ≤ n := Nat.mul_div_le n (2 * k)
    linarith
  have hcount : M ≤ 6 * baseFourSet.natCount M := le_six_mul_baseFourSet_natCount hM_ge1
  have hn_le_24 : n ≤ (24 * k) * baseFourSet.natCount M := by
    calc n ≤ 4 * k * M := hn_le_4kM
      _ ≤ 4 * k * (6 * baseFourSet.natCount M) := Nat.mul_le_mul_left (4 * k) hcount
      _ = (24 * k) * baseFourSet.natCount M := by ring
  have hpow_nat : n ^ (k + 1) ≤ (24 * k) ^ k * (n * baseFourSet.natCount M ^ k) := by
    have hpk : n ^ k ≤ (24 * k) ^ k * baseFourSet.natCount M ^ k := by
      calc n ^ k ≤ ((24 * k) * baseFourSet.natCount M) ^ k := Nat.pow_le_pow_left hn_le_24 k
        _ = (24 * k) ^ k * baseFourSet.natCount M ^ k := Nat.mul_pow _ _ _
    calc n ^ (k + 1) = n * n ^ k := by rw [pow_succ']
      _ ≤ n * ((24 * k) ^ k * baseFourSet.natCount M ^ k) := Nat.mul_le_mul_left n hpk
      _ = (24 * k) ^ k * (n * baseFourSet.natCount M ^ k) := by ring
  have hsum_nat : baseFourSet.natCount M ^ k ≤
      ∑ u ∈ Finset.range (n / 2 + 1), Set.orderedRep baseFourSet k u :=
    Set.pow_natCount_le_sum_orderedRep baseFourSet hk hkM_le
  have hsum_int : ((baseFourSet.natCount M : ℤ) ^ k) ≤
      ∑ u ∈ Finset.range (n / 2 + 1), repB k u := by
    have hcast :
        ((∑ u ∈ Finset.range (n / 2 + 1), Set.orderedRep baseFourSet k u : ℕ) : ℤ) =
          ∑ u ∈ Finset.range (n / 2 + 1), repB k u := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [repB_natCast]
    rw [← hcast]
    exact_mod_cast hsum_nat
  have hhalf_conv :
      (n : ℤ) * ∑ u ∈ Finset.range (n / 2 + 1), repB k u ≤
        10 * ∑ u ∈ Finset.range (n / 2 + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hnu_ge : 78 ≤ n - u := by omega
    have hn_le_2nu : n ≤ 2 * (n - u) := by omega
    have halpha := alphaSeq_ge_div_five_add_four_int (n - u) hnu_ge
    have hn_le_10alpha : (n : ℤ) ≤ 10 * alphaSeq ((n - u : ℕ) : ℤ) := by
      have h2 : (n : ℤ) ≤ 2 * ((n - u : ℕ) : ℤ) := by exact_mod_cast hn_le_2nu
      linarith
    have hrep_nn : 0 ≤ repB k u := repB_nonneg k (u : ℤ)
    calc (n : ℤ) * repB k u
        ≤ (10 * alphaSeq ((n - u : ℕ) : ℤ)) * repB k u :=
            mul_le_mul_of_nonneg_right hn_le_10alpha hrep_nn
      _ = 10 * (alphaSeq ((n - u : ℕ) : ℤ) * repB k u) := by ring
  have hsub_conv :
      ∑ u ∈ Finset.range (n / 2 + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u ≤
        ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
    intro u _ _
    exact mul_nonneg (alphaSeq_pos (n - u)).le (repB_nonneg k (u : ℤ))
  have hconv_le :
      ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u ≤ diffB h n := by
    simpa [hh_eq] using diffB_three_add_ge_conv hk n
  have hint : (n : ℤ) ^ (h - 2) ≤ 10 * (24 * (k : ℤ)) ^ k * diffB h n := by
    have hpow_int :
        (n : ℤ) ^ (k + 1) ≤ (24 * (k : ℤ)) ^ k * ((n : ℤ) * (baseFourSet.natCount M : ℤ) ^ k) := by
      exact_mod_cast hpow_nat
    have h24_nn : (0 : ℤ) ≤ (24 * (k : ℤ)) ^ k := by positivity
    have h1 : (n : ℤ) * (baseFourSet.natCount M : ℤ) ^ k ≤
        (n : ℤ) * ∑ u ∈ Finset.range (n / 2 + 1), repB k u :=
      mul_le_mul_of_nonneg_left hsum_int (Int.natCast_nonneg n)
    have h2 : (n : ℤ) * ∑ u ∈ Finset.range (n / 2 + 1), repB k u ≤ 10 * diffB h n := by
      linarith
    rw [← hh2_eq]
    calc (n : ℤ) ^ (k + 1)
        ≤ (24 * (k : ℤ)) ^ k * ((n : ℤ) * (baseFourSet.natCount M : ℤ) ^ k) := hpow_int
      _ ≤ (24 * (k : ℤ)) ^ k * (10 * diffB h n) := mul_le_mul_of_nonneg_left (h1.trans h2) h24_nn
      _ = 10 * (24 * (k : ℤ)) ^ k * diffB h n := by ring
  have hreal : (n : ℝ) ^ (h - 2) ≤ 10 * (24 * (k : ℝ)) ^ k * (diffB h n : ℝ) := by
    exact_mod_cast hint
  have hdenom_pos : (0 : ℝ) < 10 * (24 * (k : ℝ)) ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  calc (1 / 10 : ℝ) * (1 / (24 * (k : ℝ))) ^ k * (n : ℝ) ^ (h - 2)
      = (n : ℝ) ^ (h - 2) / (10 * (24 * (k : ℝ)) ^ k) := by
          simp only [one_div, inv_pow]
          ring
    _ ≤ (diffB h n : ℝ) := (div_le_iff₀ hdenom_pos).mpr (by linarith)

private lemma diffB_ge_four_upper {h : ℕ} (hh : 4 ≤ h) {n : ℕ} (hn : 1 ≤ n) :
    (diffB h n : ℝ) ≤
      (5 * ((h : ℝ) - 2) ^ (h - 3) / (Nat.factorial (h - 3) : ℝ) +
          ((h : ℝ) - 2) ^ (h - 4) / (Nat.factorial (h - 4) : ℝ)) *
        (n : ℝ) ^ (h - 2) := by
  set k : ℕ := h - 3
  have hk : 1 ≤ k := by omega
  have hh_eq : 3 + k = h := by omega
  have hh2_eq : k + 1 = h - 2 := by omega
  have hh4_eq : k - 1 = h - 4 := by omega
  have hconv : diffB h n =
      ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u +
        repB 3 0 * repB k ((n : ℤ) + 1) := by
    have hadd := diffB_add (by decide : 1 ≤ 3) hk n
    rw [hh_eq] at hadd
    rw [hadd]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hsub : (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) := by omega
    rw [hsub, diffB_three_eq_alphaSeq]
  have hsum_le :
      ∑ u ∈ Finset.range (n + 1), alphaSeq ((n - u : ℕ) : ℤ) * repB k u ≤
        (3 * (n : ℤ) + 2) * ∑ u ∈ Finset.range (n + 1), repB k u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have ha : alphaSeq ((n - u : ℕ) : ℤ) ≤ 3 * (n : ℤ) + 2 := by
      have ha' := alphaSeq_le_three_mul_add_two (n - u)
      have hle : ((n - u : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.sub_le n u
      linarith
    exact mul_le_mul_of_nonneg_right ha (repB_nonneg k (u : ℤ))
  have hbinom_int :
      diffB h n ≤
        (3 * (n : ℤ) + 2) * ((n + k).choose k : ℤ) + ((n + k).choose (k - 1) : ℤ) := by
    have h3n2_nn : (0 : ℤ) ≤ 3 * (n : ℤ) + 2 := by positivity
    have hsum_ch := sum_repB_le_choose hk n
    have hsucc_ch := repB_succ_le_choose hk n
    have hrep30 : repB 3 0 = 1 := repB_zero_right 3
    calc diffB h n
        ≤ (3 * (n : ℤ) + 2) * ∑ u ∈ Finset.range (n + 1), repB k u + repB k ((n : ℤ) + 1) := by
            rw [hconv, hrep30, one_mul]
            exact add_le_add hsum_le le_rfl
      _ ≤ (3 * (n : ℤ) + 2) * ((n + k).choose k : ℤ) + ((n + k).choose (k - 1) : ℤ) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_ch h3n2_nn) hsucc_ch
  have hbinom_real :
      (diffB h n : ℝ) ≤
        (3 * (n : ℝ) + 2) * ((n + k).choose k : ℝ) + ((n + k).choose (k - 1) : ℝ) := by
    exact_mod_cast hbinom_int
  have hnk_le : (n + k : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) := by
    have hnat : n + k ≤ (k + 1) * n := by
      have hk_mul : k ≤ k * n := Nat.le_mul_of_pos_right k hn
      linarith
    exact_mod_cast hnat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3n2_le : 3 * (n : ℝ) + 2 ≤ 5 * (n : ℝ) := by linarith
  have hk_real : ((k : ℝ) + 1) = (h : ℝ) - 2 := by
    have hnat : k + 3 = h := by omega
    have hcast : (k : ℝ) + 3 = (h : ℝ) := by exact_mod_cast hnat
    linarith
  have hch1 :
      ((n + k).choose k : ℝ) ≤ (((h : ℝ) - 2) ^ k * (n : ℝ) ^ k) / (Nat.factorial k : ℝ) := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) k (n + k)
    have h2 : (n + k : ℝ) ^ k ≤ (((k : ℝ) + 1) * (n : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hnk_le k
    have hk_fac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    calc ((n + k).choose k : ℝ)
        ≤ (n + k : ℝ) ^ k / (Nat.factorial k : ℝ) := by
            simpa [Nat.cast_add] using h1
      _ ≤ (((k : ℝ) + 1) * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) :=
            div_le_div_of_nonneg_right h2 hk_fac_pos.le
      _ = (((h : ℝ) - 2) ^ k * (n : ℝ) ^ k) / (Nat.factorial k : ℝ) := by
            rw [hk_real, mul_pow]
  have hch2 :
      ((n + k).choose (k - 1) : ℝ) ≤
        (((h : ℝ) - 2) ^ (k - 1) * (n : ℝ) ^ (k + 1)) / (Nat.factorial (k - 1) : ℝ) := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) (k - 1) (n + k)
    have h2 : (n + k : ℝ) ^ (k - 1) ≤ (((k : ℝ) + 1) * (n : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hnk_le (k - 1)
    have hpow_n : (n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ hn_ge1 (by omega : k - 1 ≤ k + 1)
    have h3 : ((h : ℝ) - 2) ^ (k - 1) * (n : ℝ) ^ (k - 1) ≤
        ((h : ℝ) - 2) ^ (k - 1) * (n : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpow_n (pow_nonneg (by linarith [hk_real] : 0 ≤ (h : ℝ) - 2) _)
    have hk1_fac_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - 1)
    calc ((n + k).choose (k - 1) : ℝ)
        ≤ (n + k : ℝ) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) := by
            simpa [Nat.cast_add] using h1
      _ ≤ (((k : ℝ) + 1) * (n : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) :=
            div_le_div_of_nonneg_right h2 hk1_fac_pos.le
      _ = (((h : ℝ) - 2) ^ (k - 1) * (n : ℝ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℝ) := by
            rw [hk_real, mul_pow]
      _ ≤ (((h : ℝ) - 2) ^ (k - 1) * (n : ℝ) ^ (k + 1)) / (Nat.factorial (k - 1) : ℝ) :=
            div_le_div_of_nonneg_right h3 hk1_fac_pos.le
  have hterm1 :
      (3 * (n : ℝ) + 2) * ((n + k).choose k : ℝ) ≤
        (5 * ((h : ℝ) - 2) ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ (k + 1) := by
    have hch1_nn : 0 ≤ ((n + k).choose k : ℝ) := Nat.cast_nonneg _
    calc (3 * (n : ℝ) + 2) * ((n + k).choose k : ℝ)
        ≤ (5 * (n : ℝ)) * ((n + k).choose k : ℝ) := mul_le_mul_of_nonneg_right h3n2_le hch1_nn
      _ ≤ (5 * (n : ℝ)) * ((((h : ℝ) - 2) ^ k * (n : ℝ) ^ k) / (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left hch1 (by positivity)
      _ = (5 * ((h : ℝ) - 2) ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ (k + 1) := by
            rw [pow_succ']
            ring
  have hterm2 :
      ((n + k).choose (k - 1) : ℝ) ≤
        (((h : ℝ) - 2) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * (n : ℝ) ^ (k + 1) := by
    simpa [div_mul_eq_mul_div] using hch2
  rw [← hh2_eq, ← hh4_eq]
  change (diffB h n : ℝ) ≤
    (5 * ((h : ℝ) - 2) ^ k / (Nat.factorial k : ℝ) +
        ((h : ℝ) - 2) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
      (n : ℝ) ^ (k + 1)
  linarith

/-- Explicit two-sided polynomial-order difference bounds for `baseFourSet` when `h ≥ 4`. -/
theorem exists_bounds_orderedRep_diff_baseFourSet_ge_four {h : ℕ} (hh : 4 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (h - 2) ≤
          (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet h n : ℝ) ∧
        (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet h n : ℝ) ≤
          C * (n : ℝ) ^ (h - 2) := by
  let k : ℕ := h - 3
  let N_h : ℕ := max 156 (4 * k)
  let s : Finset ℕ := Finset.Ico 1 N_h
  have hN_ge : 156 ≤ N_h := le_max_left 156 (4 * k)
  have hs : s.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c_tail : ℝ := (1 / 10 : ℝ) * (1 / (24 * (k : ℝ))) ^ k
  let c_fin : ℝ := s.inf' hs fun n ↦ (diffB h n : ℝ) / (n : ℝ) ^ (h - 2)
  let c : ℝ := min c_tail c_fin
  let C : ℝ :=
    5 * ((h : ℝ) - 2) ^ (h - 3) / (Nat.factorial (h - 3) : ℝ) +
      ((h : ℝ) - 2) ^ (h - 4) / (Nat.factorial (h - 4) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc_tail_pos : 0 < c_tail := by positivity
  have hc_fin_pos : 0 < c_fin := by
    rw [Finset.lt_inf'_iff hs]
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff_pos : (0 : ℝ) < (diffB h n : ℝ) := by
      exact_mod_cast diffB_pos (by omega : 3 ≤ h) n
    exact div_pos hdiff_pos (pow_pos hnpos (h - 2))
  have hc_pos : 0 < c := lt_min hc_tail_pos hc_fin_pos
  have hC_pos : 0 < C := by
    have h2 : (0 : ℝ) < (h : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hf1 : (0 : ℝ) < (Nat.factorial (h - 3) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (h - 3)
    have hf2 : (0 : ℝ) < (Nat.factorial (h - 4) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (h - 4)
    positivity
  refine ⟨c, C, hc_pos, hC_pos, fun n hn ↦ ?_⟩
  have hdiff_cast :
      (Set.orderedRep baseFourSet h (n + 1) : ℝ) - (Set.orderedRep baseFourSet h n : ℝ) =
        (diffB h n : ℝ) := by
    exact_mod_cast (diffB_natCast h n).symm
  rw [hdiff_cast]
  constructor
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (h - 2) := pow_pos hnpos (h - 2)
    rcases lt_or_ge n N_h with hlt | hge
    · have hn_mem : n ∈ s := Finset.mem_Ico.mpr ⟨hn, hlt⟩
      have hcle : c ≤ (diffB h n : ℝ) / (n : ℝ) ^ (h - 2) :=
        (min_le_right _ _).trans (Finset.inf'_le _ hn_mem)
      exact (le_div_iff₀ hpow_pos).mp hcle
    · have htail := diffB_ge_four_lower_tail hh hge
      have hcle : c ≤ c_tail := min_le_left _ _
      have hmul : c * (n : ℝ) ^ (h - 2) ≤ c_tail * (n : ℝ) ^ (h - 2) :=
        mul_le_mul_of_nonneg_right hcle hpow_pos.le
      exact hmul.trans htail
  · exact diffB_ge_four_upper hh hn

/-- Main theorem: for every `h ≥ 3`, the first difference
`R_{B,h}(n + 1) - R_{B,h}(n)` has exact polynomial order `n^(h - 2)` for `n ≥ 1` and is strictly
positive for all `n ≥ 0`. -/
theorem exists_bounds_orderedRep_diff_baseFourSet (h : ℕ) (hh : 3 ≤ h) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (h - 2) ≤
          (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet h n : ℝ) ∧
        (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
            (Set.orderedRep baseFourSet h n : ℝ) ≤
          C * (n : ℝ) ^ (h - 2)) ∧
    (∀ n : ℕ, Set.orderedRep baseFourSet h n < Set.orderedRep baseFourSet h (n + 1)) := by
  refine ⟨?_, fun n ↦ strictMono_orderedRep_baseFourSet hh (Nat.lt_succ_self n)⟩
  rcases eq_or_lt_of_le hh with rfl | hgt
  · simpa using exists_bounds_orderedRep_diff_baseFourSet_three
  · exact exists_bounds_orderedRep_diff_baseFourSet_ge_four hgt

end MainBounds

/-! ### 4. Full-`ℕ` scale comparison and Introduction theorems -/

section IntroductionResults

/-- Full-`ℕ` scale benchmark: for every `h ≥ 3`, the first difference
`R_{ℕ,h}(n + 1) - R_{ℕ,h}(n)` satisfies two-sided bounds of order `n^(h - 2)` for `n ≥ 1`. -/
theorem orderedRep_univ_diff_asymp {h : ℕ} (hh : 3 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (h - 2) ≤
          (Set.orderedRep Set.univ h (n + 1) : ℝ) -
            (Set.orderedRep Set.univ h n : ℝ) ∧
        (Set.orderedRep Set.univ h (n + 1) : ℝ) -
            (Set.orderedRep Set.univ h n : ℝ) ≤
          C * (n : ℝ) ^ (h - 2) := by
  let c : ℝ := 1 / (Nat.factorial (h - 2) : ℝ)
  let C : ℝ := (h : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (h - 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (h - 2)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  refine ⟨c, C, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hsub :
      (Set.orderedRep Set.univ h (n + 1) : ℝ) - (Set.orderedRep Set.univ h n : ℝ) =
        ((n + h - 1).choose (h - 2) : ℝ) := by
    exact_mod_cast Set.orderedRep_univ_succ_sub (by omega : 2 ≤ h) n
  rw [hsub]
  constructor
  · have hlow := Nat.pow_le_choose (α := ℝ) (h - 2) (n + h - 1)
    have hbase : (n : ℝ) ≤ ((n + h - 1 + 1 - (h - 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ n + h - 1 + 1 - (h - 2))
    have hpow : (n : ℝ) ^ (h - 2) ≤ ((n + h - 1 + 1 - (h - 2) : ℕ) : ℝ) ^ (h - 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hbase (h - 2)
    have hdiv : (n : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) ≤
        ((n + h - 1 + 1 - (h - 2) : ℕ) : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) :=
      div_le_div_of_nonneg_right hpow hfac_pos.le
    calc c * (n : ℝ) ^ (h - 2)
        = (n : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := by dsimp only [c]; ring
      _ ≤ ((n + h - 1 + 1 - (h - 2) : ℕ) : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := hdiv
      _ ≤ ((n + h - 1).choose (h - 2) : ℝ) := hlow
  · have hup := Nat.choose_le_pow_div (α := ℝ) (h - 2) (n + h - 1)
    have hbase : ((n + h - 1 : ℕ) : ℝ) ≤ (h : ℝ) * (n : ℝ) := by
      have hnat : n + h - 1 ≤ h * n := by
        have h1 : h - 1 ≤ (h - 1) * n := Nat.le_mul_of_pos_right (h - 1) hn
        have h2 : n + (h - 1) * n = h * n := by
          calc n + (h - 1) * n = 1 * n + (h - 1) * n := by ring
            _ = (1 + (h - 1)) * n := by ring
            _ = h * n := by rw [show 1 + (h - 1) = h by omega]
        omega
      exact_mod_cast hnat
    have hpow : ((n + h - 1 : ℕ) : ℝ) ^ (h - 2) ≤ ((h : ℝ) * (n : ℝ)) ^ (h - 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbase (h - 2)
    have hdiv : ((n + h - 1 : ℕ) : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) ≤
        ((h : ℝ) * (n : ℝ)) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) :=
      div_le_div_of_nonneg_right hpow hfac_pos.le
    calc ((n + h - 1).choose (h - 2) : ℝ)
        ≤ ((n + h - 1 : ℕ) : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := hup
      _ ≤ ((h : ℝ) * (n : ℝ)) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := hdiv
      _ = C * (n : ℝ) ^ (h - 2) := by
          dsimp only [C]
          rw [mul_pow]
          ring

/-- Shallit's counterexample: there exists a co-infinite subset `A ⊆ ℕ` whose three-fold ordered
representation function `Set.orderedRep A 3` is eventually strictly increasing. -/
theorem shallit_theoremC :
    ∃ A : Set ℕ, Aᶜ.Infinite ∧
      ∃ N : ℕ, ∀ n ≥ N, Set.orderedRep A 3 n < Set.orderedRep A 3 (n + 1) :=
  ⟨baseFourSet, baseFourSet_compl_infinite, 0,
    fun n _ ↦ strictMono_orderedRep_baseFourSet (by decide) (Nat.lt_succ_self n)⟩

/-- Refutation of Dombi's conjecture: it is false that no co-infinite subset `A ⊆ ℕ` has an
eventually strictly increasing three-fold ordered representation function. -/
theorem not_dombi_conjectureD :
    ¬ (∀ A : Set ℕ, Aᶜ.Infinite →
      ¬ ∃ N : ℕ, ∀ n ≥ N, Set.orderedRep A 3 n < Set.orderedRep A 3 (n + 1)) := by
  intro hconj
  obtain ⟨A, hAinf, hAmono⟩ := shallit_theoremC
  exact hconj A hAinf hAmono

/-- Exact two-fold drops for `baseFourSet`: at every index `3 * 4 ^ t - 1`,
`Set.orderedRep baseFourSet 2 (3 * 4 ^ t) < Set.orderedRep baseFourSet 2 (3 * 4 ^ t - 1)`. -/
theorem orderedRep_baseFourSet_two_drop (t : ℕ) :
    Set.orderedRep baseFourSet 2 (3 * 4 ^ t) <
      Set.orderedRep baseFourSet 2 (3 * 4 ^ t - 1) := by
  have h4pos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
  set m : ℕ := 3 * 4 ^ t - 1
  have hm1 : m + 1 = 3 * 4 ^ t := by omega
  have hm_cast : (m : ℤ) = 3 * (4 : ℤ) ^ t - 1 := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hbeta := betaSeq_three_mul_four_pow_sub_one t
  rw [← hm_cast, betaSeq_eq_diffB, diffB_natCast, hm1] at hbeta
  omega

/-- Concrete initial two-fold values for `baseFourSet`:
`Set.orderedRep baseFourSet 2 2 = 3` and `Set.orderedRep baseFourSet 2 3 = 2`. -/
theorem orderedRep_baseFourSet_two_drop_at_two :
    Set.orderedRep baseFourSet 2 2 = 3 ∧ Set.orderedRep baseFourSet 2 3 = 2 := by
  have hb0 : bSeq 0 = 1 := bSeq_zero
  have hb2 : bSeq 2 = 3 := by
    have h := bSeq_four_mul_add_two 0
    norm_num [bSeq_of_neg, cSeq_of_neg] at h
    exact h
  have hb3 : bSeq 3 = 2 := by
    have h := bSeq_four_mul_add_three 0
    norm_num [hb0] at h
    exact h
  change bSeq ((2 : ℕ) : ℤ) = 3 at hb2
  change bSeq ((3 : ℕ) : ℤ) = 2 at hb3
  rw [bSeq_natCast] at hb2 hb3
  exact ⟨by exact_mod_cast hb2, by exact_mod_cast hb3⟩

private lemma add_one_le_four_pow_self (n : ℕ) : n + 1 ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    omega

/-- The two-fold ordered representation function of `baseFourSet` is not eventually
monotone (nondecreasing), illustrating the two-fold cofinite obstruction on `baseFourSet`. -/
theorem not_eventually_mono_orderedRep_baseFourSet_two :
    ¬ ∃ N : ℕ, ∀ n ≥ N,
      Set.orderedRep baseFourSet 2 n ≤ Set.orderedRep baseFourSet 2 (n + 1) := by
  rintro ⟨N, hN⟩
  have h4N : N + 1 ≤ 4 ^ N := add_one_le_four_pow_self N
  have hge : N ≤ 3 * 4 ^ N - 1 := by omega
  have hmono := hN (3 * 4 ^ N - 1) hge
  have hsucc : (3 * 4 ^ N - 1) + 1 = 3 * 4 ^ N := by
    have hp : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by decide)
    omega
  rw [hsucc] at hmono
  have hdrop := orderedRep_baseFourSet_two_drop N
  omega

/-- Separation between `h = 2` and `h ≥ 3`: every cofinite set has eventually strictly
increasing two-fold representation function, whereas the co-infinite set `baseFourSet` fails
eventual two-fold monotonicity while being strictly increasing for every `h ≥ 3`. -/
theorem baseFourSet_separates_two_from_three :
    (∀ A : Set ℕ, Aᶜ.Finite → ∃ N : ℕ, StrictMonoOn (Set.orderedRep A 2) (Set.Ici N)) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N,
        Set.orderedRep baseFourSet 2 n ≤ Set.orderedRep baseFourSet 2 (n + 1)) ∧
      (∀ h ≥ 3, StrictMono (Set.orderedRep baseFourSet h)) :=
  ⟨fun _ hA ↦ Set.strictMono_eventually_orderedRep_two_of_cofinite hA,
    not_eventually_mono_orderedRep_baseFourSet_two,
    fun _ hh ↦ strictMono_orderedRep_baseFourSet hh⟩

/-- Synthesis of the two main co-infinite constructions: `baseFourSet` has no asymptotic density,
drops infinitely often at `h = 2`, and has polynomial difference growth `Θ_h(n^(h - 2))` with
strict monotonicity for all `h ≥ 3`; `powTwoSparseCompl` has asymptotic density `1` and is
strictly increasing for all `h ≥ 3`. -/
theorem baseFourSet_and_powTwoSparseCompl_comparison :
    (baseFourSetᶜ.Infinite ∧
      (¬ ∃ α : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n)
          Filter.atTop (nhds α)) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N,
        Set.orderedRep baseFourSet 2 n ≤ Set.orderedRep baseFourSet 2 (n + 1)) ∧
      (∀ h ≥ 3,
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ n : ℕ, 1 ≤ n →
            c * (n : ℝ) ^ (h - 2) ≤
              (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
                (Set.orderedRep baseFourSet h n : ℝ) ∧
            (Set.orderedRep baseFourSet h (n + 1) : ℝ) -
                (Set.orderedRep baseFourSet h n : ℝ) ≤
              C * (n : ℝ) ^ (h - 2)) ∧
        (∀ n : ℕ, Set.orderedRep baseFourSet h n < Set.orderedRep baseFourSet h (n + 1)))) ∧
    (powTwoSparseComplᶜ.Infinite ∧
      Filter.Tendsto (fun n : ℕ ↦ (powTwoSparseCompl.natCount n : ℝ) / n)
        Filter.atTop (nhds 1) ∧
      ∀ h ≥ 3, ∀ n : ℕ,
        Set.orderedRep powTwoSparseCompl h n < Set.orderedRep powTwoSparseCompl h (n + 1)) :=
  ⟨⟨baseFourSet_compl_infinite, not_exists_tendsto_baseFourSet_natCount_div,
      not_eventually_mono_orderedRep_baseFourSet_two, exists_bounds_orderedRep_diff_baseFourSet⟩,
    ⟨powTwoSparseCompl_compl_infinite, tendsto_powTwoSparseCompl_natCount_div,
      strictMono_orderedRep_powTwoSparseCompl⟩⟩

end IntroductionResults

/-! ### 5. Concrete intended-domain witnesses -/

section Witnesses

/-- Concrete three-fold step witness for `baseFourSet`:
`Set.orderedRep baseFourSet 3 2 < Set.orderedRep baseFourSet 3 3` via `alphaSeq 2 = 1`. -/
theorem orderedRep_baseFourSet_three_step_witness :
    Set.orderedRep baseFourSet 3 2 < Set.orderedRep baseFourSet 3 3 := by
  have h := diffB_three_eq_alphaSeq ((2 : ℕ) : ℤ)
  rw [diffB_natCast, show (2 + 1 : ℕ) = 3 from rfl,
    show ((2 : ℕ) : ℤ) = 2 from rfl, alphaSeq_two] at h
  omega

/-- Concrete four-fold step witness for `baseFourSet`:
`Set.orderedRep baseFourSet 4 0 < Set.orderedRep baseFourSet 4 1`. -/
theorem orderedRep_baseFourSet_four_step_witness :
    Set.orderedRep baseFourSet 4 0 < Set.orderedRep baseFourSet 4 1 :=
  strictMono_orderedRep_baseFourSet (by decide : 3 ≤ 4) (by decide : 0 < 1)

end Witnesses

end Papers.arxiv_2606_28849
