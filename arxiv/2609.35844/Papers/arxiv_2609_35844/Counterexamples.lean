module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya, "A Branch-Free General
   Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation", arXiv:2609.35844,
   https://arxiv.org/abs/2609.35844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2609_35844.Defs

/-!
# Quantitative Metrics and Concrete Binary64 Counterexamples

This module formalizes the quantitative evaluation metrics of Section IV.A, the two IEEE-754
binary64 counterexamples of Remark 2, and the concrete $K = 3$ hexadecimal binary64 counterexample
of Section IV.D from Tomonori Kouya, *"A Branch-Free General Renormalization Scheme for Pair
Arithmetic and Its Performance Evaluation"* (`arXiv:2609.35844v1`).

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2609_35844.pairNonOverlapRatio`, `Papers.arxiv_2609_35844.nonOverlapDegree`,
  `Papers.arxiv_2609_35844.nonOverlapDegree_le_one_iff_isNonOverlapping`: pairwise overlap ratio
  $|z_{k+1}| / (\frac{1}{2}\mathrm{ulp}(z_k))$, maximum non-overlap degree, and equivalence with
  `IsNonOverlapping`.
- `Papers.arxiv_2609_35844.sumErrorRho`: relative sum-preservation error
  $\rho = |\sum_{k=0}^{K-1} z_k - \sum_{i=0}^{n-1} v_i| / (u^K |\sum_{i=0}^{n-1} v_i|)$.
- `Papers.arxiv_2609_35844.rem2InputA`, `Papers.arxiv_2609_35844.rem2_not_leading_largest`:
  binary64 input $(-1, 1, 2^{-53})$ showing that one `VecSum` sweep neither sorts by magnitude nor
  makes the leading word largest.
- `Papers.arxiv_2609_35844.rem2InputB`, `Papers.arxiv_2609_35844.rem2_after_sweep`,
  `Papers.arxiv_2609_35844.rem2_expCond_violated`,
  `Papers.arxiv_2609_35844.rem2_fast2Sum_loses_term`,
  `Papers.arxiv_2609_35844.rem2_renormBFPair_eq`,
  `Papers.arxiv_2609_35844.rem2_nonOverlapping_but_sum_lost`:
  binary64 input $(2^{-100}, 2^{53}, 1)$ where $\mathrm{RenormBF\text{-}pair}$ produces the
  non-overlapping output $(2^{53}, 1, 0)$ for every $r \ge 1$ while losing the $2^{-100}$ term.
- `Papers.arxiv_2609_35844.sec4dInput`,
  `Papers.arxiv_2609_35844.sec4d_vecSum3_vs_renormBFPair`:
  concrete binary64 hexadecimal $K = 3$ comparison showing $\mathrm{VecSum3}$ produces non-overlap
  degree in $(1.4458, 1.4459)$ while $\mathrm{RenormBF\text{-}pair}$ ($r = 1$) produces non-overlap
  degree in $(0.5541, 0.5542)$, both preserving the exact sum.

## Source correspondence

- Section IV.A metrics (`renorm_pair_arxiv.tex:520-524`): `pairNonOverlapRatio`,
  `nonOverlapDegree`, `nonOverlapDegree_le_one_iff_isNonOverlapping`, `sumErrorRho`.
- Remark 2 (, `renorm_pair_arxiv.tex:366-387`): `rem2InputA`,
  `rem2_not_leading_largest`, `rem2InputB`, `isBinaryFloatVec_rem2InputB`, `rem2_after_sweep`,
  `rem2_expCond_violated`, `rem2_fast2Sum_loses_term`, `rem2_renormBFPair_eq`,
  `rem2_nonOverlapping_but_sum_lost`.
- Section IV.D concrete counterexample (`renorm_pair_arxiv.tex:650-661`): `sec4dInput`,
  `sec4d_vecSum3_vs_renormBFPair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35844

open FloatingPoint

/-! ### Private binary64 exact-evaluation helpers -/

private theorem isBinaryFloat53_of_int {e m : ℤ}
    (hlo : 2 ^ 52 ≤ m.natAbs) (hhi : m.natAbs < 2 ^ 53) :
    IsBinaryFloat 53 ((m : ℝ) * (2 : ℝ) ^ (e - 52)) := by
  rw [isBinaryFloat_iff]
  right
  exact ⟨e, m, hlo, hhi, by congr 2; omega⟩

private theorem rnBinade53_eq_of_abs_lt_half {x : ℝ} {e m : ℤ}
    (hx : x ≠ 0) (he1 : (2 : ℝ) ^ e ≤ |x|) (he2 : |x| < (2 : ℝ) ^ (e + 1))
    (hclose : |x / (2 : ℝ) ^ (e - 52) - (m : ℝ)| < 1 / 2) :
    rnBinade 53 x = (m : ℝ) * (2 : ℝ) ^ (e - 52) := by
  have hexp : binadeExponent x = e := (binadeExponent_eq_iff hx).mpr ⟨he1, he2⟩
  have hulp : binadeUlp 53 x = (2 : ℝ) ^ (e - 52) := by
    rw [binadeUlp_of_ne_zero 53 hx, hexp]
    congr 1
    omega
  rw [rnBinade_of_ne_zero 53 hx, hulp, roundEven_eq_of_abs_sub_lt_half hclose]

private theorem twoSum53_eq_of_rn {a b s : ℝ}
    (ha : IsBinaryFloat 53 a) (hb : IsBinaryFloat 53 b)
    (h : rnBinade 53 (a + b) = s) :
    twoSum 53 a b = (s, a + b - s) := by
  have ⟨_, hsnd, _⟩ := twoSum_exact (p := 53) (by omega) ha hb
  ext
  · rw [twoSum_fst, h]
  · rw [hsnd, twoSum_fst, h]

private theorem fast2Sum53_eq_of_rn {a b s : ℝ}
    (ha : IsBinaryFloat 53 a) (hb : IsBinaryFloat 53 b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a)
    (h : rnBinade 53 (a + b) = s) :
    fast2Sum 53 a b = (s, a + b - s) := by
  have ⟨_, hsnd, _⟩ := fast2Sum_exact_of_binadeExponent_le (p := 53) (by omega) ha hb hord
  ext
  · rw [fast2Sum_fst, h]
  · rw [hsnd, fast2Sum_fst, h]

/-! ### Quantitative non-overlap and sum-preservation metrics -/

/-- Adjacent-pair non-overlap ratio $|b| / (\tfrac{1}{2}\mathrm{ulp}_p(a))$ measuring the overlap
of a word $b$ with its predecessor $a$ at significand precision $p$. -/
noncomputable def pairNonOverlapRatio (p : ℕ) (a b : ℝ) : ℝ :=
  |b| / (binadeUlp p a / 2)

theorem pairNonOverlapRatio_def (p : ℕ) (a b : ℝ) :
    pairNonOverlapRatio p a b = |b| / (binadeUlp p a / 2) := by rfl

@[simp]
theorem pairNonOverlapRatio_zero_right (p : ℕ) (a : ℝ) :
    pairNonOverlapRatio p a 0 = 0 := by
  rw [pairNonOverlapRatio_def, abs_zero, zero_div]

theorem pairNonOverlapRatio_nonneg (p : ℕ) (a b : ℝ) :
    0 ≤ pairNonOverlapRatio p a b := by
  rw [pairNonOverlapRatio_def]
  have hulp : 0 ≤ binadeUlp p a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact le_of_lt (binadeUlp_pos p ha)
  exact div_nonneg (abs_nonneg b) (by linarith)

theorem pairNonOverlapRatio_le_one_iff {p : ℕ} {a b : ℝ} (ha : a ≠ 0) :
    pairNonOverlapRatio p a b ≤ 1 ↔ |b| ≤ binadeUlp p a / 2 := by
  rw [pairNonOverlapRatio_def]
  have hpos : 0 < binadeUlp p a / 2 := half_pos (binadeUlp_pos p ha)
  rw [div_le_one hpos]

/-- Maximum adjacent-pair non-overlap degree $\max_{0 \le k \le K-2} |z_{k+1}| / (\frac{1}{2}
\mathrm{ulp}_p(z_k))$ of a $K$-word expansion $z$ at precision $p$ (and $0$ when $K \le 1$). -/
noncomputable def nonOverlapDegree (p K : ℕ) (z : ℕ → ℝ) : ℝ :=
  if hK : 2 ≤ K then
    (Finset.range (K - 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun k ↦ pairNonOverlapRatio p (z k) (z (k + 1)))
  else 0

theorem nonOverlapDegree_def (p K : ℕ) (z : ℕ → ℝ) :
    nonOverlapDegree p K z =
      if hK : 2 ≤ K then
        (Finset.range (K - 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ pairNonOverlapRatio p (z k) (z (k + 1)))
      else 0 := by rfl

@[simp]
theorem nonOverlapDegree_zero (p : ℕ) (z : ℕ → ℝ) :
    nonOverlapDegree p 0 z = 0 := by
  simp [nonOverlapDegree_def]

@[simp]
theorem nonOverlapDegree_one (p : ℕ) (z : ℕ → ℝ) :
    nonOverlapDegree p 1 z = 0 := by
  simp [nonOverlapDegree_def]

theorem nonOverlapDegree_two (p : ℕ) (z : ℕ → ℝ) :
    nonOverlapDegree p 2 z = pairNonOverlapRatio p (z 0) (z 1) := by
  simp [nonOverlapDegree_def]

theorem nonOverlapDegree_three (p : ℕ) (z : ℕ → ℝ) :
    nonOverlapDegree p 3 z =
      max (pairNonOverlapRatio p (z 0) (z 1)) (pairNonOverlapRatio p (z 1) (z 2)) := by
  rw [nonOverlapDegree_def]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.add_one_sub_one]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro k hk
    rcases (show k = 0 ∨ k = 1 by have := Finset.mem_range.mp hk; omega) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (f := fun k ↦ pairNonOverlapRatio p (z k) (z (k + 1)))
        (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup' (f := fun k ↦ pairNonOverlapRatio p (z k) (z (k + 1)))
        (Finset.mem_range.mpr (by omega)))

theorem nonOverlapDegree_nonneg (p K : ℕ) (z : ℕ → ℝ) :
    0 ≤ nonOverlapDegree p K z := by
  rw [nonOverlapDegree_def]
  split_ifs with hK
  · exact le_trans (pairNonOverlapRatio_nonneg p (z 0) (z 1))
      (Finset.le_sup' (f := fun k ↦ pairNonOverlapRatio p (z k) (z (k + 1)))
        (Finset.mem_range.mpr (by omega)))
  · exact le_rfl

/-- For any $K$-word expansion whose first $K - 1$ words are nonzero, the non-overlap degree is at
most $1$ if and only if the expansion satisfies `IsNonOverlapping`. -/
theorem nonOverlapDegree_le_one_iff_isNonOverlapping {p K : ℕ} {z : ℕ → ℝ}
    (hz : ∀ k, k + 1 < K → z k ≠ 0) :
    nonOverlapDegree p K z ≤ 1 ↔ IsNonOverlapping p K z := by
  rw [nonOverlapDegree_def, isNonOverlapping_iff]
  split_ifs with hK
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h k hk
      have hmem : k ∈ Finset.range (K - 1) := Finset.mem_range.mpr (by omega)
      exact (pairNonOverlapRatio_le_one_iff (hz k hk)).mp (h k hmem)
    · intro h k hk
      have hk' : k + 1 < K := by
        have := Finset.mem_range.mp hk
        omega
      exact (pairNonOverlapRatio_le_one_iff (hz k hk')).mpr (h k hk')
  · constructor
    · intro _ k hk
      omega
    · intro _
      norm_num

/-- Normalized sum-preservation error $\rho = |\sum_{k=0}^{K-1} z_k - \sum_{i=0}^{n-1} v_i| /
(u_p^K |\sum_{i=0}^{n-1} v_i|)$ comparing an output $K$-word array $z$ against an exact $n$-word
input sum. -/
noncomputable def sumErrorRho (p n K : ℕ) (v z : ℕ → ℝ) : ℝ :=
  |wordSum K z - wordSum n v| / (unitRoundoff p ^ K * |wordSum n v|)

theorem sumErrorRho_def (p n K : ℕ) (v z : ℕ → ℝ) :
    sumErrorRho p n K v z =
      |wordSum K z - wordSum n v| / (unitRoundoff p ^ K * |wordSum n v|) := by rfl

theorem sumErrorRho_nonneg (p n K : ℕ) (v z : ℕ → ℝ) :
    0 ≤ sumErrorRho p n K v z := by
  rw [sumErrorRho_def]
  exact div_nonneg (abs_nonneg _)
    (mul_nonneg (pow_nonneg (le_of_lt (unitRoundoff_pos p)) K) (abs_nonneg _))

theorem sumErrorRho_eq_zero_of_wordSum_eq {p n K : ℕ} {v z : ℕ → ℝ}
    (h : wordSum K z = wordSum n v) :
    sumErrorRho p n K v z = 0 := by
  rw [sumErrorRho_def, h, sub_self, abs_zero, zero_div]

theorem sumErrorRho_eq_zero_iff {p n K : ℕ} {v z : ℕ → ℝ} (hv : wordSum n v ≠ 0) :
    sumErrorRho p n K v z = 0 ↔ wordSum K z = wordSum n v := by
  rw [sumErrorRho_def]
  have hden : unitRoundoff p ^ K * |wordSum n v| ≠ 0 :=
    mul_ne_zero (pow_ne_zero K (ne_of_gt (unitRoundoff_pos p))) (abs_ne_zero.mpr hv)
  rw [div_eq_zero_iff, or_iff_left hden, abs_eq_zero, sub_eq_zero]

/-! ### Binary64 counterexamples showing one sweep does not order words -/

/-- First binary64 counterexample input $(-1, 1, 2^{-53})$ demonstrating that a single `VecSum`
sweep neither sorts components by magnitude nor makes the leading word largest. -/
noncomputable def rem2InputA : ℕ → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => (2 : ℝ) ^ (-53 : ℤ)
  | _ => 0

@[simp]
theorem rem2InputA_zero : rem2InputA 0 = -1 := by rfl

@[simp]
theorem rem2InputA_one : rem2InputA 1 = 1 := by rfl

@[simp]
theorem rem2InputA_two : rem2InputA 2 = (2 : ℝ) ^ (-53 : ℤ) := by rfl

/-- On the binary64 input $(-1, 1, 2^{-53})$, one bottom-up `VecSum` sweep produces
$(0, 0, 2^{-53})$, so the leading word has strictly smaller magnitude than the trailing word. -/
theorem rem2_not_leading_largest :
    IsBinaryFloatVec 53 3 rem2InputA ∧
      vecSumSweep 53 3 rem2InputA 0 = 0 ∧
      vecSumSweep 53 3 rem2InputA 1 = 0 ∧
      vecSumSweep 53 3 rem2InputA 2 = (2 : ℝ) ^ (-53 : ℤ) ∧
      |vecSumSweep 53 3 rem2InputA 0| < |vecSumSweep 53 3 rem2InputA 2| := by
  have h0 : IsBinaryFloat 53 (-1 : ℝ) := (isBinaryFloat_one (p := 53) (by omega)).neg
  have h1 : IsBinaryFloat 53 (1 : ℝ) := isBinaryFloat_one (p := 53) (by omega)
  have h2 : IsBinaryFloat 53 ((2 : ℝ) ^ (-53 : ℤ)) :=
    isBinaryFloat_zpow_two (p := 53) (by omega) (-53)
  have hflt : IsBinaryFloatVec 53 3 rem2InputA := by
    rw [isBinaryFloatVec_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hrn12 : rnBinade 53 ((1 : ℝ) + (2 : ℝ) ^ (-53 : ℤ)) = 1 :=
    rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity)
      (by rw [unitRoundoff_def]; norm_num)
  have hts1 : twoSum 53 1 ((2 : ℝ) ^ (-53 : ℤ)) = (1, (2 : ℝ) ^ (-53 : ℤ)) := by
    simpa [add_sub_cancel_left] using twoSum53_eq_of_rn h1 h2 hrn12
  have hts0 : twoSum 53 (-1 : ℝ) 1 = (0, 0) := by
    have hrn0 : rnBinade 53 ((-1 : ℝ) + 1) = 0 := by
      rw [neg_add_cancel, rnBinade_zero]
    simpa using twoSum53_eq_of_rn h0 h1 hrn0
  have hstep1 : ∀ j, updatePair (twoSum 53) 1 rem2InputA j =
      if j = 0 then -1 else if j = 1 then 1 else if j = 2 then (2 : ℝ) ^ (-53 : ℤ) else 0 := by
    intro j
    rw [updatePair_def, rem2InputA_one, rem2InputA_two, hts1]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
    · simp [rem2InputA]
    · simp
    · simp
    · have hne0 : j ≠ 0 := by omega
      have hne1 : j ≠ 1 := by omega
      have hne2 : j ≠ 2 := by omega
      simp [hne0, hne1, hne2, rem2InputA]
  have hw0 : vecSumSweep 53 3 rem2InputA 0 = 0 := by
    rw [vecSumSweep_three, updatePair_self, hstep1 0, hstep1 1]
    simp [hts0]
  have hw1 : vecSumSweep 53 3 rem2InputA 1 = 0 := by
    rw [vecSumSweep_three, updatePair_succ, hstep1 0, hstep1 1]
    simp [hts0]
  have hw2 : vecSumSweep 53 3 rem2InputA 2 = (2 : ℝ) ^ (-53 : ℤ) := by
    rw [vecSumSweep_three, updatePair_of_ne _ 0 _ (by omega) (by omega), hstep1 2]
    simp
  refine ⟨hflt, hw0, hw1, hw2, ?_⟩
  rw [hw0, hw2]
  norm_num

/-- Second binary64 counterexample input $(2^{-100}, 2^{53}, 1)$ for $K = n = 3$ demonstrating that
an unsorted `VecSum` output breaks the `FastTwoSum` exponent hypothesis and silently loses the
$2^{-100}$ term while still returning a non-overlapping expansion. -/
noncomputable def rem2InputB : ℕ → ℝ
  | 0 => (2 : ℝ) ^ (-100 : ℤ)
  | 1 => (2 : ℝ) ^ (53 : ℤ)
  | 2 => 1
  | _ => 0

@[simp]
theorem rem2InputB_zero : rem2InputB 0 = (2 : ℝ) ^ (-100 : ℤ) := by rfl

@[simp]
theorem rem2InputB_one : rem2InputB 1 = (2 : ℝ) ^ (53 : ℤ) := by rfl

@[simp]
theorem rem2InputB_two : rem2InputB 2 = 1 := by rfl

/-- All three entries of `rem2InputB` are IEEE-754 binary64 floating-point numbers. -/
theorem isBinaryFloatVec_rem2InputB : IsBinaryFloatVec 53 3 rem2InputB := by
  rw [isBinaryFloatVec_iff]
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact isBinaryFloat_zpow_two (p := 53) (by omega) (-100)
  · exact isBinaryFloat_zpow_two (p := 53) (by omega) 53
  · exact isBinaryFloat_one (p := 53) (by omega)

private theorem rnBinade53_pow53_add_one :
    rnBinade 53 ((2 : ℝ) ^ (53 : ℤ) + 1) = (2 : ℝ) ^ (53 : ℤ) := by
  have heq : (2 : ℝ) ^ (53 : ℤ) + 1 = (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (53 : ℤ) := by
    norm_num
  have hrn : rnBinade 53 (1 + (2 : ℝ) ^ (-53 : ℤ)) = 1 :=
    rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity)
      (by rw [unitRoundoff_def]; norm_num)
  rw [heq, rnBinade_mul_zpow_two, hrn, one_mul]

private theorem twoSum53_pow53_one :
    twoSum 53 ((2 : ℝ) ^ (53 : ℤ)) 1 = ((2 : ℝ) ^ (53 : ℤ), 1) := by
  have h1 : IsBinaryFloat 53 ((2 : ℝ) ^ (53 : ℤ)) :=
    isBinaryFloat_zpow_two (p := 53) (by omega) 53
  have h2 : IsBinaryFloat 53 (1 : ℝ) := isBinaryFloat_one (p := 53) (by omega)
  simpa [add_sub_cancel_left] using twoSum53_eq_of_rn h1 h2 rnBinade53_pow53_add_one

private theorem fast2Sum53_pow53_one :
    fast2Sum 53 ((2 : ℝ) ^ (53 : ℤ)) 1 = ((2 : ℝ) ^ (53 : ℤ), 1) := by
  have h1 : IsBinaryFloat 53 ((2 : ℝ) ^ (53 : ℤ)) :=
    isBinaryFloat_zpow_two (p := 53) (by omega) 53
  have h2 : IsBinaryFloat 53 (1 : ℝ) := isBinaryFloat_one (p := 53) (by omega)
  have hord : (2 : ℝ) ^ (53 : ℤ) = 0 ∨ (1 : ℝ) = 0 ∨
      binadeExponent (1 : ℝ) ≤ binadeExponent ((2 : ℝ) ^ (53 : ℤ)) := by
    right; right
    rw [binadeExponent_one, binadeExponent_zpow_two]
    omega
  simpa [add_sub_cancel_left] using fast2Sum53_eq_of_rn h1 h2 hord rnBinade53_pow53_add_one

/-- After Stage (0) (`vecSumSweep`), `rem2InputB` becomes $(2^{53}, 2^{-100}, 1)$, which is not
sorted by magnitude. -/
theorem rem2_after_sweep :
    vecSumSweep 53 3 rem2InputB 0 = (2 : ℝ) ^ (53 : ℤ) ∧
      vecSumSweep 53 3 rem2InputB 1 = (2 : ℝ) ^ (-100 : ℤ) ∧
      vecSumSweep 53 3 rem2InputB 2 = 1 := by
  have h0 : IsBinaryFloat 53 ((2 : ℝ) ^ (-100 : ℤ)) :=
    isBinaryFloat_zpow_two (p := 53) (by omega) (-100)
  have h1 : IsBinaryFloat 53 ((2 : ℝ) ^ (53 : ℤ)) :=
    isBinaryFloat_zpow_two (p := 53) (by omega) 53
  have hrn01 : rnBinade 53 ((2 : ℝ) ^ (-100 : ℤ) + (2 : ℝ) ^ (53 : ℤ)) = (2 : ℝ) ^ (53 : ℤ) := by
    have heq : (2 : ℝ) ^ (-100 : ℤ) + (2 : ℝ) ^ (53 : ℤ) =
        (1 + (2 : ℝ) ^ (-153 : ℤ)) * (2 : ℝ) ^ (53 : ℤ) := by
      norm_num
    have hle : (2 : ℝ) ^ (-153 : ℤ) ≤ unitRoundoff 53 := by
      rw [unitRoundoff_def]
      norm_num
    have hrn := rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity) hle
    rw [heq, rnBinade_mul_zpow_two, hrn, one_mul]
  have hts0 : twoSum 53 ((2 : ℝ) ^ (-100 : ℤ)) ((2 : ℝ) ^ (53 : ℤ)) =
      ((2 : ℝ) ^ (53 : ℤ), (2 : ℝ) ^ (-100 : ℤ)) := by
    simpa [add_sub_cancel_right] using twoSum53_eq_of_rn h0 h1 hrn01
  have hu0 : updatePair (twoSum 53) 1 rem2InputB 0 = (2 : ℝ) ^ (-100 : ℤ) := by
    rw [updatePair_of_ne _ 1 _ (by omega) (by omega), rem2InputB_zero]
  have hu1 : updatePair (twoSum 53) 1 rem2InputB 1 = (2 : ℝ) ^ (53 : ℤ) := by
    rw [updatePair_self, rem2InputB_one, rem2InputB_two, twoSum53_pow53_one]
  have hu2 : updatePair (twoSum 53) 1 rem2InputB 2 = 1 := by
    rw [updatePair_succ, rem2InputB_one, rem2InputB_two, twoSum53_pow53_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [vecSumSweep_three, updatePair_self, hu0, hu1, hts0]
  · rw [vecSumSweep_three, updatePair_succ, hu0, hu1, hts0]
  · rw [vecSumSweep_three, updatePair_of_ne _ 0 _ (by omega) (by omega), hu2]

/-- The post-sweep pair $(w_1, w_2) = (2^{-100}, 1)$ violates the `FastTwoSum` exponent condition:
$e_{w_1} = -100 < 0 = e_{w_2}$. -/
theorem rem2_expCond_violated :
    binadeExponent (vecSumSweep 53 3 rem2InputB 1) <
      binadeExponent (vecSumSweep 53 3 rem2InputB 2) := by
  have ⟨_, hw1, hw2⟩ := rem2_after_sweep
  rw [hw1, hw2, binadeExponent_zpow_two, binadeExponent_one]
  omega

/-- Because $e_{2^{-100}} < e_1$, $\mathrm{FastTwoSum}(2^{-100}, 1)$ computes
$s = \mathrm{fl}(2^{-100} + 1) = 1$ and $\mathrm{fl}(s - 2^{-100}) = 1$, returning $(1, 0)$ and
silently discarding $2^{-100}$. -/
theorem rem2_fast2Sum_loses_term :
    rnBinade 53 ((2 : ℝ) ^ (-100 : ℤ) + 1) = 1 ∧
      rnBinade 53 ((1 : ℝ) - (2 : ℝ) ^ (-100 : ℤ)) = 1 ∧
      fast2Sum 53 ((2 : ℝ) ^ (-100 : ℤ)) 1 = (1, 0) := by
  have hrn1 : rnBinade 53 ((2 : ℝ) ^ (-100 : ℤ) + 1) = 1 := by
    rw [add_comm]
    exact rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity)
      (by rw [unitRoundoff_def]; norm_num)
  have hrn2 : rnBinade 53 ((1 : ℝ) - (2 : ℝ) ^ (-100 : ℤ)) = 1 := by
    have h := rnBinade53_eq_of_abs_lt_half
      (x := (1 : ℝ) - (2 : ℝ) ^ (-100 : ℤ)) (e := -1) (m := (2 : ℤ) ^ 53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h]
    norm_num
  refine ⟨hrn1, hrn2, ?_⟩
  rw [fast2Sum_def, hrn1, hrn2, sub_self, rnBinade_zero]

private theorem fastTwoSumRound_rem2_fixed {v : ℕ → ℝ}
    (hv0 : v 0 = (2 : ℝ) ^ (53 : ℤ)) (hv1 : v 1 = 1) (hv2 : v 2 = 0) :
    fastTwoSumRound 53 3 v 0 = (2 : ℝ) ^ (53 : ℤ) ∧
      fastTwoSumRound 53 3 v 1 = 1 ∧
      fastTwoSumRound 53 3 v 2 = 0 := by
  have h1 : IsBinaryFloat 53 (1 : ℝ) := isBinaryFloat_one (p := 53) (by omega)
  have hf1 : fast2Sum 53 1 0 = (1, 0) := fast2Sum_zero_right_of_isBinaryFloat (by omega) h1
  have hu0 : updatePair (fast2Sum 53) 1 v 0 = (2 : ℝ) ^ (53 : ℤ) := by
    rw [updatePair_of_ne _ 1 _ (by omega) (by omega), hv0]
  have hu1 : updatePair (fast2Sum 53) 1 v 1 = 1 := by
    rw [updatePair_self, hv1, hv2, hf1]
  have hu2 : updatePair (fast2Sum 53) 1 v 2 = 0 := by
    rw [updatePair_succ, hv1, hv2, hf1]
  refine ⟨?_, ?_, ?_⟩
  · rw [fastTwoSumRound_three, updatePair_self, hu0, hu1, fast2Sum53_pow53_one]
  · rw [fastTwoSumRound_three, updatePair_succ, hu0, hu1, fast2Sum53_pow53_one]
  · rw [fastTwoSumRound_three, updatePair_of_ne _ 0 _ (by omega) (by omega), hu2]

private theorem fastTwoSumChain_rem2_fixed (r : ℕ) {v : ℕ → ℝ}
    (hv0 : v 0 = (2 : ℝ) ^ (53 : ℤ)) (hv1 : v 1 = 1) (hv2 : v 2 = 0) :
    fastTwoSumChain 53 3 r v 0 = (2 : ℝ) ^ (53 : ℤ) ∧
      fastTwoSumChain 53 3 r v 1 = 1 ∧
      fastTwoSumChain 53 3 r v 2 = 0 := by
  induction r generalizing v with
  | zero =>
    simp only [fastTwoSumChain_zero]
    exact ⟨hv0, hv1, hv2⟩
  | succ r ih =>
    simp only [fastTwoSumChain_succ]
    have ⟨h0, h1, h2⟩ := fastTwoSumRound_rem2_fixed hv0 hv1 hv2
    exact ih h0 h1 h2

/-- For every round count $r \ge 1$, $\mathrm{RenormBF\text{-}pair}(v, 3, 3, r)$ maps `rem2InputB`
to $(2^{53}, 1, 0)$. -/
theorem rem2_renormBFPair_eq {r : ℕ} (hr : 1 ≤ r) :
    renormBFPair 53 3 3 r rem2InputB 0 = (2 : ℝ) ^ (53 : ℤ) ∧
      renormBFPair 53 3 3 r rem2InputB 1 = 1 ∧
      renormBFPair 53 3 3 r rem2InputB 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [renormBFPair_of_eq, fastTwoSumChain_succ]
  have ⟨hw0, hw1, hw2⟩ := rem2_after_sweep
  have ⟨_, _, hloss⟩ := rem2_fast2Sum_loses_term
  have hu0 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 rem2InputB) 0 = (2 : ℝ) ^ (53 : ℤ) := by
    rw [updatePair_of_ne _ 1 _ (by omega) (by omega), hw0]
  have hu1 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 rem2InputB) 1 = 1 := by
    rw [updatePair_self, hw1, hw2, hloss]
  have hu2 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 rem2InputB) 2 = 0 := by
    rw [updatePair_succ, hw1, hw2, hloss]
  have hr1_0 : fastTwoSumRound 53 3 (vecSumSweep 53 3 rem2InputB) 0 = (2 : ℝ) ^ (53 : ℤ) := by
    rw [fastTwoSumRound_three, updatePair_self, hu0, hu1, fast2Sum53_pow53_one]
  have hr1_1 : fastTwoSumRound 53 3 (vecSumSweep 53 3 rem2InputB) 1 = 1 := by
    rw [fastTwoSumRound_three, updatePair_succ, hu0, hu1, fast2Sum53_pow53_one]
  have hr1_2 : fastTwoSumRound 53 3 (vecSumSweep 53 3 rem2InputB) 2 = 0 := by
    rw [fastTwoSumRound_three, updatePair_of_ne _ 0 _ (by omega) (by omega), hu2]
  exact fastTwoSumChain_rem2_fixed m hr1_0 hr1_1 hr1_2

/-- For every $r \ge 1$, the output of $\mathrm{RenormBF\text{-}pair}(v, 3, 3, r)$ on `rem2InputB`
satisfies the pairwise non-overlap condition `IsNonOverlapping 53 3`, yet fails to preserve the
exact input sum (evaluating to $2^{53} + 1$ instead of $2^{53} + 1 + 2^{-100}$). -/
theorem rem2_nonOverlapping_but_sum_lost {r : ℕ} (hr : 1 ≤ r) :
    IsNonOverlapping 53 3 (renormBFPair 53 3 3 r rem2InputB) ∧
      wordSum 3 (renormBFPair 53 3 3 r rem2InputB) = (2 : ℝ) ^ (53 : ℤ) + 1 ∧
      wordSum 3 (renormBFPair 53 3 3 r rem2InputB) ≠ wordSum 3 rem2InputB := by
  have ⟨hz0, hz1, hz2⟩ := rem2_renormBFPair_eq hr
  have hno : IsNonOverlapping 53 3 (renormBFPair 53 3 3 r rem2InputB) := by
    rw [isNonOverlapping_three_iff, hz0, hz1, hz2]
    constructor
    · rw [binadeUlp_of_ne_zero 53 (by positivity), binadeExponent_zpow_two]
      norm_num
    · rw [binadeUlp_one, machineEps_def]
      norm_num
  have hsum : wordSum 3 (renormBFPair 53 3 3 r rem2InputB) = (2 : ℝ) ^ (53 : ℤ) + 1 := by
    rw [wordSum_three, hz0, hz1, hz2, add_zero]
  refine ⟨hno, hsum, ?_⟩
  rw [hsum, wordSum_three, rem2InputB_zero, rem2InputB_one, rem2InputB_two]
  norm_num

/-! ### Concrete binary64 hexadecimal $K = 3$ comparison -/

/-- Concrete binary64 $K = 3$ input
$(-\mathrm{0x1.b6546d89bfd6ap+3},\ -\mathrm{0x1.d9364cp-52},\ -\mathrm{0x1.f7a8ced70c4fep-51})$
expressed via exact integer significands and powers of $2$:
- `0x1b6546d89bfd6a = 7711179327405418`, scaled by $2^{-49}$,
- `0x1d9364c0000000 = 8324835251847168`, scaled by $2^{-104}$,
- `0x1f7a8ced70c4fe = 8860469975631102`, scaled by $2^{-103}$. -/
noncomputable def sec4dInput : ℕ → ℝ
  | 0 => -(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)
  | 1 => -(8324835251847168 : ℝ) * (2 : ℝ) ^ (-104 : ℤ)
  | 2 => -(8860469975631102 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)
  | _ => 0

@[simp]
theorem sec4dInput_zero :
    sec4dInput 0 = -(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by rfl

@[simp]
theorem sec4dInput_one :
    sec4dInput 1 = -(8324835251847168 : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by rfl

@[simp]
theorem sec4dInput_two :
    sec4dInput 2 = -(8860469975631102 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) := by rfl

private theorem isBinaryFloat_sec4d_v0 :
    IsBinaryFloat 53 (-(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := 3) (m := -7711179327405418) (by norm_num) (by norm_num)
  simpa using h

private theorem isBinaryFloat_sec4d_v1 :
    IsBinaryFloat 53 (-(8324835251847168 : ℝ) * (2 : ℝ) ^ (-104 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := -52) (m := -8324835251847168) (by norm_num) (by norm_num)
  simpa using h

private theorem isBinaryFloat_sec4d_v2 :
    IsBinaryFloat 53 (-(8860469975631102 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := -51) (m := -8860469975631102) (by norm_num) (by norm_num)
  simpa using h

private theorem isBinaryFloat_sec4d_b1 :
    IsBinaryFloat 53 (-(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := -50) (m := -6511443800777343) (by norm_num) (by norm_num)
  simpa using h

private theorem isBinaryFloat_sec4d_w0 :
    IsBinaryFloat 53 (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := 3) (m := -7711179327405419) (by norm_num) (by norm_num)
  simpa using h

private theorem isBinaryFloat_sec4d_w1 :
    IsBinaryFloat 53 ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) := by
  have h := isBinaryFloat53_of_int (e := -51) (m := 4991510907927298) (by norm_num) (by norm_num)
  simpa using h

private theorem sec4d_twoSum_v0_v1 :
    twoSum 53 (sec4dInput 0) (sec4dInput 1) = (sec4dInput 0, sec4dInput 1) := by
  have hrn : rnBinade 53 (sec4dInput 0 + sec4dInput 1) = sec4dInput 0 := by
    have h := rnBinade53_eq_of_abs_lt_half
      (x := sec4dInput 0 + sec4dInput 1) (e := 3) (m := -7711179327405418)
      (by simp only [sec4dInput_zero, sec4dInput_one]; norm_num)
      (by simp only [sec4dInput_zero, sec4dInput_one]; norm_num)
      (by simp only [sec4dInput_zero, sec4dInput_one]; norm_num)
      (by simp only [sec4dInput_zero, sec4dInput_one]; norm_num)
    simpa [sec4dInput_zero] using h
  have hts := twoSum53_eq_of_rn isBinaryFloat_sec4d_v0 isBinaryFloat_sec4d_v1 hrn
  simpa [add_sub_cancel_left] using hts

private theorem sec4d_twoSum_v1_v2 :
    twoSum 53 (sec4dInput 1) (sec4dInput 2) =
      (-(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ), 0) := by
  have hsum : sec4dInput 1 + sec4dInput 2 = -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) := by
    simp only [sec4dInput_one, sec4dInput_two]
    norm_num
  have hrn : rnBinade 53 (sec4dInput 1 + sec4dInput 2) =
      -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) := by
    rw [hsum]
    exact rnBinade_eq_self_of_isBinaryFloat (by omega) isBinaryFloat_sec4d_b1
  have hts := twoSum53_eq_of_rn isBinaryFloat_sec4d_v1 isBinaryFloat_sec4d_v2 hrn
  rw [sec4dInput_one, sec4dInput_two] at hsum ⊢
  rw [hts, hsum, sub_self]

private theorem sec4d_twoSum_v0_b1 :
    twoSum 53 (sec4dInput 0) (-(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ)) =
      (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ),
        (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) := by
  have hrn : rnBinade 53 (sec4dInput 0 + -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ)) =
      -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    have h := rnBinade53_eq_of_abs_lt_half
      (x := sec4dInput 0 + -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ))
      (e := 3) (m := -7711179327405419)
      (by simp only [sec4dInput_zero]; norm_num)
      (by simp only [sec4dInput_zero]; norm_num)
      (by simp only [sec4dInput_zero]; norm_num)
      (by simp only [sec4dInput_zero]; norm_num)
    simpa using h
  have hts := twoSum53_eq_of_rn isBinaryFloat_sec4d_v0 isBinaryFloat_sec4d_b1 hrn
  have herr : sec4dInput 0 + -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) -
      -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) =
      (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) := by
    simp only [sec4dInput_zero]
    norm_num
  rw [sec4dInput_zero] at herr ⊢
  rw [hts, herr]

private theorem sec4d_fast2Sum_w0_w1 :
    fast2Sum 53 (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ))
      ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) =
      (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ),
        (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) := by
  have hew0 : binadeExponent (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) = 3 := by
    rw [binadeExponent_eq_iff (by norm_num)]
    norm_num
  have hew1 : binadeExponent ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) = -51 := by
    rw [binadeExponent_eq_iff (by norm_num)]
    norm_num
  have hrn : rnBinade 53 (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) +
      (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) =
      -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    have h := rnBinade53_eq_of_abs_lt_half
      (x := -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) +
        (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ))
      (e := 3) (m := -7711179327405419)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  have hord : -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) = 0 ∨
      (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) = 0 ∨
      binadeExponent ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) ≤
        binadeExponent (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) := by
    right; right
    rw [hew0, hew1]
    omega
  have hfts := fast2Sum53_eq_of_rn isBinaryFloat_sec4d_w0 isBinaryFloat_sec4d_w1 hord hrn
  simpa [add_sub_cancel_left] using hfts

/-- Exact binary64 comparison on the concrete $K = 3$ hexadecimal input `sec4dInput`:
- all three inputs are IEEE-754 binary64 floats;
- $\mathrm{VecSum3}$ returns $(-\mathrm{0x1.b6546d89bfd6ap+3},\ -\mathrm{0x1.7221fa6b8627fp-50},
  0)$, which preserves the exact sum but violates `IsNonOverlapping 53 3` with non-overlap degree
  in $(1.4458, 1.4459)$;
- $\mathrm{RenormBF\text{-}pair}$ ($r = 1$) returns $(-\mathrm{0x1.b6546d89bfd6bp+3},\
  \mathrm{0x1.1bbc0b28f3b02p-51}, 0)$, which preserves the exact sum and satisfies
  `IsNonOverlapping 53 3` with non-overlap degree in $(0.5541, 0.5542)$. -/
theorem sec4d_vecSum3_vs_renormBFPair :
    IsBinaryFloatVec 53 3 sec4dInput ∧
      vecSumK 53 3 sec4dInput 0 = -(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) ∧
      vecSumK 53 3 sec4dInput 1 = -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) ∧
      vecSumK 53 3 sec4dInput 2 = 0 ∧
      renormBFPair 53 3 3 1 sec4dInput 0 = -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) ∧
      renormBFPair 53 3 3 1 sec4dInput 1 = (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) ∧
      renormBFPair 53 3 3 1 sec4dInput 2 = 0 ∧
      wordSum 3 (vecSumK 53 3 sec4dInput) = wordSum 3 sec4dInput ∧
      wordSum 3 (renormBFPair 53 3 3 1 sec4dInput) = wordSum 3 sec4dInput ∧
      ¬ IsNonOverlapping 53 3 (vecSumK 53 3 sec4dInput) ∧
      (1.4458 : ℝ) < nonOverlapDegree 53 3 (vecSumK 53 3 sec4dInput) ∧
      nonOverlapDegree 53 3 (vecSumK 53 3 sec4dInput) < (1.4459 : ℝ) ∧
      IsNonOverlapping 53 3 (renormBFPair 53 3 3 1 sec4dInput) ∧
      (0.5541 : ℝ) < nonOverlapDegree 53 3 (renormBFPair 53 3 3 1 sec4dInput) ∧
      nonOverlapDegree 53 3 (renormBFPair 53 3 3 1 sec4dInput) < (0.5542 : ℝ) := by
  have hflt : IsBinaryFloatVec 53 3 sec4dInput := by
    rw [isBinaryFloatVec_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact isBinaryFloat_sec4d_v0
    · exact isBinaryFloat_sec4d_v1
    · exact isBinaryFloat_sec4d_v2
  -- Exact evaluation of VecSum3 (top-down: i = 0 then i = 1)
  have hva0 : updatePair (twoSum 53) 0 sec4dInput 0 = sec4dInput 0 := by
    rw [updatePair_self, sec4d_twoSum_v0_v1]
  have hva1 : updatePair (twoSum 53) 0 sec4dInput 1 = sec4dInput 1 := by
    rw [updatePair_succ, sec4d_twoSum_v0_v1]
  have hva2 : updatePair (twoSum 53) 0 sec4dInput 2 = sec4dInput 2 := by
    rw [updatePair_of_ne _ 0 _ (by omega) (by omega)]
  have hvs0 : vecSumK 53 3 sec4dInput 0 = -(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    rw [vecSumK_three, updatePair_of_ne _ 1 _ (by omega) (by omega), hva0, sec4dInput_zero]
  have hvs1 : vecSumK 53 3 sec4dInput 1 = -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) := by
    rw [vecSumK_three, updatePair_self, hva1, hva2, sec4d_twoSum_v1_v2]
  have hvs2 : vecSumK 53 3 sec4dInput 2 = 0 := by
    rw [vecSumK_three, updatePair_succ, hva1, hva2, sec4d_twoSum_v1_v2]
  -- Exact evaluation of RenormBF-pair (n = K = 3, r = 1): Stage (0) then Stage (2)
  have hs0 : updatePair (twoSum 53) 1 sec4dInput 0 = sec4dInput 0 := by
    rw [updatePair_of_ne _ 1 _ (by omega) (by omega)]
  have hs1 : updatePair (twoSum 53) 1 sec4dInput 1 =
      -(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ) := by
    rw [updatePair_self, sec4d_twoSum_v1_v2]
  have hs2 : updatePair (twoSum 53) 1 sec4dInput 2 = 0 := by
    rw [updatePair_succ, sec4d_twoSum_v1_v2]
  have hsw0 : vecSumSweep 53 3 sec4dInput 0 = -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    rw [vecSumSweep_three, updatePair_self, hs0, hs1, sec4d_twoSum_v0_b1]
  have hsw1 : vecSumSweep 53 3 sec4dInput 1 = (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) := by
    rw [vecSumSweep_three, updatePair_succ, hs0, hs1, sec4d_twoSum_v0_b1]
  have hsw2 : vecSumSweep 53 3 sec4dInput 2 = 0 := by
    rw [vecSumSweep_three, updatePair_of_ne _ 0 _ (by omega) (by omega), hs2]
  have hf1 : fast2Sum 53 ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) 0 =
      ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ), 0) :=
    fast2Sum_zero_right_of_isBinaryFloat (by omega) isBinaryFloat_sec4d_w1
  have hrf_u0 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 sec4dInput) 0 =
      -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    rw [updatePair_of_ne _ 1 _ (by omega) (by omega), hsw0]
  have hrf_u1 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 sec4dInput) 1 =
      (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) := by
    rw [updatePair_self, hsw1, hsw2, hf1]
  have hrf_u2 : updatePair (fast2Sum 53) 1 (vecSumSweep 53 3 sec4dInput) 2 = 0 := by
    rw [updatePair_succ, hsw1, hsw2, hf1]
  have hrf0 : renormBFPair 53 3 3 1 sec4dInput 0 =
      -(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ) := by
    rw [renormBFPair_of_eq, fastTwoSumChain_one, fastTwoSumRound_three, updatePair_self,
      hrf_u0, hrf_u1, sec4d_fast2Sum_w0_w1]
  have hrf1 : renormBFPair 53 3 3 1 sec4dInput 1 =
      (4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ) := by
    rw [renormBFPair_of_eq, fastTwoSumChain_one, fastTwoSumRound_three, updatePair_succ,
      hrf_u0, hrf_u1, sec4d_fast2Sum_w0_w1]
  have hrf2 : renormBFPair 53 3 3 1 sec4dInput 2 = 0 := by
    rw [renormBFPair_of_eq, fastTwoSumChain_one, fastTwoSumRound_three,
      updatePair_of_ne _ 0 _ (by omega) (by omega), hrf_u2]
  -- Exact sum preservation
  have hsum_vs : wordSum 3 (vecSumK 53 3 sec4dInput) = wordSum 3 sec4dInput := by
    rw [wordSum_three, wordSum_three, hvs0, hvs1, hvs2, sec4dInput_zero, sec4dInput_one,
      sec4dInput_two]
    norm_num
  have hsum_rf : wordSum 3 (renormBFPair 53 3 3 1 sec4dInput) = wordSum 3 sec4dInput := by
    rw [wordSum_three, wordSum_three, hrf0, hrf1, hrf2, sec4dInput_zero, sec4dInput_one,
      sec4dInput_two]
    norm_num
  -- ULP calculations for leading words
  have hulp_vs : binadeUlp 53 (-(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) =
      (2 : ℝ) ^ (-49 : ℤ) := by
    have he : binadeExponent (-(7711179327405418 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) = 3 := by
      rw [binadeExponent_eq_iff (by norm_num)]
      norm_num
    rw [binadeUlp_of_ne_zero 53 (by norm_num), he]
    norm_num
  have hulp_rf : binadeUlp 53 (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) =
      (2 : ℝ) ^ (-49 : ℤ) := by
    have he : binadeExponent (-(7711179327405419 : ℝ) * (2 : ℝ) ^ (-49 : ℤ)) = 3 := by
      rw [binadeExponent_eq_iff (by norm_num)]
      norm_num
    rw [binadeUlp_of_ne_zero 53 (by norm_num), he]
    norm_num
  have hdeg_vs : nonOverlapDegree 53 3 (vecSumK 53 3 sec4dInput) =
      (6511443800777343 : ℝ) / (2 : ℝ) ^ (52 : ℕ) := by
    rw [nonOverlapDegree_three, hvs0, hvs1, hvs2, pairNonOverlapRatio_zero_right,
      pairNonOverlapRatio_def, hulp_vs]
    have hval : |-(6511443800777343 : ℝ) * (2 : ℝ) ^ (-102 : ℤ)| / ((2 : ℝ) ^ (-49 : ℤ) / 2) =
        (6511443800777343 : ℝ) / (2 : ℝ) ^ (52 : ℕ) := by
      norm_num
    rw [hval, max_eq_left (by positivity)]
  have hdeg_rf : nonOverlapDegree 53 3 (renormBFPair 53 3 3 1 sec4dInput) =
      (4991510907927298 : ℝ) / (2 : ℝ) ^ (53 : ℕ) := by
    rw [nonOverlapDegree_three, hrf0, hrf1, hrf2, pairNonOverlapRatio_zero_right,
      pairNonOverlapRatio_def, hulp_rf]
    have hval : |(4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)| / ((2 : ℝ) ^ (-49 : ℤ) / 2) =
        (4991510907927298 : ℝ) / (2 : ℝ) ^ (53 : ℕ) := by
      norm_num
    rw [hval, max_eq_left (by positivity)]
  have hnot_no_vs : ¬ IsNonOverlapping 53 3 (vecSumK 53 3 sec4dInput) := by
    rw [isNonOverlapping_three_iff, hvs0, hvs1, hulp_vs]
    norm_num
  have hno_rf : IsNonOverlapping 53 3 (renormBFPair 53 3 3 1 sec4dInput) := by
    rw [isNonOverlapping_three_iff, hrf0, hrf1, hrf2, hulp_rf]
    refine ⟨by norm_num, ?_⟩
    have hpos : 0 ≤ binadeUlp 53 ((4991510907927298 : ℝ) * (2 : ℝ) ^ (-103 : ℤ)) :=
      le_of_lt (binadeUlp_pos 53 (by norm_num))
    rw [abs_zero]
    exact div_nonneg hpos (by norm_num)
  refine ⟨hflt, hvs0, hvs1, hvs2, hrf0, hrf1, hrf2, hsum_vs, hsum_rf, hnot_no_vs, ?_, ?_, hno_rf,
    ?_, ?_⟩
  · rw [hdeg_vs]; norm_num
  · rw [hdeg_vs]; norm_num
  · rw [hdeg_rf]; norm_num
  · rw [hdeg_rf]; norm_num

end Papers.arxiv_2609_35844
