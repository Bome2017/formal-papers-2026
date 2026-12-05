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

public import Papers.arxiv_2609_35844.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Lowest-Word Correct-Rounding Obstruction and Section III Counterexample

This module formalizes Section III of Tomonori Kouya, *"A Branch-Free General Renormalization
Scheme for Pair Arithmetic and Its Performance Evaluation"* (`arXiv:2609.35844v1`), under standard
Lean axioms:
- the geometric tail bound from pairwise non-overlap (Equation (5)),
- the sharpness witness showing that pairwise non-overlap with equality does not imply a
  $\frac{1}{2}\mathrm{ulp}(v_{K-1})$ bound on the full discarded tail (Remark 3),
- the exact binary64 ($p = 53$, $K = 2$, $n = 10$) counterexample $\tau = x y + c$ with complete
  sweep trajectory $s = 1, \dots, 7$, fixed-point invariance for all $s \ge 7$, tail-ratio bounds
  $1 + 4.94 \times 10^{-59} < |v_2 + \cdots + v_9| / (\tfrac{1}{2}\mathrm{ulp}(v_1)) <
  1 + 4.95 \times 10^{-59}$, and wrong lowest-word rounding across sweep and round counts, and
- Proposition 2 (`prop_not_correctly_rounded` and `prop_not_correctly_rounded_multiSweep`).

## Main declarations

- `Papers.arxiv_2609_35844.abs_succ_le_unitRoundoff_mul`:
  pairwise non-overlap implies $|v_{j+1}| \le u |v_j|$.
- `Papers.arxiv_2609_35844.abs_tail_word_le_geometric`,
  `Papers.arxiv_2609_35844.abs_tailSum_le_geometric_finite`,
  `Papers.arxiv_2609_35844.abs_tailSum_le_eq_half`:
  geometric tail bound $|v_K + \cdots + v_{n-1}| \le \tfrac{1}{2}\mathrm{ulp}(v_{K-1}) / (1 - u)$.
- `Papers.arxiv_2609_35844.rem3Witness`, `Papers.arxiv_2609_35844.rem3_tail_exceeds_half_ulp`:
  Remark 3 witness satisfying pairwise non-overlap with equality whose discarded tail strictly
  exceeds $\tfrac{1}{2}\mathrm{ulp}(v_{K-1})$.
- `Papers.arxiv_2609_35844.multiSweep`, `Papers.arxiv_2609_35844.multiSweepRenormBFPair`,
  `Papers.arxiv_2609_35844.twoProd`:
  multi-sweep $\mathrm{VecSum}$, multi-sweep $\mathrm{RenormBF\text{-}pair}$, and exact
  $\mathrm{TwoProd}$.
- `Papers.arxiv_2609_35844.sec3X`, `Papers.arxiv_2609_35844.sec3Y`,
  `Papers.arxiv_2609_35844.sec3C`, `Papers.arxiv_2609_35844.sec3Tau`,
  `Papers.arxiv_2609_35844.sec3Input`, `Papers.arxiv_2609_35844.sec3W7`:
  exact binary64 inputs, exact sum $\tau = x y + c$, 10-word EFT expansion, and sweep fixed point.
- `Papers.arxiv_2609_35844.sec3_tail_ratio_bounds`,
  `Papers.arxiv_2609_35844.sec3_counterexample_multiSweep`,
  `Papers.arxiv_2609_35844.sec3_counterexample_twoSweep`,
  `Papers.arxiv_2609_35844.sec3_counterexample_oneSweep`:
  exact verification of the Section III counterexample across all sweep and round counts.
- `Papers.arxiv_2609_35844.prop_not_correctly_rounded`,
  `Papers.arxiv_2609_35844.prop_not_correctly_rounded_multiSweep`:
  Proposition 2.

## Source correspondence

- Equation (5) (, `renorm_pair_arxiv.tex:398-406`):
  `abs_succ_le_unitRoundoff_mul`, `abs_tail_word_le_geometric`,
  `abs_tailSum_le_geometric_finite`, `abs_tailSum_le_eq_half`.
- Remark 3 (`renorm_pair_arxiv.tex:413-419`):
  `rem3Witness`, `rem3_tail_exceeds_half_ulp`.
- Section III counterexample (`renorm_pair_arxiv.tex:421-456`):
  `sec3X`, `sec3Y`, `sec3C`, `sec3Tau`, `sec3Input`, `sec3W7`,
  `multiSweep_sec3Input_of_ge_seven`, `sec3_tail_ratio_bounds`,
  `sec3_counterexample_multiSweep`, `sec3_counterexample_oneSweep`.
- Proposition 2 (, `renorm_pair_arxiv.tex:458-466`):
  `prop_not_correctly_rounded`, `prop_not_correctly_rounded_multiSweep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35844

open FloatingPoint

/-! ### Part 1: Geometric tail bound from pairwise non-overlap (Equation (5)) -/

/-- From pairwise non-overlap $|v_{j+1}| \le \tfrac{1}{2}\mathrm{ulp}(v_j)$ and
$\tfrac{1}{2}\mathrm{ulp}(x) \le u|x|$, adjacent words satisfy $|v_{j+1}| \le u|v_j|$. -/
theorem abs_succ_le_unitRoundoff_mul {p n : ℕ} {v : ℕ → ℝ}
    (hno : IsNonOverlapping p n v) {j : ℕ} (hj : j + 1 < n) :
    |v (j + 1)| ≤ unitRoundoff p * |v j| :=
  le_trans ((isNonOverlapping_iff p n v).mp hno j hj)
    (half_binadeUlp_le_unitRoundoff_mul_abs p (v j))

/-- Geometric decay of discarded tail words under pairwise non-overlap: for $1 \le K \le j < n$,
$|v_j| \le u^{j - K} \cdot \tfrac{1}{2}\mathrm{ulp}(v_{K-1})$. -/
theorem abs_tail_word_le_geometric {p n K : ℕ} {v : ℕ → ℝ}
    (hK : 1 ≤ K) (hno : IsNonOverlapping p n v) {j : ℕ} (hKj : K ≤ j) (hjn : j < n) :
    |v j| ≤ (unitRoundoff p) ^ (j - K) * (binadeUlp p (v (K - 1)) / 2) := by
  induction j, hKj using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hstep := (isNonOverlapping_iff p n v).mp hno (K - 1) (by omega)
    rwa [show K - 1 + 1 = K by omega] at hstep
  | succ m hm ih =>
    have hstep := abs_succ_le_unitRoundoff_mul hno hjn
    have hu : 0 ≤ unitRoundoff p := le_of_lt (unitRoundoff_pos p)
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega)) hu
    calc
      |v (m + 1)| ≤ unitRoundoff p * |v m| := hstep
      _ ≤ unitRoundoff p * ((unitRoundoff p) ^ (m - K) * (binadeUlp p (v (K - 1)) / 2)) := hmul
      _ = (unitRoundoff p) ^ (m + 1 - K) * (binadeUlp p (v (K - 1)) / 2) := by
        rw [show m + 1 - K = (m - K) + 1 by omega, pow_succ']; ring

/-- Finite geometric series bound on the discarded tail sum $\sum_{i=K}^{n-1} v_i$. -/
theorem abs_tailSum_le_geometric_finite {p n K : ℕ} {v : ℕ → ℝ}
    (hK : 1 ≤ K) (hno : IsNonOverlapping p n v) :
    |∑ i ∈ Finset.Ico K n, v i| ≤
      (∑ d ∈ Finset.range (n - K), (unitRoundoff p) ^ d) * (binadeUlp p (v (K - 1)) / 2) := by
  calc
    |∑ i ∈ Finset.Ico K n, v i| ≤ ∑ i ∈ Finset.Ico K n, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Ico K n,
          (unitRoundoff p) ^ (i - K) * (binadeUlp p (v (K - 1)) / 2) := by
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      rw [Finset.mem_Ico] at hi
      exact abs_tail_word_le_geometric hK hno hi.1 hi.2
    _ = (∑ i ∈ Finset.Ico K n, (unitRoundoff p) ^ (i - K)) * (binadeUlp p (v (K - 1)) / 2) := by
      rw [Finset.sum_mul]
    _ = (∑ d ∈ Finset.range (n - K), (unitRoundoff p) ^ d) * (binadeUlp p (v (K - 1)) / 2) := by
      congr 1; rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun d _ ↦ by simp)

private theorem one_sub_mul_geom_sum (u : ℝ) (m : ℕ) :
    (1 - u) * ∑ d ∈ Finset.range m, u ^ d = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem binadeUlp_nonneg (p : ℕ) (x : ℝ) : 0 ≤ binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact le_of_lt (binadeUlp_pos p hx)

/-- **Equation (5) geometric tail bound**: for $p \ge 1$, $1 \le K$, and a pairwise
non-overlapping expansion $v_0, \dots, v_{n-1}$, the discarded tail satisfies
$|v_K + \cdots + v_{n-1}| \le \frac{\frac{1}{2}\mathrm{ulp}(v_{K-1})}{1 - u}$. -/
theorem abs_tailSum_le_eq_half {p n K : ℕ} {v : ℕ → ℝ}
    (hp : 1 ≤ p) (hK : 1 ≤ K) (hno : IsNonOverlapping p n v) :
    |∑ i ∈ Finset.Ico K n, v i| ≤ (binadeUlp p (v (K - 1)) / 2) / (1 - unitRoundoff p) := by
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hu_le : unitRoundoff p ≤ 1 / 2 := unitRoundoff_le_half hp
  have h1u : 0 < 1 - unitRoundoff p := by linarith
  have hgeom : ∑ d ∈ Finset.range (n - K), (unitRoundoff p) ^ d ≤ 1 / (1 - unitRoundoff p) := by
    rw [le_div_iff₀ h1u, mul_comm, one_sub_mul_geom_sum]
    linarith [pow_nonneg (le_of_lt hu_pos) (n - K)]
  have hhalf : 0 ≤ binadeUlp p (v (K - 1)) / 2 := div_nonneg (binadeUlp_nonneg p _) (by norm_num)
  calc
    |∑ i ∈ Finset.Ico K n, v i| ≤
        (∑ d ∈ Finset.range (n - K), (unitRoundoff p) ^ d) * (binadeUlp p (v (K - 1)) / 2) :=
      abs_tailSum_le_geometric_finite hK hno
    _ ≤ (1 / (1 - unitRoundoff p)) * (binadeUlp p (v (K - 1)) / 2) :=
      mul_le_mul_of_nonneg_right hgeom hhalf
    _ = (binadeUlp p (v (K - 1)) / 2) / (1 - unitRoundoff p) := by ring

/-! ### Part 2: Sharpness witness for pairwise non-overlap (Remark 3) -/

/-- Witness array for Remark 3 at precision $p = 53$ and retained length $K \ge 1$:
$v_i = 2^{53(K - 1 - i)}$ for $i \le K - 1$, $v_K = 2^{-53}$, $v_{K+1} = 2^{-106}$, and $0$ for
$i \ge K + 2$. -/
noncomputable def rem3Witness (K : ℕ) (i : ℕ) : ℝ :=
  if i ≤ K - 1 then (2 : ℝ) ^ (53 * ((K - 1 - i : ℕ) : ℤ))
  else if i = K then (2 : ℝ) ^ (-53 : ℤ)
  else if i = K + 1 then (2 : ℝ) ^ (-106 : ℤ)
  else 0

theorem rem3Witness_def (K i : ℕ) :
    rem3Witness K i =
      if i ≤ K - 1 then (2 : ℝ) ^ (53 * ((K - 1 - i : ℕ) : ℤ))
      else if i = K then (2 : ℝ) ^ (-53 : ℤ)
      else if i = K + 1 then (2 : ℝ) ^ (-106 : ℤ)
      else 0 := by rfl

theorem rem3Witness_eq_zpow {K i : ℕ} (hK : 1 ≤ K) (hi : i < K + 2) :
    rem3Witness K i = (2 : ℝ) ^ (53 * (((K - 1 : ℕ) : ℤ) - (i : ℤ))) := by
  rw [rem3Witness_def]
  split_ifs <;> (try omega) <;> (congr 1; omega)

/-- **Remark 3**: for every $K \ge 1$, `rem3Witness K` is a binary64 vector of length $K + 2$ with
$v_{K-1} = 1$, $v_K = 2^{-53}$, and $v_{K+1} = 2^{-106}$ satisfying pairwise non-overlap with
equality at every adjacent index, yet whose discarded tail sum strictly exceeds
$\tfrac{1}{2}\mathrm{ulp}(v_{K-1})$. -/
theorem rem3_tail_exceeds_half_ulp {K : ℕ} (hK : 1 ≤ K) :
    IsBinaryFloatVec 53 (K + 2) (rem3Witness K) ∧
      rem3Witness K (K - 1) = 1 ∧
      rem3Witness K K = (2 : ℝ) ^ (-53 : ℤ) ∧
      rem3Witness K (K + 1) = (2 : ℝ) ^ (-106 : ℤ) ∧
      (∀ j, j + 1 < K + 2 →
        |rem3Witness K (j + 1)| = binadeUlp 53 (rem3Witness K j) / 2) ∧
      IsNonOverlapping 53 (K + 2) (rem3Witness K) ∧
      binadeUlp 53 (rem3Witness K (K - 1)) / 2 < |∑ i ∈ Finset.Ico K (K + 2), rem3Witness K i| := by
  have hflt : IsBinaryFloatVec 53 (K + 2) (rem3Witness K) := by
    rw [isBinaryFloatVec_iff]; intro i hi
    rw [rem3Witness_eq_zpow hK hi]; exact isBinaryFloat_zpow_two (by omega) _
  have hvKm1 : rem3Witness K (K - 1) = 1 := by
    rw [rem3Witness_eq_zpow hK (by omega), sub_self, mul_zero, zpow_zero]
  have hvK : rem3Witness K K = (2 : ℝ) ^ (-53 : ℤ) := by
    rw [rem3Witness_eq_zpow hK (by omega)]; congr 1; omega
  have hvKp1 : rem3Witness K (K + 1) = (2 : ℝ) ^ (-106 : ℤ) := by
    rw [rem3Witness_eq_zpow hK (by omega)]; congr 1; omega
  have heq : ∀ j, j + 1 < K + 2 →
      |rem3Witness K (j + 1)| = binadeUlp 53 (rem3Witness K j) / 2 := by
    intro j hj
    rw [rem3Witness_eq_zpow hK hj, rem3Witness_eq_zpow hK (by omega)]
    set e : ℤ := 53 * (((K - 1 : ℕ) : ℤ) - (j : ℤ))
    have hne : (2 : ℝ) ^ e ≠ 0 := by positivity
    rw [binadeUlp_of_ne_zero 53 hne, binadeExponent_zpow_two,
      abs_of_pos (by positivity :
        (0 : ℝ) < (2 : ℝ) ^ (53 * (((K - 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)))),
      show (2 : ℝ) ^ (e + 1 - ((53 : ℕ) : ℤ)) / 2 = (2 : ℝ) ^ (e - 53) by
        rw [show (e + 1 - ((53 : ℕ) : ℤ)) = (e - 53) + 1 by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring]
    congr 1; dsimp only [e]; omega
  have hno : IsNonOverlapping 53 (K + 2) (rem3Witness K) := by
    rw [isNonOverlapping_iff]; intro j hj; exact le_of_eq (heq j hj)
  have hgt : binadeUlp 53 (rem3Witness K (K - 1)) / 2 <
      |∑ i ∈ Finset.Ico K (K + 2), rem3Witness K i| := by
    have hsum : ∑ i ∈ Finset.Ico K (K + 2), rem3Witness K i =
        rem3Witness K K + rem3Witness K (K + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show K + 2 - K = 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_one]; simp
    rw [hsum, hvKm1, hvK, hvKp1, binadeUlp_one, machineEps_def,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ))]
    norm_num
  exact ⟨hflt, hvKm1, hvK, hvKp1, heq, hno, hgt⟩

/-! ### Part 3: Multi-sweep `RenormBF-pair` and exact `TwoProd` -/

/-- Repeated Stage (0) bottom-up $\mathrm{VecSum}$ sweep: `multiSweep p n s v` applies
`vecSumSweep p n` exactly `s` times to `v`. -/
noncomputable def multiSweep (p n : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, v => v
  | s + 1, v => multiSweep p n s (vecSumSweep p n v)

@[simp] theorem multiSweep_zero (p n : ℕ) (v : ℕ → ℝ) : multiSweep p n 0 v = v := by rfl
@[simp] theorem multiSweep_succ (p n s : ℕ) (v : ℕ → ℝ) :
    multiSweep p n (s + 1) v = multiSweep p n s (vecSumSweep p n v) := by rfl
theorem multiSweep_one (p n : ℕ) (v : ℕ → ℝ) :
    multiSweep p n 1 v = vecSumSweep p n v := by rfl

theorem multiSweep_fixed {p n : ℕ} {v : ℕ → ℝ} (hv : vecSumSweep p n v = v) :
    ∀ s : ℕ, multiSweep p n s v = v
  | 0 => rfl
  | s + 1 => by rw [multiSweep_succ, hv]; exact multiSweep_fixed hv s

theorem multiSweep_add (p n a b : ℕ) (v : ℕ → ℝ) :
    multiSweep p n (a + b) v = multiSweep p n b (multiSweep p n a v) := by
  induction a generalizing v with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, multiSweep_succ, multiSweep_succ, ih]

/-- Multi-sweep variant of Algorithm 1 ($\mathrm{RenormBF\text{-}pair}$): run $s$ Stage (0)
$\mathrm{VecSum}$ sweeps, followed by Stage (1) `tailFold` and Stage (2) $r$-round
`fastTwoSumChain`. At $s = 1$, this coincides with `renormBFPair`. -/
noncomputable def multiSweepRenormBFPair (p n K r s : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fastTwoSumChain p K r (tailFold p n K (multiSweep p n s v))

theorem multiSweepRenormBFPair_def (p n K r s : ℕ) (v : ℕ → ℝ) :
    multiSweepRenormBFPair p n K r s v =
      fastTwoSumChain p K r (tailFold p n K (multiSweep p n s v)) := by rfl

@[simp] theorem multiSweepRenormBFPair_one (p n K r : ℕ) (v : ℕ → ℝ) :
    multiSweepRenormBFPair p n K r 1 v = renormBFPair p n K r v := by
  rw [multiSweepRenormBFPair_def, multiSweep_one, renormBFPair_def]

/-- Exact error-free product transformation $\mathrm{TwoProd}(a, b) = (p, e)$ with
$p = \mathrm{RN}(a b)$ and $e = \mathrm{RN}(a b - p)$. -/
noncomputable def twoProd (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  (rnBinade p (a * b), rnBinade p (a * b - rnBinade p (a * b)))

theorem twoProd_def (p : ℕ) (a b : ℝ) :
    twoProd p a b = (rnBinade p (a * b), rnBinade p (a * b - rnBinade p (a * b))) := by rfl
@[simp] theorem twoProd_fst (p : ℕ) (a b : ℝ) : (twoProd p a b).1 = rnBinade p (a * b) := by rfl
@[simp] theorem twoProd_snd (p : ℕ) (a b : ℝ) :
    (twoProd p a b).2 = rnBinade p (a * b - rnBinade p (a * b)) := by rfl

/-! ### Part 4: Private binary64 rounding and sweep-evaluation helpers -/

private theorem zpow2_eq_nat_mul (a b : ℤ) (k : ℕ) (h : a = (k : ℤ) + b) :
    (2 : ℝ) ^ a = ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ b := by
  rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem zpow2_mul_eq (a b c : ℤ) (k : ℕ) (h : a + b = (k : ℤ) + c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ c := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow2_eq_nat_mul _ _ k h]

private theorem zpow2_half (s : ℤ) : (2 : ℝ) ^ s / 2 = (2 : ℝ) ^ (s - 1) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

private theorem abs_int_mul_zpow (m s : ℤ) :
    |(m : ℝ) * (2 : ℝ) ^ s| = (m.natAbs : ℝ) * (2 : ℝ) ^ s := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s),
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem isBinaryFloat53_mul_zpow (m s : ℤ)
    (hlo : 2 ^ 52 ≤ m.natAbs := by decide) (hhi : m.natAbs < 2 ^ 53 := by decide) :
    IsBinaryFloat 53 ((m : ℝ) * (2 : ℝ) ^ s) := by
  rw [isBinaryFloat_iff]; right
  refine ⟨s + 52, m, hlo, hhi, ?_⟩; congr 1; congr 1; omega

private theorem binadeUlp53_mul_zpow (m s : ℤ)
    (hlo : 2 ^ 52 ≤ m.natAbs) (hhi : m.natAbs < 2 ^ 53) :
    binadeUlp 53 ((m : ℝ) * (2 : ℝ) ^ s) = (2 : ℝ) ^ s := by
  have hne : (m : ℝ) * (2 : ℝ) ^ s ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (by positivity)
  have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ s) = s + 52 := by
    rw [binadeExponent_eq_iff hne, abs_int_mul_zpow,
      zpow2_eq_nat_mul (s + 52) s 52 (by omega),
      zpow2_eq_nat_mul (s + 52 + 1) s 53 (by omega)]
    exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (by positivity),
      mul_lt_mul_of_pos_right (by exact_mod_cast hhi) (by positivity)⟩
  rw [binadeUlp_of_ne_zero 53 hne, hexp]; congr 1; omega

private theorem binadeExponent_of_abs_sub_le (x : ℝ) (m s : ℤ)
    (hlo : 2 ^ 52 < m.natAbs) (hhi : m.natAbs < 2 ^ 53)
    (herr : |x - (m : ℝ) * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (s - 1)) :
    x ≠ 0 ∧ binadeExponent x = s + 52 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have herr' : |x - (m : ℝ) * (2 : ℝ) ^ s| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ s := by
    calc |x - (m : ℝ) * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (s - 1) := herr
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ s := by rw [← zpow2_half]; ring
  have hloR : ((2 ^ 52 : ℕ) : ℝ) + 1 ≤ (m.natAbs : ℝ) := by
    exact_mod_cast (show 2 ^ 52 + 1 ≤ m.natAbs from hlo)
  have hhiR : (m.natAbs : ℝ) + 1 ≤ ((2 ^ 53 : ℕ) : ℝ) := by
    exact_mod_cast (show m.natAbs + 1 ≤ 2 ^ 53 from hhi)
  have htri1 : (m.natAbs : ℝ) * (2 : ℝ) ^ s - |x - (m : ℝ) * (2 : ℝ) ^ s| ≤ |x| := by
    have := abs_sub_abs_le_abs_sub ((m : ℝ) * (2 : ℝ) ^ s) x
    rw [abs_sub_comm, abs_int_mul_zpow] at this; linarith
  have htri2 : |x| ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ s + |x - (m : ℝ) * (2 : ℝ) ^ s| := by
    have := abs_add_le ((m : ℝ) * (2 : ℝ) ^ s) (x - (m : ℝ) * (2 : ℝ) ^ s)
    rw [add_sub_cancel, abs_int_mul_zpow] at this; exact this
  have hge : (2 : ℝ) ^ (s + 52) ≤ |x| := by
    rw [zpow2_eq_nat_mul (s + 52) s 52 (by omega)]
    have hstep : ((2 ^ 52 : ℕ) : ℝ) ≤ (m.natAbs : ℝ) - 1 / 2 := by
      rw [le_sub_iff_add_le]
      exact le_trans (add_le_add_right (by norm_num : (1 / 2 : ℝ) ≤ 1) _) hloR
    calc ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ s
        ≤ ((m.natAbs : ℝ) - 1 / 2) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hstep (le_of_lt h2pos)
      _ = (m.natAbs : ℝ) * (2 : ℝ) ^ s - (1 / 2 : ℝ) * (2 : ℝ) ^ s := by ring
      _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ s - |x - (m : ℝ) * (2 : ℝ) ^ s| := by linarith only [herr']
      _ ≤ |x| := htri1
  have hlt : |x| < (2 : ℝ) ^ (s + 52 + 1) := by
    rw [zpow2_eq_nat_mul (s + 52 + 1) s 53 (by omega)]
    have hstep : (m.natAbs : ℝ) + 1 / 2 < ((2 ^ 53 : ℕ) : ℝ) :=
      lt_of_lt_of_le (add_lt_add_right (by norm_num : (1 / 2 : ℝ) < 1) _) hhiR
    calc |x| ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ s + |x - (m : ℝ) * (2 : ℝ) ^ s| := htri2
      _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ s + (1 / 2 : ℝ) * (2 : ℝ) ^ s := by linarith only [herr']
      _ = ((m.natAbs : ℝ) + 1 / 2) * (2 : ℝ) ^ s := by ring
      _ < ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ s := mul_lt_mul_of_pos_right hstep h2pos
  have hxne : x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hge
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (s + 52) by positivity]
  exact ⟨hxne, (binadeExponent_eq_iff hxne).mpr ⟨hge, hlt⟩⟩

private theorem rnBinade53_eq_of_abs_sub_lt (x : ℝ) (m s : ℤ)
    (hlo : 2 ^ 52 < m.natAbs) (hhi : m.natAbs < 2 ^ 53)
    (herr : |x - (m : ℝ) * (2 : ℝ) ^ s| < (2 : ℝ) ^ (s - 1)) :
    rnBinade 53 x = (m : ℝ) * (2 : ℝ) ^ s := by
  obtain ⟨hxne, hexp⟩ := binadeExponent_of_abs_sub_le x m s hlo hhi (le_of_lt herr)
  have hulp : binadeUlp 53 x = (2 : ℝ) ^ s := by
    rw [binadeUlp_of_ne_zero 53 hxne, hexp]; congr 1; omega
  rw [rnBinade_of_ne_zero 53 hxne, hulp]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hdiff : |x / (2 : ℝ) ^ s - (m : ℝ)| < 1 / 2 := by
    rw [show x / (2 : ℝ) ^ s - (m : ℝ) = (x - (m : ℝ) * (2 : ℝ) ^ s) / (2 : ℝ) ^ s by field_simp,
      abs_div, abs_of_pos h2pos, div_lt_iff₀ h2pos]
    linarith [zpow2_half s]
  rw [roundEven_eq_of_abs_sub_lt_half hdiff]

private theorem rnBinade53_eq_of_even_of_abs_sub_le (x : ℝ) (m s : ℤ)
    (heven : Even m) (hlo : 2 ^ 52 < m.natAbs) (hhi : m.natAbs < 2 ^ 53)
    (herr : |x - (m : ℝ) * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (s - 1)) :
    rnBinade 53 x = (m : ℝ) * (2 : ℝ) ^ s := by
  obtain ⟨hxne, hexp⟩ := binadeExponent_of_abs_sub_le x m s hlo hhi herr
  have hulp : binadeUlp 53 x = (2 : ℝ) ^ s := by
    rw [binadeUlp_of_ne_zero 53 hxne, hexp]; congr 1; omega
  rw [rnBinade_of_ne_zero 53 hxne, hulp]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hdiff : |x / (2 : ℝ) ^ s - (m : ℝ)| ≤ 1 / 2 := by
    rw [show x / (2 : ℝ) ^ s - (m : ℝ) = (x - (m : ℝ) * (2 : ℝ) ^ s) / (2 : ℝ) ^ s by field_simp,
      abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos]
    linarith [zpow2_half s]
  rw [roundEven_eq_of_even_of_abs_sub_le_half heven hdiff]

private theorem rnBinade53_zpow_add_of_nonneg_lt (e : ℤ) (δ : ℝ)
    (h0 : 0 ≤ δ) (hδ : δ < (2 : ℝ) ^ (e - 53)) :
    rnBinade 53 ((2 : ℝ) ^ e + δ) = (2 : ℝ) ^ e := by
  have hmul : (2 : ℝ) ^ e + δ = (1 + δ * (2 : ℝ) ^ (-e)) * (2 : ℝ) ^ e := by
    rw [add_mul, one_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, mul_one]
  rw [hmul, rnBinade_mul_zpow_two, rnBinade_one_add_eq_one_of_le (p := 53) (by omega), one_mul]
  · positivity
  · rw [unitRoundoff_def]
    calc δ * (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (e - 53) * (2 : ℝ) ^ (-e) :=
          mul_le_mul_of_nonneg_right (le_of_lt hδ) (by positivity)
      _ = (2 : ℝ) ^ (-((53 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega

private theorem abs_mul_zpow_lt_zpow (m s t : ℤ)
    (hhi : m.natAbs < 2 ^ 53) (hst : s + 53 ≤ t) :
    |(m : ℝ) * (2 : ℝ) ^ s| < (2 : ℝ) ^ t := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hhiR : (m.natAbs : ℝ) < ((2 ^ 53 : ℕ) : ℝ) := by exact_mod_cast hhi
  calc |(m : ℝ) * (2 : ℝ) ^ s| = (m.natAbs : ℝ) * (2 : ℝ) ^ s := abs_int_mul_zpow m s
    _ < ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ s := mul_lt_mul_of_pos_right hhiR h2pos
    _ = (2 : ℝ) ^ (s + 53) := (zpow2_eq_nat_mul (s + 53) s 53 (by omega)).symm
    _ ≤ (2 : ℝ) ^ t := zpow_le_zpow_right₀ (by norm_num) hst

private theorem absR {m₁ s₁ m₂ s₂ : ℤ}
    (hlo₁ : 2 ^ 52 < m₁.natAbs := by decide) (hhi₁ : m₁.natAbs < 2 ^ 53 := by decide)
    (hhi₂ : m₂.natAbs < 2 ^ 53 := by decide) (hgap : s₂ + 54 ≤ s₁ := by omega) :
    rnBinade 53 ((m₁ : ℝ) * (2 : ℝ) ^ s₁ + (m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      (m₁ : ℝ) * (2 : ℝ) ^ s₁ := by
  refine rnBinade53_eq_of_abs_sub_lt _ m₁ s₁ hlo₁ hhi₁ ?_
  rw [add_sub_cancel_left]
  exact abs_mul_zpow_lt_zpow m₂ s₂ (s₁ - 1) hhi₂ (by omega)

private theorem absL {m₁ s₁ m₂ s₂ : ℤ}
    (hhi₁ : m₁.natAbs < 2 ^ 53 := by decide)
    (hlo₂ : 2 ^ 52 < m₂.natAbs := by decide) (hhi₂ : m₂.natAbs < 2 ^ 53 := by decide)
    (hgap : s₁ + 54 ≤ s₂ := by omega) :
    rnBinade 53 ((m₁ : ℝ) * (2 : ℝ) ^ s₁ + (m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      (m₂ : ℝ) * (2 : ℝ) ^ s₂ := by
  rw [add_comm]; exact absR hlo₂ hhi₂ hhi₁ hgap

private theorem twoSum53_eq_of_rnBinade {a b s e : ℝ}
    (ha : IsBinaryFloat 53 a) (hb : IsBinaryFloat 53 b)
    (hs : rnBinade 53 (a + b) = s) (he : a + b - s = e) :
    twoSum 53 a b = (s, e) := by
  have hex := twoSum_exact (p := 53) (by omega) ha hb
  exact Prod.ext (by rw [twoSum_fst, hs]) (by rw [hex.2.1, twoSum_fst, hs, he])

private theorem twoSum53_keep {a b : ℝ}
    (ha : IsBinaryFloat 53 a) (hb : IsBinaryFloat 53 b)
    (hs : rnBinade 53 (a + b) = a) : twoSum 53 a b = (a, b) :=
  twoSum53_eq_of_rnBinade ha hb hs (by ring)

private theorem twoSum53_swap {a b : ℝ}
    (ha : IsBinaryFloat 53 a) (hb : IsBinaryFloat 53 b)
    (hs : rnBinade 53 (a + b) = b) : twoSum 53 a b = (b, a) :=
  twoSum53_eq_of_rnBinade ha hb hs (by ring)

private theorem keepM {m₁ s₁ m₂ s₂ : ℤ}
    (hlo₁ : 2 ^ 52 < m₁.natAbs := by decide) (hhi₁ : m₁.natAbs < 2 ^ 53 := by decide)
    (hlo₂ : 2 ^ 52 ≤ m₂.natAbs := by decide) (hhi₂ : m₂.natAbs < 2 ^ 53 := by decide)
    (hgap : s₂ + 54 ≤ s₁ := by omega) :
    twoSum 53 ((m₁ : ℝ) * (2 : ℝ) ^ s₁) ((m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      ((m₁ : ℝ) * (2 : ℝ) ^ s₁, (m₂ : ℝ) * (2 : ℝ) ^ s₂) :=
  twoSum53_keep (isBinaryFloat53_mul_zpow m₁ s₁ (by omega) hhi₁)
    (isBinaryFloat53_mul_zpow m₂ s₂ hlo₂ hhi₂) (absR hlo₁ hhi₁ hhi₂ hgap)

private theorem swapM {m₁ s₁ m₂ s₂ : ℤ}
    (hlo₁ : 2 ^ 52 ≤ m₁.natAbs := by decide) (hhi₁ : m₁.natAbs < 2 ^ 53 := by decide)
    (hlo₂ : 2 ^ 52 < m₂.natAbs := by decide) (hhi₂ : m₂.natAbs < 2 ^ 53 := by decide)
    (hgap : s₁ + 54 ≤ s₂ := by omega) :
    twoSum 53 ((m₁ : ℝ) * (2 : ℝ) ^ s₁) ((m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      ((m₂ : ℝ) * (2 : ℝ) ^ s₂, (m₁ : ℝ) * (2 : ℝ) ^ s₁) :=
  twoSum53_swap (isBinaryFloat53_mul_zpow m₁ s₁ hlo₁ hhi₁)
    (isBinaryFloat53_mul_zpow m₂ s₂ (by omega) hhi₂) (absL hhi₁ hlo₂ hhi₂ hgap)

private theorem twoSum53_cancel {a : ℝ} (ha : IsBinaryFloat 53 a) :
    twoSum 53 (-a) a = (0, 0) :=
  twoSum53_eq_of_rnBinade ha.neg ha (by simp) (by ring)

private theorem fast2Sum53_keep {a b : ℝ}
    (hb : IsBinaryFloat 53 b) (hs : rnBinade 53 (a + b) = a) :
    fast2Sum 53 a b = (a, b) := by
  rw [fast2Sum_def, hs, sub_self, rnBinade_zero, sub_zero,
    rnBinade_eq_self_of_isBinaryFloat (by omega) hb]

private theorem fastTwoSumChain_two_fixed {p : ℕ} {v : ℕ → ℝ}
    (h : fast2Sum p (v 0) (v 1) = (v 0, v 1)) :
    ∀ r : ℕ, fastTwoSumChain p 2 r v = v := by
  have hstep : fastTwoSumRound p 2 v = v := by
    funext j; rw [fastTwoSumRound_two, updatePair_def]
    split_ifs with h1 h2
    · subst h1; simp [h]
    · subst h2; simp [h]
    · rfl
  intro r
  induction r with
  | zero => exact fastTwoSumChain_zero p 2 v
  | succ r ih => rw [fastTwoSumChain_succ, hstep, ih]

private theorem sweepDown_updatePair_eval {f : ℝ → ℝ → ℝ × ℝ} :
    ∀ (k : ℕ) (v t w : ℕ → ℝ),
      (∀ i < k, f (v i) (t (i + 1)) = (t i, w (i + 1))) →
      t k = v k →
      w 0 = t 0 →
      (∀ j, k < j → w j = v j) →
      sweepDown (updatePair f) k v = w
  | 0, v, t, w, _, htk, hw0, hgt => by
    rw [sweepDown_zero]; funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hw0, htk]
    · exact (hgt j hj).symm
  | k + 1, v, t, w, hstep, htk, hw0, hgt => by
    rw [sweepDown_succ]
    have hk := hstep k (Nat.lt_succ_self k)
    rw [htk] at hk
    refine sweepDown_updatePair_eval k (updatePair f k v) t w ?_ ?_ hw0 ?_
    · intro i hi
      rw [updatePair_of_ne f k v (by omega) (by omega)]
      exact hstep i (Nat.lt_succ_of_lt hi)
    · rw [updatePair_self, hk]
    · intro j hj
      by_cases hjk : j = k + 1
      · subst hjk; rw [updatePair_succ, hk]
      · rw [updatePair_of_ne f k v (by omega) hjk]; exact hgt j (by omega)

private theorem tailFoldRun_ten_seven_eq {p : ℕ} {w : ℕ → ℝ}
    (t1 t2 t3 t4 t5 t6 t7 : ℝ)
    (h1 : rnBinade p (w 9 + w 8) = t1) (h2 : rnBinade p (t1 + w 7) = t2)
    (h3 : rnBinade p (t2 + w 6) = t3) (h4 : rnBinade p (t3 + w 5) = t4)
    (h5 : rnBinade p (t4 + w 4) = t5) (h6 : rnBinade p (t5 + w 3) = t6)
    (h7 : rnBinade p (t6 + w 2) = t7) :
    tailFoldRun p 10 w 7 = t7 := by
  simp only [tailFoldRun_succ, tailFoldRun_zero]; rw [h1, h2, h3, h4, h5, h6, h7]

/-! ### Part 5: Section III exact `K = 2, n = 10` hex counterexample -/

/-- Double-word input $x = (\mathrm{-0x1.cdc2df1bbe8b7p+20},\ \mathrm{0x1.4e86b2fb73eeap-282})$
of the Section III counterexample. -/
noncomputable def sec3X : ℕ → ℝ
  | 0 => (-8123389235161271 : ℤ) * (2 : ℝ) ^ (-32 : ℤ)
  | 1 => (5885046593896170 : ℤ) * (2 : ℝ) ^ (-334 : ℤ)
  | _ => 0

/-- Double-word input $y = (\mathrm{0x1.9eec2b8d61b11p+12},\ \mathrm{0x1.e6a17ec1b3876p-286})$
of the Section III counterexample. -/
noncomputable def sec3Y : ℕ → ℝ
  | 0 => (7299394509871889 : ℤ) * (2 : ℝ) ^ (-40 : ℤ)
  | 1 => (8560900279318646 : ℤ) * (2 : ℝ) ^ (-338 : ℤ)
  | _ => 0

/-- Double-word input $c = (\mathrm{0x1.76359181a5defp+33},\ \mathrm{0x1.42d23dfff824ep-21})$
of the Section III counterexample. -/
noncomputable def sec3C : ℕ → ℝ
  | 0 => (6583158771965423 : ℤ) * (2 : ℝ) ^ (-19 : ℤ)
  | 1 => (5679131639382606 : ℤ) * (2 : ℝ) ^ (-73 : ℤ)
  | _ => 0

@[simp] theorem sec3X_zero : sec3X 0 = (-8123389235161271 : ℤ) * (2 : ℝ) ^ (-32 : ℤ) := by rfl
@[simp] theorem sec3X_one : sec3X 1 = (5885046593896170 : ℤ) * (2 : ℝ) ^ (-334 : ℤ) := by rfl
@[simp] theorem sec3Y_zero : sec3Y 0 = (7299394509871889 : ℤ) * (2 : ℝ) ^ (-40 : ℤ) := by rfl
@[simp] theorem sec3Y_one : sec3Y 1 = (8560900279318646 : ℤ) * (2 : ℝ) ^ (-338 : ℤ) := by rfl
@[simp] theorem sec3C_zero : sec3C 0 = (6583158771965423 : ℤ) * (2 : ℝ) ^ (-19 : ℤ) := by rfl
@[simp] theorem sec3C_one : sec3C 1 = (5679131639382606 : ℤ) * (2 : ℝ) ^ (-73 : ℤ) := by rfl

/-- Exact target value $\tau = (x_0 + x_1)(y_0 + y_1) + (c_0 + c_1)$ of the Section III
counterexample. -/
noncomputable def sec3Tau : ℝ :=
  (sec3X 0 + sec3X 1) * (sec3Y 0 + sec3Y 1) + (sec3C 0 + sec3C 1)

theorem sec3Tau_def :
    sec3Tau = (sec3X 0 + sec3X 1) * (sec3Y 0 + sec3Y 1) + (sec3C 0 + sec3C 1) := by rfl

/-- Exact 10-word EFT expansion
$[p_{00}, e_{00}, p_{01}, e_{01}, p_{10}, e_{10}, p_{11}, e_{11}, c_0, c_1]$
of $\tau = x y + c$ formed by applying `twoProd 53` to all four partial products $x_i y_j$. -/
noncomputable def sec3Input : ℕ → ℝ
  | 0 => (twoProd 53 (sec3X 0) (sec3Y 0)).1
  | 1 => (twoProd 53 (sec3X 0) (sec3Y 0)).2
  | 2 => (twoProd 53 (sec3X 0) (sec3Y 1)).1
  | 3 => (twoProd 53 (sec3X 0) (sec3Y 1)).2
  | 4 => (twoProd 53 (sec3X 1) (sec3Y 0)).1
  | 5 => (twoProd 53 (sec3X 1) (sec3Y 0)).2
  | 6 => (twoProd 53 (sec3X 1) (sec3Y 1)).1
  | 7 => (twoProd 53 (sec3X 1) (sec3Y 1)).2
  | 8 => sec3C 0
  | 9 => sec3C 1
  | _ => 0

/-- Exact leading word $z_0 = \mathrm{-0x1.a5f00c4bdcb4dp-265}$ of the Section III
counterexample. -/
noncomputable def sec3ExpectedZ0 : ℝ := (-7422806299888461 : ℤ) * (2 : ℝ) ^ (-317 : ℤ)

/-- Incorrectly rounded lowest word $z_1 = \mathrm{0x1.c9c513651457ap-320}$ produced after
$s \ge 3$ sweeps of the Section III counterexample. -/
noncomputable def sec3WrongZ1 : ℝ := (8053171965478266 : ℤ) * (2 : ℝ) ^ (-372 : ℤ)

/-- Correctly rounded lowest word $\mathrm{RN}(\tau - z_0) = \mathrm{0x1.c9c513651457bp-320}$
of the Section III counterexample. -/
noncomputable def sec3CorrectZ1 : ℝ := (8053171965478267 : ℤ) * (2 : ℝ) ^ (-372 : ℤ)

theorem sec3ExpectedZ0_def :
    sec3ExpectedZ0 = (-7422806299888461 : ℤ) * (2 : ℝ) ^ (-317 : ℤ) := by rfl
theorem sec3WrongZ1_def :
    sec3WrongZ1 = (8053171965478266 : ℤ) * (2 : ℝ) ^ (-372 : ℤ) := by rfl
theorem sec3CorrectZ1_def :
    sec3CorrectZ1 = (8053171965478267 : ℤ) * (2 : ℝ) ^ (-372 : ℤ) := by rfl

/-- The double-word inputs `sec3X`, `sec3Y`, and `sec3C` are non-overlapping binary64
double-words. -/
theorem sec3_inputs_valid :
    IsBinaryFloatVec 53 2 sec3X ∧ IsNonOverlapping 53 2 sec3X ∧
      IsBinaryFloatVec 53 2 sec3Y ∧ IsNonOverlapping 53 2 sec3Y ∧
      IsBinaryFloatVec 53 2 sec3C ∧ IsNonOverlapping 53 2 sec3C := by
  have hfltX : IsBinaryFloatVec 53 2 sec3X := by
    rw [isBinaryFloatVec_iff]; intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      exact isBinaryFloat53_mul_zpow _ _
  have hfltY : IsBinaryFloatVec 53 2 sec3Y := by
    rw [isBinaryFloatVec_iff]; intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      exact isBinaryFloat53_mul_zpow _ _
  have hfltC : IsBinaryFloatVec 53 2 sec3C := by
    rw [isBinaryFloatVec_iff]; intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      exact isBinaryFloat53_mul_zpow _ _
  have hnoX : IsNonOverlapping 53 2 sec3X := by
    rw [isNonOverlapping_two_iff, sec3X_zero, sec3X_one,
      binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
    exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
  have hnoY : IsNonOverlapping 53 2 sec3Y := by
    rw [isNonOverlapping_two_iff, sec3Y_zero, sec3Y_one,
      binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
    exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
  have hnoC : IsNonOverlapping 53 2 sec3C := by
    rw [isNonOverlapping_two_iff, sec3C_zero, sec3C_one,
      binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
    exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
  exact ⟨hfltX, hnoX, hfltY, hnoY, hfltC, hnoC⟩

private noncomputable def vC0 : ℝ := (6583158771965423 : ℤ) * (2 : ℝ) ^ (-19 : ℤ)
private noncomputable def vC1 : ℝ := (5679131639382606 : ℤ) * (2 : ℝ) ^ (-73 : ℤ)
private noncomputable def vP01 : ℝ := (-7720882285989351 : ℤ) * (2 : ℝ) ^ (-317 : ℤ)
private noncomputable def vE01 : ℝ := (7943528671268504 : ℤ) * (2 : ℝ) ^ (-372 : ℤ)
private noncomputable def vP10 : ℝ := (4769215777614240 : ℤ) * (2 : ℝ) ^ (-321 : ℤ)
private noncomputable def vE10 : ℝ := (7017170829424800 : ℤ) * (2 : ℝ) ^ (-378 : ℤ)
private noncomputable def vP11 : ℝ := (5593447597261766 : ℤ) * (2 : ℝ) ^ (-619 : ℤ)
private noncomputable def vE11 : ℝ := (-6145845371052104 : ℤ) * (2 : ℝ) ^ (-673 : ℤ)
private noncomputable def vS35 : ℝ := (4769215777614244 : ℤ) * (2 : ℝ) ^ (-321 : ℤ)
private noncomputable def vE35 : ℝ := (-8509364667779904 : ℤ) * (2 : ℝ) ^ (-375 : ℤ)
private noncomputable def vS46 : ℝ := (-7632218314101804 : ℤ) * (2 : ℝ) ^ (-375 : ℤ)
private noncomputable def vH319 : ℝ := (2 : ℝ) ^ (-319 : ℤ)
private noncomputable def vH373 : ℝ := (2 : ℝ) ^ (-373 : ℤ)

private theorem flt_vC0 : IsBinaryFloat 53 vC0 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vC1 : IsBinaryFloat 53 vC1 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vP01 : IsBinaryFloat 53 vP01 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vE01 : IsBinaryFloat 53 vE01 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vP10 : IsBinaryFloat 53 vP10 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vE10 : IsBinaryFloat 53 vE10 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vP11 : IsBinaryFloat 53 vP11 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vE11 : IsBinaryFloat 53 vE11 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vE35 : IsBinaryFloat 53 vE35 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vS35 : IsBinaryFloat 53 vS35 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vS46 : IsBinaryFloat 53 vS46 := isBinaryFloat53_mul_zpow _ _
private theorem flt_z0 : IsBinaryFloat 53 sec3ExpectedZ0 := isBinaryFloat53_mul_zpow _ _
private theorem flt_z1w : IsBinaryFloat 53 sec3WrongZ1 := isBinaryFloat53_mul_zpow _ _
private theorem flt_vH319 : IsBinaryFloat 53 vH319 := isBinaryFloat_zpow_two (by omega) (-319)
private theorem flt_vH373 : IsBinaryFloat 53 vH373 := isBinaryFloat_zpow_two (by omega) (-373)

private theorem prod_eq_split (m₁ s₁ m₂ s₂ ms ss me se : ℤ) (k₁ k₂ : ℕ)
    (hk₁ : s₁ + s₂ = (k₁ : ℤ) + se) (hk₂ : ss = (k₂ : ℤ) + se)
    (hz : (m₁ : ℝ) * (m₂ : ℝ) * ((2 ^ k₁ : ℕ) : ℝ) =
      (ms : ℝ) * ((2 ^ k₂ : ℕ) : ℝ) + (me : ℝ)) :
    ((m₁ : ℝ) * (2 : ℝ) ^ s₁) * ((m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      (ms : ℝ) * (2 : ℝ) ^ ss + (me : ℝ) * (2 : ℝ) ^ se := by
  calc ((m₁ : ℝ) * (2 : ℝ) ^ s₁) * ((m₂ : ℝ) * (2 : ℝ) ^ s₂)
      = (m₁ : ℝ) * (m₂ : ℝ) * ((2 : ℝ) ^ s₁ * (2 : ℝ) ^ s₂) := by ring
    _ = (m₁ : ℝ) * (m₂ : ℝ) * (((2 ^ k₁ : ℕ) : ℝ) * (2 : ℝ) ^ se) := by
        rw [zpow2_mul_eq s₁ s₂ se k₁ hk₁]
    _ = (ms : ℝ) * (((2 ^ k₂ : ℕ) : ℝ) * (2 : ℝ) ^ se) + (me : ℝ) * (2 : ℝ) ^ se := by
        linear_combination hz * (2 : ℝ) ^ se
    _ = (ms : ℝ) * (2 : ℝ) ^ ss + (me : ℝ) * (2 : ℝ) ^ se := by
        rw [← zpow2_eq_nat_mul ss se k₂ hk₂]

private theorem twoProd_exact_helper (m₁ s₁ m₂ s₂ ms ss me se : ℤ)
    (hlo_s : 2 ^ 52 < ms.natAbs := by decide) (hhi_s : ms.natAbs < 2 ^ 53 := by decide)
    (hlo_e : 2 ^ 52 ≤ me.natAbs := by decide) (hhi_e : me.natAbs < 2 ^ 53 := by decide)
    (hgap : se + 54 ≤ ss := by omega)
    (hprod : ((m₁ : ℝ) * (2 : ℝ) ^ s₁) * ((m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      (ms : ℝ) * (2 : ℝ) ^ ss + (me : ℝ) * (2 : ℝ) ^ se) :
    twoProd 53 ((m₁ : ℝ) * (2 : ℝ) ^ s₁) ((m₂ : ℝ) * (2 : ℝ) ^ s₂) =
      ((ms : ℝ) * (2 : ℝ) ^ ss, (me : ℝ) * (2 : ℝ) ^ se) := by
  have hs : rnBinade 53 (((m₁ : ℝ) * (2 : ℝ) ^ s₁) * ((m₂ : ℝ) * (2 : ℝ) ^ s₂)) =
      (ms : ℝ) * (2 : ℝ) ^ ss := by rw [hprod]; exact absR hlo_s hhi_s hhi_e hgap
  rw [twoProd_def, hs, show ((m₁ : ℝ) * (2 : ℝ) ^ s₁) * ((m₂ : ℝ) * (2 : ℝ) ^ s₂) -
      (ms : ℝ) * (2 : ℝ) ^ ss = (me : ℝ) * (2 : ℝ) ^ se by linarith,
    rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat53_mul_zpow me se hlo_e hhi_e)]

private theorem prod_00 : sec3X 0 * sec3Y 0 = -vC0 + -vC1 := by
  rw [sec3X_zero, sec3Y_zero,
    show -vC0 = ((-6583158771965423 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) by simp [vC0],
    show -vC1 = ((-5679131639382606 : ℤ) : ℝ) * (2 : ℝ) ^ (-73 : ℤ) by simp [vC1]]
  exact prod_eq_split _ _ _ _ _ _ _ _ 1 54 (by omega) (by omega) (by norm_num)

private theorem prod_01 : sec3X 0 * sec3Y 1 = vP01 + vE01 :=
  prod_eq_split _ _ _ _ _ _ _ _ 2 55 (by omega) (by omega) (by norm_num)

private theorem prod_10 : sec3X 1 * sec3Y 0 = vP10 + vE10 :=
  prod_eq_split _ _ _ _ _ _ _ _ 4 57 (by omega) (by omega) (by norm_num)

private theorem prod_11 : sec3X 1 * sec3Y 1 = vP11 + vE11 :=
  prod_eq_split _ _ _ _ _ _ _ _ 1 54 (by omega) (by omega) (by norm_num)

private theorem sec3Input_vals :
    sec3Input 0 = -vC0 ∧ sec3Input 1 = -vC1 ∧ sec3Input 2 = vP01 ∧ sec3Input 3 = vE01 ∧
      sec3Input 4 = vP10 ∧ sec3Input 5 = vE10 ∧ sec3Input 6 = vP11 ∧ sec3Input 7 = vE11 ∧
      sec3Input 8 = vC0 ∧ sec3Input 9 = vC1 ∧ ∀ j, 10 ≤ j → sec3Input j = 0 := by
  have tp00 : twoProd 53 (sec3X 0) (sec3Y 0) = (-vC0, -vC1) := by
    have h0 : -vC0 = ((-6583158771965423 : ℤ) : ℝ) * (2 : ℝ) ^ (-19 : ℤ) := by simp [vC0]
    have h1 : -vC1 = ((-5679131639382606 : ℤ) : ℝ) * (2 : ℝ) ^ (-73 : ℤ) := by simp [vC1]
    rw [sec3X_zero, sec3Y_zero, h0, h1]
    exact twoProd_exact_helper _ _ _ _ _ _ _ _ (hprod := by rw [← h0, ← h1]; exact prod_00)
  have tp01 : twoProd 53 (sec3X 0) (sec3Y 1) = (vP01, vE01) :=
    twoProd_exact_helper _ _ _ _ _ _ _ _ (hprod := prod_01)
  have tp10 : twoProd 53 (sec3X 1) (sec3Y 0) = (vP10, vE10) :=
    twoProd_exact_helper _ _ _ _ _ _ _ _ (hprod := prod_10)
  have tp11 : twoProd 53 (sec3X 1) (sec3Y 1) = (vP11, vE11) :=
    twoProd_exact_helper _ _ _ _ _ _ _ _ (hprod := prod_11)
  refine ⟨by change (twoProd 53 _ _).1 = _; rw [tp00],
    by change (twoProd 53 _ _).2 = _; rw [tp00],
    by change (twoProd 53 _ _).1 = _; rw [tp01],
    by change (twoProd 53 _ _).2 = _; rw [tp01],
    by change (twoProd 53 _ _).1 = _; rw [tp10],
    by change (twoProd 53 _ _).2 = _; rw [tp10],
    by change (twoProd 53 _ _).1 = _; rw [tp11],
    by change (twoProd 53 _ _).2 = _; rw [tp11],
    rfl, rfl, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

/-- All 10 words of `sec3Input` are binary64 floating-point numbers. -/
theorem isBinaryFloatVec_sec3Input : IsBinaryFloatVec 53 10 sec3Input := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := sec3Input_vals
  rw [isBinaryFloatVec_iff]; intro i hi
  match i with
  | 0 => rw [h0]; exact flt_vC0.neg
  | 1 => rw [h1]; exact flt_vC1.neg
  | 2 => rw [h2]; exact flt_vP01
  | 3 => rw [h3]; exact flt_vE01
  | 4 => rw [h4]; exact flt_vP10
  | 5 => rw [h5]; exact flt_vE10
  | 6 => rw [h6]; exact flt_vP11
  | 7 => rw [h7]; exact flt_vE11
  | 8 => rw [h8]; exact flt_vC0
  | 9 => rw [h9]; exact flt_vC1
  | i + 10 => omega

/-- The 10-word EFT expansion `sec3Input` sums exactly to `sec3Tau`. -/
theorem wordSum_sec3Input : wordSum 10 sec3Input = sec3Tau := by
  have hsum10 : wordSum 10 sec3Input =
      sec3Input 0 + sec3Input 1 + sec3Input 2 + sec3Input 3 + sec3Input 4 +
        sec3Input 5 + sec3Input 6 + sec3Input 7 + sec3Input 8 + sec3Input 9 := by
    simp only [wordSum_succ, wordSum_zero, zero_add]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := sec3Input_vals
  rw [hsum10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, sec3Tau_def]
  change -vC0 + -vC1 + vP01 + vE01 + vP10 + vE10 + vP11 + vE11 + vC0 + vC1 =
    (sec3X 0 + sec3X 1) * (sec3Y 0 + sec3Y 1) + (vC0 + vC1)
  linear_combination -(prod_00 + prod_01 + prod_10 + prod_11)

private theorem eq_step35 : vE01 + vP10 = vS35 + vE35 := by
  have hz : (7943528671268504 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) +
      (4769215777614240 : ℝ) * ((2 ^ 54 : ℕ) : ℝ) =
      (4769215777614244 : ℝ) * ((2 ^ 54 : ℕ) : ℝ) + (-8509364667779904 : ℝ) := by norm_num
  simp only [vE01, vP10, vS35, vE35]
  rw [zpow2_eq_nat_mul (-372) (-375) 3 (by omega), zpow2_eq_nat_mul (-321) (-375) 54 (by omega)]
  push_cast; linear_combination hz * (2 : ℝ) ^ (-375 : ℤ)

private theorem rn_step35 : rnBinade 53 (vE01 + vP10) = vS35 := by
  rw [eq_step35]; exact absR

private theorem eq_step34 : vP01 + vS35 = sec3ExpectedZ0 + vH319 := by
  have hz : (-7720882285989351 : ℝ) * ((2 ^ 4 : ℕ) : ℝ) + (4769215777614244 : ℝ) =
      (-7422806299888461 : ℝ) * ((2 ^ 4 : ℕ) : ℝ) + ((2 ^ 2 : ℕ) : ℝ) := by norm_num
  simp only [vP01, vS35, sec3ExpectedZ0, vH319]
  rw [zpow2_eq_nat_mul (-317) (-321) 4 (by omega), zpow2_eq_nat_mul (-319) (-321) 2 (by omega)]
  push_cast; linear_combination hz * (2 : ℝ) ^ (-321 : ℤ)

private theorem rn_step34 : rnBinade 53 (vP01 + vS35) = sec3ExpectedZ0 := by
  rw [eq_step34]; refine rnBinade53_eq_of_abs_sub_lt _ _ _ (by decide) (by decide) ?_
  change |sec3ExpectedZ0 + vH319 - sec3ExpectedZ0| < (2 : ℝ) ^ ((-317 : ℤ) - 1)
  rw [add_sub_cancel_left]
  simp only [vH319, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-319 : ℤ))]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

private theorem eq_step46 : vE35 + vE10 = vS46 := by
  have hz : (-8509364667779904 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) + (7017170829424800 : ℝ) =
      (-7632218314101804 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) := by norm_num
  simp only [vE35, vE10, vS46]; rw [zpow2_eq_nat_mul (-375) (-378) 3 (by omega)]
  push_cast; linear_combination hz * (2 : ℝ) ^ (-378 : ℤ)

private theorem rn_step46 : rnBinade 53 (vE35 + vE10) = vS46 := by
  rw [eq_step46]; exact rnBinade_eq_self_of_isBinaryFloat (by omega) flt_vS46

private theorem eq_step45 : vH319 + vS46 = sec3WrongZ1 + vH373 := by
  have hz : ((2 ^ 56 : ℕ) : ℝ) + (-7632218314101804 : ℝ) =
      (8053171965478266 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) + ((2 ^ 2 : ℕ) : ℝ) := by norm_num
  simp only [vH319, vS46, sec3WrongZ1, vH373]
  rw [zpow2_eq_nat_mul (-319) (-375) 56 (by omega),
    zpow2_eq_nat_mul (-372) (-375) 3 (by omega), zpow2_eq_nat_mul (-373) (-375) 2 (by omega)]
  push_cast; linear_combination hz * (2 : ℝ) ^ (-375 : ℤ)

private theorem rn_z1w_add_vH373 : rnBinade 53 (sec3WrongZ1 + vH373) = sec3WrongZ1 := by
  refine rnBinade53_eq_of_even_of_abs_sub_le _ _ _ ⟨4026585982739133, by omega⟩
    (by decide) (by decide) ?_
  change |sec3WrongZ1 + vH373 - sec3WrongZ1| ≤ (2 : ℝ) ^ ((-372 : ℤ) - 1)
  rw [add_sub_cancel_left]
  simp only [vH373, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-373 : ℤ))]
  exact le_of_eq (by congr 1)

private theorem rn_step45 : rnBinade 53 (vH319 + vS46) = sec3WrongZ1 := by
  rw [eq_step45]; exact rn_z1w_add_vH373

private theorem rn_vH373_add_vP11 : rnBinade 53 (vH373 + vP11) = vH373 := by
  refine rnBinade53_zpow_add_of_nonneg_lt (-373) vP11 (by unfold vP11; positivity) ?_
  calc vP11 ≤ |vP11| := le_abs_self _
    _ < (2 : ℝ) ^ ((-373 : ℤ) - 53) := abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)

private theorem vP11_add_vE11_eq :
    vP11 + vE11 = (100762594058977936013980137971640 : ℝ) * (2 : ℝ) ^ (-673 : ℤ) := by
  have hz : (5593447597261766 : ℝ) * ((2 ^ 54 : ℕ) : ℝ) + (-6145845371052104 : ℝ) =
      100762594058977936013980137971640 := by norm_num
  simp only [vP11, vE11]; rw [zpow2_eq_nat_mul (-619) (-673) 54 (by omega)]
  push_cast; linear_combination hz * (2 : ℝ) ^ (-673 : ℤ)

private noncomputable def sec3W1 : ℕ → ℝ
  | 0 => 0 | 1 => 0 | 2 => -vC1 | 3 => vP01 | 4 => vE01
  | 5 => vP10 | 6 => vE10 | 7 => vP11 | 8 => vE11 | 9 => vC1 | _ => 0

private noncomputable def sec3W2 : ℕ → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => vP01
  | 5 => vE01 | 6 => vP10 | 7 => vE10 | 8 => vP11 | 9 => vE11 | _ => 0

private noncomputable def sec3W3 : ℕ → ℝ
  | 0 => sec3ExpectedZ0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0
  | 5 => vH319 | 6 => vE35 | 7 => vE10 | 8 => vP11 | 9 => vE11 | _ => 0

private noncomputable def sec3W4 : ℕ → ℝ
  | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => 0 | 3 => 0 | 4 => 0
  | 5 => 0 | 6 => vH373 | 7 => 0 | 8 => vP11 | 9 => vE11 | _ => 0

private noncomputable def sec3W5 : ℕ → ℝ
  | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => vH373 | 3 => 0 | 4 => 0
  | 5 => 0 | 6 => 0 | 7 => vP11 | 8 => 0 | 9 => vE11 | _ => 0

private noncomputable def sec3W6 : ℕ → ℝ
  | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => vH373 | 3 => vP11 | 4 => 0
  | 5 => 0 | 6 => 0 | 7 => 0 | 8 => vE11 | 9 => 0 | _ => 0

/-- Fixed point of the Stage (0) $\mathrm{VecSum}$ sweep on `sec3Input`, reached after $s = 7$
sweeps: $[z_0, z_1^{\mathrm{wrong}}, 2^{-373}, p_{11}, e_{11}, 0, 0, 0, 0, 0]$. -/
noncomputable def sec3W7 : ℕ → ℝ
  | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => vH373 | 3 => vP11 | 4 => vE11 | _ => 0

private theorem sweep1_eq : vecSumSweep 53 10 sec3Input = sec3W1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hge⟩ := sec3Input_vals
  rw [vecSumSweep_def]
  let t : ℕ → ℝ | 0 => 0 | 9 => vC1 | _ => vC0
  refine sweepDown_updatePair_eval 9 sec3Input t sec3W1 ?_ (by rw [h9]; rfl) rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => rw [h8]; exact keepM
    | 7 => rw [h7]; exact swapM
    | 6 => rw [h6]; exact swapM
    | 5 => rw [h5]; exact swapM
    | 4 => rw [h4]; exact swapM
    | 3 => rw [h3]; exact swapM
    | 2 => rw [h2]; exact swapM
    | 1 =>
      rw [h1]
      have hneg : -vC1 = ((-5679131639382606 : ℤ) : ℝ) * (2 : ℝ) ^ (-73 : ℤ) := by simp [vC1]
      exact twoSum53_swap flt_vC1.neg flt_vC0 (by rw [hneg]; exact absL)
    | 0 => rw [h0]; exact twoSum53_cancel flt_vC0
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩
    rw [hge _ (by omega)]; rfl

private theorem sweep2_eq : vecSumSweep 53 10 sec3W1 = sec3W2 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ | 0 | 1 | 2 => 0 | _ => vC1
  refine sweepDown_updatePair_eval 9 sec3W1 t sec3W2 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact swapM
    | 7 => exact swapM
    | 6 => exact swapM
    | 5 => exact swapM
    | 4 => exact swapM
    | 3 => exact swapM
    | 2 => exact twoSum53_cancel flt_vC1
    | 1 | 0 => exact twoSum_zero_zero 53
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

private theorem sweep3_eq : vecSumSweep 53 10 sec3W2 = sec3W3 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ
    | 9 => vE11 | 8 => vP11 | 7 => vE10 | 6 => vP10 | 5 => vS35 | _ => sec3ExpectedZ0
  refine sweepDown_updatePair_eval 9 sec3W2 t sec3W3 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact keepM
    | 7 => exact keepM
    | 6 => exact keepM
    | 5 =>
      exact twoSum53_eq_of_rnBinade flt_vE01 flt_vP10 rn_step35 (by
        change vE01 + vP10 - vS35 = vE35; linarith [eq_step35])
    | 4 =>
      exact twoSum53_eq_of_rnBinade flt_vP01 flt_vS35 rn_step34 (by
        change vP01 + vS35 - sec3ExpectedZ0 = vH319; linarith [eq_step34])
    | 3 | 2 | 1 | 0 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_z0
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

private theorem sweep4_eq : vecSumSweep 53 10 sec3W3 = sec3W4 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ
    | 9 => vE11 | 8 => vP11 | 7 => vE10 | 6 => vS46 | 0 => sec3ExpectedZ0 | _ => sec3WrongZ1
  refine sweepDown_updatePair_eval 9 sec3W3 t sec3W4 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact keepM
    | 7 => exact keepM
    | 6 =>
      exact twoSum53_eq_of_rnBinade flt_vE35 flt_vE10 rn_step46 (by
        change vE35 + vE10 - vS46 = 0; linarith [eq_step46])
    | 5 =>
      exact twoSum53_eq_of_rnBinade flt_vH319 flt_vS46 rn_step45 (by
        change vH319 + vS46 - sec3WrongZ1 = vH373; linarith [eq_step45])
    | 4 | 3 | 2 | 1 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_z1w
    | 0 => exact keepM
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

private theorem sweep5_eq : vecSumSweep 53 10 sec3W4 = sec3W5 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ
    | 9 => vE11 | 8 | 7 => vP11 | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | _ => vH373
  refine sweepDown_updatePair_eval 9 sec3W4 t sec3W5 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact keepM
    | 7 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_vP11
    | 6 => exact twoSum53_keep flt_vH373 flt_vP11 rn_vH373_add_vP11
    | 5 | 4 | 3 | 2 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_vH373
    | 1 => exact twoSum53_keep flt_z1w flt_vH373 rn_z1w_add_vH373
    | 0 => exact keepM
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

private theorem sweep6_eq : vecSumSweep 53 10 sec3W5 = sec3W6 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ
    | 9 | 8 => vE11 | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => vH373 | _ => vP11
  refine sweepDown_updatePair_eval 9 sec3W5 t sec3W6 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_vE11
    | 7 => exact keepM
    | 6 | 5 | 4 | 3 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_vP11
    | 2 => exact twoSum53_keep flt_vH373 flt_vP11 rn_vH373_add_vP11
    | 1 => exact twoSum53_keep flt_z1w flt_vH373 rn_z1w_add_vH373
    | 0 => exact keepM
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

private theorem sweep7_eq : vecSumSweep 53 10 sec3W6 = sec3W7 := by
  rw [vecSumSweep_def]
  let t : ℕ → ℝ
    | 9 => 0 | 0 => sec3ExpectedZ0 | 1 => sec3WrongZ1 | 2 => vH373 | 3 => vP11 | _ => vE11
  refine sweepDown_updatePair_eval 9 sec3W6 t sec3W7 ?_ rfl rfl (fun j hj ↦ ?_)
  · intro i hi
    match i with
    | 8 => exact twoSum_zero_right_of_isBinaryFloat (by omega) flt_vE11
    | 7 | 6 | 5 | 4 => exact twoSum_zero_left_of_isBinaryFloat (by omega) flt_vE11
    | 3 => exact keepM
    | 2 => exact twoSum53_keep flt_vH373 flt_vP11 rn_vH373_add_vP11
    | 1 => exact twoSum53_keep flt_z1w flt_vH373 rn_z1w_add_vH373
    | 0 => exact keepM
    | i + 9 => omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 := ⟨j - 10, by omega⟩; rfl

/-- `sec3W7` is a fixed point of `vecSumSweep 53 10`. -/
theorem vecSumSweep_sec3W7 : vecSumSweep 53 10 sec3W7 = sec3W7 := by
  rw [vecSumSweep_def]
  refine sweepDown_updatePair_eval 9 sec3W7 sec3W7 sec3W7 ?_ rfl rfl (fun _ _ ↦ rfl)
  intro i hi
  match i with
  | 8 | 7 | 6 | 5 => exact twoSum_zero_zero 53
  | 4 => exact twoSum_zero_right_of_isBinaryFloat (by omega) flt_vE11
  | 3 => exact keepM
  | 2 => exact twoSum53_keep flt_vH373 flt_vP11 rn_vH373_add_vP11
  | 1 => exact twoSum53_keep flt_z1w flt_vH373 rn_z1w_add_vH373
  | 0 => exact keepM
  | i + 9 => omega

/-- After $s \ge 7$ sweeps (in particular $s = 12$ and $s = 24$), `multiSweep 53 10 s sec3Input`
stabilizes at the fixed point `sec3W7`. -/
theorem multiSweep_sec3Input_of_ge_seven {s : ℕ} (hs : 7 ≤ s) :
    multiSweep 53 10 s sec3Input = sec3W7 := by
  have h7 : multiSweep 53 10 7 sec3Input = sec3W7 := by
    simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq, sweep3_eq,
      sweep4_eq, sweep5_eq, sweep6_eq, sweep7_eq]
  obtain ⟨k, rfl⟩ : ∃ k, s = 7 + k := ⟨s - 7, by omega⟩
  rw [multiSweep_add, h7, multiSweep_fixed vecSumSweep_sec3W7]

private theorem sec3Tau_eq_w7_sum :
    sec3Tau = sec3ExpectedZ0 + sec3WrongZ1 + vH373 + vP11 + vE11 := by
  have hsum10 : wordSum 10 sec3Input =
      sec3Input 0 + sec3Input 1 + sec3Input 2 + sec3Input 3 + sec3Input 4 +
        sec3Input 5 + sec3Input 6 + sec3Input 7 + sec3Input 8 + sec3Input 9 := by
    simp only [wordSum_succ, wordSum_zero, zero_add]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := sec3Input_vals
  rw [← wordSum_sec3Input, hsum10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  linear_combination eq_step35 + eq_step34 + eq_step46 + eq_step45

/-- At the fixed point `sec3W7` (reached for all $s \ge 7$, including $s = 24$), pairwise
non-overlap holds across all 10 words, and the tail ratio
$|v_2 + \cdots + v_9| / (\tfrac{1}{2}\mathrm{ulp}(v_1))$ satisfies the exact bounds
$1 + 4.94 \times 10^{-59} < \text{ratio} < 1 + 4.95 \times 10^{-59}$. -/
theorem sec3_tail_ratio_bounds :
    IsNonOverlapping 53 10 sec3W7 ∧
      1 + (494 / 100 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) <
        |∑ i ∈ Finset.Ico 2 10, sec3W7 i| / (binadeUlp 53 (sec3W7 1) / 2) ∧
      |∑ i ∈ Finset.Ico 2 10, sec3W7 i| / (binadeUlp 53 (sec3W7 1) / 2) <
        1 + (495 / 100 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) := by
  have hno : IsNonOverlapping 53 10 sec3W7 := by
    rw [isNonOverlapping_iff]; intro k hk
    match k with
    | 0 =>
      change |sec3WrongZ1| ≤ binadeUlp 53 sec3ExpectedZ0 / 2
      rw [sec3ExpectedZ0_def, binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
      exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
    | 1 =>
      change |vH373| ≤ binadeUlp 53 sec3WrongZ1 / 2
      rw [sec3WrongZ1_def, binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
      simp [vH373]
    | 2 =>
      change |vP11| ≤ binadeUlp 53 vH373 / 2
      rw [binadeUlp_of_ne_zero 53 (by unfold vH373; positivity)]
      change |vP11| ≤ (2 : ℝ) ^ (binadeExponent ((2 : ℝ) ^ (-373 : ℤ)) + 1 - ((53 : ℕ) : ℤ)) / 2
      rw [binadeExponent_zpow_two, zpow2_half]
      exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
    | 3 =>
      change |vE11| ≤ binadeUlp 53 vP11 / 2
      rw [show vP11 = (5593447597261766 : ℤ) * (2 : ℝ) ^ (-619 : ℤ) by rfl,
        binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]
      exact le_of_lt (abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega))
    | 4 | 5 | 6 | 7 | 8 =>
      simp only [sec3W7, abs_zero]
      exact div_nonneg (binadeUlp_nonneg 53 _) (by norm_num)
    | k + 9 => omega
  have hsum : ∑ i ∈ Finset.Ico 2 10, sec3W7 i = vH373 + vP11 + vE11 := by
    rw [Finset.sum_Ico_eq_sum_range]
    change ∑ d ∈ Finset.range 8, sec3W7 (2 + d) = vH373 + vP11 + vE11
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change sec3W7 2 + sec3W7 3 + sec3W7 4 + sec3W7 5 + sec3W7 6 + sec3W7 7 + sec3W7 8 + sec3W7 9 = _
    simp [sec3W7]
  have hulp : binadeUlp 53 (sec3W7 1) / 2 = vH373 := by
    change binadeUlp 53 sec3WrongZ1 / 2 = vH373
    rw [sec3WrongZ1_def, binadeUlp53_mul_zpow _ _ (by decide) (by decide), zpow2_half]; rfl
  have htail_pos : 0 < vH373 + vP11 + vE11 := by
    rw [add_assoc, vP11_add_vE11_eq]; have : 0 < vH373 := by unfold vH373; positivity
    positivity
  have h2pow300 : (2 : ℝ) ^ (-673 : ℤ) / vH373 =
      1 / ((2 : ℝ) ^ (150 : ℕ) * (2 : ℝ) ^ (150 : ℕ)) := by
    simp only [vH373]
    rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (-673 : ℤ) - -373 = -(300 : ℤ) by omega, zpow_neg, one_div,
      show (300 : ℤ) = (150 : ℕ) + (150 : ℕ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hratio : |∑ i ∈ Finset.Ico 2 10, sec3W7 i| / (binadeUlp 53 (sec3W7 1) / 2) =
      1 + (100762594058977936013980137971640 : ℝ) /
        ((2 : ℝ) ^ (150 : ℕ) * (2 : ℝ) ^ (150 : ℕ)) := by
    rw [hsum, abs_of_pos htail_pos, hulp, add_assoc, vP11_add_vE11_eq,
      add_div, div_self (by unfold vH373; positivity), mul_div_assoc, h2pow300]; ring
  rw [hratio]
  have h10 : (10 : ℝ) ^ (-59 : ℤ) = 1 / (10 : ℝ) ^ (59 : ℕ) := by
    rw [zpow_neg, one_div]; norm_cast
  have hlo : (494 / 100 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) <
      (100762594058977936013980137971640 : ℝ) /
        ((2 : ℝ) ^ (150 : ℕ) * (2 : ℝ) ^ (150 : ℕ)) := by
    rw [h10, show (494 / 100 : ℝ) * (1 / (10 : ℝ) ^ (59 : ℕ)) =
        (494 : ℝ) / ((100 : ℝ) * (10 : ℝ) ^ (59 : ℕ)) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hhi : (100762594058977936013980137971640 : ℝ) /
        ((2 : ℝ) ^ (150 : ℕ) * (2 : ℝ) ^ (150 : ℕ)) <
      (495 / 100 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) := by
    rw [h10, show (495 / 100 : ℝ) * (1 / (10 : ℝ) ^ (59 : ℕ)) =
        (495 : ℝ) / ((100 : ℝ) * (10 : ℝ) ^ (59 : ℕ)) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num
  exact ⟨hno, by linarith, by linarith⟩

private theorem rn_sec3Tau_sub_z0 :
    rnBinade 53 (sec3Tau - sec3ExpectedZ0) = sec3CorrectZ1 := by
  rw [sec3Tau_eq_w7_sum]
  refine rnBinade53_eq_of_abs_sub_lt _ _ _ (by decide) (by decide) ?_
  change |(sec3ExpectedZ0 + sec3WrongZ1 + vH373 + vP11 + vE11 - sec3ExpectedZ0) -
      sec3CorrectZ1| < (2 : ℝ) ^ ((-372 : ℤ) - 1)
  have hdiff : (sec3ExpectedZ0 + sec3WrongZ1 + vH373 + vP11 + vE11 - sec3ExpectedZ0) -
      sec3CorrectZ1 = -(vH373 - (vP11 + vE11)) := by
    have h1 : sec3CorrectZ1 - sec3WrongZ1 = (2 : ℝ) ^ (-372 : ℤ) := by
      simp only [sec3CorrectZ1, sec3WrongZ1]; push_cast; ring
    have h2 : (2 : ℝ) ^ (-372 : ℤ) = vH373 + vH373 := by
      simp only [vH373]; rw [zpow2_eq_nat_mul (-372) (-373) 1 (by omega)]; push_cast; ring
    linarith
  have hN_pos : 0 < vP11 + vE11 := by rw [vP11_add_vE11_eq]; positivity
  have hN_lt : vP11 + vE11 < vH373 := by
    have h1 : |vP11| < (2 : ℝ) ^ (-374 : ℤ) := abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)
    have h2 : |vE11| < (2 : ℝ) ^ (-374 : ℤ) := abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)
    have h3 : (2 : ℝ) ^ (-374 : ℤ) + (2 : ℝ) ^ (-374 : ℤ) = vH373 := by
      simp only [vH373]; rw [zpow2_eq_nat_mul (-373) (-374) 1 (by omega)]; push_cast; ring
    linarith [le_abs_self vP11, le_abs_self vE11]
  rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  change vH373 - (vP11 + vE11) < vH373; linarith

private theorem rn_sec3Tau : rnBinade 53 sec3Tau = sec3ExpectedZ0 := by
  rw [sec3Tau_eq_w7_sum]
  refine rnBinade53_eq_of_abs_sub_lt _ _ _ (by decide) (by decide) ?_
  change |sec3ExpectedZ0 + sec3WrongZ1 + vH373 + vP11 + vE11 - sec3ExpectedZ0| <
    (2 : ℝ) ^ ((-317 : ℤ) - 1)
  rw [show sec3ExpectedZ0 + sec3WrongZ1 + vH373 + vP11 + vE11 - sec3ExpectedZ0 =
      sec3WrongZ1 + vH373 + vP11 + vE11 by ring]
  have h1 : |sec3WrongZ1| < (2 : ℝ) ^ (-319 : ℤ) :=
    abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)
  have h2 : |vH373| < (2 : ℝ) ^ (-320 : ℤ) := by
    simp only [vH373, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-373 : ℤ))]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have h3 : |vP11| < (2 : ℝ) ^ (-321 : ℤ) := abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)
  have h4 : |vE11| < (2 : ℝ) ^ (-321 : ℤ) := abs_mul_zpow_lt_zpow _ _ _ (by decide) (by omega)
  have htri : |sec3WrongZ1 + vH373 + vP11 + vE11| ≤ |sec3WrongZ1| + |vH373| + |vP11| + |vE11| := by
    linarith [abs_add_le (sec3WrongZ1 + vH373 + vP11) vE11,
      abs_add_le (sec3WrongZ1 + vH373) vP11, abs_add_le sec3WrongZ1 vH373]
  have a1 : (2 : ℝ) ^ (-320 : ℤ) = 2 * (2 : ℝ) ^ (-321 : ℤ) := by
    simpa using zpow2_eq_nat_mul (-320) (-321) 1 (by omega)
  have a2 : (2 : ℝ) ^ (-319 : ℤ) = 2 * (2 : ℝ) ^ (-320 : ℤ) := by
    simpa using zpow2_eq_nat_mul (-319) (-320) 1 (by omega)
  have a3 : (2 : ℝ) ^ ((-317 : ℤ) - 1) = 2 * (2 : ℝ) ^ (-319 : ℤ) := by
    simpa using zpow2_eq_nat_mul ((-317 : ℤ) - 1) (-319) 1 (by omega)
  linarith

private theorem sec3_tailFold_at_ge3 {w : ℕ → ℝ}
    (hw0 : w 0 = sec3ExpectedZ0)
    (hu1 : rnBinade 53 (w 1 + tailFoldRun 53 10 w 7) = sec3WrongZ1) (r : ℕ) :
    fastTwoSumChain 53 2 r (tailFold 53 10 2 w) 0 = sec3ExpectedZ0 ∧
      fastTwoSumChain 53 2 r (tailFold 53 10 2 w) 1 = sec3WrongZ1 := by
  have htf : tailFold 53 10 2 w = Function.update w 1 sec3WrongZ1 := by
    rw [tailFold_of_lt 53 (by omega), show (10 - 1 - 2 : ℕ) = 7 by omega,
      show (2 - 1 : ℕ) = 1 by omega, hu1]
  rw [htf]
  have hf : fast2Sum 53 (Function.update w 1 sec3WrongZ1 0)
      (Function.update w 1 sec3WrongZ1 1) =
      (Function.update w 1 sec3WrongZ1 0, Function.update w 1 sec3WrongZ1 1) := by
    simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self, hw0]
    exact fast2Sum53_keep flt_z1w absR
  rw [fastTwoSumChain_two_fixed hf r]; simp [hw0]

private theorem rn_add_zero_flt {a : ℝ} (ha : IsBinaryFloat 53 a) : rnBinade 53 (a + 0) = a := by
  rw [add_zero]; exact rnBinade_eq_self_of_isBinaryFloat (by omega) ha

private theorem rn_zero_add_flt {a : ℝ} (ha : IsBinaryFloat 53 a) : rnBinade 53 (0 + a) = a := by
  rw [zero_add]; exact rnBinade_eq_self_of_isBinaryFloat (by omega) ha

/-- **Section III multi-sweep counterexample**: for EVERY sweep count $s \ge 3$ (covering $3, 4,
6, 12, 24$) and EVERY Stage (2) round count $r \in \mathbb{N}$, `multiSweepRenormBFPair` on
`sec3Input` outputs $z_0 = \mathrm{-0x1.a5f00c4bdcb4dp-265}$ and the wrong lowest word
$z_1 = \mathrm{0x1.c9c513651457ap-320} \ne \mathrm{0x1.c9c513651457bp-320} =
\mathrm{RN}(\tau - z_0)$. -/
theorem sec3_counterexample_multiSweep {s : ℕ} (hs : 3 ≤ s) (r : ℕ) :
    multiSweepRenormBFPair 53 10 2 r s sec3Input 0 = sec3ExpectedZ0 ∧
      multiSweepRenormBFPair 53 10 2 r s sec3Input 1 = sec3WrongZ1 ∧
      rnBinade 53 (sec3Tau - sec3ExpectedZ0) = sec3CorrectZ1 ∧
      sec3WrongZ1 ≠ sec3CorrectZ1 := by
  have hne : sec3WrongZ1 ≠ sec3CorrectZ1 := by
    simp only [sec3WrongZ1, sec3CorrectZ1]; intro h
    have := mul_right_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-372 : ℤ))) h
    norm_num at this
  have htail :
      multiSweepRenormBFPair 53 10 2 r s sec3Input 0 = sec3ExpectedZ0 ∧
        multiSweepRenormBFPair 53 10 2 r s sec3Input 1 = sec3WrongZ1 := by
    rw [multiSweepRenormBFPair_def]
    by_cases hs7 : 7 ≤ s
    · rw [multiSweep_sec3Input_of_ge_seven hs7]
      refine sec3_tailFold_at_ge3 rfl ?_ r
      have ht : tailFoldRun 53 10 sec3W7 7 = vH373 :=
        tailFoldRun_ten_seven_eq 0 0 0 0 vE11 vP11 vH373
          (by simp [sec3W7]) (by simp [sec3W7]) (by simp [sec3W7]) (by simp [sec3W7])
          (rn_zero_add_flt flt_vE11) absL (by rw [add_comm]; exact rn_vH373_add_vP11)
      rw [ht]; exact rn_z1w_add_vH373
    · rcases (show s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl | rfl | rfl | rfl
      · rw [show multiSweep 53 10 3 sec3Input = sec3W3 by
          simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq, sweep3_eq]]
        refine sec3_tailFold_at_ge3 rfl ?_ r
        have ht : tailFoldRun 53 10 sec3W3 7 = sec3WrongZ1 :=
          tailFoldRun_ten_seven_eq vP11 vE10 vS46 sec3WrongZ1 sec3WrongZ1 sec3WrongZ1 sec3WrongZ1
            absL absL (by rw [add_comm]; exact rn_step46) (by rw [add_comm]; exact rn_step45)
            (rn_add_zero_flt flt_z1w) (rn_add_zero_flt flt_z1w) (rn_add_zero_flt flt_z1w)
        rw [ht]; exact rn_zero_add_flt flt_z1w
      · rw [show multiSweep 53 10 4 sec3Input = sec3W4 by
          simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq, sweep3_eq, sweep4_eq]]
        refine sec3_tailFold_at_ge3 rfl ?_ r
        have ht : tailFoldRun 53 10 sec3W4 7 = vH373 :=
          tailFoldRun_ten_seven_eq vP11 vP11 vH373 vH373 vH373 vH373 vH373
            absL (rn_add_zero_flt flt_vP11) (by rw [add_comm]; exact rn_vH373_add_vP11)
            (rn_add_zero_flt flt_vH373) (rn_add_zero_flt flt_vH373)
            (rn_add_zero_flt flt_vH373) (rn_add_zero_flt flt_vH373)
        rw [ht]; exact rn_z1w_add_vH373
      · rw [show multiSweep 53 10 5 sec3Input = sec3W5 by
          simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq, sweep3_eq,
            sweep4_eq, sweep5_eq]]
        refine sec3_tailFold_at_ge3 rfl ?_ r
        have ht : tailFoldRun 53 10 sec3W5 7 = vH373 :=
          tailFoldRun_ten_seven_eq vE11 vP11 vP11 vP11 vP11 vP11 vH373
            (rn_add_zero_flt flt_vE11) absL (rn_add_zero_flt flt_vP11)
            (rn_add_zero_flt flt_vP11) (rn_add_zero_flt flt_vP11)
            (rn_add_zero_flt flt_vP11) (by rw [add_comm]; exact rn_vH373_add_vP11)
        rw [ht]; exact rn_z1w_add_vH373
      · rw [show multiSweep 53 10 6 sec3Input = sec3W6 by
          simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq, sweep3_eq,
            sweep4_eq, sweep5_eq, sweep6_eq]]
        refine sec3_tailFold_at_ge3 rfl ?_ r
        have ht : tailFoldRun 53 10 sec3W6 7 = vH373 :=
          tailFoldRun_ten_seven_eq vE11 vE11 vE11 vE11 vE11 vP11 vH373
            (rn_zero_add_flt flt_vE11) (rn_add_zero_flt flt_vE11) (rn_add_zero_flt flt_vE11)
            (rn_add_zero_flt flt_vE11) (rn_add_zero_flt flt_vE11) absL
            (by rw [add_comm]; exact rn_vH373_add_vP11)
        rw [ht]; exact rn_z1w_add_vH373
  exact ⟨htail.1, htail.2, rn_sec3Tau_sub_z0, hne⟩

/-- At $s = 2$ sweeps and every $r \ge 1$, `multiSweepRenormBFPair` on `sec3Input` outputs
$(z_0, 0)$ with $0 \ne \mathrm{RN}(\tau - z_0)$. -/
theorem sec3_counterexample_twoSweep {r : ℕ} (hr : 1 ≤ r) :
    multiSweepRenormBFPair 53 10 2 r 2 sec3Input 0 = sec3ExpectedZ0 ∧
      multiSweepRenormBFPair 53 10 2 r 2 sec3Input 1 = 0 ∧
      rnBinade 53 (sec3Tau - sec3ExpectedZ0) = sec3CorrectZ1 ∧
      (0 : ℝ) ≠ sec3CorrectZ1 := by
  have hw : multiSweep 53 10 2 sec3Input = sec3W2 := by
    simp only [multiSweep_succ, multiSweep_zero, sweep1_eq, sweep2_eq]
  have ht : tailFoldRun 53 10 sec3W2 7 = sec3ExpectedZ0 :=
    tailFoldRun_ten_seven_eq vP11 vE10 vP10 vS35 sec3ExpectedZ0 sec3ExpectedZ0 sec3ExpectedZ0
      absL absL absL (by rw [add_comm]; exact rn_step35) (by rw [add_comm]; exact rn_step34)
      (rn_add_zero_flt flt_z0) (rn_add_zero_flt flt_z0)
  have htf : tailFold 53 10 2 sec3W2 = Function.update sec3W2 1 sec3ExpectedZ0 := by
    rw [tailFold_of_lt 53 (by omega), show (10 - 1 - 2 : ℕ) = 7 by omega,
      show (2 - 1 : ℕ) = 1 by omega, ht, show sec3W2 1 = 0 by rfl, rn_zero_add_flt flt_z0]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hstep1 :
      fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 0 = sec3ExpectedZ0 ∧
        fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 1 = 0 := by
    rw [fastTwoSumRound_two, updatePair_self, updatePair_succ]
    simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    change (fast2Sum 53 0 sec3ExpectedZ0).1 = sec3ExpectedZ0 ∧
      (fast2Sum 53 0 sec3ExpectedZ0).2 = 0
    rw [fast2Sum_zero_left_of_isBinaryFloat (by omega) flt_z0]; exact ⟨rfl, rfl⟩
  have hfix : fast2Sum 53
      (fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 0)
      (fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 1) =
      (fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 0,
        fastTwoSumRound 53 2 (Function.update sec3W2 1 sec3ExpectedZ0) 1) := by
    rw [hstep1.1, hstep1.2, fast2Sum_zero_right_of_isBinaryFloat (by omega) flt_z0]
  rw [multiSweepRenormBFPair_def, hw, htf, fastTwoSumChain_succ,
    fastTwoSumChain_two_fixed hfix r']
  exact ⟨hstep1.1, hstep1.2, rn_sec3Tau_sub_z0, by simp only [sec3CorrectZ1]; positivity⟩

/-- **Section III single-sweep counterexample**: for standard Algorithm 1 ($s = 1$) and EVERY
Stage (2) round count $r \in \mathbb{N}$, `renormBFPair` on `sec3Input` outputs $(0, 0)$ while
$\mathrm{RN}(\tau - 0) = z_0 \ne 0$. -/
theorem sec3_counterexample_oneSweep (r : ℕ) :
    renormBFPair 53 10 2 r sec3Input 0 = 0 ∧
      renormBFPair 53 10 2 r sec3Input 1 = 0 ∧
      rnBinade 53 (sec3Tau - 0) = sec3ExpectedZ0 ∧
      (0 : ℝ) ≠ sec3ExpectedZ0 := by
  have ht : tailFoldRun 53 10 sec3W1 7 = 0 :=
    tailFoldRun_ten_seven_eq vC1 vC1 vC1 vC1 vC1 vC1 0
      absR absR absR absR absR absR (by change rnBinade 53 (vC1 + -vC1) = 0; simp)
  have htf : tailFold 53 10 2 sec3W1 = Function.update sec3W1 1 0 := by
    rw [tailFold_of_lt 53 (by omega), show (10 - 1 - 2 : ℕ) = 7 by omega,
      show (2 - 1 : ℕ) = 1 by omega, ht]; simp [sec3W1]
  have hf : fast2Sum 53 (Function.update sec3W1 1 0 0) (Function.update sec3W1 1 0 1) =
      (Function.update sec3W1 1 0 0, Function.update sec3W1 1 0 1) := by
    simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    exact fast2Sum_zero_zero 53
  have hne : (0 : ℝ) ≠ sec3ExpectedZ0 := by
    simp only [sec3ExpectedZ0]
    exact ne_of_gt (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  rw [renormBFPair_def, sweep1_eq, htf, fastTwoSumChain_two_fixed hf r]
  exact ⟨by simp [sec3W1], by simp, by rw [sub_zero]; exact rn_sec3Tau, hne⟩

/-! ### Part 6: Proposition 2 (Lowest word is not in general correctly rounded) -/

/-- **Proposition 2 (lowest word of `RenormBF-pair`)**: for every Stage (2) round count
$r \in \mathbb{N}$, there exist $1 \le K \le n$ and a binary64 input vector $v$ of length $n$
(witnessed by the Section III $K = 2, n = 10$ counterexample `sec3Input`) whose lowest retained
word fails correct rounding:
$z_{K-1} \ne \mathrm{RN}(\sum_{i=0}^{n-1} v_i - \sum_{k=0}^{K-2} z_k)$. -/
theorem prop_not_correctly_rounded (r : ℕ) :
    ∃ (n K : ℕ) (v : ℕ → ℝ),
      1 ≤ K ∧ K ≤ n ∧ IsBinaryFloatVec 53 n v ∧
      let z := renormBFPair 53 n K r v
      z (K - 1) ≠ rnBinade 53 (wordSum n v - wordSum (K - 1) z) := by
  refine ⟨10, 2, sec3Input, by omega, by omega, isBinaryFloatVec_sec3Input, ?_⟩
  obtain ⟨hz0, hz1, hrn, hne⟩ := sec3_counterexample_oneSweep r
  dsimp only
  rw [show (2 - 1 : ℕ) = 1 by omega, wordSum_one, wordSum_sec3Input, hz0, hz1, hrn]
  exact hne

/-- Single-instance multi-sweep failure for `sec3Input`: for every sweep count $s \ge 1$ and
every Stage (2) round count $r \ge 1$ (and for $s = 1$ or $s \ge 3$ with any $r \in \mathbb{N}$),
the single Section III counterexample `sec3Input` fails correct rounding of the lowest word. -/
theorem sec3_not_correctly_rounded_multiSweep {s r : ℕ} (hs : 1 ≤ s) (h : s ≠ 2 ∨ 1 ≤ r) :
    let z := multiSweepRenormBFPair 53 10 2 r s sec3Input
    z 1 ≠ rnBinade 53 (wordSum 10 sec3Input - wordSum 1 z) := by
  dsimp only
  rw [wordSum_one, wordSum_sec3Input]
  by_cases hs1 : s = 1
  · subst hs1; rw [multiSweepRenormBFPair_one]
    obtain ⟨hz0, hz1, hrn, hne⟩ := sec3_counterexample_oneSweep r
    rw [hz0, hz1, hrn]; exact hne
  · by_cases hs2 : s = 2
    · subst hs2
      obtain ⟨hz0, hz1, hrn, hne⟩ := sec3_counterexample_twoSweep (h.resolve_left (by omega))
      rw [hz0, hz1, hrn]; exact hne
    · obtain ⟨hz0, hz1, hrn, hne⟩ := sec3_counterexample_multiSweep (s := s) (by omega) r
      rw [hz0, hz1, hrn]; exact hne

private theorem rem3Witness_two_not_correctly_rounded (s r : ℕ) :
    let z := multiSweepRenormBFPair 53 4 2 r s (rem3Witness 2)
    z 1 ≠ rnBinade 53 (wordSum 4 (rem3Witness 2) - wordSum 1 z) := by
  have hv0 : rem3Witness 2 0 = (2 : ℝ) ^ (53 : ℤ) := by
    rw [rem3Witness_eq_zpow (by omega) (by omega)]; congr 1
  have hv1 : rem3Witness 2 1 = 1 := (rem3_tail_exceeds_half_ulp (K := 2) (by omega)).2.1
  have hv2 : rem3Witness 2 2 = (2 : ℝ) ^ (-53 : ℤ) :=
    (rem3_tail_exceeds_half_ulp (K := 2) (by omega)).2.2.1
  have hv3 : rem3Witness 2 3 = (2 : ℝ) ^ (-106 : ℤ) :=
    (rem3_tail_exceeds_half_ulp (K := 2) (by omega)).2.2.2.1
  have hrn12 : rnBinade 53 (1 + (2 : ℝ) ^ (-53 : ℤ)) = 1 := by
    refine rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity) ?_
    rw [unitRoundoff_def]; exact le_of_eq (by congr 1)
  have hrn23 : rnBinade 53 ((2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ)) = (2 : ℝ) ^ (-53 : ℤ) := by
    have hmul : (2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ) =
        (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [add_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
    rw [hmul, rnBinade_mul_zpow_two, hrn12, one_mul]
  have hrn01 : rnBinade 53 ((2 : ℝ) ^ (53 : ℤ) + 1) = (2 : ℝ) ^ (53 : ℤ) := by
    have hmul : (2 : ℝ) ^ (53 : ℤ) + 1 = (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (53 : ℤ) := by
      rw [add_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hmul, rnBinade_mul_zpow_two, hrn12, one_mul]
  have hsweep : vecSumSweep 53 4 (rem3Witness 2) = rem3Witness 2 := by
    rw [vecSumSweep_def]
    refine sweepDown_updatePair_eval 3 (rem3Witness 2) (rem3Witness 2) (rem3Witness 2)
      ?_ rfl rfl (fun _ _ ↦ rfl)
    intro i hi
    match i with
    | 2 =>
      rw [hv2, hv3]
      exact twoSum53_keep (isBinaryFloat_zpow_two (by omega) _)
        (isBinaryFloat_zpow_two (by omega) _) hrn23
    | 1 =>
      rw [hv1, hv2]
      exact twoSum53_keep (isBinaryFloat_one (by omega))
        (isBinaryFloat_zpow_two (by omega) _) hrn12
    | 0 =>
      rw [hv0, hv1]
      exact twoSum53_keep (isBinaryFloat_zpow_two (by omega) _)
        (isBinaryFloat_one (by omega)) hrn01
    | i + 3 => omega
  have htf : tailFold 53 4 2 (rem3Witness 2) = rem3Witness 2 := by
    rw [tailFold_of_lt 53 (by omega)]
    change Function.update (rem3Witness 2) 1
      (rnBinade 53 (rem3Witness 2 1 + tailFoldRun 53 4 (rem3Witness 2) 1)) = rem3Witness 2
    rw [tailFoldRun_succ, tailFoldRun_zero]
    change Function.update (rem3Witness 2) 1
      (rnBinade 53 (rem3Witness 2 1 + rnBinade 53 (rem3Witness 2 3 + rem3Witness 2 2))) = _
    rw [hv3, hv2, add_comm ((2 : ℝ) ^ (-106 : ℤ)), hrn23, hv1, hrn12, ← hv1,
      Function.update_eq_self]
  have hf : fast2Sum 53 (rem3Witness 2 0) (rem3Witness 2 1) =
      (rem3Witness 2 0, rem3Witness 2 1) := by
    rw [hv0, hv1]; exact fast2Sum53_keep (isBinaryFloat_one (by omega)) hrn01
  dsimp only
  rw [multiSweepRenormBFPair_def, multiSweep_fixed hsweep s, htf,
    fastTwoSumChain_two_fixed hf r, wordSum_one, wordSum_four, hv0, hv1, hv2, hv3,
    show (2 : ℝ) ^ (53 : ℤ) + 1 + (2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ) -
      (2 : ℝ) ^ (53 : ℤ) = 1 + ((2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ)) by ring]
  have hgt : 1 < rnBinade 53 (1 + ((2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-106 : ℤ))) := by
    refine one_lt_rnBinade_one_add_of_gt (p := 53) (by omega) ?_
    rw [unitRoundoff_def, show -((53 : ℕ) : ℤ) = (-53 : ℤ) by rfl]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-106 : ℤ) by positivity]
  exact ne_of_lt hgt

/-- **Proposition 2 (multi-sweep generalization)**: for every sweep count $s \ge 1$ and every
Stage (2) round count $r \in \mathbb{N}$, there exist $1 \le K \le n$ and a binary64 input vector
$v$ of length $n$ for which `multiSweepRenormBFPair 53 n K r s v` fails correct rounding of the
lowest word $z_{K-1}$. -/
theorem prop_not_correctly_rounded_multiSweep {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    ∃ (n K : ℕ) (v : ℕ → ℝ),
      1 ≤ K ∧ K ≤ n ∧ IsBinaryFloatVec 53 n v ∧
      let z := multiSweepRenormBFPair 53 n K r s v
      z (K - 1) ≠ rnBinade 53 (wordSum n v - wordSum (K - 1) z) := by
  by_cases h : s ≠ 2 ∨ 1 ≤ r
  · exact ⟨10, 2, sec3Input, by omega, by omega, isBinaryFloatVec_sec3Input,
      sec3_not_correctly_rounded_multiSweep hs h⟩
  · exact ⟨4, 2, rem3Witness 2, by omega, by omega,
      (rem3_tail_exceeds_half_ulp (K := 2) (by omega)).1,
      rem3Witness_two_not_correctly_rounded s r⟩

end Papers.arxiv_2609_35844
