module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of
   $\mathbb{Z}$ Has lcm Exceeding 10000", arXiv:2607.25628 (v1),
   https://arxiv.org/abs/2607.25628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2607_25628.Density

/-!
# Constant-Fuel Paired-Divisor Evaluation and the Abundancy Floor at 945

This module formalizes Section 4.3 (Step 3: the abundancy floor at `945`) and the constant-fuel
paired-divisor `σ₁` evaluator of Section 4.5 of Mian and Siddique (`arXiv:2607.25628v1`) under
standard Lean axioms.

Because general-purpose `Finset` divisor enumeration does not reduce economically inside the Lean
kernel, we define the structural-fuel paired-divisor evaluator `sigmaPair B n` (and its `B = 100`
specialization `sigma100 n` covering all `0 < n < 101^2`), prove its exact agreement with
`∑ d ∈ n.divisors, d` via the complementary-divisor involution `d ↦ n / d` (`div_div_self`,
`sigmaPair_eq_sigma`, `sigma100_eq_sigma`), certify that every odd natural number `n < 945`
satisfies `∑ d ∈ n.divisors, d < 2 * n` (`abundancy_floor_945`), verify sharpness at `945`
(`least_odd_abundant_945`), and derive the first headline lower bound `odd_covering_lcm_ge_945` on
the least common multiple of any odd covering system of `ℤ` with distinct moduli `> 1`.

## Main declarations

- `Papers.arxiv_2607_25628.div_div_self`: self-contained divisor-complement involution
  `n / (n / d) = d` for `0 < n` and `d ∣ n`.
- `Papers.arxiv_2607_25628.sigmaPairAux`, `Papers.arxiv_2607_25628.sigmaPair`,
  `Papers.arxiv_2607_25628.sigma100`: structural-fuel paired-divisor evaluators.
- `Papers.arxiv_2607_25628.sigmaPair_eq_sigma`,
  `Papers.arxiv_2607_25628.sigma100_eq_sigma`: correctness of paired-divisor evaluation against
  `∑ d ∈ n.divisors, d`.
- `Papers.arxiv_2607_25628.abundancy_floor_945`,
  `Papers.arxiv_2607_25628.deficient_of_odd_lt_945`,
  `Papers.arxiv_2607_25628.not_abundant_of_odd_lt_945`,
  `Papers.arxiv_2607_25628.not_perfect_of_odd_lt_945`: Step 3 abundancy floor below `945`.
- `Papers.arxiv_2607_25628.sigma_945`, `Papers.arxiv_2607_25628.abundant_945`,
  `Papers.arxiv_2607_25628.least_odd_abundant_945`: sharpness showing `945` is the least odd
  abundant number.
- `Papers.arxiv_2607_25628.odd_covering_lcm_ge_945`: any covering of `ℤ` by finitely many
  congruence classes with distinct odd moduli `> 1` has `945 ≤ Finset.univ.lcm n`.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 4.3 (`\label{sec:floor}`, lines 362–379): `abundancy_floor_945`,
  `deficient_of_odd_lt_945`, `not_abundant_of_odd_lt_945`, `not_perfect_of_odd_lt_945`,
  `least_odd_abundant_945`, `odd_covering_lcm_ge_945`.
- Section 4.5 (`\label{sec:enumeration}`, lines 460–474): `div_div_self`, `sigmaPairAux`,
  `sigmaPair`, `sigma100`, `sigmaPair_eq_sigma`, `sigma100_eq_sigma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open scoped BigOperators

section DivisorComplement

/-- For any positive `n` and divisor `d ∣ n`, taking the complementary divisor twice recovers `d`:
`n / (n / d) = d`. -/
theorem div_div_self {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : n / (n / d) = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  rcases hd with ⟨k, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hn
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [Nat.mul_div_cancel_left k hd_pos, Nat.mul_div_cancel d hk_pos]

private lemma sq_lt_iff_lt_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d * d < n ↔ d < n / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  exact Nat.mul_lt_mul_left hd_pos

private lemma lt_div_sq_of_sq_lt {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hlt : d * d < n) :
    n < (n / d) * (n / d) := by
  have hdq : d < n / d := (sq_lt_iff_lt_div hn hd).mp hlt
  have hq_pos : 0 < n / d := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hn
  calc
    n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    _ < (n / d) * (n / d) := Nat.mul_lt_mul_of_pos_right hdq hq_pos

private lemma div_sq_lt_of_lt_sq {n x : ℕ} (hn : 0 < n) (hx : x ∣ n) (hgt : n < x * x) :
    (n / x) * (n / x) < n := by
  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx hn
  have hd_pos : 0 < n / x := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hx) hn
  have hdx : n / x < x := by
    refine (Nat.mul_lt_mul_left hx_pos).mp ?_
    rwa [Nat.mul_div_cancel' hx]
  calc
    (n / x) * (n / x) < x * (n / x) := Nat.mul_lt_mul_of_pos_right hdx hd_pos
    _ = n := Nat.mul_div_cancel' hx

private lemma sum_divisors_gt_sq_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d ↦ d * d < n), n / d =
      ∑ x ∈ n.divisors.filter (fun x ↦ n < x * x), x := by
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn.ne'⟩, lt_div_sq_of_sq_lt hn hd.1.1 hd.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    calc
      d₁ = n / (n / d₁) := (div_div_self hn hd₁.1.1).symm
      _ = n / (n / d₂) := by rw [heq]
      _ = d₂ := div_div_self hn hd₂.1.1
  · intro x hx
    rw [Finset.mem_filter, Nat.mem_divisors] at hx
    refine ⟨n / x, ?_, div_div_self hn hx.1.1⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.div_dvd_of_dvd hx.1.1, hn.ne'⟩, div_sq_lt_of_lt_sq hn hx.1.1 hx.2⟩
  · intro _ _
    rfl

end DivisorComplement

section PairedDivisorEvaluator

/-- Tail-recursive paired-divisor accumulator with structural fuel `d`: scans candidate divisors
from `d` down to `1` and accumulates `k + n / k` whenever `k * k ≤ n` and `k ∣ n`, adding `k`
only once at a square root `k = n / k`. -/
@[expose]
def sigmaPairAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | d + 1, n, acc =>
      if (d + 1) * (d + 1) ≤ n ∧ (d + 1) ∣ n then
        if d + 1 < n / (d + 1) then
          sigmaPairAux d n (acc + (d + 1) + n / (d + 1))
        else
          sigmaPairAux d n (acc + (d + 1))
      else
        sigmaPairAux d n acc

/-- Constant-fuel paired-divisor sum scanning candidate divisors `1 ≤ d ≤ B`; equals
`∑ d ∈ n.divisors, d` whenever `0 < n` and `n < (B + 1) * (B + 1)`. -/
@[expose]
def sigmaPair (B n : ℕ) : ℕ :=
  sigmaPairAux B n 0

lemma sigmaPair_def (B n : ℕ) : sigmaPair B n = sigmaPairAux B n 0 := by rfl

/-- `Finset`-free divisor sum with constant structural fuel `100`, exact for all positive
`n < 101 * 101 = 10201`. -/
@[expose]
def sigma100 (n : ℕ) : ℕ :=
  sigmaPair 100 n

lemma sigma100_def (n : ℕ) : sigma100 n = sigmaPair 100 n := by rfl

private def sigmaPairTerm (n k : ℕ) : ℕ :=
  if k * k ≤ n ∧ k ∣ n then
    if k < n / k then k + n / k else k
  else
    0

private lemma sigmaPairAux_eq_add (B n acc : ℕ) :
    sigmaPairAux B n acc = acc + sigmaPairAux B n 0 := by
  induction B generalizing acc with
  | zero => simp [sigmaPairAux]
  | succ d ih =>
      simp only [sigmaPairAux]
      split_ifs with h1 h2
      · rw [ih (acc + (d + 1) + n / (d + 1)), ih (0 + (d + 1) + n / (d + 1))]
        omega
      · rw [ih (acc + (d + 1)), ih (0 + (d + 1))]
        omega
      · exact ih acc

private lemma sigmaPairAux_succ_zero (d n : ℕ) :
    sigmaPairAux (d + 1) n 0 = sigmaPairAux d n 0 + sigmaPairTerm n (d + 1) := by
  simp only [sigmaPairAux, sigmaPairTerm]
  split_ifs with h1 h2
  · rw [sigmaPairAux_eq_add]
    omega
  · rw [sigmaPairAux_eq_add]
    omega
  · omega

private lemma sigmaPairTerm_zero {n : ℕ} (hn : 0 < n) : sigmaPairTerm n 0 = 0 := by
  simp [sigmaPairTerm, hn.ne']

private lemma sigmaPair_eq_sum_range (B n : ℕ) (hn : 0 < n) :
    sigmaPair B n = ∑ k ∈ Finset.range (B + 1), sigmaPairTerm n k := by
  rw [sigmaPair_def]
  induction B with
  | zero => simp [sigmaPairAux, sigmaPairTerm_zero hn]
  | succ d ih => rw [Finset.sum_range_succ, ← ih, sigmaPairAux_succ_zero]

private lemma filter_range_eq_divisors_le_sq {B n : ℕ} (hn : 0 < n)
    (hbound : n < (B + 1) * (B + 1)) :
    (Finset.range (B + 1)).filter (fun k ↦ k * k ≤ n ∧ k ∣ n) =
      n.divisors.filter (fun d ↦ d * d ≤ n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hsq, hdvd⟩
    exact ⟨⟨hdvd, hn.ne'⟩, hsq⟩
  · rintro ⟨⟨hdvd, _⟩, hsq⟩
    refine ⟨?_, hsq, hdvd⟩
    by_contra! hge
    have hmul : (B + 1) * (B + 1) ≤ k * k := Nat.mul_le_mul hge hge
    omega

/-- **Paired-divisor evaluator correctness**: for `0 < n < (B + 1)^2`, `sigmaPair B n` agrees
with `∑ d ∈ n.divisors, d`. -/
theorem sigmaPair_eq_sigma (B n : ℕ) (hn : 0 < n) (hbound : n < (B + 1) * (B + 1)) :
    sigmaPair B n = ∑ d ∈ n.divisors, d := by
  rw [sigmaPair_eq_sum_range B n hn]
  unfold sigmaPairTerm
  rw [← Finset.sum_filter, filter_range_eq_divisors_le_sq hn hbound]
  have hcongr :
      ∑ d ∈ n.divisors.filter (fun d ↦ d * d ≤ n),
          (if d < n / d then d + n / d else d) =
        ∑ d ∈ n.divisors.filter (fun d ↦ d * d ≤ n),
          (d + if d * d < n then n / d else 0) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hiff : d * d < n ↔ d < n / d := sq_lt_iff_lt_div hn hd_dvd
    split_ifs <;> omega
  have hfilter_lt :
      (n.divisors.filter (fun d ↦ d * d ≤ n)).filter (fun d ↦ d * d < n) =
        n.divisors.filter (fun d ↦ d * d < n) := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
  have hfilter_gt :
      n.divisors.filter (fun x ↦ n < x * x) =
        n.divisors.filter (fun x ↦ ¬ x * x ≤ n) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.not_le.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_of_not_le h2⟩⟩
  rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_filter, hfilter_lt,
    sum_divisors_gt_sq_eq hn, hfilter_gt]
  exact Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d * d ≤ n) id

/-- Equivalent `ArithmeticFunction.sigma 1` formulation of `sigmaPair_eq_sigma`. -/
theorem sigmaPair_eq_sigma_one (B n : ℕ) (hn : 0 < n) (hbound : n < (B + 1) * (B + 1)) :
    sigmaPair B n = ArithmeticFunction.sigma 1 n := by
  simpa [ArithmeticFunction.sigma_apply] using sigmaPair_eq_sigma B n hn hbound

/-- For `0 < n < 101 * 101`, `sigma100 n` equals the divisor sum `∑ d ∈ n.divisors, d`. -/
theorem sigma100_eq_sigma (n : ℕ) (hn : 0 < n) (hbound : n < 101 * 101) :
    sigma100 n = ∑ d ∈ n.divisors, d :=
  sigmaPair_eq_sigma 100 n hn hbound

/-- Equivalent `ArithmeticFunction.sigma 1` formulation of `sigma100_eq_sigma`. -/
theorem sigma100_eq_sigma_one (n : ℕ) (hn : 0 < n) (hbound : n < 101 * 101) :
    sigma100 n = ArithmeticFunction.sigma 1 n :=
  sigmaPair_eq_sigma_one 100 n hn hbound

end PairedDivisorEvaluator

section AbundancyFloor945

private def abundancyFloorRangeOk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      if (lo + k) % 2 = 0 then
        abundancyFloorRangeOk lo k
      else if sigmaPair 30 (lo + k) < 2 * (lo + k) then
        abundancyFloorRangeOk lo k
      else
        false

private lemma abundancyFloorRangeOk_sound {lo len : ℕ}
    (hok : abundancyFloorRangeOk lo len = true) :
    ∀ n, lo ≤ n → n < lo + len → n % 2 = 1 → sigmaPair 30 n < 2 * n := by
  induction len with
  | zero => intro n hlo hlt _; omega
  | succ k ih =>
      simp only [abundancyFloorRangeOk] at hok
      split_ifs at hok with heven hdef <;> intro n hlo hlt hodd <;>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : n < (lo + k) + 1)) with rfl | hlt'
      · omega
      · exact ih hok n hlo hlt' hodd
      · exact hdef
      · exact ih hok n hlo hlt' hodd

private lemma abundancyFloorRangeOk_0_240 :
    abundancyFloorRangeOk 0 240 = true := by decide +kernel

private lemma abundancyFloorRangeOk_240_240 :
    abundancyFloorRangeOk 240 240 = true := by decide +kernel

private lemma abundancyFloorRangeOk_480_240 :
    abundancyFloorRangeOk 480 240 = true := by decide +kernel

private lemma abundancyFloorRangeOk_720_225 :
    abundancyFloorRangeOk 720 225 = true := by decide +kernel

/-- **Abundancy floor (`abundancy_floor_945`)**: every odd natural number `n < 945` satisfies
`∑ d ∈ Nat.divisors n, d < 2 * n`. -/
theorem abundancy_floor_945 :
    ∀ n < 945, n % 2 = 1 → ∑ d ∈ Nat.divisors n, d < 2 * n := by
  intro n hlt hodd
  have hn : 0 < n := by omega
  have hbound : n < (30 + 1) * (30 + 1) := by omega
  rw [← sigmaPair_eq_sigma 30 n hn hbound]
  by_cases h1 : n < 240
  · exact abundancyFloorRangeOk_sound abundancyFloorRangeOk_0_240 n (by omega) (by omega) hodd
  · by_cases h2 : n < 480
    · exact abundancyFloorRangeOk_sound abundancyFloorRangeOk_240_240 n (by omega) (by omega) hodd
    · by_cases h3 : n < 720
      · exact abundancyFloorRangeOk_sound abundancyFloorRangeOk_480_240 n (by omega) (by omega)
          hodd
      · exact abundancyFloorRangeOk_sound abundancyFloorRangeOk_720_225 n (by omega) (by omega)
          hodd

/-- `Odd n` phrasing of `abundancy_floor_945`. -/
theorem sum_divisors_lt_two_mul_of_odd_lt_945 {n : ℕ} (hlt : n < 945) (hodd : Odd n) :
    ∑ d ∈ n.divisors, d < 2 * n :=
  abundancy_floor_945 n hlt (Nat.odd_iff.mp hodd)

/-- Every odd natural number `n < 945` is deficient. -/
theorem deficient_of_odd_lt_945 {n : ℕ} (hlt : n < 945) (hodd : Odd n) :
    Nat.Deficient n :=
  (deficient_iff_sum_divisors_lt n).mpr (sum_divisors_lt_two_mul_of_odd_lt_945 hlt hodd)

/-- No odd natural number `n < 945` is abundant. -/
theorem not_abundant_of_odd_lt_945 {n : ℕ} (hlt : n < 945) (hodd : Odd n) :
    ¬ Nat.Abundant n := by
  have hn0 : n ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  exact ((Nat.deficient_iff_not_abundant_and_not_perfect hn0).mp
    (deficient_of_odd_lt_945 hlt hodd)).1

/-- No odd natural number `n < 945` is perfect. -/
theorem not_perfect_of_odd_lt_945 {n : ℕ} (hlt : n < 945) (hodd : Odd n) :
    ¬ Nat.Perfect n := by
  have hn0 : n ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  exact ((Nat.deficient_iff_not_abundant_and_not_perfect hn0).mp
    (deficient_of_odd_lt_945 hlt hodd)).2

/-- Exact divisor sum at the threshold `945 = 3^3 * 5 * 7`: `σ₁(945) = 1920`. -/
theorem sigma_945 : ∑ d ∈ (945 : ℕ).divisors, d = 1920 := by
  rw [← sigmaPair_eq_sigma 30 945 (by omega) (by omega)]
  decide

/-- `945` is odd. -/
theorem odd_945 : Odd 945 :=
  ⟨472, by omega⟩

/-- `945` is abundant (`2 * 945 = 1890 < 1920 = σ₁(945)`). -/
theorem abundant_945 : Nat.Abundant 945 := by
  rw [Nat.abundant_iff_sum_divisors, sigma_945]
  omega

/-- `945` is not deficient. -/
theorem not_deficient_945 : ¬ Nat.Deficient 945 := by
  rw [deficient_iff_sum_divisors_lt, sigma_945]
  omega

/-- `945` is not perfect. -/
theorem not_perfect_945 : ¬ Nat.Perfect 945 := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by omega), sigma_945]
  omega

/-- Every odd abundant number is at least `945`. -/
theorem le_of_odd_abundant {n : ℕ} (hodd : Odd n) (hab : Nat.Abundant n) :
    945 ≤ n := by
  by_contra! hlt
  exact not_abundant_of_odd_lt_945 hlt hodd hab

/-- Sharpness of the abundancy floor: `945` is the least odd abundant natural number. -/
theorem least_odd_abundant_945 : IsLeast {n : ℕ | Odd n ∧ Nat.Abundant n} 945 :=
  ⟨⟨odd_945, abundant_945⟩, fun _ hn ↦ le_of_odd_abundant hn.1 hn.2⟩

/-- No odd natural number `N < 945` can have `[0, N)` covered by distinct moduli `> 1` dividing
`N`. -/
theorem not_coversRange_of_odd_lt_945 {ι : Type*} [Finite ι] {N : ℕ} (hlt : N < 945)
    (hodd : Odd N) (d : ι → ℕ) (r : ι → ℤ) (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d)
    (hdvd : ∀ i, d i ∣ N) : ¬ CoversRange N d r :=
  fun hcov ↦ not_deficient_of_covering d r hgt hinj hdvd hcov (deficient_of_odd_lt_945 hlt hodd)

/-- No odd natural number `N < 945` is a covering number. -/
theorem not_isCoveringNumber_of_odd_lt_945 {N : ℕ} (hlt : N < 945) (hodd : Odd N) :
    ¬ IsCoveringNumber N :=
  fun hcov ↦ not_deficient_of_isCoveringNumber hcov (deficient_of_odd_lt_945 hlt hodd)

/-- **First headline rung (`odd_covering_lcm_ge_945`)**: any covering of `ℤ` by finitely many
congruence classes with distinct odd moduli `> 1` has `945 ≤ Finset.univ.lcm n`. -/
theorem odd_covering_lcm_ge_945
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ (x - a i)) :
    945 ≤ Finset.univ.lcm n := by
  by_contra! hlt
  have hnot_def : ¬ Nat.Deficient (Finset.univ.lcm n) :=
    not_deficient_lcm_of_coversInt n a hgt hinj (coversInt_iff.mpr hcov)
  exact hnot_def (deficient_of_odd_lt_945 hlt (odd_lcm_of_odd n hodd))

/-- `CoversInt` phrasing of `odd_covering_lcm_ge_945`. -/
theorem odd_coversInt_lcm_ge_945
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n) (hcov : CoversInt n a) :
    945 ≤ Finset.univ.lcm n :=
  odd_covering_lcm_ge_945 n a hgt hodd hinj (coversInt_iff.mp hcov)

end AbundancyFloor945

end Papers.arxiv_2607_25628
