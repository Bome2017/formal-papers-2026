module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.GaloisRing
public import Papers.arxiv_2610_28837.CycleSieve
public import Papers.arxiv_2610_28837.CharacterSums
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Conductor Exponents, Cycle Weights, and Minimum Supported Gap

This module defines the conductor exponent $\beta_r \in \mathbb{R} \cup \{+\infty\}$, supported
cycle-partition patterns, cycle weights $w_c(i)$, the pattern gap $\Delta(c, k)$, and the minimum
supported gap $\gamma$, and proves the exact evaluation of $\gamma$ together with the general gap
lower bounds, attaining partitions, and strict-slack characterizations for dominant contributions.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28837.conductorExponent`: conductor exponent $\beta_r : \mathrm{WithTop}\,
  \mathbb{R}$, with branch values, finiteness criteria, nonnegativity, and lower/upper bounds.
- `Papers.arxiv_2610_28837.IsSupportedPattern`, `Papers.arxiv_2610_28837.cycleWeight`,
  `Papers.arxiv_2610_28837.patternGap`, `Papers.arxiv_2610_28837.exponent_eq_neg_patternGap`:
  supported patterns, cycle weights $w_c(i)$, pattern gap $\Delta(c, k)$, and normalized exponent
  identity $-\Delta(c, k)$.
- `Papers.arxiv_2610_28837.minSupportedGap`,
  `Papers.arxiv_2610_28837.half_sub_one_le_minSupportedGap`: the three-branch minimum supported
  gap $\gamma$ and universal bound $n / 2 - 1 \le \gamma$.
- `Papers.arxiv_2610_28837.patternGap_ge_general`,
  `Papers.arxiv_2610_28837.minSupportedGap_le_patternGap`,
  `Papers.arxiv_2610_28837.exists_patternGap_eq_minSupportedGap`: general gap inequality,
  optimality $\gamma \le \Delta(c, k)$, and attaining supported patterns.
- `Papers.arxiv_2610_28837.patternGap_gt_of_conductor_gt_one`,
  `Papers.arxiv_2610_28837.patternGap_one_eq_of_binary_field`,
  `Papers.arxiv_2610_28837.patternGap_one_gt_of_nonsingleton`,
  `Papers.arxiv_2610_28837.patternGap_field_eq_minSupportedGap_iff`: dominant-term strictness.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Section 7 (`\eqref{eq:beta}`, `\eqref{eq:gap}`): `conductorExponent`, `IsSupportedPattern`,
  `cycleWeight`, `patternGap`, `exponent_eq_neg_patternGap`.
- Proposition 5 (, `\eqref{eq:gamma}`, `\eqref{eq:generalgap}`):
  `minSupportedGap`, `patternGap_ge_general`, `patternGap_ge_of_subgroupIndex_eq_one_of_two_le`,
  `minSupportedGap_le_patternGap`, `exists_patternGap_eq_minSupportedGap`, `singletonPartition`.
- Remark 6: `patternGap_gt_of_conductor_gt_one`,
  `patternGap_one_eq_of_binary_field`, `patternGap_one_gt_of_nonsingleton`,
  `patternGap_field_eq_minSupportedGap_iff`.
- Section 8 (proof of Theorem 7 ): `half_sub_one_le_minSupportedGap`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open scoped Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### Section 1: Conductor exponent $\beta_r$ -/

/-- The conductor exponent $\beta_r \in \mathbb{R} \cup \{+\infty\}$ governing the order
$B_r \asymp q^{m - \beta_r}$ of the uniform conductor bound. -/
noncomputable def conductorExponent (p m f d r : ℕ) : WithTop ℝ :=
  if r = 0 then ((0 : ℝ) : WithTop ℝ)
  else if d ∣ (r - 1) then
    if 1 < subgroupIndex p f d then (((r : ℝ) - (1 : ℝ) / 2 : ℝ) : WithTop ℝ)
    else ((r : ℝ) : WithTop ℝ)
  else if (r + d - 1) / d ≤ maxLayerIndex m d then
    (((d * ((r + d - 1) / d) : ℕ) : ℝ) : WithTop ℝ)
  else ⊤

/-- Explicit unfolding of `conductorExponent`. -/
theorem conductorExponent_def (p m f d r : ℕ) :
    conductorExponent p m f d r =
      if r = 0 then ((0 : ℝ) : WithTop ℝ)
      else if d ∣ (r - 1) then
        if 1 < subgroupIndex p f d then (((r : ℝ) - (1 : ℝ) / 2 : ℝ) : WithTop ℝ)
        else ((r : ℝ) : WithTop ℝ)
      else if (r + d - 1) / d ≤ maxLayerIndex m d then
        (((d * ((r + d - 1) / d) : ℕ) : ℝ) : WithTop ℝ)
      else ⊤ := by rfl

/-- At conductor `0`, the conductor exponent is `0`. -/
@[simp]
lemma conductorExponent_zero (p m f d : ℕ) : conductorExponent p m f d 0 = 0 := by
  rw [conductorExponent_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, WithTop.coe_zero]

/-- Boundary-conductor branch of `conductorExponent`: when `r ≠ 0` and `d ∣ (r - 1)`. -/
theorem conductorExponent_of_dvd {p m f d r : ℕ} (hr : r ≠ 0) (hdvd : d ∣ (r - 1)) :
    conductorExponent p m f d r =
      if 1 < subgroupIndex p f d then (((r : ℝ) - (1 : ℝ) / 2 : ℝ) : WithTop ℝ)
      else ((r : ℝ) : WithTop ℝ) := by
  rw [conductorExponent_def, ite_eq_right_iff.mpr fun h ↦ (hr h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]

/-- Non-boundary finite branch of `conductorExponent`. -/
theorem conductorExponent_of_not_dvd_of_le {p m f d r : ℕ} (hr : r ≠ 0) (hndvd : ¬ d ∣ (r - 1))
    (hle : (r + d - 1) / d ≤ maxLayerIndex m d) :
    conductorExponent p m f d r = (((d * ((r + d - 1) / d) : ℕ) : ℝ) : WithTop ℝ) := by
  rw [conductorExponent_def, ite_eq_right_iff.mpr fun h ↦ (hr h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]

/-- Infinite branch of `conductorExponent`. -/
theorem conductorExponent_of_not_dvd_of_gt {p m f d r : ℕ} (hr : r ≠ 0) (hndvd : ¬ d ∣ (r - 1))
    (hgt : maxLayerIndex m d < (r + d - 1) / d) :
    conductorExponent p m f d r = ⊤ := by
  rw [conductorExponent_def, ite_eq_right_iff.mpr fun h ↦ (hr h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Exact characterization of when `conductorExponent p m f d r = ⊤`. -/
theorem conductorExponent_eq_top_iff {p m f d r : ℕ} :
    conductorExponent p m f d r = ⊤ ↔
      r ≠ 0 ∧ ¬ d ∣ (r - 1) ∧ maxLayerIndex m d < (r + d - 1) / d := by
  rw [conductorExponent_def]
  split_ifs with hr hdvd hg hle
  · simp [hr]
  · simp [hdvd]
  · simp [hdvd]
  · exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (not_lt.mpr hle h.2.2).elim⟩
  · simp [hr, hdvd, not_le.mp hle]

/-- Exact characterization of when `conductorExponent p m f d r ≠ ⊤`. -/
theorem conductorExponent_ne_top_iff {p m f d r : ℕ} :
    conductorExponent p m f d r ≠ ⊤ ↔
      r = 0 ∨ d ∣ (r - 1) ∨ (r + d - 1) / d ≤ maxLayerIndex m d := by
  rw [ne_eq, conductorExponent_eq_top_iff]; omega

/-- At conductor `1`, `conductorExponent` is always finite. -/
theorem conductorExponent_one_ne_top (p m f d : ℕ) : conductorExponent p m f d 1 ≠ ⊤ := by
  rw [conductorExponent_ne_top_iff]; right; left; simp

/-- At conductor `1`, `conductorExponent` equals `1 / 2` when `1 < subgroupIndex p f d`. -/
theorem conductorExponent_one_of_one_lt {p m f d : ℕ} (hg : 1 < subgroupIndex p f d) :
    conductorExponent p m f d 1 = (((1 : ℝ) / 2 : ℝ) : WithTop ℝ) := by
  rw [conductorExponent_of_dvd one_ne_zero (by simp), ite_eq_left_iff.mpr fun h ↦ (h hg).elim]
  congr 1; norm_num

/-- At conductor `1`, `conductorExponent` equals `1` when `subgroupIndex p f d = 1`. -/
theorem conductorExponent_one_of_eq_one {p m f d : ℕ} (hg : subgroupIndex p f d = 1) :
    conductorExponent p m f d 1 = ((1 : ℝ) : WithTop ℝ) := by
  rw [conductorExponent_of_dvd one_ne_zero (by simp), ite_eq_right_iff.mpr fun h ↦ by omega]; simp

/-- Every finite value of `conductorExponent` is nonnegative. -/
theorem conductorExponent_nonneg {p m f d r : ℕ} {β : ℝ}
    (hβ : conductorExponent p m f d r = (β : WithTop ℝ)) : 0 ≤ β := by
  rw [conductorExponent_def] at hβ
  split_ifs at hβ with hr hdvd hg hle
  · linarith [WithTop.coe_injective hβ]
  · have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
    linarith [WithTop.coe_injective hβ]
  · rw [← WithTop.coe_injective hβ]; positivity
  · rw [← WithTop.coe_injective hβ]; positivity
  · exact (WithTop.top_ne_coe hβ).elim

/-- The defaulted real value `(conductorExponent p m f d r).untopD 0` is always nonnegative. -/
theorem untopD_conductorExponent_nonneg (p m f d r : ℕ) :
    0 ≤ (conductorExponent p m f d r).untopD 0 := by
  cases h : conductorExponent p m f d r with
  | top => simp
  | coe β => simpa using conductorExponent_nonneg h

private lemma le_mul_div_ceil {d : ℕ} (hd : 1 ≤ d) (r : ℕ) : r ≤ d * ((r + d - 1) / d) := by
  have := Nat.div_add_mod (r + d - 1) d
  have := Nat.mod_lt (r + d - 1) (by omega : 0 < d)
  omega

/-- Every positive finite conductor exponent satisfies `r - 1 / 2 ≤ β` when `1 ≤ d`. -/
theorem conductorExponent_ge_sub_half {p m f d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {β : ℝ}
    (hβ : conductorExponent p m f d r = (β : WithTop ℝ)) : (r : ℝ) - 1 / 2 ≤ β := by
  rw [conductorExponent_def] at hβ
  split_ifs at hβ with hr0 hdvd hg hle
  · omega
  · linarith [WithTop.coe_injective hβ]
  · linarith [WithTop.coe_injective hβ]
  · have : (r : ℝ) ≤ ((d * ((r + d - 1) / d) : ℕ) : ℝ) := by exact_mod_cast le_mul_div_ceil hd r
    linarith [WithTop.coe_injective hβ]
  · exact (WithTop.top_ne_coe hβ).elim

/-- Real-valued form of `conductorExponent_ge_sub_half` using `WithTop.untopD 0`. -/
theorem untopD_conductorExponent_ge_sub_half {p m f d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hne : conductorExponent p m f d r ≠ ⊤) :
    (r : ℝ) - 1 / 2 ≤ (conductorExponent p m f d r).untopD 0 := by
  cases h : conductorExponent p m f d r with
  | top => exact (hne h).elim
  | coe β => simpa using conductorExponent_ge_sub_half hd hr h

/-- When `subgroupIndex p f d = 1` and `1 ≤ d`, every finite conductor exponent satisfies
`r ≤ β`. -/
theorem conductorExponent_ge_of_subgroupIndex_eq_one {p m f d r : ℕ} (hd : 1 ≤ d)
    (hg : subgroupIndex p f d = 1) {β : ℝ}
    (hβ : conductorExponent p m f d r = (β : WithTop ℝ)) : (r : ℝ) ≤ β := by
  rw [conductorExponent_def] at hβ
  split_ifs at hβ with hr0 hdvd hg' hle
  · subst hr0; rw [Nat.cast_zero]; linarith [WithTop.coe_injective hβ]
  · omega
  · linarith [WithTop.coe_injective hβ]
  · have : (r : ℝ) ≤ ((d * ((r + d - 1) / d) : ℕ) : ℝ) := by exact_mod_cast le_mul_div_ceil hd r
    linarith [WithTop.coe_injective hβ]
  · exact (WithTop.top_ne_coe hβ).elim

/-- Real-valued `untopD 0` form of `conductorExponent_ge_of_subgroupIndex_eq_one`. -/
theorem untopD_conductorExponent_ge_of_subgroupIndex_eq_one {p m f d r : ℕ} (hd : 1 ≤ d)
    (hg : subgroupIndex p f d = 1) (hne : conductorExponent p m f d r ≠ ⊤) :
    (r : ℝ) ≤ (conductorExponent p m f d r).untopD 0 := by
  cases h : conductorExponent p m f d r with
  | top => exact (hne h).elim
  | coe β => simpa using conductorExponent_ge_of_subgroupIndex_eq_one hd hg h

/-- Every finite conductor exponent at `r ≤ m` satisfies `β ≤ m`. -/
theorem conductorExponent_le_length {p m f d r : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : r ≤ m)
    {β : ℝ} (hβ : conductorExponent p m f d r = (β : WithTop ℝ)) : β ≤ (m : ℝ) := by
  rw [conductorExponent_def] at hβ
  have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  split_ifs at hβ with hr0 hdvd hg hle
  · linarith [WithTop.coe_injective hβ, show (0 : ℝ) ≤ m from by positivity]
  · linarith [WithTop.coe_injective hβ]
  · linarith [WithTop.coe_injective hβ]
  · have hlt := mul_lt_length_of_le_maxLayerIndex hm hd hle
    have : ((d * ((r + d - 1) / d) : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show d * ((r + d - 1) / d) ≤ m by rw [mul_comm]; omega)
    linarith [WithTop.coe_injective hβ]
  · exact (WithTop.top_ne_coe hβ).elim

/-! ### Section 2: Supported patterns, cycle weights, pattern gap, and minimum gap -/

/-- A conductor-partition pair `(c, k)` is supported when every used cycle length `j.1 + 1`
(with `0 < k j`) has a finite conductor exponent at `c - padicValNat p (j.1 + 1)`. -/
def IsSupportedPattern (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) : Prop :=
  ∀ j : Fin n, 0 < k j → conductorExponent p m f d (c - padicValNat p (j.1 + 1)) ≠ ⊤

/-- Explicit unfolding of `IsSupportedPattern`. -/
theorem isSupportedPattern_def (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) :
    IsSupportedPattern p m f d c k =
      ∀ j : Fin n, 0 < k j → conductorExponent p m f d (c - padicValNat p (j.1 + 1)) ≠ ⊤ := by
  rfl

/-- Characterization of `IsSupportedPattern`. -/
@[simp, grind =]
lemma isSupportedPattern_iff (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) :
    IsSupportedPattern p m f d c k ↔
      ∀ j : Fin n, 0 < k j → conductorExponent p m f d (c - padicValNat p (j.1 + 1)) ≠ ⊤ := by
  rw [isSupportedPattern_def]

/-- At conductor `c = 1`, every cycle-type tuple `k` is supported. -/
theorem isSupportedPattern_one (p m f d : ℕ) {n : ℕ} (k : Fin n → ℕ) :
    IsSupportedPattern p m f d 1 k := by
  rw [isSupportedPattern_iff]
  intro j _
  rcases Nat.eq_zero_or_pos (padicValNat p (j.1 + 1)) with hv | hv
  · rw [hv, Nat.sub_zero]; exact conductorExponent_one_ne_top p m f d
  · rw [show 1 - padicValNat p (j.1 + 1) = 0 by omega, conductorExponent_zero]
    exact WithTop.zero_ne_top

/-- The cycle weight $w_c(i) = m(i - 1) + \beta_{r_i(c)}$ for conductor `c` and length `i`. -/
noncomputable def cycleWeight (p m f d c i : ℕ) : ℝ :=
  ((m * (i - 1) : ℕ) : ℝ) + (conductorExponent p m f d (c - padicValNat p i)).untopD 0

/-- Explicit unfolding of `cycleWeight`. -/
theorem cycleWeight_def (p m f d c i : ℕ) :
    cycleWeight p m f d c i =
      ((m * (i - 1) : ℕ) : ℝ) +
        (conductorExponent p m f d (c - padicValNat p i)).untopD 0 := by rfl

/-- At cycle length `i = 1`, `cycleWeight` equals `(conductorExponent p m f d c).untopD 0`. -/
theorem cycleWeight_one (p m f d c : ℕ) :
    cycleWeight p m f d c 1 = (conductorExponent p m f d c).untopD 0 := by
  rw [cycleWeight_def, Nat.padicValNat_def, multiplicity_one_right]; simp

/-- Lower bound `m * (i - 1) ≤ cycleWeight p m f d c i`. -/
theorem mul_sub_one_le_cycleWeight (p m f d c i : ℕ) :
    ((m * (i - 1) : ℕ) : ℝ) ≤ cycleWeight p m f d c i := by
  rw [cycleWeight_def]
  linarith [untopD_conductorExponent_nonneg p m f d (c - padicValNat p i)]

/-- In the index-one field case (`m = 1`, `subgroupIndex p f d = 1`, `c = 1`), the cycle weight
equals `i - 1` when `p ∣ i` and `i` otherwise. -/
theorem cycleWeight_field_eq_one {p f d i : ℕ} [Fact p.Prime] (hg : subgroupIndex p f d = 1)
    (hi : 1 ≤ i) :
    cycleWeight p 1 f d 1 i = if p ∣ i then (i : ℝ) - 1 else (i : ℝ) := by
  rw [cycleWeight_def, one_mul, Nat.padicValNat_def]
  have hi_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
  split_ifs with hdvd
  · have hpos : 1 ≤ multiplicity p i := one_le_multiplicity_of_dvd (by omega) hdvd
    rw [show 1 - multiplicity p i = 0 by omega, conductorExponent_zero, ← WithTop.coe_zero,
      WithTop.untopD_coe, add_zero, hi_cast]
  · rw [multiplicity_eq_zero_of_not_dvd hdvd, Nat.sub_zero,
      conductorExponent_one_of_eq_one hg, WithTop.untopD_coe, hi_cast]; ring

/-- The pattern gap $\Delta(c, k) = \sum_{k_i > 0} k_i w_c(i) - c$. -/
noncomputable def patternGap (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
    (k j : ℝ) * cycleWeight p m f d c (j.1 + 1)) - (c : ℝ)

/-- Explicit unfolding of `patternGap`. -/
theorem patternGap_def (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) :
    patternGap p m f d c k =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
        (k j : ℝ) * cycleWeight p m f d c (j.1 + 1)) - (c : ℝ) := by rfl

/-- Summing over all `j : Fin n` gives `patternGap`, since terms with `k j = 0` vanish. -/
theorem patternGap_eq_sum_univ (p m f d c : ℕ) {n : ℕ} (k : Fin n → ℕ) :
    patternGap p m f d c k =
      (∑ j : Fin n, (k j : ℝ) * cycleWeight p m f d c (j.1 + 1)) - (c : ℝ) := by
  rw [patternGap_def]; congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
  simp [hnot]

/-- Normalized exponent identity: for any cycle partition `k ∈ cyclePartitions n`,
$c + \sum_{k_j > 0} k_j (m - \beta_{r_{j+1}(c)}) - m n = -\Delta(c, k)$. -/
theorem exponent_eq_neg_patternGap {p m f d c n : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ cyclePartitions n) :
    (c : ℝ) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
        (k j : ℝ) *
          ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)) -
      ((m * n : ℕ) : ℝ) = -patternGap p m f d c k := by
  let S := Finset.univ.filter (fun j : Fin n ↦ 0 < k j)
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  have hsum_add :
      (∑ j ∈ S, (k j : ℝ) *
          ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)) +
      (∑ j ∈ S, (k j : ℝ) * cycleWeight p m f d c (j.1 + 1)) = ((m * n : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    trans ∑ j : Fin n, (m : ℝ) * (((j.1 + 1) * k j : ℕ) : ℝ)
    · rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n ↦ 0 < k j) Finset.univ)
        (fun j _ hnot ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
          simp [hnot])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cycleWeight_def, Nat.add_sub_cancel]; push_cast; ring
    · rw [← Finset.mul_sum, hpart]; push_cast; ring
  rw [patternGap_def]; linarith

/-- In the index-one field case (`m = 1`, `subgroupIndex p f d = 1`, `c = 1`), the pattern gap
equals `n - 1 - ∑_{p ∣ (j + 1)} k_j`. -/
theorem patternGap_field_eq_one {p f d n : ℕ} [Fact p.Prime] (hg : subgroupIndex p f d = 1)
    {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n) :
    patternGap p 1 f d 1 k =
      (n : ℝ) - 1 -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ∣ (j.1 + 1)), k j : ℕ) : ℝ) := by
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  rw [patternGap_eq_sum_univ]
  have hsum :
      (∑ j : Fin n, (k j : ℝ) * cycleWeight p 1 f d 1 (j.1 + 1)) =
        (∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ)) -
          ∑ j : Fin n, if p ∣ (j.1 + 1) then (k j : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cycleWeight_field_eq_one hg (Nat.succ_pos j.1)]; split_ifs <;> push_cast <;> ring
  rw [hsum, hpart, ← Finset.sum_filter]; push_cast; ring

/-- The minimum supported gap $\gamma$ across the three parameter regimes. -/
noncomputable def minSupportedGap (p m f d n : ℕ) : ℝ :=
  if 1 < subgroupIndex p f d then (n : ℝ) / 2 - 1
  else if 2 ≤ m then (n : ℝ) - 1
  else (n : ℝ) - 1 - ((n / p : ℕ) : ℝ)

/-- Explicit unfolding of `minSupportedGap`. -/
theorem minSupportedGap_def (p m f d n : ℕ) :
    minSupportedGap p m f d n =
      if 1 < subgroupIndex p f d then (n : ℝ) / 2 - 1
      else if 2 ≤ m then (n : ℝ) - 1
      else (n : ℝ) - 1 - ((n / p : ℕ) : ℝ) := by rfl

/-- Branch of `minSupportedGap` when `1 < subgroupIndex p f d`. -/
theorem minSupportedGap_of_one_lt {p m f d n : ℕ} (hg : 1 < subgroupIndex p f d) :
    minSupportedGap p m f d n = (n : ℝ) / 2 - 1 := by
  rw [minSupportedGap_def, ite_eq_left_iff.mpr fun h ↦ (h hg).elim]

/-- Branch of `minSupportedGap` when `subgroupIndex p f d = 1` and `2 ≤ m`. -/
theorem minSupportedGap_of_eq_one_of_two_le {p m f d n : ℕ} (hg : subgroupIndex p f d = 1)
    (hm : 2 ≤ m) : minSupportedGap p m f d n = (n : ℝ) - 1 := by
  rw [minSupportedGap_def, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ (h hm).elim]

/-- Branch of `minSupportedGap` in the index-one field case (`subgroupIndex p f d = 1`, `m = 1`).
-/
theorem minSupportedGap_of_eq_one_field {p f d n : ℕ} (hg : subgroupIndex p f d = 1) :
    minSupportedGap p 1 f d n = (n : ℝ) - 1 - ((n / p : ℕ) : ℝ) := by
  rw [minSupportedGap_def, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Universal lower bound `n / 2 - 1 ≤ minSupportedGap p m f d n` for every prime `p`. -/
theorem half_sub_one_le_minSupportedGap (p m f d n : ℕ) [hp : Fact p.Prime] :
    (n : ℝ) / 2 - 1 ≤ minSupportedGap p m f d n := by
  rw [minSupportedGap_def]
  split_ifs with hg hm
  · exact le_rfl
  · linarith [show (0 : ℝ) ≤ n from by positivity]
  · have h2mul : 2 * (n / p) ≤ n :=
      (Nat.mul_le_mul_right (n / p) hp.out.two_le).trans (Nat.mul_div_le n p)
    linarith [show (2 : ℝ) * ((n / p : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast h2mul]

/-! ### Section 3: Minimum supported gap and dominant-term strictness -/

/-- The all-singleton cycle partition with `k_1 = n` and `k_i = 0` for `i ≥ 2`. -/
def singletonPartition (n : ℕ) : Fin n → ℕ :=
  fun j ↦ if j.1 = 0 then n else 0

/-- Explicit unfolding of `singletonPartition`. -/
theorem singletonPartition_def (n : ℕ) :
    singletonPartition n = fun j : Fin n ↦ if j.1 = 0 then n else 0 := by rfl

/-- Evaluation of `singletonPartition`. -/
@[simp]
lemma singletonPartition_apply (n : ℕ) (j : Fin n) :
    singletonPartition n j = if j.1 = 0 then n else 0 := by rfl

/-- The all-singleton tuple belongs to `cyclePartitions n`. -/
theorem singletonPartition_mem_cyclePartitions (n : ℕ) :
    singletonPartition n ∈ cyclePartitions n := by
  rw [mem_cyclePartitions_iff]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩
      (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp

/-- The conductor-one pattern gap of `singletonPartition n`. -/
theorem patternGap_one_singletonPartition (p m f d n : ℕ) :
    patternGap p m f d 1 (singletonPartition n) =
      if 1 < subgroupIndex p f d then (n : ℝ) / 2 - 1 else (n : ℝ) - 1 := by
  rw [patternGap_eq_sum_univ]
  cases n with
  | zero => simp
  | succ k =>
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos k⟩
      (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp only [singletonPartition_apply, ↓reduceIte, zero_add, cycleWeight_one]
    split_ifs with hg
    · rw [conductorExponent_one_of_one_lt hg, WithTop.untopD_coe]; push_cast; ring
    · rw [conductorExponent_of_dvd one_ne_zero (by simp),
        ite_eq_right_iff.mpr fun h ↦ (hg h).elim, WithTop.untopD_coe]; push_cast; ring

/-- General gap lower bound: for `1 ≤ d`, `1 ≤ c ≤ m`, and any supported cycle partition
`k ∈ cyclePartitions n`, $\Delta(c, k) \ge n / 2 - 1 + (\ell(k) - 1)(c - 1)$. -/
theorem patternGap_ge_general {p m f d c n : ℕ} (hd : 1 ≤ d) (hc1 : 1 ≤ c) (hcm : c ≤ m)
    {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n) (hsupp : IsSupportedPattern p m f d c k) :
    (n : ℝ) / 2 - 1 + ((cycleCount k : ℝ) - 1) * ((c : ℝ) - 1) ≤ patternGap p m f d c k := by
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  have hcnt : ∑ j : Fin n, (k j : ℝ) = (cycleCount k : ℝ) := by
    exact_mod_cast (cycleCount_def k).symm
  have hsum_le :
      (∑ j : Fin n, (k j : ℝ) * ((c : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / 2 - 1)) ≤
        ∑ j : Fin n, (k j : ℝ) * cycleWeight p m f d c (j.1 + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (k j) with hk0 | hkpos
    · simp [hk0]
    · gcongr
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0, zero_add, cycleWeight_one]
        have hne : conductorExponent p m f d c ≠ ⊤ := by
          simpa [hj0, Nat.padicValNat_def, multiplicity_one_right] using hsupp j hkpos
        linarith [untopD_conductorExponent_ge_sub_half hd hc1 hne]
      · have hw := mul_sub_one_le_cycleWeight p m f d c (j.1 + 1)
        rw [Nat.add_sub_cancel] at hw; push_cast at hw ⊢
        nlinarith [show (c : ℝ) ≤ m by exact_mod_cast hcm,
          show (1 : ℝ) ≤ c by exact_mod_cast hc1, show (1 : ℝ) ≤ j.1 by exact_mod_cast hjpos]
  have hlhs :
      (∑ j : Fin n, (k j : ℝ) * ((c : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / 2 - 1)) =
        (n : ℝ) / 2 + (cycleCount k : ℝ) * ((c : ℝ) - 1) := by
    rw [← hpart, Finset.sum_div, ← hcnt, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [patternGap_eq_sum_univ]; linarith

/-- Stronger gap lower bound in the index-one non-field regime (`subgroupIndex p f d = 1`,
`2 ≤ m`): $\Delta(c, k) \ge n - 1 + (\ell(k) - 1)(c - 1)$. -/
theorem patternGap_ge_of_subgroupIndex_eq_one_of_two_le {p m f d c n : ℕ} (hd : 1 ≤ d)
    (hg : subgroupIndex p f d = 1) (hm : 2 ≤ m) {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n)
    (hsupp : IsSupportedPattern p m f d c k) :
    (n : ℝ) - 1 + ((cycleCount k : ℝ) - 1) * ((c : ℝ) - 1) ≤ patternGap p m f d c k := by
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  have hcnt : ∑ j : Fin n, (k j : ℝ) = (cycleCount k : ℝ) := by
    exact_mod_cast (cycleCount_def k).symm
  have hsum_le :
      (∑ j : Fin n, (k j : ℝ) * ((c : ℝ) + ((j.1 + 1 : ℕ) : ℝ) - 1)) ≤
        ∑ j : Fin n, (k j : ℝ) * cycleWeight p m f d c (j.1 + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (k j) with hk0 | hkpos
    · simp [hk0]
    · gcongr
      have hge := untopD_conductorExponent_ge_of_subgroupIndex_eq_one hd hg (hsupp j hkpos)
      have he : padicValNat p (j.1 + 1) ≤ j.1 := by
        rw [Nat.padicValNat_def]
        exact Nat.lt_succ_iff.mp (Nat.multiplicity_lt_self (Nat.succ_ne_zero j.1))
      have hnat : c + j.1 ≤ m * j.1 + (c - padicValNat p (j.1 + 1)) := by
        have := Nat.mul_le_mul_right j.1 hm; omega
      have hnat_r : (c : ℝ) + (j.1 : ℝ) ≤
          ((m * j.1 : ℕ) : ℝ) + ((c - padicValNat p (j.1 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [cycleWeight_def, Nat.add_sub_cancel]; push_cast at hnat_r ⊢; linarith
  have hlhs :
      (∑ j : Fin n, (k j : ℝ) * ((c : ℝ) + ((j.1 + 1 : ℕ) : ℝ) - 1)) =
        (n : ℝ) + (cycleCount k : ℝ) * ((c : ℝ) - 1) := by
    rw [← hpart, ← hcnt, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [patternGap_eq_sum_univ]; linarith

/-- Optimality of `minSupportedGap`: every supported pair `(c, k)` with `1 ≤ c ≤ m` and
`k ∈ cyclePartitions n` ($n \ge 1$) satisfies `minSupportedGap ≤ patternGap`. -/
theorem minSupportedGap_le_patternGap {p m f d c n : ℕ} [hp : Fact p.Prime] (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hc1 : 1 ≤ c) (hcm : c ≤ m) {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n)
    (hsupp : IsSupportedPattern p m f d c k) :
    minSupportedGap p m f d n ≤ patternGap p m f d c k := by
  have hcnt1 : (1 : ℝ) ≤ (cycleCount k : ℝ) := by exact_mod_cast cycleCount_pos_of_mem hn hk
  have hc1_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  by_cases hg : 1 < subgroupIndex p f d
  · rw [minSupportedGap_of_one_lt hg]; nlinarith [patternGap_ge_general hd hc1 hcm hk hsupp]
  · have hg1 : subgroupIndex p f d = 1 := by
      have := subgroupIndex_pos (p := p) (f := f) hd; omega
    by_cases hm2 : 2 ≤ m
    · rw [minSupportedGap_of_eq_one_of_two_le hg1 hm2]
      nlinarith [patternGap_ge_of_subgroupIndex_eq_one_of_two_le hd hg1 hm2 hk hsupp]
    · have hm1 : m = 1 := by omega
      have hc_eq : c = 1 := by omega
      subst hm1; subst hc_eq
      rw [minSupportedGap_of_eq_one_field hg1, patternGap_field_eq_one hg1 hk]
      let S := Finset.univ.filter (fun j : Fin n ↦ p ∣ (j.1 + 1))
      have hsum_le : ∑ j ∈ S, k j ≤ n / p := by
        rw [Nat.le_div_iff_mul_le hp.out.pos, Finset.sum_mul]
        calc
          ∑ j ∈ S, k j * p ≤ ∑ j ∈ S, (j.1 + 1) * k j := Finset.sum_le_sum fun j hj ↦ by
            rw [mul_comm]
            exact Nat.mul_le_mul_right (k j)
              (Nat.le_of_dvd (Nat.succ_pos j.1) (Finset.mem_filter.mp hj).2)
          _ ≤ ∑ j : Fin n, (j.1 + 1) * k j :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = n := mem_cyclePartitions_iff.mp hk
      linarith [show ((∑ j ∈ S, k j : ℕ) : ℝ) ≤ ((n / p : ℕ) : ℝ) by exact_mod_cast hsum_le]

/-- Attainment of `minSupportedGap`: there exists a supported pair `(c, k)` with
`c ∈ Finset.Icc 1 m` and `k ∈ cyclePartitions n` attaining `patternGap = minSupportedGap`. -/
theorem exists_patternGap_eq_minSupportedGap {p m f d n : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    (hd : 1 ≤ d) :
    ∃ c ∈ Finset.Icc 1 m, ∃ k ∈ cyclePartitions n,
      IsSupportedPattern p m f d c k ∧ patternGap p m f d c k = minSupportedGap p m f d n := by
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
  by_cases hg : 1 < subgroupIndex p f d
  · refine ⟨singletonPartition n, singletonPartition_mem_cyclePartitions n,
      isSupportedPattern_one p m f d _, ?_⟩
    rw [patternGap_one_singletonPartition, minSupportedGap_of_one_lt hg,
      ite_eq_left_iff.mpr fun h ↦ (h hg).elim]
  · have hg1 : subgroupIndex p f d = 1 := by
      have := subgroupIndex_pos (p := p) (f := f) hd; omega
    by_cases hm2 : 2 ≤ m
    · refine ⟨singletonPartition n, singletonPartition_mem_cyclePartitions n,
        isSupportedPattern_one p m f d _, ?_⟩
      rw [patternGap_one_singletonPartition, minSupportedGap_of_eq_one_of_two_le hg1 hm2,
        ite_eq_right_iff.mpr fun h ↦ (hg h).elim]
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hpn : p ≤ n
      · have hp2 : 2 ≤ p := hp.out.two_le
        let j₀ : Fin n := ⟨0, by omega⟩
        let jₚ : Fin n := ⟨p - 1, by omega⟩
        let k : Fin n → ℕ := fun j ↦ if j.1 = 0 then n % p else if j.1 = p - 1 then n / p else 0
        have hne : j₀ ≠ jₚ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j₀, jₚ] at this; omega
        have hk : k ∈ cyclePartitions n := by
          rw [mem_cyclePartitions_iff,
            ← Finset.sum_subset (Finset.subset_univ ({j₀, jₚ} : Finset (Fin n)))
              (fun j _ hnot ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                simp [k, show j.1 ≠ 0 from fun h ↦ hnot.1 (Fin.ext h),
                  show j.1 ≠ p - 1 from fun h ↦ hnot.2 (Fin.ext h)]),
            Finset.sum_pair hne]
          have hjₚ_ne : jₚ.1 ≠ 0 := by dsimp [jₚ]; omega
          simp only [k, j₀, jₚ, ↓reduceIte, hjₚ_ne, zero_add, one_mul,
            Nat.sub_add_cancel (by omega : 1 ≤ p)]
          exact Nat.mod_add_div n p
        refine ⟨k, hk, isSupportedPattern_one p 1 f d k, ?_⟩
        rw [patternGap_field_eq_one hg1 hk, minSupportedGap_of_eq_one_field hg1]
        let S := Finset.univ.filter (fun j : Fin n ↦ p ∣ (j.1 + 1))
        have hjₚ_mem : jₚ ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, jₚ]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        have hsum : ∑ j ∈ S, k j = n / p := by
          rw [Finset.sum_eq_single jₚ
            (fun j hj hne ↦ by
              have h0 : j.1 ≠ 0 := fun h0 ↦
                hp.out.not_dvd_one (by simpa [h0] using (Finset.mem_filter.mp hj).2)
              simp [k, h0, show j.1 ≠ p - 1 from fun h ↦ hne (Fin.ext h)])
            (fun hnot ↦ (hnot hjₚ_mem).elim)]
          simp [k, jₚ, show jₚ.1 ≠ 0 by dsimp [jₚ]; omega]
        rw [hsum]
      · refine ⟨singletonPartition n, singletonPartition_mem_cyclePartitions n,
          isSupportedPattern_one p 1 f d _, ?_⟩
        rw [patternGap_one_singletonPartition, minSupportedGap_of_eq_one_field hg1,
          ite_eq_right_iff.mpr fun h ↦ (hg h).elim, Nat.div_eq_of_lt (by omega)]; simp

/-- For `n ≥ 3`, every supported pattern with conductor `c ≥ 2` has strictly larger gap than
`n / 2 - 1`. -/
theorem patternGap_gt_of_conductor_gt_one {p m f d c n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n)
    (hc : 2 ≤ c) (hcm : c ≤ m) {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n)
    (hsupp : IsSupportedPattern p m f d c k) :
    (n : ℝ) / 2 - 1 < patternGap p m f d c k := by
  have hcnt_pos : 1 ≤ cycleCount k := cycleCount_pos_of_mem (by omega) hk
  by_cases hcnt2 : 2 ≤ cycleCount k
  · nlinarith [patternGap_ge_general hd (by omega) hcm hk hsupp,
      show (2 : ℝ) ≤ cycleCount k by exact_mod_cast hcnt2, show (2 : ℝ) ≤ c by exact_mod_cast hc]
  · have hcnt1 : cycleCount k = 1 := by omega
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin n, k j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : cycleCount k = 0 := by rw [cycleCount_def]; exact Finset.sum_eq_zero fun j _ ↦ hall j
      omega
    have hj₀_eq : k j₀ = 1 := by
      have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      rw [← cycleCount_def, hcnt1] at this; omega
    have hother : ∀ j : Fin n, j ≠ j₀ → k j = 0 := fun j hne ↦ by
      have : k j₀ + k j ≤ cycleCount k := by
        rw [cycleCount_def, ← Finset.sum_pair hne.symm]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hj₀_val : j₀.1 + 1 = n := by
      have hpart := mem_cyclePartitions_iff.mp hk
      rwa [Finset.sum_eq_single j₀ (fun j _ hne ↦ by rw [hother j hne, mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_univ j₀)).elim), hj₀_eq, mul_one] at hpart
    have hgap_eq : patternGap p m f d c k = cycleWeight p m f d c n - (c : ℝ) := by
      rw [patternGap_eq_sum_univ, Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hother j hne])
        (fun hnot ↦ (hnot (Finset.mem_univ j₀)).elim), hj₀_eq, hj₀_val, Nat.cast_one, one_mul]
    have hw := mul_sub_one_le_cycleWeight p m f d c n
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hw
    rw [hgap_eq]
    nlinarith [show (c : ℝ) ≤ m by exact_mod_cast hcm,
      show (2 : ℝ) ≤ c by exact_mod_cast hc, show (3 : ℝ) ≤ n by exact_mod_cast hn]

/-- In the exceptional binary-field regime (`p = 2`, `m = 1`, `1 < subgroupIndex 2 f d`), every
partition into cycles of lengths `1` and `2` is supported at conductor `1` and attains gap
`n / 2 - 1`. -/
theorem patternGap_one_eq_of_binary_field {f d n : ℕ} (hg : 1 < subgroupIndex 2 f d)
    {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n) (hsmall : ∀ j : Fin n, 2 ≤ j.1 → k j = 0) :
    IsSupportedPattern 2 1 f d 1 k ∧ patternGap 2 1 f d 1 k = (n : ℝ) / 2 - 1 := by
  refine ⟨isSupportedPattern_one 2 1 f d k, ?_⟩
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  rw [patternGap_eq_sum_univ, ← hpart, Finset.sum_div, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.lt_trichotomy j.1 1 with hj0 | hj1 | hj2
  · rw [show j.1 = 0 by omega, zero_add, cycleWeight_one, conductorExponent_one_of_one_lt hg,
      WithTop.untopD_coe]; push_cast; ring
  · rw [hj1, cycleWeight_def, Nat.padicValNat_def]
    have hv : multiplicity 2 2 = 1 := Nat.multiplicity_self Nat.prime_two.one_lt
    simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, hv, conductorExponent_zero,
      ← WithTop.coe_zero, WithTop.untopD_coe, add_zero]
    push_cast; ring
  · rw [hsmall j (by omega)]; simp

/-- At conductor `c = 1`, any cycle partition containing a cycle of length at least `2` outside
the exceptional binary-field 2-cycle case (`m = 1`, `p = 2`, `j.1 = 1`) has strictly larger gap
than `n / 2 - 1`. -/
theorem patternGap_one_gt_of_nonsingleton {p m f d n : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n)
    (hns : ∃ j : Fin n, 1 ≤ j.1 ∧ 0 < k j ∧ ¬ (m = 1 ∧ p = 2 ∧ j.1 = 1)) :
    (n : ℝ) / 2 - 1 < patternGap p m f d 1 k := by
  have hpart : ∑ j : Fin n, (((j.1 + 1) * k j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast mem_cyclePartitions_iff.mp hk
  have h1_ge : ∀ m' : ℕ, (1 : ℝ) / 2 ≤ (conductorExponent p m' f d 1).untopD 0 := fun m' ↦ by
    by_cases hg : 1 < subgroupIndex p f d
    · rw [conductorExponent_one_of_one_lt hg, WithTop.untopD_coe]
    · rw [conductorExponent_of_dvd one_ne_zero (by simp),
        ite_eq_right_iff.mpr fun h ↦ (hg h).elim, WithTop.untopD_coe]; norm_num
  have hle : ∀ j : Fin n,
      (k j : ℝ) * (((j.1 + 1 : ℕ) : ℝ) / 2) ≤ (k j : ℝ) * cycleWeight p m f d 1 (j.1 + 1) := by
    intro j; gcongr
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [hj0, zero_add, cycleWeight_one]; simpa using h1_ge m
    · have hw := mul_sub_one_le_cycleWeight p m f d 1 (j.1 + 1)
      rw [Nat.add_sub_cancel] at hw; push_cast at hw ⊢
      nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm,
        show (1 : ℝ) ≤ j.1 by exact_mod_cast hjpos]
  obtain ⟨j₀, hj₀1, hj₀k, hne⟩ := hns
  have hlt :
      (k j₀ : ℝ) * (((j₀.1 + 1 : ℕ) : ℝ) / 2) <
        (k j₀ : ℝ) * cycleWeight p m f d 1 (j₀.1 + 1) := by
    refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast hj₀k)
    by_cases hbig : 2 ≤ m ∨ 2 ≤ j₀.1
    · have hw := mul_sub_one_le_cycleWeight p m f d 1 (j₀.1 + 1)
      rw [Nat.add_sub_cancel] at hw; push_cast at hw ⊢
      rcases hbig with hm2 | hj2
      · nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2,
          show (1 : ℝ) ≤ j₀.1 by exact_mod_cast hj₀1]
      · nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm,
          show (2 : ℝ) ≤ j₀.1 by exact_mod_cast hj2]
    · have hm1 : m = 1 := by omega
      have hj1 : j₀.1 = 1 := by omega
      have hndvd : ¬ p ∣ 2 := fun hdvd ↦
        hne ⟨hm1, (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd, hj1⟩
      rw [hm1, hj1, cycleWeight_def, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
      simp only [Nat.reduceAdd, Nat.reduceSub, one_mul, Nat.sub_zero, Nat.cast_one,
        Nat.cast_ofNat]
      linarith [h1_ge 1]
  have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
  have hlhs : (∑ j : Fin n, (k j : ℝ) * (((j.1 + 1 : ℕ) : ℝ) / 2)) = (n : ℝ) / 2 := by
    rw [← hpart, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [patternGap_eq_sum_univ]; linarith

/-- In the index-one field case (`m = 1`, `subgroupIndex p f d = 1`), a cycle partition attains
the minimum gap `minSupportedGap p 1 f d n` if and only if its number of `p`-divisible cycles
equals `n / p`. -/
theorem patternGap_field_eq_minSupportedGap_iff {p f d n : ℕ} [Fact p.Prime]
    (hg : subgroupIndex p f d = 1) {k : Fin n → ℕ} (hk : k ∈ cyclePartitions n) :
    patternGap p 1 f d 1 k = minSupportedGap p 1 f d n ↔
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ∣ (j.1 + 1)), k j = n / p := by
  rw [patternGap_field_eq_one hg hk, minSupportedGap_of_eq_one_field hg]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hcast :
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ∣ (j.1 + 1)), k j : ℕ) : ℝ) =
        ((n / p : ℕ) : ℝ) := by linarith
  exact_mod_cast hcast

end Papers.arxiv_2610_28837

end
