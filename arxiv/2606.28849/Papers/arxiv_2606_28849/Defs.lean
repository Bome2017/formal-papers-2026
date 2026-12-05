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

public import PaperLib.Combinatorics.Additive.OrderedRep
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Base-4 Representation Set, Integer-Indexed Sequences, and Density Bounds

This module establishes the core definitions, basic APIs, generating-series equation, and
density estimates for the base-4 set $\mathcal{B}$ studied by Sándor and Yang (`arXiv:2606.28849`):

1. **The base-4 set `baseFourSet`**:
   `baseFourSet = {0} ∪ {m ≥ 1 | leading base-4 digit of m is 1 or 2}`, defined via
   `Nat.digits 4`, together with its decidable membership instance, self-similar interval union
   `{0} ∪ ⋃ j, [4^j, 3 * 4^j)`, base-4 decimation characterizations, and co-infinitude.
2. **Integer-indexed representation and difference sequences**:
   `repB`, `diffB`, `cSeq`, `bSeq`, `aSeq`, `betaSeq`, and `alphaSeq` extended by `0` on negative
   integers, together with full `@[simp, grind =]` evaluation and bound APIs.
3. **Recurrence and generating power series**:
   the base-4 recurrence for `cSeq`, characterization of jumps (`cSeq_drop_eq_three_mul_pow`,
   `cSeq_rise_eq_pow`), the polynomial `polyP = 1 + X + X^2 + X^3`, and the functional equation
   `baseFourSet.genSeries ℤ = polyP * expand 4 (baseFourSet.genSeries ℤ) - X^3`.
4. **Counting function and asymptotic density bounds**:
   exact counts at `4^t - 1` and `3 * 4^t - 1`, the lower estimate `M ≤ 6 * baseFourSet.natCount M`,
   `liminf = 2 / 3`, `limsup = 8 / 9`, and nonexistence of the asymptotic density limit.

## Main declarations

- `Papers.arxiv_2606_28849.baseFourSet`, `instDecidableMemBaseFourSet`,
  `baseFourSet_def`, `mem_baseFourSet_iff`, `zero_mem_baseFourSet`,
  `mem_baseFourSet_iff_exists_pow`, `baseFourSet_eq_iUnion`, `mem_baseFourSet_four_mul`,
  `mem_baseFourSet_four_mul_add_one`, `mem_baseFourSet_four_mul_add_two`,
  `mem_baseFourSet_four_mul_add_three`, `baseFourSet_compl_infinite`: the base-4 set and its
  structural properties.
- `Papers.arxiv_2606_28849.repB`, `diffB`, `cSeq`, `bSeq`, `aSeq`, `betaSeq`,
  `alphaSeq` and their `_def`, `repB_*`, `diffB_*`, `cSeq_*`, `bSeq_*`, `aSeq_*`, `betaSeq_*`,
  `alphaSeq_*` evaluation, nonnegativity, and boundary APIs.
- `cSeq_four_mul`, `cSeq_four_mul_add_one`, `cSeq_four_mul_add_two`, `cSeq_four_mul_add_three`,
  `cSeq_drop_eq_three_mul_pow`, `cSeq_rise_eq_pow`, `polyP`, `polyP_def`, `coeff_polyP`,
  `coeff_coe_polyP`, `polyP_coe_powerSeries`, `coeff_genSeries_baseFourSet`,
  `coeff_genSeries_baseFourSet_pow`, `genSeries_baseFourSet_eq`: base-4 indicator recurrence
  and generating-series identity.
- `baseFourSet_natCount_zero`, `baseFourSet_natCount_four_pow_sub_one`,
  `baseFourSet_natCount_three_mul_four_pow_sub_one`, `le_six_mul_baseFourSet_natCount`,
  `baseFourSet_natCount_ge_div_six`, `liminf_baseFourSet_natCount_div`,
  `limsup_baseFourSet_natCount_div`, `not_exists_tendsto_baseFourSet_natCount_div`:
  exact block counts, linear lower density bound, and `liminf`/`limsup` density results.

## Source correspondence

Corresponds to Sections 1, 2, and `lem:density` in Section 4 of
`CsabaYang-FinalVersion.tex` (`arXiv:2606.28849`):

- Section 1 (definition of $\mathcal{B}$): `baseFourSet`, `baseFourSet_compl_infinite`
- Section 1 (lines 161–167): `liminf_baseFourSet_natCount_div`, `limsup_baseFourSet_natCount_div`,
  `not_exists_tendsto_baseFourSet_natCount_div`
- Section 2 (lines 204–227): `repB`, `diffB`, `cSeq`, `bSeq`, `aSeq`, `betaSeq`, `alphaSeq`,
  `baseFourSet_eq_iUnion`
- `\label{eq:c-recurrence}`: `cSeq_four_mul`, `cSeq_four_mul_add_one`, `cSeq_four_mul_add_two`,
  `cSeq_four_mul_add_three`
- `\label{eq:C}`: `polyP`, `genSeries_baseFourSet_eq`
- `\label{lem:density}`: `le_six_mul_baseFourSet_natCount`, `baseFourSet_natCount_ge_div_six`
-/

@[expose] public section

namespace Papers.arxiv_2606_28849

/-! ### 1. The base-4 set `baseFourSet` -/

/-- The base-4 set consisting of `0` together with all positive natural numbers whose base-4
leading digit is `1` or `2`. -/
def baseFourSet : Set ℕ :=
  {m : ℕ | m = 0 ∨ ∃ hm : m ≠ 0,
    let d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
    d = 1 ∨ d = 2}

/-- Decidable membership instance for `baseFourSet`. -/
instance instDecidableMemBaseFourSet (m : ℕ) : Decidable (m ∈ baseFourSet) :=
  if hm : m = 0 then isTrue (Or.inl hm)
  else
    let d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
    if hd : d = 1 ∨ d = 2 then isTrue (Or.inr ⟨hm, hd⟩)
    else isFalse (by
      rintro (rfl | ⟨_, h⟩)
      · exact hm rfl
      · exact hd h)

/-- Definitional unfolding of `baseFourSet`. -/
theorem baseFourSet_def :
    baseFourSet = {m : ℕ | m = 0 ∨ ∃ hm : m ≠ 0,
      let d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
      d = 1 ∨ d = 2} := rfl

/-- Membership characterization of `baseFourSet` in terms of `Nat.digits 4`. -/
theorem mem_baseFourSet_iff {m : ℕ} :
    m ∈ baseFourSet ↔ m = 0 ∨ ∃ hm : m ≠ 0,
      let d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
      d = 1 ∨ d = 2 := Iff.rfl

/-- Zero belongs to `baseFourSet`. -/
@[simp]
theorem zero_mem_baseFourSet : (0 : ℕ) ∈ baseFourSet := Or.inl rfl

private lemma baseFour_leading_bounds {m : ℕ} (hm : m ≠ 0) :
    let d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
    let j := Nat.log 4 m
    d * 4 ^ j ≤ m ∧ m < (d + 1) * 4 ^ j ∧ 1 ≤ d ∧ d ≤ 3 := by
  set L := Nat.digits 4 m
  have hL_ne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  set d := L.getLast hL_ne
  set j := Nat.log 4 m
  have hlen : L.length = j + 1 := Nat.length_digits 4 m (by decide) hm
  have hdrop_len : L.dropLast.length = j := by
    rw [List.length_dropLast, hlen, Nat.add_sub_cancel]
  have hsplit : L = L.dropLast ++ [d] := (List.dropLast_append_getLast hL_ne).symm
  have hm_eq : m = Nat.ofDigits 4 L.dropLast + 4 ^ j * d := by
    conv_lhs => rw [← Nat.ofDigits_digits 4 m, show Nat.digits 4 m = L from rfl, hsplit]
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hdrop_len]
  have hdrop_lt : Nat.ofDigits 4 L.dropLast < 4 ^ j := by
    rw [← hdrop_len]
    refine Nat.ofDigits_lt_base_pow_length (by decide) fun x hx ↦ ?_
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_dropLast hx)
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 4 hm)
  have hd_le : d ≤ 3 := by
    have hlt := Nat.digits_lt_base (b := 4) (m := m) (by decide) (List.getLast_mem hL_ne)
    omega
  refine ⟨?_, ?_, hd_pos, hd_le⟩
  · rw [hm_eq, mul_comm d (4 ^ j)]
    exact Nat.le_add_left _ _
  · rw [hm_eq, add_mul, one_mul, mul_comm d (4 ^ j)]
    omega

private lemma pow_interval_unique {m j k : ℕ}
    (hj : 4 ^ j ≤ m ∧ m < 4 * 4 ^ j) (hk : 4 ^ k ≤ m ∧ m < 4 * 4 ^ k) : j = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hjk | hkj
  · have h1 : 4 * 4 ^ j ≤ 4 ^ k := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.succ_le_of_lt hjk)
    omega
  · have h1 : 4 * 4 ^ k ≤ 4 ^ j := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.succ_le_of_lt hkj)
    omega

/-- Self-similar interval membership characterization of `baseFourSet`:
`m ∈ baseFourSet ↔ m = 0 ∨ ∃ j : ℕ, 4 ^ j ≤ m ∧ m < 3 * 4 ^ j`. -/
theorem mem_baseFourSet_iff_exists_pow {m : ℕ} :
    m ∈ baseFourSet ↔ m = 0 ∨ ∃ j : ℕ, 4 ^ j ≤ m ∧ m < 3 * 4 ^ j := by
  rw [mem_baseFourSet_iff]
  by_cases hm : m = 0
  · subst hm
    simp
  · constructor
    · rintro (rfl | ⟨_, hd⟩)
      · exact (hm rfl).elim
      · refine Or.inr ⟨Nat.log 4 m, ?_⟩
        have h := baseFour_leading_bounds hm
        rcases hd with hd1 | hd2
        · rw [hd1] at h
          omega
        · rw [hd2] at h
          omega
    · rintro (rfl | ⟨k, hk1, hk2⟩)
      · exact (hm rfl).elim
      · refine Or.inr ⟨hm, ?_⟩
        have h := baseFour_leading_bounds hm
        set d := (Nat.digits 4 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
        set j := Nat.log 4 m
        have hj_pow : 4 ^ j ≤ m ∧ m < 4 * 4 ^ j :=
          ⟨Nat.pow_log_le_self 4 hm, by
            simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) m⟩
        have hk_pow : 4 ^ k ≤ m ∧ m < 4 * 4 ^ k := ⟨hk1, by omega⟩
        have hjk : j = k := pow_interval_unique hj_pow hk_pow
        subst hjk
        have h3 : d * 4 ^ j < 3 * 4 ^ j := lt_of_le_of_lt h.1 hk2
        have hd3 : d < 3 := (Nat.mul_lt_mul_right (by positivity : 0 < 4 ^ j)).mp h3
        omega

/-- Self-similar union decomposition `baseFourSet = {0} ∪ ⋃ j : ℕ, Set.Ico (4 ^ j) (3 * 4 ^ j)`. -/
theorem baseFourSet_eq_iUnion :
    baseFourSet = {0} ∪ ⋃ j : ℕ, Set.Ico (4 ^ j) (3 * 4 ^ j) := by
  ext m
  simp [mem_baseFourSet_iff_exists_pow]

private lemma mem_baseFourSet_four_mul_add_of_ne_zero {n r : ℕ} (hn : n ≠ 0) (hr : r < 4) :
    4 * n + r ∈ baseFourSet ↔ n ∈ baseFourSet := by
  have hne : 4 * n + r ≠ 0 := by omega
  have hdig : Nat.digits 4 (4 * n + r) = r :: Nat.digits 4 n := by
    rw [add_comm (4 * n) r]
    exact Nat.digits_add 4 (by decide) r n hr (Or.inr hn)
  have hlast :
      (Nat.digits 4 (4 * n + r)).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hne) =
        (Nat.digits 4 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) := by
    simp_rw [hdig]
    exact List.getLast_cons (Nat.digits_ne_nil_iff_ne_zero.mpr hn)
  rw [mem_baseFourSet_iff, mem_baseFourSet_iff]
  simp [hn, hlast]

/-- Base-4 decimation at residue `0`: `4 * n ∈ baseFourSet ↔ n ∈ baseFourSet`. -/
theorem mem_baseFourSet_four_mul (n : ℕ) : 4 * n ∈ baseFourSet ↔ n ∈ baseFourSet := by
  by_cases hn : n = 0
  · subst hn; simp
  · simpa using mem_baseFourSet_four_mul_add_of_ne_zero hn (r := 0) (by decide)

/-- Base-4 decimation at residue `1`: `4 * n + 1 ∈ baseFourSet ↔ n ∈ baseFourSet`. -/
theorem mem_baseFourSet_four_mul_add_one (n : ℕ) : 4 * n + 1 ∈ baseFourSet ↔ n ∈ baseFourSet := by
  by_cases hn : n = 0
  · subst hn
    have h1 : 1 ∈ baseFourSet :=
      mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨0, by decide⟩)
    simpa using h1
  · exact mem_baseFourSet_four_mul_add_of_ne_zero hn (by decide)

/-- Base-4 decimation at residue `2`: `4 * n + 2 ∈ baseFourSet ↔ n ∈ baseFourSet`. -/
theorem mem_baseFourSet_four_mul_add_two (n : ℕ) : 4 * n + 2 ∈ baseFourSet ↔ n ∈ baseFourSet := by
  by_cases hn : n = 0
  · subst hn
    have h2 : 2 ∈ baseFourSet :=
      mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨0, by decide⟩)
    simpa using h2
  · exact mem_baseFourSet_four_mul_add_of_ne_zero hn (by decide)

/-- Base-4 decimation at residue `3`: `4 * n + 3 ∈ baseFourSet ↔ n ≠ 0 ∧ n ∈ baseFourSet`. -/
theorem mem_baseFourSet_four_mul_add_three (n : ℕ) :
    4 * n + 3 ∈ baseFourSet ↔ n ≠ 0 ∧ n ∈ baseFourSet := by
  by_cases hn : n = 0
  · subst hn
    have h3 : 3 ∉ baseFourSet := by
      intro hmem
      rcases mem_baseFourSet_iff_exists_pow.mp hmem with h0 | ⟨j, hj1, hj2⟩
      · omega
      · rcases j with _ | j
        · norm_num at hj2
        · have hpow : 4 ≤ 4 ^ (j + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.succ_pos j)
          omega
    simpa using h3
  · simpa [hn] using mem_baseFourSet_four_mul_add_of_ne_zero hn (r := 3) (by decide)

private lemma four_pow_sub_one_notMem_baseFourSet {t : ℕ} (ht : 1 ≤ t) :
    4 ^ t - 1 ∉ baseFourSet := by
  intro hmem
  have hp : 4 ≤ 4 ^ t := by
    calc (4 : ℕ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) ht
  rcases mem_baseFourSet_iff_exists_pow.mp hmem with h0 | ⟨j, hj1, hj2⟩
  · omega
  · have hjlt : j < t := by
      by_contra hge
      have hle : 4 ^ t ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge)
      omega
    have h4j1 : 4 * 4 ^ j ≤ 4 ^ t := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.succ_le_of_lt hjlt)
    have h4j_pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    omega

/-- The complement `baseFourSetᶜ` is infinite. -/
theorem baseFourSet_compl_infinite : baseFourSetᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ ↦ 4 ^ (t + 1) - 1) ?_ ?_
  · refine StrictMono.injective fun a b hab ↦ ?_
    have h1 : 4 ^ (a + 1) < 4 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 4 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  · intro t
    exact four_pow_sub_one_notMem_baseFourSet (Nat.succ_le_succ (Nat.zero_le t))

/-! ### 2. Sequences on `ℤ` -/

/-- Integer-indexed `h`-fold ordered representation function of `baseFourSet`, extended by `0` on
negative integers. -/
noncomputable def repB (h : ℕ) (n : ℤ) : ℤ :=
  match n with
  | Int.ofNat k => (Set.orderedRep baseFourSet h k : ℤ)
  | Int.negSucc _ => 0

/-- First forward difference `repB h (n + 1) - repB h n` on `ℤ`. -/
noncomputable def diffB (h : ℕ) (n : ℤ) : ℤ :=
  repB h (n + 1) - repB h n

/-- Indicator sequence `cSeq n = repB 1 n` of `baseFourSet` on `ℤ`. -/
noncomputable def cSeq (n : ℤ) : ℤ := repB 1 n

/-- Two-fold ordered representation sequence `bSeq n = repB 2 n` on `ℤ`. -/
noncomputable def bSeq (n : ℤ) : ℤ := repB 2 n

/-- Three-fold ordered representation sequence `aSeq n = repB 3 n` on `ℤ`. -/
noncomputable def aSeq (n : ℤ) : ℤ := repB 3 n

/-- First difference `betaSeq j = bSeq (j + 1) - bSeq j` on `ℤ`. -/
noncomputable def betaSeq (j : ℤ) : ℤ := bSeq (j + 1) - bSeq j

/-- First difference `alphaSeq j = aSeq (j + 1) - aSeq j` on `ℤ`. -/
noncomputable def alphaSeq (j : ℤ) : ℤ := aSeq (j + 1) - aSeq j

/-- Definitional unfolding of `repB`. -/
theorem repB_def (h : ℕ) (n : ℤ) :
    repB h n = match n with
      | Int.ofNat k => (Set.orderedRep baseFourSet h k : ℤ)
      | Int.negSucc _ => 0 := rfl

/-- Definitional unfolding of `diffB`. -/
theorem diffB_def (h : ℕ) (n : ℤ) : diffB h n = repB h (n + 1) - repB h n := rfl

/-- Definitional unfolding of `cSeq`. -/
theorem cSeq_def (n : ℤ) : cSeq n = repB 1 n := rfl

/-- Definitional unfolding of `bSeq`. -/
theorem bSeq_def (n : ℤ) : bSeq n = repB 2 n := rfl

/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (n : ℤ) : aSeq n = repB 3 n := rfl

/-- Definitional unfolding of `betaSeq`. -/
theorem betaSeq_def (j : ℤ) : betaSeq j = bSeq (j + 1) - bSeq j := rfl

/-- Definitional unfolding of `alphaSeq`. -/
theorem alphaSeq_def (j : ℤ) : alphaSeq j = aSeq (j + 1) - aSeq j := rfl

/-- Evaluation of `repB h` at a nonnegative integer `(k : ℤ)`. -/
@[simp, grind =]
theorem repB_natCast (h k : ℕ) : repB h (k : ℤ) = (Set.orderedRep baseFourSet h k : ℤ) := rfl

/-- `repB h` vanishes on negative integers. -/
@[simp, grind =]
theorem repB_of_neg {h : ℕ} {n : ℤ} (hn : n < 0) : repB h n = 0 := by
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc k => rfl

/-- Value of `repB h` at `0`. -/
@[simp]
theorem repB_zero_right (h : ℕ) : repB h 0 = 1 := by
  change repB h ((0 : ℕ) : ℤ) = 1
  rw [repB_natCast, Set.orderedRep_zero_of_zero_mem zero_mem_baseFourSet h]
  rfl

/-- Nonnegativity of `repB h n` for all `h : ℕ` and `n : ℤ`. -/
theorem repB_nonneg (h : ℕ) (n : ℤ) : 0 ≤ repB h n := by
  cases n with
  | ofNat k =>
    change 0 ≤ repB h (k : ℤ)
    rw [repB_natCast]
    exact Int.natCast_nonneg _
  | negSucc k =>
    rw [repB_of_neg (Int.negSucc_lt_zero k)]

/-- Evaluation of `diffB h` at a natural number `(n : ℤ)`. -/
theorem diffB_natCast (h n : ℕ) :
    diffB h (n : ℤ) =
      (Set.orderedRep baseFourSet h (n + 1) : ℤ) - Set.orderedRep baseFourSet h n := by
  rw [diffB_def, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from rfl, repB_natCast, repB_natCast]

/-- Value of `diffB h` at `-1`. -/
@[simp]
theorem diffB_neg_one (h : ℕ) : diffB h (-1) = 1 := by
  rw [diffB_def, neg_add_cancel, repB_zero_right, repB_of_neg (by omega), sub_zero]

/-- `diffB h` vanishes for `n < -1`. -/
@[simp]
theorem diffB_of_lt_neg_one {h : ℕ} {n : ℤ} (hn : n < -1) : diffB h n = 0 := by
  rw [diffB_def, repB_of_neg (by omega), repB_of_neg (by omega), sub_zero]

/-- Identification `repB 1 n = cSeq n`. -/
theorem repB_one_eq (n : ℤ) : repB 1 n = cSeq n := rfl

/-- Identification `repB 2 n = bSeq n`. -/
theorem repB_two_eq (n : ℤ) : repB 2 n = bSeq n := rfl

/-- Identification `repB 3 n = aSeq n`. -/
theorem repB_three_eq (n : ℤ) : repB 3 n = aSeq n := rfl

/-- Evaluation of `cSeq` at a natural number. -/
@[simp, grind =]
theorem cSeq_natCast (k : ℕ) : cSeq (k : ℤ) = if k ∈ baseFourSet then (1 : ℤ) else 0 := by
  rw [cSeq_def, repB_natCast, Set.orderedRep_one]
  split_ifs <;> rfl

/-- Evaluation of `cSeq` at a natural number in terms of `Set.orderedRep`. -/
theorem cSeq_natCast_eq_orderedRep (k : ℕ) :
    cSeq (k : ℤ) = (Set.orderedRep baseFourSet 1 k : ℤ) := by
  rw [cSeq_def, repB_natCast]

/-- `cSeq` vanishes on negative integers. -/
@[simp, grind =]
theorem cSeq_of_neg {n : ℤ} (hn : n < 0) : cSeq n = 0 := by
  rw [cSeq_def, repB_of_neg hn]

/-- Evaluation of `bSeq` at a natural number. -/
@[simp, grind =]
theorem bSeq_natCast (k : ℕ) : bSeq (k : ℤ) = (Set.orderedRep baseFourSet 2 k : ℤ) := by
  rw [bSeq_def, repB_natCast]

/-- `bSeq` vanishes on negative integers. -/
@[simp, grind =]
theorem bSeq_of_neg {n : ℤ} (hn : n < 0) : bSeq n = 0 := by
  rw [bSeq_def, repB_of_neg hn]

/-- Evaluation of `aSeq` at a natural number. -/
@[simp, grind =]
theorem aSeq_natCast (k : ℕ) : aSeq (k : ℤ) = (Set.orderedRep baseFourSet 3 k : ℤ) := by
  rw [aSeq_def, repB_natCast]

/-- `aSeq` vanishes on negative integers. -/
@[simp, grind =]
theorem aSeq_of_neg {n : ℤ} (hn : n < 0) : aSeq n = 0 := by
  rw [aSeq_def, repB_of_neg hn]

/-- Nonnegativity of `bSeq n` for all `n : ℤ`. -/
theorem bSeq_nonneg (n : ℤ) : 0 ≤ bSeq n := repB_nonneg 2 n

/-- Nonnegativity of `aSeq n` for all `n : ℤ`. -/
theorem aSeq_nonneg (n : ℤ) : 0 ≤ aSeq n := repB_nonneg 3 n

/-- Value of `cSeq` at `0`. -/
@[simp]
theorem cSeq_zero : cSeq 0 = 1 := by
  rw [cSeq_def, repB_zero_right]

/-- Value of `bSeq` at `0`. -/
@[simp]
theorem bSeq_zero : bSeq 0 = 1 := by
  rw [bSeq_def, repB_zero_right]

/-- Value of `aSeq` at `0`. -/
@[simp]
theorem aSeq_zero : aSeq 0 = 1 := by
  rw [aSeq_def, repB_zero_right]

/-- Every value of `cSeq` is `1` or `0`. -/
theorem cSeq_eq_one_or_zero (n : ℤ) : cSeq n = 1 ∨ cSeq n = 0 := by
  cases n with
  | ofNat k =>
    change cSeq (k : ℤ) = 1 ∨ cSeq (k : ℤ) = 0
    rw [cSeq_natCast]
    split_ifs <;> simp
  | negSucc k =>
    rw [cSeq_of_neg (Int.negSucc_lt_zero k)]
    exact Or.inr rfl

/-- Nonnegativity of `cSeq n` for all `n : ℤ`. -/
theorem cSeq_nonneg (n : ℤ) : 0 ≤ cSeq n := repB_nonneg 1 n

/-- Upper bound `cSeq n ≤ 1` for all `n : ℤ`. -/
theorem cSeq_le_one (n : ℤ) : cSeq n ≤ 1 := by
  rcases cSeq_eq_one_or_zero n with h | h <;> omega

/-- Identification `betaSeq j = diffB 2 j`. -/
theorem betaSeq_eq_diffB (j : ℤ) : betaSeq j = diffB 2 j := rfl

/-- Identification `alphaSeq j = diffB 3 j`. -/
theorem alphaSeq_eq_diffB (j : ℤ) : alphaSeq j = diffB 3 j := rfl

/-- Value of `betaSeq` at `-2`. -/
@[simp]
theorem betaSeq_neg_two : betaSeq (-2) = 0 := by
  rw [betaSeq_def, show (-2 : ℤ) + 1 = -1 from rfl, bSeq_of_neg (by omega),
    bSeq_of_neg (by omega), sub_zero]

/-- Value of `betaSeq` at `-1`. -/
@[simp]
theorem betaSeq_neg_one : betaSeq (-1) = 1 := by
  rw [betaSeq_def, neg_add_cancel, bSeq_zero, bSeq_of_neg (by omega), sub_zero]

/-- `betaSeq` vanishes for `j < -2`. -/
@[simp]
theorem betaSeq_of_lt_neg_two {j : ℤ} (hj : j < -2) : betaSeq j = 0 := by
  rw [betaSeq_def, bSeq_of_neg (by omega), bSeq_of_neg (by omega), sub_zero]

/-- Value of `alphaSeq` at `-2`. -/
@[simp]
theorem alphaSeq_neg_two : alphaSeq (-2) = 0 := by
  rw [alphaSeq_def, show (-2 : ℤ) + 1 = -1 from rfl, aSeq_of_neg (by omega),
    aSeq_of_neg (by omega), sub_zero]

/-- Value of `alphaSeq` at `-1`. -/
@[simp]
theorem alphaSeq_neg_one : alphaSeq (-1) = 1 := by
  rw [alphaSeq_def, neg_add_cancel, aSeq_zero, aSeq_of_neg (by omega), sub_zero]

/-- `alphaSeq` vanishes for `j < -2`. -/
@[simp]
theorem alphaSeq_of_lt_neg_two {j : ℤ} (hj : j < -2) : alphaSeq j = 0 := by
  rw [alphaSeq_def, aSeq_of_neg (by omega), aSeq_of_neg (by omega), sub_zero]

/-- Difference bounds `-1 ≤ cSeq x - cSeq y ≤ 1` for arbitrary `x, y : ℤ`. -/
theorem cSeq_sub_cSeq_bounds (x y : ℤ) : -1 ≤ cSeq x - cSeq y ∧ cSeq x - cSeq y ≤ 1 := by
  have hx0 := cSeq_nonneg x
  have hx1 := cSeq_le_one x
  have hy0 := cSeq_nonneg y
  have hy1 := cSeq_le_one y
  omega

/-! ### 3. Recurrence and generating series -/

/-- Base-4 recurrence for `cSeq` at `4 * n`. -/
theorem cSeq_four_mul (n : ℕ) : cSeq (4 * n) = cSeq n := by
  have h1 : (4 * (n : ℤ)) = ((4 * n : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, cSeq_natCast, cSeq_natCast]
  simp only [mem_baseFourSet_four_mul]

/-- Base-4 recurrence for `cSeq` at `4 * n + 1`. -/
theorem cSeq_four_mul_add_one (n : ℕ) : cSeq (4 * n + 1) = cSeq n := by
  have h1 : (4 * (n : ℤ) + 1) = ((4 * n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, cSeq_natCast, cSeq_natCast]
  simp only [mem_baseFourSet_four_mul_add_one]

/-- Base-4 recurrence for `cSeq` at `4 * n + 2`. -/
theorem cSeq_four_mul_add_two (n : ℕ) : cSeq (4 * n + 2) = cSeq n := by
  have h1 : (4 * (n : ℤ) + 2) = ((4 * n + 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, cSeq_natCast, cSeq_natCast]
  simp only [mem_baseFourSet_four_mul_add_two]

/-- Base-4 recurrence for `cSeq` at `4 * n + 3`. -/
theorem cSeq_four_mul_add_three (n : ℕ) :
    cSeq (4 * n + 3) = cSeq n - if n = 0 then (1 : ℤ) else 0 := by
  have h1 : (4 * (n : ℤ) + 3) = ((4 * n + 3 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, cSeq_natCast, cSeq_natCast]
  simp only [mem_baseFourSet_four_mul_add_three]
  by_cases hn : n = 0
  · subst hn
    simp [zero_mem_baseFourSet]
  · simp [hn]

/-- Every drop from `cSeq (n - 1) = 1` to `cSeq n = 0` (`n ≥ 1`) occurs at `n = 3 * 4 ^ t`. -/
theorem cSeq_drop_eq_three_mul_pow {n : ℕ} (hn : 1 ≤ n)
    (hprev : cSeq (n - 1) = 1) (hcur : cSeq n = 0) :
    ∃ t : ℕ, n = 3 * 4 ^ t := by
  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub, cSeq_natCast] at hprev
  rw [cSeq_natCast] at hcur
  have hmem : n - 1 ∈ baseFourSet := by
    by_contra hnot
    simp [hnot] at hprev
  have hnotmem : n ∉ baseFourSet := by
    intro hmemn
    simp [hmemn] at hcur
  rcases mem_baseFourSet_iff_exists_pow.mp hmem with h0 | ⟨t, ht1, ht2⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    exact (hnotmem (mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨0, by decide⟩))).elim
  · refine ⟨t, ?_⟩
    by_contra hne
    have hlt : n < 3 * 4 ^ t := by omega
    have hmemn : n ∈ baseFourSet :=
      mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨t, by omega, hlt⟩)
    exact hnotmem hmemn

/-- Every rise from `cSeq (n - 1) = 0` to `cSeq n = 1` (`n ≥ 1`) occurs at `n = 4 ^ t` with
`1 ≤ t`. -/
theorem cSeq_rise_eq_pow {n : ℕ} (hn : 1 ≤ n)
    (hprev : cSeq (n - 1) = 0) (hcur : cSeq n = 1) :
    ∃ t : ℕ, 1 ≤ t ∧ n = 4 ^ t := by
  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub, cSeq_natCast] at hprev
  rw [cSeq_natCast] at hcur
  have hnotmem : n - 1 ∉ baseFourSet := by
    intro hmem
    simp [hmem] at hprev
  have hmem : n ∈ baseFourSet := by
    by_contra hnot
    simp [hnot] at hcur
  rcases mem_baseFourSet_iff_exists_pow.mp hmem with h0 | ⟨t, ht1, ht2⟩
  · omega
  · have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl
      · exact hnotmem zero_mem_baseFourSet
      · exact hnotmem (mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨0, by decide⟩))
    refine ⟨t, ht_pos, ?_⟩
    by_contra hne
    have hgt : 4 ^ t < n := by omega
    have hmem_prev : n - 1 ∈ baseFourSet :=
      mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨t, by omega, by omega⟩)
    exact hnotmem hmem_prev

/-- The polynomial `P(X) = 1 + X + X^2 + X^3` over `ℤ`. -/
noncomputable def polyP : Polynomial ℤ :=
  1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3

/-- Definitional unfolding of `polyP`. -/
theorem polyP_def : polyP = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := rfl

/-- Coefficient formula for `polyP`: `polyP.coeff k = 1` for `k < 4` and `0` otherwise. -/
@[simp]
theorem coeff_polyP (k : ℕ) : polyP.coeff k = if k < 4 then (1 : ℤ) else 0 := by
  rw [polyP_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases Nat.lt_trichotomy k 4 with hk | rfl | hk
  · interval_cases k <;> simp
  · simp
  · have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [hk0, hk1, hk2, hk3, show ¬ k < 4 by omega]

/-- Power-series coefficient formula for `(polyP : PowerSeries ℤ)`. -/
theorem coeff_coe_polyP (k : ℕ) :
    PowerSeries.coeff k (polyP : PowerSeries ℤ) = if k < 4 then (1 : ℤ) else 0 := by
  rw [Polynomial.coeff_coe, coeff_polyP]

/-- Coercion of `polyP` into `PowerSeries ℤ`. -/
theorem polyP_coe_powerSeries :
    (polyP : PowerSeries ℤ) = 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  rw [polyP_def]
  simp

/-- The `n`-th coefficient of `baseFourSet.genSeries ℤ` equals `cSeq n`. -/
theorem coeff_genSeries_baseFourSet (n : ℕ) :
    PowerSeries.coeff n (baseFourSet.genSeries ℤ) = cSeq n := by
  rw [Set.coeff_genSeries, cSeq_natCast]

/-- The `n`-th coefficient of `(baseFourSet.genSeries ℤ) ^ h` equals `repB h n`. -/
theorem coeff_genSeries_baseFourSet_pow (h n : ℕ) :
    PowerSeries.coeff n (baseFourSet.genSeries ℤ ^ h) = repB h n := by
  rw [Set.coeff_genSeries_pow, repB_natCast]

/-- Generating power series functional equation for `baseFourSet`:
`C(X) = P(X) * C(X^4) - X^3`. -/
theorem genSeries_baseFourSet_eq :
    baseFourSet.genSeries ℤ =
      (polyP : PowerSeries ℤ) * PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ) -
        PowerSeries.X ^ 3 := by
  ext m
  rw [coeff_genSeries_baseFourSet, map_sub, PowerSeries.coeff_mul_eq_cauchyConv,
    TauCeti.cauchyConv_def, PowerSeries.coeff_X_pow]
  set q := m / 4
  set r := m % 4
  have hr : r < 4 := Nat.mod_lt m (by decide)
  have hm_eq : m = 4 * q + r := by omega
  have hsum :
      ∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i (polyP : PowerSeries ℤ) *
          PowerSeries.coeff (m - i)
            (PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ)) =
        cSeq q := by
    have hr_mem : r ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single r]
    · have hsub_eq : m - r = 4 * q := by omega
      rw [Polynomial.coeff_coe, coeff_polyP, ite_eq_left hr, one_mul, hsub_eq,
        PowerSeries.coeff_expand_mul, coeff_genSeries_baseFourSet]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_coe, coeff_polyP]
      split_ifs with hi4
      · have hndvd : ¬ 4 ∣ (m - i) := by
          intro hdvd
          have hmod0 : (m - i) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
          omega
        rw [PowerSeries.coeff_expand_of_not_dvd (4) (by decide) _ hndvd, mul_zero]
      · rw [zero_mul]
    · intro hnot
      exact (hnot hr_mem).elim
  rw [hsum]
  rw [hm_eq]
  interval_cases r
  · have hm3 : 4 * q + 0 ≠ 3 := by omega
    rw [ite_eq_right hm3, sub_zero, add_zero]
    push_cast
    exact cSeq_four_mul q
  · have hm3 : 4 * q + 1 ≠ 3 := by omega
    rw [ite_eq_right hm3, sub_zero]
    push_cast
    exact cSeq_four_mul_add_one q
  · have hm3 : 4 * q + 2 ≠ 3 := by omega
    rw [ite_eq_right hm3, sub_zero]
    push_cast
    exact cSeq_four_mul_add_two q
  · by_cases hq : q = 0
    · rw [hq]
      simp only [mul_zero, zero_add, ↓reduceIte]
      have hc3 := cSeq_four_mul_add_three 0
      simpa using hc3
    · have hm3 : 4 * q + 3 ≠ 3 := by omega
      rw [ite_eq_right hm3, sub_zero]
      have hc3 := cSeq_four_mul_add_three q
      simp only [hq, ↓reduceIte, sub_zero] at hc3
      push_cast
      exact hc3

/-! ### 4. Counting function and asymptotic density bounds -/

/-- Value of `baseFourSet.natCount` at `0`. -/
@[simp]
theorem baseFourSet_natCount_zero : baseFourSet.natCount 0 = 1 := by
  rw [Set.natCount_zero, ite_eq_left zero_mem_baseFourSet]

private lemma baseFourSet_inter_Ico_pow (t : ℕ) :
    baseFourSet ∩ Set.Ico (4 ^ t) (4 ^ (t + 1)) = Set.Ico (4 ^ t) (3 * 4 ^ t) := by
  ext m
  simp only [Set.mem_inter_iff, Set.mem_Ico]
  constructor
  · rintro ⟨hmB, h1, h2⟩
    have hm0 : m ≠ 0 := by
      have : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
      omega
    rcases mem_baseFourSet_iff_exists_pow.mp hmB with rfl | ⟨j, hj1, hj2⟩
    · exact (hm0 rfl).elim
    · have hjt : j = t := pow_interval_unique ⟨hj1, by omega⟩
        ⟨h1, by simpa [pow_succ'] using h2⟩
      subst hjt
      exact ⟨h1, hj2⟩
  · rintro ⟨h1, h2⟩
    have h4 : 3 * 4 ^ t ≤ 4 ^ (t + 1) := by
      rw [pow_succ']
      omega
    exact ⟨mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨t, h1, h2⟩), h1, lt_of_lt_of_le h2 h4⟩

private lemma baseFourSet_disjoint_Ico_three_mul (t : ℕ) :
    Disjoint baseFourSet (Set.Ico (3 * 4 ^ t) (4 ^ (t + 1))) := by
  rw [Set.disjoint_left]
  intro m hmB hmI
  rcases hmI with ⟨h1, h2⟩
  have h1' : 4 ^ t ≤ m := by
    have : 4 ^ t ≤ 3 * 4 ^ t := by omega
    exact this.trans h1
  have hm_inter : m ∈ baseFourSet ∩ Set.Ico (4 ^ t) (4 ^ (t + 1)) := ⟨hmB, h1', h2⟩
  rw [baseFourSet_inter_Ico_pow] at hm_inter
  exact (Nat.not_le.mpr hm_inter.2) h1

private lemma ncard_Ico_nat (a b : ℕ) : (Set.Ico a b).ncard = b - a := by
  have hcoe : ((Finset.Ico a b : Finset ℕ) : Set ℕ) = Set.Ico a b := by
    ext k; simp
  rw [← hcoe, Set.ncard_coe_finset, Nat.card_Ico]

/-- Exact count at `4 ^ t - 1` for `t ≥ 1`:
`3 * baseFourSet.natCount (4 ^ t - 1) = 2 * 4 ^ t + 1`. -/
theorem baseFourSet_natCount_four_pow_sub_one {t : ℕ} (ht : 1 ≤ t) :
    3 * baseFourSet.natCount (4 ^ t - 1) = 2 * 4 ^ t + 1 := by
  refine Nat.le_induction ?_ ?_ t ht
  · have hIoc : Set.Ioc 0 3 = Set.Ico 1 4 := by
      ext m; simp only [Set.mem_Ioc, Set.mem_Ico]; omega
    have h_eq : baseFourSet ∩ Set.Ico 1 4 = Set.Ico 1 3 := by
      simpa using baseFourSet_inter_Ico_pow 0
    rw [show 4 ^ 1 - 1 = 3 by decide, Set.natCount_eq_add_ncard_Ioc baseFourSet (by decide : 0 ≤ 3),
      hIoc, h_eq, ncard_Ico_nat, baseFourSet_natCount_zero]
    decide
  · intro k hk ih
    have hp_k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have hp_succ : 4 ^ k ≤ 4 ^ (k + 1) := by rw [pow_succ']; omega
    have hle : 4 ^ k - 1 ≤ 4 ^ (k + 1) - 1 := by omega
    have hIoc : Set.Ioc (4 ^ k - 1) (4 ^ (k + 1) - 1) = Set.Ico (4 ^ k) (4 ^ (k + 1)) := by
      ext m
      simp only [Set.mem_Ioc, Set.mem_Ico]
      omega
    rw [Set.natCount_eq_add_ncard_Ioc baseFourSet hle, hIoc, baseFourSet_inter_Ico_pow,
      ncard_Ico_nat]
    have hdiff : 3 * 4 ^ k - 4 ^ k = 2 * 4 ^ k := by omega
    rw [hdiff, mul_add, ih, pow_succ']
    omega

private lemma baseFourSet_natCount_four_pow_sub_one_all (t : ℕ) :
    3 * baseFourSet.natCount (4 ^ t - 1) = 2 * 4 ^ t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact baseFourSet_natCount_four_pow_sub_one ht

/-- Exact count at `3 * 4 ^ t - 1`:
`3 * baseFourSet.natCount (3 * 4 ^ t - 1) = 8 * 4 ^ t + 1`. -/
theorem baseFourSet_natCount_three_mul_four_pow_sub_one (t : ℕ) :
    3 * baseFourSet.natCount (3 * 4 ^ t - 1) = 8 * 4 ^ t + 1 := by
  have hp_t : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
  have hle : 4 ^ t - 1 ≤ 3 * 4 ^ t - 1 := by omega
  have hIoc : Set.Ioc (4 ^ t - 1) (3 * 4 ^ t - 1) = Set.Ico (4 ^ t) (3 * 4 ^ t) := by
    ext m
    simp only [Set.mem_Ioc, Set.mem_Ico]
    omega
  have hsub : Set.Ico (4 ^ t) (3 * 4 ^ t) ⊆ baseFourSet := by
    intro m hm
    exact mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨t, hm.1, hm.2⟩)
  have hinter : baseFourSet ∩ Set.Ico (4 ^ t) (3 * 4 ^ t) = Set.Ico (4 ^ t) (3 * 4 ^ t) :=
    Set.inter_eq_right.mpr hsub
  rw [Set.natCount_eq_add_ncard_Ioc baseFourSet hle, hIoc, hinter, ncard_Ico_nat]
  have hdiff : 3 * 4 ^ t - 4 ^ t = 2 * 4 ^ t := by omega
  rw [hdiff, mul_add, baseFourSet_natCount_four_pow_sub_one_all t]
  omega

private lemma baseFourSet_natCount_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) :
    2 * n < 3 * baseFourSet.natCount n ∧ 9 * baseFourSet.natCount n ≤ 8 * n + 11 := by
  set t := Nat.log 4 n
  have h1 : 4 ^ t ≤ n := Nat.pow_log_le_self 4 (by omega)
  have h2 : n < 4 ^ (t + 1) := by
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  have hp_t : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
  by_cases hmid : n < 3 * 4 ^ t
  · have hle : 4 ^ t - 1 ≤ n := by omega
    have hIoc : Set.Ioc (4 ^ t - 1) n = Set.Ico (4 ^ t) (n + 1) := by
      ext m
      simp only [Set.mem_Ioc, Set.mem_Ico]
      omega
    have hsub : Set.Ico (4 ^ t) (n + 1) ⊆ baseFourSet := by
      intro m hm
      rw [Set.mem_Ico] at hm
      exact mem_baseFourSet_iff_exists_pow.mpr (Or.inr ⟨t, hm.1, by omega⟩)
    have hinter : baseFourSet ∩ Set.Ico (4 ^ t) (n + 1) = Set.Ico (4 ^ t) (n + 1) :=
      Set.inter_eq_right.mpr hsub
    have hcnt : baseFourSet.natCount n = baseFourSet.natCount (4 ^ t - 1) + (n + 1 - 4 ^ t) := by
      rw [Set.natCount_eq_add_ncard_Ioc baseFourSet hle, hIoc, hinter, ncard_Ico_nat]
    have h3 : 3 * baseFourSet.natCount n = 3 * n - 4 ^ t + 4 := by
      have hbase := baseFourSet_natCount_four_pow_sub_one_all t
      rw [hcnt, mul_add]
      omega
    omega
  · have hge : 3 * 4 ^ t ≤ n := Nat.not_lt.mp hmid
    have hle : 3 * 4 ^ t - 1 ≤ n := by omega
    have hIoc_sub : Set.Ioc (3 * 4 ^ t - 1) n ⊆ Set.Ico (3 * 4 ^ t) (4 ^ (t + 1)) := by
      intro m hm
      simp only [Set.mem_Ioc, Set.mem_Ico] at hm ⊢
      omega
    have hdisj : Disjoint baseFourSet (Set.Ioc (3 * 4 ^ t - 1) n) :=
      (baseFourSet_disjoint_Ico_three_mul t).mono_right hIoc_sub
    have hcnt : baseFourSet.natCount n = baseFourSet.natCount (3 * 4 ^ t - 1) :=
      Set.natCount_eq_of_disjoint_Ioc hle hdisj
    have h3 : 3 * baseFourSet.natCount n = 8 * 4 ^ t + 1 := by
      rw [hcnt, baseFourSet_natCount_three_mul_four_pow_sub_one t]
    have h4 : 4 ^ (t + 1) = 4 * 4 ^ t := pow_succ' 4 t
    omega

/-- Linear lower bound `M ≤ 6 * baseFourSet.natCount M` for positive `M`. -/
theorem le_six_mul_baseFourSet_natCount {M : ℕ} (hM : 1 ≤ M) :
    M ≤ 6 * baseFourSet.natCount M := by
  have h := (baseFourSet_natCount_bounds_of_pos hM).1
  omega

/-- Real linear lower bound `(M : ℝ) / 6 ≤ (baseFourSet.natCount M : ℝ)`. -/
theorem baseFourSet_natCount_ge_div_six (M : ℕ) :
    (M : ℝ) / 6 ≤ (baseFourSet.natCount M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h : (M : ℝ) ≤ 6 * (baseFourSet.natCount M : ℝ) := by
      exact_mod_cast le_six_mul_baseFourSet_natCount hM
    linarith

private lemma baseFourSet_natCount_div_ge {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) / 3 ≤ (baseFourSet.natCount n : ℝ) / n := by
  have hnat : (2 * n : ℝ) < 3 * (baseFourSet.natCount n : ℝ) := by
    exact_mod_cast (baseFourSet_natCount_bounds_of_pos hn).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) hn_pos]
  linarith

private lemma baseFourSet_natCount_div_le_two {n : ℕ} (hn : 1 ≤ n) :
    (baseFourSet.natCount n : ℝ) / n ≤ 2 := by
  have hnat : baseFourSet.natCount n ≤ n + 1 := Set.natCount_le_add_one baseFourSet n
  have hreal : (baseFourSet.natCount n : ℝ) ≤ 2 * (n : ℝ) := by
    have : baseFourSet.natCount n ≤ 2 * n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (div_le_iff₀ hn_pos).mpr hreal

private lemma isBoundedUnder_ge_baseFourSet_natCount_div :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n) :=
  ⟨2 / 3, Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ baseFourSet_natCount_div_ge hn⟩⟩

private lemma isBoundedUnder_le_baseFourSet_natCount_div :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n) :=
  ⟨2, Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ baseFourSet_natCount_div_le_two hn⟩⟩

private lemma add_one_le_four_pow (n : ℕ) : n + 1 ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    omega

/-- Exact lower asymptotic density `Filter.liminf (natCount n / n) = 2 / 3`. -/
theorem liminf_baseFourSet_natCount_div :
    Filter.liminf (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n) Filter.atTop = 2 / 3 := by
  set u : ℕ → ℝ := fun n ↦ (baseFourSet.natCount n : ℝ) / n
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    isBoundedUnder_ge_baseFourSet_natCount_div
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    isBoundedUnder_le_baseFourSet_natCount_div.isCoboundedUnder_flip
  have hlower : (2 : ℝ) / 3 ≤ Filter.liminf u Filter.atTop :=
    Filter.le_liminf_of_le hcobdd_ge
      (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ baseFourSet_natCount_div_ge hn⟩)
  have hupper : Filter.liminf u Filter.atTop ≤ 2 / 3 := by
    rw [Filter.liminf_le_iff hcobdd_ge hbdd_ge]
    intro y hy
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    rw [Filter.frequently_atTop]
    intro N
    set t := max N K + 1
    set m := 4 ^ t - 1
    have h4t : t + 1 ≤ 4 ^ t := add_one_le_four_pow t
    have hm_ge_N : N ≤ m := by omega
    have hm_ge_K : K + 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hcnt_eq : 3 * (baseFourSet.natCount m : ℝ) = 2 * (m : ℝ) + 3 := by
      have hm1 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
      have hnat : 3 * baseFourSet.natCount m = 2 * m + 3 := by
        have h := baseFourSet_natCount_four_pow_sub_one (t := t) (by omega)
        dsimp only [m]; omega
      exact_mod_cast hnat
    have hu_eq : u m = 2 / 3 + 1 / (m : ℝ) := by
      dsimp only [u]; field_simp [hm_pos.ne']; linarith
    have hdiv_le : 1 / (m : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm_ge_K)
    exact ⟨m, hm_ge_N, by linarith⟩
  exact le_antisymm hupper hlower

/-- Exact upper asymptotic density `Filter.limsup (natCount n / n) = 8 / 9`. -/
theorem limsup_baseFourSet_natCount_div :
    Filter.limsup (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n) Filter.atTop = 8 / 9 := by
  set u : ℕ → ℝ := fun n ↦ (baseFourSet.natCount n : ℝ) / n
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    isBoundedUnder_le_baseFourSet_natCount_div
  have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    isBoundedUnder_ge_baseFourSet_natCount_div.isCoboundedUnder_flip
  have hupper : Filter.limsup u Filter.atTop ≤ 8 / 9 := by
    rw [Filter.limsup_le_iff hcobdd_le hbdd_le]
    intro y hy
    have hε : 0 < (9 / 11 : ℝ) * (y - 8 / 9) := mul_pos (by norm_num) (sub_pos.mpr hy)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨K + 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnat : 9 * (baseFourSet.natCount n : ℝ) ≤ 8 * (n : ℝ) + 11 := by
      exact_mod_cast (baseFourSet_natCount_bounds_of_pos hn1).2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle_bound : u n ≤ 8 / 9 + 11 / (9 * (n : ℝ)) := by
      dsimp only [u]; rw [div_le_iff₀ hn_pos]
      have hmul : (8 / 9 + 11 / (9 * (n : ℝ))) * (n : ℝ) = (8 * (n : ℝ) + 11) / 9 := by
        field_simp [hn_pos.ne']
      linarith
    have hdiv : 1 / (n : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
    have h11 : 11 / (9 * (n : ℝ)) = (11 / 9 : ℝ) * (1 / (n : ℝ)) := by ring
    have h11' : (11 / 9 : ℝ) * (1 / ((K : ℝ) + 1)) < y - 8 / 9 := by
      have := mul_lt_mul_of_pos_left hK (by norm_num : (0 : ℝ) < 11 / 9)
      linarith
    have hmul_le : (11 / 9 : ℝ) * (1 / (n : ℝ)) ≤ (11 / 9 : ℝ) * (1 / ((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    linarith
  have hlower : 8 / 9 ≤ Filter.limsup u Filter.atTop := by
    refine Filter.le_limsup_of_frequently_le ?_ hbdd_le
    rw [Filter.frequently_atTop]
    intro N
    set m := 3 * 4 ^ N - 1
    have h4N : N + 1 ≤ 4 ^ N := add_one_le_four_pow N
    have hm_ge_N : N ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hcnt_eq : 3 * (baseFourSet.natCount m : ℝ) = 8 * (4 : ℝ) ^ N + 1 := by
      exact_mod_cast baseFourSet_natCount_three_mul_four_pow_sub_one N
    have h89 : (8 : ℝ) / 9 ≤ u m := by
      dsimp only [u]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have hm_real : (m : ℝ) = 3 * (4 : ℝ) ^ N - 1 := by
        have h1 : 1 ≤ 3 * 4 ^ N := by omega
        have : (m : ℤ) = 3 * (4 : ℤ) ^ N - 1 := by
          dsimp only [m]; rw [Nat.cast_sub h1]; push_cast; rfl
        exact_mod_cast this
      linarith
    exact ⟨m, hm_ge_N, h89⟩
  exact le_antisymm hupper hlower

/-- The asymptotic density `lim_{n → ∞} baseFourSet.natCount n / n` does not exist. -/
theorem not_exists_tendsto_baseFourSet_natCount_div :
    ¬ ∃ α : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (baseFourSet.natCount n : ℝ) / n) Filter.atTop (nhds α) := by
  rintro ⟨α, hα⟩
  have hinf : α = 2 / 3 := hα.liminf_eq.symm.trans liminf_baseFourSet_natCount_div
  have hsup : α = 8 / 9 := hα.limsup_eq.symm.trans limsup_baseFourSet_natCount_div
  linarith

end Papers.arxiv_2606_28849
