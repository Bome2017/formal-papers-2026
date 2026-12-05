module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Positivity

/-!
# Iterated Remainder Sets, Engel Remainders, and Remainder Bands

Foundational definitions and structural bounds for the Pierce and Engel iterated remainder sets
$S_j(n)$ and $T_j(n)$, the Engel remainder operation $(-n) \bmod k$, half-open and open
remainder bands $I_t(n)$, $I_t^\circ(n)$, $J_t(n)$, $J_t^\circ(n)$, disjoint band decompositions,
uniform tail bounds, and arithmetic-progression counting bounds inside intervals and bands.

## Main declarations

- **Engel remainder operation**:
  - `Papers.arxiv_2609_24412.engelMod`, `Papers.arxiv_2609_24412.engelMod_def`,
    `Papers.arxiv_2609_24412.engelMod_zero_right`, `Papers.arxiv_2609_24412.engelMod_zero_left`,
    `Papers.arxiv_2609_24412.engelMod_lt`, `Papers.arxiv_2609_24412.engelMod_eq_zero_iff`,
    `Papers.arxiv_2609_24412.engelMod_coe_eq_neg_emod`,
    `Papers.arxiv_2609_24412.engelMod_eq_of_mul_sub`,
    `Papers.arxiv_2609_24412.exists_mul_eq_add_engelMod`,
    `Papers.arxiv_2609_24412.dvd_add_engelMod`.
- **Iterated remainder sets and cardinalities**:
  - `Papers.arxiv_2609_24412.pierceRemainderSet`, `Papers.arxiv_2609_24412.pierceCard`,
    `Papers.arxiv_2609_24412.engelRemainderSet`, `Papers.arxiv_2609_24412.engelCard`,
    `Papers.arxiv_2609_24412.pierceCard_le_n`, `Papers.arxiv_2609_24412.engelCard_le_n`,
    `Papers.arxiv_2609_24412.mul_lt_of_mem_pierceRemainderSet_pos`,
    `Papers.arxiv_2609_24412.mem_pierceRemainderSet_lt_n`,
    `Papers.arxiv_2609_24412.mem_engelRemainderSet_lt_n`,
    `Papers.arxiv_2609_24412.engelCard_zero_div_tendsto`,
    `Papers.arxiv_2609_24412.pierceRemainderSet_eq_empty_of_eq_singleton_zero`,
    `Papers.arxiv_2609_24412.engelRemainderSet_eq_empty_of_eq_singleton_zero`.
- **Half-open and open remainder bands, decompositions, and tail bounds**:
  - `Papers.arxiv_2609_24412.pierceBand`, `Papers.arxiv_2609_24412.pierceBandOpen`,
    `Papers.arxiv_2609_24412.engelBand`, `Papers.arxiv_2609_24412.engelBandOpen`,
    `Papers.arxiv_2609_24412.mem_pierceBand_iff_real`,
    `Papers.arxiv_2609_24412.mem_pierceBandOpen_iff_real`,
    `Papers.arxiv_2609_24412.mem_engelBand_iff_real`,
    `Papers.arxiv_2609_24412.mem_engelBandOpen_iff_real`,
    `Papers.arxiv_2609_24412.pairwise_disjoint_pierceBand`,
    `Papers.arxiv_2609_24412.pairwise_disjoint_engelBand`,
    `Papers.arxiv_2609_24412.disjoint_pierceRemainderSet_pierceBand_of_lt`,
    `Papers.arxiv_2609_24412.erase_zero_pierceRemainderSet_eq_biUnion`,
    `Papers.arxiv_2609_24412.erase_zero_engelRemainderSet_eq_biUnion`,
    `Papers.arxiv_2609_24412.pierceCard_erase_zero_eq_sum`,
    `Papers.arxiv_2609_24412.engelCard_erase_zero_eq_sum`,
    `Papers.arxiv_2609_24412.sum_pierceBand_gt_le`,
    `Papers.arxiv_2609_24412.sum_engelBand_gt_le`.
- **Interval and band arithmetic-progression counting**:
  - `Papers.arxiv_2609_24412.card_Ioc_filter_modEq_sub_le`,
    `Papers.arxiv_2609_24412.card_Icc_filter_modEq_sub_le`,
    `Papers.arxiv_2609_24412.abs_card_pierceBand_sub_le`,
    `Papers.arxiv_2609_24412.abs_card_engelBand_sub_le`,
    `Papers.arxiv_2609_24412.abs_card_pierceBand_filter_modEq_sub_le`,
    `Papers.arxiv_2609_24412.abs_card_engelBand_filter_modEq_sub_le`,
    `Papers.arxiv_2609_24412.exists_mem_pierceBandOpen_modEq`,
    `Papers.arxiv_2609_24412.exists_mem_engelBandOpen_modEq`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 1 (`S_j(n)`, `s_j(n)`, `T_j(n)`, `t_j(n)`):
  `Papers.arxiv_2609_24412.pierceRemainderSet`,
  `Papers.arxiv_2609_24412.pierceCard`, `Papers.arxiv_2609_24412.engelRemainderSet`,
  `Papers.arxiv_2609_24412.engelCard`, `Papers.arxiv_2609_24412.engelMod`.
- Section 3 (`I_t(n)`, `I_t^\circ(n)`, `J_t(n)`, `J_t^\circ(n)`):
  `Papers.arxiv_2609_24412.pierceBand`, `Papers.arxiv_2609_24412.pierceBandOpen`,
  `Papers.arxiv_2609_24412.engelBand`, `Papers.arxiv_2609_24412.engelBandOpen`.
- Section 4 (empty bands, disjoint decompositions, and uniform tail bounds):
  `Papers.arxiv_2609_24412.disjoint_pierceRemainderSet_pierceBand_of_lt`,
  `Papers.arxiv_2609_24412.erase_zero_pierceRemainderSet_eq_biUnion`,
  `Papers.arxiv_2609_24412.erase_zero_engelRemainderSet_eq_biUnion`,
  `Papers.arxiv_2609_24412.sum_pierceBand_gt_le`, `Papers.arxiv_2609_24412.sum_engelBand_gt_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24412

/-!
### Engel remainder operation
-/

/-- The Engel remainder $(-n) \bmod k$, equal to $0$ when $k = 0$ or $k \mid n$, and
$k - (n \bmod k)$ otherwise. -/
def engelMod (n k : ℕ) : ℕ :=
  if k = 0 then 0 else if n % k = 0 then 0 else k - n % k

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelMod`. -/
theorem engelMod_def (n k : ℕ) :
    engelMod n k = if k = 0 then 0 else if n % k = 0 then 0 else k - n % k :=
  rfl

/-- Evaluating `engelMod` at `k = 0` gives `0`. -/
@[simp, grind =]
theorem engelMod_zero_right (n : ℕ) : engelMod n 0 = 0 := by
  simp [engelMod_def]

/-- Evaluating `engelMod` at `n = 0` gives `0`. -/
@[simp, grind =]
theorem engelMod_zero_left (k : ℕ) : engelMod 0 k = 0 := by
  simp [engelMod_def]

/-- Evaluating `engelMod` at `k = 1` gives `0`. -/
@[simp, grind =]
theorem engelMod_one (n : ℕ) : engelMod n 1 = 0 := by
  rw [engelMod_def, Nat.mod_one]
  simp

/-- Evaluating `engelMod n n` gives `0`. -/
@[simp, grind =]
theorem engelMod_self (n : ℕ) : engelMod n n = 0 := by
  simp [engelMod_def]

/-- For `0 < k`, `engelMod n k` is strictly less than `k`. -/
theorem engelMod_lt {n k : ℕ} (hk : 0 < k) : engelMod n k < k := by
  rw [engelMod_def]
  split_ifs with hk0 hmod
  · exact absurd hk0 hk.ne'
  · exact hk
  · have hpos : 0 < n % k := Nat.pos_of_ne_zero hmod
    exact Nat.sub_lt hk hpos

/-- For `0 < k`, `engelMod n k = 0` if and only if `k ∣ n`. -/
@[simp]
theorem engelMod_eq_zero_iff {n k : ℕ} (hk : 0 < k) : engelMod n k = 0 ↔ k ∣ n := by
  rw [engelMod_def, ite_eq_right (fun hk0 ↦ absurd hk0 hk.ne'), Nat.dvd_iff_mod_eq_zero]
  split_ifs with hmod
  · simp [hmod]
  · have hlt : n % k < k := Nat.mod_lt n hk
    constructor
    · intro h
      omega
    · intro h
      exact absurd h hmod

/-- If `k ∣ n`, then `engelMod n k = 0`. -/
theorem engelMod_eq_zero_of_dvd {n k : ℕ} (h : k ∣ n) : engelMod n k = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · exact (engelMod_eq_zero_iff (Nat.pos_of_ne_zero hk)).mpr h

/-- Coercing `engelMod n k` to `ℤ` equals `(-n) % k` for `0 < k`. -/
theorem engelMod_coe_eq_neg_emod {n k : ℕ} (hk : 0 < k) :
    (engelMod n k : ℤ) = (-(n : ℤ)) % (k : ℤ) := by
  have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr hk
  rw [engelMod_def, ite_eq_right (fun hk0 ↦ absurd hk0 hk.ne')]
  split_ifs with hmod
  · simp only [Nat.cast_zero]
    symm
    rw [Int.emod_eq_zero_of_dvd]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hmod))
  · have hmod_lt : n % k < k := Nat.mod_lt n hk
    rw [Nat.cast_sub hmod_lt.le]
    have hdiv : (-(n : ℤ)) = (-((n / k : ℕ) : ℤ) - 1) * k + ((k : ℤ) - (n % k : ℕ)) := by
      have hdm : (n / k) * k + n % k = n := by
        rw [mul_comm]
        exact Nat.div_add_mod n k
      zify [hdm]
      linarith
    rw [hdiv, Int.mul_add_emod_self_right, Int.emod_eq_of_lt]
    · have : n % k ≤ k := hmod_lt.le
      omega
    · have hpos : 0 < n % k := Nat.pos_of_ne_zero hmod
      omega

/-- If `r < k` and `q * k = n + r`, then `r = engelMod n k`. -/
theorem engelMod_eq_of_mul_sub {n k q r : ℕ} (hr : r < k) (h : q * k = n + r) :
    r = engelMod n k := by
  have hk : 0 < k := Nat.zero_lt_of_lt hr
  have hmod : (r : ℤ) = (-(n : ℤ)) % (k : ℤ) := by
    rw [← Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr)]
    have hz : (r : ℤ) = -(n : ℤ) + (q : ℤ) * (k : ℤ) := by omega
    rw [hz, Int.add_mul_emod_self_right]
  rw [← engelMod_coe_eq_neg_emod hk] at hmod
  exact Int.ofNat.inj hmod

/-- For `0 < n` and `0 < k`, there exists `q ≥ 1` with `q * k = n + engelMod n k` and
`engelMod n k < k`. -/
theorem exists_mul_eq_add_engelMod {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∃ q : ℕ, 1 ≤ q ∧ q * k = n + engelMod n k ∧ engelMod n k < k := by
  rw [engelMod_def, ite_eq_right (fun hk0 ↦ absurd hk0 hk.ne')]
  split_ifs with hmod
  · have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨n / k, Nat.div_pos (Nat.le_of_dvd hn hdvd) hk, ?_, hk⟩
    rw [add_zero, Nat.div_mul_cancel hdvd]
  · have hlt : n % k < k := Nat.mod_lt n hk
    refine ⟨n / k + 1, Nat.le_add_left 1 (n / k), ?_, Nat.sub_lt hk (Nat.pos_of_ne_zero hmod)⟩
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hle : n % k ≤ k := hlt.le
    calc
      (n / k + 1) * k = k * (n / k) + k := by ring
      _ = k * (n / k) + (n % k + (k - n % k)) := by rw [Nat.add_sub_cancel' hle]
      _ = (k * (n / k) + n % k) + (k - n % k) := by omega
      _ = n + (k - n % k) := by rw [hdm]

/-- For `0 < k`, `k` divides `n + engelMod n k`. -/
theorem dvd_add_engelMod {n k : ℕ} (hk : 0 < k) : k ∣ n + engelMod n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨q, _, hq, _⟩ := exists_mul_eq_add_engelMod hn hk
    exact ⟨q, by rw [← hq, mul_comm]⟩

/-!
### Iterated remainder sets and cardinalities
-/

/-- The Pierce iterated remainder set $S_j(n)$: $S_0(n) = \{1, \dots, \lfloor n/2 \rfloor\}$ and
$S_{j+1}(n) = \{n \bmod k : k \in S_j(n) \setminus \{0\}\}$. -/
def pierceRemainderSet (n : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.Icc 1 (n / 2)
  | j + 1 => ((pierceRemainderSet n j).erase 0).image (fun k ↦ n % k)

/-- Base case $S_0(n) = \{1, \dots, \lfloor n / 2 \rfloor\}$. -/
@[simp, grind =]
theorem pierceRemainderSet_zero (n : ℕ) :
    pierceRemainderSet n 0 = Finset.Icc 1 (n / 2) :=
  rfl

/-- Inductive step for $S_{j+1}(n)$. -/
@[simp, grind =]
theorem pierceRemainderSet_succ (n j : ℕ) :
    pierceRemainderSet n (j + 1) = ((pierceRemainderSet n j).erase 0).image (fun k ↦ n % k) :=
  rfl

/-- Membership characterization for $S_{j+1}(n)$. -/
theorem mem_pierceRemainderSet_succ {n j r : ℕ} :
    r ∈ pierceRemainderSet n (j + 1) ↔ ∃ k ∈ pierceRemainderSet n j, k ≠ 0 ∧ n % k = r := by
  rw [pierceRemainderSet_succ, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_erase] at hk
    exact ⟨k, hk.2, hk.1, rfl⟩
  · rintro ⟨k, hk, hk0, rfl⟩
    exact ⟨k, Finset.mem_erase.mpr ⟨hk0, hk⟩, rfl⟩

/-- The cardinality $s_j(n) = |S_j(n)|$. -/
def pierceCard (n j : ℕ) : ℕ :=
  (pierceRemainderSet n j).card

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceCard`. -/
theorem pierceCard_def (n j : ℕ) : pierceCard n j = (pierceRemainderSet n j).card :=
  rfl

/-- Cardinality of $S_0(n)$ is $\lfloor n/2 \rfloor$. -/
@[simp, grind =]
theorem pierceCard_zero (n : ℕ) : pierceCard n 0 = n / 2 := by
  simp [pierceCard_def]

/-- Successive cardinalities $s_j(n)$ are nonincreasing in $j$. -/
theorem pierceCard_succ_le (n j : ℕ) : pierceCard n (j + 1) ≤ pierceCard n j := by
  rw [pierceCard_def, pierceCard_def, pierceRemainderSet_succ]
  exact Finset.card_image_le.trans (Finset.card_erase_le)

/-- For all $n$ and $j$, $s_j(n) \le n$. -/
theorem pierceCard_le_n (n j : ℕ) : pierceCard n j ≤ n := by
  induction j with
  | zero =>
    rw [pierceCard_zero]
    exact Nat.div_le_self n 2
  | succ j ih => exact (pierceCard_succ_le n j).trans ih

/-- The Engel iterated remainder set $T_j(n)$: $T_0(n) = \{1, \dots, n - 1\}$ and
$T_{j+1}(n) = \{(-n) \bmod k : k \in T_j(n) \setminus \{0\}\}$. -/
def engelRemainderSet (n : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.Icc 1 (n - 1)
  | j + 1 => ((engelRemainderSet n j).erase 0).image (fun k ↦ engelMod n k)

/-- Base case $T_0(n) = \{1, \dots, n - 1\}$. -/
@[simp, grind =]
theorem engelRemainderSet_zero (n : ℕ) :
    engelRemainderSet n 0 = Finset.Icc 1 (n - 1) :=
  rfl

/-- Inductive step for $T_{j+1}(n)$. -/
@[simp, grind =]
theorem engelRemainderSet_succ (n j : ℕ) :
    engelRemainderSet n (j + 1) =
      ((engelRemainderSet n j).erase 0).image (fun k ↦ engelMod n k) :=
  rfl

/-- Membership characterization for $T_{j+1}(n)$. -/
theorem mem_engelRemainderSet_succ {n j r : ℕ} :
    r ∈ engelRemainderSet n (j + 1) ↔
      ∃ k ∈ engelRemainderSet n j, k ≠ 0 ∧ engelMod n k = r := by
  rw [engelRemainderSet_succ, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_erase] at hk
    exact ⟨k, hk.2, hk.1, rfl⟩
  · rintro ⟨k, hk, hk0, rfl⟩
    exact ⟨k, Finset.mem_erase.mpr ⟨hk0, hk⟩, rfl⟩

/-- The cardinality $t_j(n) = |T_j(n)|$. -/
def engelCard (n j : ℕ) : ℕ :=
  (engelRemainderSet n j).card

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelCard`. -/
theorem engelCard_def (n j : ℕ) : engelCard n j = (engelRemainderSet n j).card :=
  rfl

/-- Cardinality of $T_0(n)$ is $n - 1$. -/
@[simp, grind =]
theorem engelCard_zero (n : ℕ) : engelCard n 0 = n - 1 := by
  simp [engelCard_def]

/-- Successive cardinalities $t_j(n)$ are nonincreasing in $j$. -/
theorem engelCard_succ_le (n j : ℕ) : engelCard n (j + 1) ≤ engelCard n j := by
  rw [engelCard_def, engelCard_def, engelRemainderSet_succ]
  exact Finset.card_image_le.trans (Finset.card_erase_le)

/-- For all $n$ and $j$, $t_j(n) \le n$. -/
theorem engelCard_le_n (n j : ℕ) : engelCard n j ≤ n := by
  induction j with
  | zero =>
    rw [engelCard_zero]
    exact Nat.sub_le n 1
  | succ j ih => exact (engelCard_succ_le n j).trans ih

/-- Every positive element $r \in S_j(n)$ with $j \ge 1$ satisfies $(j + 2) r < n$. -/
theorem mul_lt_of_mem_pierceRemainderSet_pos {n j r : ℕ} (hj : 1 ≤ j)
    (hr : r ∈ pierceRemainderSet n j) (hr_pos : 0 < r) : (j + 2) * r < n := by
  induction j, hj using Nat.le_induction generalizing r with
  | base =>
    rw [mem_pierceRemainderSet_succ] at hr
    obtain ⟨k, hk, hk0, rfl⟩ := hr
    rw [pierceRemainderSet_zero, Finset.mem_Icc] at hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hq : 2 ≤ n / k := by
      refine (Nat.le_div_iff_mul_le hk_pos).mpr ?_
      have : k ≤ n / 2 := hk.2
      omega
    have hrk : n % k < k := Nat.mod_lt n hk_pos
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    nlinarith
  | succ j hj ih =>
    rw [mem_pierceRemainderSet_succ] at hr
    obtain ⟨k, hk, hk0, rfl⟩ := hr
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hprev : (j + 2) * k < n := ih hk hk_pos
    have hq : j + 2 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr hprev.le
    have hrk : n % k < k := Nat.mod_lt n hk_pos
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    nlinarith

/-- For $n > 0$, every element of $S_j(n)$ is strictly less than $n$. -/
theorem mem_pierceRemainderSet_lt_n {n j r : ℕ} (hn : 0 < n)
    (hr : r ∈ pierceRemainderSet n j) : r < n := by
  induction j generalizing r with
  | zero =>
    rw [pierceRemainderSet_zero, Finset.mem_Icc] at hr
    exact hr.2.trans_lt (Nat.div_lt_self hn (by decide))
  | succ j ih =>
    rw [mem_pierceRemainderSet_succ] at hr
    obtain ⟨k, hk, hk0, rfl⟩ := hr
    exact (Nat.mod_lt n (Nat.pos_of_ne_zero hk0)).trans (ih hk)

/-- For $n > 0$, every element of $T_j(n)$ is strictly less than $n$. -/
theorem mem_engelRemainderSet_lt_n {n j r : ℕ} (hn : 0 < n)
    (hr : r ∈ engelRemainderSet n j) : r < n := by
  induction j generalizing r with
  | zero =>
    rw [engelRemainderSet_zero, Finset.mem_Icc] at hr
    exact hr.2.trans_lt (Nat.sub_lt hn zero_lt_one)
  | succ j ih =>
    rw [mem_engelRemainderSet_succ] at hr
    obtain ⟨k, hk, hk0, rfl⟩ := hr
    exact (engelMod_lt (Nat.pos_of_ne_zero hk0)).trans (ih hk)

/-- The normalized base Engel cardinality $t_0(n) / n$ converges to $1$ as $n \to \infty$. -/
theorem engelCard_zero_div_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ (engelCard n 0 : ℝ) / n) Filter.atTop (nhds 1) := by
  have h_eq : ∀ᶠ n : ℕ in Filter.atTop, 1 - 1 / (n : ℝ) = (engelCard n 0 : ℝ) / n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [engelCard_zero, Nat.cast_sub hn, Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Filter.Tendsto.congr' h_eq ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private theorem pierceRemainderSet_add_of_eq_empty {n r m : ℕ}
    (hr : pierceRemainderSet n r = ∅) : pierceRemainderSet n (r + m) = ∅ := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [← Nat.add_assoc, pierceRemainderSet_succ, ih]
    simp

private theorem engelRemainderSet_add_of_eq_empty {n r m : ℕ}
    (hr : engelRemainderSet n r = ∅) : engelRemainderSet n (r + m) = ∅ := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [← Nat.add_assoc, engelRemainderSet_succ, ih]
    simp

/-- If $S_k(n) = \{0\}$, then $S_{k+m}(n) = \varnothing$ for every $m \ge 1$. -/
theorem pierceRemainderSet_eq_empty_of_eq_singleton_zero {n k m : ℕ}
    (hk : pierceRemainderSet n k = {0}) (hm : 1 ≤ m) :
    pierceRemainderSet n (k + m) = ∅ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : pierceRemainderSet n (k + 1) = ∅ := by
    rw [pierceRemainderSet_succ, hk]
    simp
  rw [← Nat.add_assoc]
  exact pierceRemainderSet_add_of_eq_empty h1

/-- If $T_k(n) = \{0\}$, then $T_{k+m}(n) = \varnothing$ for every $m \ge 1$. -/
theorem engelRemainderSet_eq_empty_of_eq_singleton_zero {n k m : ℕ}
    (hk : engelRemainderSet n k = {0}) (hm : 1 ≤ m) :
    engelRemainderSet n (k + m) = ∅ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : engelRemainderSet n (k + 1) = ∅ := by
    rw [engelRemainderSet_succ, hk]
    simp
  rw [← Nat.add_assoc]
  exact engelRemainderSet_add_of_eq_empty h1

/-!
### Half-open and open remainder bands
-/

/-- The half-open Pierce remainder band $I_t(n) = (n/(t+2), n/(t+1)] \cap \mathbb{Z}$. -/
def pierceBand (n t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun r ↦ n < (t + 2) * r ∧ (t + 1) * r ≤ n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceBand`. -/
theorem pierceBand_def (n t : ℕ) :
    pierceBand n t = (Finset.Icc 1 n).filter (fun r ↦ n < (t + 2) * r ∧ (t + 1) * r ≤ n) :=
  rfl

/-- The open Pierce remainder band $I_t^\circ(n) = (n/(t+2), n/(t+1)) \cap \mathbb{Z}$. -/
def pierceBandOpen (n t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun r ↦ n < (t + 2) * r ∧ (t + 1) * r < n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceBandOpen`. -/
theorem pierceBandOpen_def (n t : ℕ) :
    pierceBandOpen n t = (Finset.Icc 1 n).filter (fun r ↦ n < (t + 2) * r ∧ (t + 1) * r < n) :=
  rfl

/-- The half-open Engel remainder band $J_t(n) = (n/t, n/(t-1)] \cap \mathbb{Z}$ for $t \ge 2$. -/
def engelBand (n t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun r ↦ n < t * r ∧ (t - 1) * r ≤ n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelBand`. -/
theorem engelBand_def (n t : ℕ) :
    engelBand n t = (Finset.Icc 1 n).filter (fun r ↦ n < t * r ∧ (t - 1) * r ≤ n) :=
  rfl

/-- The open Engel remainder band $J_t^\circ(n) = (n/t, n/(t-1)) \cap \mathbb{Z}$ for $t \ge 2$. -/
def engelBandOpen (n t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun r ↦ n < t * r ∧ (t - 1) * r < n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelBandOpen`. -/
theorem engelBandOpen_def (n t : ℕ) :
    engelBandOpen n t = (Finset.Icc 1 n).filter (fun r ↦ n < t * r ∧ (t - 1) * r < n) :=
  rfl

/-- Natural-number characterization of membership in `pierceBand n t`. -/
theorem mem_pierceBand_iff {n t r : ℕ} :
    r ∈ pierceBand n t ↔ n < (t + 2) * r ∧ (t + 1) * r ≤ n := by
  rw [pierceBand_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at h
  · exact le_trans (Nat.le_mul_of_pos_left r (Nat.succ_pos t)) h.2

/-- Natural-number characterization of membership in `pierceBandOpen n t`. -/
theorem mem_pierceBandOpen_iff {n t r : ℕ} :
    r ∈ pierceBandOpen n t ↔ n < (t + 2) * r ∧ (t + 1) * r < n := by
  rw [pierceBandOpen_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at h
  · exact le_trans (Nat.le_mul_of_pos_left r (Nat.succ_pos t)) h.2.le

/-- Natural-number characterization of membership in `engelBand n t` for `2 ≤ t`. -/
theorem mem_engelBand_iff {n t r : ℕ} (ht : 2 ≤ t) :
    r ∈ engelBand n t ↔ n < t * r ∧ (t - 1) * r ≤ n := by
  rw [engelBand_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at h
  · exact le_trans (Nat.le_mul_of_pos_left r (by omega)) h.2

/-- Natural-number characterization of membership in `engelBandOpen n t` for `2 ≤ t`. -/
theorem mem_engelBandOpen_iff {n t r : ℕ} (ht : 2 ≤ t) :
    r ∈ engelBandOpen n t ↔ n < t * r ∧ (t - 1) * r < n := by
  rw [engelBandOpen_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at h
  · exact le_trans (Nat.le_mul_of_pos_left r (by omega)) h.2.le

/-- Real-interval characterization of membership in `pierceBand n t`. -/
theorem mem_pierceBand_iff_real {n t r : ℕ} :
    r ∈ pierceBand n t ↔ (n : ℝ) / ((t : ℝ) + 2) < r ∧ (r : ℝ) ≤ (n : ℝ) / ((t : ℝ) + 1) := by
  rw [mem_pierceBand_iff]
  have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  rw [div_lt_iff₀' h2, le_div_iff₀' h1]
  norm_cast

/-- Real-interval characterization of membership in `pierceBandOpen n t`. -/
theorem mem_pierceBandOpen_iff_real {n t r : ℕ} :
    r ∈ pierceBandOpen n t ↔ (n : ℝ) / ((t : ℝ) + 2) < r ∧ (r : ℝ) < (n : ℝ) / ((t : ℝ) + 1) := by
  rw [mem_pierceBandOpen_iff]
  have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  rw [div_lt_iff₀' h2, lt_div_iff₀' h1]
  norm_cast

/-- Real-interval characterization of membership in `engelBand n t` for `2 ≤ t`. -/
theorem mem_engelBand_iff_real {n t r : ℕ} (ht : 2 ≤ t) :
    r ∈ engelBand n t ↔ (n : ℝ) / t < r ∧ (r : ℝ) ≤ (n : ℝ) / ((t : ℝ) - 1) := by
  rw [mem_engelBand_iff ht]
  have h1 : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
    linarith
  have h2 : (0 : ℝ) < t := by positivity
  rw [div_lt_iff₀' h2, le_div_iff₀' h1]
  have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub]
  norm_cast

/-- Real-interval characterization of membership in `engelBandOpen n t` for `2 ≤ t`. -/
theorem mem_engelBandOpen_iff_real {n t r : ℕ} (ht : 2 ≤ t) :
    r ∈ engelBandOpen n t ↔ (n : ℝ) / t < r ∧ (r : ℝ) < (n : ℝ) / ((t : ℝ) - 1) := by
  rw [mem_engelBandOpen_iff ht]
  have h1 : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
    linarith
  have h2 : (0 : ℝ) < t := by positivity
  rw [div_lt_iff₀' h2, lt_div_iff₀' h1]
  have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub]
  norm_cast

/-- Every element of `pierceBandOpen n t` belongs to `pierceBand n t`. -/
theorem pierceBandOpen_subset_pierceBand (n t : ℕ) :
    pierceBandOpen n t ⊆ pierceBand n t := by
  intro r hr
  rw [mem_pierceBandOpen_iff] at hr
  exact mem_pierceBand_iff.mpr ⟨hr.1, hr.2.le⟩

/-- Every element of `engelBandOpen n t` belongs to `engelBand n t`. -/
theorem engelBandOpen_subset_engelBand (n t : ℕ) :
    engelBandOpen n t ⊆ engelBand n t := by
  intro r hr
  rw [engelBandOpen_def, Finset.mem_filter] at hr
  rw [engelBand_def, Finset.mem_filter]
  exact ⟨hr.1, hr.2.1, hr.2.2.le⟩

/-- Distinct Pierce bands `pierceBand n t₁` and `pierceBand n t₂` are disjoint. -/
theorem disjoint_pierceBand {n t₁ t₂ : ℕ} (h : t₁ ≠ t₂) :
    Disjoint (pierceBand n t₁) (pierceBand n t₂) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  rw [mem_pierceBand_iff] at hr₁ hr₂
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hle : (t₁ + 2) * r ≤ (t₂ + 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  · have hle : (t₂ + 2) * r ≤ (t₁ + 1) * r := Nat.mul_le_mul_right r (by omega)
    omega

/-- The Pierce bands `pierceBand n t` are pairwise disjoint over `t : ℕ`. -/
theorem pairwise_disjoint_pierceBand (n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (pierceBand n) :=
  fun _ _ _ _ h ↦ disjoint_pierceBand h

/-- Distinct Engel bands `engelBand n t₁` and `engelBand n t₂` are disjoint. -/
theorem disjoint_engelBand {n t₁ t₂ : ℕ} (h : t₁ ≠ t₂) :
    Disjoint (engelBand n t₁) (engelBand n t₂) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  rw [engelBand_def, Finset.mem_filter] at hr₁ hr₂
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hle : t₁ * r ≤ (t₂ - 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  · have hle : t₂ * r ≤ (t₁ - 1) * r := Nat.mul_le_mul_right r (by omega)
    omega

/-- The Engel bands `engelBand n t` are pairwise disjoint on `{t | 2 ≤ t}`. -/
theorem pairwise_disjoint_engelBand (n : ℕ) :
    ({t : ℕ | 2 ≤ t}).PairwiseDisjoint (engelBand n) :=
  fun _ _ _ _ h ↦ disjoint_engelBand h

/-- For `1 ≤ j` and `t < j + 1`, `pierceRemainderSet n j` and `pierceBand n t` are disjoint. -/
theorem disjoint_pierceRemainderSet_pierceBand_of_lt {n j t : ℕ} (hj : 1 ≤ j)
    (ht : t < j + 1) : Disjoint (pierceRemainderSet n j) (pierceBand n t) := by
  rw [Finset.disjoint_left]
  intro r hrS hrI
  rw [pierceBand_def, Finset.mem_filter, Finset.mem_Icc] at hrI
  have hr_pos : 0 < r := hrI.1.1
  have hlt : (j + 2) * r < n := mul_lt_of_mem_pierceRemainderSet_pos hj hrS hr_pos
  have hle : (t + 2) * r ≤ (j + 2) * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- For `1 ≤ j`, the positive elements of `pierceRemainderSet n j` decompose into a disjoint
union of band intersections over `t ∈ [j + 1, n]`. -/
theorem erase_zero_pierceRemainderSet_eq_biUnion {n j : ℕ} (hj : 1 ≤ j) :
    (pierceRemainderSet n j).erase 0 =
      (Finset.Icc (j + 1) n).biUnion (fun t ↦ pierceRemainderSet n j ∩ pierceBand n t) := by
  ext r
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter]
  constructor
  · rintro ⟨hr0, hrS⟩
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hmul : (j + 2) * r < n := mul_lt_of_mem_pierceRemainderSet_pos hj hrS hr_pos
    have hdiv_ge : j + 2 ≤ n / r := (Nat.le_div_iff_mul_le hr_pos).mpr hmul.le
    refine ⟨n / r - 1, ⟨by omega, ?_⟩, hrS, mem_pierceBand_iff.mpr ⟨?_, ?_⟩⟩
    · exact (Nat.sub_le (n / r) 1).trans (Nat.div_le_self n r)
    · have ht1 : n / r - 1 + 2 = n / r + 1 := by omega
      rw [ht1, mul_comm]
      exact Nat.lt_mul_div_succ n hr_pos
    · have ht0 : n / r - 1 + 1 = n / r := by omega
      rw [ht0]
      exact Nat.div_mul_le_self n r
  · rintro ⟨t, _, hrS, hrI⟩
    rw [pierceBand_def, Finset.mem_filter, Finset.mem_Icc] at hrI
    exact ⟨Nat.ne_of_gt hrI.1.1, hrS⟩

/-- For `0 < n`, the positive elements of `engelRemainderSet n j` decompose into a disjoint
union of band intersections over `t ∈ [2, n + 1]`. -/
theorem erase_zero_engelRemainderSet_eq_biUnion {n j : ℕ} (hn : 0 < n) :
    (engelRemainderSet n j).erase 0 =
      (Finset.Icc 2 (n + 1)).biUnion (fun t ↦ engelRemainderSet n j ∩ engelBand n t) := by
  ext r
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter]
  constructor
  · rintro ⟨hr0, hrT⟩
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_lt : r < n := mem_engelRemainderSet_lt_n hn hrT
    have hdiv_ge : 1 ≤ n / r := Nat.div_pos hr_lt.le hr_pos
    refine ⟨n / r + 1, ⟨by omega, Nat.add_le_add_right (Nat.div_le_self n r) 1⟩, hrT,
      (mem_engelBand_iff (by omega)).mpr ⟨?_, ?_⟩⟩
    · rw [mul_comm]
      exact Nat.lt_mul_div_succ n hr_pos
    · rw [Nat.add_sub_cancel]
      exact Nat.div_mul_le_self n r
  · rintro ⟨t, _, hrT, hrJ⟩
    rw [engelBand_def, Finset.mem_filter, Finset.mem_Icc] at hrJ
    exact ⟨Nat.ne_of_gt hrJ.1.1, hrT⟩

/-- Cardinality decomposition of `(pierceRemainderSet n j).erase 0` for `1 ≤ j`. -/
theorem pierceCard_erase_zero_eq_sum {n j : ℕ} (hj : 1 ≤ j) :
    ((pierceRemainderSet n j).erase 0).card =
      ∑ t ∈ Finset.Icc (j + 1) n, (pierceRemainderSet n j ∩ pierceBand n t).card := by
  rw [erase_zero_pierceRemainderSet_eq_biUnion hj, Finset.card_biUnion]
  intro t₁ _ t₂ _ hne
  exact (disjoint_pierceBand hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Cardinality decomposition of `(engelRemainderSet n j).erase 0` for `0 < n`. -/
theorem engelCard_erase_zero_eq_sum {n j : ℕ} (hn : 0 < n) :
    ((engelRemainderSet n j).erase 0).card =
      ∑ t ∈ Finset.Icc 2 (n + 1), (engelRemainderSet n j ∩ engelBand n t).card := by
  rw [erase_zero_engelRemainderSet_eq_biUnion hn, Finset.card_biUnion]
  intro t₁ _ t₂ _ hne
  exact (disjoint_engelBand hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- For `1 ≤ j`, the band sum over `[j + 1, n]` is at most `pierceCard n j`. -/
theorem sum_pierceBand_le_pierceCard {n j : ℕ} (hj : 1 ≤ j) :
    ∑ t ∈ Finset.Icc (j + 1) n, (pierceRemainderSet n j ∩ pierceBand n t).card ≤
      pierceCard n j := by
  rw [← pierceCard_erase_zero_eq_sum hj, pierceCard_def]
  exact Finset.card_le_card (Finset.erase_subset 0 _)

/-- For `1 ≤ j`, `pierceCard n j` is at most `1` plus the band sum over `[j + 1, n]`. -/
theorem pierceCard_le_sum_pierceBand_add_one {n j : ℕ} (hj : 1 ≤ j) :
    pierceCard n j ≤
      ∑ t ∈ Finset.Icc (j + 1) n, (pierceRemainderSet n j ∩ pierceBand n t).card + 1 := by
  rw [← pierceCard_erase_zero_eq_sum hj, pierceCard_def]
  have := Finset.card_erase_add_one (a := (0 : ℕ)) (s := pierceRemainderSet n j)
  by_cases h0 : (0 : ℕ) ∈ pierceRemainderSet n j
  · rw [Finset.card_erase_add_one h0]
  · rw [Finset.erase_eq_of_notMem h0]
    omega

/-- For `0 < n`, the band sum over `[2, n + 1]` is at most `engelCard n j`. -/
theorem sum_engelBand_le_engelCard {n j : ℕ} (hn : 0 < n) :
    ∑ t ∈ Finset.Icc 2 (n + 1), (engelRemainderSet n j ∩ engelBand n t).card ≤
      engelCard n j := by
  rw [← engelCard_erase_zero_eq_sum hn, engelCard_def]
  exact Finset.card_le_card (Finset.erase_subset 0 _)

/-- For `0 < n`, `engelCard n j` is at most `1` plus the band sum over `[2, n + 1]`. -/
theorem engelCard_le_sum_engelBand_add_one {n j : ℕ} (hn : 0 < n) :
    engelCard n j ≤
      ∑ t ∈ Finset.Icc 2 (n + 1), (engelRemainderSet n j ∩ engelBand n t).card + 1 := by
  rw [← engelCard_erase_zero_eq_sum hn, engelCard_def]
  by_cases h0 : (0 : ℕ) ∈ engelRemainderSet n j
  · rw [Finset.card_erase_add_one h0]
  · rw [Finset.erase_eq_of_notMem h0]
    omega

/-- Uniform tail bound for the Pierce bands over `Finset.Ioc T M`. -/
theorem sum_pierceBand_Ioc_le (n j T M : ℕ) :
    ∑ t ∈ Finset.Ioc T M, (pierceRemainderSet n j ∩ pierceBand n t).card ≤ n / (T + 2) := by
  rw [← Finset.card_biUnion]
  · refine (Finset.card_le_card (t := Finset.Icc 1 (n / (T + 2))) ?_).trans
      (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    intro r hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨t, ht, hrI⟩ := hr
    rw [Finset.mem_Ioc] at ht
    rw [Finset.mem_inter, pierceBand_def, Finset.mem_filter, Finset.mem_Icc] at hrI
    rw [Finset.mem_Icc]
    refine ⟨hrI.2.1.1, (Nat.le_div_iff_mul_le (Nat.succ_pos (T + 1))).mpr ?_⟩
    have hmul : r * (T + 2) ≤ (t + 1) * r := by
      rw [mul_comm r (T + 2)]
      exact Nat.mul_le_mul_right r (Nat.succ_le_succ ht.1)
    exact hmul.trans hrI.2.2.2
  · intro t₁ _ t₂ _ hne
    exact (disjoint_pierceBand hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Uniform tail bound for the Pierce bands over `t ∈ Finset.Ioc T n`. -/
theorem sum_pierceBand_gt_le (n j T : ℕ) :
    ∑ t ∈ Finset.Ioc T n, (pierceRemainderSet n j ∩ pierceBand n t).card ≤ n / (T + 2) :=
  sum_pierceBand_Ioc_le n j T n

/-- Real-valued uniform tail bound for the Pierce bands over `t ∈ Finset.Ioc T n`. -/
theorem sum_pierceBand_gt_le_real (n j T : ℕ) :
    ∑ t ∈ Finset.Ioc T n, ((pierceRemainderSet n j ∩ pierceBand n t).card : ℝ) ≤
      (n : ℝ) / ((T : ℝ) + 2) + 1 := by
  have hnat : ((∑ t ∈ Finset.Ioc T n,
      (pierceRemainderSet n j ∩ pierceBand n t).card : ℕ) : ℝ) ≤ (n / (T + 2) : ℕ) :=
    Nat.cast_le.mpr (sum_pierceBand_gt_le n j T)
  push_cast at hnat
  have hdiv : ((n / (T + 2) : ℕ) : ℝ) ≤ (n : ℝ) / ((T : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : ((n / (T + 2) * (T + 2) : ℕ) : ℝ) ≤ n :=
      Nat.cast_le.mpr (Nat.div_mul_le_self n (T + 2))
    push_cast at hmul
    exact hmul
  linarith

/-- Uniform tail bound for the Engel bands over `Finset.Ioc T M` when `1 ≤ T`. -/
theorem sum_engelBand_Ioc_le {n j T M : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ioc T M, (engelRemainderSet n j ∩ engelBand n t).card ≤ n / T := by
  rw [← Finset.card_biUnion]
  · refine (Finset.card_le_card (t := Finset.Icc 1 (n / T)) ?_).trans
      (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    intro r hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨t, ht, hrJ⟩ := hr
    rw [Finset.mem_Ioc] at ht
    rw [Finset.mem_inter, engelBand_def, Finset.mem_filter, Finset.mem_Icc] at hrJ
    rw [Finset.mem_Icc]
    refine ⟨hrJ.2.1.1, (Nat.le_div_iff_mul_le hT).mpr ?_⟩
    have hmul : r * T ≤ (t - 1) * r := by
      rw [mul_comm r T]
      exact Nat.mul_le_mul_right r (Nat.le_pred_of_lt ht.1)
    exact hmul.trans hrJ.2.2.2
  · intro t₁ _ t₂ _ hne
    exact (disjoint_engelBand hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Uniform tail bound for the Engel bands over `t ∈ Finset.Ioc T (n + 1)` when `1 ≤ T`. -/
theorem sum_engelBand_gt_le {n j T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ioc T (n + 1), (engelRemainderSet n j ∩ engelBand n t).card ≤ n / T :=
  sum_engelBand_Ioc_le hT

/-- Real-valued uniform tail bound for the Engel bands over `t ∈ Finset.Ioc T (n + 1)`
when `1 ≤ T`. -/
theorem sum_engelBand_gt_le_real {n j T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ioc T (n + 1), ((engelRemainderSet n j ∩ engelBand n t).card : ℝ) ≤
      (n : ℝ) / (T : ℝ) + 1 := by
  have hnat : ((∑ t ∈ Finset.Ioc T (n + 1),
      (engelRemainderSet n j ∩ engelBand n t).card : ℕ) : ℝ) ≤ (n / T : ℕ) :=
    Nat.cast_le.mpr (sum_engelBand_gt_le hT)
  push_cast at hnat
  have hdiv : ((n / T : ℕ) : ℝ) ≤ (n : ℝ) / (T : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hT)]
    have hmul : ((n / T * T : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.div_mul_le_self n T)
    push_cast at hmul
    exact hmul
  linarith

/-!
### Band cardinalities and arithmetic-progression counting
-/

/-- Expresses `pierceBand n t` as the integer interval `Finset.Ioc (n / (t + 2)) (n / (t + 1))`. -/
theorem pierceBand_eq_Ioc (n t : ℕ) :
    pierceBand n t = Finset.Ioc (n / (t + 2)) (n / (t + 1)) := by
  ext r
  rw [mem_pierceBand_iff, Finset.mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos (t + 1)), Nat.le_div_iff_mul_le (Nat.succ_pos t)]
  rw [mul_comm (t + 2) r, mul_comm (t + 1) r]

/-- Expresses `engelBand n t` as `Finset.Ioc (n / t) (n / (t - 1))` when `2 ≤ t`. -/
theorem engelBand_eq_Ioc {n t : ℕ} (ht : 2 ≤ t) :
    engelBand n t = Finset.Ioc (n / t) (n / (t - 1)) := by
  ext r
  rw [mem_engelBand_iff ht, Finset.mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.le_div_iff_mul_le (by omega)]
  rw [mul_comm t r, mul_comm (t - 1) r]

/-- Exact cardinality of `pierceBand n t`. -/
theorem card_pierceBand_eq (n t : ℕ) :
    (pierceBand n t).card = n / (t + 1) - n / (t + 2) := by
  rw [pierceBand_eq_Ioc, Nat.card_Ioc]

/-- Exact cardinality of `engelBand n t` when `2 ≤ t`. -/
theorem card_engelBand_eq {n t : ℕ} (ht : 2 ≤ t) :
    (engelBand n t).card = n / (t - 1) - n / t := by
  rw [engelBand_eq_Ioc ht, Nat.card_Ioc]

/-- The set difference `pierceBand n t \ pierceBandOpen n t` has cardinality at most `1`. -/
theorem card_sdiff_pierceBandOpen_le (n t : ℕ) :
    (pierceBand n t \ pierceBandOpen n t).card ≤ 1 := by
  refine (Finset.card_le_card (t := {n / (t + 1)}) ?_).trans (by simp)
  intro r hr
  rw [Finset.mem_sdiff, mem_pierceBand_iff, mem_pierceBandOpen_iff] at hr
  rw [Finset.mem_singleton]
  have heq : (t + 1) * r = n := by omega
  exact Nat.eq_div_of_mul_eq_right (Nat.succ_ne_zero t) heq

/-- For `2 ≤ t`, `engelBand n t \ engelBandOpen n t` has cardinality at most `1`. -/
theorem card_sdiff_engelBandOpen_le {n t : ℕ} (ht : 2 ≤ t) :
    (engelBand n t \ engelBandOpen n t).card ≤ 1 := by
  refine (Finset.card_le_card (t := {n / (t - 1)}) ?_).trans (by simp)
  intro r hr
  rw [Finset.mem_sdiff, mem_engelBand_iff ht, mem_engelBandOpen_iff ht] at hr
  rw [Finset.mem_singleton]
  have heq : (t - 1) * r = n := by omega
  exact Nat.eq_div_of_mul_eq_right (by omega) heq

private theorem abs_nat_div_diff_sub_real_le
    (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    |((n / a - n / b : ℕ) : ℝ) - ((n : ℝ) / a - (n : ℝ) / b)| ≤ 1 := by
  have hle_div : n / b ≤ n / a := Nat.div_le_div_left hab ha
  rw [Nat.cast_sub hle_div]
  have bound :
      ∀ d : ℕ, 0 < d → (n : ℝ) / d - 1 < (n / d : ℕ) ∧ ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
    intro d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h1 : ((n / d * d : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.div_mul_le_self n d)
    have h2 : (n : ℝ) < ((n / d + 1) * d : ℕ) :=
      Nat.cast_lt.mpr (by rw [mul_comm]; exact Nat.lt_mul_div_succ n hd)
    push_cast at h1 h2
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      linarith
    · exact (le_div_iff₀ hd_pos).mpr h1
  obtain ⟨ha1, ha2⟩ := bound a ha
  obtain ⟨hb1, hb2⟩ := bound b hb
  rw [abs_le]
  constructor <;> linarith

/-- The cardinality of `pierceBand n t` differs from $n / ((t+1)(t+2))$ by at most $1$. -/
theorem abs_card_pierceBand_sub_le (n t : ℕ) :
    |((pierceBand n t).card : ℝ) - (n : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))| ≤ 1 := by
  rw [card_pierceBand_eq]
  have hident :
      (n : ℝ) / ((t : ℝ) + 1) - (n : ℝ) / ((t : ℝ) + 2) =
        (n : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [← hident]
  simpa [Nat.cast_add] using
    abs_nat_div_diff_sub_real_le n (t + 1) (t + 2) (by omega) (by omega) (by omega)

/-- For `2 ≤ t`, the cardinality of `engelBand n t` differs from $n / (t(t-1))$ by at most $1$. -/
theorem abs_card_engelBand_sub_le {n t : ℕ} (ht : 2 ≤ t) :
    |((engelBand n t).card : ℝ) - (n : ℝ) / ((t : ℝ) * ((t : ℝ) - 1))| ≤ 1 := by
  rw [card_engelBand_eq ht]
  have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hident :
      (n : ℝ) / ((t : ℝ) - 1) - (n : ℝ) / (t : ℝ) =
        (n : ℝ) / ((t : ℝ) * ((t : ℝ) - 1)) := by
    have h1 : (t : ℝ) ≠ 0 := by positivity
    have h2 : (t : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
      linarith
    field_simp
    ring
  rw [← hident, ← hsub]
  exact abs_nat_div_diff_sub_real_le n (t - 1) t (by omega) (by omega) (by omega)

private theorem card_Ioc_nat_filter_intModEq (a b M : ℕ) (hM : 0 < M) (r₀ : ℤ) :
    (((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℤ) =
      max (⌊((b : ℚ) - r₀) / (M : ℚ)⌋ - ⌊((a : ℚ) - r₀) / (M : ℚ)⌋) 0 := by
  have hmap :
      ((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).map
          (Nat.castEmbedding : ℕ ↪ ℤ) =
        (Finset.Ioc (a : ℤ) (b : ℤ)).filter (fun x : ℤ ↦ x ≡ r₀ [ZMOD M]) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Ioc, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨r, ⟨⟨ha, hb⟩, hmod⟩, rfl⟩
      exact ⟨⟨Int.ofNat_lt.mpr ha, Int.ofNat_le.mpr hb⟩, hmod⟩
    · rintro ⟨⟨ha, hb⟩, hmod⟩
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg a).trans ha.le)
      exact ⟨r, ⟨⟨Int.ofNat_lt.mp ha, Int.ofNat_le.mp hb⟩, hmod⟩, rfl⟩
  have hcard :
      ((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card =
        ((Finset.Ioc (a : ℤ) (b : ℤ)).filter (fun x : ℤ ↦ x ≡ r₀ [ZMOD M])).card := by
    have hcm := Finset.card_map (Nat.castEmbedding : ℕ ↪ ℤ)
      (s := ((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])))
    rw [← hcm, hmap]
  rw [hcard]
  have h := Int.Ioc_filter_modEq_card (a : ℤ) (b : ℤ) (Int.natCast_pos.mpr hM) r₀
  rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h
  exact h

private theorem abs_floor_diff_sub_real_le (x y : ℚ) (hxy : x ≤ y) :
    |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) - ((y : ℝ) - (x : ℝ))| ≤ 1 := by
  have hy1 : (y : ℝ) - 1 < (⌊y⌋ : ℝ) := by
    have hq : y - 1 < (⌊y⌋ : ℚ) := by linarith [Int.lt_floor_add_one y]
    exact_mod_cast hq
  have hy2 : (⌊y⌋ : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
  have hx1 : (x : ℝ) - 1 < (⌊x⌋ : ℝ) := by
    have hq : x - 1 < (⌊x⌋ : ℚ) := by linarith [Int.lt_floor_add_one x]
    exact_mod_cast hq
  have hx2 : (⌊x⌋ : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have hfl : (⌊x⌋ : ℤ) ≤ ⌊y⌋ := Int.floor_mono hxy
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith

/-- The number of integers in `Finset.Ioc a b` congruent to `r₀` modulo `M` differs from
`(b - a : ℕ) / M` by at most `1`. -/
theorem card_Ioc_filter_modEq_sub_le {a b M : ℕ} (hM : 0 < M) (r₀ : ℤ) :
    |(((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
        ((b - a : ℕ) : ℝ) / M| ≤ 1 := by
  by_cases hab : a ≤ b
  · have hcard_int := card_Ioc_nat_filter_intModEq a b M hM r₀
    set x : ℚ := ((a : ℚ) - (r₀ : ℚ)) / (M : ℚ)
    set y : ℚ := ((b : ℚ) - (r₀ : ℚ)) / (M : ℚ)
    have hM_pos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
    have hxy : x ≤ y := div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr hab) (r₀ : ℚ)) hM_pos.le
    have hdiff : 0 ≤ ⌊y⌋ - ⌊x⌋ := sub_nonneg.mpr (Int.floor_mono hxy)
    rw [max_eq_left hdiff] at hcard_int
    have hcard_real :
        (((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) =
          ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by exact_mod_cast hcard_int
    have h_eq : ((y : ℝ) - (x : ℝ)) = ((b - a : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub hab]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      simp only [x, y, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast]
      field_simp
      ring
    rw [hcard_real, ← h_eq]
    exact abs_floor_diff_sub_real_le x y hxy
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hba)
    rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.sub_eq_zero_of_le hba]
    simp

/-- For `a ≤ b` and `0 < M`, the number of integers in `Finset.Icc a b` congruent to `r₀`
modulo `M` differs from `(b - a) / M` by at most `2`. -/
theorem card_Icc_filter_modEq_sub_le {a b M : ℕ} (hab : a ≤ b) (hM : 0 < M) (r₀ : ℤ) :
    |(((Finset.Icc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
        ((b : ℝ) - a) / M| ≤ 2 := by
  have hIcc_eq : Finset.Icc a b = insert a (Finset.Ioc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have ha_not : a ∉ Finset.Ioc a b := by simp
  have hIoc_bnd := card_Ioc_filter_modEq_sub_le (a := a) (b := b) hM r₀
  rw [Nat.cast_sub hab] at hIoc_bnd
  have hcard_diff :
      ((Finset.Icc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card =
        ((Finset.Ioc a b).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card +
          if (a : ℤ) ≡ r₀ [ZMOD M] then 1 else 0 := by
    rw [hIcc_eq, Finset.filter_insert]
    split_ifs with ha
    · rw [Finset.card_insert_of_notMem]
      simp [ha_not]
    · rfl
  rw [hcard_diff]
  split_ifs
  · push_cast
    rw [abs_le] at hIoc_bnd ⊢
    constructor <;> linarith
  · exact hIoc_bnd.trans (by norm_num)

/-- For `0 < M`, the number of integers in `pierceBand n t` congruent to `r₀` modulo `M` differs
from $n / (M(t+1)(t+2))$ by at most $2$. -/
theorem abs_card_pierceBand_filter_modEq_sub_le {n t M : ℕ} (hM : 0 < M) (r₀ : ℤ) :
    |(((pierceBand n t).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
        (n : ℝ) / ((M : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))| ≤ 2 := by
  rw [pierceBand_eq_Ioc]
  have hIoc := card_Ioc_filter_modEq_sub_le (a := n / (t + 2)) (b := n / (t + 1)) hM r₀
  rw [← card_pierceBand_eq n t] at hIoc
  have hband := abs_card_pierceBand_sub_le n t
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hdiv :
      |((pierceBand n t).card : ℝ) / M -
          (n : ℝ) / ((M : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))| ≤ 1 := by
    have heq :
        ((pierceBand n t).card : ℝ) / M -
            (n : ℝ) / ((M : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) =
          (((pierceBand n t).card : ℝ) -
            (n : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) / M := by
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [heq, abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact hband.trans h1
  calc
    |(((Finset.Ioc (n / (t + 2)) (n / (t + 1))).filter
        (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
          (n : ℝ) / ((M : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))|
        ≤ |(((Finset.Ioc (n / (t + 2)) (n / (t + 1))).filter
            (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
              ((pierceBand n t).card : ℝ) / M| +
          |((pierceBand n t).card : ℝ) / M -
            (n : ℝ) / ((M : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))| := abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add hIoc hdiv
    _ = 2 := by norm_num

/-- For `2 ≤ t` and `0 < M`, the number of integers in `engelBand n t` congruent to `r₀`
modulo `M` differs from $n / (Mt(t-1))$ by at most $2$. -/
theorem abs_card_engelBand_filter_modEq_sub_le {n t M : ℕ} (ht : 2 ≤ t) (hM : 0 < M)
    (r₀ : ℤ) :
    |(((engelBand n t).filter (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
        (n : ℝ) / ((M : ℝ) * (t : ℝ) * ((t : ℝ) - 1))| ≤ 2 := by
  rw [engelBand_eq_Ioc ht]
  have hIoc := card_Ioc_filter_modEq_sub_le (a := n / t) (b := n / (t - 1)) hM r₀
  rw [← card_engelBand_eq ht] at hIoc
  have hband := abs_card_engelBand_sub_le (n := n) ht
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hdiv :
      |((engelBand n t).card : ℝ) / M -
          (n : ℝ) / ((M : ℝ) * (t : ℝ) * ((t : ℝ) - 1))| ≤ 1 := by
    have heq :
        ((engelBand n t).card : ℝ) / M -
            (n : ℝ) / ((M : ℝ) * (t : ℝ) * ((t : ℝ) - 1)) =
          (((engelBand n t).card : ℝ) -
            (n : ℝ) / ((t : ℝ) * ((t : ℝ) - 1))) / M := by
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have ht1 : (t : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
        linarith
      field_simp
    rw [heq, abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact hband.trans h1
  calc
    |(((Finset.Ioc (n / t) (n / (t - 1))).filter
        (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
          (n : ℝ) / ((M : ℝ) * (t : ℝ) * ((t : ℝ) - 1))|
        ≤ |(((Finset.Ioc (n / t) (n / (t - 1))).filter
            (fun r : ℕ ↦ (r : ℤ) ≡ r₀ [ZMOD M])).card : ℝ) -
              ((engelBand n t).card : ℝ) / M| +
          |((engelBand n t).card : ℝ) / M -
            (n : ℝ) / ((M : ℝ) * (t : ℝ) * ((t : ℝ) - 1))| := abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add hIoc hdiv
    _ = 2 := by norm_num

private theorem exists_nat_in_Ioo_modEq {x y : ℝ} {M : ℕ} (hx : 0 ≤ x) (hM : 0 < M)
    (hxy : (M : ℝ) < y - x) (r₀ : ℤ) :
    ∃ r : ℕ, x < (r : ℝ) ∧ (r : ℝ) < y ∧ (r : ℤ) ≡ r₀ [ZMOD M] := by
  let q : ℤ := ⌊(x - (r₀ : ℝ)) / (M : ℝ)⌋ + 1
  let z : ℤ := q * (M : ℤ) + r₀
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hz_gt : x < (z : ℝ) := by
    have hlt : (x - (r₀ : ℝ)) / (M : ℝ) < (q : ℝ) := by
      simp [q]
    have hlt' : x - (r₀ : ℝ) < (q : ℝ) * (M : ℝ) := (div_lt_iff₀ hM_pos).mp hlt
    have : (z : ℝ) = (q : ℝ) * (M : ℝ) + (r₀ : ℝ) := by push_cast [z]; ring
    linarith
  have hz_lt : (z : ℝ) < y := by
    have hle : (⌊(x - (r₀ : ℝ)) / (M : ℝ)⌋ : ℝ) ≤ (x - (r₀ : ℝ)) / (M : ℝ) :=
      Int.floor_le ((x - (r₀ : ℝ)) / (M : ℝ))
    have hle' : ((q - 1 : ℤ) : ℝ) ≤ (x - (r₀ : ℝ)) / (M : ℝ) := by
      simpa [q] using hle
    have hle'' : ((q - 1 : ℤ) : ℝ) * (M : ℝ) ≤ x - (r₀ : ℝ) := (le_div_iff₀ hM_pos).mp hle'
    have : (z : ℝ) = (q : ℝ) * (M : ℝ) + (r₀ : ℝ) := by push_cast [z]; ring
    push_cast at hle''
    linarith
  have hz_pos : 0 ≤ z := by
    have : (0 : ℝ) < (z : ℝ) := hx.trans_lt hz_gt
    exact_mod_cast this.le
  have hz_def : z = q * (M : ℤ) + r₀ := rfl
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hz_pos
  have hz_cast : (z : ℝ) = (r : ℝ) := by exact_mod_cast hr
  refine ⟨r, by rwa [← hz_cast], by rwa [← hz_cast], ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-q, ?_⟩
  rw [← hr, hz_def]
  ring

/-- If $n / ((t + 1)(t + 2)) > M > 0$, then `pierceBandOpen n t` contains an integer congruent to
`r₀` modulo `M`. -/
theorem exists_mem_pierceBandOpen_modEq {n t M : ℕ} (hM : 0 < M)
    (h : (M : ℝ) < (n : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) (r₀ : ℤ) :
    ∃ r ∈ pierceBandOpen n t, (r : ℤ) ≡ r₀ [ZMOD M] := by
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have hdiff :
      (n : ℝ) / ((t : ℝ) + 1) - (n : ℝ) / ((t : ℝ) + 2) =
        (n : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
    field_simp
    ring
  obtain ⟨r, hr1, hr2, hmod⟩ :=
    exists_nat_in_Ioo_modEq (x := (n : ℝ) / ((t : ℝ) + 2)) (y := (n : ℝ) / ((t : ℝ) + 1))
      (by positivity) hM (by linarith) r₀
  exact ⟨r, mem_pierceBandOpen_iff_real.mpr ⟨hr1, hr2⟩, hmod⟩

/-- If `2 ≤ t` and $n / (t(t - 1)) > M > 0$, then `engelBandOpen n t` contains an integer congruent
to `r₀` modulo `M`. -/
theorem exists_mem_engelBandOpen_modEq {n t M : ℕ} (ht : 2 ≤ t) (hM : 0 < M)
    (h : (M : ℝ) < (n : ℝ) / ((t : ℝ) * ((t : ℝ) - 1))) (r₀ : ℤ) :
    ∃ r ∈ engelBandOpen n t, (r : ℤ) ≡ r₀ [ZMOD M] := by
  have ht1 : (t : ℝ) ≠ 0 := by positivity
  have ht2 : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht
    linarith
  have hdiff :
      (n : ℝ) / ((t : ℝ) - 1) - (n : ℝ) / (t : ℝ) =
        (n : ℝ) / ((t : ℝ) * ((t : ℝ) - 1)) := by
    field_simp
    ring
  have hx_nonneg : 0 ≤ (n : ℝ) / (t : ℝ) := by positivity
  obtain ⟨r, hr1, hr2, hmod⟩ :=
    exists_nat_in_Ioo_modEq (x := (n : ℝ) / (t : ℝ)) (y := (n : ℝ) / ((t : ℝ) - 1))
      hx_nonneg hM (by linarith) r₀
  exact ⟨r, (mem_engelBandOpen_iff_real ht).mpr ⟨hr1, hr2⟩, hmod⟩

end Papers.arxiv_2609_24412
