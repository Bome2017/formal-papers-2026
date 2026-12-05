module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadsaber Bahadori, Seyed Pooya
   Shariatpanahi, Behnam Bahrak, "TopRank-Based Delivery Rate Optimization for Coded Caching
   under Non-Uniform Demands", arXiv:2603.07292, https://arxiv.org/abs/2603.07292. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coded Caching under Non-Uniform Demands: System Model and Delivery Rates

This module formalizes the system model, decentralized coded caching delivery rate, oracle
delivery rate, and cumulative regret from Section II (`main.tex:79-150`) of `arXiv:2603.07292`.

## Main definitions

- `IsSortedPopularity`: popularity distribution `p : PMF (Fin N)` sorted in nonincreasing order
  (`p₀ ≥ p₁ ≥ ⋯ ≥ p_{N-1}`, `main.tex:81-82`).
- `requestedFiles`, `distinctRequests` (`Nₑ(d)`), `popularRequests` (`Hₑ(d)`),
  `unpopularRequests`, `requestCount` (`C_{ti}`), and `prefixGroup` (`{1, ..., N₂}`).
- `popularDeliveryRate` and `decentralizedRateRegion`: the decentralized coded caching delivery
  rate and achievable rate region `R_D / F` (`main.tex:137-140`).
- `totalDeliveryRate` and `groupDeliveryRate`: total normalized delivery rate combining coded
  delivery for the popular group and uncoded broadcast for unpopular requested files
  (`main.tex:202-204, 308, 342`).
- `oracleRate`: minimum delivery rate over all prefix popular groups of the true popularity order
  (`main.tex:233-239`).
- `cumulativeRegret`: cumulative expected regret `R^π(T)` over horizon `T` (`main.tex:147-150`).

## Main results

- `popularDeliveryRate_eq_sum` and `totalDeliveryRate_eq_sub_sum`: exact geometric-series
  representations of the popular delivery rate and caching savings.
- `popularDeliveryRate_nonneg`, `popularDeliveryRate_lt_cast`,
  `totalDeliveryRate_lt_distinctRequests`: positivity and savings bounds for `0 < M < N₂`.
- `oracleRate_le_prefix`, `exists_oracle_minimizer`: optimality and attainment of the oracle rate.
- `cumulativeRegret_eq_sub`, `cumulativeRegret_nonneg_of_prefix`: linearity and nonnegativity of
  regret for prefix policies.
-/

public section

namespace Papers.arxiv_2603_07292

open Finset MeasureTheory

/-! ### System model and request statistics (§II.A, `main.tex:80-131`) -/

/-- A file popularity distribution `p` on `N` files sorted in nonincreasing popularity order
`p 0 ≥ p 1 ≥ ⋯ ≥ p (N - 1)` (`main.tex:81-82`). -/
def IsSortedPopularity {N : ℕ} (p : PMF (Fin N)) : Prop :=
  Antitone p

/-- Characterization of `IsSortedPopularity` via pairwise comparisons. -/
theorem isSortedPopularity_iff {N : ℕ} {p : PMF (Fin N)} :
    IsSortedPopularity p ↔ ∀ i j : Fin N, i ≤ j → p j ≤ p i :=
  Iff.rfl

/-- The set of distinct files requested by users under demand vector `d : Fin K → Fin N`. -/
def requestedFiles {K N : ℕ} (d : Fin K → Fin N) : Finset (Fin N) :=
  Finset.univ.image d

/-- Membership in `requestedFiles d` means some user requests file `i`. -/
theorem mem_requestedFiles_iff {K N : ℕ} {d : Fin K → Fin N} {i : Fin N} :
    i ∈ requestedFiles d ↔ ∃ k : Fin K, d k = i := by
  simp [requestedFiles]

/-- The number of distinct requested files `Nₑ(d)` (`main.tex:136`). -/
def distinctRequests {K N : ℕ} (d : Fin K → Fin N) : ℕ :=
  (requestedFiles d).card

/-- `distinctRequests d` equals the cardinality of `requestedFiles d`. -/
theorem distinctRequests_eq_card {K N : ℕ} (d : Fin K → Fin N) :
    distinctRequests d = (requestedFiles d).card := by
  unfold distinctRequests
  rfl

/-- The number of distinct requested files belonging to popular group `P`, denoted `Hₑ(d)`
(`main.tex:136`). -/
def popularRequests {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) : ℕ :=
  (requestedFiles d ∩ P).card

/-- `popularRequests d P` equals the cardinality of `requestedFiles d ∩ P`. -/
theorem popularRequests_eq_card {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) :
    popularRequests d P = (requestedFiles d ∩ P).card := by
  unfold popularRequests
  rfl

/-- `popularRequests d P` is positive iff some requested file belongs to `P`. -/
theorem popularRequests_pos_iff {K N : ℕ} {d : Fin K → Fin N} {P : Finset (Fin N)} :
    0 < popularRequests d P ↔ ∃ i ∈ requestedFiles d, i ∈ P := by
  rw [popularRequests_eq_card, Finset.card_pos]
  simp [Finset.Nonempty]

/-- The number of distinct requested files outside popular group `P`, i.e. `Nₑ(d) - Hₑ(d)`
(`main.tex:308, 340`). -/
def unpopularRequests {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) : ℕ :=
  (requestedFiles d \ P).card

/-- `unpopularRequests d P` equals the cardinality of `requestedFiles d \ P`. -/
theorem unpopularRequests_eq_card {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) :
    unpopularRequests d P = (requestedFiles d \ P).card := by
  unfold unpopularRequests
  rfl

/-- The number of users requesting file `i` under demand vector `d`, denoted `C_{ti}`
(`main.tex:155`). -/
def requestCount {K N : ℕ} (d : Fin K → Fin N) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ d k = i).card

/-- `requestCount d i` equals the cardinality of `{k | d k = i}`. -/
theorem requestCount_eq_card {K N : ℕ} (d : Fin K → Fin N) (i : Fin N) :
    requestCount d i = (Finset.univ.filter fun k : Fin K ↦ d k = i).card := by
  unfold requestCount
  rfl

/-- The prefix popular group `{0, ..., n₂ - 1} ⊆ Fin N` representing the top `n₂` files
`{1, ..., N₂}` in 0-based indexing (`main.tex:235, 256`). -/
def prefixGroup (N n₂ : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ i.val < n₂

/-- Membership in `prefixGroup N n₂` is equivalent to `i.val < n₂`. -/
theorem mem_prefixGroup_iff {N n₂ : ℕ} {i : Fin N} :
    i ∈ prefixGroup N n₂ ↔ i.val < n₂ := by
  simp [prefixGroup]

/-- The empty prefix group (`n₂ = 0`) is `∅`. -/
@[simp]
theorem prefixGroup_zero (N : ℕ) : prefixGroup N 0 = ∅ := by
  ext i
  simp [mem_prefixGroup_iff]

/-- The full prefix group (`n₂ ≥ N`) is `Finset.univ`. -/
theorem prefixGroup_eq_univ {N n₂ : ℕ} (h : N ≤ n₂) : prefixGroup N n₂ = Finset.univ := by
  ext i
  simp [mem_prefixGroup_iff, lt_of_lt_of_le i.isLt h]

/-- `prefixGroup N` is monotone in its cutoff `n₂`. -/
theorem prefixGroup_mono {N n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    prefixGroup N n₁ ⊆ prefixGroup N n₂ := by
  intro i hi
  exact mem_prefixGroup_iff.mpr (lt_of_lt_of_le (mem_prefixGroup_iff.mp hi) h)

/-- Adding one position `n < N` to `prefixGroup N n` inserts `⟨n, hn⟩`. -/
theorem prefixGroup_succ {N n : ℕ} (hn : n < N) :
    prefixGroup N (n + 1) = insert ⟨n, hn⟩ (prefixGroup N n) := by
  ext i
  simp only [mem_prefixGroup_iff, mem_insert, Fin.ext_iff]
  omega

/-- Cardinality of `prefixGroup N n₂` is `min n₂ N`. -/
theorem card_prefixGroup (N n₂ : ℕ) : (prefixGroup N n₂).card = min n₂ N := by
  induction n₂ with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < N
    · rw [prefixGroup_succ hk, card_insert_of_notMem, ih]
      · omega
      · simp [mem_prefixGroup_iff]
    · have hN : N ≤ k + 1 := by omega
      rw [prefixGroup_eq_univ hN, card_univ, Fintype.card_fin]
      omega

/-- Cardinality of `prefixGroup N n₂` is `n₂` when `n₂ ≤ N`. -/
theorem card_prefixGroup_of_le {N n₂ : ℕ} (h : n₂ ≤ N) : (prefixGroup N n₂).card = n₂ := by
  rw [card_prefixGroup, Nat.min_eq_left h]

/-- The number of popular requests plus unpopular requests equals the total distinct requests. -/
theorem popularRequests_add_unpopularRequests {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) :
    popularRequests d P + unpopularRequests d P = distinctRequests d := by
  unfold popularRequests unpopularRequests distinctRequests
  rw [add_comm]
  exact Finset.card_sdiff_add_card_inter (requestedFiles d) P

/-- Popular requests never exceed total distinct requests. -/
theorem popularRequests_le_distinctRequests {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) :
    popularRequests d P ≤ distinctRequests d := by
  have h := popularRequests_add_unpopularRequests d P
  omega

/-- Popular requests never exceed the popular group size. -/
theorem popularRequests_le_card {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N)) :
    popularRequests d P ≤ P.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- `popularRequests d` is monotone in the popular group `P`. -/
theorem popularRequests_mono {K N : ℕ} (d : Fin K → Fin N) {P₁ P₂ : Finset (Fin N)}
    (h : P₁ ⊆ P₂) : popularRequests d P₁ ≤ popularRequests d P₂ :=
  Finset.card_le_card (Finset.inter_subset_inter_left h)

/-- If `P` is empty, there are no popular requests. -/
@[simp]
theorem popularRequests_empty {K N : ℕ} (d : Fin K → Fin N) :
    popularRequests d ∅ = 0 := by
  simp [popularRequests]

/-- If `P = Finset.univ`, all distinct requests are popular. -/
@[simp]
theorem popularRequests_univ {K N : ℕ} (d : Fin K → Fin N) :
    popularRequests d Finset.univ = distinctRequests d := by
  simp [popularRequests, distinctRequests]

/-- If `P = Finset.univ`, there are no unpopular requests. -/
@[simp]
theorem unpopularRequests_univ {K N : ℕ} (d : Fin K → Fin N) :
    unpopularRequests d Finset.univ = 0 := by
  simp [unpopularRequests]

/-- Adding a non-requested file `i` to `P` leaves `popularRequests` unchanged. -/
theorem popularRequests_insert_of_notMem {K N : ℕ} (d : Fin K → Fin N) (P : Finset (Fin N))
    {i : Fin N} (hi : i ∉ requestedFiles d) :
    popularRequests d (insert i P) = popularRequests d P := by
  unfold popularRequests
  congr 1
  ext x
  simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨hx, rfl | hxP⟩
    · exact absurd hx hi
    · exact ⟨hx, hxP⟩
  · rintro ⟨hx, hxP⟩
    exact ⟨hx, Or.inr hxP⟩

/-- A file belongs to `requestedFiles d` iff its request count is positive. -/
theorem mem_requestedFiles_iff_requestCount_pos {K N : ℕ} {d : Fin K → Fin N} {i : Fin N} :
    i ∈ requestedFiles d ↔ 0 < requestCount d i := by
  rw [mem_requestedFiles_iff, requestCount, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Request counts sum across all files to the number of users `K`. -/
theorem sum_requestCount {K N : ℕ} (d : Fin K → Fin N) :
    ∑ i : Fin N, requestCount d i = K := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := d) (s := Finset.univ) (t := Finset.univ)
    (fun k _ ↦ Finset.mem_univ (d k))
  simpa [requestCount] using h.symm

/-- Every single file's request count is at most the number of users `K`. -/
theorem requestCount_le_users {K N : ℕ} (d : Fin K → Fin N) (i : Fin N) :
    requestCount d i ≤ K := by
  calc
    requestCount d i ≤ ∑ j : Fin N, requestCount d j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = K := sum_requestCount d

/-- Distinct requests equal the number of files with positive request count. -/
theorem distinctRequests_eq_card_pos_requestCount {K N : ℕ} (d : Fin K → Fin N) :
    distinctRequests d = (Finset.univ.filter fun i : Fin N ↦ 0 < requestCount d i).card := by
  unfold distinctRequests
  congr 1
  ext i
  simp [mem_requestedFiles_iff_requestCount_pos]

/-! ### Decentralized coded caching delivery rate (§II.B, `main.tex:132-140`) -/

/-- The normalized decentralized coded caching delivery rate for a popular group of size `N₂`,
cache size `M`, and `Hₑ` distinct popular requests:
`((N₂ - M) / M) * (1 - ((N₂ - M) / N₂) ^ Hₑ)` (`main.tex:139`). -/
noncomputable def popularDeliveryRate (N₂ M : ℝ) (Hₑ : ℕ) : ℝ :=
  ((N₂ - M) / M) * (1 - ((N₂ - M) / N₂) ^ Hₑ)

/-- Equivalent form of `popularDeliveryRate` written in terms of `1 - M / N₂` (`main.tex:308`). -/
theorem popularDeliveryRate_eq_one_sub {N₂ M : ℝ} (hN₂ : N₂ ≠ 0) (Hₑ : ℕ) :
    popularDeliveryRate N₂ M Hₑ = ((N₂ - M) / M) * (1 - (1 - M / N₂) ^ Hₑ) := by
  unfold popularDeliveryRate
  have hdiv : (N₂ - M) / N₂ = 1 - M / N₂ := by
    field_simp [hN₂]
  rw [hdiv]

/-- Zero popular requests incur zero popular delivery rate. -/
@[simp]
theorem popularDeliveryRate_zero (N₂ M : ℝ) : popularDeliveryRate N₂ M 0 = 0 := by
  simp [popularDeliveryRate]

/-- When `N₂ = M`, all popular files fit in every user's cache and the popular delivery rate is `0`.
-/
@[simp]
theorem popularDeliveryRate_self (M : ℝ) (Hₑ : ℕ) : popularDeliveryRate M M Hₑ = 0 := by
  simp [popularDeliveryRate]

/-- Closed form for a single popular request (`Hₑ = 1`): `popularDeliveryRate N₂ M 1 = 1 - M / N₂`.
-/
theorem popularDeliveryRate_one {N₂ M : ℝ} (hN₂ : N₂ ≠ 0) (hM : M ≠ 0) :
    popularDeliveryRate N₂ M 1 = 1 - M / N₂ := by
  unfold popularDeliveryRate
  field_simp [hN₂, hM]
  ring

/-- Exact geometric-series representation of `popularDeliveryRate`:
`popularDeliveryRate N₂ M Hₑ = ∑ k ∈ Icc 1 Hₑ, (1 - M / N₂) ^ k` for `N₂ ≠ 0` and `M ≠ 0`. -/
theorem popularDeliveryRate_eq_sum {N₂ M : ℝ} (hN₂ : N₂ ≠ 0) (hM : M ≠ 0) (Hₑ : ℕ) :
    popularDeliveryRate N₂ M Hₑ = ∑ k ∈ Finset.Icc 1 Hₑ, (1 - M / N₂) ^ k := by
  rw [popularDeliveryRate_eq_one_sub hN₂]
  induction Hₑ with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ h + 1), ← ih]
    have hstep : (1 - M / N₂) ^ (h + 1) = (1 - M / N₂) ^ h * (1 - M / N₂) := pow_succ _ _
    rw [hstep]
    field_simp [hN₂, hM]
    ring

/-- The total normalized delivery rate (`main.tex:202-204, 308, 342`), summing the popular coded
delivery rate and the `Nₑ - Hₑ` uncoded unpopular broadcasts. -/
noncomputable def totalDeliveryRate (N₂ M : ℝ) (Hₑ Nₑ : ℕ) : ℝ :=
  popularDeliveryRate N₂ M Hₑ + ((Nₑ : ℝ) - (Hₑ : ℝ))

/-- Exact representation of `totalDeliveryRate` in terms of `popularDeliveryRate`. -/
theorem totalDeliveryRate_eq_add (N₂ M : ℝ) (Hₑ Nₑ : ℕ) :
    totalDeliveryRate N₂ M Hₑ Nₑ = popularDeliveryRate N₂ M Hₑ + ((Nₑ : ℝ) - (Hₑ : ℝ)) := by
  unfold totalDeliveryRate
  rfl

/-- Exact savings identity for `totalDeliveryRate`:
`totalDeliveryRate N₂ M Hₑ Nₑ = Nₑ - ∑ k ∈ Icc 1 Hₑ, (1 - (1 - M / N₂) ^ k)`. -/
theorem totalDeliveryRate_eq_sub_sum {N₂ M : ℝ} (hN₂ : N₂ ≠ 0) (hM : M ≠ 0) (Hₑ Nₑ : ℕ) :
    totalDeliveryRate N₂ M Hₑ Nₑ =
      (Nₑ : ℝ) - ∑ k ∈ Finset.Icc 1 Hₑ, (1 - (1 - M / N₂) ^ k) := by
  rw [totalDeliveryRate_eq_add, popularDeliveryRate_eq_sum hN₂ hM]
  have hsum : ∑ k ∈ Finset.Icc 1 Hₑ, (1 - (1 - M / N₂) ^ k) =
      (Hₑ : ℝ) - ∑ k ∈ Finset.Icc 1 Hₑ, (1 - M / N₂) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    simp
  linarith

/-- For `0 < M < N₂`, the popular delivery rate is nonnegative. -/
theorem popularDeliveryRate_nonneg {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) (Hₑ : ℕ) :
    0 ≤ popularDeliveryRate N₂ M Hₑ := by
  rw [popularDeliveryRate_eq_sum (by linarith) (ne_of_gt hM)]
  apply Finset.sum_nonneg
  intro k _
  have h1 : 0 ≤ 1 - M / N₂ := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact le_of_lt hMN
  exact pow_nonneg h1 k

/-- For `0 < M < N₂` and `1 ≤ Hₑ`, the popular delivery rate is strictly positive. -/
theorem popularDeliveryRate_pos {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) {Hₑ : ℕ} (hH : 1 ≤ Hₑ) :
    0 < popularDeliveryRate N₂ M Hₑ := by
  rw [popularDeliveryRate_eq_sum (by linarith) (ne_of_gt hM)]
  have hbase : 0 < 1 - M / N₂ := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hMN
  have h1mem : 1 ∈ Finset.Icc 1 Hₑ := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  exact Finset.sum_pos (fun k _ ↦ pow_pos hbase k) ⟨1, h1mem⟩

/-- For `0 < M < N₂` and `1 ≤ Hₑ`, coded delivery is strictly cheaper than uncoded delivery `Hₑ`.
-/
theorem popularDeliveryRate_lt_cast {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) {Hₑ : ℕ}
    (hH : 1 ≤ Hₑ) : popularDeliveryRate N₂ M Hₑ < (Hₑ : ℝ) := by
  rw [popularDeliveryRate_eq_sum (by linarith) (ne_of_gt hM)]
  have h0 : 0 < 1 - M / N₂ := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hMN
  have h1 : 1 - M / N₂ < 1 := by
    have : 0 < M / N₂ := div_pos hM (by linarith)
    linarith
  have hlt : ∑ k ∈ Finset.Icc 1 Hₑ, (1 - M / N₂) ^ k < ∑ _k ∈ Finset.Icc 1 Hₑ, (1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH⟩⟩
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact pow_lt_one₀ (le_of_lt h0) h1 (by omega)
  simpa [Nat.card_Icc] using hlt

/-- For `0 < M < N₂` and `1 ≤ Hₑ`, caching strictly improves upon uncoded delivery `Nₑ`. -/
theorem totalDeliveryRate_lt_distinctRequests {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) {Hₑ Nₑ : ℕ}
    (hH : 1 ≤ Hₑ) : totalDeliveryRate N₂ M Hₑ Nₑ < (Nₑ : ℝ) := by
  have h := popularDeliveryRate_lt_cast hM hMN hH
  rw [totalDeliveryRate_eq_add]
  linarith

/-- The decentralized achievable rate region `R_D / F` for a family of user-demand distributions
`μ : ∀ K, Measure (Fin K → Fin N)` and popular group `P` (`main.tex:137-140`). -/
def decentralizedRateRegion {N : ℕ} (M : ℝ) (P : Finset (Fin N))
    (μ : ∀ K : ℕ, Measure (Fin K → Fin N)) : Set (ℕ → ℝ) :=
  {r | ∀ K : ℕ,
    ∫ d, popularDeliveryRate (P.card : ℝ) M (popularRequests d P) ∂(μ K) ≤ r K}

/-- Membership characterization of `decentralizedRateRegion`. -/
theorem mem_decentralizedRateRegion_iff {N : ℕ} {M : ℝ} {P : Finset (Fin N)}
    {μ : ∀ K : ℕ, Measure (Fin K → Fin N)} {r : ℕ → ℝ} :
    r ∈ decentralizedRateRegion M P μ ↔
      ∀ K : ℕ,
        ∫ d, popularDeliveryRate (P.card : ℝ) M (popularRequests d P) ∂(μ K) ≤ r K :=
  Iff.rfl

/-- Physical total delivery rate incurred by popular group `P` on demand vector `d` with cache size
`M`: when `|P| ≤ M`, all popular files fit in every user's cache (popular delivery rate `0`), and
when `M < |P|`, the decentralized coded delivery rate applies (`main.tex:139, 202-204`). -/
noncomputable def groupDeliveryRate {K N : ℕ} (M : ℝ) (d : Fin K → Fin N)
    (P : Finset (Fin N)) : ℝ :=
  (if M < (P.card : ℝ) then popularDeliveryRate (P.card : ℝ) M (popularRequests d P) else 0) +
    (unpopularRequests d P : ℝ)

/-- When `M < |P|`, `groupDeliveryRate` equals `totalDeliveryRate |P| M Hₑ(d) Nₑ(d)`. -/
theorem groupDeliveryRate_eq_totalDeliveryRate {K N : ℕ} {M : ℝ} {d : Fin K → Fin N}
    {P : Finset (Fin N)} (h : M < (P.card : ℝ)) :
    groupDeliveryRate M d P =
      totalDeliveryRate (P.card : ℝ) M (popularRequests d P) (distinctRequests d) := by
  have hsum : (unpopularRequests d P : ℝ) =
      (distinctRequests d : ℝ) - (popularRequests d P : ℝ) := by
    have hnat := popularRequests_add_unpopularRequests d P
    have hcast : (popularRequests d P : ℝ) + (unpopularRequests d P : ℝ) =
        (distinctRequests d : ℝ) := by exact_mod_cast hnat
    linarith
  simp [groupDeliveryRate, totalDeliveryRate, h, hsum]

/-- When `|P| ≤ M`, `groupDeliveryRate` equals the number of unpopular distinct requests. -/
theorem groupDeliveryRate_of_le {K N : ℕ} {M : ℝ} {d : Fin K → Fin N}
    {P : Finset (Fin N)} (h : (P.card : ℝ) ≤ M) :
    groupDeliveryRate M d P = (unpopularRequests d P : ℝ) := by
  simp [groupDeliveryRate, not_lt.mpr h]

/-- When `P` has cardinality `M` (`|P| = M`), `groupDeliveryRate` equals `totalDeliveryRate`. -/
theorem groupDeliveryRate_eq_totalDeliveryRate_of_le {K N : ℕ} {M : ℝ} {d : Fin K → Fin N}
    {P : Finset (Fin N)} (h : M ≤ (P.card : ℝ)) :
    groupDeliveryRate M d P =
      totalDeliveryRate (P.card : ℝ) M (popularRequests d P) (distinctRequests d) := by
  rcases eq_or_lt_of_le h with hEq | hLt
  · have hsum : (unpopularRequests d P : ℝ) =
        (distinctRequests d : ℝ) - (popularRequests d P : ℝ) := by
      have hnat := popularRequests_add_unpopularRequests d P
      have hcast : (popularRequests d P : ℝ) + (unpopularRequests d P : ℝ) =
          (distinctRequests d : ℝ) := by exact_mod_cast hnat
      linarith
    rw [groupDeliveryRate_of_le (le_of_eq hEq.symm), totalDeliveryRate_eq_add, ← hEq,
      popularDeliveryRate_self, zero_add, hsum]
  · exact groupDeliveryRate_eq_totalDeliveryRate hLt

/-- With an empty popular group (`P = ∅`) and `0 ≤ M`, the delivery rate equals `Nₑ(d)`. -/
theorem groupDeliveryRate_empty {K N : ℕ} {M : ℝ} (hM : 0 ≤ M) (d : Fin K → Fin N) :
    groupDeliveryRate M d ∅ = (distinctRequests d : ℝ) := by
  rw [groupDeliveryRate_of_le (by simpa using hM)]
  simp [unpopularRequests, distinctRequests]

/-- For `0 < M`, `groupDeliveryRate M d P` is always nonnegative. -/
theorem groupDeliveryRate_nonneg {K N : ℕ} {M : ℝ} (hM : 0 < M) (d : Fin K → Fin N)
    (P : Finset (Fin N)) : 0 ≤ groupDeliveryRate M d P := by
  unfold groupDeliveryRate
  split_ifs with h
  · exact add_nonneg (popularDeliveryRate_nonneg hM h _) (Nat.cast_nonneg _)
  · exact add_nonneg le_rfl (Nat.cast_nonneg _)

/-! ### Oracle policy rate and cumulative regret (§II.C, §IV, `main.tex:142-150, 233-239`) -/

/-- The oracle policy delivery rate `R^O(d)` on demand vector `d` with cache size `M`: the minimum
of `groupDeliveryRate M d (prefixGroup N n₂)` over all prefix popular groups `n₂ ∈ {0, ..., N}`
(`main.tex:233-239`). -/
noncomputable def oracleRate {K N : ℕ} (M : ℝ) (d : Fin K → Fin N) : ℝ :=
  (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n₂ ↦ groupDeliveryRate M d (prefixGroup N n₂))

/-- The oracle rate is at most the rate of every prefix popular group `prefixGroup N n₂`. -/
theorem oracleRate_le_prefix {K N : ℕ} (M : ℝ) (d : Fin K → Fin N) {n₂ : ℕ} (hn₂ : n₂ ≤ N) :
    oracleRate M d ≤ groupDeliveryRate M d (prefixGroup N n₂) :=
  Finset.inf'_le (f := fun n ↦ groupDeliveryRate M d (prefixGroup N n))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₂))

/-- There exists a prefix cutoff `n₂ ≤ N` achieving `oracleRate M d`. -/
theorem exists_oracle_minimizer {K N : ℕ} (M : ℝ) (d : Fin K → Fin N) :
    ∃ n₂ ≤ N, groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d := by
  obtain ⟨n₂, hn₂, hmin⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ groupDeliveryRate M d (prefixGroup N n))
  exact ⟨n₂, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂), hmin.symm⟩

/-- Cumulative expected regret `R^π(T) = ∑_{t=0}^{T-1} E[R^π_{total}(t) - R^O(t)]` over a horizon
of `T` rounds (`main.tex:147-150`). -/
noncomputable def cumulativeRegret {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Rπ RO : ℕ → Ω → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ ω, (Rπ t ω - RO t ω) ∂μ

/-- Linearity of cumulative regret into expected policy rate minus expected oracle rate. -/
theorem cumulativeRegret_eq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Rπ RO : ℕ → Ω → ℝ} {T : ℕ}
    (hπ : ∀ t < T, Integrable (Rπ t) μ) (hO : ∀ t < T, Integrable (RO t) μ) :
    cumulativeRegret μ Rπ RO T =
      (∑ t ∈ Finset.range T, ∫ ω, Rπ t ω ∂μ) - ∑ t ∈ Finset.range T, ∫ ω, RO t ω ∂μ := by
  unfold cumulativeRegret
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t < T := Finset.mem_range.mp ht
  exact integral_sub (hπ t ht') (hO t ht')

/-- Any policy choosing a prefix popular group of the true popularity order incurs nonnegative
cumulative regret against the oracle policy. -/
theorem cumulativeRegret_nonneg_of_prefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (M : ℝ) (demands : ℕ → Ω → Fin K → Fin N) (cutoff : ℕ → Ω → ℕ)
    (hcut : ∀ t ω, cutoff t ω ≤ N) (T : ℕ) :
    0 ≤ cumulativeRegret μ
      (fun t ω ↦ groupDeliveryRate M (demands t ω) (prefixGroup N (cutoff t ω)))
      (fun t ω ↦ oracleRate M (demands t ω)) T := by
  unfold cumulativeRegret
  apply Finset.sum_nonneg
  intro t _
  apply integral_nonneg
  intro ω
  exact sub_nonneg.mpr (oracleRate_le_prefix M (demands t ω) (hcut t ω))

/-- Matching the oracle policy at every round achieves zero cumulative regret. -/
theorem cumulativeRegret_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℕ → Ω → ℝ) (T : ℕ) : cumulativeRegret μ R R T = 0 := by
  simp [cumulativeRegret]

end Papers.arxiv_2603_07292
