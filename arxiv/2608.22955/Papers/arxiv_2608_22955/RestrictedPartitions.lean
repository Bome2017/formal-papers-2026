module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2608_22955.Defs

import PaperLib.Combinatorics.Enumerative.PartitionAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of Restricted Partition Families

This module formalizes Lemmas 3.3 and 3.4 of `arXiv:2608.22955v1` under standard Lean axioms,
estimating the number of partitions of $t$ with parts at most $\mu(t) = \lceil 2\sqrt{t}\log t
\rceil$ and establishing the size and logarithmic asymptotics of the restricted partition family
$\mathcal{A}(A, \ell)$.

## Main declarations

* `half_card_le_restricted_partBound`, `card_le_two_mul_restricted_partBound`: Lemma 3.3
  ($p_{\le \mu(t)}(t) \ge \frac{1}{2} p(t)$ for all sufficiently large $t$).
* `card_familyA_pos`, `tendsto_sigmaParam_atTop`, `nuParam_isBigO_sqrt_log`,
  `sigmaParam_add_mul_nuParam_le`, `sigmaParam_le_sub_mul_nuParam`,
  `log_card_familyA_sub_isBigO`: Lemma 3.4 ($\sigma_\ell \le \ell - K \nu_\ell$ and
  $\log |\mathcal{A}(A, \ell)| = \pi\sqrt{2\ell/3} + O(\log \ell)$).

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`, Section 3):
  - Lemma 3.3: `half_card_le_restricted_partBound`,
    `card_le_two_mul_restricted_partBound`.
  - Lemma 3.4: `card_familyA_pos`, `tendsto_sigmaParam_atTop`,
    `nuParam_isBigO_sqrt_log`, `sigmaParam_add_mul_nuParam_le`, `sigmaParam_le_sub_mul_nuParam`,
    `log_card_familyA_sub_isBigO`.

## Formalization Notes

None.
-/

public section

open scoped Asymptotics

namespace Papers.arxiv_2608_22955

/-! ### Elementary Asymptotics for `partBound`, `sigmaParam`, and `nuParam` -/

private lemma isLittleO_sqrt_mul_log_id :
    (fun x : ℝ ↦ Real.sqrt x * Real.log x) =o[Filter.atTop] fun x : ℝ ↦ x := by
  have hlog : Real.log =o[Filter.atTop] Real.sqrt := by
    refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr_right fun x ↦ ?_
    exact (Real.sqrt_eq_rpow x).symm
  have hmul := (Asymptotics.isBigO_refl Real.sqrt Filter.atTop).mul_isLittleO hlog
  refine hmul.congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  exact Real.mul_self_sqrt hx

private lemma isLittleO_sqrt_mul_log_natCast :
    (fun n : ℕ ↦ Real.sqrt n * Real.log n) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) :=
  isLittleO_sqrt_mul_log_id.comp_tendsto
    (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)

private lemma tendsto_sqrt_mul_log_atTop :
    Filter.Tendsto (fun l : ℕ ↦ Real.sqrt l * Real.log l) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mpr Filter.tendsto_id
  exact (Real.tendsto_sqrt_atTop.comp hnat).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp hnat)

private lemma partBound_ge_two_sqrt_log (t : ℕ) :
    2 * Real.sqrt t * Real.log t ≤ (partBound t : ℝ) := by
  rw [partBound_def]
  exact Nat.le_ceil _

private lemma partBound_lt_two_sqrt_log_add_one (t : ℕ) :
    (partBound t : ℝ) < 2 * Real.sqrt t * Real.log t + 1 := by
  rw [partBound_def]
  refine Nat.ceil_lt_add_one ?_
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
  positivity

private lemma eventually_partBound_bounds :
    ∀ᶠ t : ℕ in Filter.atTop, 1 ≤ partBound t ∧ partBound t ≤ t / 2 := by
  have hbound := isLittleO_sqrt_mul_log_natCast.bound (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [hbound, Filter.eventually_ge_atTop 4] with t ht h4
  have ht2 : 2 ≤ t := by omega
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht2)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpb_pos : 1 ≤ partBound t := by
    rw [partBound_def]
    exact Nat.ceil_pos.mpr (by positivity)
  have hmul_le : Real.sqrt t * Real.log t ≤ (t : ℝ) / 8 := by
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hmul_nonneg : 0 ≤ Real.sqrt t * Real.log t := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmul_nonneg,
      abs_of_nonneg ht_nonneg] at ht
    linarith
  have hpb_lt : (partBound t : ℝ) < (t : ℝ) / 4 + 1 := by
    linarith [partBound_lt_two_sqrt_log_add_one t]
  have ht_real : (4 : ℝ) ≤ t := by exact_mod_cast h4
  have hpb_le_half : (partBound t : ℝ) ≤ (t : ℝ) / 2 := by linarith
  have hpb_nat : 2 * partBound t ≤ t := by
    exact_mod_cast (by linarith : (2 : ℝ) * (partBound t : ℝ) ≤ (t : ℝ))
  exact ⟨hpb_pos, Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)⟩

private lemma sigmaParam_le_self (K l : ℕ) : sigmaParam K l ≤ l := by
  rw [sigmaParam_def]
  refine Nat.floor_le_of_le ?_
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
  have hnonneg : 0 ≤ (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l := by positivity
  linarith

private lemma eventually_sigmaParam_lower (K : ℕ) :
    ∀ᶠ l : ℕ in Filter.atTop,
      (l : ℝ) / 2 ≤ (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l ∧
      (l : ℝ) / 2 - 1 < (sigmaParam K l : ℝ) := by
  have hc : 0 < 1 / (2 * (2 * (K : ℝ) + 1)) := by positivity
  filter_upwards [isLittleO_sqrt_mul_log_natCast.bound hc,
    Filter.eventually_ge_atTop 1] with l hl hl1
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
  have hsqrt : 0 ≤ Real.sqrt (l : ℝ) := Real.sqrt_nonneg l
  have hl_nonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hmul_nonneg : 0 ≤ Real.sqrt l * Real.log l := mul_nonneg hsqrt hlog
  have h1 : Real.sqrt l * Real.log l ≤ (1 / (2 * (2 * (K : ℝ) + 1))) * (l : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmul_nonneg,
      abs_of_nonneg hl_nonneg] at hl
    exact hl
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have h2 : (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l ≤ (l : ℝ) / 2 := by
    calc (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l
        = (2 * (K : ℝ) + 1) * (Real.sqrt l * Real.log l) := by ring
      _ ≤ (2 * (K : ℝ) + 1) * ((1 / (2 * (2 * (K : ℝ) + 1))) * (l : ℝ)) := by
          gcongr
      _ = (l : ℝ) / 2 := by field_simp
  have hsub : (l : ℝ) / 2 ≤ (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l := by
    linarith
  have hfl : (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l <
      (sigmaParam K l : ℝ) + 1 := by
    rw [sigmaParam_def]
    exact Nat.lt_floor_add_one _
  exact ⟨hsub, by linarith⟩

/-- As $\ell \to \infty$, $\sigma_\ell = \lfloor \ell - (2K+1)\sqrt{\ell}\log\ell \rfloor$ tends to
$\infty$ for every fixed $K \in \mathbb{N}$. -/
theorem tendsto_sigmaParam_atTop (K : ℕ) :
    Filter.Tendsto (sigmaParam K) Filter.atTop Filter.atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hnat : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mpr Filter.tendsto_id
  have hhalf : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) / 2 - 1) Filter.atTop Filter.atTop :=
    (hnat.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hhalf
  filter_upwards [eventually_sigmaParam_lower K] with l hl
  exact hl.2.le

/-- For every fixed $K \in \mathbb{N}$, $\nu_\ell = O(\sqrt{\ell}\log\ell)$ as $\ell \to \infty$. -/
theorem nuParam_isBigO_sqrt_log (K : ℕ) :
    (fun l : ℕ ↦ (nuParam K l : ℝ)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.sqrt (l : ℝ) * Real.log (l : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  have hs1 : ∀ᶠ l : ℕ in Filter.atTop, 1 ≤ sigmaParam K l :=
    (tendsto_sigmaParam_atTop K).eventually_ge_atTop 1
  have hprod : ∀ᶠ l : ℕ in Filter.atTop, 1 ≤ Real.sqrt l * Real.log l :=
    tendsto_sqrt_mul_log_atTop.eventually_ge_atTop 1
  filter_upwards [hs1, hprod] with l hsl hpr
  have hle : sigmaParam K l ≤ l := sigmaParam_le_self K l
  have hs_pos : (0 : ℝ) < sigmaParam K l := Nat.cast_pos.mpr hsl
  have hs_le_real : (sigmaParam K l : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hle
  have hsqrt_le : Real.sqrt (sigmaParam K l) ≤ Real.sqrt l := Real.sqrt_le_sqrt hs_le_real
  have hlog_le : Real.log (sigmaParam K l) ≤ Real.log l :=
    Real.log_le_log hs_pos hs_le_real
  have hlog_s : 0 ≤ Real.log (sigmaParam K l : ℝ) := Real.log_natCast_nonneg _
  have hsqrt_s : 0 ≤ Real.sqrt (sigmaParam K l : ℝ) := Real.sqrt_nonneg _
  have hnu_lt : (nuParam K l : ℝ) < 2 * Real.sqrt l * Real.log l + 1 := by
    rw [nuParam_def]
    have h1 := partBound_lt_two_sqrt_log_add_one (sigmaParam K l)
    have h2 : Real.sqrt (sigmaParam K l) * Real.log (sigmaParam K l) ≤
        Real.sqrt l * Real.log l :=
      mul_le_mul hsqrt_le hlog_le hlog_s (Real.sqrt_nonneg _)
    linarith
  have hnu_nonneg : 0 ≤ (nuParam K l : ℝ) := Nat.cast_nonneg _
  have hpr_nonneg : 0 ≤ Real.sqrt l * Real.log l := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnu_nonneg, abs_of_nonneg hpr_nonneg]
  linarith

/-- For fixed $K \ge 1$, $\sigma_\ell + K \nu_\ell \le \ell$ for all sufficiently large $\ell$. -/
theorem sigmaParam_add_mul_nuParam_le {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ l : ℕ in Filter.atTop, sigmaParam K l + K * nuParam K l ≤ l := by
  have hs1 : ∀ᶠ l : ℕ in Filter.atTop, 1 ≤ sigmaParam K l :=
    (tendsto_sigmaParam_atTop K).eventually_ge_atTop 1
  have hprod : ∀ᶠ l : ℕ in Filter.atTop, (K : ℝ) ≤ Real.sqrt l * Real.log l :=
    tendsto_sqrt_mul_log_atTop.eventually_ge_atTop (K : ℝ)
  filter_upwards [eventually_sigmaParam_lower K, hs1, hprod] with l hl hsl hpr
  have hle : sigmaParam K l ≤ l := sigmaParam_le_self K l
  have hs_pos : (0 : ℝ) < sigmaParam K l := Nat.cast_pos.mpr hsl
  have hs_le_real : (sigmaParam K l : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hle
  have hsqrt_le : Real.sqrt (sigmaParam K l) ≤ Real.sqrt l := Real.sqrt_le_sqrt hs_le_real
  have hlog_le : Real.log (sigmaParam K l) ≤ Real.log l :=
    Real.log_le_log hs_pos hs_le_real
  have hlog_s : 0 ≤ Real.log (sigmaParam K l : ℝ) := Real.log_natCast_nonneg _
  have hnu_le : (nuParam K l : ℝ) ≤ 2 * Real.sqrt l * Real.log l + 1 := by
    rw [nuParam_def]
    have h1 := partBound_lt_two_sqrt_log_add_one (sigmaParam K l)
    have h2 : Real.sqrt (sigmaParam K l) * Real.log (sigmaParam K l) ≤
        Real.sqrt l * Real.log l :=
      mul_le_mul hsqrt_le hlog_le hlog_s (Real.sqrt_nonneg _)
    linarith
  have harg_nonneg : 0 ≤ (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith [hl.1]
  have hsig_le : (sigmaParam K l : ℝ) ≤
      (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l := by
    rw [sigmaParam_def]
    exact Nat.floor_le harg_nonneg
  have hK0 : (0 : ℝ) ≤ K := (Nat.cast_pos.mpr hK).le
  have hKnu : (K : ℝ) * (nuParam K l : ℝ) ≤ (K : ℝ) * (2 * Real.sqrt l * Real.log l + 1) :=
    mul_le_mul_of_nonneg_left hnu_le hK0
  have hsum_real : (sigmaParam K l : ℝ) + (K : ℝ) * (nuParam K l : ℝ) ≤ (l : ℝ) := by
    nlinarith
  exact_mod_cast hsum_real

/-- Since $2\sqrt{t}\log t \ge 0$ for every $t \in \mathbb{N}$, `(partBound t : ℤ)` equals the
integer ceiling $\lceil 2\sqrt{t}\log t \rceil$. -/
theorem partBound_coe_int_eq_ceil (t : ℕ) :
    (partBound t : ℤ) = ⌈2 * Real.sqrt t * Real.log t⌉ := by
  rw [partBound_def]
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
  exact Int.natCast_ceil_eq_ceil (by positivity)

/-- For all sufficiently large $\ell$, `(sigmaParam K l : ℤ)` equals the integer floor
$\lfloor \ell - (2K+1)\sqrt{\ell}\log\ell \rfloor$. -/
theorem eventually_sigmaParam_coe_int_eq_floor (K : ℕ) :
    ∀ᶠ l : ℕ in Filter.atTop,
      (sigmaParam K l : ℤ) = ⌊(l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l⌋ := by
  filter_upwards [eventually_sigmaParam_lower K] with l hl
  rw [sigmaParam_def]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  exact Int.natCast_floor_eq_floor (by linarith [hl.1])

/-- For fixed $K \ge 1$, $\sigma_\ell \le \ell - K \nu_\ell$ for all sufficiently large $\ell$. -/
theorem sigmaParam_le_sub_mul_nuParam {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ l : ℕ in Filter.atTop, sigmaParam K l ≤ l - K * nuParam K l :=
  (sigmaParam_add_mul_nuParam_le hK).mono fun _ h ↦ Nat.le_sub_of_add_le h

/-- Integer-valued form of $\sigma_\ell \le \ell - K \nu_\ell$ for fixed $K \ge 1$ and all
sufficiently large $\ell$. -/
theorem sigmaParam_coe_int_le_sub_mul_nuParam {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ l : ℕ in Filter.atTop,
      (sigmaParam K l : ℤ) ≤ (l : ℤ) - (K : ℤ) * (nuParam K l : ℤ) := by
  filter_upwards [sigmaParam_add_mul_nuParam_le hK] with l h
  have hZ : (sigmaParam K l : ℤ) + (K : ℤ) * (nuParam K l : ℤ) ≤ (l : ℤ) := by
    exact_mod_cast h
  omega

/-! ### Lemma 3.3: Partitions with Bounded Largest Part -/

private lemma card_compl_restricted_le (t : ℕ) :
    (Nat.Partition.restricted t (· ≤ partBound t))ᶜ.card ≤
      t * Fintype.card (t - partBound t).Partition := by
  let R := Nat.Partition.restricted t (· ≤ partBound t)
  have hsub : Rᶜ ⊆ (Finset.Icc (partBound t + 1) t).biUnion fun b ↦
      Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts := by
    intro p hp
    rw [Finset.mem_compl] at hp
    have hnot : ¬ ∀ b ∈ p.parts, b ≤ partBound t := by
      simpa [R, Nat.Partition.restricted] using hp
    push Not at hnot
    rcases hnot with ⟨b, hb_mem, hb_gt⟩
    have hb_le_t : b ≤ t := by
      calc b ≤ p.parts.sum := Multiset.le_sum_of_mem hb_mem
        _ = t := p.parts_sum
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb_gt, hb_le_t⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hb_mem⟩
  have hsum : Rᶜ.card ≤ ∑ b ∈ Finset.Icc (partBound t + 1) t,
      (Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ b ∈ Finset.Icc (partBound t + 1) t,
      (Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts).card ≤
        Fintype.card (t - partBound t).Partition := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb_lo, hb_hi⟩
    have hb1 : 1 ≤ b := by omega
    have hcard_eq : (Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts).card =
        Fintype.card (t - b).Partition := by
      have hsub_eq : (Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts).card =
          Fintype.card { p : t.Partition // b ∈ p.parts } := by
        simpa using (Fintype.card_subtype (fun p : t.Partition ↦ b ∈ p.parts)).symm
      rw [hsub_eq]
      exact Fintype.card_congr (Nat.Partition.partitionWithPartEquiv hb1 hb_hi)
    rw [hcard_eq]
    exact Nat.Partition.card_mono (Nat.sub_le_sub_left (by omega : partBound t ≤ b) t)
  have hIcc : (Finset.Icc (partBound t + 1) t).card ≤ t := by
    have hsubIcc : Finset.Icc (partBound t + 1) t ⊆ Finset.Icc 1 t :=
      Finset.Icc_subset_Icc_left (by omega)
    calc (Finset.Icc (partBound t + 1) t).card ≤ (Finset.Icc 1 t).card :=
          Finset.card_le_card hsubIcc
      _ = t := by rw [Nat.card_Icc]; omega
  calc Rᶜ.card
      ≤ ∑ b ∈ Finset.Icc (partBound t + 1) t,
          (Finset.univ.filter fun p : t.Partition ↦ b ∈ p.parts).card := hsum
    _ ≤ ∑ _ ∈ Finset.Icc (partBound t + 1) t, Fintype.card (t - partBound t).Partition :=
        Finset.sum_le_sum hterm
    _ = (Finset.Icc (partBound t + 1) t).card * Fintype.card (t - partBound t).Partition := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t * Fintype.card (t - partBound t).Partition :=
        Nat.mul_le_mul_right _ hIcc

private lemma pi_sqrt_two_thirds_gt_one : 1 < Real.pi * Real.sqrt (2 / 3 : ℝ) := by
  have hsq : (1 : ℝ) < 2 * Real.sqrt (2 / 3 : ℝ) := by
    have h1 : (1 : ℝ) ^ 2 < (2 * Real.sqrt (2 / 3 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (2 / 3 : ℝ)]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hs : 0 ≤ Real.sqrt (2 / 3 : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- For all sufficiently large $t$, at least half of all integer partitions of $t$ have every part
at most $\mu(t) = \lceil 2\sqrt{t}\log t \rceil$. -/
theorem half_card_le_restricted_partBound :
    ∀ᶠ t : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (Fintype.card t.Partition : ℝ) ≤
        ((Nat.Partition.restricted t (· ≤ partBound t)).card : ℝ) := by
  rcases Nat.Partition.log_card_sub_pi_sqrt_isBigO.bound with ⟨C, hC_spec⟩
  have hC_nonneg : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC_spec.exists
    have hCn : ‖Real.log (Fintype.card n.Partition) -
        (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log n)‖ ≤ C := by
      simpa using hn
    exact le_trans (norm_nonneg _) hCn
  have hC_ev : ∀ᶠ n : ℕ in Filter.atTop,
      |Real.log (Fintype.card n.Partition) -
        (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log n)| ≤ C := by
    filter_upwards [hC_spec] with n hn
    simpa [Real.norm_eq_abs, norm_one, mul_one] using hn
  have htend_sub : Filter.Tendsto (fun t : ℕ ↦ t - partBound t) Filter.atTop Filter.atTop := by
    have hnat : Filter.Tendsto (fun t : ℕ ↦ t / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b, fun n hn ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)⟩
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hnat
    filter_upwards [eventually_partBound_bounds] with t ht
    omega
  have hC_sub : ∀ᶠ t : ℕ in Filter.atTop,
      |Real.log (Fintype.card (t - partBound t).Partition) -
        (Real.pi * Real.sqrt (2 * ((t - partBound t : ℕ) : ℝ) / 3) -
          Real.log ((t - partBound t : ℕ) : ℝ))| ≤ C :=
    htend_sub.eventually hC_ev
  have hc_pos : 0 < Real.pi * Real.sqrt (2 / 3 : ℝ) - 1 := sub_pos.mpr pi_sqrt_two_thirds_gt_one
  have hlog_large : ∀ᶠ t : ℕ in Filter.atTop,
      (Real.log 2 + 2 * C - Real.log (1 / 2 : ℝ)) /
        (Real.pi * Real.sqrt (2 / 3 : ℝ) - 1) ≤ Real.log t :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)).eventually_ge_atTop _
  filter_upwards [eventually_partBound_bounds, hC_ev, hC_sub, hlog_large,
    Filter.eventually_ge_atTop 2] with t ⟨_, hpb_half⟩ hCt hCsub hlog_l ht2
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hpb_le_t : partBound t ≤ t := le_trans hpb_half (Nat.div_le_self t 2)
  have hs_nat_pos : 0 < t - partBound t := by omega
  have hs_pos : (0 : ℝ) < ((t - partBound t : ℕ) : ℝ) := Nat.cast_pos.mpr hs_nat_pos
  have hs_eq : ((t - partBound t : ℕ) : ℝ) = (t : ℝ) - (partBound t : ℝ) := by
    rw [Nat.cast_sub hpb_le_t]
  have hpb_real_half : (partBound t : ℝ) ≤ (t : ℝ) / 2 := by
    have hmul : partBound t * 2 ≤ t := (Nat.le_div_iff_mul_le (by norm_num)).mp hpb_half
    have hmul_real : (partBound t : ℝ) * 2 ≤ (t : ℝ) := by exact_mod_cast hmul
    linarith
  have hs_ge_half : (t : ℝ) / 2 ≤ ((t - partBound t : ℕ) : ℝ) := by linarith
  have hlog_ratio : Real.log t - Real.log ((t - partBound t : ℕ) : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_div ht_pos.ne' hs_pos.ne']
    refine Real.log_le_log (div_pos ht_pos hs_pos) ?_
    rw [div_le_iff₀ hs_pos]
    linarith
  have hsqrt_diff : Real.log t ≤ Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ) := by
    have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqrt_s_nonneg : 0 ≤ Real.sqrt ((t - partBound t : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hsqrt_s_le : Real.sqrt ((t - partBound t : ℕ) : ℝ) ≤ Real.sqrt t :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le t (partBound t)))
    have hsum_pos : 0 < Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ) := by positivity
    have hsum_le : Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ) ≤ 2 * Real.sqrt t := by
      linarith
    have hsq_diff : (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ)) *
        (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ)) = (partBound t : ℝ) := by
      have h1 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
      have h2 : Real.sqrt ((t - partBound t : ℕ) : ℝ) ^ 2 = ((t - partBound t : ℕ) : ℝ) :=
        Real.sq_sqrt hs_pos.le
      linarith [show (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ)) *
          (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ)) =
          Real.sqrt t ^ 2 - Real.sqrt ((t - partBound t : ℕ) : ℝ) ^ 2 from by ring]
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
    have hmul : Real.log t * (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ)) ≤
        (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ)) *
          (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ)) := by
      calc Real.log t * (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ))
          ≤ Real.log t * (2 * Real.sqrt t) := mul_le_mul_of_nonneg_left hsum_le hlog_nonneg
        _ = 2 * Real.sqrt t * Real.log t := by ring
        _ ≤ (partBound t : ℝ) := partBound_ge_two_sqrt_log t
        _ = (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ)) *
              (Real.sqrt t + Real.sqrt ((t - partBound t : ℕ) : ℝ)) := hsq_diff.symm
    exact le_of_mul_le_mul_right hmul hsum_pos
  have hrad_t : Real.sqrt (2 * (t : ℝ) / 3) = Real.sqrt (2 / 3 : ℝ) * Real.sqrt t := by
    rw [show 2 * (t : ℝ) / 3 = (2 / 3 : ℝ) * t from by ring, Real.sqrt_mul (by norm_num)]
  have hrad_s : Real.sqrt (2 * ((t - partBound t : ℕ) : ℝ) / 3) =
      Real.sqrt (2 / 3 : ℝ) * Real.sqrt ((t - partBound t : ℕ) : ℝ) := by
    rw [show 2 * ((t - partBound t : ℕ) : ℝ) / 3 =
        (2 / 3 : ℝ) * ((t - partBound t : ℕ) : ℝ) from by ring,
      Real.sqrt_mul (by norm_num)]
  have hpt_pos : (0 : ℝ) < Fintype.card t.Partition :=
    Nat.cast_pos.mpr (Nat.Partition.card_pos t)
  have hps_pos : (0 : ℝ) < Fintype.card (t - partBound t).Partition :=
    Nat.cast_pos.mpr (Nat.Partition.card_pos _)
  have hratio_pos :
      0 < (t : ℝ) * Fintype.card (t - partBound t).Partition / Fintype.card t.Partition := by
    positivity
  have hCt' := abs_le.mp hCt
  have hCsub' := abs_le.mp hCsub
  rw [hrad_t] at hCt'
  rw [hrad_s] at hCsub'
  have hlog_lhs : Real.log ((t : ℝ) * Fintype.card (t - partBound t).Partition /
      Fintype.card t.Partition) =
      Real.log t + Real.log (Fintype.card (t - partBound t).Partition) -
        Real.log (Fintype.card t.Partition) := by
    rw [Real.log_div (mul_pos ht_pos hps_pos).ne' hpt_pos.ne',
      Real.log_mul ht_pos.ne' hps_pos.ne']
  have hpi_s_nonneg : 0 ≤ Real.pi * Real.sqrt (2 / 3 : ℝ) := by positivity [Real.pi_pos]
  have hlog_half : Real.log ((t : ℝ) * Fintype.card (t - partBound t).Partition /
      Fintype.card t.Partition) ≤ Real.log (1 / 2 : ℝ) := by
    have hmul_c : Real.log 2 + 2 * C - Real.log (1 / 2 : ℝ) ≤
        (Real.pi * Real.sqrt (2 / 3 : ℝ) - 1) * Real.log t :=
      (div_le_iff₀ hc_pos).mp hlog_l |>.trans (by rw [mul_comm])
    have hsqrt_ineq : Real.pi * Real.sqrt (2 / 3 : ℝ) * Real.log t ≤
        Real.pi * Real.sqrt (2 / 3 : ℝ) *
          (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_diff hpi_s_nonneg
    have hpi_diff : Real.pi * (Real.sqrt (2 / 3 : ℝ) * Real.sqrt ((t - partBound t : ℕ) : ℝ)) -
        Real.pi * (Real.sqrt (2 / 3 : ℝ) * Real.sqrt t) =
        -(Real.pi * Real.sqrt (2 / 3 : ℝ) *
          (Real.sqrt t - Real.sqrt ((t - partBound t : ℕ) : ℝ))) := by ring
    rw [hlog_lhs]
    linarith [hCt'.1, hCsub'.2, hpi_diff]
  have hratio_le : (t : ℝ) * Fintype.card (t - partBound t).Partition /
      Fintype.card t.Partition ≤ 1 / 2 :=
    (Real.log_le_log_iff hratio_pos (by norm_num)).mp hlog_half
  have hcompl_le : ((Nat.Partition.restricted t (· ≤ partBound t))ᶜ.card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card t.Partition : ℝ) := by
    have h1 : ((Nat.Partition.restricted t (· ≤ partBound t))ᶜ.card : ℝ) ≤
        (t : ℝ) * Fintype.card (t - partBound t).Partition := by
      exact_mod_cast card_compl_restricted_le t
    have h2 : (t : ℝ) * Fintype.card (t - partBound t).Partition ≤
        (1 / 2 : ℝ) * (Fintype.card t.Partition : ℝ) :=
      (div_le_iff₀ hpt_pos).mp hratio_le
    linarith
  have hcompl_eq : (Nat.Partition.restricted t (· ≤ partBound t)).card +
      (Nat.Partition.restricted t (· ≤ partBound t))ᶜ.card = Fintype.card t.Partition := by
    rw [Finset.card_compl]
    exact Nat.add_sub_of_le (Nat.Partition.restricted t (· ≤ partBound t)).card_le_univ
  have hcompl_real : ((Nat.Partition.restricted t (· ≤ partBound t)).card : ℝ) +
      ((Nat.Partition.restricted t (· ≤ partBound t))ᶜ.card : ℝ) =
      (Fintype.card t.Partition : ℝ) := by
    exact_mod_cast hcompl_eq
  linarith

/-- Natural-number inequality $p(t) \le 2 p_{\le \mu(t)}(t)$ for all sufficiently large $t$. -/
theorem card_le_two_mul_restricted_partBound :
    ∀ᶠ t : ℕ in Filter.atTop,
      Fintype.card t.Partition ≤ 2 * (Nat.Partition.restricted t (· ≤ partBound t)).card := by
  filter_upwards [half_card_le_restricted_partBound] with t ht
  exact_mod_cast (by linarith : (Fintype.card t.Partition : ℝ) ≤
    2 * ((Nat.Partition.restricted t (· ≤ partBound t)).card : ℝ))

/-! ### Lemma 3.4: Cardinality and Logarithmic Asymptotics of `familyA` -/

/-- The family $\mathcal{A}(A, \ell)$ is always nonempty since it contains the empty partition of
$0$. -/
theorem card_familyA_pos (A K l : ℕ) : 0 < (familyA A K l).card := by
  refine Finset.card_pos.mpr ⟨⟨0, default⟩, ?_⟩
  rw [mem_familyA_iff]
  refine ⟨Nat.zero_le _, fun b hb ↦ ?_⟩
  exfalso
  have hpos : 0 < b := (default : Nat.Partition 0).parts_pos hb
  have hle : b ≤ (default : Nat.Partition 0).parts.sum := Multiset.le_sum_of_mem hb
  rw [(default : Nat.Partition 0).parts_sum] at hle
  omega

private lemma card_familyA_le (A K l : ℕ) :
    (familyA A K l).card ≤ (sigmaParam K l + 1) * Fintype.card (sigmaParam K l).Partition := by
  have hsub : familyA A K l ⊆
      (Finset.Iic (sigmaParam K l)).sigma fun _ ↦ (Finset.univ : Finset _) := by
    intro x hx
    rw [mem_familyA_iff] at hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr hx.1, Finset.mem_univ _⟩
  calc (familyA A K l).card
      ≤ ((Finset.Iic (sigmaParam K l)).sigma fun _ ↦ (Finset.univ : Finset _)).card :=
        Finset.card_le_card hsub
    _ = ∑ t ∈ Finset.Iic (sigmaParam K l), Fintype.card t.Partition := by
        simp [Finset.card_sigma]
    _ ≤ ∑ _ ∈ Finset.Iic (sigmaParam K l), Fintype.card (sigmaParam K l).Partition :=
        Finset.sum_le_sum fun t ht ↦ Nat.Partition.card_mono (Finset.mem_Iic.mp ht)
    _ = (sigmaParam K l + 1) * Fintype.card (sigmaParam K l).Partition := by
        rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]

private def dropSmallParts (A : ℕ) {s : ℕ} (lam : s.Partition) : Σ t : ℕ, Nat.Partition t :=
  ⟨(lam.parts.filter (A ≤ ·)).sum,
    ⟨lam.parts.filter (A ≤ ·), fun hb ↦ lam.parts_pos (Multiset.mem_filter.mp hb).1, rfl⟩⟩

private lemma dropSmallParts_mem_familyA {A K l : ℕ} {lam : (sigmaParam K l).Partition}
    (hlam : lam ∈ Nat.Partition.restricted (sigmaParam K l) (· ≤ nuParam K l)) :
    dropSmallParts A lam ∈ familyA A K l := by
  rw [mem_familyA_iff]
  have hR : ∀ b ∈ lam.parts, b ≤ nuParam K l := by
    simpa [Nat.Partition.restricted] using hlam
  refine ⟨?_, fun b hb ↦ ?_⟩
  · have hsplit := Multiset.filter_add_not (A ≤ ·) lam.parts
    have hsum : (lam.parts.filter (A ≤ ·)).sum +
        (lam.parts.filter (fun x ↦ ¬ A ≤ x)).sum = lam.parts.sum := by
      rw [← Multiset.sum_add, hsplit]
    rw [lam.parts_sum] at hsum
    calc (lam.parts.filter (A ≤ ·)).sum
        ≤ (lam.parts.filter (A ≤ ·)).sum +
            (lam.parts.filter (fun x ↦ ¬ A ≤ x)).sum := Nat.le_add_right _ _
      _ = sigmaParam K l := hsum
  · rcases Multiset.mem_filter.mp hb with ⟨hb_mem, hbA⟩
    exact ⟨hbA, hR b hb_mem⟩

private lemma count_mul_le_sum (m : Multiset ℕ) (k : ℕ) : m.count k * k ≤ m.sum := by
  have hsplit := Multiset.filter_add_not (· = k) m
  have hsum : (m.filter (· = k)).sum + (m.filter (· ≠ k)).sum = m.sum := by
    rw [← Multiset.sum_add, hsplit]
  have hrep : m.filter (· = k) = Multiset.replicate (m.count k) k :=
    Multiset.filter_eq' m k
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  exact hsum ▸ Nat.le_add_right _ _

private lemma card_fiber_dropSmallParts_le (A K l : ℕ) (y : Σ t : ℕ, Nat.Partition t) :
    ((Nat.Partition.restricted (sigmaParam K l) (· ≤ nuParam K l)).filter
      fun lam ↦ dropSmallParts A lam = y).card ≤ (sigmaParam K l + 1) ^ (A - 1) := by
  let F := (Nat.Partition.restricted (sigmaParam K l) (· ≤ nuParam K l)).filter
    fun lam ↦ dropSmallParts A lam = y
  let toMult : F → Fin (A - 1) → Fin (sigmaParam K l + 1) := fun lam i ↦
    ⟨lam.1.parts.count (i.1 + 1), by
      have hmul : lam.1.parts.count (i.1 + 1) * (i.1 + 1) ≤ lam.1.parts.sum :=
        count_mul_le_sum lam.1.parts (i.1 + 1)
      rw [lam.1.parts_sum] at hmul
      have hle : lam.1.parts.count (i.1 + 1) ≤ lam.1.parts.count (i.1 + 1) * (i.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact Nat.lt_succ_of_le (hle.trans hmul)⟩
  have hinj : Function.Injective toMult := by
    intro lam₁ lam₂ hmult
    have hdrop₁ : dropSmallParts A lam₁.1 = y := (Finset.mem_filter.mp lam₁.2).2
    have hdrop₂ : dropSmallParts A lam₂.1 = y := (Finset.mem_filter.mp lam₂.2).2
    have hparts_ge : lam₁.1.parts.filter (A ≤ ·) = lam₂.1.parts.filter (A ≤ ·) := by
      have heq := congrArg (fun x : Σ t : ℕ, Nat.Partition t ↦ x.2.parts) (hdrop₁.trans hdrop₂.symm)
      simpa [dropSmallParts] using heq
    have hparts_lt : lam₁.1.parts.filter (fun b ↦ ¬ A ≤ b) =
        lam₂.1.parts.filter (fun b ↦ ¬ A ≤ b) := by
      rw [Multiset.ext]
      intro k
      rw [Multiset.count_filter, Multiset.count_filter]
      by_cases hkA : ¬ A ≤ k
      · rw [ite_eq_left hkA, ite_eq_left hkA]
        rcases eq_or_ne k 0 with rfl | hk0
        · have h0₁ : 0 ∉ lam₁.1.parts := fun h ↦ Nat.lt_irrefl 0 (lam₁.1.parts_pos h)
          have h0₂ : 0 ∉ lam₂.1.parts := fun h ↦ Nat.lt_irrefl 0 (lam₂.1.parts_pos h)
          rw [Multiset.count_eq_zero.mpr h0₁, Multiset.count_eq_zero.mpr h0₂]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hklt : k < A := Nat.lt_of_not_le hkA
          let i : Fin (A - 1) := ⟨k - 1, by omega⟩
          have hi : i.1 + 1 = k := by simp [i]; omega
          have hval := congrArg Fin.val (congrFun hmult i)
          simpa [toMult, hi] using hval
      · rw [ite_eq_right hkA, ite_eq_right hkA]
    have hparts : lam₁.1.parts = lam₂.1.parts := by
      rw [← Multiset.filter_add_not (A ≤ ·) lam₁.1.parts,
        ← Multiset.filter_add_not (A ≤ ·) lam₂.1.parts, hparts_ge, hparts_lt]
    exact Subtype.ext (Nat.Partition.ext hparts)
  calc F.card
      = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (Fin (A - 1) → Fin (sigmaParam K l + 1)) :=
        Fintype.card_le_of_injective toMult hinj
    _ = (sigmaParam K l + 1) ^ (A - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma restricted_sigmaParam_card_le_familyA (A K l : ℕ) :
    (Nat.Partition.restricted (sigmaParam K l) (· ≤ nuParam K l)).card ≤
      (familyA A K l).card * (sigmaParam K l + 1) ^ (A - 1) := by
  let R := Nat.Partition.restricted (sigmaParam K l) (· ≤ nuParam K l)
  have hmaps : Set.MapsTo (dropSmallParts A) ↑R ↑(familyA A K l) :=
    fun _ h ↦ dropSmallParts_mem_familyA h
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ y ∈ familyA A K l, (R.filter fun lam ↦ dropSmallParts A lam = y).card
      ≤ ∑ _ ∈ familyA A K l, (sigmaParam K l + 1) ^ (A - 1) :=
        Finset.sum_le_sum fun y _ ↦ card_fiber_dropSmallParts_le A K l y
    _ = (familyA A K l).card * (sigmaParam K l + 1) ^ (A - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- For fixed $A \ge 2$ and $K \ge 1$,
$\log |\mathcal{A}(A, \ell)| = \pi\sqrt{2\ell/3} + O(\log \ell)$ as $\ell \to \infty$. -/
theorem log_card_familyA_sub_isBigO {A K : ℕ} (hA : 2 ≤ A) (hK : 1 ≤ K) :
    (fun l : ℕ ↦
      Real.log ((familyA A K l).card : ℝ) -
        Real.pi * Real.sqrt (2 / 3 : ℝ) * Real.sqrt (l : ℝ)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
  have hA_ge1 : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hs1 : ∀ᶠ l : ℕ in Filter.atTop, 1 ≤ sigmaParam K l :=
    (tendsto_sigmaParam_atTop K).eventually_ge_atTop 1
  have hlogl_ge1_ev : ∀ᶠ l : ℕ in Filter.atTop, 1 ≤ Real.log (l : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)).eventually_ge_atTop 1
  have h1 : (fun l : ℕ ↦ Real.log ((familyA A K l).card : ℝ) -
      Real.log (Fintype.card (sigmaParam K l).Partition : ℝ)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
    have hcard_lower : ∀ᶠ l : ℕ in Filter.atTop,
        Fintype.card (sigmaParam K l).Partition ≤
          2 * ((familyA A K l).card * (sigmaParam K l + 1) ^ (A - 1)) := by
      have hlem33 := (tendsto_sigmaParam_atTop K).eventually card_le_two_mul_restricted_partBound
      filter_upwards [hlem33] with l hl
      have hfib := restricted_sigmaParam_card_le_familyA A K l
      rw [nuParam_def] at hfib
      exact hl.trans (Nat.mul_le_mul_left 2 hfib)
    refine Asymptotics.IsBigO.of_bound (Real.log 2 + (A : ℝ) + (A : ℝ) * Real.log 2) ?_
    filter_upwards [hcard_lower, hs1, hlogl_ge1_ev,
      Filter.eventually_ge_atTop 1] with l hlow hsl hlogl_ge1 hl1
    have hs_le : sigmaParam K l ≤ l := sigmaParam_le_self K l
    have hs1_pos : (0 : ℝ) < (sigmaParam K l : ℝ) + 1 := by positivity
    have hs1_le : (sigmaParam K l : ℝ) + 1 ≤ 2 * (l : ℝ) := by
      have h1 : (sigmaParam K l : ℝ) ≤ l := Nat.cast_le.mpr hs_le
      have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      linarith
    have hlog_s1_nonneg : 0 ≤ Real.log ((sigmaParam K l : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sigmaParam K l + 1))
    have hlog_s1_le : Real.log ((sigmaParam K l : ℝ) + 1) ≤ Real.log 2 + Real.log l := by
      calc Real.log ((sigmaParam K l : ℝ) + 1)
          ≤ Real.log (2 * (l : ℝ)) := Real.log_le_log hs1_pos hs1_le
        _ = Real.log 2 + Real.log l := Real.log_mul (by norm_num) (by positivity)
    have hA_pos : (0 : ℝ) < ((familyA A K l).card : ℝ) :=
      Nat.cast_pos.mpr (card_familyA_pos A K l)
    have hps_pos : (0 : ℝ) < (Fintype.card (sigmaParam K l).Partition : ℝ) :=
      Nat.cast_pos.mpr (Nat.Partition.card_pos _)
    have hup_real : ((familyA A K l).card : ℝ) ≤
        ((sigmaParam K l : ℝ) + 1) * (Fintype.card (sigmaParam K l).Partition : ℝ) := by
      exact_mod_cast card_familyA_le A K l
    have hlog_up : Real.log ((familyA A K l).card : ℝ) -
        Real.log (Fintype.card (sigmaParam K l).Partition : ℝ) ≤
        Real.log ((sigmaParam K l : ℝ) + 1) := by
      have := Real.log_le_log hA_pos hup_real
      rw [Real.log_mul hs1_pos.ne' hps_pos.ne'] at this
      linarith
    have hlow_real : (Fintype.card (sigmaParam K l).Partition : ℝ) ≤
        2 * (((familyA A K l).card : ℝ) * ((sigmaParam K l : ℝ) + 1) ^ (A - 1)) := by
      exact_mod_cast hlow
    have hlog_low : -(Real.log 2 + ((A - 1 : ℕ) : ℝ) * Real.log ((sigmaParam K l : ℝ) + 1)) ≤
        Real.log ((familyA A K l).card : ℝ) -
          Real.log (Fintype.card (sigmaParam K l).Partition : ℝ) := by
      have := Real.log_le_log hps_pos hlow_real
      rw [Real.log_mul (by norm_num) (mul_pos hA_pos (pow_pos hs1_pos _)).ne',
        Real.log_mul hA_pos.ne' (pow_pos hs1_pos _).ne', Real.log_pow] at this
      linarith
    have hA1_le : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
    have hlog_abs : |Real.log ((familyA A K l).card : ℝ) -
        Real.log (Fintype.card (sigmaParam K l).Partition : ℝ)| ≤
        Real.log 2 + (A : ℝ) * (Real.log 2 + Real.log l) := by
      rw [abs_le]
      have h1_le : Real.log ((sigmaParam K l : ℝ) + 1) ≤
          Real.log 2 + (A : ℝ) * (Real.log 2 + Real.log l) := by
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have h2_le : ((A - 1 : ℕ) : ℝ) * Real.log ((sigmaParam K l : ℝ) + 1) ≤
          (A : ℝ) * (Real.log 2 + Real.log l) :=
        mul_le_mul hA1_le hlog_s1_le hlog_s1_nonneg (by positivity)
      exact ⟨by linarith, by linarith⟩
    have hnorm_l : ‖Real.log (l : ℝ)‖ = Real.log (l : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hcoef_nonneg : 0 ≤ Real.log 2 + (A : ℝ) * Real.log 2 := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    rw [Real.norm_eq_abs, hnorm_l]
    calc |Real.log ((familyA A K l).card : ℝ) -
          Real.log (Fintype.card (sigmaParam K l).Partition : ℝ)|
        ≤ Real.log 2 + (A : ℝ) * (Real.log 2 + Real.log l) := hlog_abs
      _ = (Real.log 2 + (A : ℝ) * Real.log 2) * 1 + (A : ℝ) * Real.log l := by ring
      _ ≤ (Real.log 2 + (A : ℝ) * Real.log 2) * Real.log l + (A : ℝ) * Real.log l := by gcongr
      _ = (Real.log 2 + (A : ℝ) + (A : ℝ) * Real.log 2) * Real.log l := by ring
  have h2 : (fun l : ℕ ↦ Real.log (Fintype.card (sigmaParam K l).Partition : ℝ) -
      (Real.pi * Real.sqrt (2 * (sigmaParam K l : ℝ) / 3) -
        Real.log (sigmaParam K l : ℝ))) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
    have hhr := Nat.Partition.log_card_sub_pi_sqrt_isBigO.comp_tendsto
      (tendsto_sigmaParam_atTop K)
    have h1_log : (fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] fun l : ℕ ↦ Real.log (l : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hlogl_ge1_ev] with l hlogl_ge1
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num), Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    exact hhr.trans h1_log
  have h3 : (fun l : ℕ ↦ Real.log (sigmaParam K l : ℝ)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hs1, Filter.eventually_ge_atTop 1] with l hsl _
    have hs_pos : (0 : ℝ) < sigmaParam K l := Nat.cast_pos.mpr hsl
    have hlog_s_nonneg : 0 ≤ Real.log (sigmaParam K l : ℝ) := Real.log_natCast_nonneg _
    have hlog_l_nonneg : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg _
    have hlog_le : Real.log (sigmaParam K l : ℝ) ≤ Real.log l :=
      Real.log_le_log hs_pos (Nat.cast_le.mpr (sigmaParam_le_self K l))
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_s_nonneg, Real.norm_eq_abs,
      abs_of_nonneg hlog_l_nonneg]
    linarith
  have h4 : (fun l : ℕ ↦ Real.pi * Real.sqrt (2 * (sigmaParam K l : ℝ) / 3) -
      Real.pi * Real.sqrt (2 / 3 : ℝ) * Real.sqrt (l : ℝ)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
    refine Asymptotics.IsBigO.of_bound
      (Real.pi * Real.sqrt (2 / 3 : ℝ) * (2 * (K : ℝ) + 2)) ?_
    filter_upwards [hs1, hlogl_ge1_ev, Filter.eventually_ge_atTop 1] with l hsl hlogl_ge1 hl1
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    have hsqrt_l_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
    have hsqrt_l_ge1 : 1 ≤ Real.sqrt l := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt l := Real.sqrt_le_sqrt (by exact_mod_cast hl1)
    have hsqrt_s_le : Real.sqrt (sigmaParam K l) ≤ Real.sqrt l :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (sigmaParam_le_self K l))
    have hdiff_nonneg : 0 ≤ Real.sqrt l - Real.sqrt (sigmaParam K l) := sub_nonneg.mpr hsqrt_s_le
    have hsum_ge : Real.sqrt l ≤ Real.sqrt l + Real.sqrt (sigmaParam K l) := by
      linarith [Real.sqrt_nonneg (sigmaParam K l : ℝ)]
    have hfl : (l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l <
        (sigmaParam K l : ℝ) + 1 := by
      rw [sigmaParam_def]
      exact Nat.lt_floor_add_one _
    have hsub_le : (l : ℝ) - (sigmaParam K l : ℝ) ≤
        (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l + 1 := by linarith
    have hsq_diff : (Real.sqrt l - Real.sqrt (sigmaParam K l)) *
        (Real.sqrt l + Real.sqrt (sigmaParam K l)) = (l : ℝ) - (sigmaParam K l : ℝ) := by
      have hsq1 : Real.sqrt l ^ 2 = (l : ℝ) := Real.sq_sqrt hl_pos.le
      have hsq2 : Real.sqrt (sigmaParam K l : ℝ) ^ 2 = (sigmaParam K l : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      linarith [show (Real.sqrt l - Real.sqrt (sigmaParam K l)) *
          (Real.sqrt l + Real.sqrt (sigmaParam K l)) =
          Real.sqrt l ^ 2 - Real.sqrt (sigmaParam K l : ℝ) ^ 2 from by ring]
    have hsqrt_diff_le : Real.sqrt l - Real.sqrt (sigmaParam K l) ≤
        (2 * (K : ℝ) + 2) * Real.log l := by
      have hmul_le : (Real.sqrt l - Real.sqrt (sigmaParam K l)) * Real.sqrt l ≤
          ((2 * (K : ℝ) + 2) * Real.log l) * Real.sqrt l := by
        calc (Real.sqrt l - Real.sqrt (sigmaParam K l)) * Real.sqrt l
            ≤ (Real.sqrt l - Real.sqrt (sigmaParam K l)) *
                (Real.sqrt l + Real.sqrt (sigmaParam K l)) :=
              mul_le_mul_of_nonneg_left hsum_ge hdiff_nonneg
          _ = (l : ℝ) - (sigmaParam K l : ℝ) := hsq_diff
          _ ≤ (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l + 1 := hsub_le
          _ ≤ (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l + Real.sqrt l * Real.log l := by
              nlinarith
          _ = ((2 * (K : ℝ) + 2) * Real.log l) * Real.sqrt l := by ring
      exact le_of_mul_le_mul_right hmul_le hsqrt_l_pos
    have hrad : Real.sqrt (2 * (sigmaParam K l : ℝ) / 3) =
        Real.sqrt (2 / 3 : ℝ) * Real.sqrt (sigmaParam K l) := by
      rw [show 2 * (sigmaParam K l : ℝ) / 3 =
          (2 / 3 : ℝ) * (sigmaParam K l : ℝ) from by ring,
        Real.sqrt_mul (by norm_num)]
    have heq : Real.pi * Real.sqrt (2 * (sigmaParam K l : ℝ) / 3) -
        Real.pi * Real.sqrt (2 / 3 : ℝ) * Real.sqrt l =
        -(Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt l - Real.sqrt (sigmaParam K l))) := by
      rw [hrad]; ring
    have hc_nonneg : 0 ≤ Real.pi * Real.sqrt (2 / 3 : ℝ) := by positivity [Real.pi_pos]
    rw [heq, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hc_nonneg hdiff_nonneg),
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt l - Real.sqrt (sigmaParam K l))
        ≤ Real.pi * Real.sqrt (2 / 3 : ℝ) * ((2 * (K : ℝ) + 2) * Real.log l) :=
          mul_le_mul_of_nonneg_left hsqrt_diff_le hc_nonneg
      _ = Real.pi * Real.sqrt (2 / 3 : ℝ) * (2 * (K : ℝ) + 2) * Real.log l := by ring
  have h23 : (fun l : ℕ ↦ Real.log (Fintype.card (sigmaParam K l).Partition : ℝ) -
      Real.pi * Real.sqrt (2 * (sigmaParam K l : ℝ) / 3)) =O[Filter.atTop]
      fun l : ℕ ↦ Real.log (l : ℝ) := by
    refine (h2.sub h3).congr_left fun l ↦ ?_
    ring
  have h123 := (h1.add h23).add h4
  refine h123.congr_left fun l ↦ ?_
  ring

end Papers.arxiv_2608_22955
