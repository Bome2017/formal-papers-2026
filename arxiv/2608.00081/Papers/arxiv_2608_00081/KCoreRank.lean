module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
public import Papers.arxiv_2608_00081.KCoreRankEndpoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized Gap, K-Rank Inequality, and K×K Core (`arXiv:2608.00081v1`)

This module re-exports `Papers.«arxiv-2608.00081».KCoreRankEndpoints` and formalizes the scalar
K×K core machinery for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for read-once
polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `normGap` and `psiRatio`: continuous extensions at zero of `delta k t / t ^ 2` and
  `psi k t / t`, together with exact polynomial representations `normGap_eq_sum` and
  `psiRatio_eq_sum`, monotonicity, and endpoint bounds.
* `normGap_mul_ineq`: multiplicative inequality `normGap k t₁ * normGap k t₂ ≤
  M * normGap k (M * t₁ * t₂)` for `(k : ℝ) / 2 ≤ M` and `t₁, t₂ ∈ [0, 1]` with
  `M * t₁ * t₂ ≤ 1`.
* `kRank_ineq`: the K-rank inequality
  `lam * (k / 2) ≤ (lam + (k - 1 - lam) * (m / p) * (ℓ / v)) ^ 2` derived from `kRank_endpoint_lt`.
* `kkCore_blocks`: scalar K×K core bound on sorted nonnegative `(k - 1)`-blocks satisfying the
  K-type floor and top-zero bounds.

## Source Correspondence

* `eq:h-def` (`all_q_standalone.tex:1150-1153`): `normGap`, `psiRatio`.
* `lem:h-multiplicative`, `eq:h-multiplicative` (`all_q_standalone.tex:1160-1165`):
  `normGap_mul_ineq`.
* `lem:K-rank`, `eq:K-rank` (`all_q_standalone.tex:1195-1200`): `kRank_ineq`.
* `thm:KK-core` (`all_q_standalone.tex:1244-1246`): `kkCore_blocks`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Normalized gap and profile-to-argument ratio -/

/-- Normalized scalar gap `delta k t / t ^ 2`, extended continuously at `t = 0` by `k / 2`. -/
noncomputable def normGap (k : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (k : ℝ) / 2 else delta k t / t ^ 2

theorem normGap_def :
    normGap = fun (k : ℕ) (t : ℝ) ↦ if t = 0 then (k : ℝ) / 2 else delta k t / t ^ 2 := by rfl

@[simp, grind =]
theorem normGap_zero (k : ℕ) : normGap k 0 = (k : ℝ) / 2 := by simp [normGap]

theorem normGap_of_ne_zero (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    normGap k t = delta k t / t ^ 2 := by simp [normGap, ht]

@[simp]
theorem normGap_one {k : ℕ} (hk : 1 ≤ k) : normGap k 1 = 1 := by
  rw [normGap_of_ne_zero k one_ne_zero, delta_one hk]; norm_num

private lemma pow_gap_eq_mul_sq_sum (n : ℕ) (t : ℝ) :
    (n : ℝ) * t - (1 - t - (1 - t) ^ (n + 1)) =
      t ^ 2 * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * (1 - t) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range n, ((n + 1 - (j + 1) : ℕ) : ℝ) * (1 - t) ^ (j + 1) =
        (1 - t) * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * (1 - t) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring
    rw [hsum, mul_add, mul_left_comm (t ^ 2) (1 - t), ← ih]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_sub_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Polynomial representation of `normGap k` valid for all `t : ℝ`, including `t = 0`. -/
theorem normGap_eq_sum {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    normGap k t =
      (1 / ((k : ℝ) - 1)) *
        ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * (1 - t) ^ j := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases ht : t = 0
  · subst ht
    simp only [normGap_zero, sub_zero, one_pow, mul_one, sum_range_sub_eq, hcast]
    field_simp [hk1]; ring
  · rw [normGap_of_ne_zero k ht, delta_eq, psi_eq]
    have hpow : (1 - t) ^ k = (1 - t) ^ ((k - 1) + 1) := by congr 1; omega
    have hgap := pow_gap_eq_mul_sq_sum (k - 1) t
    rw [hcast, ← hpow] at hgap
    have hnum : t - (1 - t - (1 - t) ^ k) / ((k : ℝ) - 1) =
        (t ^ 2 * ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * (1 - t) ^ j) /
          ((k : ℝ) - 1) := by field_simp [hk1]; linarith
    rw [hnum]; field_simp [hk1, ht]

theorem continuous_normGap {k : ℕ} (hk : 2 ≤ k) : Continuous (normGap k) := by
  have heq : normGap k = fun t : ℝ ↦
      (1 / ((k : ℝ) - 1)) *
        ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * (1 - t) ^ j :=
    funext (normGap_eq_sum hk)
  rw [heq]; fun_prop

theorem antitoneOn_normGap {k : ℕ} (hk : 2 ≤ k) :
    AntitoneOn (normGap k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [normGap_eq_sum hk x, normGap_eq_sum hk y]
  have hk1 : 0 ≤ 1 / ((k : ℝ) - 1) :=
    one_div_nonneg.mpr (by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk])
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hk1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) j)
    (Nat.cast_nonneg _)

theorem one_le_normGap {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    1 ≤ normGap k t := by
  simpa [normGap_one (k := k) (by omega)] using
    antitoneOn_normGap hk ht ⟨zero_le_one, le_rfl⟩ ht.2

theorem normGap_pos {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 < normGap k t :=
  lt_of_lt_of_le zero_lt_one (one_le_normGap hk ht)

theorem normGap_le_half_card {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    normGap k t ≤ (k : ℝ) / 2 := by
  simpa [normGap_zero] using antitoneOn_normGap hk ⟨le_rfl, zero_le_one⟩ ht ht.1

theorem normGap_le_inv {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    normGap k t ≤ 1 / t := by
  rw [normGap_of_ne_zero k ht0.ne', delta_eq]
  have hpsi : 0 ≤ psi k t := psi_nonneg hk ⟨ht0.le, ht1⟩
  refine (div_le_div_of_nonneg_right (by linarith : t - psi k t ≤ t) (sq_nonneg t)).trans_eq ?_
  field_simp [ht0.ne']

/-- Ratio `psi k t / t`, extended continuously at `t = 0` by `1`. -/
noncomputable def psiRatio (k : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 1 else psi k t / t

theorem psiRatio_def :
    psiRatio = fun (k : ℕ) (t : ℝ) ↦ if t = 0 then 1 else psi k t / t := by rfl

@[simp, grind =]
theorem psiRatio_zero (k : ℕ) : psiRatio k 0 = 1 := by simp [psiRatio]

theorem psiRatio_of_ne_zero (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    psiRatio k t = psi k t / t := by simp [psiRatio, ht]

@[simp]
theorem psiRatio_one {k : ℕ} (hk : 1 ≤ k) : psiRatio k 1 = 0 := by
  rw [psiRatio_of_ne_zero k one_ne_zero, psi_one hk, zero_div]

private lemma one_sub_sub_pow_eq_mul_sum (n : ℕ) (t : ℝ) :
    1 - t - (1 - t) ^ (n + 1) = t * ∑ j ∈ Finset.range n, (1 - t) ^ (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring

/-- Polynomial representation of `psiRatio k` valid for all `t : ℝ`, including `t = 0`. -/
theorem psiRatio_eq_sum {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    psiRatio k t =
      (1 / ((k : ℝ) - 1)) * ∑ j ∈ Finset.range (k - 1), (1 - t) ^ (j + 1) := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases ht : t = 0
  · subst ht; simp [hcast, hk1]
  · rw [psiRatio_of_ne_zero k ht, psi_eq]
    have hpow : (1 - t) ^ k = (1 - t) ^ ((k - 1) + 1) := by congr 1; omega
    rw [hpow, one_sub_sub_pow_eq_mul_sum (k - 1) t]; field_simp [hk1, ht]

theorem continuous_psiRatio {k : ℕ} (hk : 2 ≤ k) : Continuous (psiRatio k) := by
  have heq : psiRatio k = fun t : ℝ ↦
      (1 / ((k : ℝ) - 1)) * ∑ j ∈ Finset.range (k - 1), (1 - t) ^ (j + 1) :=
    funext (psiRatio_eq_sum hk)
  rw [heq]; fun_prop

theorem strictAntiOn_psiRatio {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (psiRatio k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [psiRatio_eq_sum hk x, psiRatio_eq_sum hk y]
  have hk1 : 0 < 1 / ((k : ℝ) - 1) :=
    one_div_pos.mpr (by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk])
  refine mul_lt_mul_of_pos_left ?_ hk1
  have hmem0 : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, hmem0, by simpa using sub_lt_sub_left hxy 1⟩
  exact pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) (j + 1)

theorem antitoneOn_psiRatio {k : ℕ} (hk : 2 ≤ k) :
    AntitoneOn (psiRatio k) (Set.Icc 0 1) :=
  (strictAntiOn_psiRatio hk).antitoneOn

theorem psiRatio_nonneg {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ psiRatio k t := by
  simpa [psiRatio_one (k := k) (by omega)] using
    antitoneOn_psiRatio hk ht ⟨zero_le_one, le_rfl⟩ ht.2

theorem psiRatio_le_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    psiRatio k t ≤ 1 := by
  simpa [psiRatio_zero] using antitoneOn_psiRatio hk ⟨le_rfl, zero_le_one⟩ ht ht.1

/-! ## Multiplicative inequality for the normalized gap (Section 5.1, Lemma 5.1) -/

private noncomputable def gapNum (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) * t - 1 + (1 - t) ^ k

private noncomputable def gapLogSlope (k : ℕ) (t : ℝ) : ℝ :=
  t * ((k : ℝ) * (1 - (1 - t) ^ (k - 1))) / gapNum k t - 2

private lemma normGap_eq_gapNum {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    normGap k t = gapNum k t / (((k : ℝ) - 1) * t ^ 2) := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  rw [normGap_of_ne_zero k ht, delta_eq, psi_eq, gapNum]; field_simp [hk1, ht]; ring

private lemma gapNum_pos {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < gapNum k t := by
  have hk1 : 0 < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hpos : 0 < normGap k t := normGap_pos hk ⟨ht0.le, ht1⟩
  rw [normGap_eq_gapNum hk ht0.ne'] at hpos
  exact (div_pos_iff_of_pos_right (by positivity)).mp hpos

private lemma hasDerivAt_gapNum (k : ℕ) (t : ℝ) :
    HasDerivAt (gapNum k) ((k : ℝ) * (1 - (1 - t) ^ (k - 1))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x - 1) (k : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).sub_const 1
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  exact (h1.fun_add (hsub.pow k)).congr_deriv (by ring)

private lemma hasDerivAt_log_normGap {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (normGap k x)) (gapLogSlope k t / t) t := by
  have hDpos : 0 < gapNum k t := gapNum_pos hk ht0 ht1
  have hk1 : 0 < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hev : (fun x : ℝ ↦ Real.log (normGap k x)) =ᶠ[nhds t]
      (fun x : ℝ ↦ Real.log (gapNum k x) - Real.log ((k : ℝ) - 1) - 2 * Real.log x) := by
    filter_upwards [lt_mem_nhds ht0,
      (hasDerivAt_gapNum k t).continuousAt.eventually (lt_mem_nhds hDpos)] with x hx0 hxD
    have hden : 0 < ((k : ℝ) - 1) * x ^ 2 := by positivity
    rw [normGap_eq_gapNum hk hx0.ne', Real.log_div hxD.ne' hden.ne',
      Real.log_mul hk1.ne' (pow_ne_zero 2 hx0.ne'), Real.log_pow, Nat.cast_ofNat]; ring
  have hd1 := (hasDerivAt_gapNum k t).log hDpos.ne'
  have hd2 := (Real.hasDerivAt_log ht0.ne').const_mul 2
  refine ((hd1.sub_const (Real.log ((k : ℝ) - 1))).fun_sub hd2).congr_of_eventuallyEq hev
    |>.congr_deriv ?_
  rw [gapLogSlope]; field_simp [ht0.ne', hDpos.ne']

private lemma one_sub_mul_geom_sum (n : ℕ) (z : ℝ) :
    (1 - z) * ∑ j ∈ Finset.range n, z ^ j = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sq_geom_sum_ge (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (n : ℝ) ^ 2 * z ^ (n - 1) ≤ (∑ j ∈ Finset.range n, z ^ j) ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set r := Real.sqrt z
  have hr0 : 0 ≤ r := Real.sqrt_nonneg z
  have hr2 : r ^ 2 = z := Real.sq_sqrt hz
  have hsum_fin : ∑ j ∈ Finset.range n, z ^ j = ∑ i : Fin n, z ^ i.1 :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j) n).symm
  have hrev : ∑ i : Fin n, z ^ (Fin.rev i).1 = ∑ i : Fin n, z ^ i.1 :=
    Equiv.Perm.sum_comp Fin.revPerm Finset.univ (fun i : Fin n ↦ z ^ i.1) (by simp)
  have hpair : ∀ i : Fin n, 2 * r ^ (n - 1) ≤ z ^ i.1 + z ^ (Fin.rev i).1 := by
    intro i
    have hidx : i.1 + (Fin.rev i).1 = n - 1 := by rw [Fin.val_rev]; omega
    have h1 : z ^ i.1 = (r ^ i.1) ^ 2 := by rw [← hr2, pow_right_comm]
    have h2 : z ^ (Fin.rev i).1 = (r ^ (Fin.rev i).1) ^ 2 := by rw [← hr2, pow_right_comm]
    have h3 : r ^ (n - 1) = r ^ i.1 * r ^ (Fin.rev i).1 := by rw [← hidx, pow_add]
    rw [h1, h2, h3]; nlinarith [sq_nonneg (r ^ i.1 - r ^ (Fin.rev i).1)]
  have hsum_ge : (n : ℝ) * r ^ (n - 1) ≤ ∑ i : Fin n, z ^ i.1 := by
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpair i
    rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    linarith
  calc
    (n : ℝ) ^ 2 * z ^ (n - 1) = ((n : ℝ) * r ^ (n - 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, hr2]
    _ ≤ (∑ i : Fin n, z ^ i.1) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_ge 2
    _ = (∑ j ∈ Finset.range n, z ^ j) ^ 2 := by rw [hsum_fin]

private lemma antitoneOn_gapLogSlope {k : ℕ} (hk : 2 ≤ k) :
    AntitoneOn (gapLogSlope k) (Set.Ioc 0 1) := by
  let n := k - 1
  have hn_eq : k = n + 1 := by omega
  have hcast_n : (k : ℝ) = (n : ℝ) + 1 := by rw [hn_eq, Nat.cast_add, Nat.cast_one]
  let f : ℝ → ℝ := fun t ↦ t * ((k : ℝ) * (1 - (1 - t) ^ n))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      ((k : ℝ) * (1 - (1 - t) ^ n) +
        t * ((k : ℝ) * (n : ℝ) * (1 - t) ^ (n - 1))) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * (1 - (1 - x) ^ n))
        ((k : ℝ) * ((n : ℝ) * (1 - t) ^ (n - 1))) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hsub.pow n)).const_mul (k : ℝ)).congr_deriv
        (by ring)
    exact ((hasDerivAt_id t).fun_mul h1).congr_deriv (by simp only [id_eq]; ring)
  have hderiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (gapLogSlope k)
      ((((k : ℝ) * (1 - (1 - t) ^ n) + t * ((k : ℝ) * (n : ℝ) * (1 - t) ^ (n - 1))) *
          gapNum k t -
        t * ((k : ℝ) * (1 - (1 - t) ^ n)) * ((k : ℝ) * (1 - (1 - t) ^ n))) /
        (gapNum k t) ^ 2) t := by
    intro t ht
    have hq := (hf_deriv t).fun_div (hasDerivAt_gapNum k t) (gapNum_pos hk ht.1 ht.2).ne'
    change HasDerivAt (fun x ↦ f x / gapNum k x - 2) _ t
    exact (hq.fun_sub (hasDerivAt_const t (2 : ℝ))).congr_deriv (sub_zero _)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  let z := 1 - t
  have hz0 : 0 ≤ z := sub_nonneg.mpr ht'.2
  let w := z ^ (n - 1)
  have hzn : z ^ n = z * w := by
    have hn1 : n = (n - 1) + 1 := by omega
    change z ^ n = z * z ^ (n - 1); conv_lhs => rw [hn1, pow_succ']
  have hzk : z ^ k = z ^ 2 * w := by rw [hn_eq, pow_succ', hzn]; ring
  have hD : gapNum k t = (n : ℝ) - ((n : ℝ) + 1) * z + z ^ 2 * w := by
    rw [gapNum, show 1 - t = z from rfl, show t = 1 - z by dsimp [z]; ring, hzk, hcast_n]; ring
  change (((k : ℝ) * (1 - z ^ n) + t * ((k : ℝ) * (n : ℝ) * w)) * gapNum k t -
    t * ((k : ℝ) * (1 - z ^ n)) * ((k : ℝ) * (1 - z ^ n))) ≤ 0
  have hident :
      (((k : ℝ) * (1 - z ^ n) + t * ((k : ℝ) * (n : ℝ) * w)) * gapNum k t -
          t * ((k : ℝ) * (1 - z ^ n)) * ((k : ℝ) * (1 - z ^ n))) =
        -(k : ℝ) * ((1 - z * w) ^ 2 - (n : ℝ) ^ 2 * w * (1 - z) ^ 2) := by
    rw [hD, hzn, show t = 1 - z by dsimp [z]; ring, hcast_n]; ring
  rw [hident, ← hzn, ← one_sub_mul_geom_sum n z]
  have hsq : 0 ≤ (1 - z) ^ 2 * ((∑ j ∈ Finset.range n, z ^ j) ^ 2 - (n : ℝ) ^ 2 * w) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sq_geom_sum_ge n hz0))
  have hrew : ((1 - z) * ∑ j ∈ Finset.range n, z ^ j) ^ 2 - (n : ℝ) ^ 2 * w * (1 - z) ^ 2 =
      (1 - z) ^ 2 * ((∑ j ∈ Finset.range n, z ^ j) ^ 2 - (n : ℝ) ^ 2 * w) := by ring
  rw [hrew]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hsq

private lemma normGap_mul_le_sq_sqrt {k : ℕ} (hk : 2 ≤ k) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioc 0 1) (ht₂ : t₂ ∈ Set.Ioc 0 1) :
    normGap k t₁ * normGap k t₂ ≤ normGap k (Real.sqrt (t₁ * t₂)) ^ 2 := by
  let F : ℝ → ℝ := fun u ↦ Real.log (normGap k (Real.exp u))
  have hF_deriv : ∀ u ≤ (0 : ℝ), HasDerivAt F (gapLogSlope k (Real.exp u)) u := by
    intro u hu
    have hexp : Real.exp u ∈ Set.Ioc (0 : ℝ) 1 := ⟨Real.exp_pos u, Real.exp_le_one_iff.mpr hu⟩
    refine ((hasDerivAt_log_normGap hk hexp.1 hexp.2).comp u (Real.hasDerivAt_exp u)).congr_deriv ?_
    field_simp [(Real.exp_pos u).ne']
  have hconc : ConcaveOn ℝ (Set.Iic 0) F := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Iic 0)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hF_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u₁ hu₁ u₂ hu₂ hu
    rw [(hF_deriv u₁ (interior_subset hu₁)).deriv, (hF_deriv u₂ (interior_subset hu₂)).deriv]
    exact antitoneOn_gapLogSlope hk
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (interior_subset hu₁)⟩
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (interior_subset hu₂)⟩ (Real.exp_le_exp.mpr hu)
  have hu₁ : Real.log t₁ ∈ Set.Iic (0 : ℝ) := Real.log_nonpos ht₁.1.le ht₁.2
  have hu₂ : Real.log t₂ ∈ Set.Iic (0 : ℝ) := Real.log_nonpos ht₂.1.le ht₂.2
  have hmid := hconc.2 hu₁ hu₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, F] at hmid
  have hexp_mid : Real.exp (1 / 2 * Real.log t₁ + 1 / 2 * Real.log t₂) = Real.sqrt (t₁ * t₂) := by
    rw [show 1 / 2 * Real.log t₁ + 1 / 2 * Real.log t₂ = (Real.log (t₁ * t₂)) / 2 by
      rw [Real.log_mul ht₁.1.ne' ht₂.1.ne']; ring]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ht₁.1 ht₂.1)]; ring_nf
  rw [hexp_mid, Real.exp_log ht₁.1, Real.exp_log ht₂.1] at hmid
  have htsq : Real.sqrt (t₁ * t₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2])⟩
  have hp1 := normGap_pos hk ⟨ht₁.1.le, ht₁.2⟩
  have hp2 := normGap_pos hk ⟨ht₂.1.le, ht₂.2⟩
  have hps := normGap_pos hk htsq
  have hlog : Real.log (normGap k t₁ * normGap k t₂) ≤
      Real.log (normGap k (Real.sqrt (t₁ * t₂)) ^ 2) := by
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow, Nat.cast_ofNat]; linarith
  exact (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hps)).mp hlog

private lemma normGap_sq_le_mul_normGap {k : ℕ} (hk : 2 ≤ k) {M t : ℝ}
    (hM : (k : ℝ) / 2 ≤ M) (ht0 : 0 < t) (hprod : M * t ^ 2 ≤ 1) :
    normGap k t ^ 2 ≤ M * normGap k (M * t ^ 2) := by
  have hk_two : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  set sM := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hMpos
  have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hMpos.le
  have ht_top : t ≤ 1 / sM := by
    rw [le_div_iff₀ hsM_pos]
    have hsq : (t * sM) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, hsM_sq, mul_comm]; linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h1sM_le1 : 1 / sM ≤ 1 := div_le_one_of_le₀ (by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ sM := Real.sqrt_le_sqrt hM1) hsM_pos.le
  let G : ℝ → ℝ := fun x ↦
    2 * Real.log (normGap k x) - Real.log M - Real.log (normGap k (M * x ^ 2))
  let G' : ℝ → ℝ := fun x ↦ (2 / x) * (gapLogSlope k x - gapLogSlope k (M * x ^ 2))
  have hMx_le_of : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / sM → M * x ^ 2 ≤ 1 := by
    intro x hx0 hx2
    have h1 : x * sM ≤ 1 := (le_div_iff₀ hsM_pos).mp hx2
    have h2 : (x * sM) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hx0 hsM_pos.le) h1
    rwa [mul_pow, hsM_sq, mul_comm] at h2
  have hG_cont : ContinuousOn G (Set.Icc 0 (1 / sM)) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans h1sM_le1⟩
    have hMx_mem : M * x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hMx_le_of x hx.1 hx.2⟩
    have hc1 : ContinuousAt (fun y ↦ Real.log (normGap k y)) x :=
      ((continuous_normGap hk).continuousAt).log (normGap_pos hk hx_mem).ne'
    have hc2 : ContinuousAt (fun y ↦ Real.log (normGap k (M * y ^ 2))) x :=
      (((continuous_normGap hk).comp (by fun_prop)).continuousAt).log
        (normGap_pos hk hMx_mem).ne'
    exact (((hc1.const_mul 2).sub continuousAt_const).sub hc2).continuousWithinAt
  have hG_deriv : ∀ x ∈ Set.Ioo 0 (1 / sM), HasDerivAt G (G' x) x := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.le.trans h1sM_le1
    have hMx_pos : 0 < M * x ^ 2 := mul_pos hMpos (sq_pos_of_pos hx.1)
    have hMx_le : M * x ^ 2 ≤ 1 := hMx_le_of x hx.1.le hx.2.le
    have hd1 := (hasDerivAt_log_normGap hk hx.1 hx1).const_mul 2
    have hquad : HasDerivAt (fun y : ℝ ↦ M * y ^ 2) (M * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul M
    have hd2 := (hasDerivAt_log_normGap hk hMx_pos hMx_le).comp x hquad
    refine ((hd1.sub_const (Real.log M)).fun_sub hd2).congr_deriv ?_
    dsimp only [G']; field_simp [hx.1.ne', hMpos.ne']
  have h1M_pos : 0 < 1 / M := one_div_pos.mpr hMpos
  have hG_le_zero : G t ≤ 0 := by
    rcases le_total t (1 / M) with htM | htM
    · have h1M_le : 1 / M ≤ 1 / sM := by
        refine one_div_le_one_div_of_le hsM_pos ?_
        calc sM = sM * 1 := (mul_one _).symm
          _ ≤ sM * sM := mul_le_mul_of_nonneg_left (by
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ sM := Real.sqrt_le_sqrt hM1) hsM_pos.le
          _ = M := by rw [← sq, hsM_sq]
      have hanti : AntitoneOn G (Set.Icc 0 (1 / M)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := G') (convex_Icc 0 (1 / M))
          (hG_cont.mono (Set.Icc_subset_Icc_right h1M_le))
          (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [interior_Icc] at hx
          exact (hG_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 h1M_le⟩).hasDerivWithinAt
        · rw [interior_Icc] at hx
          have hx1 : x ≤ 1 := (hx.2.le.trans h1M_le).trans h1sM_le1
          have hMx_le_x : M * x ^ 2 ≤ x := by
            have hMx : x * M ≤ 1 := (le_div_iff₀ hMpos).mp hx.2.le; nlinarith [hx.1]
          have hMx_pos : 0 < M * x ^ 2 := mul_pos hMpos (sq_pos_of_pos hx.1)
          have hslope := antitoneOn_gapLogSlope hk ⟨hMx_pos, hMx_le_x.trans hx1⟩
            ⟨hx.1, hx1⟩ hMx_le_x
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hx.1.le)
            (sub_nonpos.mpr hslope)
      have hG0 : G 0 ≤ 0 := by
        dsimp only [G]; rw [sq, mul_zero, mul_zero, normGap_zero]
        linarith [Real.log_le_log (by positivity : 0 < (k : ℝ) / 2) hM]
      exact (hanti ⟨le_rfl, h1M_pos.le⟩ ⟨ht0.le, htM⟩ ht0.le).trans hG0
    · have h1M_le : 1 / M ≤ 1 / sM := htM.trans ht_top
      have hmono : MonotoneOn G (Set.Icc (1 / M) (1 / sM)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G') (convex_Icc (1 / M) (1 / sM))
          (hG_cont.mono (Set.Icc_subset_Icc_left h1M_pos.le))
          (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [interior_Icc] at hx
          exact (hG_deriv x ⟨lt_trans h1M_pos hx.1, hx.2⟩).hasDerivWithinAt
        · rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans h1M_pos hx.1
          have hx1 : x ≤ 1 := hx.2.le.trans h1sM_le1
          have hx_le_Mx : x ≤ M * x ^ 2 := by
            have hMx : 1 ≤ x * M := (div_le_iff₀ hMpos).mp hx.1.le; nlinarith
          have hMx_pos : 0 < M * x ^ 2 := mul_pos hMpos (sq_pos_of_pos hx_pos)
          have hMx1 : M * x ^ 2 ≤ 1 := hMx_le_of x hx_pos.le hx.2.le
          have hslope := antitoneOn_gapLogSlope hk ⟨hx_pos, hx1⟩ ⟨hMx_pos, hMx1⟩ hx_le_Mx
          exact mul_nonneg (div_nonneg zero_le_two hx_pos.le) (sub_nonneg.mpr hslope)
      have hGsM : G (1 / sM) ≤ 0 := by
        have hprod1 : M * (1 / sM) ^ 2 = 1 := by
          rw [div_pow, one_pow, hsM_sq, mul_div_cancel₀ _ hMpos.ne']
        have hinv := normGap_le_inv hk (one_div_pos.mpr hsM_pos) h1sM_le1
        rw [one_div_one_div] at hinv
        have hpos_sM := normGap_pos hk ⟨(one_div_pos.mpr hsM_pos).le, h1sM_le1⟩
        have hlog_le : 2 * Real.log (normGap k (1 / sM)) ≤ Real.log M := by
          have hsq := (pow_le_pow_left₀ hpos_sM.le hinv 2).trans_eq hsM_sq
          have hl := Real.log_le_log (sq_pos_of_pos hpos_sM) hsq
          rwa [Real.log_pow, Nat.cast_ofNat] at hl
        dsimp only [G]; rw [hprod1, normGap_one (by omega), Real.log_one, sub_zero]; linarith
      exact (hmono ⟨htM, ht_top⟩ ⟨h1M_le, le_rfl⟩ ht_top).trans hGsM
  have hp1 := normGap_pos hk ⟨ht0.le, ht_top.trans h1sM_le1⟩
  have hp2 := normGap_pos hk ⟨mul_nonneg hMpos.le (sq_nonneg t), hprod⟩
  have hlog : Real.log (normGap k t ^ 2) ≤ Real.log (M * normGap k (M * t ^ 2)) := by
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul hMpos.ne' hp2.ne']
    dsimp only [G] at hG_le_zero; linarith
  exact (Real.log_le_log_iff (sq_pos_of_pos hp1) (mul_pos hMpos hp2)).mp hlog

/-- Multiplicative inequality for the normalized gap `normGap k`. -/
theorem normGap_mul_ineq {k : ℕ} (hk : 2 ≤ k) {M t₁ t₂ : ℝ}
    (hM : (k : ℝ) / 2 ≤ M) (ht₁ : t₁ ∈ Set.Icc 0 1) (ht₂ : t₂ ∈ Set.Icc 0 1)
    (hprod : M * t₁ * t₂ ≤ 1) :
    normGap k t₁ * normGap k t₂ ≤ M * normGap k (M * t₁ * t₂) := by
  by_cases h1 : t₁ = 0
  · subst h1; simp only [mul_zero, zero_mul, normGap_zero]
    have hk2 : 0 ≤ (k : ℝ) / 2 := by positivity
    exact (mul_le_mul_of_nonneg_left (normGap_le_half_card hk ht₂) hk2).trans
      (mul_le_mul_of_nonneg_right hM hk2)
  by_cases h2 : t₂ = 0
  · subst h2; simp only [mul_zero, normGap_zero]
    have hk2 : 0 ≤ (k : ℝ) / 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (normGap_le_half_card hk ht₁) hk2).trans
      (mul_le_mul_of_nonneg_right hM hk2)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h1)
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm h2)
  set t := Real.sqrt (t₁ * t₂)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos ht₁_pos ht₂_pos)
  have ht_sq : t ^ 2 = t₁ * t₂ := Real.sq_sqrt (mul_pos ht₁_pos ht₂_pos).le
  have hprod_t : M * t ^ 2 ≤ 1 := by rw [ht_sq, ← mul_assoc]; exact hprod
  calc
    normGap k t₁ * normGap k t₂ ≤ normGap k t ^ 2 :=
      normGap_mul_le_sq_sqrt hk ⟨ht₁_pos, ht₁.2⟩ ⟨ht₂_pos, ht₂.2⟩
    _ ≤ M * normGap k (M * t ^ 2) := normGap_sq_le_mul_normGap hk hM ht_pos hprod_t
    _ = M * normGap k (M * t₁ * t₂) := by rw [ht_sq, mul_assoc]

/-! ## K-rank inequality and K×K core (Section 5.1, Lemma 5.2 and Theorem 5.3) -/

private lemma kRank_ineq_of_le {k : ℕ} (hk : 4 ≤ k) {p v m ℓ R lam : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) (hvp : v ≤ p)
    (hlam1 : 1 ≤ lam) (hlamn : lam ≤ (k : ℝ) - 1)
    (hm : psi k p ≤ m) (hℓ : psi k v ≤ ℓ) (hR : R = lam * (p - m))
    (hmp : p ≤ 1 - (((k : ℝ) - 1) * m + R)) :
    lam * (k : ℝ) / 2 ≤ (lam + ((k : ℝ) - 1 - lam) * (m / p) * (ℓ / v)) ^ 2 := by
  have hk2 : 2 ≤ k := by omega
  let n := (k : ℝ) - 1
  have hn_sub_nn : 0 ≤ n - lam := sub_nonneg.mpr hlamn
  have hm_nn : 0 ≤ m := (psi_nonneg hk2 ⟨hp.le, hp1⟩).trans hm
  have hℓ_nn : 0 ≤ ℓ := (psi_nonneg hk2 ⟨hv.le, hv1⟩).trans hℓ
  let κ := lam + (n - lam) * (m / p) * (ℓ / v)
  have hκ_ge_lam : lam ≤ κ := by
    dsimp [κ]; linarith [show 0 ≤ (n - lam) * (m / p) * (ℓ / v) by positivity]
  rcases le_or_gt ((k : ℝ) / 2) lam with hlam_big | hlam_lt
  · calc
      lam * (k : ℝ) / 2 = lam * ((k : ℝ) / 2) := by ring
      _ ≤ lam * lam := mul_le_mul_of_nonneg_left hlam_big (by linarith)
      _ = lam ^ 2 := (sq lam).symm
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (by linarith) hκ_ge_lam 2
  have hk_ge4 : (4 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hn_sub_pos : 0 < n - lam := by dsimp [n]; linarith
  have hφp_le_m : psiRatio k p ≤ m / p := by
    rw [psiRatio_of_ne_zero k hp.ne']; exact div_le_div_of_nonneg_right hm hp.le
  have hφp_le_ℓ : psiRatio k p ≤ ℓ / v := by
    calc
      psiRatio k p ≤ psiRatio k v := antitoneOn_psiRatio hk2 ⟨hv.le, hv1⟩ ⟨hp.le, hp1⟩ hvp
      _ = psi k v / v := psiRatio_of_ne_zero k hv.ne'
      _ ≤ ℓ / v := div_le_div_of_nonneg_right hℓ hv.le
  have hφp_nn : 0 ≤ psiRatio k p := psiRatio_nonneg hk2 ⟨hp.le, hp1⟩
  let J := lam + (n - lam) * (psiRatio k p) ^ 2
  have hJ_le_κ : J ≤ κ := by
    dsimp [J, κ]
    have hprod : (psiRatio k p) ^ 2 ≤ (m / p) * (ℓ / v) := by
      rw [sq]; exact mul_le_mul hφp_le_m hφp_le_ℓ hφp_nn (by positivity)
    linarith [mul_le_mul_of_nonneg_left hprod hn_sub_pos.le]
  suffices hJ_ge : Real.sqrt (lam * (k : ℝ) / 2) ≤ J by
    calc
      lam * (k : ℝ) / 2 = (Real.sqrt (lam * (k : ℝ) / 2)) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hJ_ge.trans hJ_le_κ) 2
  by_contra hJ_lt; push Not at hJ_lt
  have hdom_p : (n - lam) * psi k p + (lam + 1) * p ≤ 1 := by
    have h1 : (n - lam) * psi k p ≤ (n - lam) * m := mul_le_mul_of_nonneg_left hm hn_sub_pos.le
    dsimp [n] at h1 ⊢; linarith [hR, hmp]
  let domFn : ℝ → ℝ := fun x ↦ (n - lam) * psi k x + (lam + 1) * x
  have hdom_cont : ContinuousOn domFn (Set.Icc p 1) :=
    ((continuous_const.mul (continuous_psi k)).add
      (continuous_const.mul continuous_id)).continuousOn
  have hdom_one : 1 ≤ domFn 1 := by dsimp [domFn]; rw [psi_one (by omega)]; linarith
  obtain ⟨ps, hps_mem, hps_eq⟩ := intermediate_value_Icc hp1 hdom_cont ⟨hdom_p, hdom_one⟩
  have hps_pos : 0 < ps := lt_of_lt_of_le hp hps_mem.1
  have hps_lt1 : ps < 1 := by
    refine lt_of_le_of_ne hps_mem.2 fun h1 ↦ ?_
    rw [h1] at hps_eq; dsimp [domFn] at hps_eq; rw [psi_one (by omega)] at hps_eq; linarith
  let φ := psiRatio k ps
  have hφ_nn : 0 ≤ φ := psiRatio_nonneg hk2 ⟨hps_pos.le, hps_mem.2⟩
  have hφ_le : φ ≤ psiRatio k p :=
    antitoneOn_psiRatio hk2 ⟨hp.le, hp1⟩ ⟨hps_pos.le, hps_mem.2⟩ hps_mem.1
  have hJs_lt : lam + (n - lam) * φ ^ 2 < Real.sqrt (lam * (k : ℝ) / 2) := by
    have hsq : φ ^ 2 ≤ (psiRatio k p) ^ 2 := pow_le_pow_left₀ hφ_nn hφ_le 2
    dsimp [J] at hJ_lt; linarith [mul_le_mul_of_nonneg_left hsq hn_sub_pos.le]
  let φ₀ := Real.sqrt ((Real.sqrt (lam * (k : ℝ) / 2) - lam) / (n - lam))
  let ξ₀ := lam + 1 + (n - lam) * φ₀
  have hnum_nn : 0 ≤ Real.sqrt (lam * (k : ℝ) / 2) - lam := by
    linarith [show 0 ≤ (n - lam) * φ ^ 2 by positivity]
  have hφ_sq_lt : φ ^ 2 < φ₀ ^ 2 := by
    dsimp [φ₀]; rw [Real.sq_sqrt (div_nonneg hnum_nn hn_sub_pos.le), lt_div_iff₀ hn_sub_pos]
    linarith
  have hφ_lt_φ₀ : φ < φ₀ := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2]
  let ξ := 1 / ps
  have hξ_gt1 : 1 < ξ := (one_lt_div hps_pos).mpr hps_lt1
  have hφ_eq : φ = psi k ps / ps := psiRatio_of_ne_zero k hps_pos.ne'
  have hξ_id1 : ξ = lam + 1 + (n - lam) * φ := by
    dsimp [ξ]; rw [hφ_eq]; field_simp [hps_pos.ne']; dsimp [domFn] at hps_eq; linarith
  have hξ_id2 : lam * (1 - φ) = ξ * (1 - 1 / ξ) ^ k := by
    have hpow := one_sub_sub_mul_psi hk2 ps
    have h1_sub : 1 - 1 / ξ = 1 - ps := by dsimp [ξ]; rw [one_div_one_div]
    rw [h1_sub, ← hpow]
    have hmul : ξ * (1 - ps - n * psi k ps) = ξ - 1 - n * φ := by
      dsimp [ξ, n]; rw [hφ_eq]; field_simp [hps_pos.ne']
    rw [hmul, hξ_id1]; ring
  have hξ_lt_ξ₀ : ξ < ξ₀ := by rw [hξ_id1]; dsimp [ξ₀]; nlinarith
  have hmono_ξ : ξ * (1 - 1 / ξ) ^ k ≤ ξ₀ * (1 - 1 / ξ₀) ^ k := by
    have hξ_pos : 0 < ξ := by linarith
    have h1_nn : 0 ≤ 1 - 1 / ξ := by linarith [div_le_one_of_le₀ hξ_gt1.le hξ_pos.le]
    have h1_le : 1 - 1 / ξ ≤ 1 - 1 / ξ₀ := by linarith [one_div_le_one_div_of_le hξ_pos hξ_lt_ξ₀.le]
    exact mul_le_mul hξ_lt_ξ₀.le (pow_le_pow_left₀ h1_nn h1_le k)
      (pow_nonneg h1_nn k) (by linarith)
  have hend := kRank_endpoint_lt hk hlam1 hlam_lt
  dsimp only at hend
  linarith [mul_lt_mul_of_pos_left (by linarith : 1 - φ₀ < 1 - φ) (by linarith : 0 < lam)]

/-- K-rank inequality for diagonalized effective rank `lam ∈ [1, k - 1]`. -/
theorem kRank_ineq {k : ℕ} (hk : 4 ≤ k) {p v m ℓ R S lam : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1)
    (hlam1 : 1 ≤ lam) (hlamn : lam ≤ (k : ℝ) - 1)
    (hm : psi k p ≤ m) (hℓ : psi k v ≤ ℓ)
    (hR : R = lam * (p - m)) (hS : S = lam * (v - ℓ))
    (hmp : p ≤ 1 - (((k : ℝ) - 1) * m + R))
    (hmv : v ≤ 1 - (((k : ℝ) - 1) * ℓ + S)) :
    lam * (k : ℝ) / 2 ≤ (lam + ((k : ℝ) - 1 - lam) * (m / p) * (ℓ / v)) ^ 2 := by
  rcases le_total v p with hvp | hpv
  · exact kRank_ineq_of_le hk hp hp1 hv hv1 hvp hlam1 hlamn hm hℓ hR hmp
  · convert kRank_ineq_of_le hk hv hv1 hp hp1 hpv hlam1 hlamn hℓ hm hS hmv using 2; ring

private lemma kkCore_diagonal_step {k : ℕ} (hk : 4 ≤ k)
    {p v m ℓ lam Θ : ℝ} (hp_pos : 0 < p) (hp1 : p ≤ 1) (hv_pos : 0 < v) (hv1 : v ≤ 1)
    (hm0 : 0 ≤ m) (hℓ0 : 0 ≤ ℓ) (hℓ_lt : ℓ < v)
    (hlam1 : 1 ≤ lam) (hlamn : lam ≤ (k : ℝ) - 1)
    (hx_floor : psi k p ≤ m) (hy_floor : psi k v ≤ ℓ)
    (hmp' : p ≤ 1 - (((k : ℝ) - 1) * m + lam * (p - m)))
    (hmv' : v ≤ 1 - (((k : ℝ) - 1) * ℓ + lam * (v - ℓ)))
    (hΘ_ge : (((k : ℝ) - 1) * m * ℓ + m * (lam * (v - ℓ)) + ℓ * (lam * (p - m))) +
      lam * (p - m) * (v - ℓ) ≤ Θ)
    (hΘ1 : Θ ≤ 1) :
    lam * (p - m) * (v - ℓ) ≤ delta k Θ := by
  have hk2 : 2 ≤ k := by omega
  have hlam_pos : 0 < lam := by linarith
  have hrank := kRank_ineq hk hp_pos hp1 hv_pos hv1 hlam1 hlamn hx_floor hy_floor
    rfl rfl hmp' hmv'
  let a₀ := m / p
  let b₀ := ℓ / v
  let κ := lam + ((k : ℝ) - 1 - lam) * a₀ * b₀
  have ha₀_nn : 0 ≤ a₀ := div_nonneg hm0 hp_pos.le
  have hb₀_nn : 0 ≤ b₀ := div_nonneg hℓ0 hv_pos.le
  have hκ_ge_lam : lam ≤ κ := by
    have hn_nn : 0 ≤ (k : ℝ) - 1 - lam := sub_nonneg.mpr hlamn
    dsimp [κ]; linarith [show 0 ≤ ((k : ℝ) - 1 - lam) * a₀ * b₀ by positivity]
  have hκ_pos : 0 < κ := by linarith
  let Θ' := (((k : ℝ) - 1) * m * ℓ + m * (lam * (v - ℓ)) + ℓ * (lam * (p - m))) +
    lam * (p - m) * (v - ℓ)
  have hΘ'_eq : Θ' = p * v * κ := by
    dsimp only [Θ', κ, a₀, b₀]; field_simp [hp_pos.ne', hv_pos.ne']; ring
  have hΘ'_pos : 0 < Θ' := by rw [hΘ'_eq]; positivity
  have hΘ'1 : Θ' ≤ 1 := hΘ_ge.trans hΘ1
  have hfloor_p : (1 - a₀) / p ≤ normGap k p := by
    rw [normGap_of_ne_zero k hp_pos.ne', delta_eq]
    have heq : (1 - a₀) / p = (p - m) / p ^ 2 := by dsimp [a₀]; field_simp [hp_pos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg p)
  have hfloor_v : (1 - b₀) / v ≤ normGap k v := by
    rw [normGap_of_ne_zero k hv_pos.ne', delta_eq]
    have heq : (1 - b₀) / v = (v - ℓ) / v ^ 2 := by dsimp [b₀]; field_simp [hv_pos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg v)
  let M := κ ^ 2 / lam
  have hM_ge : (k : ℝ) / 2 ≤ M := by
    dsimp only [M, κ, a₀, b₀]; rw [le_div_iff₀ hlam_pos]; linarith
  let t₂ := v * lam / κ
  have ht₂_nn : 0 ≤ t₂ := by dsimp [t₂]; positivity
  have ht₂_le_v : t₂ ≤ v := by dsimp [t₂]; rw [div_le_iff₀ hκ_pos]; nlinarith
  have hMt_eq : M * p * t₂ = Θ' := by
    dsimp only [M, t₂]; rw [hΘ'_eq]; field_simp [hlam_pos.ne', hκ_pos.ne']
  have hmul := normGap_mul_ineq hk2 hM_ge ⟨hp_pos.le, hp1⟩ ⟨ht₂_nn, ht₂_le_v.trans hv1⟩
    (hMt_eq.trans_le hΘ'1)
  rw [hMt_eq] at hmul
  have hanti_v : normGap k v ≤ normGap k t₂ :=
    antitoneOn_normGap hk2 ⟨ht₂_nn, ht₂_le_v.trans hv1⟩ ⟨hv_pos.le, hv1⟩ ht₂_le_v
  have h1b_nn : 0 ≤ (1 - b₀) / v := by
    have : 0 < 1 - b₀ := by dsimp [b₀]; rw [sub_pos, div_lt_one hv_pos]; exact hℓ_lt
    positivity
  have hprod_le : ((1 - a₀) / p) * ((1 - b₀) / v) ≤ M * normGap k Θ' := by
    calc
      ((1 - a₀) / p) * ((1 - b₀) / v) ≤ normGap k p * normGap k v :=
        mul_le_mul hfloor_p hfloor_v h1b_nn (normGap_pos hk2 ⟨hp_pos.le, hp1⟩).le
      _ ≤ normGap k p * normGap k t₂ :=
        mul_le_mul_of_nonneg_left hanti_v (normGap_pos hk2 ⟨hp_pos.le, hp1⟩).le
      _ ≤ M * normGap k Θ' := hmul
  rw [normGap_of_ne_zero k hΘ'_pos.ne'] at hprod_le
  have hE_le_delta' : lam * (p - m) * (v - ℓ) ≤ delta k Θ' := by
    have hmul_pos : 0 < lam * p ^ 2 * v ^ 2 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hprod_le hmul_pos.le
    have hlhs : lam * p ^ 2 * v ^ 2 * (((1 - a₀) / p) * ((1 - b₀) / v)) =
        lam * (p - m) * (v - ℓ) := by dsimp only [a₀, b₀]; field_simp [hp_pos.ne', hv_pos.ne']
    have hrhs : lam * p ^ 2 * v ^ 2 * (M * (delta k Θ' / Θ' ^ 2)) = delta k Θ' := by
      dsimp only [M]
      have hΘ'_sq : Θ' ^ 2 = p ^ 2 * v ^ 2 * κ ^ 2 := by rw [hΘ'_eq]; ring
      rw [hΘ'_sq]; field_simp [hlam_pos.ne', hp_pos.ne', hv_pos.ne', hκ_pos.ne']
    rwa [hlhs, hrhs] at hscaled
  exact hE_le_delta'.trans (monotoneOn_delta hk2 ⟨hΘ'_pos.le, hΘ'1⟩
    ⟨hΘ'_pos.le.trans hΘ_ge, hΘ1⟩ hΘ_ge)

private lemma block_top_le_capRoot {k : ℕ} (hk : 4 ≤ k) {x : Fin (k - 1) → ℝ}
    (hx_anti : Antitone x) (hx_nn : ∀ i, 0 ≤ x i)
    (hx_floor : psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩)
    (hx_top : x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i) :
    x ⟨0, by omega⟩ ≤ capRoot k := by
  have hk2 : 2 ≤ k := by omega
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let iₙ : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hsum_ge_p : x i₀ ≤ ∑ i, x i :=
    Finset.single_le_sum (fun i _ ↦ hx_nn i) (Finset.mem_univ i₀)
  rw [le_capRoot_iff hk2 ⟨hx_nn i₀, by linarith⟩, capFunc_eq]
  have hsplit : ∑ i, x i = x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
  have hlow : ∀ i ∈ Finset.univ.erase i₀, psi k (x i₀) ≤ x i := fun i _ ↦
    hx_floor.trans (hx_anti (show i.1 ≤ k - 2 by omega))
  have hcard : (Finset.univ.erase i₀).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2, Nat.cast_ofNat]
  have htail : ((k : ℝ) - 2) * psi k (x i₀) ≤ ∑ i ∈ Finset.univ.erase i₀, x i := by
    calc
      ((k : ℝ) - 2) * psi k (x i₀) =
          ((Finset.univ.erase i₀).card : ℝ) * psi k (x i₀) := by rw [hcard, hcast]
      _ = ∑ _ ∈ Finset.univ.erase i₀, psi k (x i₀) := by simp
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, x i := Finset.sum_le_sum hlow
  linarith

/-- Scalar K×K core theorem on sorted nonnegative `(k - 1)`-blocks satisfying the K-type floor
and top-zero inequalities. -/
theorem kkCore_blocks {k : ℕ} (hk : 4 ≤ k) {x y : Fin (k - 1) → ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ i, 0 ≤ y i)
    (hx_floor : psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩)
    (hy_floor : psi k (y ⟨0, by omega⟩) ≤ y ⟨k - 2, by omega⟩)
    (hx_top : x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i)
    (hy_top : y ⟨0, by omega⟩ ≤ 1 - ∑ i, y i) :
    psi k (∑ i, x i * y i) ≤ ∑ i, x i * y i.rev ∧ ∑ i, x i * y i ≤ capRoot k := by
  have hk2 : 2 ≤ k := by omega
  have hk_ge4 : (4 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  let n := (k : ℝ) - 1
  have hn0 : 0 ≤ n := by dsimp [n]; linarith
  have hcast_n : ((k - 1 : ℕ) : ℝ) = n := by dsimp [n]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let iₙ : Fin (k - 1) := ⟨k - 2, by omega⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = x i₀ := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = x iₙ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = y i₀ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ, ℓ = y iₙ := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = ∑ i, (x i - m) := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S, S = ∑ i, (y i - ℓ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm_def ▸ hx_nn iₙ
  have hℓ0 : 0 ≤ ℓ := hℓ_def ▸ hy_nn iₙ
  have hx_bounds : ∀ i, m ≤ x i ∧ x i ≤ p := fun i ↦
    ⟨hm_def ▸ hx_anti (show i.1 ≤ k - 2 by omega), hp_def ▸ hx_anti (Nat.zero_le i.1)⟩
  have hy_bounds : ∀ i, ℓ ≤ y i ∧ y i ≤ v := fun i ↦
    ⟨hℓ_def ▸ hy_anti (show i.1 ≤ k - 2 by omega), hv_def ▸ hy_anti (Nat.zero_le i.1)⟩
  have hU0 : 0 ≤ p - m := by linarith [(hx_bounds i₀).1, hp_def]
  have hV0 : 0 ≤ v - ℓ := by linarith [(hy_bounds i₀).1, hv_def]
  have hx_hat_nn : ∀ i, 0 ≤ x i - m := fun i ↦ sub_nonneg.mpr (hx_bounds i).1
  have hy_hat_nn : ∀ i, 0 ≤ y i - ℓ := fun i ↦ sub_nonneg.mpr (hy_bounds i).1
  have hx_hat_le : ∀ i, x i - m ≤ p - m := fun i ↦ sub_le_sub_right (hx_bounds i).2 m
  have hy_hat_le : ∀ i, y i - ℓ ≤ v - ℓ := fun i ↦ sub_le_sub_right (hy_bounds i).2 ℓ
  have hR0 : 0 ≤ R := hR_def ▸ Finset.sum_nonneg fun i _ ↦ hx_hat_nn i
  have hS0 : 0 ≤ S := hS_def ▸ Finset.sum_nonneg fun i _ ↦ hy_hat_nn i
  have hsum_x : ∑ i, x i = n * m + R := by
    rw [hR_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcast_n]; ring
  have hsum_y : ∑ i, y i = n * ℓ + S := by
    rw [hS_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcast_n]; ring
  obtain ⟨c, hc_def⟩ : ∃ c, c = n * m * ℓ + m * S + ℓ * R := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = min (R * (v - ℓ)) (S * (p - m)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc_def]; positivity
  have hE0 : 0 ≤ E := by rw [hE_def]; exact le_min (mul_nonneg hR0 hV0) (mul_nonneg hS0 hU0)
  have hc_le_A : c ≤ ∑ i, x i * y i.rev := by
    have hrev_S : ∑ i : Fin (k - 1), (y i.rev - ℓ) = S := by
      rw [hS_def]; exact Equiv.Perm.sum_comp Fin.revPerm Finset.univ (fun i ↦ y i - ℓ) (by simp)
    have hexp : ∑ i, x i * y i.rev = c + ∑ i, (x i - m) * (y i.rev - ℓ) := by
      have h1 : ∀ i, x i * y i.rev =
          m * ℓ + m * (y i.rev - ℓ) + ℓ * (x i - m) + (x i - m) * (y i.rev - ℓ) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n, hrev_S, ← hR_def, hc_def]; ring
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hx_hat_nn i) (hy_hat_nn i.rev)]
  have hC_nn : 0 ≤ ∑ i, x i * y i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx_nn i) (hy_nn i)
  have hC_le_Θ : ∑ i, x i * y i ≤ c + E := by
    have hexp : ∑ i, x i * y i = c + ∑ i, (x i - m) * (y i - ℓ) := by
      have h1 : ∀ i, x i * y i =
          m * ℓ + m * (y i - ℓ) + ℓ * (x i - m) + (x i - m) * (y i - ℓ) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n, ← hR_def, ← hS_def, hc_def]; ring
    have hb1 : ∑ i, (x i - m) * (y i - ℓ) ≤ R * (v - ℓ) := by
      simpa [← Finset.sum_mul, ← hR_def] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left (hy_hat_le i) (hx_hat_nn i)
    have hb2 : ∑ i, (x i - m) * (y i - ℓ) ≤ S * (p - m) := by
      simpa [← Finset.mul_sum, ← hS_def, mul_comm] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_right (hx_hat_le i) (hy_hat_nn i)
    linarith [le_min hb1 hb2, hE_def]
  have hp_cap : p ≤ capRoot k := hp_def ▸ block_top_le_capRoot hk hx_anti hx_nn hx_floor hx_top
  have hv_cap : v ≤ capRoot k := hv_def ▸ block_top_le_capRoot hk hy_anti hy_nn hy_floor hy_top
  have hΘ_le_p : c + E ≤ p := by
    have hE_le : E ≤ S * (p - m) := hE_def ▸ min_le_right _ _
    have hx_le_np : n * m + R ≤ n * p := by
      rw [← hsum_x]
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hx_bounds i).2
    have hy_le_1 : n * ℓ + S ≤ 1 := by
      have hv0 : 0 ≤ v := hv_def ▸ hy_nn i₀
      have := hy_top; rw [← hv_def] at this; linarith [hsum_y]
    have hp0 : 0 ≤ p := hp_def ▸ hx_nn i₀
    calc
      c + E ≤ n * m * ℓ + m * S + ℓ * R + S * (p - m) := by rw [hc_def]; linarith
      _ = ℓ * (n * m + R) + p * S := by ring
      _ ≤ ℓ * (n * p) + p * S := by nlinarith
      _ = p * (n * ℓ + S) := by ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left hy_le_1 hp0
      _ = p := mul_one p
  have hΘ_cap : c + E ≤ capRoot k := hΘ_le_p.trans hp_cap
  have hC_cap : ∑ i, x i * y i ≤ capRoot k := hC_le_Θ.trans hΘ_cap
  refine ⟨?_, hC_cap⟩
  suffices hpsi_Θ : psi k (c + E) ≤ c by
    exact (monotoneOn_psi_capRoot hk ⟨hC_nn, hC_cap⟩ ⟨add_nonneg hc0 hE0, hΘ_cap⟩ hC_le_Θ).trans
      (hpsi_Θ.trans hc_le_A)
  have hΘ1 : c + E ≤ 1 := hΘ_cap.trans (capRoot_le_one k)
  by_cases hUV : p - m = 0 ∨ v - ℓ = 0
  · have hE_zero : E = 0 := by
      rw [hE_def]; rcases hUV with hU | hV
      · exact le_antisymm ((min_le_right _ _).trans (by rw [hU, mul_zero]))
          (le_min (mul_nonneg hR0 hV0) (mul_nonneg hS0 hU0))
      · exact le_antisymm ((min_le_left _ _).trans (by rw [hV, mul_zero]))
          (le_min (mul_nonneg hR0 hV0) (mul_nonneg hS0 hU0))
    rw [hE_zero, add_zero]
    exact psi_le_self hk2 ⟨hc0, by rw [hE_zero, add_zero] at hΘ1; exact hΘ1⟩
  push Not at hUV
  have hU_pos : 0 < p - m := lt_of_le_of_ne hU0 hUV.1.symm
  have hV_pos : 0 < v - ℓ := lt_of_le_of_ne hV0 hUV.2.symm
  have hp_pos : 0 < p := by linarith
  have hv_pos : 0 < v := by linarith
  have hp1 : p ≤ 1 := hp_cap.trans (capRoot_le_one k)
  have hv1 : v ≤ 1 := hv_cap.trans (capRoot_le_one k)
  have hU_le_R : p - m ≤ R := by
    rw [hR_def, hp_def]; exact Finset.single_le_sum (fun i _ ↦ hx_hat_nn i) (Finset.mem_univ i₀)
  have hR_le_nU : R ≤ n * (p - m) := by
    rw [hR_def]
    calc ∑ i, (x i - m) ≤ ∑ _ : Fin (k - 1), (p - m) := Finset.sum_le_sum fun i _ ↦ hx_hat_le i
      _ = n * (p - m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n]
  have hV_le_S : v - ℓ ≤ S := by
    rw [hS_def, hv_def]; exact Finset.single_le_sum (fun i _ ↦ hy_hat_nn i) (Finset.mem_univ i₀)
  obtain ⟨lam, hlam_def⟩ : ∃ lam, lam = min (R / (p - m)) (S / (v - ℓ)) := ⟨_, rfl⟩
  have hlam1 : 1 ≤ lam :=
    hlam_def ▸ le_min ((one_le_div hU_pos).mpr hU_le_R) ((one_le_div hV_pos).mpr hV_le_S)
  have hlamn : lam ≤ n := hlam_def ▸ (min_le_left _ _).trans ((div_le_iff₀ hU_pos).mpr hR_le_nU)
  have hE_eq : E = lam * (p - m) * (v - ℓ) := by
    have hRV : R * (v - ℓ) = (R / (p - m)) * ((p - m) * (v - ℓ)) := by field_simp [hU_pos.ne']
    have hSU : S * (p - m) = (S / (v - ℓ)) * ((p - m) * (v - ℓ)) := by field_simp [hV_pos.ne']
    rw [hE_def, hlam_def, hRV, hSU, ← min_mul_of_nonneg _ _ (mul_pos hU_pos hV_pos).le, mul_assoc]
  have hR'_le : lam * (p - m) ≤ R := (le_div_iff₀ hU_pos).mp (hlam_def ▸ min_le_left _ _)
  have hS'_le : lam * (v - ℓ) ≤ S := (le_div_iff₀ hV_pos).mp (hlam_def ▸ min_le_right _ _)
  have hx_fl : psi k p ≤ m := by rw [hp_def, hm_def]; exact hx_floor
  have hy_fl : psi k v ≤ ℓ := by rw [hv_def, hℓ_def]; exact hy_floor
  have hmp' : p ≤ 1 - (n * m + lam * (p - m)) := by
    have ht := hx_top; rw [← hp_def, hsum_x] at ht; linarith
  have hmv' : v ≤ 1 - (n * ℓ + lam * (v - ℓ)) := by
    have ht := hy_top; rw [← hv_def, hsum_y] at ht; linarith
  have hΘ_ge : (n * m * ℓ + m * (lam * (v - ℓ)) + ℓ * (lam * (p - m))) +
      lam * (p - m) * (v - ℓ) ≤ c + E := by rw [hc_def, hE_eq]; nlinarith
  have hstep := kkCore_diagonal_step hk hp_pos hp1 hv_pos hv1 hm0 hℓ0
    (by linarith) hlam1 hlamn hx_fl hy_fl hmp' hmv' hΘ_ge hΘ1
  rw [delta_eq, ← hE_eq] at hstep; linarith

end Papers.arxiv_2608_00081

end
