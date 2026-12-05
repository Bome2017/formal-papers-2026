module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.Prelims

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shared Analytic Series and Partition-Slice Helpers

Shared complex power-series uniqueness, double-sum interchange, $q$-Pochhammer shift estimates
(including `qPochhammerInf_neg_ne_zero`, `qPochhammer_ne_zero_of_norm_lt_one`, and
`pow_mul_qPochhammerInf_neg_shift`), and mandatory-parts partition-slice bijections for
`arXiv:2603.13915v1`, shared by `GenFunOdd` and `MeexFourEven`.
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915


/-- Uniqueness of complex power-series coefficients on an open disk around `0`: if two convergent
power series have the same sum for every `‖q‖ < r` (`r > 0`), then their coefficients agree. -/
theorem powerSeries_coeff_eq_of_hasSum_eq {f g : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ q : ℂ, ‖q‖ < r → ∃ s, HasSum (fun n ↦ f n * q ^ n) s ∧
      HasSum (fun n ↦ g n * q ^ n) s) : f = g := by
  let d : ℕ → ℂ := fun n ↦ f n - g n
  have hd_hasSum : ∀ q : ℂ, ‖q‖ < r → HasSum (fun n ↦ d n * q ^ n) 0 := fun q hq ↦ by
    obtain ⟨s, hf, hg⟩ := hfg q hq; simpa only [d, sub_mul, sub_self] using hf.sub hg
  suffices hzero : ∀ n : ℕ, d n = 0 by ext n; exact sub_eq_zero.mp (hzero n)
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    have hshift : ∀ q : ℂ, ‖q‖ < r → q ≠ 0 → HasSum (fun k : ℕ ↦ d (k + n) * q ^ k) 0 := by
      intro q hq hq0
      have hpre : ∑ i ∈ Finset.range n, d i * q ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      have h1 : HasSum (fun k : ℕ ↦ d (k + n) * q ^ (k + n)) 0 := by
        have := (hasSum_nat_add_iff' n (f := fun m ↦ d m * q ^ m) (g := 0)).mpr (hd_hasSum q hq)
        rwa [hpre, sub_zero] at this
      have h2 := (h1.mul_right (q ^ n)⁻¹).congr_fun fun k ↦ by
        rw [pow_add, ← mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq0), mul_one]
      rwa [zero_mul] at h2
    let q₀ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hq₀_norm : ‖q₀‖ = r / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto _
      (hshift q₀ (by rw [hq₀_norm]; linarith) fun h0 ↦ by
        rw [h0, norm_zero] at hq₀_norm; linarith).summable.tendsto_atTop_zero)
    let M : ℝ := max (‖d n‖ + C) 1
    have hbound₀ : ∀ k : ℕ, ‖d (k + n) * q₀ ^ k‖ ≤ M := fun k ↦ by
      have hk := hC 0 k; rw [zero_add, pow_zero, mul_one, dist_comm, dist_eq_norm] at hk
      have := norm_sub_norm_le (d (k + n) * q₀ ^ k) (d n)
      exact (show ‖d (k + n) * q₀ ^ k‖ ≤ ‖d n‖ + C by linarith).trans (le_max_left _ _)
    let qseq : ℕ → ℂ := fun m ↦ ((r / (4 * (m + 1 : ℝ)) : ℝ) : ℂ)
    have hqseq_norm : ∀ m : ℕ, ‖qseq m‖ = r / (4 * (m + 1 : ℝ)) := fun m ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hqseq_le : ∀ m : ℕ, ‖qseq m‖ ≤ r / 4 := fun m ↦ by
      rw [hqseq_norm m]; exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    have hqseq_tendsto : Tendsto qseq atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop
        ((Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num)))).congr fun _ ↦ rfl
    have htend : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, d (k + n) * (qseq m) ^ k) atTop
        (𝓝 (∑' k : ℕ, if k = 0 then d n else 0)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left M)
        (fun k ↦ ?_) (Eventually.of_forall fun m k ↦ ?_)
      · rcases k with _ | k
        · simp
        · simpa [zero_pow (Nat.succ_ne_zero k)] using
            (hqseq_tendsto.pow (k + 1)).const_mul (d (k + 1 + n))
      · have hratio : ‖qseq m‖ / ‖q₀‖ ≤ 1 / 2 := by
          rw [hq₀_norm, div_le_iff₀ (by positivity : (0 : ℝ) < r / 2)]; have := hqseq_le m; linarith
        have hq₀_pos : 0 < ‖q₀‖ := by rw [hq₀_norm]; positivity
        rw [show ‖d (k + n) * (qseq m) ^ k‖ = ‖d (k + n) * q₀ ^ k‖ * (‖qseq m‖ / ‖q₀‖) ^ k by
          rw [norm_mul, norm_pow, norm_mul, norm_pow, div_pow, mul_assoc,
            mul_div_cancel₀ _ (pow_ne_zero k hq₀_pos.ne')]]
        exact mul_le_mul (hbound₀ k) (pow_le_pow_left₀ (by positivity) hratio k)
          (by positivity) (by positivity)
    have hconst : ∀ m : ℕ, (∑' k : ℕ, d (k + n) * (qseq m) ^ k) = 0 := fun m ↦
      (hshift (qseq m) ((hqseq_le m).trans_lt (by linarith)) fun h0 ↦ by
        have := hqseq_norm m; rw [h0, norm_zero] at this
        exact absurd this (ne_of_lt (by positivity))).tsum_eq
    have heq0 := tendsto_nhds_unique htend
      (by simp_rw [hconst]; exact tendsto_const_nhds :
        Tendsto (fun m : ℕ ↦ ∑' k : ℕ, d (k + n) * (qseq m) ^ k) atTop (𝓝 0))
    rwa [tsum_ite_eq] at heq0

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma norm_pow4_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

lemma norm_mul_pow_lt_one {w q : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) {a : ℕ} (ha : 0 < a) :
    ‖w * q ^ a‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact ((mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (one_mul _)).trans_lt
    (pow_lt_one₀ (norm_nonneg q) hq ha.ne')

lemma qPochhammerInf_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) (by simpa using hq)

lemma hasSum_finset_range_of_eq_zero {f : ℕ → ℂ} {N : ℕ}
    (hf : ∀ k ∉ Finset.range N, f k = 0) : HasSum f (∑ k ∈ Finset.range N, f k) :=
  hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hf

lemma hasSum_ite_le_range {c₀ : ℕ → ℕ → ℂ} {M : ℕ → ℕ} {n : ℕ}
    (hM : ∀ k : ℕ, k ≤ M k) : HasSum (fun k : ℕ ↦ if M k ≤ n then c₀ k (n - M k) else 0)
      (∑ k ∈ Finset.range (n + 1), if M k ≤ n then c₀ k (n - M k) else 0) :=
  hasSum_finset_range_of_eq_zero fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; have := hM k; simp [show ¬ (M k ≤ n) by omega]

lemma hasSum_of_eq_range_sum {c₀ : ℕ → ℕ → ℂ} {M : ℕ → ℕ} {H : ℕ → ℂ}
    (hM : ∀ k : ℕ, k ≤ M k)
    (heq : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), if M k ≤ n then c₀ k (n - M k) else 0) = H n) :
    ∀ n : ℕ, HasSum (fun k : ℕ ↦ if M k ≤ n then c₀ k (n - M k) else 0) (H n) := fun n ↦
  heq n ▸ hasSum_ite_le_range hM

lemma hasSum_shift_ite_le {f : ℕ → ℂ} {q S : ℂ} (k : ℕ)
    (hf : HasSum (fun m : ℕ ↦ f m * q ^ m) S) :
    HasSum (fun m : ℕ ↦ (if k ≤ m then f (m - k) else 0) * q ^ m) (q ^ k * S) := by
  have hsh : HasSum (fun m : ℕ ↦ (if k ≤ m + k then f (m + k - k) else 0) * q ^ (m + k))
      (q ^ k * S) := ((hf.mul_left (q ^ k)).congr_fun fun m ↦ by
        simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, pow_add]; ring)
  have hpre : ∑ i ∈ Finset.range k, (if k ≤ i then f (i - k) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  have hb := (hasSum_nat_add_iff k
    (f := fun m : ℕ ↦ (if k ≤ m then f (m - k) else 0) * q ^ m)).mp hsh
  rwa [hpre, add_zero] at hb

lemma one_add_tsum_mul_pow_eq_inv {z : ℂ} (hz : ‖z‖ < 1) :
    1 + ∑' c : ℕ, z * z ^ c = (1 - z)⁻¹ := by
  have hgeom := (summable_geometric_of_norm_lt_one hz).tsum_eq_zero_add
  rw [pow_zero] at hgeom
  rw [← tsum_congr (fun c ↦ pow_succ' z c), ← hgeom, tsum_geometric_of_norm_lt_one hz]

lemma mul_pow_ne_one_of_norm_lt_one {c Q : ℂ} (hc : ‖c‖ < 1) (hQ : ‖Q‖ < 1) (j : ℕ) :
    c * Q ^ j ≠ 1 := fun heq ↦ by
  have hn : ‖c‖ * ‖Q‖ ^ j = 1 := by
    simpa only [norm_one, norm_mul, norm_pow] using congrArg norm heq
  have hlt : ‖c‖ * ‖Q‖ ^ j < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _)).trans_lt
      (by linarith)
  linarith

lemma qPochhammer_ne_zero_of_norm_lt_one {a Q : ℂ} (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer a Q m ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_pow_ne_one_of_norm_lt_one ha hQ k

lemma multipliable_inv_one_sub_mul_pow {c Q : ℂ} (hQ : ‖Q‖ < 1)
    (hc : ∀ j : ℕ, c * Q ^ j ≠ 1) : Multipliable fun j : ℕ ↦ (1 - c * Q ^ j)⁻¹ := by
  have hlim : Tendsto (fun j : ℕ ↦ 1 - c * Q ^ j) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).const_mul c)
  have hnorm : Summable fun j : ℕ ↦ ‖(1 - c * Q ^ j)⁻¹ - 1‖ := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (2 * ‖c‖)) ?_
    filter_upwards
      [hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    rw [dist_eq_norm] at hj
    have hge : (1 : ℝ) / 2 ≤ ‖1 - c * Q ^ j‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (1 - c * Q ^ j); rw [norm_one, sub_sub_cancel] at htri
      have htri' : ‖(1 - c * Q ^ j) - 1‖ = ‖c * Q ^ j‖ := by simp
      rw [htri'] at hj; linarith
    have heq_j : (1 - c * Q ^ j)⁻¹ - 1 = (c * Q ^ j) / (1 - c * Q ^ j) := by
      field_simp [sub_ne_zero.mpr (hc j).symm]; ring
    rw [norm_norm, heq_j, norm_div, norm_mul, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ‖c‖ * ‖Q‖ ^ j)
      (by norm_num : (0 : ℝ) < 1 / 2) hge).trans_eq (by ring)
  rw [show (fun j : ℕ ↦ (1 - c * Q ^ j)⁻¹) = fun j : ℕ ↦ 1 + ((1 - c * Q ^ j)⁻¹ - 1) by ext j; ring]
  exact multipliable_one_add_of_summable hnorm

lemma hasSum_swap_of_summable_norm {F : ℕ → ℕ → ℂ} {G H : ℕ → ℂ} {S : ℂ}
    (hnorm_row : ∀ k, Summable fun n ↦ ‖F k n‖) (hnorm_tot : Summable fun k ↦ ∑' n, ‖F k n‖)
    (hrow : ∀ k, HasSum (fun n ↦ F k n) (G k)) (hcol : ∀ n, HasSum (fun k ↦ F k n) (H n))
    (hG : HasSum G S) : HasSum H S := by
  have hprod : Summable fun p : ℕ × ℕ ↦ F p.1 p.2 :=
    ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖)
      fun _ ↦ norm_nonneg _).mpr ⟨hnorm_row, hnorm_tot⟩).of_norm
  have heq : (∑' p : ℕ × ℕ, F p.2 p.1) = S := by
    rw [show (∑' p : ℕ × ℕ, F p.2 p.1) = ∑' p : ℕ × ℕ, F p.1 p.2 by
      simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
        (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ F p.1 p.2)]
    exact (hprod.hasSum.prod_fiberwise hrow).unique hG
  exact heq ▸ ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod).hasSum.prod_fiberwise hcol

lemma hasSum_tsum_shift_of_summable_bound {c₀ : ℕ → ℕ → ℂ} {M : ℕ → ℕ} {G H : ℕ → ℂ}
    {q S : ℂ} {b : ℕ → ℝ} (hq : ‖q‖ < 1) (hb0 : ∀ m : ℕ, 0 ≤ b m)
    (hb : Summable fun m : ℕ ↦ b m * ‖q‖ ^ m) (hM : ∀ k : ℕ, k ≤ M k)
    (hbound : ∀ k m : ℕ, ‖c₀ k m‖ ≤ b m)
    (hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ c₀ k m * q ^ m) (G k))
    (hcol : ∀ n : ℕ, HasSum (fun k : ℕ ↦ if M k ≤ n then c₀ k (n - M k) else 0) (H n))
    (hG : HasSum (fun k : ℕ ↦ q ^ M k * G k) S) : HasSum (fun n : ℕ ↦ H n * q ^ n) S := by
  let F : ℕ → ℕ → ℂ := fun k n ↦ (if M k ≤ n then c₀ k (n - M k) else 0) * q ^ n
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q; let B : ℝ := ∑' m : ℕ, b m * ‖q‖ ^ m
  have hB0 : 0 ≤ B := tsum_nonneg fun m ↦ mul_nonneg (hb0 m) (pow_nonneg hq0 m)
  have hF_sh : ∀ k m : ℕ, F k (m + M k) = c₀ k m * q ^ (m + M k) := fun k m ↦ by simp [F]
  have hrow_F : ∀ k : ℕ, HasSum (fun n ↦ F k n) (q ^ M k * G k) := fun k ↦ by
    have hsh : HasSum (fun m : ℕ ↦ F k (m + M k)) (q ^ M k * G k) :=
      ((hrow k).mul_left (q ^ M k)).congr_fun fun m ↦ by rw [hF_sh, pow_add]; ring
    have hpre : ∑ i ∈ Finset.range (M k), F k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [F, Nat.not_le.mpr (Finset.mem_range.mp hi)]
    have := (hasSum_nat_add_iff (M k) (f := fun n ↦ F k n)).mp hsh; rwa [hpre, add_zero] at this
  have hstep_le : ∀ k m : ℕ, ‖F k (m + M k)‖ ≤ ‖q‖ ^ M k * (b m * ‖q‖ ^ m) := fun k m ↦ by
    rw [hF_sh, norm_mul, norm_pow, pow_add]
    exact (mul_le_mul_of_nonneg_right (hbound k m) (by positivity)).trans_eq (by ring)
  have hnorm_row : ∀ k : ℕ, Summable fun n ↦ ‖F k n‖ := fun k ↦
    (summable_nat_add_iff (M k)).mp
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hstep_le k) (hb.mul_left _))
  have hnorm_tot : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖F k n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq).mul_left B)
    have hpre : ∑ i ∈ Finset.range (M k), ‖F k i‖ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [F, Nat.not_le.mpr (Finset.mem_range.mp hi)]
    have hsum_m := (summable_nat_add_iff (M k)).mpr (hnorm_row k)
    have h2 : HasSum (fun n ↦ ‖F k n‖) (∑' m : ℕ, ‖F k (m + M k)‖) := by
      have h3 := (hasSum_nat_add_iff (M k) (f := fun n ↦ ‖F k n‖)).mp hsum_m.hasSum
      rwa [hpre, add_zero] at h3
    rw [(hnorm_row k).hasSum.unique h2]
    exact ((hsum_m.tsum_le_tsum (hstep_le k) (hb.mul_left _)).trans_eq
      (by rw [tsum_mul_left]; ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq.le (hM k)) hB0)
  exact hasSum_swap_of_summable_norm (F := F) hnorm_row hnorm_tot hrow_F
    (fun n ↦ ((hcol n).mul_right (q ^ n)).congr_fun fun _ ↦ rfl) hG

lemma summable_pOd_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ (pOd m : ℝ) * ‖q‖ ^ m := by
  refine (hasSum_pOd (by simpa using hq : ‖(‖q‖ : ℂ)‖ < 1)).summable.norm.congr fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg q)]

lemma exists_norm_inv_qPochhammer_le {a Q : ℂ} (hQ : ‖Q‖ < 1)
    (ha : TauCeti.qPochhammerInf a Q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(TauCeti.qPochhammer a Q k)⁻¹‖ ≤ C := by
  refine ⟨(1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖Q‖)) / ‖TauCeti.qPochhammerInf a Q‖,
    by positivity, fun k ↦ ?_⟩
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ a k
  have hk_ne : TauCeti.qPochhammer a Q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ ha)
  have hinf_ne : TauCeti.qPochhammerInf (a * Q ^ k) Q ≠ 0 := right_ne_zero_of_mul (hfac ▸ ha)
  rw [show (TauCeti.qPochhammer a Q k)⁻¹ =
      TauCeti.qPochhammerInf (a * Q ^ k) Q / TauCeti.qPochhammerInf a Q by
    rw [hfac]; field_simp [hk_ne, hinf_ne], norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have haQ : ‖a * Q ^ k‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg Q) hQ.le)
  have h1 : ‖1 - a * Q ^ k‖ ≤ 1 + ‖a‖ := (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
  have h2 : ‖Q‖ * ‖a * Q ^ k‖ / (1 - ‖Q‖) ≤ ‖a‖ / (1 - ‖Q‖) := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hQ.le (norm_nonneg _)).trans (by linarith)) (sub_pos.mpr hQ).le
  exact (TauCeti.norm_qPochhammerInf_le hQ (a * Q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

lemma summable_div_qPochhammer_of_norm_le {a : ℕ → ℂ} {b Q : ℂ} {g : ℕ → ℕ}
    {r B : ℝ} (hQ : ‖Q‖ < 1) (hb : TauCeti.qPochhammerInf b Q ≠ 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B) (ha : ∀ k : ℕ, ‖a k‖ ≤ B * r ^ k) :
    Summable fun k : ℕ ↦ a k / TauCeti.qPochhammer b Q (g k) := by
  obtain ⟨C, _, hC⟩ := exists_norm_inv_qPochhammer_le hQ hb
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (B * C))).of_norm
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (ha k) (hC (g k)) (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma qPochhammerInf_shift_div {a Q : ℂ} (hQ : ‖Q‖ < 1)
    (ha : TauCeti.qPochhammerInf a Q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammerInf (a * Q ^ k) Q =
      TauCeti.qPochhammerInf a Q / TauCeti.qPochhammer a Q k := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ a k
  rw [hfac]; field_simp [left_ne_zero_of_mul (hfac ▸ ha)]

lemma qPochhammerInf_neg_shift_div {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammerInf (-q ^ (2 * k + 1)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
    (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
      TauCeti.qPochhammer (-q) (q ^ 2) k := by
  rw [show -q ^ (2 * k + 1) = (-q) * (q ^ 2) ^ k by rw [← pow_mul, neg_mul, ← pow_succ'],
    qPochhammerInf_shift_div (norm_sq_lt_one hq) (qPochhammerInf_neg_ne_zero hq) k]; ring

lemma pow_mul_qPochhammerInf_neg_shift {q : ℂ} (hq : ‖q‖ < 1) (m k : ℕ) :
    q ^ m * (TauCeti.qPochhammerInf (-q ^ (2 * k + 1)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
    (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
      (q ^ m / TauCeti.qPochhammer (-q) (q ^ 2) k) := by
  rw [qPochhammerInf_neg_shift_div hq k]; ring

lemma pOdFrom_le_pOd (m r : ℕ) : pOdFrom m r ≤ pOd m := by
  rw [pOdFrom_def, oddDistinctFrom_def, pOd_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ### 2. Mandatory-Parts Bijection on Integer Partitions -/

private lemma finset_val_sum_eq (S : Finset ℕ) : S.val.sum = ∑ x ∈ S, x := by
  rw [← Multiset.map_id S.val]; rfl

/-- Embedding adding a fixed finset `S` of positive parts to a partition of `n - M`. -/
@[expose] def addFinsetParts {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ}
    (hSsum : ∑ x ∈ S, x = M) (hsum : M ≤ n) : (n - M).Partition ↪ n.Partition where
  toFun q :=
    { parts := q.parts + S.val
      parts_pos := fun {x} hx ↦ (Multiset.mem_add.mp hx).elim (q.parts_pos ·) (hpos x ·)
      parts_sum := by
        rw [Multiset.sum_add, q.parts_sum, finset_val_sum_eq, hSsum]
        exact Nat.sub_add_cancel hsum }
  inj' _ _ h := Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))

lemma addFinsetParts_count {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ}
    (hSsum : ∑ x ∈ S, x = M) (hsum : M ≤ n) (q : (n - M).Partition) (x : ℕ) :
    (addFinsetParts hpos hSsum hsum q).parts.count x =
      q.parts.count x + if x ∈ S then 1 else 0 := by
  rw [show (addFinsetParts hpos hSsum hsum q).parts = q.parts + S.val from rfl,
    Multiset.count_add, Multiset.count_eq_of_nodup S.nodup]; rfl

lemma notMem_parts_of_addFinsetParts_oddDistinct {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ} (hSsum : ∑ x ∈ S, x = M) (hle : M ≤ n)
    {q : (n - M).Partition} (hp : addFinsetParts hpos hSsum hle q ∈ oddDistinct n)
    {i : ℕ} (hodd : Odd i) (hiS : i ∈ S) : i ∉ q.parts := fun hi ↦ by
  have hc := mem_oddDistinct_iff_forall.mp hp i hodd
  rw [addFinsetParts_count, ite_eq_left hiS] at hc
  have hqpos := Multiset.count_pos.mpr hi; omega

lemma le_parts_of_subset {S : Finset ℕ} {n : ℕ} {p : n.Partition}
    (hmem : ∀ x ∈ S, x ∈ p.parts) : S.val ≤ p.parts :=
  (Multiset.le_iff_count).mpr fun x ↦ by
    rw [Multiset.count_eq_of_nodup S.nodup]
    split_ifs with hx
    · exact Multiset.count_pos.mpr (hmem x hx)
    · exact Nat.zero_le _

lemma sum_le_of_forall_mem_parts {S : Finset ℕ} {n M : ℕ} (hSsum : ∑ x ∈ S, x = M)
    {p : n.Partition} (hmem : ∀ x ∈ S, x ∈ p.parts) : M ≤ n := by
  have hsum : (p.parts - S.val).sum + M = n := by
    rw [← hSsum, ← finset_val_sum_eq, ← Multiset.sum_add,
      tsub_add_cancel_of_le (le_parts_of_subset hmem), p.parts_sum]
  omega

lemma mem_range_addFinsetParts_iff {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ}
    (hSsum : ∑ x ∈ S, x = M) (hsum : M ≤ n) (p : n.Partition) :
    p ∈ Set.range (addFinsetParts hpos hSsum hsum) ↔ ∀ x ∈ S, x ∈ p.parts := by
  constructor
  · rintro ⟨q, rfl⟩ x hx; exact Multiset.mem_add.mpr (Or.inr hx)
  · intro hmem
    have hadd : (p.parts - S.val) + S.val = p.parts :=
      tsub_add_cancel_of_le (le_parts_of_subset hmem)
    refine ⟨⟨p.parts - S.val, fun {x} hx ↦ p.parts_pos (Multiset.mem_of_le
      (Multiset.sub_le_self _ _) hx), ?_⟩, Nat.Partition.ext hadd⟩
    have hmsum : (p.parts - S.val).sum + M = n := by
      rw [← hSsum, ← finset_val_sum_eq, ← Multiset.sum_add, hadd, p.parts_sum]
    omega

lemma sum_Icc_two_mul (k : ℕ) : ∑ x ∈ Finset.Icc 1 (2 * k), x = 2 * k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]; ring

lemma sum_Icc_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ x ∈ Finset.Icc 1 (2 * k - 1), x = 2 * k ^ 2 - k := by
  have hins : Finset.Icc 1 (2 * k) = insert (2 * k) (Finset.Icc 1 (2 * k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum := sum_Icc_two_mul k; rw [hins, Finset.sum_insert (by simp; omega)] at hsum; omega

lemma sum_image_odd_range (k : ℕ) :
    ∑ x ∈ (Finset.range k).image (fun j ↦ 2 * j + 1), x = k ^ 2 := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_image_pos_even_range (k : ℕ) :
    ∑ x ∈ (Finset.range k).image (fun j ↦ 2 * (j + 1)), x = k * (k + 1) := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_oddDistinct_slice {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ}
    (hSsum : ∑ x ∈ S, x = M) (P : n.Partition → Prop) [DecidablePred P]
    (Q : ∀ _ : M ≤ n, (n - M).Partition → Prop)
    [∀ h : M ≤ n, DecidablePred (Q h)] (f : n.Partition → ℂ)
    (himp : ∀ p : n.Partition, P p → ∀ x ∈ S, x ∈ p.parts)
    (hiff : ∀ (h : M ≤ n) (q : (n - M).Partition),
      (q ∈ oddDistinct (n - M) ∧ Q h q) ↔
        (addFinsetParts hpos hSsum h q ∈ oddDistinct n ∧ P (addFinsetParts hpos hSsum h q))) :
    (∑ p ∈ (oddDistinct n).filter P, f p) =
      if h : M ≤ n then
        ∑ q ∈ (oddDistinct (n - M)).filter (Q h), f (addFinsetParts hpos hSsum h q)
      else 0 := by
  split_ifs with hle
  · have himg : ((oddDistinct (n - M)).filter (Q hle)).map (addFinsetParts hpos hSsum hle) =
        (oddDistinct n).filter P := by
      ext p; simp only [Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ (hiff hle q).mp hq, fun hp ↦ ?_⟩
      obtain ⟨q, hqp⟩ := (mem_range_addFinsetParts_iff hpos hSsum hle p).mpr (himp p hp.2)
      exact ⟨q, (hiff hle q).mpr (hqp ▸ hp), hqp⟩
    rw [← himg, Finset.sum_map]
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := sum_le_of_forall_mem_parts hSsum (himp p (Finset.mem_filter.mp hp).2); omega

lemma card_oddDistinct_slice {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {n M : ℕ}
    (hSsum : ∑ x ∈ S, x = M) (P : n.Partition → Prop) [DecidablePred P]
    (Q : ∀ _ : M ≤ n, (n - M).Partition → Prop) [∀ h : M ≤ n, DecidablePred (Q h)]
    (himp : ∀ p : n.Partition, P p → ∀ x ∈ S, x ∈ p.parts)
    (hiff : ∀ (h : M ≤ n) (q : (n - M).Partition),
      (q ∈ oddDistinct (n - M) ∧ Q h q) ↔
        (addFinsetParts hpos hSsum h q ∈ oddDistinct n ∧ P (addFinsetParts hpos hSsum h q))) :
    ((oddDistinct n).filter P).card =
      if h : M ≤ n then ((oddDistinct (n - M)).filter (Q h)).card else 0 := by
  have hs := sum_oddDistinct_slice hpos hSsum P Q (fun _ ↦ (1 : ℂ)) himp hiff
  by_cases h : M ≤ n
  · simp only [dite_eq_left h, Finset.sum_const, nsmul_eq_mul, mul_one] at hs ⊢
    exact Nat.cast_injective hs
  · simp only [dite_eq_right h, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hs ⊢
    exact hs

lemma oddDistinct_addFinsetParts_iff_of_odd_sub {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x)
    {n M : ℕ} (hSsum : ∑ x ∈ S, x = M) (hle : M ≤ n) (q : (n - M).Partition)
    (hS_odd : ∀ i : ℕ, Odd i → i ∈ S → i ∉ q.parts) :
    addFinsetParts hpos hSsum hle q ∈ oddDistinct n ↔ q ∈ oddDistinct (n - M) := by
  rw [mem_oddDistinct_iff_forall, mem_oddDistinct_iff_forall]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hc := h i hi; rw [addFinsetParts_count] at hc; omega
  · rw [addFinsetParts_count]; split_ifs with hiS
    · rw [Multiset.count_eq_zero_of_notMem (hS_odd i hi hiS)]
    · rw [add_zero]; exact h i hi

lemma oddDistinct_addFinsetParts_iff_of_even {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (heven : ∀ x ∈ S, Even x) {n M : ℕ} (hSsum : ∑ x ∈ S, x = M) (hle : M ≤ n)
    (q : (n - M).Partition) :
    addFinsetParts hpos hSsum hle q ∈ oddDistinct n ↔ q ∈ oddDistinct (n - M) :=
  oddDistinct_addFinsetParts_iff_of_odd_sub hpos hSsum hle q fun i hi hiS _ ↦
    Nat.not_odd_iff_even.mpr (heven i hiS) hi

lemma card_partition_by_nat {n : ℕ} (S : Finset n.Partition) (f : n.Partition → ℕ)
    (hf : ∀ p ∈ S, f p < n + 1) :
    S.card = ∑ k ∈ Finset.range (n + 1), (S.filter (fun p ↦ f p = k)).card := by
  have hs := (Finset.sum_fiberwise_of_maps_to (g := f) (f := fun _ : n.Partition ↦ (1 : ℂ))
    fun p hp ↦ Finset.mem_range.mpr (hf p hp)).symm
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hs
  exact Nat.cast_injective hs

end Papers.arxiv_2603_13915
