module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06068.Defs
public import Papers.arxiv_2606_06068.PrimeExpSum

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2606_06068.Estimations
import Papers.arxiv_2606_06068.Recursion

/-!
# Upper Bound for the Prime Partition Function (Section 5)

This module formalizes the prime partition asymptotic constant $c = 2\pi / \sqrt{3}$, shared
asymptotic limits for $f(n) = \sqrt{n / \log(10n)}$ and its derivatives, and the Section 5
inductive upper bound for $pp(n)$ in Asaf Cohen Antonir and Asaf Shapira,
*An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`).

## Main declarations

- `Papers.arxiv_2606_06068.primePartitionConst`,
  `Papers.arxiv_2606_06068.primePartitionConst_pos`,
  `Papers.arxiv_2606_06068.primePartitionConst_sq`:
  the asymptotic constant $c = 2\pi / \sqrt{3}$ and its positivity and square identity.
- `Papers.arxiv_2606_06068.exists_primePartitionCount_le_exp`: the inductive upper bound
  $pp(n) \le K \exp\bigl((1 + \varepsilon) c f(n)\bigr)$ for all $\varepsilon > 0$ and
  $n \in \mathbb{N}$ (Section 5).

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 5 (lines 520–548):
  `Papers.arxiv_2606_06068.primePartitionConst`,
  `Papers.arxiv_2606_06068.exists_primePartitionCount_le_exp`.

## Formalization Notes

None.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

/-! ### Prime Partition Asymptotic Constant -/

/-- The asymptotic constant $c = 2\pi / \sqrt{3}$ in $\log pp(n) \sim c\sqrt{n / \log n}$. -/
noncomputable def primePartitionConst : ℝ :=
  2 * Real.pi / Real.sqrt 3

/-- Definitional unfolding of `primePartitionConst`. -/
theorem primePartitionConst_def :
    primePartitionConst = 2 * Real.pi / Real.sqrt 3 := by rfl

/-- Positivity of `primePartitionConst`. -/
theorem primePartitionConst_pos : 0 < primePartitionConst := by
  rw [primePartitionConst_def]
  positivity [Real.pi_pos]

/-- Square identity `primePartitionConst ^ 2 = 4 * Real.pi ^ 2 / 3`. -/
theorem primePartitionConst_sq : primePartitionConst ^ 2 = 4 * Real.pi ^ 2 / 3 := by
  rw [primePartitionConst_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Auxiliary Bounds and Limits -/

private lemma one_le_primePartitionConst : 1 ≤ primePartitionConst := by
  have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    simpa using sum_le_hasSum ({1} : Finset ℕ) (fun _ _ ↦ by positivity) hasSum_zeta_two
  nlinarith [primePartitionConst_pos, primePartitionConst_sq]

private lemma two_lt_log_ten_mul {n : ℕ} (hn : 1 ≤ n) : 2 < Real.log (10 * (n : ℝ)) := by
  have h2 : (2 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le h2 (Real.log_le_log (by norm_num) (by linarith))

/-- Nonnegativity of `primeAuxF` on $\mathbb{R}$. -/
theorem primeAuxF_nonneg (x : ℝ) : 0 ≤ primeAuxF x := by
  rw [primeAuxF_def]; split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]

/-- Strict positivity of `primeAuxF n` for $n \ge 1$. -/
theorem primeAuxF_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < primeAuxF (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (10 * (n : ℝ)) := by linarith [two_lt_log_ten_mul hn]
  rw [primeAuxF_of_ne_zero hn_pos.ne']; positivity

/-- Strict positivity of `primeAuxFDeriv n` for $n \ge 1$. -/
theorem primeAuxFDeriv_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    0 < primeAuxFDeriv (n : ℝ) := by
  refine primeAuxFDeriv_pos ?_
  have hexp : Real.exp 1 < 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- Strict negativity of `primeAuxFSecondDeriv n` for $n \ge 1$. -/
theorem primeAuxFSecondDeriv_neg_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    primeAuxFSecondDeriv (n : ℝ) < 0 := by
  refine primeAuxFSecondDeriv_neg ?_
  have hsq3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hlog10 : 2 < Real.log 10 := by
    rw [Real.log_ten_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hexp : Real.exp (Real.sqrt 3) < 10 :=
    (Real.exp_lt_exp.mpr (hsq3.trans hlog10)).trans_eq (Real.exp_log (by norm_num))
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

private lemma primeAuxF_sub_mul_primeAuxFDeriv_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ primeAuxF (n : ℝ) - (n : ℝ) * primeAuxFDeriv (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (10 * (n : ℝ)) := by linarith [two_lt_log_ten_mul hn]
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos)
  have hf_eq : primeAuxF (n : ℝ) = (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) := by
    rw [primeAuxF_of_ne_zero hn_pos.ne']
    refine (eq_div_iff hsqrt_pos.ne').mpr ?_
    have harg : (n : ℝ) / Real.log (10 * (n : ℝ)) * ((n : ℝ) * Real.log (10 * (n : ℝ))) =
        (n : ℝ) ^ 2 := by
      calc (n : ℝ) / Real.log (10 * (n : ℝ)) * ((n : ℝ) * Real.log (10 * (n : ℝ)))
          = (n : ℝ) * (n : ℝ) * (Real.log (10 * (n : ℝ)) / Real.log (10 * (n : ℝ))) := by ring
        _ = (n : ℝ) ^ 2 := by rw [div_self hlog_pos.ne', mul_one, sq]
    rw [← Real.sqrt_mul (div_nonneg hn_pos.le hlog_pos.le), harg, Real.sqrt_sq hn_pos.le]
  rw [hf_eq, primeAuxFDeriv_def]
  have hinv : 0 < 1 / Real.log (10 * (n : ℝ)) := one_div_pos.mpr hlog_pos
  have h1 : 1 - 1 / Real.log (10 * (n : ℝ)) ≤ 2 := by linarith only [hinv]
  have hnum : (n : ℝ) * (1 - 1 / Real.log (10 * (n : ℝ))) ≤ 2 * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq (by ring)
  have hsqrt_ne : Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) ≠ 0 := hsqrt_pos.ne'
  rw [show (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) -
      (n : ℝ) * ((1 - 1 / Real.log (10 * (n : ℝ))) /
        (2 * Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))))) =
      (2 * (n : ℝ) - (n : ℝ) * (1 - 1 / Real.log (10 * (n : ℝ)))) /
        (2 * Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ)))) by field_simp]
  exact div_nonneg (sub_nonneg.mpr hnum) (mul_pos two_pos hsqrt_pos).le

private lemma inv_scaled_sq_log_eq (q a k f' l : ℝ)
    (ha : a ≠ 0) (hk : k ≠ 0) (hf' : f' ≠ 0) (hl : l ≠ 0) :
    q / ((a * k * f') ^ 2 * l) = (q / a ^ 2) * (f' ^ (-2 : ℤ) / l) * (1 / k ^ 2) := by
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]; field_simp

/-- Normalization identity $(8 / c^2) (\pi^2 / 6) = 1$ for $c = 2\pi / \sqrt{3}$. -/
theorem eight_div_const_sq_mul_zeta :
    8 / primePartitionConst ^ 2 * (Real.pi ^ 2 / 6) = 1 := by
  rw [primePartitionConst_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

private lemma sum_Icc_inv_sq_le_zeta_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  exact sum_le_hasSum (Finset.Icc 1 N) (fun _ _ ↦ by positivity) hasSum_zeta_two

private lemma tendsto_sum_Icc_inv_sq :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_pos N)]
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, hIco]; simp

private def toPrimesEmb (N : ℕ) : ↥((Finset.Icc 2 N).filter Nat.Prime) ↪ Nat.Primes :=
  ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) h)⟩

private def finsetPrimesEmbed (N : ℕ) : Finset Nat.Primes :=
  ((Finset.Icc 2 N).filter Nat.Prime).attach.map (toPrimesEmb N)

private lemma sum_finsetPrimesEmbed (N : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ finsetPrimesEmbed N, g (p : ℕ) = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, g p := by
  rw [finsetPrimesEmbed, Finset.sum_map]; exact Finset.sum_attach _ g

private lemma sum_primes_le_primeExpWeightSum (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (p : ℝ) * Real.exp (-δ * p)) ≤
      primeExpWeightSum δ := by
  rw [← sum_finsetPrimesEmbed N (fun p ↦ (p : ℝ) * Real.exp (-δ * p)), primeExpWeightSum_def]
  exact (summable_primeExpWeightSum hδ).sum_le_tsum (finsetPrimesEmbed N)
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

/-- Truncation lower bound for $\sum_{p \le P} p e^{-\delta p}$ in terms of `primeExpWeightSum`. -/
theorem primeExpWeightSum_sub_tail_le_sum_primes (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    primeExpWeightSum δ -
        ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) * Real.exp (-δ * (j + (P + 1) : ℕ)) ≤
      ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (p : ℝ) * Real.exp (-δ * p) := by
  have hs := summable_primeExpWeightSum hδ
  have hsplit := hs.sum_add_tsum_compl (s := finsetPrimesEmbed P)
  rw [← primeExpWeightSum_def,
    sum_finsetPrimesEmbed P (fun p ↦ (p : ℝ) * Real.exp (-δ * p))] at hsplit
  have hs_nat : Summable (fun m : ℕ ↦ (m : ℝ) * Real.exp (-δ * m)) := by
    refine (summable_nat_pow_mul_pow 1 (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))).congr fun m ↦ ?_
    rw [pow_one, ← Real.exp_nat_mul]; congr 2; ring
  let inj : ↥(finsetPrimesEmbed P : Set Nat.Primes)ᶜ → ℕ := fun p ↦ (p.1 : ℕ) - (P + 1)
  have hp_ge : ∀ p : ↥(finsetPrimesEmbed P : Set Nat.Primes)ᶜ, P + 1 ≤ (p.1 : ℕ) := by
    rintro ⟨p, hp⟩; by_contra! hlt
    have hlt' : (p : ℕ) < P + 1 := hlt
    exact hp (by
      change p ∈ finsetPrimesEmbed P
      rw [finsetPrimesEmbed, Finset.mem_map]
      exact ⟨⟨(p : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.two_le, by omega⟩, p.2⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
  have hinj : Function.Injective inj := fun p q hpq ↦ by
    have hp1 := hp_ge p; have hq1 := hp_ge q
    exact Subtype.ext (Subtype.ext (by dsimp [inj] at hpq; omega))
  have htail := (hs.subtype _).tsum_le_tsum_of_inj inj hinj
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (fun p ↦ by
      have hp1 := hp_ge p
      dsimp only [Function.comp_apply]
      rw [show inj p + (P + 1) = (p.1 : ℕ) by dsimp [inj]; omega])
    (hs_nat.comp_injective (add_left_injective (P + 1)))
  dsimp only [Function.comp_def] at htail
  linarith only [hsplit, htail]

/-! ### Asymptotic Limits for `primeAuxF` and Derivatives -/

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := by
  exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_ten_mul_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (10 * (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

private lemma tendsto_log_ten_mul_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (10 * (n : ℝ)) / Real.log n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log 10 / Real.log n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.log_mul (by norm_num) hn_pos.ne']; field_simp [hlog_pos.ne']

/-- Divergence of `primeAuxF n` to $+\infty$ as $n \to \infty$. -/
theorem tendsto_primeAuxF_atTop : Tendsto (fun n : ℕ ↦ primeAuxF (n : ℝ)) atTop atTop := by
  have h10_div : Tendsto (fun n : ℕ ↦ Real.log (10 * (n : ℝ)) / (10 * (n : ℝ)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hbound : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt 10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (Real.sqrt_pos.mpr (by norm_num))
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (10 * (n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hbound
    filter_upwards [eventually_ge_atTop 1,
      h10_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (10 * (n : ℝ)) := by linarith [two_lt_log_ten_mul hn]
    have hlog_le : Real.log (10 * (n : ℝ)) ≤ Real.sqrt 10 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (10 * (n : ℝ)) ≤ (10 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
        (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp (mem_Iic.mp hle)
      rwa [Real.mul_rpow (by norm_num) hn_pos.le, ← Real.sqrt_eq_rpow] at h1
    refine le_trans ?_ (div_le_div_of_nonneg_left hn_pos.le hlog_pos hlog_le)
    have hn_eq : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hnr_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    nth_rw 2 [hn_eq]; rw [mul_comm (Real.sqrt 10), mul_div_mul_left _ _ hnr_ne]
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (10 * (n : ℝ))))
      atTop atTop := by
    rw [tendsto_atTop_atTop] at hdiv_atTop ⊢
    intro b; obtain ⟨N, hN⟩ := hdiv_atTop ((max b 0) ^ 2)
    exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
  refine hsqrt_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (primeAuxF_of_ne_zero (by exact_mod_cast hn : (0 : ℝ) < n).ne').symm

/-- Limit $f'(n)^{-2} / (n \log n) \to 4$ as $n \to \infty$. -/
theorem tendsto_primeAuxFDeriv_sq_inv_div :
    Tendsto (fun n : ℕ ↦ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 4) := by
  have h_inv_log : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.log (10 * (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_ten_mul_atTop)
  have h_lim : Tendsto (fun n : ℕ ↦
      4 * (Real.log (10 * (n : ℝ)) / Real.log n) /
        (1 - 1 / Real.log (10 * (n : ℝ))) ^ 2) atTop (𝓝 4) := by
    convert (tendsto_log_ten_mul_div_log.const_mul 4).div (h_inv_log.pow 2) (by norm_num) using 1
    norm_num
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog10_gt2 : 2 < Real.log (10 * (n : ℝ)) := two_lt_log_ten_mul (by omega)
  have hlog10_pos : 0 < Real.log (10 * (n : ℝ)) := by linarith
  have hsub_ne : 1 - 1 / Real.log (10 * (n : ℝ)) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hlog10_pos).mpr (by linarith))).ne'
  rw [primeAuxFDeriv_def, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, div_pow,
    mul_pow, Real.sq_sqrt (mul_pos hn_pos hlog10_pos).le]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hl_ne : Real.log n ≠ 0 := hlog_pos.ne'
  have hl10_ne : Real.log (10 * (n : ℝ)) ≠ 0 := hlog10_pos.ne'
  field_simp; norm_num

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  simpa only [Real.rpow_one, Function.comp_def] using
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp tendsto_log_nat_atTop

private lemma tendsto_log_log_ten_mul_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (10 * (n : ℝ))) / Real.log n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (10 * (n : ℝ))) /
      Real.log (10 * (n : ℝ))) * (Real.log (10 * (n : ℝ)) / Real.log n)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def, zero_mul] using
      ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
        tendsto_log_ten_mul_atTop).mul tendsto_log_ten_mul_div_log
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog10_pos : 0 < Real.log (10 * (n : ℝ)) := by
    linarith [two_lt_log_ten_mul (by omega : 1 ≤ n)]
  rw [div_mul_div_cancel₀ hlog10_pos.ne']

/-- Limit $\alpha (\log n)^m f'(n) \to 0$ as $n \to \infty$ for $\alpha > 0$. -/
theorem tendsto_scaled_rpow_log_mul_primeAuxFDeriv {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (α / 2) * ((Real.log n) ^ (m : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((isLittleO_log_rpow_rpow_atTop (m : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (α / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog10_gt2 : 2 < Real.log (10 * (n : ℝ)) := two_lt_log_ten_mul (by omega)
    have hnum_le : 1 - 1 / Real.log (10 * (n : ℝ)) ≤ 1 := by
      linarith [show 0 < 1 / Real.log (10 * (n : ℝ)) by positivity]
    have hden_ge : 2 * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) := by
      gcongr; exact le_mul_of_one_le_right hn_pos.le (by linarith)
    have hf'_le : primeAuxFDeriv (n : ℝ) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
      rw [primeAuxFDeriv_def]
      exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ)
        ≤ α * (Real.log n) ^ m * (1 / (2 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hf'_le (by positivity)
      _ = (α / 2) * ((Real.log n) ^ (m : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.rpow_natCast, Real.sqrt_eq_rpow]; ring

/-- Limit $f'(n)^{-2} / (n \log(1 / (\alpha (\log n)^m f'(n)))) \to 8$ as $n \to \infty$. -/
theorem tendsto_primeAuxFDeriv_inv_sq_div_mul_log {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) /
        ((n : ℝ) * Real.log (1 / (α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ)))))
      atTop (𝓝 8) := by
  have h_log_ratio :
      Tendsto (fun n : ℕ ↦
        Real.log (1 / (α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ))) / Real.log n)
        atTop (𝓝 (1 / 2 : ℝ)) := by
    have h_inv_log : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.log (10 * (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_ten_mul_atTop)
    have h_log1 : Tendsto (fun n : ℕ ↦ Real.log (1 - 1 / Real.log (10 * (n : ℝ)))) atTop (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h_inv_log
    have h_comb : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log (Real.log (10 * (n : ℝ))) / Real.log n) +
          Real.log (2 / α) / Real.log n - (m : ℝ) * (Real.log (Real.log n) / Real.log n) -
          Real.log (1 - 1 / Real.log (10 * (n : ℝ))) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [mul_zero, add_zero, sub_zero] using
        ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
          (tendsto_log_log_ten_mul_div_log.const_mul (1 / 2))).add
          ((tendsto_const_nhds (x := Real.log (2 / α))).div_atTop tendsto_log_nat_atTop)).sub
          (tendsto_log_log_div_log.const_mul (m : ℝ))).sub
          (h_log1.div_atTop tendsto_log_nat_atTop)
    refine h_comb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog10_pos : 0 < Real.log (10 * (n : ℝ)) := by
      linarith [two_lt_log_ten_mul (by omega : 1 ≤ n)]
    have hsub_pos : 0 < 1 - 1 / Real.log (10 * (n : ℝ)) := by
      rw [sub_pos, div_lt_one hlog10_pos]; linarith [two_lt_log_ten_mul (by omega : 1 ≤ n)]
    have hrew : 1 / (α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ)) =
        (2 / α * Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ)))) /
          ((Real.log n) ^ m * (1 - 1 / Real.log (10 * (n : ℝ)))) := by
      rw [primeAuxFDeriv_def]; field_simp [hα.ne', hlog_pos.ne', hsub_pos.ne']
    rw [hrew]; conv_rhs => rw [Real.log_div (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr (mul_pos hn_pos hlog10_pos)).ne',
      Real.log_mul (pow_pos hlog_pos m).ne' hsub_pos.ne', Real.log_pow,
      Real.log_sqrt (mul_pos hn_pos hlog10_pos).le, Real.log_mul hn_pos.ne' hlog10_pos.ne']
    field_simp [hlog_pos.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦
      ((primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * Real.log n)) /
        (Real.log (1 / (α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ))) / Real.log n))
      atTop (𝓝 8) := by
    convert tendsto_primeAuxFDeriv_sq_inv_div.div h_log_ratio (by norm_num) using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    h_log_ratio.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)] with n hn hne
  have hlog_ne : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n).ne'
  have hlog_inv_ne : Real.log (1 / (α * (Real.log n) ^ m * primeAuxFDeriv (n : ℝ))) ≠ 0 :=
    fun h0 ↦ hne (by rw [h0, zero_div])
  field_simp

/-- Limit $f''(n) / (f'(n)^4 n) \to 0$ as $n \to \infty$. -/
theorem tendsto_primeAuxFSecondDeriv_div_pow_four_mul :
    Tendsto (fun n : ℕ ↦ primeAuxFSecondDeriv (n : ℝ) / ((primeAuxFDeriv (n : ℝ)) ^ 4 * (n : ℝ)))
      atTop (𝓝 0) := by
  have h10_div : Tendsto (fun n : ℕ ↦
      (Real.log (10 * (n : ℝ))) ^ (3 / 2 : ℝ) / (10 * (n : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h_inv_log : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.log (10 * (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_ten_mul_atTop)
  have h_num : Tendsto (fun n : ℕ ↦ -1 + 3 / (Real.log (10 * (n : ℝ))) ^ 2) atTop (𝓝 (-1)) := by
    have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_ten_mul_atTop
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hsq)
  have hprod : Tendsto (fun n : ℕ ↦
      (4 * Real.sqrt 10 * (-1 + 3 / (Real.log (10 * (n : ℝ))) ^ 2) /
        (1 - 1 / Real.log (10 * (n : ℝ))) ^ 4) *
        ((Real.log (10 * (n : ℝ))) ^ (3 / 2 : ℝ) / (10 * (n : ℝ)) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Pi.mul_apply, Pi.div_apply, mul_zero] using
      ((h_num.const_mul (4 * Real.sqrt 10)).div (h_inv_log.pow 4) (by norm_num)).mul h10_div
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog10_gt2 : 2 < Real.log (10 * (n : ℝ)) := two_lt_log_ten_mul (by omega)
  have hlog10_pos : 0 < Real.log (10 * (n : ℝ)) := by linarith
  have hsub_ne : 1 - 1 / Real.log (10 * (n : ℝ)) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hlog10_pos).mpr (by linarith))).ne'
  rw [primeAuxFSecondDeriv_eq (by linarith : 1 / 10 < (n : ℝ)), primeAuxFDeriv_def, div_pow,
    mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
    show (Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ)))) ^ 4 =
      ((n : ℝ) * Real.log (10 * (n : ℝ))) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (mul_pos hn_pos hlog10_pos).le],
    show (Real.log (10 * (n : ℝ))) ^ (3 / 2 : ℝ) =
      Real.log (10 * (n : ℝ)) * Real.sqrt (Real.log (10 * (n : ℝ))) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlog10_pos, Real.rpow_one,
        Real.sqrt_eq_rpow],
    show (10 * (n : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt 10 * Real.sqrt (n : ℝ) by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)], Real.sqrt_mul hn_pos.le]
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsql_ne : Real.sqrt (Real.log (10 * (n : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hlog10_pos).ne'
  have hs10_ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hl_ne : Real.log (10 * (n : ℝ)) ≠ 0 := hlog10_pos.ne'
  have hsq_l := Real.sq_sqrt hlog10_pos.le
  field_simp
  rw [hsq_l]; ring

/-! ### Upper Bound (Section 5) -/

private lemma prime_upper_A_bound {ε δ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hδ₀ : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      primeExpWeightSum δ ≤ (1 + ε / 4) / (δ ^ 2 * Real.log (1 / δ)))
    {n M : ℕ} (hn2 : 2 ≤ n) (hM_le : (M : ℝ) ≤ (Real.log n) ^ 2)
    (hdelta_max : (1 + ε) * primePartitionConst * (Real.log n) ^ 2 * primeAuxFDeriv (n : ℝ) <
      min δ₀ 1)
    (hlog_inv_bd : (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) /
      ((n : ℝ) * Real.log (1 / ((1 + ε) * primePartitionConst * (Real.log n) ^ 2 *
        primeAuxFDeriv (n : ℝ)))) ≤ 8 * (1 + ε / 4)) :
    (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        (p : ℝ) * Real.exp (-((1 + ε) * primePartitionConst * (k : ℝ) *
          primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤ (1 - ε / 2) * (n : ℝ) := by
  let c : ℝ := primePartitionConst
  let α : ℝ := (1 + ε) * c
  have hα_pos : 0 < α := mul_pos (by linarith) primePartitionConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let δmax : ℝ := α * (Real.log n) ^ 2 * primeAuxFDeriv (n : ℝ)
  have hδmax_pos : 0 < δmax := mul_pos (mul_pos hα_pos (sq_pos_of_pos hlog_pos)) hf'_pos
  have hlog_δmax_pos : 0 < Real.log (1 / δmax) :=
    Real.log_pos (one_lt_one_div hδmax_pos (hdelta_max.trans_le (min_le_right _ _)))
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
        ((1 + ε / 4) ^ 2 * 8 / ((1 + ε) ^ 2 * c ^ 2)) * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    let δk : ℝ := α * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hδk_pos : 0 < δk := mul_pos (mul_pos hα_pos hk_pos) hf'_pos
    have hδk_le_max : δk ≤ δmax := by
      have hk_le : (k : ℝ) ≤ (Real.log n) ^ 2 := (Nat.cast_le.mpr hk.2).trans hM_le
      dsimp [δk, δmax]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le hα_pos.le) hf'_pos.le
    have h_prime_sum := (sum_primes_le_primeExpWeightSum n hδk_pos).trans
      (hδ₀ δk hδk_pos (hδk_le_max.trans_lt (hdelta_max.trans_le (min_le_left _ _))))
    have hlog_le := Real.log_le_log (one_div_pos.mpr hδmax_pos)
      (one_div_le_one_div_of_le hδk_pos hδk_le_max)
    have hlog_k_pos : 0 < Real.log (1 / δk) := hlog_δmax_pos.trans_le hlog_le
    have h_inv_log_le :
        (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / Real.log (1 / δk) ≤ 8 * (1 + ε / 4) * (n : ℝ) := by
      refine (div_le_div_of_nonneg_left (zpow_nonneg hf'_pos.le _) hlog_δmax_pos hlog_le).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hlog_inv_bd hn_pos.le)
      rw [div_mul_eq_mul_div, mul_comm _ (n : ℝ), mul_div_mul_left _ _ hn_pos.ne']
    refine h_prime_sum.trans ?_
    rw [show δk = α * (k : ℝ) * primeAuxFDeriv (n : ℝ) from rfl,
      inv_scaled_sq_log_eq _ α (k : ℝ) (primeAuxFDeriv (n : ℝ)) (Real.log (1 / δk))
        hα_pos.ne' hk_pos.ne' hf'_pos.ne' hlog_k_pos.ne']
    have h1 : (1 + ε / 4) / α ^ 2 * ((primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / Real.log (1 / δk)) *
        (1 / (k : ℝ) ^ 2) ≤
        (1 + ε / 4) / α ^ 2 * (8 * (1 + ε / 4) * (n : ℝ)) * (1 / (k : ℝ) ^ 2) := by gcongr
    refine h1.trans_eq ?_; dsimp [α]; ring
  calc (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 M,
          ((1 + ε / 4) ^ 2 * 8 / ((1 + ε) ^ 2 * c ^ 2)) * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
        Finset.sum_le_sum h_per_k
    _ = ((1 + ε / 4) ^ 2 * 8 / ((1 + ε) ^ 2 * c ^ 2)) * (n : ℝ) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ((1 + ε / 4) ^ 2 * 8 / ((1 + ε) ^ 2 * c ^ 2)) * (n : ℝ) * (Real.pi ^ 2 / 6) := by
        gcongr; exact sum_Icc_inv_sq_le_zeta_two M
    _ = ((1 + ε / 4) ^ 2 / (1 + ε) ^ 2) * (n : ℝ) := by
        have h_eq : ((1 + ε / 4) ^ 2 * 8 / ((1 + ε) ^ 2 * c ^ 2)) * (n : ℝ) * (Real.pi ^ 2 / 6) =
            ((1 + ε / 4) ^ 2 / (1 + ε) ^ 2) * (n : ℝ) *
              (8 / primePartitionConst ^ 2 * (Real.pi ^ 2 / 6)) := by
          dsimp [c]; field_simp [primePartitionConst_pos.ne', (by linarith : (1 + ε : ℝ) ≠ 0)]
        rw [h_eq, eight_div_const_sq_mul_zeta, mul_one]
    _ ≤ (1 - ε / 2) * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + ε))]
        nlinarith [sq_nonneg ε, hε0, hε1]

private lemma prime_upper_B_bound {ε α : ℝ} (hα1 : 1 ≤ α) {n M : ℕ} (hn2 : 2 ≤ n) (hM2 : 2 ≤ M)
    (hM_half : (Real.log n) ^ 2 / 2 ≤ (M : ℝ)) (hlog4 : 4 ≤ (Real.log n) ^ 2)
    (hb_bd : (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * ((Real.log n) ^ 2 / 2)) ≤ ε / 2) :
    (∑ k ∈ Finset.Icc (M + 1) n, ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
      (ε / 2) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
  have h_per_k : ∀ k ∈ Finset.Icc (M + 1) n,
      (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
        (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    let η : ℝ := (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hη_pos : 0 < η := mul_pos (Nat.cast_pos.mpr (by omega)) hf'_pos
    have hexp_nn : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
    have hexp_lt1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη_pos)
    have h_le_geom :
        (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
            (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
          ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p : ℝ) * (Real.exp (-η)) ^ p := by
      refine Finset.sum_le_sum fun p _ ↦ ?_; rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hη_pos.le hα1)
        (Nat.cast_nonneg (α := ℝ) p)
      dsimp [η] at h2 ⊢; linarith only [h2]
    have hs1 : Summable (fun a : ℕ ↦ (a : ℝ) * (Real.exp (-η)) ^ a) := by
      simpa using summable_nat_pow_mul_pow 1 hexp_nn hexp_lt1
    have h_tsum := hs1.sum_le_tsum ((Finset.Icc 2 n).filter Nat.Prime)
      fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hexp_nn a)
    rw [tsum_nat_mul_pow hexp_nn hexp_lt1] at h_tsum
    refine (h_le_geom.trans (h_tsum.trans (exp_neg_div_one_sub_exp_neg_sq_le hη_pos))).trans_eq ?_
    dsimp [η]; rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, mul_pow]; ring
  have h_tail_sum : (∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
    have h_eq : (∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ) ^ 2) =
        ∑ j ∈ Finset.range (n - M), (1 : ℝ) / ((j + (M + 1) : ℕ) : ℝ) ^ 2 :=
      Finset.sum_nbij' (fun k ↦ k - (M + 1)) (fun j ↦ j + (M + 1))
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [show (k : ℝ) = ((k - (M + 1) + (M + 1) : ℕ) : ℝ) by
          exact_mod_cast (by omega : k = k - (M + 1) + (M + 1))]
    have hs_inv := hasSum_zeta_two.summable.comp_injective (add_left_injective (M + 1))
    have h_tsum_le := tsum_Ici_inv_sq_le (M + 1) (by omega)
    rw [show ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) by push_cast; ring] at h_tsum_le
    exact h_eq ▸ ((hs_inv.sum_le_tsum (Finset.range (n - M))
      fun j _ ↦ div_nonneg zero_le_one (sq_nonneg _)).trans h_tsum_le)
  calc (∑ k ∈ Finset.Icc (M + 1) n, ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ)))
      ≤ ∑ k ∈ Finset.Icc (M + 1) n, (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
        Finset.sum_le_sum h_per_k
    _ = (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) *
          ∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) * (1 / (M : ℝ)) := by gcongr
    _ ≤ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) * (1 / ((Real.log n) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hM_half)
          (zpow_nonneg hf'_pos.le _)
    _ = ((primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * ((Real.log n) ^ 2 / 2))) * (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
    _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hb_bd hn_pos.le

private lemma prime_upper_step_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ n₀ : ℕ, 10 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p),
            Real.exp (-((1 + ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) *
              (p : ℝ))) ≤ (n : ℝ) := by
  let α : ℝ := (1 + ε) * primePartitionConst
  have hα_pos : 0 < α := mul_pos (by linarith) primePartitionConst_pos
  have hα1 : 1 ≤ α := one_le_mul_of_one_le_of_one_le (by linarith) one_le_primePartitionConst
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_primeExpWeightSum_le (ε := ε / 4) (by positivity)
  have h_b_lim : Tendsto (fun n : ℕ ↦
      (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * ((Real.log n) ^ 2 / 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦
        ((primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / ((n : ℝ) * Real.log n)) * (2 / Real.log n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_primeAuxFDeriv_sq_inv_div.mul
        (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    refine h0.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_ne : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hn_ne : (n : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n).ne'
    field_simp
  have h_log2_div_n : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have h_ev : ∀ᶠ n : ℕ in atTop, 10 ≤ n ∧
      (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p),
            Real.exp (-((1 + ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) *
              (p : ℝ))) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10, tendsto_log_nat_atTop.eventually_ge_atTop 2,
      h_log2_div_n.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (tendsto_scaled_rpow_log_mul_primeAuxFDeriv hα_pos 2).eventually
        (Iio_mem_nhds (lt_min hδ₀_pos one_pos)),
      (tendsto_primeAuxFDeriv_inv_sq_div_mul_log hα_pos 2).eventually
        (Iic_mem_nhds (by linarith : (8 : ℝ) < 8 * (1 + ε / 4))),
      h_b_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
      with n hn10 hlog2 hlog2_1 hdelta_max hlog_inv_bd hb_bd
    have hlog4 : 4 ≤ (Real.log n) ^ 2 := by nlinarith
    have hlog_le_n : (Real.log n) ^ 2 ≤ (n : ℝ) :=
      (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mp (mem_Iic.mp hlog2_1)
    let M : ℕ := Nat.floor ((Real.log n) ^ 2)
    have hM2 : 2 ≤ M := Nat.le_floor (by norm_num; linarith)
    have hMn : M ≤ n := Nat.floor_le_of_le (by exact_mod_cast hlog_le_n)
    have hM_half : (Real.log n) ^ 2 / 2 ≤ (M : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log n) ^ 2)]
    let δ : ℕ → ℝ := fun k ↦ α * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have h_swap :
        (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
            (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p), Real.exp (-(δ k) * (p : ℝ))) ≤
          ∑ k ∈ Finset.Icc 1 n,
            ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p : ℝ) * Real.exp (-(δ k) * (p : ℝ)) := by
      refine (Finset.sum_le_sum fun p _ ↦ ?_).trans_eq Finset.sum_comm; rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (Nat.div_le_self n p)⟩)
        (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have h_split :
        (∑ k ∈ Finset.Icc 1 n,
            ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p : ℝ) * Real.exp (-(δ k) * (p : ℝ))) =
          (∑ k ∈ Finset.Icc 1 M,
              ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p : ℝ) * Real.exp (-(δ k) * (p : ℝ))) +
            (∑ k ∈ Finset.Icc (M + 1) n,
              ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p : ℝ) * Real.exp (-(δ k) * (p : ℝ))) := by
      have h1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have h2 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have h3 : Finset.Icc (M + 1) n = Finset.Ico (M + 1) (n + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1, h2, h3]; exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hA := prime_upper_A_bound hε0 hε1 hδ₀ (by omega) (Nat.floor_le (sq_nonneg _))
      hdelta_max hlog_inv_bd
    have hB := prime_upper_B_bound hα1 (by omega) hM2 hM_half hlog4 hb_bd
    exact ⟨hn10, by linarith only [h_swap, h_split, hA, hB]⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  exact ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ (hn₀ n hn).2⟩

/-- **Inductive upper bound for the prime partition function** (Section 5, lines 520–548):
for every $\varepsilon > 0$, there exists $K > 0$ such that for all $n \in \mathbb{N}$,
$pp(n) \le K \exp\bigl((1 + \varepsilon) c f(n)\bigr)$. -/
theorem exists_primePartitionCount_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (primePartitionCount n : ℝ) ≤
        K * Real.exp ((1 + ε) * primePartitionConst * primeAuxF n) := by
  let ε' : ℝ := min ε (1 / 4)
  obtain ⟨n₀, _, hstep⟩ := prime_upper_step_bound (lt_min hε (by norm_num)) (min_le_right _ _)
  let K : ℝ := 1 + ∑ i ∈ Finset.range (n₀ + 1), (primePartitionCount i : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  have h_le_eps' :
      (primePartitionCount n : ℝ) ≤
        K * Real.exp ((1 + ε') * primePartitionConst * primeAuxF n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn_le : n ≤ n₀
      · have hmem : n ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
        have h1 := Finset.single_le_sum (f := fun i ↦ (primePartitionCount i : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hmem
        have hexp_ge1 : 1 ≤ Real.exp ((1 + ε') * primePartitionConst * primeAuxF n) := by
          rw [Real.one_le_exp_iff]
          exact mul_nonneg (mul_nonneg (by linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)])
            primePartitionConst_pos.le) (primeAuxF_nonneg _)
        exact (by linarith only [h1] : (primePartitionCount n : ℝ) ≤ K).trans
          (le_mul_of_one_le_right hK_pos.le hexp_ge1)
      · push Not at hn_le
        have hn_pos : 0 < n := by omega
        have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have hrec : (n : ℝ) * (primePartitionCount n : ℝ) =
            ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
              (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p), (primePartitionCount (n - p * k) : ℝ) := by
          exact_mod_cast primePartitionCount_recursion n
        have h_ih_sum :
            (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
                (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p), (primePartitionCount (n - p * k) : ℝ)) ≤
              K * Real.exp ((1 + ε') * primePartitionConst * primeAuxF n) *
                ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
                  (p : ℝ) * ∑ k ∈ Finset.Icc 1 (n / p),
                    Real.exp (-((1 + ε') * primePartitionConst * (k : ℝ) *
                      primeAuxFDeriv (n : ℝ)) * (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          have h_in : (∑ k ∈ Finset.Icc 1 (n / p), (primePartitionCount (n - p * k) : ℝ)) ≤
              (K * Real.exp ((1 + ε') * primePartitionConst * primeAuxF n)) *
                ∑ k ∈ Finset.Icc 1 (n / p),
                  Real.exp (-((1 + ε') * primePartitionConst * (k : ℝ) *
                    primeAuxFDeriv (n : ℝ)) * (p : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hpk_le : p * k ≤ n := (Nat.mul_le_mul_left p hk.2).trans (Nat.mul_div_le n p)
            have hf_le : primeAuxF ((n - p * k : ℕ) : ℝ) ≤
                primeAuxF (n : ℝ) - ((p * k : ℕ) : ℝ) * primeAuxFDeriv (n : ℝ) := by
              rcases eq_or_lt_of_le hpk_le with hpk_eq | hpk_lt
              · rw [show n - p * k = 0 by omega, Nat.cast_zero, primeAuxF_zero, hpk_eq]
                exact primeAuxF_sub_mul_primeAuxFDeriv_nonneg (by omega)
              · rw [Nat.cast_sub hpk_le]
                have hpk1 : ((p * k : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
                  have h1 : ((p * k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
                    exact_mod_cast (by omega : p * k + 1 ≤ n)
                  push_cast at h1 ⊢; linarith
                exact primeAuxF_sub_le (Nat.cast_nonneg _) hpk1
            have hexp_le :
                Real.exp ((1 + ε') * primePartitionConst * primeAuxF ((n - p * k : ℕ) : ℝ)) ≤
                  Real.exp ((1 + ε') * primePartitionConst * primeAuxF (n : ℝ)) *
                    Real.exp (-((1 + ε') * primePartitionConst * (k : ℝ) *
                      primeAuxFDeriv (n : ℝ)) * (p : ℝ)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have hnn : 0 ≤ (1 + ε') * primePartitionConst :=
                mul_nonneg (by linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)])
                  primePartitionConst_pos.le
              refine (mul_le_mul_of_nonneg_left hf_le hnn).trans_eq ?_; push_cast; ring
            have h_ih := ih (n - p * k) (Nat.sub_lt hn_pos (Nat.mul_pos (by omega) hk.1))
            refine h_ih.trans ((mul_le_mul_of_nonneg_left hexp_le hK_pos.le).trans_eq ?_); ring
          exact (mul_le_mul_of_nonneg_left h_in (Nat.cast_nonneg _)).trans_eq (by ring)
        have h_final : (n : ℝ) * (primePartitionCount n : ℝ) ≤
            (n : ℝ) * (K * Real.exp ((1 + ε') * primePartitionConst * primeAuxF n)) := by
          have h1 : (n : ℝ) * (primePartitionCount n : ℝ) ≤
              K * Real.exp ((1 + ε') * primePartitionConst * primeAuxF n) * (n : ℝ) :=
            (hrec.symm ▸ h_ih_sum).trans
              (mul_le_mul_of_nonneg_left (hstep n hn_le.le) (by positivity))
          exact h1.trans_eq (mul_comm _ _)
        exact le_of_mul_le_mul_left h_final hn_real_pos
  have hexp_eps :
      Real.exp ((1 + ε') * primePartitionConst * primeAuxF n) ≤
        Real.exp ((1 + ε) * primePartitionConst * primeAuxF n) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn := mul_nonneg primePartitionConst_pos.le (primeAuxF_nonneg (n : ℝ))
    nlinarith only [hnn, min_le_left ε (1 / 4)]
  exact h_le_eps'.trans (mul_le_mul_of_nonneg_left hexp_eps hK_pos.le)


end Papers.arxiv_2606_06068
