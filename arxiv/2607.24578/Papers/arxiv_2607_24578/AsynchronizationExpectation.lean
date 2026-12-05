module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.AsynchronizationAnalysis

/-!
# Decoding-Time Expectations, Convolution Additivity, and Block-Probability Bridges

Formalizes the closed-form expectation identities for Bob's full-rank decoding time $T$ and
Alice's stopping time $T' = T + T_{\mathrm{ack}}$ (Section IV, Theorem 1, Corollary 1, and
Section V-B), together with exact infinite-series bridges between the finite-horizon stochastic
block law `blockProb` and the unconditional asynchronization probability `asyncProbExact`
(Section IV, Theorem 2) of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via
Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard Lean axioms.

## Main declarations

* `hasSum_negBinom_shift`, `hasSum_mul_negBinom`: unit normalization and first moment
  $M / P_{\mathrm{B}}$ of the shifted negative-binomial reception law.
* `hasSum_mul_bobAckTimePmf`, `summable_mul_bobAckTimePmf`, `tsum_mul_bobAckTimePmf`: exact
  expectation $\mathbb{E}[T] = \frac{N + \delta_N}{P_{\mathrm{B}}}$ of Bob's full-rank decoding
  time for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$.
* `hasSum_mul_aliceStopDist`, `hasSum_mul_aliceStopDist_bobAckTimePmf`,
  `summable_mul_aliceStopDist_bobAckTimePmf`, `tsum_mul_aliceStopDist_bobAckTimePmf`:
  first-moment additivity under discrete convolution and exact expectation
  $\mathbb{E}[T'] = \frac{N + \delta_N}{P_{\mathrm{B}}} + \mathbb{E}[T_{\mathrm{ack}}]$.
* `blockProb_bobDecodeEvent_and_mem_add_notMem`, `tsum_fAck_mul_blockProb_eq_asyncProbExact`,
  `tsum_delay_rank_blockProb_eq_asyncProbExact`, `hasSum_delay_rank_blockProb_one`: partition of
  Bob's decoding event by Eve's row space, exact equivalence between `blockProb`-averaged
  asynchronization series and `asyncProbExact`, and unit normalization of the delay-rank-state
  block PMF on $\mathbb{N}^3 \times \mathrm{Bool}$.

## Source correspondence

* Section IV, Theorem 1 (`\label{eq:Bob_Ack_time_pdf}`), `\label{eq:T_prime_pdf}`, Corollary 1
  (`\label{Theorem:T_asy}`), and Section V-B: `hasSum_negBinom_shift`, `hasSum_mul_negBinom`,
  `hasSum_mul_bobAckTimePmf`, `summable_mul_bobAckTimePmf`, `tsum_mul_bobAckTimePmf`,
  `hasSum_mul_aliceStopDist`, `hasSum_mul_aliceStopDist_bobAckTimePmf`,
  `summable_mul_aliceStopDist_bobAckTimePmf`, `tsum_mul_aliceStopDist_bobAckTimePmf`.
* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`) and
  Appendix D (`\label{appendix:P_asy}`): `blockProb_bobDecodeEvent_and_mem_add_notMem`,
  `tsum_fAck_mul_blockProb_eq_asyncProbExact`, `tsum_delay_rank_blockProb_eq_asyncProbExact`,
  `hasSum_delay_rank_blockProb_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Filter
open scoped BigOperators ENNReal

/-! ### 1. Negative-Binomial Normalization and First Moment -/

section NegBinomExpectation

private def rangeSigmaEquivProd : (Σ n : ℕ, Finset.range (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun x :=
    ⟨x.1 + x.2, ⟨x.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right x.1 x.2))⟩⟩
  left_inv := by
    rintro ⟨n, ⟨u, hu⟩⟩
    have hu_le : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    ext
    · dsimp
      exact Nat.add_sub_of_le hu_le
    · simp
  right_inv := by
    rintro ⟨u, v⟩
    ext <;> simp

private lemma hasSum_aliceStopDist_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (aliceStopDist f g) (a * b) := by
  have hprod : HasSum (fun x : ℕ × ℕ ↦ f x.1 * g x.2) (a * b) :=
    hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)
  have hsig :
      HasSum ((fun x : ℕ × ℕ ↦ f x.1 * g x.2) ∘ rangeSigmaEquivProd) (a * b) :=
    (Equiv.hasSum_iff rangeSigmaEquivProd).mpr hprod
  refine hsig.sigma fun t ↦ ?_
  have hfin := hasSum_fintype fun c : Finset.range (t + 1) ↦
    ((fun x : ℕ × ℕ ↦ f x.1 * g x.2) ∘ rangeSigmaEquivProd) ⟨t, c⟩
  convert hfin using 1
  dsimp only [Function.comp_apply, rangeSigmaEquivProd, Equiv.coe_fn_mk]
  rw [Finset.sum_coe_sort (Finset.range (t + 1)) (fun u ↦ f u * g (t - u)),
    aliceStopDist_def]

private lemma hockeyStick_choose (M j : ℕ) :
    ∑ u ∈ Finset.range (j + 1), (M + u).choose M = (M + 1 + j).choose (M + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : M + (j + 1) = M + 1 + j := by omega
    have h2 : M + 1 + (j + 1) = (M + 1 + j) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Unit normalization of the shifted negative-binomial distribution for $M \in \mathbb{N}$ and
$P_{\mathrm{B}} \in (0, 1]$:
$\sum_{j=0}^\infty \binom{M + j}{M} P_{\mathrm{B}}^{M+1} (1 - P_{\mathrm{B}})^j = 1$. -/
theorem hasSum_negBinom_shift (M : ℕ) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    HasSum (fun j : ℕ ↦ ((M + j).choose M : ℝ) * pB ^ (M + 1) * (1 - pB) ^ j) 1 := by
  have hpB_pos : 0 < pB := hpB.1
  have h1pB_nn : 0 ≤ 1 - pB := sub_nonneg.mpr hpB.2
  have h1pB_lt : 1 - pB < 1 := by linarith
  have hbase : HasSum (fun j : ℕ ↦ pB * (1 - pB) ^ j) 1 := by
    have hgeom := (hasSum_geometric_of_lt_one h1pB_nn h1pB_lt).mul_left pB
    have hval : pB * (1 - (1 - pB))⁻¹ = 1 := by
      have hsub : 1 - (1 - pB) = pB := by ring
      rw [hsub, mul_inv_cancel₀ hpB_pos.ne']
    rwa [hval] at hgeom
  induction M with
  | zero =>
    simpa using hbase
  | succ M ih =>
    let fM : ℕ → ℝ := fun j ↦ ((M + j).choose M : ℝ) * pB ^ (M + 1) * (1 - pB) ^ j
    let f0 : ℕ → ℝ := fun j ↦ pB * (1 - pB) ^ j
    have hfM0 : ∀ j, 0 ≤ fM j := fun j ↦ by
      dsimp [fM]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpB_pos.le _))
        (pow_nonneg h1pB_nn _)
    have hf00 : ∀ j, 0 ≤ f0 j := fun j ↦ by
      dsimp [f0]
      exact mul_nonneg hpB_pos.le (pow_nonneg h1pB_nn _)
    have hconv := hasSum_aliceStopDist_of_nonneg ih hbase hfM0 hf00
    rw [mul_one] at hconv
    refine hconv.congr_fun fun j ↦ ?_
    rw [aliceStopDist_def]
    have hterm : ∀ u ∈ Finset.range (j + 1),
        fM u * f0 (j - u) =
          ((M + u).choose M : ℝ) * (pB ^ (M + 2) * (1 - pB) ^ j) := by
      intro u hu
      have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      dsimp only [fM, f0]
      have hp1 : pB ^ (M + 1) * pB = pB ^ (M + 2) := by
        rw [← pow_succ]
      have hp2 : (1 - pB) ^ u * (1 - pB) ^ (j - u) = (1 - pB) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le huj]
      calc
        ((M + u).choose M : ℝ) * pB ^ (M + 1) * (1 - pB) ^ u * (pB * (1 - pB) ^ (j - u))
          = ((M + u).choose M : ℝ) * ((pB ^ (M + 1) * pB) *
              ((1 - pB) ^ u * (1 - pB) ^ (j - u))) := by ring
        _ = ((M + u).choose M : ℝ) * (pB ^ (M + 2) * (1 - pB) ^ j) := by rw [hp1, hp2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hstick : (∑ u ∈ Finset.range (j + 1), ((M + u).choose M : ℝ)) =
        ((M + 1 + j).choose (M + 1) : ℝ) := by
      exact_mod_cast hockeyStick_choose M j
    rw [hstick]
    ring

/-- First moment $M / P_{\mathrm{B}}$ of the negative-binomial reception distribution
$\binom{T-1}{M-1} P_{\mathrm{B}}^{M-1} (1 - P_{\mathrm{B}})^{T - M} P_{\mathrm{B}}$ over
$T \ge M$ for $1 \le M$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem hasSum_mul_negBinom {M : ℕ} (hM : 1 ≤ M) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    HasSum
      (fun T : ℕ ↦
        if M ≤ T then
          (T : ℝ) *
            (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) * pB)
        else 0)
      ((M : ℝ) / pB) := by
  let g : ℕ → ℝ := fun T ↦
    if M ≤ T then
      (T : ℝ) * (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) * pB)
    else 0
  have hshift : HasSum (fun j : ℕ ↦ g (M + j)) ((M : ℝ) / pB) := by
    have hmul := (hasSum_negBinom_shift M hpB).mul_left ((M : ℝ) / pB)
    rw [mul_one] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [ite_eq_left (Nat.le_add_right M j)]
    have hsub1 : M + j - 1 = (M - 1) + j := by omega
    have hsubM : M + j - M = j := Nat.add_sub_cancel_left M j
    have hchoose_nat : (M + j) * (M - 1 + j).choose (M - 1) = (M + j).choose M * M := by
      have h := Nat.add_one_mul_choose_eq (M - 1 + j) (M - 1)
      have h1 : M - 1 + j + 1 = M + j := by omega
      have h2 : M - 1 + 1 = M := Nat.sub_add_cancel hM
      rwa [h1, h2] at h
    have hchoose : ((M + j : ℕ) : ℝ) * (((M + j - 1).choose (M - 1) : ℕ) : ℝ) =
        ((M + j).choose M : ℝ) * (M : ℝ) := by
      rw [hsub1]
      exact_mod_cast hchoose_nat
    have hpB_pow1 : pB ^ (M - 1) * pB = pB ^ M := by
      conv_rhs => rw [← Nat.sub_add_cancel hM, pow_succ]
    have hpB_pow2 : pB ^ (M + 1) = pB * pB ^ M := by rw [pow_succ']
    rw [hsubM]
    symm
    calc
      ((M : ℝ) / pB) * (((M + j).choose M : ℝ) * pB ^ (M + 1) * (1 - pB) ^ j)
        = ((M + j).choose M : ℝ) * (M : ℝ) * (pB ^ (M + 1) / pB) * (1 - pB) ^ j := by ring
      _ = (((M + j : ℕ) : ℝ) * (((M + j - 1).choose (M - 1) : ℕ) : ℝ)) *
            (pB ^ (M - 1) * pB) * (1 - pB) ^ j := by
          rw [hchoose, hpB_pow2, mul_div_cancel_left₀ _ hpB.1.ne', hpB_pow1]
      _ = ((M + j : ℕ) : ℝ) *
            (((M + j - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ j * pB) := by
          push_cast
          ring
  refine (Function.Injective.hasSum_iff (f := g) (g := fun j : ℕ ↦ M + j)
    (fun _ _ h ↦ Nat.add_left_cancel h) ?_).mp hshift
  intro T hT
  have hlt : T < M := by
    by_contra hge
    have hMT : M ≤ T := Nat.le_of_not_lt hge
    exact hT ⟨T - M, Nat.add_sub_of_le hMT⟩
  dsimp only [g]
  exact ite_eq_right (Nat.not_le.mpr hlt)

end NegBinomExpectation

/-! ### 2. Bob's Exact Decoding-Time Expectation -/

section BobDecodingExpectation

private lemma bobAckTimePmf_eq_sum_joint {N : ℕ} (hN : 1 ≤ N) (pB : ℝ) (T : ℕ) :
    bobAckTimePmf N pB T = ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M := by
  rw [bobAckTimePmf_def]
  by_cases hNT : N ≤ T
  · rw [ite_eq_left ⟨hN, hNT⟩]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    exact bobF1Exact_mul_bobF2_mul_bobF3 (le_trans hN (Finset.mem_Icc.mp hM).1) N T pB
  · rw [ite_eq_right (fun h ↦ hNT h.2), Finset.Icc_eq_empty hNT, Finset.sum_empty]

private lemma hasSum_of_ennreal_tsum_eq {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hs0 : 0 ≤ s)
    (heq : ∑' x : α, ENNReal.ofReal (f x) = ENNReal.ofReal s) :
    HasSum f s := by
  have hbound : ∀ u : Finset α, ∑ x ∈ u, f x ≤ s := by
    intro u
    rw [← ENNReal.ofReal_le_ofReal_iff hs0,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf0 x, ← heq]
    exact sum_le_tsum u
  have hsum : Summable f := summable_of_sum_le (fun x ↦ hf0 x) hbound
  have hts : ∑' x : α, f x = s := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf0) hs0,
      ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
    exact heq
  exact hts ▸ hsum.hasSum

/-- Exact expected full-rank decoding time of Bob:
$\sum_{T=0}^\infty T f_{\mathrm{B}}^{\mathrm{exact}}(T) = \frac{N + \delta_N}{P_{\mathrm{B}}}$
for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem hasSum_mul_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    HasSum (fun T : ℕ ↦ (T : ℝ) * bobAckTimePmf N pB T)
      (((N : ℝ) + erdosBorweinPartial N) / pB) := by
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  let g : ℕ → ℕ → ℝ := fun T M ↦
    if N ≤ M ∧ M ≤ T then (T : ℝ) * bobJointRankPmf N pB T M else 0
  have hg0 : ∀ T M, 0 ≤ g T M := fun T M ↦ by
    dsimp [g]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg T) (bobJointRankPmf_nonneg N T M hpB_Icc)
    · exact le_rfl
  have hrow : ∀ T : ℕ,
      ∑' M : ℕ, ENNReal.ofReal (g T M) = ENNReal.ofReal ((T : ℝ) * bobAckTimePmf N pB T) := by
    intro T
    rw [tsum_eq_sum (s := Finset.Icc N T) fun M hM ↦ by
      have hnot : ¬ (N ≤ M ∧ M ≤ T) := by simpa [Finset.mem_Icc] using hM
      simp [g, hnot]]
    have hcongr :
        (∑ M ∈ Finset.Icc N T, ENNReal.ofReal (g T M)) =
          ∑ M ∈ Finset.Icc N T, ENNReal.ofReal ((T : ℝ) * bobJointRankPmf N pB T M) := by
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      simp [g, Finset.mem_Icc.mp hM]
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun M _ ↦
        mul_nonneg (Nat.cast_nonneg T) (bobJointRankPmf_nonneg N T M hpB_Icc),
      bobAckTimePmf_eq_sum_joint hN pB T, Finset.mul_sum]
  let h : ℕ → ℝ := fun M ↦
    if N ≤ M then ((M : ℝ) * (rankProbPsi (M - 1) N (N - 1) * (1 / 2))) / pB else 0
  have hh0 : ∀ M, 0 ≤ h M := fun M ↦ by
    dsimp [h]
    split_ifs
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg M)
        (mul_nonneg (rankProbPsi_nonneg _ _ _) (by norm_num))) hpB.1.le
    · exact le_rfl
  have hcol : ∀ M : ℕ, ∑' T : ℕ, ENNReal.ofReal (g T M) = ENNReal.ofReal (h M) := by
    intro M
    by_cases hNM : N ≤ M
    · have hM1 : 1 ≤ M := le_trans hN hNM
      let c : ℝ := rankProbPsi (M - 1) N (N - 1) * (1 / 2)
      have hcol_has : HasSum (fun T : ℕ ↦ g T M) (c * ((M : ℝ) / pB)) := by
        have hmul := (hasSum_mul_negBinom hM1 hpB).mul_left c
        refine hmul.congr_fun fun T ↦ ?_
        dsimp only [g, c]
        by_cases hMT : M ≤ T
        · have hNT : N ≤ M ∧ M ≤ T := ⟨hNM, hMT⟩
          rw [ite_eq_left hNT, ite_eq_left hMT, bobJointRankPmf_def]
          ring
        · have hnot : ¬ (N ≤ M ∧ M ≤ T) := fun hp ↦ hMT hp.2
          rw [ite_eq_right hnot, ite_eq_right hMT, mul_zero]
      have hc_val : c * ((M : ℝ) / pB) = h M := by
        dsimp only [h, c]
        rw [ite_eq_left hNM]
        ring
      rw [hc_val] at hcol_has
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun T ↦ hg0 T M) hcol_has.summable,
        hcol_has.tsum_eq]
    · have hz : ∀ T : ℕ, ENNReal.ofReal (g T M) = 0 := fun T ↦ by
        have hnot : ¬ (N ≤ M ∧ M ≤ T) := fun hp ↦ hNM hp.1
        simp [g, hnot]
      simp_rw [hz, tsum_zero]
      simp [h, hNM]
  have hh_has : HasSum h (((N : ℝ) + erdosBorweinPartial N) / pB) := by
    have hmul := (hasSum_mul_rankProbPsi_diag hN).mul_right pB⁻¹
    rw [div_eq_mul_inv]
    refine hmul.congr_fun fun M ↦ ?_
    dsimp only [h]
    split_ifs with hNM
    · rw [div_eq_mul_inv]
    · rw [zero_mul]
  have henn :
      ∑' T : ℕ, ENNReal.ofReal ((T : ℝ) * bobAckTimePmf N pB T) =
        ENNReal.ofReal (((N : ℝ) + erdosBorweinPartial N) / pB) := by
    simp_rw [← hrow]
    rw [tsum_comm]
    simp_rw [hcol]
    rw [← ENNReal.ofReal_tsum_of_nonneg hh0 hh_has.summable, hh_has.tsum_eq]
  have hS_nn : 0 ≤ ((N : ℝ) + erdosBorweinPartial N) / pB :=
    div_nonneg (add_nonneg (Nat.cast_nonneg N) (erdosBorweinPartial_nonneg N)) hpB.1.le
  exact hasSum_of_ennreal_tsum_eq
    (fun T ↦ mul_nonneg (Nat.cast_nonneg T) (bobAckTimePmf_nonneg N T hpB_Icc)) hS_nn henn

/-- Summability of $T \mapsto T f_{\mathrm{B}}^{\mathrm{exact}}(T)$ for $1 \le N$ and
$P_{\mathrm{B}} \in (0, 1]$. -/
theorem summable_mul_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    Summable (fun T : ℕ ↦ (T : ℝ) * bobAckTimePmf N pB T) :=
  (hasSum_mul_bobAckTimePmf hN hpB).summable

/-- Exact expectation identity
$\sum_{T=0}^\infty T f_{\mathrm{B}}^{\mathrm{exact}}(T) = \frac{N + \delta_N}{P_{\mathrm{B}}}$
for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem tsum_mul_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    ∑' T : ℕ, (T : ℝ) * bobAckTimePmf N pB T = ((N : ℝ) + erdosBorweinPartial N) / pB :=
  (hasSum_mul_bobAckTimePmf hN hpB).tsum_eq

end BobDecodingExpectation

/-! ### 3. Convolution Mean Additivity for Alice's Stopping Time -/

section ConvolutionExpectation

/-- Mean additivity under discrete convolution of nonnegative PMFs: if $f, g : \mathbb{N} \to
\mathbb{R}_{\ge 0}$ satisfy $\sum f = \sum g = 1$ with finite first moments $\mu_f, \mu_g$, then
$\sum_{t=0}^\infty t (f * g)(t) = \mu_f + \mu_g$. -/
theorem hasSum_mul_aliceStopDist {f g : ℕ → ℝ} {μf μg : ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf1 : HasSum f 1) (hg1 : HasSum g 1)
    (hfm : HasSum (fun n : ℕ ↦ (n : ℝ) * f n) μf)
    (hgm : HasSum (fun n : ℕ ↦ (n : ℝ) * g n) μg) :
    HasSum (fun t : ℕ ↦ (t : ℝ) * aliceStopDist f g t) (μf + μg) := by
  have h1 := hasSum_aliceStopDist_of_nonneg hfm hg1
    (fun n : ℕ ↦ mul_nonneg (Nat.cast_nonneg n) (hf0 n)) hg0
  have h2 := hasSum_aliceStopDist_of_nonneg hf1 hgm
    hf0 (fun n : ℕ ↦ mul_nonneg (Nat.cast_nonneg n) (hg0 n))
  rw [mul_one] at h1
  rw [one_mul] at h2
  refine (h1.add h2).congr_fun fun t ↦ ?_
  simp_rw [aliceStopDist_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hut : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have ht : (t : ℝ) = (u : ℝ) + ((t - u : ℕ) : ℝ) := by
    have hnat : t = u + (t - u) := (Nat.add_sub_of_le hut).symm
    exact_mod_cast hnat
  rw [ht]
  ring

/-- Exact expected Alice stopping time $\mathbb{E}[T'] = \frac{N + \delta_N}{P_{\mathrm{B}}} +
\mathbb{E}[T_{\mathrm{ack}}]$ for $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$, and any integrable
ACK-delay PMF $f_{\mathrm{ACK}}$. -/
theorem hasSum_mul_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) :
    HasSum (fun t : ℕ ↦ (t : ℝ) * aliceStopDist (bobAckTimePmf N pB) fAck t)
      (((N : ℝ) + erdosBorweinPartial N) / pB + ∑' d : ℕ, (d : ℝ) * fAck d) :=
  hasSum_mul_aliceStopDist
    (fun T ↦ bobAckTimePmf_nonneg N T ⟨hpB.1.le, hpB.2⟩) hfAck0
    (hasSum_bobAckTimePmf hN hpB) hfAck1
    (hasSum_mul_bobAckTimePmf hN hpB) hfAck_sum.hasSum

/-- Summability of $t \mapsto t f_{\mathrm{A}}(t)$ for
$f_{\mathrm{A}} = f_{\mathrm{B}}^{\mathrm{exact}} * f_{\mathrm{ACK}}$. -/
theorem summable_mul_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) :
    Summable (fun t : ℕ ↦ (t : ℝ) * aliceStopDist (bobAckTimePmf N pB) fAck t) :=
  (hasSum_mul_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1 hfAck_sum).summable

/-- Exact expectation identity
$\sum_{t=0}^\infty t (f_{\mathrm{B}}^{\mathrm{exact}} * f_{\mathrm{ACK}})(t) =
\frac{N + \delta_N}{P_{\mathrm{B}}} + \sum_{d=0}^\infty d f_{\mathrm{ACK}}(d)$. -/
theorem tsum_mul_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) :
    ∑' t : ℕ, (t : ℝ) * aliceStopDist (bobAckTimePmf N pB) fAck t =
      ((N : ℝ) + erdosBorweinPartial N) / pB + ∑' d : ℕ, (d : ℝ) * fAck d :=
  (hasSum_mul_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1 hfAck_sum).tsum_eq

end ConvolutionExpectation

/-! ### 4. Stochastic `blockProb` to `asyncProbExact` and Delay-Rank PMF Bridges -/

section BlockProbabilityBridges

/-- Partition of Bob's $(T, M)$ full-rank decoding event by Eve's row-space membership: for every
$1 \le N \le T \le T'$, $M \in [N, T]$, and $s \in \mathbb{F}_2^N$,
$\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap \{s \notin \mathrm{row}(A_{\mathrm{E}})\}) +
\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap \{s \in \mathrm{row}(A_{\mathrm{E}})\}) =
f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)$. -/
theorem blockProb_bobDecodeEvent_and_mem_add_notMem {N T T' M : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') (pB pE : ℝ) (hM : M ∈ Finset.Icc N T)
    (s : Fin N → ZMod 2) :
    blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} +
      blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∈ eveRowSpace ω.2.1 ω.2.2} =
      bobJointRankPmf N pB T M := by
  classical
  rw [blockProb_def, blockProb_def, ← Finset.sum_add_distrib]
  have hpoint :
      ∀ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
        {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}.indicator
            (blockOutcomeWeight N T' pB pE) ω +
          {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∈ eveRowSpace ω.2.1 ω.2.2}.indicator
            (blockOutcomeWeight N T' pB pE) ω =
          {ω | bobDecodeEvent T M ω.1 ω.2.2}.indicator
            (blockOutcomeWeight N T' pB pE) ω := by
    intro ω
    by_cases h1 : bobDecodeEvent T M ω.1 ω.2.2 <;>
      by_cases h2 : s ∈ eveRowSpace ω.2.1 ω.2.2 <;> simp [h1, h2]
  simp_rw [hpoint, ← blockProb_def]
  exact blockProb_bobDecodeEvent hN hNT hTT' pB pE hM

/-- Infinite-series bridge from the stochastic block probability `blockProb` to `asyncProbExact`:
for every $1 \le N$ and nonzero $s \in \mathbb{F}_2^N \setminus \{0\}$, summing
$f_{\mathrm{ACK}}(T' - T) \mathbb{P}((\exists M \in [N, T], \mathcal{E}_{\mathrm{B}}(T, M))
\cap \{s \notin \mathrm{row}(A_{\mathrm{E}})\})$ over $N \le T \le T'$ equals
`asyncProbExact N pB pE fAck`. -/
theorem tsum_fAck_mul_blockProb_eq_asyncProbExact {N : ℕ} (hN : 1 ≤ N) (pB pE : ℝ)
    (fAck : ℕ → ℝ) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    (∑' T' : ℕ, ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
      blockProb N T' pB pE
        {ω | (∃ M ∈ Finset.Icc N T, bobDecodeEvent T M ω.1 ω.2.2) ∧
          s ∉ eveRowSpace ω.2.1 ω.2.2}) =
      asyncProbExact N pB pE fAck := by
  classical
  rw [asyncProbExact_def]
  refine tsum_congr fun T' ↦ Finset.sum_congr rfl fun T hT ↦ ?_
  have hT_mem := Finset.mem_Icc.mp hT
  congr 1
  let E_all : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :=
    {ω | (∃ M ∈ Finset.Icc N T, bobDecodeEvent T M ω.1 ω.2.2) ∧
      s ∉ eveRowSpace ω.2.1 ω.2.2}
  let E_m (M : ℕ) :
      Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :=
    {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
  have hpoint :
      ∀ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
        E_all.indicator (blockOutcomeWeight N T' pB pE) ω =
          ∑ M ∈ Finset.Icc N T, (E_m M).indicator (blockOutcomeWeight N T' pB pE) ω := by
    intro ω
    by_cases hω : ω ∈ E_all
    · have hω' := hω
      dsimp only [E_all, Set.mem_ofPred_eq] at hω'
      rcases hω' with ⟨⟨M₀, hM₀, hdec₀⟩, hns⟩
      have hmem₀ : ω ∈ E_m M₀ := ⟨hdec₀, hns⟩
      rw [Set.indicator_of_mem hω, Finset.sum_eq_single M₀]
      · exact (Set.indicator_of_mem hmem₀ _).symm
      · intro M hM hne
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        dsimp only [E_m, Set.mem_ofPred_eq] at hm
        exact hne ((bobDecodeEvent_eq_of_and hN hT hM₀ hT hM hdec₀ hm.1).2.symm)
      · intro hnot
        exact False.elim (hnot hM₀)
    · rw [Set.indicator_of_notMem hω]
      symm
      refine Finset.sum_eq_zero fun M hM ↦ ?_
      refine Set.indicator_of_notMem (fun hm ↦ hω ?_) _
      dsimp only [E_m, Set.mem_ofPred_eq] at hm
      exact ⟨⟨M, hM, hm.1⟩, hm.2⟩
  change blockProb N T' pB pE E_all = _
  rw [blockProb_def]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [← blockProb_def N T' pB pE (E_m M),
    blockProb_bobDecodeEvent_and_notMem_eveRowSpace hN hT_mem.1 hT_mem.2 pB pE hM hs]

private lemma hasSum_delay_rank_bobJointRankPmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) :
    HasSum
      (fun x : ℕ × ℕ × ℕ ↦
        if N ≤ x.2.1 ∧ x.2.2 ∈ Finset.Icc N x.2.1 then
          fAck x.1 * bobJointRankPmf N pB x.2.1 x.2.2
        else 0)
      1 := by
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  let K : ℕ × ℕ → ℝ := fun p ↦
    if N ≤ p.1 ∧ p.2 ∈ Finset.Icc N p.1 then bobJointRankPmf N pB p.1 p.2 else 0
  have hK0 : ∀ p, 0 ≤ K p := fun p ↦ by
    dsimp [K]
    split_ifs
    · exact bobJointRankPmf_nonneg N p.1 p.2 hpB_Icc
    · exact le_rfl
  have henn_K : ∑' p : ℕ × ℕ, ENNReal.ofReal (K p) = ENNReal.ofReal 1 := by
    rw [tsum_prod']
    have hinner : ∀ T : ℕ,
        ∑' M : ℕ, ENNReal.ofReal (K (T, M)) =
          ENNReal.ofReal (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) := by
      intro T
      by_cases hNT : N ≤ T
      · rw [tsum_eq_sum (s := Finset.Icc N T) fun M hM ↦ by
          have hnot : ¬ (N ≤ T ∧ M ∈ Finset.Icc N T) := fun hp ↦ hM hp.2
          dsimp only [K]
          rw [ite_eq_right hnot, ENNReal.ofReal_zero]]
        have hcongr :
            (∑ M ∈ Finset.Icc N T, ENNReal.ofReal (K (T, M))) =
              ∑ M ∈ Finset.Icc N T, ENNReal.ofReal (bobJointRankPmf N pB T M) := by
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          dsimp only [K]
          rw [ite_eq_left ⟨hNT, hM⟩]
        rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun M _ ↦
          bobJointRankPmf_nonneg N T M hpB_Icc]
      · have hz : ∀ M : ℕ, ENNReal.ofReal (K (T, M)) = 0 := fun M ↦ by
          have hnot : ¬ (N ≤ T ∧ M ∈ Finset.Icc N T) := fun hp ↦ hNT hp.1
          dsimp only [K]
          rw [ite_eq_right hnot, ENNReal.ofReal_zero]
        simp_rw [hz, tsum_zero]
        rw [Finset.Icc_eq_empty hNT, Finset.sum_empty, ENNReal.ofReal_zero]
    simp_rw [hinner]
    have hjb := hasSum_bobJointRankPmf hN hpB
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun T ↦ Finset.sum_nonneg fun M _ ↦ bobJointRankPmf_nonneg N T M hpB_Icc)
        hjb.summable,
      hjb.tsum_eq]
  have hK : HasSum K 1 := hasSum_of_ennreal_tsum_eq hK0 zero_le_one henn_K
  have hprod := hfAck1.mul hK (hfAck1.summable.mul_of_nonneg hK.summable hfAck0 hK0)
  rw [one_mul] at hprod
  refine hprod.congr_fun fun x ↦ ?_
  dsimp only [K]
  split_ifs <;> simp

/-- Unit normalization of the joint delay-rank-state block PMF on $\mathbb{N}^3 \times
\mathrm{Bool}$ formed by sampling $d \sim f_{\mathrm{ACK}}$, $(T, M)$ and Eve's row-space event
from `blockProb N (T + d) pB pE`, for any $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$,
$P_{\mathrm{E}} \in [0, 1]$, ACK PMF $f_{\mathrm{ACK}}$, and $s \in \mathbb{F}_2^N$. -/
theorem hasSum_delay_rank_blockProb_one {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) (s : Fin N → ZMod 2) :
    HasSum
      (fun x : ℕ × ℕ × ℕ × Bool ↦
        if N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1 then
          fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
            {ω | bobDecodeEvent x.2.1 x.2.2.1 ω.1 ω.2.2 ∧
              (if x.2.2.2 then s ∉ eveRowSpace ω.2.1 ω.2.2
               else s ∈ eveRowSpace ω.2.1 ω.2.2)}
        else 0)
      1 := by
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  let G : ℕ × ℕ × ℕ × Bool → ℝ := fun x ↦
    if N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1 then
      fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
        {ω | bobDecodeEvent x.2.1 x.2.2.1 ω.1 ω.2.2 ∧
          (if x.2.2.2 then s ∉ eveRowSpace ω.2.1 ω.2.2
           else s ∈ eveRowSpace ω.2.1 ω.2.2)}
    else 0
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ by
    dsimp [G]
    by_cases hx : N ≤ x.2.1 ∧ x.2.2.1 ∈ Finset.Icc N x.2.1
    · rw [ite_eq_left hx]
      exact mul_nonneg (hfAck0 x.1) (blockProb_nonneg hpB_Icc hpE _)
    · rw [ite_eq_right hx]
  let e : (ℕ × ℕ × ℕ) × Bool ≃ ℕ × ℕ × ℕ × Bool :=
    { toFun := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)
      invFun := fun q ↦ ((q.1, q.2.1, q.2.2.1), q.2.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have henn : ∑' x : ℕ × ℕ × ℕ × Bool, ENNReal.ofReal (G x) = ENNReal.ofReal 1 := by
    rw [← Equiv.tsum_eq e (fun x ↦ ENNReal.ofReal (G x)), tsum_prod']
    have hinner : ∀ y : ℕ × ℕ × ℕ,
        (∑' b : Bool, ENNReal.ofReal (G (e (y, b)))) =
          ENNReal.ofReal
            (if N ≤ y.2.1 ∧ y.2.2 ∈ Finset.Icc N y.2.1 then
              fAck y.1 * bobJointRankPmf N pB y.2.1 y.2.2
            else 0) := by
      intro y
      rw [tsum_fintype, Fintype.sum_bool]
      dsimp only [e, Equiv.coe_fn_mk, G]
      by_cases hy : N ≤ y.2.1 ∧ y.2.2 ∈ Finset.Icc N y.2.1
      · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add
            (mul_nonneg (hfAck0 y.1) (blockProb_nonneg hpB_Icc hpE _))
            (mul_nonneg (hfAck0 y.1) (blockProb_nonneg hpB_Icc hpE _)),
          ← mul_add,
          blockProb_bobDecodeEvent_and_mem_add_notMem hN hy.1 (Nat.le_add_right y.2.1 y.1)
            pB pE hy.2 s]
      · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy, ENNReal.ofReal_zero, add_zero]
    simp_rw [hinner]
    have hhas := hasSum_delay_rank_bobJointRankPmf hN hpB hfAck0 hfAck1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by
        split_ifs
        · exact mul_nonneg (hfAck0 y.1) (bobJointRankPmf_nonneg N y.2.1 y.2.2 hpB_Icc)
        · exact le_rfl) hhas.summable,
      hhas.tsum_eq]
  exact hasSum_of_ennreal_tsum_eq hG0 zero_le_one henn

private def diffLeftSigmaEquivProd : (Σ T' : ℕ, Finset.range (T' + 1)) ≃ ℕ × ℕ where
  toFun p := (p.1 - p.2.1, p.2.1)
  invFun x :=
    ⟨x.2 + x.1, ⟨x.2, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right x.2 x.1))⟩⟩
  left_inv := by
    rintro ⟨T', ⟨T, hT⟩⟩
    have hTT' : T ≤ T' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
    ext
    · dsimp
      exact Nat.add_sub_of_le hTT'
    · simp
  right_inv := by
    rintro ⟨d, T⟩
    ext <;> simp

private def delaySigmaEquiv : (Σ T' : ℕ, Finset.range (T' + 1) × ℕ) ≃ ℕ × ℕ × ℕ :=
  (Equiv.sigmaProdDistrib (fun T' ↦ Finset.range (T' + 1)) ℕ).symm.trans
    ((diffLeftSigmaEquivProd.prodCongr (Equiv.refl ℕ)).trans (Equiv.prodAssoc ℕ ℕ ℕ))

/-- Reindexed delay-rank infinite-series equivalence with `asyncProbExact`: for every $1 \le N$,
$P_{\mathrm{B}} \in (0, 1]$, $P_{\mathrm{E}} \in [0, 1]$, ACK PMF $f_{\mathrm{ACK}}$, and nonzero
$s \in \mathbb{F}_2^N \setminus \{0\}$, summing
$f_{\mathrm{ACK}}(d) \mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap
\{s \notin \mathrm{row}(A_{\mathrm{E}})\})$ over $(d, T, M) \in \mathbb{N}^3$ with
$N \le M \le T$ equals `asyncProbExact N pB pE fAck`. -/
theorem tsum_delay_rank_blockProb_eq_asyncProbExact {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Ioc 0 1) (hpE : pE ∈ Set.Icc 0 1) {fAck : ℕ → ℝ}
    (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    (∑' x : ℕ × ℕ × ℕ,
      if N ≤ x.2.1 ∧ x.2.2 ∈ Finset.Icc N x.2.1 then
        fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
          {ω | bobDecodeEvent x.2.1 x.2.2 ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
      else 0) =
      asyncProbExact N pB pE fAck := by
  let F : ℕ × ℕ × ℕ → ℝ := fun x ↦
    if N ≤ x.2.1 ∧ x.2.2 ∈ Finset.Icc N x.2.1 then
      fAck x.1 * blockProb N (x.2.1 + x.1) pB pE
        {ω | bobDecodeEvent x.2.1 x.2.2 ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
    else 0
  have hsum_all := (hasSum_delay_rank_blockProb_one hN hpB hpE hfAck0 hfAck1 s).summable
  have hinj : Function.Injective (fun x : ℕ × ℕ × ℕ ↦ (x.1, x.2.1, x.2.2, true)) := by
    intro a b hab
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    simp only [Prod.mk.injEq, and_true] at hab
    rw [hab.1, hab.2.1, hab.2.2]
  have hF_sum : Summable F := by
    have hcomp := hsum_all.comp_injective hinj
    refine hcomp.congr fun x ↦ ?_
    simp [F]
  have hcomp_sum : Summable (F ∘ delaySigmaEquiv) :=
    (Equiv.summable_iff delaySigmaEquiv).mpr hF_sum
  change ∑' x : ℕ × ℕ × ℕ, F x = _
  rw [← Equiv.tsum_eq delaySigmaEquiv F]
  change ∑' p : _, (F ∘ delaySigmaEquiv) p = _
  rw [hcomp_sum.tsum_sigma, asyncProbExact_def]
  refine tsum_congr fun T' ↦ ?_
  let S : Finset (Finset.range (T' + 1) × ℕ) :=
    (Finset.univ : Finset (Finset.range (T' + 1))) ×ˢ Finset.range (T' + 1)
  rw [tsum_eq_sum (s := S) fun z hz ↦ ?_]
  · have hS_eq :
        (∑ z ∈ S, F (delaySigmaEquiv ⟨T', z⟩)) =
          ∑ T ∈ Finset.range (T' + 1),
            ∑ M ∈ Finset.range (T' + 1),
              if N ≤ T ∧ M ∈ Finset.Icc N T then
                fAck (T' - T) *
                  (bobJointRankPmf N pB T M * condAsyncProb N pE T' M)
              else 0 := by
      dsimp only [S]
      rw [Finset.sum_product,
        ← Finset.sum_coe_sort (Finset.range (T' + 1)) (fun T ↦
          ∑ M ∈ Finset.range (T' + 1),
            if N ≤ T ∧ M ∈ Finset.Icc N T then
              fAck (T' - T) * (bobJointRankPmf N pB T M * condAsyncProb N pE T' M)
            else 0)]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      change F (T' - T.1, T.1, M) = _
      dsimp only [F]
      have hTT' : T.1 ≤ T' := Nat.lt_succ_iff.mp (Finset.mem_range.mp T.2)
      by_cases hcond : N ≤ T.1 ∧ M ∈ Finset.Icc N T.1
      · rw [ite_eq_left hcond, ite_eq_left hcond, Nat.add_sub_of_le hTT',
          blockProb_bobDecodeEvent_and_notMem_eveRowSpace hN hcond.1 hTT' pB pE hcond.2 hs]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    simp only [Function.comp_apply]
    rw [hS_eq]
    have hsubT : Finset.Icc N T' ⊆ Finset.range (T' + 1) := fun T hT ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hT).2)
    rw [← Finset.sum_subset hsubT]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hNT : N ≤ T := (Finset.mem_Icc.mp hT).1
      have hTT' : T ≤ T' := (Finset.mem_Icc.mp hT).2
      have hsubM : Finset.Icc N T ⊆ Finset.range (T' + 1) := fun M hM ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.mem_Icc.mp hM).2 hTT'))
      rw [Finset.mul_sum, ← Finset.sum_subset hsubM]
      · refine Finset.sum_congr rfl fun M hM ↦ ?_
        rw [ite_eq_left ⟨hNT, hM⟩]
      · intro M _ hMnot
        exact ite_eq_right (fun hp ↦ hMnot hp.2)
    · intro T hT hTnot
      refine Finset.sum_eq_zero fun M _ ↦ ite_eq_right fun hp ↦ hTnot ?_
      have hTT' : T ≤ T' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
      exact Finset.mem_Icc.mpr ⟨hp.1, hTT'⟩
  · dsimp only [F, delaySigmaEquiv, Equiv.coe_fn_mk, S]
    by_cases hcond : N ≤ z.1.1 ∧ z.2 ∈ Finset.Icc N z.1.1
    · exfalso
      apply hz
      have hTT' : z.1.1 ≤ T' := Nat.lt_succ_iff.mp (Finset.mem_range.mp z.1.2)
      have hMT : z.2 ≤ z.1.1 := (Finset.mem_Icc.mp hcond.2).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hMT hTT'))⟩
    · exact ite_eq_right hcond

end BlockProbabilityBridges

end Papers.arxiv_2607_24578

end
