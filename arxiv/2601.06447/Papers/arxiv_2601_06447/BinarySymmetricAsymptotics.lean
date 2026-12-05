module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06447.BinarySymmetricChannel
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Binary Symmetric Channel Asymptotics and Refutation of $BER(Code_{BSC}) = \pi \, o(\pi)$

This module complements `BinarySymmetricChannel.lean` for Section 3.B (lines 377–415) of Boris
Ryabko, *"Error correction methods based on two-faced processes"* (`arXiv:2601.06447v1`):

1. **Canonical DMC channel bridge** (`bscChannelWordPMF`, `bscChannelWordPMF_toReal_eq`,
   `bscBERWithDelta_eq_dmcExtend`, `bscBER_eq_dmcExtend`, `bscIsolatedBER_eq_single_flip_sum`):
   Identifies the bit-flip channel `bscTransmit` with the $n$-fold memoryless extension
   `InformationTheory.dmcExtend n (InformationTheory.binarySymmetricChannel π hπ0 hπ1)`, and
   bridges `bscIsolatedBER` directly to the single-flip coordinate expectation of `bscPreDecode`.
2. **Threshold $\Delta$ and isolated/full upper bounds** (`bscDelta_le_half_succ`,
   `bscDelta_sub_one_le_mul_p`, `bscDelta_eventually_gt`, `bsc_isolated_ber_tendsto_zero`,
   `bsc_isolated_ber_isLittleO_sq_of_fast_n`, `bsc_ber_tendsto_zero_of_lt_half`):
   Establishes upper and lower linear bounds on $\Delta = \text{bscDelta } p \, \pi \, l$ as
   $\pi \to 0^+$, proves `bscIsolatedBER → 0` for all $\gamma \in (0, 1)$ (and `o(π^2)` when
   $l^2 / (n \pi) \to 0$), and proves `bscBER → 0` for $\gamma \in (0, 1/2)$.
3. **Single-flip lower bound and refutation of $BER(Code_{BSC}) = \pi \, o(\pi)$**
   (`psi_xor`, `psi_zero_xor_succ`, `bscNuPrime_single_right_flip_le`,
   `bscBERWithDelta_single_flip_lower_bound`, `bsc_ber_not_isLittleO_pi`,
   `bsc_ber_not_isLittleO_sq`):
   Proves an explicit finite-block single-flip lower bound on `bscBERWithDelta` and refutes the
   printed claim $BER(Code_{BSC}) = \pi \, o(\pi)$ (and even $o(\pi)$) for all $\gamma \in (0, 1)$
   and $n \ge 1/\pi$.
-/

public section

namespace Papers.arxiv_2601_06447

open Filter Finset
open scoped BigOperators Topology

/-! ### Private Definitional Bridges and Shared Helpers -/

private lemma bscThresholdCond_eq (p π : ℝ) (l s : ℕ) :
    bscThresholdCond p π l s =
      (π * (1 - p) ^ s * p ^ (l + 1 - s) ≤ (1 - π) * p ^ s * (1 - p) ^ (l + 1 - s)) := rfl

private lemma bscDelta_eq (p π : ℝ) (l : ℕ) :
    bscDelta p π l =
      if h : ((Finset.Icc 1 (l + 1)).filter fun s ↦ bscThresholdCond p π l s).Nonempty then
        ((Finset.Icc 1 (l + 1)).filter fun s ↦ bscThresholdCond p π l s).min' h
      else l + 1 := rfl

private lemma bscNuPrime_eq {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) (i : ℕ)
    (hi : i + l < n) :
    bscNuPrime w vStar i hi =
      nuCount false (historyWindow w vStar ⟨i, by omega⟩) (subwordWindow vStar i hi) := rfl

private lemma bscPreDecodeWithDelta_eq (Δ : ℕ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Bool) (i : Fin n) :
    bscPreDecodeWithDelta Δ w vStar i =
      if hi : i.1 + l < n then
        if Δ ≤ bscNuPrime w vStar i.1 hi then vStar i else !(vStar i)
      else vStar i := rfl

private lemma bscDecodeWithDelta_eq (Δ : ℕ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) :
    bscDecodeWithDelta Δ w vStar = psi w (bscPreDecodeWithDelta Δ w vStar) := rfl

private lemma bscPreDecode_eq (p π : ℝ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Bool) (i : Fin n) :
    bscPreDecode p π w vStar i = bscPreDecodeWithDelta (bscDelta p π l) w vStar i := rfl

private lemma bscDecode_eq (p π : ℝ) {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Bool) :
    bscDecode p π w vStar = bscDecodeWithDelta (bscDelta p π l) w vStar := rfl

private lemma bscIsolatedWindowErrorProb_eq (Δ l : ℕ) (p π : ℝ) :
    bscIsolatedWindowErrorProb Δ l p π =
      (1 - π) * (∑ x : Fin (l + 1) → Bool,
          if countBit false x < Δ then bernoulliWordProb p x else 0) +
        π * (∑ x : Fin (l + 1) → Bool,
          if Δ ≤ (l + 1) - countBit false x then bernoulliWordProb p x else 0) := rfl

private lemma bscIsolatedBER_eq (l n : ℕ) (p π : ℝ) :
    bscIsolatedBER l n p π =
      ((l + 1 : ℝ) / (n : ℝ)) *
        ∑ i : Fin n,
          if i.1 + l < n then bscIsolatedWindowErrorProb (bscDelta p π l) l p π else π := rfl

private lemma bscBERWithDelta_eq (Δ l n : ℕ) (p π : ℝ) :
    bscBERWithDelta Δ l n p π =
      (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ) := rfl

private lemma bscBER_eq (l n : ℕ) (p π : ℝ) :
    bscBER l n p π = bscBERWithDelta (bscDelta p π l) l n p π := rfl

private lemma psi_eq {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) :
    psi w v i = if Even (windowOnesSum w v i) then v i else !(v i) := rfl

private lemma two_zpow_neg_mul_sum_ones (l : ℕ) :
    (2 : ℝ) ^ (-(l : ℤ)) * (∑ _w : Fin l → Bool, (1 : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

/-! ### 1. Canonical DMC Channel Bridge -/

/-- The $n$-fold memoryless channel law induced by `InformationTheory.binarySymmetricChannel`
with crossover probability $\pi \in [0, 1]$ on `Fin n → Bool`. -/
noncomputable def bscChannelWordPMF {n : ℕ} (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (v : Fin n → Bool) : PMF (Fin n → Bool) :=
  InformationTheory.dmcExtend n (InformationTheory.binarySymmetricChannel π hπ0 hπ1) v

/-- Definitional unfolding of `bscChannelWordPMF`. -/
lemma bscChannelWordPMF_def {n : ℕ} (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (v : Fin n → Bool) :
    bscChannelWordPMF π hπ0 hπ1 v =
      InformationTheory.dmcExtend n (InformationTheory.binarySymmetricChannel π hπ0 hπ1) v := by
  rfl

/-- Pointwise evaluation of `bscChannelWordPMF π hπ0 hπ1 v y` agrees with the sum over BSC
flip masks `e : Fin n → Bool` weighted by `bernoulliWordProb (1 - π) e`. -/
theorem bscChannelWordPMF_toReal_eq {n : ℕ} {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (v y : Fin n → Bool) :
    (bscChannelWordPMF π hπ0 hπ1 v y).toReal =
      ∑ e : Fin n → Bool, if bscTransmit v e = y then bernoulliWordProb (1 - π) e else 0 := by
  rw [bscChannelWordPMF_def, InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [InformationTheory.toReal_binarySymmetricChannel_apply]
  let e₀ : Fin n → Bool := fun i ↦ xor (v i) (y i)
  have hiff : ∀ e : Fin n → Bool, bscTransmit v e = y ↔ e = e₀ := fun e ↦ by
    constructor
    · intro h; ext i; have hi := congrFun h i
      cases hei : e i <;> cases hvi : v i <;> cases hyi : y i <;>
        simp_all [e₀, bscTransmit_false, bscTransmit_true]
    · intro h; subst h; ext i
      cases hvi : v i <;> cases hyi : y i <;>
        simp [e₀, bscTransmit_false, bscTransmit_true, hvi, hyi]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ e₀ (bernoulliWordProb (1 - π))]
  simp only [Finset.mem_univ, ↓reduceIte, bernoulliWordProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [e₀]; cases v i <;> cases y i <;> simp [bernoulliBitProb_def]

/-- Re-express `bscBERWithDelta` in terms of the canonical DMC extension `bscChannelWordPMF`. -/
theorem bscBERWithDelta_eq_dmcExtend {Δ l n : ℕ} {p π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    bscBERWithDelta Δ l n p π =
      (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ y : Fin n → Bool,
            (bscChannelWordPMF π hπ0 hπ1 (phi w x) y).toReal *
              (hammingDist (bscDecodeWithDelta Δ w y) x : ℝ) := by
  rw [bscBERWithDelta_eq]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
  have hy : ∀ y : Fin n → Bool,
      (bscChannelWordPMF π hπ0 hπ1 (phi w x) y).toReal *
          (hammingDist (bscDecodeWithDelta Δ w y) x : ℝ) =
        ∑ e : Fin n → Bool, if y = bscTransmit (phi w x) e then
          bernoulliWordProb (1 - π) e * (hammingDist (bscDecodeWithDelta Δ w y) x : ℝ)
        else 0 := fun y ↦ by
    rw [bscChannelWordPMF_toReal_eq hπ0 hπ1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : bscTransmit (phi w x) e = y
    · simp [h]
    · have h' := Ne.symm h; simp [h, h']
  simp_rw [hy]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ (bscTransmit (phi w x) e)
    (fun y ↦ bernoulliWordProb (1 - π) e * (hammingDist (bscDecodeWithDelta Δ w y) x : ℝ))]
  simp

/-- Specialization of `bscBERWithDelta_eq_dmcExtend` to the eq. (12) threshold
$\Delta = \text{bscDelta } p \, \pi \, l$. -/
theorem bscBER_eq_dmcExtend {l n : ℕ} {p π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    bscBER l n p π =
      (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ y : Fin n → Bool,
            (bscChannelWordPMF π hπ0 hπ1 (phi w x) y).toReal *
              (hammingDist (bscDecode p π w y) x : ℝ) := by
  rw [bscBER_eq]; simp_rw [bscDecode_eq]; exact bscBERWithDelta_eq_dmcExtend hπ0 hπ1

/-- Exact coordinate-wise expectation identity linking `bscIsolatedBER` to the single-coordinate
pre-decoding error of `bscPreDecode` under zero flips vs. a single coordinate flip at `i`. -/
theorem bscIsolatedBER_eq_single_flip_sum (l n : ℕ) (p π : ℝ) :
    bscIsolatedBER l n p π =
      ((l + 1 : ℝ) / (n : ℝ)) *
        ∑ i : Fin n, (2 : ℝ) ^ (-(l : ℤ)) *
          ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
            ((1 - π) * (if bscPreDecode p π w
                (bscTransmit (phi w x) (fun _ ↦ false)) i ≠ phi w x i
              then (1 : ℝ) else 0) +
             π * (if bscPreDecode p π w
                (bscTransmit (phi w x) (fun j ↦ decide (j = i))) i ≠ phi w x i
              then (1 : ℝ) else 0)) := by
  have hcard :
      ((Finset.univ : Finset (Fin l → Bool)).card : ℝ) = ∑ _w : Fin l → Bool, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [bscIsolatedBER_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 + l < n
  · simp only [hi, ↓reduceIte]
    have hzero_mask :
        ∀ m ∈ ecNeighborFinset l i, (fun _ : Fin n ↦ false) m = false := fun _ _ ↦ rfl
    have hsingle_mask :
        ∀ m ∈ ecNeighborFinset l i, (fun j : Fin n ↦ decide (j = i)) m = false := by
      intro m hm; have hne : m ≠ i := fun h ↦ notMem_ecNeighborFinset_self l i (h ▸ hm)
      simp [hne]
    have hwx : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
        ((1 - π) * (if bscPreDecode p π w
              (bscTransmit (phi w x) (fun _ ↦ false)) i ≠ phi w x i then (1 : ℝ) else 0) +
         π * (if bscPreDecode p π w
              (bscTransmit (phi w x) (fun j ↦ decide (j = i))) i ≠ phi w x i
            then (1 : ℝ) else 0)) =
        (1 - π) * (if countBit false (subwordWindow x i.1 hi) < bscDelta p π l then 1 else 0) +
        π * (if bscDelta p π l ≤ (l + 1) - countBit false (subwordWindow x i.1 hi)
             then 1 else 0) := fun w x ↦ by
      have h1 := bscPreDecodeWithDelta_ne_iff_of_neighbors_intact (bscDelta p π l) w x
        (fun _ ↦ false) i hi hzero_mask
      have h2 := bscPreDecodeWithDelta_ne_iff_of_neighbors_intact (bscDelta p π l) w x
        (fun j ↦ decide (j = i)) i hi hsingle_mask
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      simp only [decide_true, ↓reduceIte] at h2
      simp only [bscPreDecode_eq, h1, h2]
    simp_rw [hwx]
    have hsum_x := sum_bernoulliWordProb_subwordWindow p i.1 hi
      (fun u ↦ (1 - π) * (if countBit false u < bscDelta p π l then (1 : ℝ) else 0) +
        π * (if bscDelta p π l ≤ (l + 1) - countBit false u then (1 : ℝ) else 0))
    simp_rw [hsum_x, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rw [hcard, two_zpow_neg_mul_sum_ones, one_mul, bscIsolatedWindowErrorProb_eq]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  · simp only [hi, ↓reduceIte]
    have htrail : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
        ((1 - π) * (if bscPreDecode p π w
              (bscTransmit (phi w x) (fun _ ↦ false)) i ≠ phi w x i then (1 : ℝ) else 0) +
         π * (if bscPreDecode p π w
              (bscTransmit (phi w x) (fun j ↦ decide (j = i))) i ≠ phi w x i
            then (1 : ℝ) else 0)) = π := fun w x ↦ by
      simp only [bscPreDecode_eq, bscPreDecodeWithDelta_eq, hi, ↓reduceDIte]
      rw [bscTransmit_false _ _ i rfl, bscTransmit_true _ _ i (by simp)]
      cases phi w x i <;> simp
    simp_rw [htrail, ← Finset.sum_mul, sum_bernoulliWordProb n p]
    rw [← mul_assoc, two_zpow_neg_mul_sum_ones, one_mul]

/-! ### 2. Threshold $\Delta$ Bounds and Asymptotics for Isolated & Full $Code_{BSC}$ -/

/-- Upper bound $\Delta \le (l + 2)/2$ on `bscDelta p π l` for $p \in (1/2, 1)$ and
$\pi \le 1/2$. -/
theorem bscDelta_le_half_succ {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hπ_half : π ≤ 1 / 2) (l : ℕ) :
    bscDelta p π l ≤ (l + 2) / 2 := by
  let s : ℕ := (l + 2) / 2
  have hs_lo : 1 ≤ s := by dsimp [s]; omega
  have hs_hi : s ≤ l + 1 := by dsimp [s]; omega
  have hs_dbl : l + 1 ≤ 2 * s := by dsimp [s]; omega
  have hs_cond : bscThresholdCond p π l s := by
    rw [bscThresholdCond_eq]
    let a : ℕ := l + 1 - s; let d : ℕ := 2 * s - (l + 1)
    have ha_s : s = a + d := by dsimp [a, d]; omega
    have hq0 : 0 ≤ 1 - p := by linarith
    have hpow_d : (1 - p) ^ d ≤ p ^ d := pow_le_pow_left₀ hq0 (by linarith) d
    have hbase : 0 ≤ (1 - p) ^ a * p ^ a :=
      mul_nonneg (pow_nonneg hq0 a) (pow_nonneg (by linarith) a)
    calc
      π * (1 - p) ^ s * p ^ (l + 1 - s)
          = π * ((1 - p) ^ a * p ^ a) * (1 - p) ^ d := by
        change π * (1 - p) ^ s * p ^ a = _; rw [ha_s, pow_add]; ring
      _ ≤ (1 - π) * ((1 - p) ^ a * p ^ a) * (1 - p) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hbase)
          (pow_nonneg hq0 d)
      _ ≤ (1 - π) * ((1 - p) ^ a * p ^ a) * p ^ d :=
        mul_le_mul_of_nonneg_left hpow_d (mul_nonneg (by linarith) hbase)
      _ = (1 - π) * p ^ s * (1 - p) ^ (l + 1 - s) := by
        change _ = (1 - π) * p ^ s * (1 - p) ^ a; rw [ha_s, pow_add]; ring
  have hmem : s ∈ (Finset.Icc 1 (l + 1)).filter fun t ↦ bscThresholdCond p π l t := by
    rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hs_lo, hs_hi⟩, hs_cond⟩
  rw [bscDelta_eq]; split_ifs with hne
  · exact Finset.min'_le _ s hmem
  · exact absurd ⟨s, hmem⟩ hne

/-- Corollary for Hoeffding lower-tail condition `Δ - 1 ≤ (l + 1) * p`. -/
theorem bscDelta_sub_one_le_mul_p {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hπ_half : π ≤ 1 / 2) (l : ℕ) :
    ((bscDelta p π l - 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * p := by
  have hle := bscDelta_le_half_succ hp_half hp1 hπ_half l
  have hone := one_le_bscDelta p π l
  have h2r : (2 : ℝ) * ((bscDelta p π l - 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * (bscDelta p π l - 1) ≤ l + 1)
  nlinarith

private lemma tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (k : ℝ) :
    Filter.Tendsto (fun π : ℝ ↦ π ^ k * Real.exp (-a * π ^ (-γ)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hmain := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-k / γ) a ha).comp
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ))
  refine hmain.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with π hπ
  have hπ_pos : 0 < π := hπ
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hπ_pos.le, show (-γ) * (-k / γ) = k by field_simp [hγ.ne']]

private lemma tendsto_rpow_pos_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun π : ℝ ↦ π ^ r) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have h : Filter.Tendsto (fun π : ℝ ↦ π ^ r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((0 : ℝ) ^ r)) :=
    continuousWithinAt_id.rpow_const (Or.inr hr.le)
  rwa [Real.zero_rpow hr.ne'] at h

private lemma eventually_pos_and_le_half :
    ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < π ∧ π ≤ 1 / 2 :=
  eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))

private lemma exp_neg_two_mul_le {l : ℕ} {π γ c₀ d m : ℝ} (hc₀ : 0 < c₀)
    (hc_eq : c₀ = 2 * m ^ 2) (hm0 : 0 ≤ m) (hmd : m ≤ d)
    (hl_gt : π ^ (-γ) < ((l + 1 : ℕ) : ℝ)) :
    Real.exp (-2 * ((l + 1 : ℕ) : ℝ) * d ^ 2) ≤ Real.exp (-c₀ * π ^ (-γ)) := by
  apply Real.exp_le_exp.mpr
  have hsq : m ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hm0 hmd 2
  have h1 : c₀ * π ^ (-γ) ≤ c₀ * ((l + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hl_gt.le hc₀.le
  have h2 : c₀ * ((l + 1 : ℕ) : ℝ) ≤ 2 * ((l + 1 : ℕ) : ℝ) * d ^ 2 := by rw [hc_eq]; nlinarith
  linarith only [h1, h2]

/-- Lower linear bound on `bscDelta p π (l π)` as $\pi \to 0^+$ with
$l(\pi) = \lfloor \pi^{-\gamma} \rfloor$ for any $\gamma > 0$ and $p \in (1/2, 1)$:
eventually $(l + 1)(3/4 - p/2) < \Delta$. -/
theorem bscDelta_eventually_gt {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) (hγ0 : 0 < γ)
    {l : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ))) :
    ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((l π + 1 : ℕ) : ℝ) * (3 / 4 - p / 2) < (bscDelta p π (l π) : ℝ) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < (1 - p) / p := div_pos hq_pos hp_pos
  have hr_lt : (1 - p) / p < 1 := (div_lt_one hp_pos).mpr (by linarith)
  have ha_pos : 0 < (-Real.log ((1 - p) / p)) * (p - 1 / 2) :=
    mul_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) (sub_pos.mpr hp_half)
  have hev_lt : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      π ^ (-1 : ℝ) * Real.exp (-((-Real.log ((1 - p) / p)) * (p - 1 / 2)) * π ^ (-γ)) < 1 :=
    (tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero ha_pos hγ0 (-1)).eventually
      (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_pos_and_le_half, hl_ev, hev_lt] with π ⟨hπ0, hπ_half⟩ hl_eq hlt1
  by_contra hnot; push Not at hnot
  set s := bscDelta p π (l π)
  have hcond := bscThresholdCond_bscDelta hp_half hp1 hπ_half (l π)
  rw [bscThresholdCond_eq] at hcond
  have hs_half : (s : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) / 2 := by
    have : 3 / 4 - p / 2 < 1 / 2 := by linarith
    have : (0 : ℝ) < ((l π + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have h2s : 2 * s ≤ l π + 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) * (s : ℝ) ≤ ((l π + 1 : ℕ) : ℝ))
  let d : ℕ := l π + 1 - 2 * s
  rw [(by dsimp [d]; omega : l π + 1 - s = s + d), pow_add, pow_add] at hcond
  have hbase_pos : 0 < p ^ s * (1 - p) ^ s := mul_pos (pow_pos hp_pos s) (pow_pos hq_pos s)
  have hpi_le_d : π * p ^ d ≤ (1 - π) * (1 - p) ^ d := by
    have h1 : (π * p ^ d) * (p ^ s * (1 - p) ^ s) = π * (1 - p) ^ s * (p ^ s * p ^ d) := by ring
    have h2 : ((1 - π) * (1 - p) ^ d) * (p ^ s * (1 - p) ^ s) =
        (1 - π) * p ^ s * ((1 - p) ^ s * (1 - p) ^ d) := by ring
    nlinarith
  have hpi_le_rpow : π ≤ (1 - π) * ((1 - p) / p) ^ d := by
    rw [div_pow, mul_div_assoc']
    exact (le_div_iff₀ (pow_pos hp_pos d)).mpr hpi_le_d
  have hd_ge : (p - 1 / 2) * ((l π + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    have : (d : ℝ) = ((l π + 1 : ℕ) : ℝ) - 2 * (s : ℝ) := by
      dsimp [d]; rw [Nat.cast_sub h2s]; push_cast; ring
    linarith
  have hl_gt : π ^ (-γ) < ((l π + 1 : ℕ) : ℝ) := by
    rw [hl_eq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (π ^ (-γ))
  have hexp_le :
      ((1 - p) / p) ^ d ≤ Real.exp (-((-Real.log ((1 - p) / p)) * (p - 1 / 2)) * π ^ (-γ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    have hmul : (p - 1 / 2) * π ^ (-γ) ≤ (p - 1 / 2) * ((l π + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hl_gt.le (by linarith)
    have hneg_log : Real.log ((1 - p) / p) ≤ 0 := (Real.log_neg hr_pos hr_lt).le
    nlinarith
  have hpi_le_exp : π ≤ Real.exp (-((-Real.log ((1 - p) / p)) * (p - 1 / 2)) * π ^ (-γ)) := by
    calc
      π ≤ (1 - π) * ((1 - p) / p) ^ d := hpi_le_rpow
      _ ≤ 1 * ((1 - p) / p) ^ d := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Real.exp _ := by simpa using hexp_le
  have hdiv_ge : 1 ≤ π ^ (-1 : ℝ) *
      Real.exp (-((-Real.log ((1 - p) / p)) * (p - 1 / 2)) * π ^ (-γ)) := by
    rw [Real.rpow_neg_one]; exact (one_le_inv_mul₀ hπ0).mpr hpi_le_exp
  rw [Real.rpow_neg_one] at hlt1 hdiv_ge; linarith

private lemma bscIsolatedWindowErrorProb_nonneg {Δ l : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    0 ≤ bscIsolatedWindowErrorProb Δ l p π := by
  rw [bscIsolatedWindowErrorProb_eq]
  refine add_nonneg
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun u _ ↦ by
      split_ifs <;> [exact bernoulliWordProb_nonneg hp0 hp1 u; exact le_rfl]))
    (mul_nonneg hπ0 (Finset.sum_nonneg fun u _ ↦ by
      split_ifs <;> [exact bernoulliWordProb_nonneg hp0 hp1 u; exact le_rfl]))

private lemma bscIsolatedBER_nonneg {l n : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    0 ≤ bscIsolatedBER l n p π := by
  rw [bscIsolatedBER_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact bscIsolatedWindowErrorProb_nonneg hp0 hp1 hπ0 hπ1
  · exact hπ0

private lemma bscIsolatedWindowErrorProb_eventually_exp_bound {p γ : ℝ}
    (hp_half : 1 / 2 < p) (hp1 : p < 1) (hγ0 : 0 < γ) {l : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ))) :
    ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π ≤
        2 * Real.exp (-(2 * ((p - 1 / 2) / 2) ^ 2) * π ^ (-γ)) := by
  filter_upwards [eventually_pos_and_le_half, hl_ev,
    bscDelta_eventually_gt hp_half hp1 hγ0 hl_ev] with π ⟨hπ0, hπ_half⟩ hl_eq hgt
  have hl1_pos : (0 : ℝ) < ((l π + 1 : ℕ) : ℝ) := by positivity
  have hΔ_low : ((bscDelta p π (l π) - 1 : ℕ) : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) * p :=
    bscDelta_sub_one_le_mul_p hp_half hp1 hπ_half (l π)
  have hΔ_high : ((l π + 1 : ℕ) : ℝ) * (1 - p) ≤ (bscDelta p π (l π) : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 - p ≤ 3 / 4 - p / 2) hl1_pos.le).trans hgt.le
  have hhoeff := bsc_isolated_window_hoeffding_bound (one_le_bscDelta p π (l π))
    (bscDelta_le p π (l π)) (by linarith) hp1.le hπ0.le (by linarith) hΔ_low hΔ_high
  have h2r : (2 : ℝ) * ((bscDelta p π (l π) - 1 : ℕ) : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := bscDelta_le_half_succ hp_half hp1 hπ_half (l π); omega :
      2 * (bscDelta p π (l π) - 1) ≤ l π + 1)
  have hm1 : (p - 1 / 2) / 2 ≤ p - ((bscDelta p π (l π) - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) := by
    have : ((bscDelta p π (l π) - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ hl1_pos).mpr (by linarith)
    linarith
  have hm2 : (p - 1 / 2) / 2 ≤ (bscDelta p π (l π) : ℝ) / ((l π + 1 : ℕ) : ℝ) - (1 - p) := by
    have : 3 / 4 - p / 2 < (bscDelta p π (l π) : ℝ) / ((l π + 1 : ℕ) : ℝ) :=
      (lt_div_iff₀ hl1_pos).mpr (by linarith)
    linarith
  have hl_gt : π ^ (-γ) < ((l π + 1 : ℕ) : ℝ) := by
    rw [hl_eq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (π ^ (-γ))
  have hc_pos : 0 < 2 * ((p - 1 / 2) / 2) ^ 2 := by positivity
  have hexp1 := exp_neg_two_mul_le hc_pos rfl (by linarith) hm1 hl_gt
  have hexp2 := exp_neg_two_mul_le hc_pos rfl (by linarith) hm2 hl_gt
  calc
    bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π
        ≤ (1 - π) * Real.exp (-2 * ((l π + 1 : ℕ) : ℝ) *
            (p - ((bscDelta p π (l π) - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ)) ^ 2) +
          π * Real.exp (-2 * ((l π + 1 : ℕ) : ℝ) *
            ((bscDelta p π (l π) : ℝ) / ((l π + 1 : ℕ) : ℝ) - (1 - p)) ^ 2) := hhoeff
    _ ≤ 1 * Real.exp (-(2 * ((p - 1 / 2) / 2) ^ 2) * π ^ (-γ)) +
          1 * Real.exp (-(2 * ((p - 1 / 2) / 2) ^ 2) * π ^ (-γ)) := by gcongr <;> linarith
    _ = 2 * Real.exp (-(2 * ((p - 1 / 2) / 2) ^ 2) * π ^ (-γ)) := by ring

private lemma eventually_one_le_l_and_le_n {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ}
    {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 ≤ l π ∧ l π ≤ n π ∧ ((l π : ℝ) ≤ π ^ (-γ)) ∧ (((l π + 1 : ℕ) : ℝ) ≤ 2 * π ^ (-γ)) := by
  have hl_ge1 := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ0)).eventually_ge_atTop 1
  filter_upwards [eventually_pos_and_le_half, hl_ev, hn_ev, hl_ge1] with
      π ⟨hπ0, hπ_half⟩ hl_eq hn_ge hpow_ge1
  have hl_le_r : (l π : ℝ) ≤ π ^ (-γ) := by
    rw [hl_eq]; exact Nat.floor_le (Real.rpow_nonneg hπ0.le _)
  have hpow_le_inv : π ^ (-γ) ≤ 1 / π := by
    rw [one_div, ← Real.rpow_neg_one π]
    exact Real.rpow_le_rpow_of_exponent_ge hπ0 (by linarith) (by linarith)
  exact ⟨by rw [hl_eq]; exact Nat.floor_pos.mpr hpow_ge1,
    by exact_mod_cast hl_le_r.trans (hpow_le_inv.trans hn_ge), hl_le_r, by push_cast; linarith⟩

/-- **Isolated-Window BSC Asymptotic Vanishing**: for all $\gamma \in (0, 1)$, $p \in (1/2, 1)$,
$l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and $n(\pi) \ge 1/\pi$, `bscIsolatedBER → 0` as
$\pi \to 0^+$. -/
theorem bsc_isolated_ber_tendsto_zero {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    Filter.Tendsto (fun π ↦ bscIsolatedBER (l π) (n π) p π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  let c₀ : ℝ := 2 * ((p - 1 / 2) / 2) ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlim1 : Filter.Tendsto (fun π : ℝ ↦ 4 * (π ^ (-γ) * Real.exp (-c₀ * π ^ (-γ))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero hc₀_pos hγ0 (-γ)).const_mul 4
  have hlim2 : Filter.Tendsto (fun π : ℝ ↦ 2 * π ^ (2 - 2 * γ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 - 2 * γ)).const_mul 2
  have hlim := hlim1.add hlim2
  rw [add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_pos_and_le_half] with π ⟨hπ0, hπ_half⟩
    exact bscIsolatedBER_nonneg (by linarith) hp1.le hπ0.le (by linarith)
  · filter_upwards [eventually_pos_and_le_half, hn_ev,
        eventually_one_le_l_and_le_n hγ0 hγ1 hl_ev hn_ev,
        bscIsolatedWindowErrorProb_eventually_exp_bound hp_half hp1 hγ0 hl_ev] with
      π ⟨hπ0, hπ_half⟩ hn_ge ⟨hl_ge, hln, hl_le_r, hl1_le_r⟩ hiso_le
    rw [thm3_bsc_ber_isolated_bound hl_ge hln p π, ← bscIsolatedWindowErrorProb_eq_binomial _ _
      (bscDelta_le p π (l π))]
    have hn_pos : (0 : ℝ) < (n π : ℝ) := lt_of_lt_of_le (div_pos one_pos hπ0) hn_ge
    have h1mln_nn : 0 ≤ 1 - (l π : ℝ) / (n π : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hln))
    have h1mln_le1 : 1 - (l π : ℝ) / (n π : ℝ) ≤ 1 := by
      have : 0 ≤ (l π : ℝ) / (n π : ℝ) := by positivity
      linarith
    have hterm1 :
        bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π *
            (1 - (l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) ≤
          4 * (π ^ (-γ) * Real.exp (-c₀ * π ^ (-γ))) := by
      have h1 := mul_le_mul hiso_le h1mln_le1 h1mln_nn (by positivity)
      calc
        _ ≤ (2 * Real.exp (-c₀ * π ^ (-γ)) * 1) * (2 * π ^ (-γ)) :=
          mul_le_mul h1 hl1_le_r (by positivity) (by positivity)
        _ = 4 * (π ^ (-γ) * Real.exp (-c₀ * π ^ (-γ))) := by ring
    have hterm2 : π * ((l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) ≤ 2 * π ^ (2 - 2 * γ) := by
      have hinv_n : 1 / (n π : ℝ) ≤ π := by
        calc 1 / (n π : ℝ) ≤ 1 / (1 / π) := one_div_le_one_div_of_le (div_pos one_pos hπ0) hn_ge
          _ = π := one_div_one_div π
      have hpow_prod : π ^ 2 * (π ^ (-γ) * π ^ (-γ)) = π ^ (2 - 2 * γ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast π 2,
          ← Real.rpow_add hπ0, ← Real.rpow_add hπ0]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_left hinv_n hπ0.le
      have h2 := mul_le_mul h1 hl_le_r (by positivity) (by positivity)
      calc
        π * ((l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ)
            = (π * (1 / (n π : ℝ)) * (l π : ℝ)) * ((l π + 1 : ℕ) : ℝ) := by ring
        _ ≤ (π * π * π ^ (-γ)) * (2 * π ^ (-γ)) :=
          mul_le_mul h2 hl1_le_r (by positivity) (by positivity)
        _ = 2 * (π ^ 2 * (π ^ (-γ) * π ^ (-γ))) := by ring
        _ = 2 * π ^ (2 - 2 * γ) := by rw [hpow_prod]
    calc
      (bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π * (1 - (l π : ℝ) / (n π : ℝ)) +
          π * ((l π : ℝ) / (n π : ℝ))) * (l π + 1 : ℝ)
          = bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π *
              (1 - (l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) +
            π * ((l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 4 * (π ^ (-γ) * Real.exp (-c₀ * π ^ (-γ))) + 2 * π ^ (2 - 2 * γ) :=
        add_le_add hterm1 hterm2

/-- **Isolated-Window $\pi \, o(\pi)$ Rate Under Fast Block Length**: when
$(l + 1) l / (n \pi) \to 0$, `bscIsolatedBER (l π) (n π) p π / π^2 → 0` as $\pi \to 0^+$. -/
theorem bsc_isolated_ber_isLittleO_sq_of_fast_n {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hγ0 : 0 < γ) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : Filter.Tendsto (fun π ↦ ((l π + 1 : ℕ) : ℝ) * (l π : ℝ) / ((n π : ℝ) * π))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hn_pos : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < n π) :
    Filter.Tendsto (fun π ↦ bscIsolatedBER (l π) (n π) p π / (π ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  let c₀ : ℝ := 2 * ((p - 1 / 2) / 2) ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hl_ge1 := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ0)).eventually_ge_atTop 1
  have hn_lt1 : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((l π + 1 : ℕ) : ℝ) * (l π : ℝ) / ((n π : ℝ) * π) ≤ 1 :=
    (hn_ev.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hlim1 : Filter.Tendsto (fun π : ℝ ↦ 4 * (π ^ (-γ - 2) * Real.exp (-c₀ * π ^ (-γ))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero hc₀_pos hγ0 (-γ - 2)).const_mul 4
  have hlim := hlim1.add hn_ev
  rw [add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_pos_and_le_half] with π ⟨hπ0, hπ_half⟩
    exact div_nonneg (bscIsolatedBER_nonneg (by linarith) hp1.le hπ0.le (by linarith))
      (sq_nonneg π)
  · filter_upwards [eventually_pos_and_le_half, hl_ev, hl_ge1, hn_pos, hn_lt1,
        bscIsolatedWindowErrorProb_eventually_exp_bound hp_half hp1 hγ0 hl_ev] with
      π ⟨hπ0, hπ_half⟩ hl_eq hpow_ge1 hn0_pos hn_le1 hiso_le
    have hl_ge : 1 ≤ l π := by rw [hl_eq]; exact Nat.floor_pos.mpr hpow_ge1
    have hl_le_r : (l π : ℝ) ≤ π ^ (-γ) := by
      rw [hl_eq]; exact Nat.floor_le (Real.rpow_nonneg hπ0.le _)
    have hl1_le_r : ((l π + 1 : ℕ) : ℝ) ≤ 2 * π ^ (-γ) := by push_cast; linarith
    have hnr_pos : (0 : ℝ) < (n π : ℝ) := Nat.cast_pos.mpr hn0_pos
    have hln : l π ≤ n π := by
      have h1 : ((l π + 1 : ℕ) : ℝ) * (l π : ℝ) ≤ (n π : ℝ) * π :=
        (div_le_one (mul_pos hnr_pos hπ0)).mp hn_le1
      have h2 : (l π : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) * (l π : ℝ) := by
        have : (1 : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l π + 1)
        nlinarith
      exact_mod_cast h2.trans (h1.trans (by nlinarith : (n π : ℝ) * π ≤ (n π : ℝ)))
    rw [thm3_bsc_ber_isolated_bound hl_ge hln p π, ← bscIsolatedWindowErrorProb_eq_binomial _ _
      (bscDelta_le p π (l π))]
    have h1mln_nn : 0 ≤ 1 - (l π : ℝ) / (n π : ℝ) :=
      sub_nonneg.mpr ((div_le_one hnr_pos).mpr (by exact_mod_cast hln))
    have h1mln_le1 : 1 - (l π : ℝ) / (n π : ℝ) ≤ 1 := by
      have : 0 ≤ (l π : ℝ) / (n π : ℝ) := by positivity
      linarith
    have hpow_div : π ^ (-γ) / π ^ 2 = π ^ (-γ - 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast π 2,
        ← Real.rpow_sub hπ0]
    have hterm1 :
        bscIsolatedWindowErrorProb (bscDelta p π (l π)) (l π) p π *
            (1 - (l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) / (π ^ 2) ≤
          4 * (π ^ (-γ - 2) * Real.exp (-c₀ * π ^ (-γ))) := by
      have h1 := mul_le_mul hiso_le h1mln_le1 h1mln_nn (by positivity)
      calc
        _ ≤ (2 * Real.exp (-c₀ * π ^ (-γ)) * 1) * (2 * π ^ (-γ)) / (π ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul h1 hl1_le_r (by positivity) (by positivity))
            (sq_nonneg π)
        _ = 4 * ((π ^ (-γ) / π ^ 2) * Real.exp (-c₀ * π ^ (-γ))) := by ring
        _ = 4 * (π ^ (-γ - 2) * Real.exp (-c₀ * π ^ (-γ))) := by rw [hpow_div]
    have hterm2 :
        π * ((l π : ℝ) / (n π : ℝ)) * ((l π + 1 : ℕ) : ℝ) / (π ^ 2) =
          ((l π + 1 : ℕ) : ℝ) * (l π : ℝ) / ((n π : ℝ) * π) := by
      field_simp [hπ0.ne']
    rw [add_mul, add_div, show (l π + 1 : ℝ) = ((l π + 1 : ℕ) : ℝ) by push_cast; ring, hterm2]
    exact add_le_add hterm1 le_rfl

private lemma bscBERWithDelta_nonneg {Δ l n : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    0 ≤ bscBERWithDelta Δ l n p π := by
  rw [bscBERWithDelta_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (bernoulliWordProb_nonneg hp0 hp1 x) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (bernoulliWordProb_nonneg (by linarith) (by linarith) e) (Nat.cast_nonneg _)))

/-- **Full i.i.d. BSC Vanishing for $\gamma < 1/2$**: for $\gamma \in (0, 1/2)$, $p \in (1/2, 1)$,
$l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and $n(\pi) \ge 1/\pi$, the true i.i.d. BSC bit error
rate `bscBER (l π) (n π) p π → 0` as $\pi \to 0^+$. -/
theorem bsc_ber_tendsto_zero_of_lt_half {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    Filter.Tendsto (fun π ↦ bscBER (l π) (n π) p π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hγ1 : γ < 1 := by linarith
  have hpow_lim : Filter.Tendsto (fun π : ℝ ↦ 4 * π ^ (1 - 2 * γ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 - 2 * γ)).const_mul 4
  have hlim := (bsc_isolated_ber_tendsto_zero hp_half hp1 hγ0 hγ1 hl_ev hn_ev).add hpow_lim
  rw [add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_pos_and_le_half] with π ⟨hπ0, hπ_half⟩
    rw [bscBER_eq]
    exact bscBERWithDelta_nonneg (by linarith) hp1.le hπ0.le (by linarith)
  · filter_upwards [eventually_pos_and_le_half,
        eventually_one_le_l_and_le_n hγ0 hγ1 hl_ev hn_ev] with
      π ⟨hπ0, hπ_half⟩ ⟨hl_ge, hln, hl_le_r, hl1_le_r⟩
    have hfull := thm3_bsc_ber_full_bound hl_ge hln (by linarith) hp1.le hπ0.le (by linarith)
    have hiso_eq := thm3_bsc_ber_isolated_bound hl_ge hln p π
    have hbern : 1 - (1 - π) ^ (2 * l π) ≤ 2 * (l π : ℝ) * π := by
      have hb := one_add_mul_le_pow (by linarith : -2 ≤ -π) (2 * l π)
      rw [show (1 + -π : ℝ) = 1 - π by ring] at hb
      push_cast at hb; linarith
    have hn_pos : (0 : ℝ) < (n π : ℝ) := by exact_mod_cast (by omega : 0 < n π)
    have h1mln_nn : 0 ≤ 1 - (l π : ℝ) / (n π : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hln))
    have h1mln_le1 : 1 - (l π : ℝ) / (n π : ℝ) ≤ 1 := by
      have : 0 ≤ (l π : ℝ) / (n π : ℝ) := by positivity
      linarith
    have hpow_prod : π * (π ^ (-γ) * π ^ (-γ)) = π ^ (1 - 2 * γ) := by
      nth_rw 1 [← Real.rpow_one π]; rw [← Real.rpow_add hπ0, ← Real.rpow_add hπ0]; congr 1; ring
    have h1 := mul_le_mul hbern h1mln_le1 h1mln_nn (by positivity)
    have hdiff :
        (1 - (1 - π) ^ (2 * l π)) * (1 - (l π : ℝ) / (n π : ℝ)) * (l π + 1 : ℝ) ≤
          4 * π ^ (1 - 2 * γ) := by
      have hl1_r : (l π : ℝ) + 1 ≤ 2 * π ^ (-γ) := by push_cast at hl1_le_r; exact hl1_le_r
      calc
        (1 - (1 - π) ^ (2 * l π)) * (1 - (l π : ℝ) / (n π : ℝ)) * (l π + 1 : ℝ)
            ≤ (2 * (l π : ℝ) * π * 1) * (l π + 1 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (2 * π ^ (-γ) * π * 1) * (2 * π ^ (-γ)) := by gcongr
        _ = 4 * (π * (π ^ (-γ) * π ^ (-γ))) := by ring
        _ = 4 * π ^ (1 - 2 * γ) := by rw [hpow_prod]
    linarith

/-! ### 3. Single-Flip Lower Bound and Refutation of $BER(Code_{BSC}) = \pi \, o(\pi)$ -/

private lemma even_sum_ite_xor {ι : Type*} (s : Finset ι) (f g : ι → Bool) :
    Even (∑ j ∈ s, if xor (f j) (g j) then 1 else 0) ↔
      Even ((∑ j ∈ s, if f j then 1 else 0) + (∑ j ∈ s, if g j then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hre : ((if f a then 1 else 0) + ∑ j ∈ s, if f j then 1 else 0) +
        ((if g a then 1 else 0) + ∑ j ∈ s, if g j then 1 else 0) =
        ((if f a then 1 else 0) + (if g a then 1 else 0)) +
          ((∑ j ∈ s, if f j then 1 else 0) + (∑ j ∈ s, if g j then 1 else 0)) := by ring
    rw [hre, Nat.even_add, Nat.even_add, ih]
    have ha_ev : Even (if xor (f a) (g a) then 1 else 0) ↔
        Even ((if f a then 1 else 0) + (if g a then 1 else 0)) := by
      cases f a <;> cases g a <;> decide
    rw [ha_ev]

/-- Linearity of $\psi_{l,w}$ under coordinate-wise XOR:
$\psi_{l,w}(v \oplus \delta)_i = \psi_{l,w}(v)_i \oplus \psi_{l,0}(\delta)_i$. -/
lemma psi_xor {l n : ℕ} (w : Fin l → Bool) (v δ : Fin n → Bool) (i : Fin n) :
    psi w (fun k ↦ xor (v k) (δ k)) i = xor (psi w v i) (psi (fun _ : Fin l ↦ false) δ i) := by
  have hwin : Even (windowOnesSum w (fun k ↦ xor (v k) (δ k)) i) ↔
      (Even (windowOnesSum w v i) ↔ Even (windowOnesSum (fun _ : Fin l ↦ false) δ i)) := by
    rw [windowOnesSum_def, windowOnesSum_def, windowOnesSum_def]
    have hext : ∀ j : Fin l, extendWithPrefix w (fun k ↦ xor (v k) (δ k)) (i.1 + j.1) =
        xor (extendWithPrefix w v (i.1 + j.1))
          (extendWithPrefix (fun _ : Fin l ↦ false) δ (i.1 + j.1)) := fun j ↦ by
      rw [extendWithPrefix_def, extendWithPrefix_def, extendWithPrefix_def]
      split_ifs <;> simp
    simp_rw [hext]
    exact (even_sum_ite_xor Finset.univ
      (fun j : Fin l ↦ extendWithPrefix w v (i.1 + j.1))
      (fun j : Fin l ↦ extendWithPrefix (fun _ : Fin l ↦ false) δ (i.1 + j.1))).trans
      Nat.even_add
  rw [psi_eq, psi_eq, psi_eq]
  by_cases h1 : Even (windowOnesSum w v i) <;>
    by_cases h2 : Even (windowOnesSum (fun _ : Fin l ↦ false) δ i) <;>
    cases v i <;> cases δ i <;> simp [h1, h2, hwin]

/-- Adjacent-position telescoping identity for $\psi_{l,0}$: for $l \le m$ and $m + 1 < n$,
the internal window bits $m - l + 1, \dots, m$ cancel in XOR, leaving
$\psi_{l,0}(\delta)_m \oplus \psi_{l,0}(\delta)_{m+1} = \delta_{m-l} \oplus \delta_{m+1}$. -/
lemma psi_zero_xor_succ {l n : ℕ} (hl : 1 ≤ l) (δ : Fin n → Bool) (m : ℕ)
    (hm_lo : l ≤ m) (hm_hi : m + 1 < n) :
    xor (psi (fun _ : Fin l ↦ false) δ ⟨m, by omega⟩)
      (psi (fun _ : Fin l ↦ false) δ ⟨m + 1, hm_hi⟩) =
      xor (δ ⟨m - l, by omega⟩) (δ ⟨m + 1, hm_hi⟩) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨l', rfl⟩
  let S_mid : ℕ := ∑ j : Fin l', if δ ⟨m - l' + j.1, by omega⟩ then 1 else 0
  have hext : ∀ (i : Fin n) (_ : l' + 1 ≤ i.1) (j : Fin (l' + 1)),
      extendWithPrefix (fun _ : Fin (l' + 1) ↦ false) δ (i.1 + j.1) =
        δ ⟨i.1 + j.1 - (l' + 1), by have := j.2; omega⟩ := by
    intro i hi j; rw [extendWithPrefix_def]
    have h1 : ¬(i.1 + j.1 < l' + 1) := by omega
    have h2 : i.1 + j.1 - (l' + 1) < n := by have := j.2; omega
    simp only [h1, ↓reduceDIte, h2]
  have hw0 : windowOnesSum (fun _ : Fin (l' + 1) ↦ false) δ ⟨m, by omega⟩ =
      (if δ ⟨m - (l' + 1), by omega⟩ then 1 else 0) + S_mid := by
    rw [windowOnesSum_def]
    simp_rw [hext ⟨m, by omega⟩ (by dsimp; omega)]
    rw [Fin.sum_univ_succ]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦
      congrArg (fun x ↦ if δ x then 1 else 0) (Fin.ext (by simp [Fin.val_succ]; omega))
  have hw1 : windowOnesSum (fun _ : Fin (l' + 1) ↦ false) δ ⟨m + 1, hm_hi⟩ =
      S_mid + (if δ ⟨m, by omega⟩ then 1 else 0) := by
    rw [windowOnesSum_def]
    simp_rw [hext ⟨m + 1, hm_hi⟩ (by dsimp; omega)]
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦
        congrArg (fun x ↦ if δ x then 1 else 0) (Fin.ext (by simp [Fin.val_castSucc]; omega))
    · exact congrArg (fun x ↦ if δ x then 1 else 0) (Fin.ext (by simp [Fin.val_last]; omega))
  rw [psi_eq, psi_eq, hw0, hw1]
  cases δ ⟨m - (l' + 1), by omega⟩ <;> cases δ ⟨m, by omega⟩ <;>
    cases δ ⟨m + 1, hm_hi⟩ <;> by_cases hS : Even S_mid <;>
    simp [add_comm 1 S_mid, Nat.even_add_one, hS]

private lemma psi_zero_single_bit {l : ℕ} (k : ℕ) (hk : k ≤ l) (r : Fin (l + 1)) :
    psi (fun _ : Fin l ↦ false) (fun s : Fin (l + 1) ↦ decide (s.1 = k)) r =
      decide (k ≤ r.1) := by
  let δ : Fin (l + 1) → Bool := fun s ↦ decide (s.1 = k)
  change psi (fun _ : Fin l ↦ false) δ r = decide (k ≤ r.1)
  rw [psi_eq, windowOnesSum_def]
  by_cases hrk : r.1 ≤ k
  · have hext : ∀ j : Fin l, extendWithPrefix (fun _ : Fin l ↦ false) δ (r.1 + j.1) = false := by
      intro j; rw [extendWithPrefix_def]
      split_ifs with h1 h2
      · rfl
      · simp only [δ, decide_eq_false_iff_not]; omega
      · rfl
    simp_rw [hext]
    have hsum0 : (∑ _j : Fin l, if false = true then 1 else 0) = 0 := by simp
    have hev0 : Even (0 : ℕ) := by decide
    rw [hsum0]; simp only [hev0, ↓reduceIte]
    rcases lt_or_eq_of_le hrk with hlt | heq
    · simp [δ, hlt.ne, hlt]
    · simp [δ, heq]
  · have hgt : k < r.1 := Nat.lt_of_not_ge hrk
    let j₀ : Fin l := ⟨l + k - r.1, by omega⟩
    have hext : ∀ j : Fin l,
        extendWithPrefix (fun _ : Fin l ↦ false) δ (r.1 + j.1) = decide (j = j₀) := by
      intro j; rw [extendWithPrefix_def]
      split_ifs with h1 h2
      · symm; rw [decide_eq_false_iff_not]; intro h; subst h; dsimp [j₀] at h1; omega
      · simp only [δ]; congr 1; apply propext; rw [Fin.ext_iff]; dsimp [j₀]; omega
      · symm; rw [decide_eq_false_iff_not]; intro h; subst h; dsimp [j₀] at h2; omega
    simp_rw [hext]
    have hsum1 : (∑ j : Fin l, if decide (j = j₀) = true then 1 else 0) = 1 := by simp
    have hodd1 : ¬Even (1 : ℕ) := by decide
    rw [hsum1]; simp only [hodd1, ↓reduceIte]
    simp [δ, hgt.ne', hgt.le]

/-- When `e` flips a single bit at `i = (m + 1) + k` (`k ≤ l`) and is `false` elsewhere in
the window `[m + 1 - l, m + 1 + l]`, `bscNuPrime` at `m + 1` is at most
`k + countBit true (subwordWindow x (m + 1) hm1)`. -/
lemma bscNuPrime_single_right_flip_le {l n : ℕ} (w : Fin l → Bool) (x e : Fin n → Bool)
    (m k : ℕ) (hkl : k ≤ l) (hm1 : m + 1 + l < n)
    (hei : e ⟨(m + 1) + k, by omega⟩ = true)
    (he_off : ∀ j : Fin n, m + 1 ≤ l + j.1 → j.1 ≤ m + 1 + l →
      j ≠ ⟨(m + 1) + k, by omega⟩ → e j = false) :
    bscNuPrime w (bscTransmit (phi w x) e) (m + 1) hm1 ≤
      k + countBit true (subwordWindow x (m + 1) hm1) := by
  let i : Fin n := ⟨(m + 1) + k, by omega⟩
  have hhist : historyWindow w (bscTransmit (phi w x) e) ⟨m + 1, by omega⟩ =
      historyWindow w (phi w x) ⟨m + 1, by omega⟩ := by
    ext j; rw [historyWindow_def, historyWindow_def, extendWithPrefix_def, extendWithPrefix_def]
    by_cases hlt : m + 1 + j.1 < l
    · simp only [hlt, ↓reduceDIte]
    · have hsub : m + 1 + j.1 - l < n := by omega
      simp only [hlt, ↓reduceDIte, hsub]
      have hne : (⟨m + 1 + j.1 - l, hsub⟩ : Fin n) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i] at this; omega
      rw [bscTransmit_false _ _ _ (he_off _ (by dsimp; omega) (by dsimp; omega) hne)]
  have hsub : subwordWindow (bscTransmit (phi w x) e) (m + 1) hm1 =
      fun r : Fin (l + 1) ↦ xor (subwordWindow (phi w x) (m + 1) hm1 r) (decide (r.1 = k)) := by
    ext r; rw [subwordWindow_def, subwordWindow_def]
    by_cases hrk : r.1 = k
    · have hidx : (⟨m + 1 + r.1, by omega⟩ : Fin n) = i := by ext; dsimp [i]; omega
      rw [hidx, bscTransmit_true _ _ i hei, hrk]; cases phi w x i <;> simp
    · have hne : (⟨m + 1 + r.1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i] at this; omega
      rw [bscTransmit_false _ _ _ (he_off _ (by dsimp; omega) (by dsimp; omega) hne)]
      simp [hrk]
  have hpsi_sub :
      psi (historyWindow w (phi w x) ⟨m + 1, by omega⟩) (subwordWindow (phi w x) (m + 1) hm1) =
        subwordWindow x (m + 1) hm1 := by
    ext r; rw [psi_subwordWindow, psi_phi]; rfl
  have hnu : bscNuPrime w (bscTransmit (phi w x) e) (m + 1) hm1 =
      countBit false (fun r : Fin (l + 1) ↦
        xor (subwordWindow x (m + 1) hm1 r) (decide (k ≤ r.1))) := by
    rw [bscNuPrime_eq, nuCount_def, hhist, hsub]
    congr 1; ext r; rw [psi_xor, hpsi_sub, psi_zero_single_bit k hkl r]
  rw [hnu, countBit_def]
  let S_lt : Finset (Fin (l + 1)) := Finset.univ.filter fun r : Fin (l + 1) ↦ r.1 < k
  let S_tr : Finset (Fin (l + 1)) :=
    Finset.univ.filter fun r : Fin (l + 1) ↦ subwordWindow x (m + 1) hm1 r = true
  have hsub_union :
      (Finset.univ.filter fun r : Fin (l + 1) ↦
        xor (subwordWindow x (m + 1) hm1 r) (decide (k ≤ r.1)) = false) ⊆ S_lt ∪ S_tr := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_lt, S_tr] at hr ⊢
    by_cases hkr : k ≤ r.1
    · right; simp only [hkr, decide_true, Bool.xor_true] at hr
      cases hx : subwordWindow x (m + 1) hm1 r <;> simp_all
    · left; omega
  have hS_lt_card : S_lt.card ≤ k := by
    have hinj : Set.InjOn (fun r : Fin (l + 1) ↦ r.1) S_lt := fun r₁ _ r₂ _ h ↦ Fin.ext h
    have himg : Finset.image (fun r : Fin (l + 1) ↦ r.1) S_lt ⊆ Finset.range k := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    calc
      S_lt.card = (Finset.image (fun r : Fin (l + 1) ↦ r.1) S_lt).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card himg
      _ = k := Finset.card_range k
  have hStr : S_tr.card = countBit true (subwordWindow x (m + 1) hm1) := by rw [countBit_def]
  exact (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma sum_bernoulliWordProb_countBit_false_lt {m Δ : ℕ} (hm : 0 < m)
    (hΔ1 : 1 ≤ Δ) (hΔm : Δ ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔ_low : ((Δ - 1 : ℕ) : ℝ) ≤ (m : ℝ) * p) :
    (∑ u : Fin m → Bool, if countBit false u < Δ then bernoulliWordProb p u else 0) ≤
      Real.exp (-2 * (m : ℝ) * (p - ((Δ - 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) := by
  rw [sum_bernoulliWordProb_filter_countBit_false m p (· < Δ)]
  have hfilt : (Finset.range (m + 1)).filter (· < Δ) = Finset.range ((Δ - 1) + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  exact claim1_hoeffding_lower_tail hm (by omega) hp0 hp1 hΔ_low

private lemma sum_bernoulliWordProb_countBit_true_ge {m k : ℕ} (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmk : (m : ℝ) * (1 - p) ≤ (k : ℝ)) :
    (∑ u : Fin m → Bool, if k ≤ countBit true u then bernoulliWordProb p u else 0) ≤
      Real.exp (-2 * (m : ℝ) * ((k : ℝ) / (m : ℝ) - (1 - p)) ^ 2) := by
  let complEquiv : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun u j ↦ !(u j), fun u j ↦ !(u j), fun u ↦ by ext j; simp, fun u ↦ by ext j; simp⟩
  have hprob : ∀ u, bernoulliWordProb p (complEquiv u) = bernoulliWordProb (1 - p) u := fun u ↦ by
    rw [bernoulliWordProb_eq_pow_countBit, bernoulliWordProb_eq_pow_countBit]
    change p ^ countBit false (fun j ↦ !(u j)) * (1 - p) ^ countBit true (fun j ↦ !(u j)) = _
    rw [countBit_not, countBit_not, Bool.not_false, Bool.not_true]; ring
  have hcnt : ∀ u, countBit true (complEquiv u) = countBit false u := fun u ↦ by
    change countBit true (fun j ↦ !(u j)) = countBit false u
    rw [countBit_not, Bool.not_true]
  rw [← Equiv.sum_comp complEquiv
    (fun u ↦ if k ≤ countBit true u then bernoulliWordProb p u else 0)]
  simp_rw [hcnt, hprob]
  rw [sum_bernoulliWordProb_filter_countBit_false m (1 - p) (fun j ↦ k ≤ j)]
  exact claim1_hoeffding_upper_tail hm (by linarith) (by linarith) hmk

private lemma pair_err_window_sum_le {l n K : ℕ} (hK : 1 ≤ K) (u v : Fin n → Bool) :
    let M : Finset (Fin n) :=
      Finset.univ.filter fun m : Fin n ↦ 3 * l ≤ m.1 ∧ m.1 + 2 * l + K < n
    (∑ m ∈ M, if h : m.1 + 1 < n then
        if u m ≠ v m ∨ u ⟨m.1 + 1, h⟩ ≠ v ⟨m.1 + 1, h⟩ then (1 : ℝ) else 0
      else 0) ≤ 2 * (hammingDist u v : ℝ) := by
  intro M
  let shift : Fin n → Fin n := fun m ↦ if h : m.1 + 1 < n then ⟨m.1 + 1, h⟩ else m
  have hinj : Set.InjOn shift M := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, M] at hm₁ hm₂
    have h1 : m₁.1 + 1 < n := by omega
    have h2 : m₂.1 + 1 < n := by omega
    dsimp [shift] at heq; simp only [h1, h2, ↓reduceDIte] at heq
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  have hsplit : (∑ m ∈ M, if h : m.1 + 1 < n then
        if u m ≠ v m ∨ u ⟨m.1 + 1, h⟩ ≠ v ⟨m.1 + 1, h⟩ then (1 : ℝ) else 0 else 0) ≤
      (∑ m ∈ M, if u m ≠ v m then (1 : ℝ) else 0) +
        (∑ m ∈ M, if u (shift m) ≠ v (shift m) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M] at hm
    have hm1 : m.1 + 1 < n := by omega
    dsimp [shift]; simp only [hm1, ↓reduceDIte]; split_ifs <;> simp_all
  have hle1 : (∑ m ∈ M, if u m ≠ v m then (1 : ℝ) else 0) ≤ (hammingDist u v : ℝ) := by
    rw [hammingDist_eq_sum_ite]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ by split_ifs <;> norm_num
  have hle2 :
      (∑ m ∈ M, if u (shift m) ≠ v (shift m) then (1 : ℝ) else 0) ≤ (hammingDist u v : ℝ) := by
    rw [← Finset.sum_image (f := fun j ↦ if u j ≠ v j then (1 : ℝ) else 0) hinj,
      hammingDist_eq_sum_ite]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ by split_ifs <;> norm_num
  linarith only [hsplit, hle1, hle2]

private lemma single_flip_lower_bound_at_m {Δ l n K : ℕ}
    (hl : 1 ≤ l) (hK2 : 2 ≤ K) (hKl : K ≤ l)
    (hΔ1 : 1 ≤ Δ) (hΔ_le : Δ ≤ l + 1)
    {p π : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hΔ_low : ((Δ - 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * p)
    (hΔ_high : ((l + 1 : ℕ) : ℝ) * (1 - p) + (K : ℝ) ≤ (Δ : ℝ))
    (m : Fin n) (hm_lo : 3 * l ≤ m.1) (hm_hi : m.1 + 2 * l + K < n) :
    ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) *
        (1 - Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) -
          Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (((Δ - (K - 1) : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2)) ≤
      (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (if h : m.1 + 1 < n then
              if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
                 bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠
                   x ⟨m.1 + 1, h⟩
              then (1 : ℝ) else 0
            else 0) := by
  have hm1n : m.1 + 1 < n := by omega
  have hml : m.1 - l + l < n := by omega
  have hm1 : m.1 + 1 + l < n := by omega
  have hK_lt_Δ : K < Δ := by
    have hpos : 0 < ((l + 1 : ℕ) : ℝ) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp1)
    exact_mod_cast (by linarith : (K : ℝ) < (Δ : ℝ))
  let goodX : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦
    Δ ≤ countBit false (subwordWindow x (m.1 - l) hml) ∧
    countBit true (subwordWindow x (m.1 + 1) hm1) + (K - 1) < Δ
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x :=
    bernoulliWordProb_nonneg hp0 hp1.le
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e :=
    bernoulliWordProb_nonneg (by linarith) (by linarith)
  have hgoodX_prob :
      1 - Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) -
          Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (((Δ - (K - 1) : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2) ≤
        ∑ x ∈ goodX, bernoulliWordProb p x := by
    have hbad1 :
        (∑ x : Fin n → Bool, if countBit false (subwordWindow x (m.1 - l) hml) < Δ then
            bernoulliWordProb p x else 0) ≤
          Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [show (∑ x : Fin n → Bool, if countBit false (subwordWindow x (m.1 - l) hml) < Δ then
            bernoulliWordProb p x else 0) =
          ∑ x : Fin n → Bool, bernoulliWordProb p x *
            (if countBit false (subwordWindow x (m.1 - l) hml) < Δ then 1 else 0) from
          Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring,
        sum_bernoulliWordProb_subwordWindow p (m.1 - l) hml
          (fun u ↦ if countBit false u < Δ then (1 : ℝ) else 0),
        show (∑ u : Fin (l + 1) → Bool, bernoulliWordProb p u *
            (if countBit false u < Δ then (1 : ℝ) else 0)) =
          ∑ u : Fin (l + 1) → Bool, if countBit false u < Δ then bernoulliWordProb p u else 0 from
          Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring]
      exact sum_bernoulliWordProb_countBit_false_lt (by omega) hΔ1 hΔ_le hp0 hp1.le hΔ_low
    have hbad2 :
        (∑ x : Fin n → Bool, if Δ - (K - 1) ≤ countBit true (subwordWindow x (m.1 + 1) hm1) then
            bernoulliWordProb p x else 0) ≤
          Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (((Δ - (K - 1) : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2) := by
      rw [show (∑ x : Fin n → Bool,
            if Δ - (K - 1) ≤ countBit true (subwordWindow x (m.1 + 1) hm1) then
              bernoulliWordProb p x else 0) =
          ∑ x : Fin n → Bool, bernoulliWordProb p x *
            (if Δ - (K - 1) ≤ countBit true (subwordWindow x (m.1 + 1) hm1) then 1 else 0) from
          Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring,
        sum_bernoulliWordProb_subwordWindow p (m.1 + 1) hm1
          (fun u ↦ if Δ - (K - 1) ≤ countBit true u then (1 : ℝ) else 0),
        show (∑ u : Fin (l + 1) → Bool, bernoulliWordProb p u *
            (if Δ - (K - 1) ≤ countBit true u then (1 : ℝ) else 0)) =
          ∑ u : Fin (l + 1) → Bool,
            if Δ - (K - 1) ≤ countBit true u then bernoulliWordProb p u else 0 from
          Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring]
      have hmk : ((l + 1 : ℕ) : ℝ) * (1 - p) ≤ ((Δ - (K - 1) : ℕ) : ℝ) := by
        have hK_sub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        rw [Nat.cast_sub (by omega : K - 1 ≤ Δ)]; linarith only [hΔ_high, hK_sub]
      exact sum_bernoulliWordProb_countBit_true_ge (by omega) hp0 hp1.le hmk
    have hgood_eq : (∑ x ∈ goodX, bernoulliWordProb p x) =
        ∑ x : Fin n → Bool, if x ∈ goodX then bernoulliWordProb p x else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsplit : (1 : ℝ) ≤ (∑ x ∈ goodX, bernoulliWordProb p x) +
        (∑ x : Fin n → Bool, if countBit false (subwordWindow x (m.1 - l) hml) < Δ then
          bernoulliWordProb p x else 0) +
        (∑ x : Fin n → Bool, if Δ - (K - 1) ≤ countBit true (subwordWindow x (m.1 + 1) hm1) then
          bernoulliWordProb p x else 0) := by
      rw [← sum_bernoulliWordProb n p, hgood_eq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx := hprob_x x
      by_cases hx1 : Δ ≤ countBit false (subwordWindow x (m.1 - l) hml) <;>
        by_cases hx2 : countBit true (subwordWindow x (m.1 + 1) hm1) + (K - 1) < Δ
      · have hmem : x ∈ goodX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩
        simp [hmem]; split_ifs <;> linarith only [hx]
      · have hge2 : Δ - (K - 1) ≤ countBit true (subwordWindow x (m.1 + 1) hm1) := by omega
        simp [goodX, hx1, hx2, hge2]; split_ifs <;> linarith only [hx]
      · have hlt1 : countBit false (subwordWindow x (m.1 - l) hml) < Δ := by omega
        simp [goodX, hx1, hlt1]; split_ifs <;> linarith only [hx]
      · have hlt1 : countBit false (subwordWindow x (m.1 - l) hml) < Δ := by omega
        simp [goodX, hx1, hlt1]; split_ifs <;> linarith only [hx]
    linarith only [hbad1, hbad2, hsplit]
  let I_m : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m.1 + 2 ≤ i.1 ∧ i.1 ≤ m.1 + K
  have hI_card : I_m.card = K - 1 := by
    rw [← Fintype.card_fin (K - 1), ← Finset.card_univ]
    refine (Finset.card_bij
      (fun (j : Fin (K - 1)) _ ↦ (⟨m.1 + 2 + j.1, by omega⟩ : Fin n))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi ↦ ⟨⟨i.1 - (m.1 + 2), by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)).symm
  let inE (i : Fin n) (e : Fin n → Bool) : Prop :=
    e i = true ∧ ∀ t : Fin n, i.1 ≤ 3 * l + t.1 → t.1 ≤ i.1 + 2 * l → t ≠ i → e t = false
  have hinE_disj : ∀ i₁ ∈ I_m, ∀ i₂ ∈ I_m, i₁ ≠ i₂ → ∀ e, ¬(inE i₁ e ∧ inE i₂ e) := by
    intro i₁ hi₁ i₂ hi₂ hne e ⟨he₁, he₂⟩
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    have hfalse : e i₂ = false := he₁.2 i₂ (by omega) (by omega) hne.symm
    rw [he₂.1] at hfalse; exact Bool.false_ne_true hfalse.symm
  have herr_of_inE : ∀ (w : Fin l → Bool), ∀ x ∈ goodX, ∀ i ∈ I_m, ∀ (e : Fin n → Bool),
      inE i e →
      bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
        bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, hm1n⟩ ≠
          x ⟨m.1 + 1, hm1n⟩ := by
    intro w x hx i hi e ⟨hei_t, hei_off⟩
    have hx' := (Finset.mem_filter.mp hx).2; have hi' := (Finset.mem_filter.mp hi).2
    let v' := bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e)
    let j₀ : Fin n := ⟨m.1 - l, by omega⟩; let j₁ : Fin n := ⟨m.1 + 1, hm1n⟩
    have hv'0 : v' j₀ = phi w x j₀ := by
      have hj₀_lt : j₀.1 + l < n := by dsimp [j₀]; omega
      have hmask0 : ∀ t ∈ ecNeighborFinset l j₀, e t = false := fun t ht ↦ by
        rw [ecNeighborFinset_def, Finset.mem_filter] at ht
        exact hei_off t (by dsimp [j₀] at ht; omega) (by dsimp [j₀] at ht; omega)
          (fun h ↦ by subst h; dsimp [j₀] at ht; omega)
      have hej₀ : e j₀ = false := hei_off j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega)
      have hiff := bscPreDecodeWithDelta_ne_iff_of_neighbors_intact Δ w x e j₀ hj₀_lt hmask0
      simp only [hej₀, Bool.false_eq_true, ↓reduceIte] at hiff
      by_contra hne
      have hlt : countBit false (subwordWindow x (m.1 - l) hml) < Δ := hiff.mp hne
      omega
    have hv'1 : v' j₁ ≠ phi w x j₁ := by
      let k : ℕ := i.1 - (m.1 + 1)
      have hi_eq : (⟨(m.1 + 1) + k, by omega⟩ : Fin n) = i := by ext; dsimp [k]; omega
      have hei' : e ⟨(m.1 + 1) + k, by omega⟩ = true := by rw [hi_eq]; exact hei_t
      have he_off' : ∀ t : Fin n, m.1 + 1 ≤ l + t.1 → t.1 ≤ m.1 + 1 + l →
          t ≠ ⟨(m.1 + 1) + k, by omega⟩ → e t = false := fun t ht1 ht2 htne ↦ by
        rw [hi_eq] at htne; exact hei_off t (by omega) (by omega) htne
      have hnu_le :=
        bscNuPrime_single_right_flip_le w x e m.1 k (by dsimp [k]; omega) hm1 hei' he_off'
      have hnu_lt : bscNuPrime w (bscTransmit (phi w x) e) (m.1 + 1) hm1 < Δ := by
        dsimp [k] at hnu_le; omega
      have hej₁ : e j₁ = false := hei_off j₁ (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j₁] at this; omega)
      have hv1_eq : v' j₁ = !(phi w x j₁) := by
        change bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) j₁ = !(phi w x j₁)
        rw [bscPreDecodeWithDelta_eq]
        have hj₁_lt : j₁.1 + l < n := by dsimp [j₁]; omega
        have hnot_le : ¬(Δ ≤ bscNuPrime w (bscTransmit (phi w x) e) j₁.1 hj₁_lt) := by
          change ¬(Δ ≤ bscNuPrime w (bscTransmit (phi w x) e) (m.1 + 1) hm1); omega
        simp only [hj₁_lt, ↓reduceDIte, hnot_le, ↓reduceIte]
        rw [bscTransmit_false _ _ j₁ hej₁]
      rw [hv1_eq]; cases phi w x j₁ <;> simp
    let δ : Fin n → Bool := fun j ↦ xor (v' j) (phi w x j)
    have hv_eq : bscPreDecodeWithDelta Δ w (bscTransmit (phi w x) e) =
        fun j ↦ xor (phi w x j) (δ j) := by
      ext j; change v' j = xor (phi w x j) (xor (v' j) (phi w x j))
      cases v' j <;> cases phi w x j <;> rfl
    have hδ0 : δ j₀ = false := by dsimp [δ]; rw [hv'0]; simp
    have hδ1 : δ j₁ = true := by
      dsimp [δ]; revert hv'1; cases v' j₁ <;> cases phi w x j₁ <;> simp
    have hx_xor :
        xor (xor (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m) (x m))
            (xor (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) j₁) (x j₁)) = true := by
      rw [bscDecodeWithDelta_eq, hv_eq]
      rw [psi_xor w (phi w x) δ m, psi_xor w (phi w x) δ j₁, psi_phi]
      have hx1 : xor (xor (x m) (psi (fun _ : Fin l ↦ false) δ m)) (x m) =
          psi (fun _ : Fin l ↦ false) δ m := by
        cases x m <;> cases psi (fun _ : Fin l ↦ false) δ m <;> rfl
      have hx2 : xor (xor (x j₁) (psi (fun _ : Fin l ↦ false) δ j₁)) (x j₁) =
          psi (fun _ : Fin l ↦ false) δ j₁ := by
        cases x j₁ <;> cases psi (fun _ : Fin l ↦ false) δ j₁ <;> rfl
      rw [hx1, hx2]
      have htel := psi_zero_xor_succ hl δ m.1 (by omega) hm1n
      rw [show (⟨m.1, by omega⟩ : Fin n) = m from Fin.ext rfl,
        show (⟨m.1 + 1, hm1n⟩ : Fin n) = j₁ from rfl] at htel
      rw [htel, show (⟨m.1 - l, by omega⟩ : Fin n) = j₀ from rfl, hδ0, hδ1]; rfl
    by_contra hnot; push Not at hnot
    have hnot2 : bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) j₁ = x j₁ := hnot.2
    rw [hnot.1, hnot2] at hx_xor
    cases x m <;> cases x j₁ <;> simp at hx_xor
  have he_sum_ge : ∀ (w : Fin l → Bool), ∀ x ∈ goodX,
      ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) ≤
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (if h : m.1 + 1 < n then
            if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
               bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠
                 x ⟨m.1 + 1, h⟩
            then (1 : ℝ) else 0
          else 0) := by
    intro w x hx; classical
    have hi_prob : ∀ i ∈ I_m, π * (1 - π) ^ (5 * l) ≤
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * (if inE i e then (1 : ℝ) else 0) := by
      intro i hi
      let S₀ : Finset (Fin n) :=
        Finset.univ.filter fun t : Fin n ↦ i.1 ≤ 3 * l + t.1 ∧ t.1 ≤ i.1 + 2 * l ∧ t ≠ i
      have hdisj : Disjoint S₀ {i} := Finset.disjoint_singleton_right.mpr (by simp [S₀])
      have hiff : ∀ e : Fin n → Bool,
          inE i e ↔
            (∀ t ∈ S₀, e t = false) ∧ (∀ t ∈ ({i} : Finset (Fin n)), e t = true) := fun e ↦ by
        simp only [inE, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          forall_eq]
        constructor <;> rintro ⟨ha, hb⟩
        · exact ⟨fun t ⟨ht1, ht2, htne⟩ ↦ hb t ht1 ht2 htne, ha⟩
        · exact ⟨hb, fun t ht1 ht2 htne ↦ ha t ⟨ht1, ht2, htne⟩⟩
      have hcyl : (∑ e : Fin n → Bool,
          bernoulliWordProb (1 - π) e * (if inE i e then (1 : ℝ) else 0)) =
          (1 - π) ^ S₀.card * π := by
        have h1 : (∑ e : Fin n → Bool,
            bernoulliWordProb (1 - π) e * (if inE i e then (1 : ℝ) else 0)) =
            ∑ e : Fin n → Bool,
              if (∀ t ∈ S₀, e t = false) ∧ (∀ t ∈ ({i} : Finset (Fin n)), e t = true) then
                bernoulliWordProb (1 - π) e else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [if_congr (hiff e) rfl rfl]; split_ifs <;> ring
        rw [h1, sum_bernoulliWordProb_cylinder (1 - π) S₀ {i} hdisj]
        simp [Finset.card_singleton]
      have hS₀_card : S₀.card ≤ 5 * l := by
        have hinj : Set.InjOn (fun t : Fin n ↦ t.1 + 3 * l - i.1) S₀ := fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp ht₁).2.1; have h2 := (Finset.mem_filter.mp ht₂).2.1
          exact Fin.ext (by dsimp at heq; omega)
        have himg : Finset.image (fun t : Fin n ↦ t.1 + 3 * l - i.1) S₀ ⊆
            (Finset.range (5 * l + 1)).erase (3 * l) := fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
          have ht' := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_erase, Finset.mem_range]
          exact ⟨fun h ↦ ht'.2.2 (Fin.ext (by omega)), by omega⟩
        calc
          S₀.card = (Finset.image (fun t : Fin n ↦ t.1 + 3 * l - i.1) S₀).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range (5 * l + 1)).erase (3 * l)).card := Finset.card_le_card himg
          _ = 5 * l := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
            omega
      rw [hcyl]
      have hpow : (1 - π) ^ (5 * l) ≤ (1 - π) ^ S₀.card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hS₀_card
      calc π * (1 - π) ^ (5 * l) = (1 - π) ^ (5 * l) * π := by ring
        _ ≤ (1 - π) ^ S₀.card * π := mul_le_mul_of_nonneg_right hpow hπ0
    have hpt : ∀ e : Fin n → Bool, (∑ i ∈ I_m, if inE i e then (1 : ℝ) else 0) ≤
        if h : m.1 + 1 < n then
          if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
             bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠ x ⟨m.1 + 1, h⟩
          then (1 : ℝ) else 0
        else 0 := fun e ↦ by
      by_cases hex : ∃ i₀ ∈ I_m, inE i₀ e
      · rcases hex with ⟨i₀, hi₀, he₀⟩
        have hsum1 : (∑ i ∈ I_m, if inE i e then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [he₀]
          · intro i hi hne
            simp [show ¬inE i e from fun h ↦ hinE_disj i hi i₀ hi₀ hne e ⟨h, he₀⟩]
          · intro hnot; exact absurd hi₀ hnot
        have herr := herr_of_inE w x hx i₀ hi₀ e he₀
        rw [hsum1]; simp only [hm1n, ↓reduceDIte, herr, ↓reduceIte, le_refl]
      · push Not at hex
        rw [Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]]; split_ifs <;> norm_num
    calc
      ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) = ∑ _i ∈ I_m, π * (1 - π) ^ (5 * l) := by
        rw [Finset.sum_const, hI_card, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ I_m, ∑ e : Fin n → Bool,
            bernoulliWordProb (1 - π) e * (if inE i e then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i hi ↦ hi_prob i hi
      _ = ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ i ∈ I_m, if inE i e then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hpt e) (hprob_e e)
  have hC_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hπ0) (pow_nonneg (by linarith) _)
  have hwx : ∀ w : Fin l → Bool,
      ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * (∑ x ∈ goodX, bernoulliWordProb p x) ≤
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (if h : m.1 + 1 < n then
              if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
                 bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠ x ⟨m.1 + 1, h⟩
              then (1 : ℝ) else 0 else 0) := fun w ↦ by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hprob_x x)
        (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hprob_e e) (by split_ifs <;> norm_num)))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (he_sum_ge w x hx) (hprob_x x)
  have hw_avg :
      ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * (∑ x ∈ goodX, bernoulliWordProb p x) ≤
        (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (if h : m.1 + 1 < n then
              if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
                 bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠ x ⟨m.1 + 1, h⟩
              then (1 : ℝ) else 0 else 0) := by
    have h1 : ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * (∑ x ∈ goodX, bernoulliWordProb p x) =
        (2 : ℝ) ^ (-(l : ℤ)) * ∑ _w : Fin l → Bool,
          ((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * (∑ x ∈ goodX, bernoulliWordProb p x) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        show ((Finset.univ : Finset (Fin l → Bool)).card : ℝ) = ∑ _w : Fin l → Bool, (1 : ℝ) from
          by rw [Finset.sum_const, nsmul_eq_mul, mul_one],
        two_zpow_neg_mul_sum_ones, one_mul]
    rw [h1]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hwx w) (by positivity)
  exact (mul_le_mul_of_nonneg_left hgoodX_prob hC_nn).trans hw_avg

/-- **Finite-Block Single-Flip Lower Bound for $Code_{BSC}$**:
for $1 \le l$, $2 \le K \le l$, $5 l + K < n$, $1 \le \Delta \le l + 1$ with
$\Delta - 1 \le (l + 1) p$ and $(l + 1)(1 - p) + K \le \Delta$, $0 \le p < 1$, and
$0 \le \pi \le 1$, any isolated single flip in $[m + 2, m + K]$ forces a decoding error at
position $m$ or $m + 1$, giving an explicit lower bound of order $\pi (1 - \pi)^{5l}$ on
`bscBERWithDelta Δ l n p π`. -/
theorem bscBERWithDelta_single_flip_lower_bound {Δ l n K : ℕ}
    (hl : 1 ≤ l) (hK2 : 2 ≤ K) (hKl : K ≤ l) (hn : 5 * l + K < n)
    (hΔ1 : 1 ≤ Δ) (hΔ_le : Δ ≤ l + 1)
    {p π : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hΔ_low : ((Δ - 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * p)
    (hΔ_high : ((l + 1 : ℕ) : ℝ) * (1 - p) + (K : ℝ) ≤ (Δ : ℝ)) :
    (((n : ℝ) - 5 * (l : ℝ) - (K : ℝ)) / (2 * (n : ℝ))) * ((K - 1 : ℕ) : ℝ) *
        π * (1 - π) ^ (5 * l) *
        (1 - Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) -
          Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
            (((Δ - (K - 1) : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2)) ≤
      bscBERWithDelta Δ l n p π := by
  let M : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ 3 * l ≤ m.1 ∧ m.1 + 2 * l + K < n
  have hM_card : M.card = n - 5 * l - K := by
    rw [← Fintype.card_fin (n - 5 * l - K), ← Finset.card_univ]
    refine (Finset.card_bij
      (fun (j : Fin (n - 5 * l - K)) _ ↦ (⟨3 * l + j.1, by omega⟩ : Fin n))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨m.1 - 3 * l, by have := (Finset.mem_filter.mp hm).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hm).2; dsimp; omega)⟩)).symm
  let tailFactor : ℝ :=
    1 - Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        (p - ((Δ - 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) -
      Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        (((Δ - (K - 1) : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) - (1 - p)) ^ 2)
  let err (w : Fin l → Bool) (x e : Fin n → Bool) (m : Fin n) : ℝ :=
    if h : m.1 + 1 < n then
      if bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) m ≠ x m ∨
         bscDecodeWithDelta Δ w (bscTransmit (phi w x) e) ⟨m.1 + 1, h⟩ ≠ x ⟨m.1 + 1, h⟩
      then (1 : ℝ) else 0
    else 0
  have hm_sum : (M.card : ℝ) * (((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * tailFactor) ≤
      ∑ m ∈ M, (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
        bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * err w x e m := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm' := (Finset.mem_filter.mp hm).2
    exact single_flip_lower_bound_at_m hl hK2 hKl hΔ1 hΔ_le hp0 hp1 hπ0 hπ1 hΔ_low hΔ_high
      m hm'.1 hm'.2
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x :=
    bernoulliWordProb_nonneg hp0 hp1.le
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e :=
    bernoulliWordProb_nonneg (by linarith) (by linarith)
  have hswap :
      (∑ m ∈ M, (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
        bernoulliWordProb p x * ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * err w x e m) =
        (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
          bernoulliWordProb p x * ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ m ∈ M, err w x e m := by
    simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h1 : (∑ m ∈ M, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * err w x e m) =
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ m ∈ M, ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * err w x e m := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    rw [h1]; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
  have hham :
      (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * ∑ m ∈ M, err w x e m ≤
        2 * ((2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
          bernoulliWordProb p x * ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ)) := by
    have hs : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * ∑ m ∈ M, err w x e m ≤
          2 * ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ) := by
      intro w x; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
      have hle := pair_err_window_sum_le (K := K) (l := l) (by omega)
        (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x
      have := mul_le_mul_of_nonneg_left hle (hprob_e e); linarith
    have hw_le : ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * ∑ m ∈ M, err w x e m ≤
        2 * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hs w x) (hprob_x x); linarith
    have := mul_le_mul_of_nonneg_left hw_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(l : ℤ)))
    linarith
  have hn_pos_nat : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos_nat.ne'
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hn_pos_nat)
  have hcomb : (M.card : ℝ) * (((K - 1 : ℕ) : ℝ) * π * (1 - π) ^ (5 * l) * tailFactor) ≤
      2 * (n : ℝ) * bscBERWithDelta Δ l n p π := by
    have h1 := (hm_sum.trans_eq hswap).trans hham
    rw [bscBERWithDelta_eq]
    calc
      _ ≤ 2 * ((2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
            bernoulliWordProb p x * ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
              (hammingDist (bscDecodeWithDelta Δ w (bscTransmit (phi w x) e)) x : ℝ)) := h1
      _ = _ := by field_simp [hn_ne]
  have hdiv := div_le_div_of_nonneg_right hcomb hn_pos.le
  rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  have hM_cast : (M.card : ℝ) = (n : ℝ) - 5 * (l : ℝ) - (K : ℝ) := by
    rw [hM_card, Nat.cast_sub (by omega : K ≤ n - 5 * l), Nat.cast_sub (by omega : 5 * l ≤ n)]
    push_cast; ring
  rw [hM_cast] at hdiv
  refine le_trans ?_ hdiv
  dsimp [tailFactor]; ring_nf; exact le_rfl

/-- **Disproof of $BER(Code_{BSC}) = o(\pi)$ for all $\gamma \in (0, 1)$**:
when $p \in (1/2, 1)$, $\gamma \in (0, 1)$, $l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and
$n(\pi) \ge 1/\pi$ eventually as $\pi \to 0^+$, `bscBER (l π) (n π) p π / π` stays bounded away
from $0$ (at least $1/16$ eventually) and therefore does NOT converge to $0$. -/
theorem bsc_ber_not_isLittleO_pi {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    ¬ Filter.Tendsto (fun π ↦ bscBER (l π) (n π) p π / π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  intro htend
  have hu := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ0)
  let c : ℝ := 2 * ((p - 1 / 2) / 4) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpi_small : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), π ≤ 1 / 20 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  have hpow_big : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      max 3 (4 / (p - 1 / 2)) ≤ π ^ (-γ) :=
    hu.eventually_ge_atTop _
  have h1mg_small : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), π ^ (1 - γ) ≤ 1 / 20 :=
    (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 - γ)).eventually
      (Iic_mem_nhds (by norm_num))
  have hexp_small : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.exp (-c * π ^ (-γ)) ≤ 1 / 4 :=
    (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hber_small : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      bscBER (l π) (n π) p π / π < 1 / 16 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hcontra : ∀ᶠ π : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [eventually_pos_and_le_half, hl_ev, hn_ev, hpi_small, hpow_big, h1mg_small,
      hexp_small, bscDelta_eventually_gt hp_half hp1 hγ0 hl_ev, hber_small] with
      π ⟨hπ0, hπ_half⟩ hl_eq hn_ge hpi_le hpow_ge h1mg_le hexp_le hgt hlt_ber
    have hl_ge3 : 3 ≤ l π := by
      rw [hl_eq]; exact Nat.le_floor ((le_max_left _ _).trans hpow_ge)
    have hl_le_r : (l π : ℝ) ≤ π ^ (-γ) := by
      rw [hl_eq]; exact Nat.floor_le (Real.rpow_nonneg hπ0.le _)
    have hl_gt_r : π ^ (-γ) < ((l π + 1 : ℕ) : ℝ) := by
      rw [hl_eq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hl_pi : (l π : ℝ) * π ≤ 1 / 20 := by
      have hexp : π ^ (-γ) * π = π ^ (1 - γ) := by
        rw [show π ^ (1 - γ) = π ^ (-γ + 1) by ring_nf, Real.rpow_add hπ0, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_right hl_le_r hπ0.le
      linarith only [h1, hexp, h1mg_le]
    have hn_pos : (0 : ℝ) < (n π : ℝ) := lt_of_lt_of_le (div_pos one_pos hπ0) hn_ge
    have hnp1 : 1 ≤ (n π : ℝ) * π := (div_le_iff₀ hπ0).mp hn_ge |> fun h ↦ by linarith only [h]
    have h5l2_le : 5 * (l π : ℝ) + 2 ≤ (1 / 2 : ℝ) * (n π : ℝ) := by
      have h1 : (5 * (l π : ℝ) + 2) * π ≤ 7 / 20 := by linarith only [hl_pi, hpi_le]
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 5 * (l π : ℝ) + 2) hnp1
      have h3 := mul_le_mul_of_nonneg_right h1 hn_pos.le
      nlinarith only [h2, h3]
    have hn_gt : 5 * l π + 2 < n π := by
      exact_mod_cast (by linarith only [h5l2_le, hn_pos] : 5 * (l π : ℝ) + 2 < (n π : ℝ))
    have hfrac_ge : 1 / 4 ≤ ((n π : ℝ) - 5 * (l π : ℝ) - (2 : ℝ)) / (2 * (n π : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [h5l2_le])
    have hbern : 1 / 2 ≤ (1 - π) ^ (5 * l π) := by
      have hb := one_add_mul_le_pow (by linarith only [hpi_le] : -2 ≤ -π) (5 * l π)
      rw [show (1 + -π : ℝ) = 1 - π by ring] at hb
      push_cast at hb; nlinarith only [hb, hl_pi]
    set Δ := bscDelta p π (l π)
    have hl1_pos : (0 : ℝ) < ((l π + 1 : ℕ) : ℝ) := by positivity
    have hΔ1 : 1 ≤ Δ := one_le_bscDelta p π (l π)
    have hΔ_le : Δ ≤ l π + 1 := bscDelta_le p π (l π)
    have hΔ_low : ((Δ - 1 : ℕ) : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) * p :=
      bscDelta_sub_one_le_mul_p hp_half hp1 hπ_half (l π)
    have h4p : 4 / (p - 1 / 2) ≤ ((l π + 1 : ℕ) : ℝ) :=
      ((le_max_right _ _).trans hpow_ge).trans hl_gt_r.le
    have hmul_4 : 4 ≤ ((l π + 1 : ℕ) : ℝ) * (p - 1 / 2) :=
      (div_le_iff₀ (sub_pos.mpr hp_half)).mp h4p
    have hinv_l1 : 1 / ((l π + 1 : ℕ) : ℝ) ≤ (p - 1 / 2) / 4 :=
      (div_le_iff₀ hl1_pos).mpr (by linarith only [hmul_4])
    have hΔ_high : ((l π + 1 : ℕ) : ℝ) * (1 - p) + (2 : ℝ) ≤ (Δ : ℝ) := by
      linarith only [hmul_4, hgt]
    have h2r : (2 : ℝ) * ((Δ - 1 : ℕ) : ℝ) ≤ ((l π + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := bscDelta_le_half_succ hp_half hp1 hπ_half (l π); omega :
        2 * (Δ - 1) ≤ l π + 1)
    have hm1 : (p - 1 / 2) / 4 ≤ p - ((Δ - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) := by
      have hdiv : ((Δ - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_iff₀ hl1_pos).mpr (by linarith only [h2r])
      linarith only [hdiv, hp_half]
    have hm2 : (p - 1 / 2) / 4 ≤
        ((Δ - (2 - 1) : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) - (1 - p) := by
      have hcast : ((Δ - (2 - 1) : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 - 1 ≤ Δ)]; norm_num
      have hsub_div : ((Δ : ℝ) - 1) / ((l π + 1 : ℕ) : ℝ) =
          (Δ : ℝ) / ((l π + 1 : ℕ) : ℝ) - 1 / ((l π + 1 : ℕ) : ℝ) := sub_div _ _ _
      have hdiv_gt : 3 / 4 - p / 2 < (Δ : ℝ) / ((l π + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ hl1_pos).mpr (by linarith only [hgt])
      rw [hcast, hsub_div]
      linarith only [hdiv_gt, hinv_l1]
    set t1 := Real.exp (-2 * ((l π + 1 : ℕ) : ℝ) *
      (p - ((Δ - 1 : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ)) ^ 2)
    set t2 := Real.exp (-2 * ((l π + 1 : ℕ) : ℝ) *
      (((Δ - (2 - 1) : ℕ) : ℝ) / ((l π + 1 : ℕ) : ℝ) - (1 - p)) ^ 2)
    have hexp1 : t1 ≤ 1 / 4 :=
      (exp_neg_two_mul_le hc_pos rfl (by linarith only [hp_half]) hm1 hl_gt_r).trans hexp_le
    have hexp2 : t2 ≤ 1 / 4 :=
      (exp_neg_two_mul_le hc_pos rfl (by linarith only [hp_half]) hm2 hl_gt_r).trans hexp_le
    have hlow := bscBERWithDelta_single_flip_lower_bound (by omega : 1 ≤ l π) le_rfl
      (by omega : 2 ≤ l π) hn_gt hΔ1 hΔ_le (by linarith only [hp_half]) hp1 hπ0.le
      (by linarith only [hπ_half]) hΔ_low hΔ_high
    rw [← bscBER_eq] at hlow
    have htail_ge : (1 / 2 : ℝ) ≤ 1 - t1 - t2 := by linarith only [hexp1, hexp2]
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one] at hlow
    have hC : (1 / 16 : ℝ) * π ≤
        (((n π : ℝ) - 5 * (l π : ℝ) - (2 : ℝ)) / (2 * (n π : ℝ))) * π *
          (1 - π) ^ (5 * l π) * (1 - t1 - t2) := by
      have h1 : ((1 / 4 : ℝ) * π * (1 / 2)) * (1 / 2) ≤ _ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfrac_ge hπ0.le) hbern (by norm_num)
          (by positivity)) htail_ge (by norm_num) (by positivity)
      linarith only [h1]
    exact absurd (((le_div_iff₀ hπ0).mpr (hC.trans hlow)).trans_lt hlt_ber) (by norm_num)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact absurd (Filter.Eventually.exists hcontra) (by simp)

/-- **Refutation of `.tex` L414 ($BER(Code_{BSC}) = \pi \, o(\pi)$)**:
for all $\gamma \in (0, 1)$, $p \in (1/2, 1)$, $l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and
$n(\pi) \ge 1/\pi$, `bscBER (l π) (n π) p π / π^2` does NOT converge to $0$ as $\pi \to 0^+$. -/
theorem bsc_ber_not_isLittleO_sq {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    ¬ Filter.Tendsto (fun π ↦ bscBER (l π) (n π) p π / (π ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  intro htend_sq
  apply bsc_ber_not_isLittleO_pi hp_half hp1 hγ0 hγ1 hl_ev hn_ev
  have hmul : Filter.Tendsto (fun π ↦ (bscBER (l π) (n π) p π / (π ^ 2)) * π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 * 0)) :=
    htend_sq.mul (continuousWithinAt_id : ContinuousWithinAt (fun π : ℝ ↦ π) (Set.Ioi 0) 0)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with π (hπ : 0 < π)
  field_simp [hπ.ne']

/-- Non-vacuity witness for `bsc_ber_not_isLittleO_pi` and `bsc_ber_not_isLittleO_sq`. -/
theorem bsc_ber_not_isLittleO_sq_nonvacuous :
    let p : ℝ := 3 / 4; let γ : ℝ := 1 / 2
    let l : ℝ → ℕ := fun π ↦ Nat.floor (π ^ (-γ))
    let n : ℝ → ℕ := fun π ↦ Nat.ceil (1 / π)
    (1 / 2 < p ∧ p < 1 ∧ 0 < γ ∧ γ < 1 ∧
      (∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ))) ∧
      (∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ))) ∧
    ¬ Filter.Tendsto (fun π ↦ bscBER (l π) (n π) p π / (π ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, Eventually.of_forall fun _ ↦ rfl,
    Eventually.of_forall fun _ ↦ Nat.le_ceil _⟩, bsc_ber_not_isLittleO_sq (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ Nat.le_ceil _)⟩

end Papers.arxiv_2601_06447
