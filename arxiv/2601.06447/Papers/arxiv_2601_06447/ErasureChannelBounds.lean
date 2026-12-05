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

public import Papers.arxiv_2601_06447.ChannelPreliminaries

/-!
# Erasure Channel Bit Error Rate Bounds (Theorem 2 and Hoeffding Asymptotics)

This module formalizes Theorem 2 (eq. (11), Section 3.A lines 341–356) and its Hoeffding
exponential decay corollary (Section 3.A lines 368–374) from Boris Ryabko, *"Error correction
methods based on two-faced processes"* (`arXiv:2601.06447v1`):

1. **Literal printed eq. (11) option-ii ML decoding bound** (`ecOption2ErrorProb_le_printed`):
   Establishes the literal printed eq. (11) upper summation bound on `ecOption2ErrorProb l p`
   (recorded in `ChannelPreliminaries.lean` alongside `ecOption2ErrorProb_le_sharp`).
2. **Bit error rate $BER(Code_{EC})$ and Theorem 2** (`ecBER`, `ecPositionErrorProb`,
   `ecBER_le_sum_ecPositionErrorProb`, `ecPositionErrorProb_eq`, `thm2_ec_ber_bound_sharp`,
   `thm2_ec_ber_bound`):
   Formalizes the expected bit error rate $BER(Code_{EC})$, proves the exact per-position pre-decode
   error identity, and establishes Theorem 2 (eq. (11)) in both its sharp minority-tail form and its
   literal printed form.
3. **Hoeffding exponential decay of $BER(Code_{EC})$** (`ec_ber_hoeffding_bound`):
   Applies Claim 1 (`claim1_hoeffding_lower_tail`) and Bernoulli's inequality
   $(1 - \pi)^{2l+1} \ge 1 - (2l + 1)\pi$ to deduce the exponential-plus-linear upper bound
   (Section 3.A, lines 368–374).
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Filter Finset
open scoped BigOperators Topology

/-! ### Option-ii ML Decoding Error Probability Bounds -/

lemma ecOption2ErrorProb_one (l : ℕ) : ecOption2ErrorProb l 1 = 0 := by
  rw [ecOption2ErrorProb_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : countBit true u = 0
  · have hfalse : countBit false u = l + 1 := by
      have hsum := countBit_false_add_countBit_true u
      omega
    have hml1 : ecMLBit 1 l (l + 1) = true := by
      rw [ecMLBit_def, decide_eq_true_iff]
      simp
    have hml0 : ecMLBit 1 l 0 = false := by
      rw [ecMLBit_def, decide_eq_false_iff_not]
      simp
    simp [ecOption2Weight_def, hfalse, hml1, hml0]
  · rw [bernoulliWordProb_eq_pow_countBit]
    simp [hu]

/-- Literal printed summation bound (eq. (11)) on `ecOption2ErrorProb l p` for $l \ge 1$. -/
theorem ecOption2ErrorProb_le_printed {l : ℕ} (hl : 1 ≤ l) {p : ℝ}
    (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) :
    ecOption2ErrorProb l p ≤
      ∑ i ∈ Finset.Icc ((l + 1) / 2) l,
        (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i) := by
  rcases hp1.lt_or_eq with hp1_lt | rfl
  · exact (by
      let m := (l + 1) / 2
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ l := by omega
      let complEquiv : (Fin (l + 1) → Bool) ≃ (Fin (l + 1) → Bool) :=
        { toFun := fun u j ↦ !(u j)
          invFun := fun u j ↦ !(u j)
          left_inv := fun u ↦ by ext j; simp
          right_inv := fun u ↦ by ext j; simp }
      have hpt : ∀ u : Fin (l + 1) → Bool,
          bernoulliWordProb p u * ecOption2Weight p l (countBit false u) +
            (if countBit false (complEquiv u) = m then
              (1 / 2 : ℝ) * bernoulliWordProb p (complEquiv u)
            else 0) ≤
          (if countBit false (complEquiv u) ∈ Finset.Icc m l then
            bernoulliWordProb p (complEquiv u)
          else 0) +
            (if countBit false u = 0 then bernoulliWordProb p u else 0) := by
        intro u
        have hsum := countBit_false_add_countBit_true u
        have hk_le : countBit false u ≤ l + 1 := by omega
        have hcompl_k : countBit false (complEquiv u) = l + 1 - countBit false u := by
          change countBit false (fun j ↦ !(u j)) = l + 1 - countBit false u
          rw [countBit_not, Bool.not_false]; omega
        have hprob_u : 0 ≤ bernoulliWordProb p u := by
          rw [bernoulliWordProb_eq_pow_countBit]; positivity
        have hprob_c : 0 ≤ bernoulliWordProb p (complEquiv u) := by
          rw [bernoulliWordProb_eq_pow_countBit]; positivity
        rw [hcompl_k, ecOption2Weight_eq_of_le hp_half hp1_lt hk_le]
        set k := countBit false u
        by_cases hk0 : k = 0
        · have hne_m : l + 1 - k ≠ m := by omega
          have h1 : 2 * k < l + 1 := by omega
          have h2 : 2 * k ≤ l + 1 := by omega
          have hnot_mem : l + 1 - k ∉ Finset.Icc m l := by rw [Finset.mem_Icc]; omega
          have hk0_iff : (k = 0) = True := eq_true hk0
          simp only [hne_m, h1, h2, hnot_mem, hk0_iff, ↓reduceIte]
          linarith
        · by_cases hkm : l + 1 - k = m
          · have hmem : m ∈ Finset.Icc m l := by rw [Finset.mem_Icc]; omega
            by_cases h2k : 2 * k ≤ l + 1
            · have hlt_not : ¬(2 * k < l + 1) := by omega
              have hprob := bernoulliWordProb_le_not_of_two_mul_le hp_half hp1_lt u h2k
              change bernoulliWordProb p u ≤ bernoulliWordProb p (complEquiv u) at hprob
              simp only [hk0, hkm, hmem, h2k, hlt_not, ↓reduceIte]
              linarith
            · have hlt_not : ¬(2 * k < l + 1) := by omega
              simp only [hk0, hkm, hmem, h2k, hlt_not, ↓reduceIte]
              linarith
          · by_cases h2k : 2 * k ≤ l + 1
            · have hmem : l + 1 - k ∈ Finset.Icc m l := by rw [Finset.mem_Icc]; omega
              have hprob := bernoulliWordProb_le_not_of_two_mul_le hp_half hp1_lt u h2k
              change bernoulliWordProb p u ≤ bernoulliWordProb p (complEquiv u) at hprob
              by_cases hlt : 2 * k < l + 1
              · simp only [hk0, hkm, hmem, h2k, hlt, ↓reduceIte]; linarith
              · simp only [hk0, hkm, hmem, h2k, hlt, ↓reduceIte]; linarith
            · have hlt : ¬(2 * k < l + 1) := by omega
              by_cases hmem : l + 1 - k ∈ Finset.Icc m l
              · simp only [hk0, hkm, hmem, h2k, hlt, ↓reduceIte]; linarith
              · simp only [hk0, hkm, hmem, h2k, hlt, ↓reduceIte]; linarith
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ hpt u)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
      have hcomp_m :
          (∑ u : Fin (l + 1) → Bool,
            if countBit false (complEquiv u) = m then
              (1 / 2 : ℝ) * bernoulliWordProb p (complEquiv u)
            else 0) =
          (1 / 2 : ℝ) * ((Nat.choose (l + 1) m : ℝ) * p ^ m * (1 - p) ^ (l + 1 - m)) := by
        rw [Equiv.sum_comp complEquiv
          (fun v ↦ if countBit false v = m then (1 / 2 : ℝ) * bernoulliWordProb p v else 0)]
        have hmul :
            (∑ u : Fin (l + 1) → Bool,
              if countBit false u = m then (1 / 2 : ℝ) * bernoulliWordProb p u else 0) =
            (1 / 2 : ℝ) * ∑ u : Fin (l + 1) → Bool,
              if countBit false u = m then bernoulliWordProb p u else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        rw [hmul, sum_bernoulliWordProb_filter_countBit_false (l + 1) p (· = m)]
        have hfilt : (Finset.range (l + 2)).filter (· = m) = {m} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
        rw [hfilt, Finset.sum_singleton]
      have hcomp_Icc :
          (∑ u : Fin (l + 1) → Bool,
            if countBit false (complEquiv u) ∈ Finset.Icc m l then
              bernoulliWordProb p (complEquiv u)
            else 0) =
          ∑ i ∈ Finset.Icc m l,
            (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i) := by
        rw [Equiv.sum_comp complEquiv
          (fun v ↦ if countBit false v ∈ Finset.Icc m l then bernoulliWordProb p v else 0),
          sum_bernoulliWordProb_filter_countBit_false (l + 1) p (· ∈ Finset.Icc m l)]
        congr 1; ext i; simp; omega
      have hcomp_0 :
          (∑ u : Fin (l + 1) → Bool,
            if countBit false u = 0 then bernoulliWordProb p u else 0) =
          (1 - p) ^ (l + 1) := by
        rw [sum_bernoulliWordProb_filter_countBit_false (l + 1) p (· = 0)]
        have hfilt : (Finset.range (l + 2)).filter (· = 0) = {0} := by
          ext i; simp
        rw [hfilt, Finset.sum_singleton]
        simp
      rw [hcomp_m, hcomp_Icc, hcomp_0] at hsum_pt
      have hchoose_ge : (2 : ℝ) ≤ (Nat.choose (l + 1) m : ℝ) := by
        exact_mod_cast (show 2 ≤ Nat.choose (l + 1) m by
          have hm_eq : m = (m - 1) + 1 := by omega
          rw [hm_eq, Nat.choose_succ_succ l (m - 1)]
          have h1 : 1 ≤ Nat.choose l (m - 1) := Nat.choose_pos (by omega)
          have h2 : 1 ≤ Nat.choose l (m - 1).succ := Nat.choose_pos (by omega)
          omega)
      have hpow_ge : (1 - p) ^ (l + 1) ≤ p ^ m * (1 - p) ^ (l + 1 - m) := by
        have hq : 0 ≤ 1 - p := by linarith
        have hqp : 1 - p ≤ p := by linarith
        calc
          (1 - p) ^ (l + 1) = (1 - p) ^ m * (1 - p) ^ (l + 1 - m) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ p ^ m * (1 - p) ^ (l + 1 - m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqp m) (pow_nonneg hq _)
      have hslack :
          (1 - p) ^ (l + 1) ≤
            (1 / 2 : ℝ) * ((Nat.choose (l + 1) m : ℝ) * p ^ m * (1 - p) ^ (l + 1 - m)) := by
        have hnn : 0 ≤ p ^ m * (1 - p) ^ (l + 1 - m) :=
          mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
        calc
          (1 - p) ^ (l + 1) ≤ 1 * (p ^ m * (1 - p) ^ (l + 1 - m)) := by
            rw [one_mul]; exact hpow_ge
          _ ≤ ((1 / 2 : ℝ) * (Nat.choose (l + 1) m : ℝ)) * (p ^ m * (1 - p) ^ (l + 1 - m)) := by
            refine mul_le_mul_of_nonneg_right ?_ hnn
            linarith
          _ = (1 / 2 : ℝ) * ((Nat.choose (l + 1) m : ℝ) * p ^ m * (1 - p) ^ (l + 1 - m)) := by
            ring
      rw [ecOption2ErrorProb_def]
      linarith : ecOption2ErrorProb l p ≤
        ∑ i ∈ Finset.Icc ((l + 1) / 2) l,
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i))
  · rw [ecOption2ErrorProb_one]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    positivity

/-! ### Bit Error Rate $BER(Code_{EC})$, Theorem 2, and Hoeffding Bound -/

/-- Expected bit error rate $BER(Code_{EC})$ (Section 3, line 260 and Section 3.A, Theorem 2) across
uniform $l$-bit prefixes $w \in \{0, 1\}^l$, source words $x \sim B(p)^n$, erasure masks
$e \sim B(1 - \pi)^n$, and case-iii fair coin flips $r \sim B(1/2)^n$. -/
noncomputable def ecBER (l n : ℕ) (p π : ℝ) : ℝ :=
  (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
    ∑ w : Fin l → Bool,
      ∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)

/-- Per-coordinate pre-decoding error probability $\mathbb{P}(v'_i \ne v_i)$ in $Code_{EC}$. -/
noncomputable def ecPositionErrorProb (l n : ℕ) (p π : ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ) ^ (-(l : ℤ)) *
    ∑ w : Fin l → Bool,
      ∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i then (1 : ℝ) else 0)

private lemma sum_coin_flip_neq {n : ℕ} (i : Fin n) (b : Bool) :
    (∑ r : Fin n → Bool,
      bernoulliWordProb (1 / 2) r * (if r i ≠ b then (1 : ℝ) else 0)) = 1 / 2 := by
  cases b
  · have h :
        (∑ r : Fin n → Bool,
          bernoulliWordProb (1 / 2) r * (if r i ≠ false then (1 : ℝ) else 0)) =
        ∑ r : Fin n → Bool,
          if (∀ m ∈ (∅ : Finset (Fin n)), r m = false) ∧
             (∀ m ∈ ({i} : Finset (Fin n)), r m = true) then
            bernoulliWordProb (1 / 2) r
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases hri : r i <;> simp [hri]
    rw [h, sum_bernoulliWordProb_cylinder (1 / 2) ∅ {i} (Finset.disjoint_empty_left _)]
    norm_num
  · have h :
        (∑ r : Fin n → Bool,
          bernoulliWordProb (1 / 2) r * (if r i ≠ true then (1 : ℝ) else 0)) =
        ∑ r : Fin n → Bool,
          if (∀ m ∈ ({i} : Finset (Fin n)), r m = false) ∧
             (∀ m ∈ (∅ : Finset (Fin n)), r m = true) then
            bernoulliWordProb (1 / 2) r
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases hri : r i <;> simp [hri]
    rw [h, sum_bernoulliWordProb_cylinder (1 / 2) {i} ∅ (Finset.disjoint_empty_right _)]
    norm_num

/-- Bound on $BER(Code_{EC})$ by $(l + 1)/n$ times the sum of per-coordinate pre-decoding error
probabilities $\mathbb{P}(v'_i \ne v_i)$ (first sentence of Proof of Theorem 2, line 354). -/
theorem ecBER_le_sum_ecPositionErrorProb {l n : ℕ} {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ecBER l n p π ≤
      ((l + 1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, ecPositionErrorProb l n p π i := by
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x := fun x ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e := fun e ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hprob_r : ∀ r : Fin n → Bool, 0 ≤ bernoulliWordProb (1 / 2) r := fun r ↦ by
    rw [bernoulliWordProb_eq_pow_countBit]; positivity
  have hdist : ∀ (w : Fin l → Bool) (x e r : Fin n → Bool),
      (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ) ≤
        ∑ i : Fin n,
          (l + 1 : ℝ) *
            (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i then (1 : ℝ) else 0) := by
    intro w x e r
    rw [← Finset.mul_sum, ← hammingDist_eq_sum_ite, ecDecode_def]
    have hstep := hammingDist_psi_le w (ecPreDecode p w (ecTransmit (phi w x) e) r) (phi w x)
    rw [psi_phi] at hstep
    exact_mod_cast hstep
  have hinner : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
      (∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
        (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)) ≤
      ∑ i : Fin n, (l + 1 : ℝ) *
        ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
          (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i then (1 : ℝ) else 0) :=
    fun w x e ↦ (Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (hdist w x e r) (hprob_r r)).trans_eq (by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring)
  have he_step : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
      (∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
        ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
          (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)) ≤
      ∑ i : Fin n, (l + 1 : ℝ) *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i then (1 : ℝ) else 0) :=
    fun w x ↦ (Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (hinner w x e) (hprob_e e)).trans_eq (by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring)
  have hx_step : ∀ w : Fin l → Bool,
      (∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)) ≤
      ∑ i : Fin n, (l + 1 : ℝ) *
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
              (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i
              then (1 : ℝ) else 0) :=
    fun w ↦ (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (he_step w x) (hprob_x x)).trans_eq (by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring)
  unfold ecBER ecPositionErrorProb
  have hw_step :
      (∑ w : Fin l → Bool,
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
              (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)) ≤
      ∑ i : Fin n,
        ∑ w : Fin l → Bool, (l + 1 : ℝ) *
          ∑ x : Fin n → Bool, bernoulliWordProb p x *
            ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
              ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
                (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i
                then (1 : ℝ) else 0) :=
    (Finset.sum_le_sum fun w _ ↦ hx_step w).trans_eq Finset.sum_comm
  have hmul := mul_le_mul_of_nonneg_left hw_step
    (by positivity : 0 ≤ (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)))
  refine hmul.trans_eq ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun e _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact evaluation of `ecPositionErrorProb` at any coordinate $i \in \text{Fin } n$:
at trailing positions $i + l \ge n$ it equals $\pi / 2$, and at interior positions $i + l < n$ it
equals $\pi \big( (1 - \pi)^{|N_i|} \cdot \text{ecOption2ErrorProb } l \, p +
(1 - (1 - \pi)^{|N_i|}) / 2 \big)$. -/
theorem ecPositionErrorProb_eq {l n : ℕ} (hl : 0 < l) (p π : ℝ) (i : Fin n) :
    ecPositionErrorProb l n p π i =
      if i.1 + l < n then
        π * ((1 - π) ^ (ecNeighborFinset l i).card * ecOption2ErrorProb l p +
          (1 - (1 - π) ^ (ecNeighborFinset l i).card) / 2)
      else
        π * (1 / 2) := by
  unfold ecPositionErrorProb
  have hr_eval : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
      (∑ r : Fin n → Bool,
        bernoulliWordProb (1 / 2) r *
          (if ecPreDecode p w (ecTransmit (phi w x) e) r i ≠ phi w x i then (1 : ℝ) else 0)) =
      if e i = true then
        if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
          if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i then 1 else 0
        else 1 / 2
      else 0 := by
    intro w x e
    have htrans : ecTransmit (phi w x) e i = if e i then none else some (phi w x i) :=
      ecTransmit_def (phi w x) e i
    cases hei : e i
    · have hpre : ∀ r : Fin n → Bool,
          ecPreDecode p w (ecTransmit (phi w x) e) r i = phi w x i := by
        intro r
        rw [ecPreDecode_def, htrans]
        simp [hei]
      simp [hpre]
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot rfl).elim]
      by_cases hint : i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hint).elim]
        have hint_bool : ecWindowIntact w (ecTransmit (phi w x) e) i = true :=
          (ecWindowIntact_ecTransmit_eq_true_iff w (phi w x) e i).mpr hint
        have hpre : ∀ r : Fin n → Bool,
            ecPreDecode p w (ecTransmit (phi w x) e) r i =
              ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) := by
          intro r
          rw [ecPreDecode_def, htrans]
          simp [hei, hint_bool]
        simp_rw [hpre, ← Finset.sum_mul, sum_bernoulliWordProb, one_mul]
      · rw [ite_eq_right_iff.mpr fun hyes ↦ (hint hyes).elim]
        have hint_bool : ecWindowIntact w (ecTransmit (phi w x) e) i = false := by
          rw [Bool.eq_false_iff, Ne, ecWindowIntact_ecTransmit_eq_true_iff]
          exact hint
        have hpre : ∀ r : Fin n → Bool,
            ecPreDecode p w (ecTransmit (phi w x) e) r i = r i := by
          intro r
          rw [ecPreDecode_def, htrans]
          simp [hei, hint_bool]
        simp_rw [hpre]
        exact sum_coin_flip_neq i (phi w x i)
  simp_rw [hr_eval]
  have hcomm_xe : ∀ w : Fin l → Bool,
      (∑ x : Fin n → Bool, bernoulliWordProb p x *
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          (if e i = true then
            if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
              if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
              then (1 : ℝ) else 0
            else 1 / 2
          else 0)) =
      ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          (if e i = true then
            if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
              if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
              then (1 : ℝ) else 0
            else 1 / 2
          else 0) := by
    intro w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hcomm_xe]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hwx_eval : ∀ e : Fin n → Bool,
      (2 : ℝ) ^ (-(l : ℤ)) *
        (∑ w : Fin l → Bool,
          bernoulliWordProb (1 - π) e *
            ∑ x : Fin n → Bool, bernoulliWordProb p x *
              (if e i = true then
                if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
                  if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
                  then (1 : ℝ) else 0
                else 1 / 2
              else 0)) =
      bernoulliWordProb (1 - π) e *
        (if e i = true then
          if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
            ecOption2ErrorProb l p
          else 1 / 2
        else 0) := by
    intro e
    rw [← Finset.mul_sum]
    have hpull :
        (2 : ℝ) ^ (-(l : ℤ)) *
          (bernoulliWordProb (1 - π) e *
            ∑ w : Fin l → Bool,
              ∑ x : Fin n → Bool, bernoulliWordProb p x *
                (if e i = true then
                  if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
                    if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
                    then (1 : ℝ) else 0
                  else 1 / 2
                else 0)) =
        bernoulliWordProb (1 - π) e *
          ((2 : ℝ) ^ (-(l : ℤ)) *
            ∑ w : Fin l → Bool,
              ∑ x : Fin n → Bool, bernoulliWordProb p x *
                (if e i = true then
                  if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
                    if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
                    then (1 : ℝ) else 0
                  else 1 / 2
                else 0)) := by ring
    rw [hpull]
    congr 1
    have hpow_sum : (2 : ℝ) ^ (-(l : ℤ)) * (∑ _w : Fin l → Bool, (1 / 2 : ℝ)) = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
        one_mul]
    cases hei : e i
    · simp
    · simp only [↓reduceIte]
      by_cases hint : i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false
      · have hint_wx : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
            (if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
              if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
              then (1 : ℝ) else 0
            else 1 / 2) =
            if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
            then (1 : ℝ) else 0 :=
          fun _ _ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hint).elim
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hint).elim]
        simp_rw [hint_wx]
        rcases hint with ⟨hi, hmask⟩
        rw [Finset.sum_comm, Finset.mul_sum]
        have hx_term : ∀ x : Fin n → Bool,
            (2 : ℝ) ^ (-(l : ℤ)) *
              (∑ w : Fin l → Bool,
                bernoulliWordProb p x *
                  (if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
                  then (1 : ℝ) else 0)) =
            bernoulliWordProb p x *
              ecOption2Weight p l (countBit false (subwordWindow x i.1 hi)) := by
          intro x
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(l : ℤ))), mul_assoc]
          congr 1
          have hnu : ∀ w : Fin l → Bool,
              (if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
              then (1 : ℝ) else 0) =
              (fun b : Bool ↦
                if ecMLBit p l
                    (if b then countBit false (subwordWindow x i.1 hi)
                     else l + 1 - countBit false (subwordWindow x i.1 hi)) ≠ b
                then (1 : ℝ) else 0) (phi w x i) := by
            intro w
            have hint_w : ecWindowIntact w (ecTransmit (phi w x) e) i = true :=
              (ecWindowIntact_ecTransmit_eq_true_iff w (phi w x) e i).mpr ⟨hi, hmask⟩
            rw [ecNuPrime_ecTransmit_phi w x e i hint_w]
          simp_rw [hnu]
          rw [avg_phi_bit_over_prefix hl x i
            (fun b : Bool ↦
              if ecMLBit p l
                  (if b then countBit false (subwordWindow x i.1 hi)
                   else l + 1 - countBit false (subwordWindow x i.1 hi)) ≠ b
              then (1 : ℝ) else 0)]
          simp [ecOption2Weight_def]
        simp_rw [hx_term]
        exact sum_bernoulliWordProb_subwordWindow p i.1 hi
          (fun u ↦ ecOption2Weight p l (countBit false u))
      · have hnot_wx : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
            (if i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false then
              if ecMLBit p l (ecNuPrime w (ecTransmit (phi w x) e) i) ≠ phi w x i
              then (1 : ℝ) else 0
            else 1 / 2) = 1 / 2 :=
          fun _ _ ↦ ite_eq_right_iff.mpr fun hyes ↦ (hint hyes).elim
        have hx_half : (∑ x : Fin n → Bool, bernoulliWordProb p x * (1 / 2 : ℝ)) = 1 / 2 := by
          rw [← Finset.sum_mul, sum_bernoulliWordProb, one_mul]
        rw [ite_eq_right_iff.mpr fun hyes ↦ (hint hyes).elim]
        simp_rw [hnot_wx, hx_half]
        exact hpow_sum
  simp_rw [hwx_eval]
  have he_erased :
      (∑ e : Fin n → Bool,
        if e i = true then bernoulliWordProb (1 - π) e else 0) = π := by
    simpa using sum_bernoulliWordProb_cylinder (1 - π) ∅ {i} (Finset.disjoint_empty_left _)
  by_cases hi : i.1 + l < n
  · simp only [hi, true_and, ↓reduceIte]
    have he_intact :
        (∑ e : Fin n → Bool,
          if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true then
            bernoulliWordProb (1 - π) e
          else 0) =
        (1 - π) ^ (ecNeighborFinset l i).card * π := by
      simpa using sum_bernoulliWordProb_cylinder (1 - π) (ecNeighborFinset l i) {i}
        (disjoint_ecNeighborFinset_singleton l i)
    have hsplit_e : ∀ e : Fin n → Bool,
        bernoulliWordProb (1 - π) e *
          (if e i = true then
            if ∀ m ∈ ecNeighborFinset l i, e m = false then ecOption2ErrorProb l p else 1 / 2
          else 0) =
        (1 / 2 : ℝ) * (if e i = true then bernoulliWordProb (1 - π) e else 0) +
        (ecOption2ErrorProb l p - 1 / 2) *
          (if (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true then
            bernoulliWordProb (1 - π) e
          else 0) := by
      intro e
      by_cases hei : e i = true
      · by_cases hm : ∀ m ∈ ecNeighborFinset l i, e m = false
        · have hboth : (∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true := ⟨hm, hei⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hei).elim, ite_eq_left_iff.mpr fun h ↦ (h hm).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hei).elim, ite_eq_left_iff.mpr fun h ↦ (h hboth).elim]
          ring
        · have hnot : ¬((∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true) := fun h ↦ hm h.1
          rw [ite_eq_left_iff.mpr fun h ↦ (h hei).elim, ite_eq_right_iff.mpr fun h ↦ (hm h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hei).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
          ring
      · have hnot : ¬((∀ m ∈ ecNeighborFinset l i, e m = false) ∧ e i = true) := fun h ↦ hei h.2
        rw [ite_eq_right_iff.mpr fun h ↦ (hei h).elim, ite_eq_right_iff.mpr fun h ↦ (hei h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        ring
    simp_rw [hsplit_e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he_erased, he_intact]
    ring
  · simp only [hi, false_and, ↓reduceIte]
    have hmul :
        (∑ e : Fin n → Bool,
          bernoulliWordProb (1 - π) e * (if e i = true then (1 / 2 : ℝ) else 0)) =
        (∑ e : Fin n → Bool,
          if e i = true then bernoulliWordProb (1 - π) e else 0) * (1 / 2 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    rw [hmul, he_erased]

/-- Parametric master bound for Theorem 2: any upper bound $S \ge \text{ecOption2ErrorProb } l \, p$
yields the Theorem 2 estimate on $BER(Code_{EC})$. -/
private theorem ecBER_le_of_option2_le {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p π S : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hS : ecOption2ErrorProb l p ≤ S) :
    ecBER l n p π ≤
      π * (((1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) * S) +
        (((1 - (1 - π) ^ (2 * l + 1)) + (l : ℝ) / (n : ℝ)) / 2)) * (l + 1 : ℝ) := by
  have hn_pos : 0 < n := by omega
  have h1mp_nn : 0 ≤ 1 - π := by linarith
  have h1mp_le : 1 - π ≤ 1 := by linarith
  have hopt_half : ecOption2ErrorProb l p ≤ 1 / 2 := by
    rcases hp1.lt_or_eq with hp1_lt | rfl
    · exact ecOption2ErrorProb_le_half hp_half hp1_lt
    · rw [ecOption2ErrorProb_one]; norm_num
  have hpos_le : ∀ i : Fin n,
      ecPositionErrorProb l n p π i ≤
        if i.1 + l < n then
          π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)
        else
          π * (1 / 2) := by
    intro i
    rw [ecPositionErrorProb_eq (by omega) p π i]
    by_cases hi : i.1 + l < n
    · simp only [hi, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ hπ0
      have hcard : (ecNeighborFinset l i).card ≤ 2 * l + 1 := by
        have := card_ecNeighborFinset_le l i hi; omega
      have hpow_le : (1 - π) ^ (2 * l + 1) ≤ (1 - π) ^ (ecNeighborFinset l i).card :=
        pow_le_pow_of_le_one h1mp_nn h1mp_le hcard
      have hstep1 :
          (1 - π) ^ (ecNeighborFinset l i).card * ecOption2ErrorProb l p +
            (1 - (1 - π) ^ (ecNeighborFinset l i).card) / 2 ≤
          (1 - π) ^ (2 * l + 1) * ecOption2ErrorProb l p +
            (1 - (1 - π) ^ (2 * l + 1)) / 2 := by
        have hdiff : 0 ≤ 1 / 2 - ecOption2ErrorProb l p := by linarith
        have hmul := mul_le_mul_of_nonneg_right hpow_le hdiff
        linarith
      have hstep2 :
          (1 - π) ^ (2 * l + 1) * ecOption2ErrorProb l p ≤ (1 - π) ^ (2 * l + 1) * S :=
        mul_le_mul_of_nonneg_left hS (pow_nonneg h1mp_nn _)
      linarith
    · simp [hi]
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 + l < n).card = n - l := by
    let emb : Fin (n - l) ↪ Fin n :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦
        Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)⟩
    have hmap : (Finset.univ : Finset (Fin (n - l))).map emb =
        Finset.univ.filter fun i : Fin n ↦ i.1 + l < n := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        change j.1 + l < n
        omega
      · intro hi; refine ⟨⟨i.1, by omega⟩, ?_⟩; ext; rfl
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 + l < n)).card = l := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ i.1 + l < n)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hsum_pos :
      (∑ i : Fin n, ecPositionErrorProb l n p π i) ≤
        ((n - l : ℕ) : ℝ) *
          (π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)) +
        (l : ℝ) * (π * (1 / 2)) := by
    calc
      (∑ i : Fin n, ecPositionErrorProb l n p π i) ≤
          ∑ i : Fin n,
            if i.1 + l < n then
              π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)
            else
              π * (1 / 2) := Finset.sum_le_sum fun i _ ↦ hpos_le i
      _ = ((n - l : ℕ) : ℝ) *
            (π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)) +
          (l : ℝ) * (π * (1 / 2)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
          nsmul_eq_mul, nsmul_eq_mul]
  have hdiv :
      (1 / (n : ℝ)) *
        (((n - l : ℕ) : ℝ) *
          (π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)) +
        (l : ℝ) * (π * (1 / 2))) ≤
      π * (((1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) * S) +
        (((1 - (1 - π) ^ (2 * l + 1)) + (l : ℝ) / (n : ℝ)) / 2)) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((n - l : ℕ) : ℝ) / (n : ℝ) = 1 - (l : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hln, sub_div, div_self hn_ne]
    have h1_sub_pow : 0 ≤ 1 - (1 - π) ^ (2 * l + 1) := by
      have : (1 - π) ^ (2 * l + 1) ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le
      linarith
    have hln_nonneg : 0 ≤ (l : ℝ) / (n : ℝ) := by positivity
    have hextra :
        (1 - (l : ℝ) / (n : ℝ)) * ((1 - (1 - π) ^ (2 * l + 1)) / 2) ≤
          (1 - (1 - π) ^ (2 * l + 1)) / 2 := by
      nlinarith
    have hrewrite :
        (1 / (n : ℝ)) *
          (((n - l : ℕ) : ℝ) *
            (π * ((1 - π) ^ (2 * l + 1) * S + (1 - (1 - π) ^ (2 * l + 1)) / 2)) +
          (l : ℝ) * (π * (1 / 2))) =
        π * (((((n - l : ℕ) : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) * S) +
          ((((n - l : ℕ) : ℝ) / (n : ℝ)) * ((1 - (1 - π) ^ (2 * l + 1)) / 2) +
            ((l : ℝ) / (n : ℝ)) / 2)) := by ring
    rw [hrewrite, hsub_cast]
    refine mul_le_mul_of_nonneg_left ?_ hπ0
    linarith
  calc
    ecBER l n p π ≤
        ((l + 1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, ecPositionErrorProb l n p π i :=
      ecBER_le_sum_ecPositionErrorProb (by linarith) (by linarith) hπ0 hπ1
    _ = ((1 / (n : ℝ)) * ∑ i : Fin n, ecPositionErrorProb l n p π i) * (l + 1 : ℝ) := by ring
    _ ≤ (π * (((1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) * S) +
          (((1 - (1 - π) ^ (2 * l + 1)) + (l : ℝ) / (n : ℝ)) / 2))) * (l + 1 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left hsum_pos (by positivity)).trans hdiv

/-- **Theorem 2 (Sharp Minority-Tail Form)** (Section 3.A, lines 341–356):
Upper bound on the bit error rate $BER(Code_{EC})$ retaining the exact minority-tail binomial
sum $\sum_{i=0}^{\lfloor (l+1)/2 \rfloor} \binom{l+1}{i} p^i (1 - p)^{l+1-i}$. -/
theorem thm2_ec_ber_bound_sharp {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ecBER l n p π ≤
      π * (((1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) *
        ∑ i ∈ Finset.Iic ((l + 1) / 2),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
        (((1 - (1 - π) ^ (2 * l + 1)) + (l : ℝ) / (n : ℝ)) / 2)) * (l + 1 : ℝ) := by
  refine ecBER_le_of_option2_le hl hln hp_half hp1 hπ0 hπ1 ?_
  rcases hp1.lt_or_eq with hp1_lt | rfl
  · exact ecOption2ErrorProb_le_sharp hp_half hp1_lt
  · rw [ecOption2ErrorProb_one]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    positivity

/-- **Theorem 2 (Literal Printed Form, eq. (11))** (Section 3.A, lines 341–356):
For a Bernoulli source $B(p)$ with $p \in (1/2, 1]$ transmitted over an erasure channel with
erasure probability $\pi \in [0, 1]$ and decoded by $Code_{EC}$ with memory $1 \le l \le n$:
$$
BER(Code_{EC}) \le \pi \Bigg( \Big( (1 - l/n)(1 - \pi)^{2l+1}
  \sum_{i=\lfloor (l+1)/2 \rfloor}^{l} \binom{l+1}{i} p^i (1 - p)^{l+1-i} \Big)
  + \frac{(1 - (1 - \pi)^{2l+1}) + l/n}{2} \Bigg) (l + 1).
$$ -/
theorem thm2_ec_ber_bound {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ecBER l n p π ≤
      π * (((1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) *
        ∑ i ∈ Finset.Icc ((l + 1) / 2) l,
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) +
        (((1 - (1 - π) ^ (2 * l + 1)) + (l : ℝ) / (n : ℝ)) / 2)) * (l + 1 : ℝ) :=
  ecBER_le_of_option2_le hl hln hp_half hp1 hπ0 hπ1
    (ecOption2ErrorProb_le_printed hl hp_half hp1)

/-- **Hoeffding Exponential Decay Bound for $Code_{EC}$** (Section 3.A, lines 368–374):
Combining Theorem 2 with Hoeffding's inequality (Claim 1, `claim1_hoeffding_lower_tail`) and
Bernoulli's inequality $(1 - \pi)^{2l+1} \ge 1 - (2l + 1)\pi$ gives:
$$
BER(Code_{EC}) \le \pi \Bigg( \exp\big(-2(p - 1/2)^2 l\big)
  + \frac{(2l + 1)\pi + l/n}{2} \Bigg) (l + 1).
$$ -/
theorem ec_ber_hoeffding_bound {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {p π : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ecBER l n p π ≤
      π * (Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) +
        ((((2 * l + 1 : ℕ) : ℝ) * π + (l : ℝ) / (n : ℝ)) / 2)) * (l + 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (((l + 1) / 2 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / 2 := by
    have : 2 * ((l + 1) / 2) ≤ l + 1 := Nat.mul_div_le (l + 1) 2
    have hcast : (2 : ℝ) * (((l + 1) / 2 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hml_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  have hk_div_le : (((l + 1) / 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hml_pos]
    linarith
  have hk_mp : (((l + 1) / 2 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * p := by
    nlinarith
  have hhoeff := claim1_hoeffding_lower_tail (by omega : 0 < l + 1)
    (by omega : (l + 1) / 2 ≤ l + 1) (by linarith) hp1 hk_mp
  have hrange : Finset.range ((l + 1) / 2 + 1) = Finset.Iic ((l + 1) / 2) := by
    ext i; simp
  rw [hrange] at hhoeff
  have hexp_le :
      Real.exp (-2 * ((l + 1 : ℕ) : ℝ) *
        (p - (((l + 1) / 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2) ≤
      Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hsq : (p - 1 / 2) ^ 2 ≤ (p - (((l + 1) / 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2 := by
      have hdiff1 : 0 ≤ p - 1 / 2 := by linarith
      have hdiff2 : p - 1 / 2 ≤ p - (((l + 1) / 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) := by linarith
      exact pow_le_pow_left₀ hdiff1 hdiff2 2
    have hll1 : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsq_nn : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have htail_le :
      (∑ i ∈ Finset.Iic ((l + 1) / 2),
        (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) ≤
      Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) := hhoeff.trans hexp_le
  have hbern_all : ∀ k : ℕ, 1 - (1 - π) ^ k ≤ (k : ℝ) * π := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have h1 : 0 ≤ (1 - π) ^ k := pow_nonneg (by linarith) k
      have hle1 : (1 - π) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 - π) ^ (k + 1) = (1 - π) ^ k * (1 - π) := pow_succ (1 - π) k
      nlinarith
  have hbern : 1 - (1 - π) ^ (2 * l + 1) ≤ ((2 * l + 1 : ℕ) : ℝ) * π := hbern_all (2 * l + 1)
  have hfac_le : (1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) ≤ 1 := by
    have h1 : 1 - (l : ℝ) / (n : ℝ) ≤ 1 := by
      have : 0 ≤ (l : ℝ) / (n : ℝ) := by positivity
      linarith
    have h2 : (1 - π) ^ (2 * l + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 : 0 ≤ 1 - (l : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast hln
    nlinarith
  have hfac_nn : 0 ≤ (1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) := by
    refine mul_nonneg ?_ (pow_nonneg (by linarith) _)
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hln
  have hsharp := thm2_ec_ber_bound_sharp hl hln hp_half hp1 hπ0 hπ1
  refine hsharp.trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hπ0) (by positivity)
  have hexp_nn : 0 ≤ Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) := (Real.exp_pos _).le
  have hprod_le :
      (1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) *
        (∑ i ∈ Finset.Iic ((l + 1) / 2),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) ≤
      Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) := by
    calc
      (1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) *
          (∑ i ∈ Finset.Iic ((l + 1) / 2),
            (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i)) ≤
        (1 - (l : ℝ) / (n : ℝ)) * (1 - π) ^ (2 * l + 1) *
          Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) :=
        mul_le_mul_of_nonneg_left htail_le hfac_nn
      _ ≤ 1 * Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac_le hexp_nn
      _ = Real.exp (-2 * (p - 1 / 2) ^ 2 * (l : ℝ)) := one_mul _
  linarith

end Papers.arxiv_2601_06447
