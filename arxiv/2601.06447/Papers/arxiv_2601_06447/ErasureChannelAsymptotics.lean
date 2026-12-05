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

public import Papers.arxiv_2601_06447.ErasureChannelBounds
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erasure Channel DMC Bridge, Asymptotics, and Lower-Bound Refutation

This module bridges the erasure channel bit error rate `ecBER` of $Code_{EC}$ in
`arXiv:2601.06447v1` to the canonical memoryless erasure channel
`InformationTheory.dmcExtend n (InformationTheory.erasureChannel ... PMF.pure)`, proves the
asymptotic regimes $BER(Code_{EC}) / \pi \to 0$ for $\gamma \in (0, 1/2)$ and
$BER(Code_{EC}) \to 0$ for $\gamma \in (0, 1)$, and proves a finite-block lower bound refuting
the paper's claim that $BER(Code_{EC}) = \pi \, o(1)$ for $\gamma \in [1/2, 1)$.

1. **Canonical DMC channel bridge** (`ecChannelWordPMF`, `ecChannelWordPMF_def`,
   `ecChannelWordPMF_toReal_eq`, `ecBER_eq_dmcExtend`):
   Identifies the distribution of `ecTransmit v e` under `e ~ B(1 - π)^n` with the $n$-fold
   memoryless extension of `InformationTheory.erasureChannel π ... PMF.pure`.
2. **Upper asymptotic regimes** (`ec_ber_isLittleO_pi_of_lt_half`,
   `ec_ber_tendsto_zero_of_lt_one`):
   Derives from `ec_ber_hoeffding_bound` that $BER(Code_{EC}) = \pi \cdot o(1)$ for
   $0 < \gamma < 1/2$ and $BER(Code_{EC}) \to 0$ for all $0 < \gamma < 1$.
3. **Finite-block lower bound and refutation** (`ecBER_lower_bound`,
   `ec_ber_not_isLittleO_pi_of_ge_half`):
   Counts disjoint two-erasure events in each length-$(l+1)$ window $[m - l, m]$ ($m \ge l$)
   where case iii) coin-flip symmetry forces coordinate error probability $1/2$, establishing
   $((n - l)/n) (l(l+1)/4) \pi^2 (1 - \pi)^{l-1} \le BER(Code_{EC})$ and proving
   $\neg(BER(Code_{EC}) / \pi \to 0)$ for $1/2 \le \gamma < 1$.
-/

public section

namespace Papers.arxiv_2601_06447

open Filter Finset
open scoped BigOperators Topology

private lemma ecBER_eq_sum (l n : ℕ) (p π : ℝ) :
    ecBER l n p π =
      (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool,
          ∑ x : Fin n → Bool, bernoulliWordProb p x *
            ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
              ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
                (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ) :=
  show _ = _ from rfl

private lemma psi_apply_eq {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) :
    psi w v i = if Even (windowOnesSum w v i) then v i else !(v i) :=
  show _ = _ from rfl

/-! ### Canonical DMC Channel Bridge -/

/-- $n$-fold memoryless erasure channel law `InformationTheory.dmcExtend` composed with
`InformationTheory.erasureChannel` and `PMF.pure`. -/
noncomputable def ecChannelWordPMF {n : ℕ} (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (v : Fin n → Bool) : PMF (Fin n → Option Bool) :=
  InformationTheory.dmcExtend n
    (InformationTheory.erasureChannel π hπ0 hπ1
      (PMF.pure : InformationTheory.DiscreteChannel Bool Bool)) v

/-- Definitional equation for `ecChannelWordPMF`. -/
lemma ecChannelWordPMF_def {n : ℕ} (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (v : Fin n → Bool) :
    ecChannelWordPMF π hπ0 hπ1 v =
      InformationTheory.dmcExtend n
        (InformationTheory.erasureChannel π hπ0 hπ1
          (PMF.pure : InformationTheory.DiscreteChannel Bool Bool)) v := by
  rfl

/-- Pointwise transition probability under `ecChannelWordPMF` matches the pushforward of
`bernoulliWordProb (1 - π)` through `ecTransmit v`. -/
theorem ecChannelWordPMF_toReal_eq {n : ℕ} {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (v : Fin n → Bool) (y : Fin n → Option Bool) :
    (ecChannelWordPMF π hπ0 hπ1 v y).toReal =
      ∑ e : Fin n → Bool, if ecTransmit v e = y then bernoulliWordProb (1 - π) e else 0 := by
  classical
  rw [ecChannelWordPMF_def, InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  let step (i : Fin n) (be : Bool) : ℝ :=
    if (if be then (none : Option Bool) else some (v i)) = y i then
      bernoulliBitProb (1 - π) be
    else 0
  have hsingle : ∀ i : Fin n,
      (InformationTheory.erasureChannel π hπ0 hπ1
        (PMF.pure : InformationTheory.DiscreteChannel Bool Bool) (v i) (y i)).toReal =
      ∑ be : Bool, step i be := by
    intro i
    cases hy : y i with
    | none =>
      rw [InformationTheory.erasureChannel_apply_none, ENNReal.toReal_ofReal hπ0, Fintype.sum_bool]
      simp [step, bernoulliBitProb_def, hy]
    | some b =>
      rw [InformationTheory.erasureChannel_apply_some, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1), Fintype.sum_bool, PMF.pure_apply]
      by_cases hbv : b = v i
      · subst hbv
        simp [step, bernoulliBitProb_def, hy]
      · have hvb : v i ≠ b := fun h ↦ hbv h.symm
        simp [step, hbv, hvb, hy]
  calc
    (∏ i : Fin n, (InformationTheory.erasureChannel π hπ0 hπ1
        (PMF.pure : InformationTheory.DiscreteChannel Bool Bool) (v i) (y i)).toReal) =
      ∏ i : Fin n, ∑ be : Bool, step i be :=
      Finset.prod_congr rfl fun i _ ↦ hsingle i
    _ = ∑ e : Fin n → Bool, ∏ i : Fin n, step i (e i) := Fintype.prod_sum step
    _ = ∑ e : Fin n → Bool, if ecTransmit v e = y then bernoulliWordProb (1 - π) e else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : ecTransmit v e = y
      · rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim, bernoulliWordProb_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := congrFun he i
        rw [ecTransmit_def] at hi
        dsimp [step]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        rw [ecTransmit_def] at hi
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp [step]
        rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]

/-- Rewriting `ecBER` as an expectation over the canonical memoryless erasure channel
`ecChannelWordPMF`. -/
theorem ecBER_eq_dmcExtend {l n : ℕ} {p π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ecBER l n p π =
      (1 / (n : ℝ)) * (2 : ℝ) ^ (-(l : ℤ)) *
        ∑ w : Fin l → Bool,
          ∑ x : Fin n → Bool, bernoulliWordProb p x *
            ∑ y : Fin n → Option Bool, (ecChannelWordPMF π hπ0 hπ1 (phi w x) y).toReal *
              ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
                (hammingDist (ecDecode p w y r) x : ℝ) := by
  rw [ecBER_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  let g (y : Fin n → Option Bool) : ℝ :=
    ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r * (hammingDist (ecDecode p w y r) x : ℝ)
  calc
    (∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * g (ecTransmit (phi w x) e)) =
      ∑ e : Fin n → Bool,
        ∑ y : Fin n → Option Bool,
          if ecTransmit (phi w x) e = y then bernoulliWordProb (1 - π) e * g y else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (ecTransmit (phi w x) e)
        (fun y ↦ bernoulliWordProb (1 - π) e * g y)]
      simp
    _ = ∑ y : Fin n → Option Bool,
        ∑ e : Fin n → Bool,
          if ecTransmit (phi w x) e = y then bernoulliWordProb (1 - π) e * g y else 0 :=
      Finset.sum_comm
    _ = ∑ y : Fin n → Option Bool,
        (ecChannelWordPMF π hπ0 hπ1 (phi w x) y).toReal * g y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ecChannelWordPMF_toReal_eq hπ0 hπ1 (phi w x) y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring

/-! ### Upper Asymptotic Regimes -/

private lemma ecBER_nonneg {l n : ℕ} {p π : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) : 0 ≤ ecBER l n p π := by
  rw [ecBER_eq_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
  refine mul_nonneg (bernoulliWordProb_nonneg hp0 hp1 x) (Finset.sum_nonneg fun e _ ↦ ?_)
  refine mul_nonneg (bernoulliWordProb_nonneg (by linarith) (by linarith) e)
    (Finset.sum_nonneg fun r _ ↦ ?_)
  exact mul_nonneg (bernoulliWordProb_nonneg (by norm_num) (by norm_num) r) (Nat.cast_nonneg _)

private lemma tendsto_rpow_neg_nhdsGT_zero {a : ℝ} (ha : a < 0) :
    Filter.Tendsto (fun π : ℝ ↦ π ^ a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hlog : Filter.Tendsto (fun π : ℝ ↦ Real.exp (a * Real.log π))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg ha)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with π hπ
  rw [Real.rpow_def_of_pos hπ a, mul_comm]

private lemma tendsto_rpow_pos_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun π : ℝ ↦ π ^ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog : Filter.Tendsto (fun π : ℝ ↦ Real.exp (a * Real.log π))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot ha)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with π hπ
  rw [Real.rpow_def_of_pos hπ a, mul_comm]

private lemma exp_decay_linear_mul_le {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ((k : ℝ) + 1) * Real.exp (-c * (k : ℝ)) ≤ 4 / (c ^ 2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (c * (k : ℝ)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (c * (k : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (k : ℝ)) (by positivity) 2
  have hexp_ge : c ^ 2 * (k : ℝ) ^ 2 / 2 ≤ Real.exp (c * (k : ℝ)) := by
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac] at hpow
    linarith [show (c * (k : ℝ)) ^ 2 / 2 = c ^ 2 * (k : ℝ) ^ 2 / 2 by ring]
  have hden_pos : 0 < c ^ 2 * (k : ℝ) ^ 2 / 2 := by positivity
  have hexp_le : Real.exp (-c * (k : ℝ)) ≤ 2 / (c ^ 2 * (k : ℝ) ^ 2) := by
    rw [show -c * (k : ℝ) = -(c * (k : ℝ)) by ring, Real.exp_neg]
    calc
      (Real.exp (c * (k : ℝ)))⁻¹ ≤ (c ^ 2 * (k : ℝ) ^ 2 / 2)⁻¹ :=
        inv_anti₀ hden_pos hexp_ge
      _ = 2 / (c ^ 2 * (k : ℝ) ^ 2) := by ring
  have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc
    ((k : ℝ) + 1) * Real.exp (-c * (k : ℝ)) ≤ (2 * (k : ℝ)) * (2 / (c ^ 2 * (k : ℝ) ^ 2)) :=
      mul_le_mul hk1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = 4 / (c ^ 2 * (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring

private lemma ecBER_div_pi_eventually_le {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ecBER (l π) (n π) p π / π ≤
        (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ γ + 4 * π ^ (1 - 2 * γ) := by
  let c : ℝ := 2 * (p - 1 / 2) ^ 2
  have hc_pos : 0 < c := by
    have hp' : 0 < p - 1 / 2 := sub_pos.mpr hp_half
    dsimp [c]
    positivity
  have hrpow_top : Filter.Tendsto (fun π : ℝ ↦ π ^ (-γ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ0)
  have hpi_lt1 : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), π < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hbig : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), (2 : ℝ) ≤ π ^ (-γ) :=
    hrpow_top.eventually (Filter.eventually_ge_atTop 2)
  filter_upwards [self_mem_nhdsWithin, hpi_lt1, hbig, hl_ev, hn_ev] with π hπ_pos hπ_lt1 h2 hl hn
  have hπ_pos' : 0 < π := hπ_pos
  have hπ_le1 : π ≤ 1 := hπ_lt1.le
  have hl_ge_half : π ^ (-γ) / 2 ≤ (l π : ℝ) := by
    have hlt : π ^ (-γ) < (l π : ℝ) + 1 := by
      rw [hl]
      exact Nat.lt_floor_add_one _
    linarith
  have hl_pos_nat : 1 ≤ l π := by
    have : (1 : ℝ) ≤ (l π : ℝ) := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ (l π : ℝ) by linarith)
  have hl_le_rpow : (l π : ℝ) ≤ π ^ (-γ) := by
    rw [hl]
    exact Nat.floor_le (Real.rpow_nonneg hπ_pos'.le _)
  have hln_nat : l π ≤ n π := by
    have hrpow_le : π ^ (-γ) ≤ π ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hπ_pos' hπ_le1 (by linarith)
    have hrpow_inv : π ^ (-1 : ℝ) = 1 / π := by
      rw [Real.rpow_neg_one, one_div]
    have hcast : (l π : ℝ) ≤ (n π : ℝ) := by linarith
    exact_mod_cast hcast
  have hhoeff := ec_ber_hoeffding_bound hl_pos_nat hln_nat hp_half hp1 hπ_pos'.le hπ_le1
  have hhoeff' : ecBER (l π) (n π) p π ≤
      π * (Real.exp (-c * (l π : ℝ)) +
        ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2)) * ((l π : ℝ) + 1) := by
    simpa [c] using hhoeff
  have hdiv_pi : ecBER (l π) (n π) p π / π ≤
      (Real.exp (-c * (l π : ℝ)) +
        ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2)) * ((l π : ℝ) + 1) := by
    rw [div_le_iff₀ hπ_pos']
    calc
      ecBER (l π) (n π) p π ≤
          π * (Real.exp (-c * (l π : ℝ)) +
            ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2)) * ((l π : ℝ) + 1) :=
        hhoeff'
      _ = (Real.exp (-c * (l π : ℝ)) +
            ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2)) *
            ((l π : ℝ) + 1) * π := by ring
  have hn_pos : 0 < (n π : ℝ) := lt_of_lt_of_le (one_div_pos.mpr hπ_pos') hn
  have hinv_n : 1 / (n π : ℝ) ≤ π := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 1 ≤ (n π : ℝ) * π := by
      have := (div_le_iff₀ hπ_pos').mp hn
      linarith
    linarith
  have hln_le : (l π : ℝ) / (n π : ℝ) ≤ (l π : ℝ) * π := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv_n (Nat.cast_nonneg _)
  have hl_ge1 : (1 : ℝ) ≤ (l π : ℝ) := by exact_mod_cast hl_pos_nat
  have hlin_le : ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2) * ((l π : ℝ) + 1) ≤
      4 * (l π : ℝ) ^ 2 * π := by
    have hcast2 : ((2 * l π + 1 : ℕ) : ℝ) = 2 * (l π : ℝ) + 1 := by push_cast; ring
    rw [hcast2]
    have h1 : (2 * (l π : ℝ) + 1) * π + (l π : ℝ) / (n π : ℝ) ≤ 4 * (l π : ℝ) * π := by
      have : (2 * (l π : ℝ) + 1) * π + (l π : ℝ) * π ≤ 4 * (l π : ℝ) * π := by
        nlinarith [hπ_pos'.le, hl_ge1]
      linarith
    have h2 : (l π : ℝ) + 1 ≤ 2 * (l π : ℝ) := by linarith
    have hnn : 0 ≤ ((2 * (l π : ℝ) + 1) * π + (l π : ℝ) / (n π : ℝ)) / 2 := by
      have : 0 ≤ (l π : ℝ) / (n π : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      positivity
    calc
      (((2 * (l π : ℝ) + 1) * π + (l π : ℝ) / (n π : ℝ)) / 2) * ((l π : ℝ) + 1) ≤
          (4 * (l π : ℝ) * π / 2) * (2 * (l π : ℝ)) :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = 4 * (l π : ℝ) ^ 2 * π := by ring
  have hrpow_sq : (l π : ℝ) ^ 2 * π ≤ π ^ (1 - 2 * γ) := by
    have hsq : (l π : ℝ) ^ 2 ≤ (π ^ (-γ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le_rpow 2
    have hmul : (π ^ (-γ)) ^ 2 * π = π ^ (1 - 2 * γ) := by
      calc
        (π ^ (-γ)) ^ 2 * π = π ^ (-γ) * π ^ (-γ) * π ^ (1 : ℝ) := by
          rw [sq, Real.rpow_one]
        _ = π ^ ((-γ + -γ) + 1) := by
          rw [← Real.rpow_add hπ_pos', ← Real.rpow_add hπ_pos']
        _ = π ^ (1 - 2 * γ) := by
          congr 1
          ring
    calc
      (l π : ℝ) ^ 2 * π ≤ (π ^ (-γ)) ^ 2 * π :=
        mul_le_mul_of_nonneg_right hsq hπ_pos'.le
      _ = π ^ (1 - 2 * γ) := hmul
  have hexp_term : ((l π : ℝ) + 1) * Real.exp (-c * (l π : ℝ)) ≤ 8 / c ^ 2 * π ^ γ := by
    have hexp1 := exp_decay_linear_mul_le hl_pos_nat hc_pos
    have hden_pos : 0 < c ^ 2 * (π ^ (-γ) / 2) := by positivity
    have hden_le : c ^ 2 * (π ^ (-γ) / 2) ≤ c ^ 2 * (l π : ℝ) :=
      mul_le_mul_of_nonneg_left hl_ge_half (sq_nonneg c)
    have hdiv_le : 4 / (c ^ 2 * (l π : ℝ)) ≤ 4 / (c ^ 2 * (π ^ (-γ) / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hinv : 4 / (c ^ 2 * (π ^ (-γ) / 2)) = 8 / c ^ 2 * π ^ γ := by
      rw [show π ^ γ = (π ^ (-γ))⁻¹ by rw [Real.rpow_neg hπ_pos'.le, inv_inv]]
      ring
    linarith
  have hmain : (Real.exp (-c * (l π : ℝ)) +
      ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2)) * ((l π : ℝ) + 1) ≤
      8 / c ^ 2 * π ^ γ + 4 * π ^ (1 - 2 * γ) := by
    rw [add_mul]
    have hterm1 : Real.exp (-c * (l π : ℝ)) * ((l π : ℝ) + 1) ≤ 8 / c ^ 2 * π ^ γ := by
      rw [mul_comm]; exact hexp_term
    have hterm2 :
        ((((2 * l π + 1 : ℕ) : ℝ) * π + (l π : ℝ) / (n π : ℝ)) / 2) * ((l π : ℝ) + 1) ≤
          4 * π ^ (1 - 2 * γ) := by
      linarith
    linarith
  exact hdiv_pi.trans hmain

/-- **Asymptotic $o(\pi)$ Regime for $0 < \gamma < 1/2$**:
When $p \in (1/2, 1]$, $0 < \gamma < 1/2$, $l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and
$n(\pi) \ge 1/\pi$ eventually as $\pi \to 0^+$, $BER(Code_{EC}) / \pi \to 0$. -/
theorem ec_ber_isLittleO_pi_of_lt_half {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    Filter.Tendsto (fun π ↦ ecBER (l π) (n π) p π / π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hγ1 : γ < 1 := by linarith
  have hbound := ecBER_div_pi_eventually_le hp_half hp1 hγ0 hγ1 hl_ev hn_ev
  have hp0 : 0 ≤ p := by linarith
  have hnonneg : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ecBER (l π) (n π) p π / π := by
    have hpi_le1 : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), π < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hpi_le1] with π hπ_pos hπ_lt1
    exact div_nonneg (ecBER_nonneg hp0 hp1 hπ_pos.le hπ_lt1.le) hπ_pos.le
  have ht1 : Filter.Tendsto
      (fun π : ℝ ↦ (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero hγ0).const_mul (8 / (2 * (p - 1 / 2) ^ 2) ^ 2)
  have ht2 : Filter.Tendsto (fun π : ℝ ↦ 4 * π ^ (1 - 2 * γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 - 2 * γ)).const_mul 4
  have htop : Filter.Tendsto
      (fun π : ℝ ↦ (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ γ + 4 * π ^ (1 - 2 * γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hnonneg hbound

/-- **Asymptotic Decay Regime for $0 < \gamma < 1$**:
When $p \in (1/2, 1]$, $0 < \gamma < 1$, $l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and
$n(\pi) \ge 1/\pi$ eventually as $\pi \to 0^+$, $BER(Code_{EC}) \to 0$. -/
theorem ec_ber_tendsto_zero_of_lt_one {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    Filter.Tendsto (fun π ↦ ecBER (l π) (n π) p π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hbound0 := ecBER_div_pi_eventually_le hp_half hp1 hγ0 hγ1 hl_ev hn_ev
  have hp0 : 0 ≤ p := by linarith
  have hpi_lt1 : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), π < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hnonneg : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ecBER (l π) (n π) p π := by
    filter_upwards [self_mem_nhdsWithin, hpi_lt1] with π hπ_pos hπ_lt1
    exact ecBER_nonneg hp0 hp1 hπ_pos.le hπ_lt1.le
  have hbound : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ecBER (l π) (n π) p π ≤
        (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ (1 + γ) + 4 * π ^ (2 - 2 * γ) := by
    filter_upwards [self_mem_nhdsWithin, hbound0] with π hπ_pos hle
    have hπ_pos' : 0 < π := hπ_pos
    have hmul := (div_le_iff₀ hπ_pos').mp hle
    refine hmul.trans_eq ?_
    have ha1 : π ^ γ * π = π ^ (1 + γ) := by
      conv_rhs => rw [add_comm, Real.rpow_add hπ_pos', Real.rpow_one]
    have ha2 : π ^ (1 - 2 * γ) * π = π ^ (2 - 2 * γ) := by
      have hexp : (1 - 2 * γ) + 1 = 2 - 2 * γ := by ring
      rw [← hexp, Real.rpow_add hπ_pos', Real.rpow_one]
    calc
      (8 / (2 * (p - 1 / 2) ^ 2) ^ 2 * π ^ γ + 4 * π ^ (1 - 2 * γ)) * π =
          8 / (2 * (p - 1 / 2) ^ 2) ^ 2 * (π ^ γ * π) + 4 * (π ^ (1 - 2 * γ) * π) := by ring
      _ = 8 / (2 * (p - 1 / 2) ^ 2) ^ 2 * π ^ (1 + γ) + 4 * π ^ (2 - 2 * γ) := by
        rw [ha1, ha2]
  have ht1 : Filter.Tendsto
      (fun π : ℝ ↦ (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ (1 + γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 + γ)).const_mul
      (8 / (2 * (p - 1 / 2) ^ 2) ^ 2)
  have ht2 : Filter.Tendsto (fun π : ℝ ↦ 4 * π ^ (2 - 2 * γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 - 2 * γ)).const_mul 4
  have htop : Filter.Tendsto
      (fun π : ℝ ↦ (8 / (2 * (p - 1 / 2) ^ 2) ^ 2) * π ^ (1 + γ) + 4 * π ^ (2 - 2 * γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hnonneg hbound

/-! ### Finite-Block Lower Bound and Refutation for $1/2 \le \gamma < 1$ -/

private lemma psi_update_not_of_mem_window {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (b m : Fin n) (hm : l ≤ m.1) (hbm_low : m.1 ≤ b.1 + l) (hbm_high : b.1 ≤ m.1) :
    psi w (Function.update v b (!(v b))) m = !(psi w v m) := by
  set v' : Fin n → Bool := Function.update v b (!(v b))
  by_cases hbm : b = m
  · subst hbm
    have hwin : windowOnesSum w v' b = windowOnesSum w v b := by
      rw [windowOnesSum_def, windowOnesSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬(b.1 + j.1 < l) := by omega
      have hsub : b.1 + j.1 - l < n := by omega
      rw [extendWithPrefix_def, extendWithPrefix_def]
      simp only [hnot, ↓reduceDIte, hsub]
      have hne : (⟨b.1 + j.1 - l, hsub⟩ : Fin n) ≠ b := by
        intro h
        have hv : b.1 + j.1 - l = b.1 := congrArg Fin.val h
        omega
      simp only [v', Function.update_of_ne hne]
    rw [psi_apply_eq, psi_apply_eq, hwin]
    have hvm : v' b = !(v b) := Function.update_self b (!(v b)) v
    rw [hvm]
    by_cases he : Even (windowOnesSum w v b) <;> cases hvb : v b <;> simp [he]
  · have hlt : b.1 < m.1 := lt_of_le_of_ne hbm_high fun h ↦ hbm (Fin.ext h)
    have hl_pos : 0 < l := by omega
    let j₀ : Fin l := ⟨b.1 + l - m.1, by omega⟩
    have hj₀_eq : m.1 + j₀.1 = b.1 + l := by dsimp [j₀]; omega
    have hother : ∀ j : Fin l, j ≠ j₀ →
        extendWithPrefix w v' (m.1 + j.1) = extendWithPrefix w v (m.1 + j.1) := by
      intro j hj
      have hnot : ¬(m.1 + j.1 < l) := by omega
      have hsub : m.1 + j.1 - l < n := by omega
      rw [extendWithPrefix_def, extendWithPrefix_def]
      simp only [hnot, ↓reduceDIte, hsub]
      have hne : (⟨m.1 + j.1 - l, hsub⟩ : Fin n) ≠ b := by
        intro h
        apply hj
        ext
        have hv : m.1 + j.1 - l = b.1 := congrArg Fin.val h
        dsimp [j₀]
        omega
      exact Function.update_of_ne hne (!(v b)) v
    have hj₀_val :
        extendWithPrefix w v' (m.1 + j₀.1) = !(extendWithPrefix w v (m.1 + j₀.1)) := by
      have hnot : ¬(m.1 + j₀.1 < l) := by omega
      have hsub : m.1 + j₀.1 - l < n := by omega
      rw [extendWithPrefix_def, extendWithPrefix_def]
      simp only [hnot, ↓reduceDIte, hsub]
      have hidx : (⟨m.1 + j₀.1 - l, hsub⟩ : Fin n) = b := by ext; dsimp [j₀]; omega
      rw [hidx]
      exact Function.update_self b (!(v b)) v
    have hparity : Even (windowOnesSum w v' m) ↔ ¬Even (windowOnesSum w v m) := by
      rw [windowOnesSum_def, windowOnesSum_def]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest :
          (∑ j ∈ Finset.univ.erase j₀,
            if extendWithPrefix w v' (m.1 + j.1) then 1 else 0) =
          (∑ j ∈ Finset.univ.erase j₀,
            if extendWithPrefix w v (m.1 + j.1) then 1 else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hother j (Finset.ne_of_mem_erase hj)]
      rw [hrest, hj₀_val]
      set S := ∑ j ∈ Finset.univ.erase j₀, if extendWithPrefix w v (m.1 + j.1) then 1 else 0
      cases extendWithPrefix w v (m.1 + j₀.1) <;>
        simp [add_comm (1 : ℕ) S, Nat.even_add_one]
    have hvm : v' m = v m := Function.update_of_ne (Ne.symm hbm) (!(v b)) v
    rw [psi_apply_eq, psi_apply_eq, hvm]
    by_cases he : Even (windowOnesSum w v m)
    · have hnot : ¬Even (windowOnesSum w v' m) := by rw [hparity]; exact not_not.mpr he
      simp [he, hnot]
    · have he' : Even (windowOnesSum w v' m) := hparity.mpr he
      simp [he, he']

private lemma sum_coin_flip_ecDecode_eq_half {l n : ℕ} (p : ℝ) (w : Fin l → Bool)
    (x e : Fin n → Bool) (a b m : Fin n) (hab : a.1 < b.1) (hab_l : b.1 ≤ a.1 + l)
    (hea : e a = true) (heb : e b = true)
    (hm : l ≤ m.1) (hbm_low : m.1 ≤ b.1 + l) (hbm_high : b.1 ≤ m.1) :
    (∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
      (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)) = 1 / 2 := by
  have ha_mem : a ∈ ecNeighborFinset l b := by
    rw [ecNeighborFinset_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by omega, by omega, fun h ↦ ?_⟩
    have : a.1 = b.1 := congrArg Fin.val h
    omega
  have hintact_false : ecWindowIntact w (ecTransmit (phi w x) e) b = false := by
    rw [Bool.eq_false_iff, Ne, ecWindowIntact_ecTransmit_eq_true_iff]
    rintro ⟨_, hmask⟩
    have ha0 := hmask a ha_mem
    rw [hea] at ha0
    exact Bool.false_ne_true ha0.symm
  let flipEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r ↦ Function.update r b (!(r b))
      invFun := fun r ↦ Function.update r b (!(r b))
      left_inv := fun r ↦ by ext k; by_cases hk : k = b <;> simp [hk]
      right_inv := fun r ↦ by ext k; by_cases hk : k = b <;> simp [hk] }
  have hdec_flip : ∀ r : Fin n → Bool,
      ecDecode p w (ecTransmit (phi w x) e) (flipEquiv r) m =
        !(ecDecode p w (ecTransmit (phi w x) e) r m) := by
    intro r
    have hpre_flip :
        ecPreDecode p w (ecTransmit (phi w x) e) (flipEquiv r) =
          Function.update (ecPreDecode p w (ecTransmit (phi w x) e) r) b
            (!(ecPreDecode p w (ecTransmit (phi w x) e) r b)) := by
      ext k
      by_cases hk : k = b
      · subst hk
        rw [ecPreDecode_def, ecPreDecode_def, ecTransmit_def, heb]
        simp [hintact_false, flipEquiv]
      · rw [Function.update_of_ne hk, ecPreDecode_def (r := flipEquiv r), ecPreDecode_def (r := r)]
        have hrf : flipEquiv r k = r k := by
          dsimp only [flipEquiv]
          exact Function.update_of_ne hk (!(r b)) r
        cases ecTransmit (phi w x) e k <;> simp [hrf]
    rw [ecDecode_def, ecDecode_def, hpre_flip]
    exact psi_update_not_of_mem_window w _ b m hm hbm_low hbm_high
  have hprob_flip : ∀ r : Fin n → Bool,
      bernoulliWordProb (1 / 2) (flipEquiv r) = bernoulliWordProb (1 / 2) r := by
    intro r
    rw [bernoulliWordProb_def, bernoulliWordProb_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases h1 : flipEquiv r k <;> cases h2 : r k <;> simp [bernoulliBitProb_def] <;> norm_num
  set S : ℝ := ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
    (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)
  have hS_flip :
      S = ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
        (if (!(ecDecode p w (ecTransmit (phi w x) e) r m)) ≠ x m then (1 : ℝ) else 0) := by
    dsimp [S]
    rw [← Equiv.sum_comp flipEquiv]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hprob_flip r, hdec_flip r]
  have hadd : S + S = 1 := by
    conv_lhs => rhs; rw [hS_flip]
    dsimp [S]
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ r : Fin n → Bool,
        bernoulliWordProb (1 / 2) r *
          (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) +
        bernoulliWordProb (1 / 2) r *
          (if (!(ecDecode p w (ecTransmit (phi w x) e) r m)) ≠ x m then (1 : ℝ) else 0) =
        bernoulliWordProb (1 / 2) r := by
      intro r
      cases ecDecode p w (ecTransmit (phi w x) e) r m <;> cases x m <;> simp
    simp_rw [hconst, sum_bernoulliWordProb]
  linarith

private lemma position_ecBER_lower_bound {l n : ℕ} (hl : 1 ≤ l) {p π : ℝ}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (w : Fin l → Bool) (x : Fin n → Bool)
    (m : Fin n) (hm : l ≤ m.1) :
    ((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1) ≤
      ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
        ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
          (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) := by
  let W : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ m.1 ≤ k.1 + l ∧ k.1 ≤ m.1
  have hW_card : W.card = l + 1 := by
    rw [← Fintype.card_fin (l + 1), ← Finset.card_univ]
    refine (Finset.card_bij
      (fun (d : Fin (l + 1)) _ ↦ (⟨m.1 - l + d.1, by omega⟩ : Fin n))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun d₁ _ d₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun k hk ↦ ⟨⟨k.1 - (m.1 - l), by
        have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)).symm
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e := fun e ↦
    bernoulliWordProb_nonneg (by linarith) (by linarith) e
  have hprob_r : ∀ r : Fin n → Bool, 0 ≤ bernoulliWordProb (1 / 2) r := fun r ↦
    bernoulliWordProb_nonneg (by norm_num) (by norm_num) r
  let q (e : Fin n → Bool) : ℝ :=
    ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
      (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)
  have hq_nn : ∀ e : Fin n → Bool, 0 ≤ q e := fun e ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hprob_r r) (by split_ifs <;> norm_num)
  let erasuresInW (e : Fin n → Bool) : Finset (Fin n) := W.filter fun k ↦ e k = true
  have hS_val : ∀ S ∈ W.powersetCard 2, ∀ e : Fin n → Bool,
      erasuresInW e = S → q e = 1 / 2 := by
    intro S hS e heS
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hS_sub, hS_card⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hS_ne
    let b := S.max' hS_ne
    have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
    have hab_ne : a ≠ b := by
      intro h_eq
      have hsub1 : S ⊆ {a} := fun y hy ↦ by
        rw [Finset.mem_singleton]
        exact le_antisymm ((Finset.le_max' S y hy).trans_eq h_eq.symm) (Finset.min'_le S y hy)
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_singleton, hS_card] at hc
      omega
    have hab_lt : a.1 < b.1 :=
      lt_of_le_of_ne (Finset.min'_le S b hb_mem) fun h ↦ hab_ne (Fin.ext h)
    have haW : a ∈ W := hS_sub ha_mem
    have hbW : b ∈ W := hS_sub hb_mem
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW hbW
    have hea : e a = true := by
      have ha' : a ∈ erasuresInW e := heS ▸ ha_mem
      exact (Finset.mem_filter.mp ha').2
    have heb : e b = true := by
      have hb' : b ∈ erasuresInW e := heS ▸ hb_mem
      exact (Finset.mem_filter.mp hb').2
    exact sum_coin_flip_ecDecode_eq_half p w x e a b m hab_lt (by omega) hea heb
      hm hbW.1 hbW.2
  have hpt : ∀ e : Fin n → Bool,
      (∑ S ∈ W.powersetCard 2,
        if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0) ≤
      bernoulliWordProb (1 - π) e * q e := by
    intro e
    by_cases he : erasuresInW e ∈ W.powersetCard 2
    · rw [Finset.sum_ite_eq (W.powersetCard 2) (erasuresInW e)
        (fun _ ↦ bernoulliWordProb (1 - π) e * (1 / 2))]
      simp only [he, ↓reduceIte, hS_val _ he e rfl, le_refl]
    · have hz :
          (∑ S ∈ W.powersetCard 2,
            if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hne : erasuresInW e ≠ S := fun h ↦ he (h ▸ hS)
        simp [hne]
      rw [hz]
      exact mul_nonneg (hprob_e e) (hq_nn e)
  have hS_prob : ∀ S ∈ W.powersetCard 2,
      (∑ e : Fin n → Bool,
        if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0) =
      (1 / 2 : ℝ) * π ^ 2 * (1 - π) ^ (l - 1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hS_sub, hS_card⟩
    have hiff : ∀ e : Fin n → Bool,
        erasuresInW e = S ↔ (∀ k ∈ W \ S, e k = false) ∧ (∀ k ∈ S, e k = true) := by
      intro e
      constructor
      · intro h
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · rw [Finset.mem_sdiff] at hk
          by_contra hnot
          have het : e k = true := by cases hvk : e k <;> simp_all
          have hmem : k ∈ erasuresInW e := Finset.mem_filter.mpr ⟨hk.1, het⟩
          rw [h] at hmem
          exact hk.2 hmem
        · rw [← h] at hk
          exact (Finset.mem_filter.mp hk).2
      · rintro ⟨h0, h1⟩
        ext k
        simp only [erasuresInW, Finset.mem_filter]
        constructor
        · rintro ⟨hkW, het⟩
          by_contra hkS
          have hfalse := h0 k (Finset.mem_sdiff.mpr ⟨hkW, hkS⟩)
          rw [het] at hfalse
          exact Bool.false_ne_true hfalse.symm
        · intro hkS
          exact ⟨hS_sub hkS, h1 k hkS⟩
    have hmul :
        (∑ e : Fin n → Bool,
          if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0) =
        (1 / 2 : ℝ) * ∑ e : Fin n → Bool,
          if (∀ k ∈ W \ S, e k = false) ∧ (∀ k ∈ S, e k = true) then
            bernoulliWordProb (1 - π) e
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [hiff e]
      split_ifs <;> ring
    rw [hmul, sum_bernoulliWordProb_cylinder (1 - π) (W \ S) S disjoint_sdiff_self_left]
    have hcard_diff : (W \ S).card = l - 1 := by
      rw [Finset.card_sdiff_of_subset hS_sub, hW_card, hS_card]
      omega
    rw [hcard_diff, hS_card]
    ring
  have hsum_ge :
      (∑ S ∈ W.powersetCard 2, (1 / 2 : ℝ) * π ^ 2 * (1 - π) ^ (l - 1)) ≤
        ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * q e := by
    calc
      (∑ S ∈ W.powersetCard 2, (1 / 2 : ℝ) * π ^ 2 * (1 - π) ^ (l - 1)) =
          ∑ S ∈ W.powersetCard 2, ∑ e : Fin n → Bool,
            if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0 := by
        refine Finset.sum_congr rfl fun S hS ↦ (hS_prob S hS).symm
      _ = ∑ e : Fin n → Bool, ∑ S ∈ W.powersetCard 2,
            if erasuresInW e = S then bernoulliWordProb (1 - π) e * (1 / 2) else 0 :=
        Finset.sum_comm
      _ ≤ ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e * q e :=
        Finset.sum_le_sum fun e _ ↦ hpt e
  rw [Finset.sum_const, Finset.card_powersetCard, hW_card, nsmul_eq_mul] at hsum_ge
  have hchoose : (Nat.choose (l + 1) 2 : ℝ) * (1 / 2 : ℝ) = (l * (l + 1) : ℝ) / 4 := by
    have heven : 2 ∣ (l + 1) * l := by
      rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    have hnat : 2 * Nat.choose (l + 1) 2 = l * (l + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' heven, mul_comm]
    have hcast : (2 : ℝ) * (Nat.choose (l + 1) 2 : ℝ) = (l : ℝ) * ((l : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  refine le_trans ?_ hsum_ge
  rw [← mul_assoc, ← mul_assoc, hchoose]

/-- **Finite-Block Lower Bound for $Code_{EC}$**:
For $1 \le l < n$, $p \in [0, 1]$, and $\pi \in [0, 1]$,
$$
\frac{n - l}{n} \cdot \frac{l(l + 1)}{4} \cdot \pi^2 (1 - \pi)^{l - 1} \le BER(Code_{EC}).
$$ -/
theorem ecBER_lower_bound {l n : ℕ} (hl : 1 ≤ l) (hln : l < n) {p π : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ((n - l : ℝ) / (n : ℝ)) * ((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1) ≤
      ecBER l n p π := by
  have hprob_x : ∀ x : Fin n → Bool, 0 ≤ bernoulliWordProb p x := fun x ↦
    bernoulliWordProb_nonneg hp0 hp1 x
  have hprob_e : ∀ e : Fin n → Bool, 0 ≤ bernoulliWordProb (1 - π) e := fun e ↦
    bernoulliWordProb_nonneg (by linarith) (by linarith) e
  have hprob_r : ∀ r : Fin n → Bool, 0 ≤ bernoulliWordProb (1 / 2) r := fun r ↦
    bernoulliWordProb_nonneg (by norm_num) (by norm_num) r
  let posErr (m : Fin n) : ℝ :=
    (2 : ℝ) ^ (-(l : ℤ)) *
      ∑ w : Fin l → Bool,
        ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
              (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)
  have hpos_nn : ∀ m : Fin n, 0 ≤ posErr m := fun m ↦ by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
    refine mul_nonneg (hprob_x x) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hprob_e e) (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hprob_r r) (by split_ifs <;> norm_num)))
  have hber_eq : ecBER l n p π = (1 / (n : ℝ)) * ∑ m : Fin n, posErr m := by
    rw [ecBER_eq_sum]
    have hinner : ∀ (w : Fin l → Bool) (x e : Fin n → Bool),
        (∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
          (hammingDist (ecDecode p w (ecTransmit (phi w x) e) r) x : ℝ)) =
        ∑ m : Fin n, ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
          (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) := by
      intro w x e
      simp_rw [hammingDist_eq_sum_ite, Finset.mul_sum]
      exact Finset.sum_comm
    have he_swap : ∀ (w : Fin l → Bool) (x : Fin n → Bool),
        (∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ m : Fin n, ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)) =
        ∑ m : Fin n, ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
          ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
            (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) := by
      intro w x
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hx_swap : ∀ w : Fin l → Bool,
        (∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ m : Fin n, ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
              (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0)) =
        ∑ m : Fin n, ∑ x : Fin n → Bool, bernoulliWordProb p x *
          ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
            ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
              (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) := by
      intro w
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hinner, he_swap, hx_swap]
    rw [Finset.sum_comm]
    simp_rw [posErr, Finset.mul_sum, ← mul_assoc]
  have hpos_ge : ∀ m : Fin n, l ≤ m.1 →
      ((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1) ≤ posErr m := by
    intro m hm
    let C : ℝ := ((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1)
    have hwx :
        (∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x * C) ≤
          ∑ w : Fin l → Bool,
            ∑ x : Fin n → Bool, bernoulliWordProb p x *
              ∑ e : Fin n → Bool, bernoulliWordProb (1 - π) e *
                ∑ r : Fin n → Bool, bernoulliWordProb (1 / 2) r *
                  (if ecDecode p w (ecTransmit (phi w x) e) r m ≠ x m then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (position_ecBER_lower_bound hl hπ0 hπ1 w x m hm) (hprob_x x)
    have hconst :
        (2 : ℝ) ^ (-(l : ℤ)) *
          (∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x * C) = C := by
      have hxsum : (∑ x : Fin n → Bool, bernoulliWordProb p x * C) = C := by
        rw [← Finset.sum_mul, sum_bernoulliWordProb, one_mul]
      simp_rw [hxsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
    calc
      C = (2 : ℝ) ^ (-(l : ℤ)) *
            (∑ w : Fin l → Bool, ∑ x : Fin n → Bool, bernoulliWordProb p x * C) := hconst.symm
      _ ≤ posErr m := mul_le_mul_of_nonneg_left hwx (by positivity)
  have hsum_pos :
      ((n - l : ℕ) : ℝ) * (((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1)) ≤
        ∑ m : Fin n, posErr m := by
    let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ l ≤ m.1
    have hS_card : S.card = n - l := by
      rw [← Fintype.card_fin (n - l), ← Finset.card_univ]
      refine (Finset.card_bij
        (fun (j : Fin (n - l)) _ ↦ (⟨l + j.1, by omega⟩ : Fin n))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun m hm ↦ ⟨⟨m.1 - l, by omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hm).2; dsimp; omega)⟩)).symm
    calc
      ((n - l : ℕ) : ℝ) * (((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1)) =
          ∑ _m ∈ S, ((l * (l + 1) : ℝ) / 4) * π ^ 2 * (1 - π) ^ (l - 1) := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ ∑ m ∈ S, posErr m := Finset.sum_le_sum fun m hm ↦
        hpos_ge m (Finset.mem_filter.mp hm).2
      _ ≤ ∑ m : Fin n, posErr m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun m _ _ ↦ hpos_nn m
  have hcast_sub : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hln.le
  rw [hber_eq]
  have hmul := mul_le_mul_of_nonneg_left hsum_pos (by positivity : 0 ≤ (1 / (n : ℝ)))
  refine le_trans ?_ hmul
  rw [hcast_sub]
  ring_nf
  exact le_rfl

/-- **Refutation of the $BER(Code_{EC}) = \pi \, o(1)$ Claim for $1/2 \le \gamma < 1$**:
When $p \in (1/2, 1]$, $1/2 \le \gamma < 1$, $l(\pi) = \lfloor \pi^{-\gamma} \rfloor$, and
$n(\pi) \ge 1/\pi$ eventually as $\pi \to 0^+$, $BER(Code_{EC}) / \pi$ does NOT converge to $0$. -/
theorem ec_ber_not_isLittleO_pi_of_ge_half {p γ : ℝ} (hp_half : 1 / 2 < p) (hp1 : p ≤ 1)
    (hγ_half : 1 / 2 ≤ γ) (hγ1 : γ < 1) {l : ℝ → ℕ} {n : ℝ → ℕ}
    (hl_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ)))
    (hn_ev : ∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ)) :
    ¬ Filter.Tendsto (fun π ↦ ecBER (l π) (n π) p π / π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  intro htend
  have hγ0 : 0 < γ := by linarith
  have hrpow_top : Filter.Tendsto (fun π : ℝ ↦ π ^ (-γ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ0)
  have hrpow_pos : Filter.Tendsto (fun π : ℝ ↦ π ^ (1 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_rpow_pos_nhdsGT_zero (by linarith)
  have hpi_lt1 : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), π < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hbig : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), (2 : ℝ) ≤ π ^ (-γ) :=
    hrpow_top.eventually (Filter.eventually_ge_atTop 2)
  have hsmall_pow : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), π ^ (1 - γ) ≤ 1 / 4 :=
    hrpow_pos.eventually (Iic_mem_nhds (by norm_num))
  have hsmall_tend : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ecBER (l π) (n π) p π / π < 1 / 32 :=
    htend.eventually (Iio_mem_nhds (by norm_num))
  have hcontra : ∀ᶠ π : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
    filter_upwards [self_mem_nhdsWithin, hpi_lt1, hbig, hsmall_pow, hl_ev, hn_ev,
      hsmall_tend] with π hπ_pos hπ_lt1 h2 hpow_le hl hn hlt
    have hπ_pos' : 0 < π := hπ_pos
    have hπ_le1 : π ≤ 1 := hπ_lt1.le
    have hl_ge_half : π ^ (-γ) / 2 ≤ (l π : ℝ) := by
      have hlt_fl : π ^ (-γ) < (l π : ℝ) + 1 := by
        rw [hl]
        exact Nat.lt_floor_add_one _
      linarith
    have hl_le_rpow : (l π : ℝ) ≤ π ^ (-γ) := by
      rw [hl]
      exact Nat.floor_le (Real.rpow_nonneg hπ_pos'.le _)
    have hl_pos_nat : 1 ≤ l π := by
      have : (1 : ℝ) ≤ (l π : ℝ) := by linarith
      exact_mod_cast (show (1 : ℝ) ≤ (l π : ℝ) by linarith)
    have hn_pos : 0 < (n π : ℝ) := lt_of_lt_of_le (one_div_pos.mpr hπ_pos') hn
    have hl_pi_le : (l π : ℝ) * π ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hl_le_rpow hπ_pos'.le
      have hexp : π ^ (-γ) * π = π ^ (1 - γ) := by
        have : -γ + 1 = 1 - γ := by ring
        rw [← this, Real.rpow_add hπ_pos', Real.rpow_one]
      linarith
    have h2l_lt_n : (2 : ℝ) * (l π : ℝ) < (n π : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hl_pi_le hn_pos.le
      have h1 : 1 ≤ (n π : ℝ) * π := by
        have := (div_le_iff₀ hπ_pos').mp hn
        linarith
      nlinarith
    have hln_nat : l π < n π := by
      exact_mod_cast (show (l π : ℝ) < (n π : ℝ) by linarith)
    have hfrac_ge : 1 / 2 ≤ ((n π : ℝ) - (l π : ℝ)) / (n π : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      linarith
    have hbern : 1 / 2 ≤ (1 - π) ^ (l π - 1) := by
      have hbase : -2 ≤ -π := by linarith
      have hb := one_add_mul_le_pow hbase (l π - 1)
      have hsub_eq : 1 + ((l π - 1 : ℕ) : ℝ) * (-π) = 1 - ((l π - 1 : ℕ) : ℝ) * π := by ring
      have h1_sub : 1 + (-π) = 1 - π := by ring
      rw [hsub_eq, h1_sub] at hb
      have hcast_le : ((l π - 1 : ℕ) : ℝ) ≤ (l π : ℝ) := by
        exact_mod_cast Nat.sub_le (l π) 1
      have hprod_le : ((l π - 1 : ℕ) : ℝ) * π ≤ 1 / 4 := by
        exact (mul_le_mul_of_nonneg_right hcast_le hπ_pos'.le).trans hl_pi_le
      linarith
    have hquad_ge : 1 / 2 ≤ ((l π : ℝ) * ((l π : ℝ) + 1)) * π := by
      have hl1_gt : π ^ (-γ) ≤ (l π : ℝ) + 1 := by
        rw [hl]
        exact (Nat.lt_floor_add_one _).le
      have hrpow_ge1 : 1 ≤ π ^ (1 - 2 * γ) := by
        have hle0 : 1 - 2 * γ ≤ 0 := by linarith
        simpa using Real.rpow_le_rpow_of_exponent_ge hπ_pos' hπ_le1 hle0
      have hexp2 : (π ^ (-γ) / 2) * π ^ (-γ) * π = (1 / 2 : ℝ) * π ^ (1 - 2 * γ) := by
        have h1 : (-γ) + (-γ) + 1 = 1 - 2 * γ := by ring
        rw [← h1, Real.rpow_add hπ_pos', Real.rpow_add hπ_pos', Real.rpow_one]
        ring
      have hmul_l : (π ^ (-γ) / 2) * π ^ (-γ) ≤ (l π : ℝ) * ((l π : ℝ) + 1) :=
        mul_le_mul hl_ge_half hl1_gt (Real.rpow_nonneg hπ_pos'.le _) (by positivity)
      calc
        1 / 2 ≤ (1 / 2 : ℝ) * π ^ (1 - 2 * γ) := by linarith
        _ = ((π ^ (-γ) / 2) * π ^ (-γ)) * π := hexp2.symm
        _ ≤ ((l π : ℝ) * ((l π : ℝ) + 1)) * π :=
          mul_le_mul_of_nonneg_right hmul_l hπ_pos'.le
    have hlow := ecBER_lower_bound hl_pos_nat hln_nat (by linarith) hp1 hπ_pos'.le hπ_le1
    have hlow_div :
        (((n π : ℝ) - (l π : ℝ)) / (n π : ℝ)) * (((l π : ℝ) * ((l π : ℝ) + 1) / 4) * π) *
            (1 - π) ^ (l π - 1) ≤
          ecBER (l π) (n π) p π / π := by
      rw [le_div_iff₀ hπ_pos']
      calc
        (((n π : ℝ) - (l π : ℝ)) / (n π : ℝ)) * (((l π : ℝ) * ((l π : ℝ) + 1) / 4) * π) *
            (1 - π) ^ (l π - 1) * π =
          (((n π : ℝ) - (l π : ℝ)) / (n π : ℝ)) * (((l π : ℝ) * ((l π : ℝ) + 1)) / 4) *
            π ^ 2 * (1 - π) ^ (l π - 1) := by ring
        _ ≤ ecBER (l π) (n π) p π := hlow
    have hpart1 : (1 / 8 : ℝ) ≤ ((l π : ℝ) * ((l π : ℝ) + 1) / 4) * π := by linarith
    have hpart2 : (1 / 16 : ℝ) ≤
        (((n π : ℝ) - (l π : ℝ)) / (n π : ℝ)) * (((l π : ℝ) * ((l π : ℝ) + 1) / 4) * π) := by
      nlinarith
    have hpart3 : (1 / 32 : ℝ) ≤
        (((n π : ℝ) - (l π : ℝ)) / (n π : ℝ)) * (((l π : ℝ) * ((l π : ℝ) + 1) / 4) * π) *
          (1 - π) ^ (l π - 1) := by
      nlinarith
    linarith
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact absurd (Filter.Eventually.exists hcontra) (by simp)

/-- Non-vacuity witness for `ec_ber_not_isLittleO_pi_of_ge_half` at $p = 3/4$, $\gamma = 1/2$,
$l(\pi) = \lfloor \pi^{-1/2} \rfloor$, and $n(\pi) = \lceil 1/\pi \rceil$. -/
theorem ec_ber_not_isLittleO_pi_of_ge_half_nonvacuous :
    let p : ℝ := 3 / 4
    let γ : ℝ := 1 / 2
    let l : ℝ → ℕ := fun π ↦ Nat.floor (π ^ (-γ))
    let n : ℝ → ℕ := fun π ↦ Nat.ceil (1 / π)
    (1 / 2 < p ∧ p ≤ 1 ∧ 1 / 2 ≤ γ ∧ γ < 1 ∧
      (∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), l π = Nat.floor (π ^ (-γ))) ∧
      (∀ᶠ π in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / π ≤ (n π : ℝ))) ∧
    ¬ Filter.Tendsto (fun π ↦ ecBER (l π) (n π) p π / π)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
      Filter.Eventually.of_forall fun _ ↦ rfl,
      Filter.Eventually.of_forall fun _ ↦ Nat.le_ceil _⟩, ?_⟩
  exact ec_ber_not_isLittleO_pi_of_ge_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ Nat.le_ceil _)

end Papers.arxiv_2601_06447
