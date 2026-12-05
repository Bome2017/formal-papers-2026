module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_21252.DiscreteLpAndEndpoint
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.PSeries

/-!
# Modified Discrete Hardy Operator & Logarithmic $\ell^1$ Characterization (`arXiv:2603.21252v1`)

This module formalizes the discrete modified Hardy operator $\tilde{\Gamma}$, its splitting and
perturbation identities, the sharp logarithmic characterization $\tilde{\Gamma} a \in \ell^1$,
the Euler–Mascheroni quantitative upper bound, the kernel characterization, the refutation of the
homogeneous lower bound, the repaired two-sided graph-norm equivalence, and the non-degenerate
positive witness `geometricHalfSeq` from Section 3 of Owusu-Ensaw, Sehba, and Tweneboanah
(`arXiv:2603.21252v1`) under standard Lean axioms, strictly inside
`namespace Papers.arxiv_2603_21252`.

## Main declarations

- Algebraic & splitting identities: `discreteModifiedHardyOp_add`, `discreteModifiedHardyOp_smul`,
  `discreteModifiedHardyOp_eq_discreteHardyOp_of_tsum_eq_zero`,
  `discreteModifiedHardyOp_eq_discreteHardyOp_sub`, `tsum_sub_tsum_mul_discretePerturbSeq_eq_zero`,
  `discreteModifiedHardyOp_eq_split`, `discreteModifiedHardyOp_eq_split_subtype`
- Sharp logarithmic characterization: `memℓp_one_discreteModifiedHardyOp_of_log_summable`,
  `summable_mul_log_of_memℓp_one_discreteModifiedHardyOp_nonneg`,
  `summable_mul_log_of_memℓp_one_discreteModifiedHardyOp`,
  `memℓp_one_discreteModifiedHardyOp_iff_of_nonneg`, `memℓp_one_discreteModifiedHardyOp_iff`
- Quantitative bound, lower-bound refutation, kernel, graph-norm equivalence & witness:
  `tsum_abs_discreteModifiedHardyOp_le`, `discreteModifiedHardyOp_discretePerturbSeq`,
  `tsum_abs_discreteModifiedHardyOp_discretePerturbSeq`, `summable_discretePerturbSeq_mul_log`,
  `weighted_tsum_discretePerturbSeq_pos`, `not_exists_pos_lower_bound_discreteModifiedHardyOp`,
  `discreteModifiedHardyOp_eq_zero_iff`, `memℓp_one_of_discreteModifiedHardyOp_eq_zero`,
  `discreteModifiedHardyOp_lp_eq_zero_iff`, `discreteModifiedHardyOp_graph_norm_bounds`,
  `exists_discreteModifiedHardyOp_graph_norm_equiv`,
  `norm_lp_discreteModifiedHardyOp_add_norm_bounds`, `geometricHalfSeq`, `geometricHalfSeq_spec`,
  `not_exists_pos_lower_bound_discreteModifiedHardyOp_of_pos`
-/

public section

namespace Papers.arxiv_2603_21252

open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Helpers -/

private lemma mem_Icc_one_pnat_iff {k n : ℕ+} : k ∈ Finset.Icc 1 n ↔ k ≤ n :=
  Finset.mem_Icc.trans ⟨fun h ↦ h.2, fun h ↦ ⟨one_le, h⟩⟩

private lemma mem_Ico_one_pnat_iff {k n : ℕ+} : k ∈ Finset.Ico 1 n ↔ k < n :=
  Finset.mem_Ico.trans ⟨fun h ↦ h.2, fun h ↦ ⟨one_le, h⟩⟩

private lemma sum_Ico_pnat_eq_sum_range_succPNat {M : Type*} [AddCommMonoid M]
    (f : ℕ+ → M) (k : ℕ+) :
    ∑ n ∈ Finset.Ico 1 k, f n = ∑ j ∈ Finset.range k.natPred, f j.succPNat := by
  refine (Finset.sum_bij (fun j _ ↦ j.succPNat) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.succPNat_injective h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_range, PNat.natPred] at hj
    rw [mem_Ico_one_pnat_iff, ← PNat.coe_lt_coe, Nat.succPNat_coe]
    have := k.pos; omega
  · rw [mem_Ico_one_pnat_iff, ← PNat.coe_lt_coe] at hn
    refine ⟨n.natPred, ?_, PNat.succPNat_natPred n⟩
    rw [Finset.mem_range, PNat.natPred, PNat.natPred]
    have := n.pos; omega

private lemma summable_ite_of_summable {p : ℕ+ → Prop} [DecidablePred p] {a : ℕ+ → ℝ}
    (ha : Summable a) : Summable (fun k : ℕ+ ↦ if p k then a k else 0) :=
  (ha.indicator {k : ℕ+ | p k}).congr fun k ↦ by simp [Set.indicator_apply]

private lemma log_pnat_add_one_nonneg (k : ℕ+) : 0 ≤ Real.log ((k : ℝ) + 1) :=
  Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity])

private lemma sum_range_discretePerturbSeq_succPNat (m : ℕ) :
    ∑ j ∈ Finset.range m, discretePerturbSeq j.succPNat = 1 - 1 / ((m : ℝ) + 1) := by
  have hcongr : ∑ j ∈ Finset.range m, discretePerturbSeq j.succPNat =
      ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [discretePerturbSeq_eq_sub]; simp [Nat.succPNat_coe]
  rw [hcongr, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) m]
  simp

private lemma tsum_eq_of_tsum_ofReal_eq {f g : ℕ+ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : Summable f) (hg_nn : ∀ k, 0 ≤ g k) (hg : Summable g)
    (h : (∑' n : ℕ+, ENNReal.ofReal (f n)) = ∑' k : ℕ+, ENNReal.ofReal (g k)) :
    ∑' n : ℕ+, f n = ∑' k : ℕ+, g k := by
  have h1 := congrArg ENNReal.toReal h
  rwa [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg,
    ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ENNReal.toReal_ofReal (tsum_nonneg hg_nn)] at h1

/-! ### 5. Discrete Modified Hardy Operator $\tilde{\Gamma}$ and Splitting Identity -/

/-- Additivity of `discreteModifiedHardyOp` on $\ell^1(\mathbb{N}_+)$. -/
theorem discreteModifiedHardyOp_add {a b : ℕ+ → ℝ} (ha : Memℓp a 1) (hb : Memℓp b 1) (n : ℕ+) :
    discreteModifiedHardyOp (a + b) n =
      discreteModifiedHardyOp a n + discreteModifiedHardyOp b n := by
  simp only [discreteModifiedHardyOp_def, discreteHardyOp_add, Pi.add_apply]
  rw [(memℓp_one_iff_summable.mp ha).tsum_add (memℓp_one_iff_summable.mp hb)]
  ring

/-- Scalar homogeneity of `discreteModifiedHardyOp`. -/
theorem discreteModifiedHardyOp_smul (c : ℝ) (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteModifiedHardyOp (c • a) n = c * discreteModifiedHardyOp a n := by
  simp only [discreteModifiedHardyOp_def, discreteHardyOp_smul, Pi.smul_apply, smul_eq_mul,
    tsum_mul_left]
  ring

/-- On sequences with vanishing total sum, `discreteModifiedHardyOp` agrees with `discreteHardyOp`.
-/
theorem discreteModifiedHardyOp_eq_discreteHardyOp_of_tsum_eq_zero {a : ℕ+ → ℝ}
    (h0 : ∑' k : ℕ+, a k = 0) (n : ℕ+) :
    discreteModifiedHardyOp a n = discreteHardyOp a n := by
  simp [discreteModifiedHardyOp_def, h0]

/-- Perturbation identity: $\tilde{\Gamma} a = \Gamma(a - (\sum_{j=1}^\infty a_j)\,\lambda)$, where
$\lambda_k = \frac{1}{k(k + 1)}$ is `discretePerturbSeq`. -/
theorem discreteModifiedHardyOp_eq_discreteHardyOp_sub (a : ℕ+ → ℝ) (n : ℕ+) :
    discreteModifiedHardyOp a n =
      discreteHardyOp (fun k ↦ a k - (∑' j : ℕ+, a j) * discretePerturbSeq k) n := by
  have hsub : (fun k ↦ a k - (∑' j : ℕ+, a j) * discretePerturbSeq k) =
      a - (∑' j : ℕ+, a j) • discretePerturbSeq := by rfl
  rw [hsub, discreteHardyOp_sub, discreteHardyOp_smul, discreteHardyOp_discretePerturbSeq,
    discreteModifiedHardyOp_def]
  ring

/-- For any $a \in \ell^1(\mathbb{N}_+)$, the perturbed sequence
$k \mapsto a_k - (\sum_{j=1}^\infty a_j)\,\lambda_k$ has total sum zero. -/
theorem tsum_sub_tsum_mul_discretePerturbSeq_eq_zero {a : ℕ+ → ℝ} (ha : Memℓp a 1) :
    ∑' k : ℕ+, (a k - (∑' j : ℕ+, a j) * discretePerturbSeq k) = 0 := by
  have ha_sum := memℓp_one_iff_summable.mp ha
  rw [ha_sum.tsum_sub (hasSum_discretePerturbSeq.summable.mul_left _), tsum_mul_left,
    tsum_discretePerturbSeq, mul_one, sub_self]

/-- Tail-splitting identity for `discreteModifiedHardyOp` on $a \in \ell^1(\mathbb{N}_+)$:
$(\tilde{\Gamma} a)_n = (\frac{1}{n} - \frac{1}{n + 1})\sum_{k=1}^n a_k -
\frac{1}{n + 1}\sum_{k > n} a_k$. -/
theorem discreteModifiedHardyOp_eq_split {a : ℕ+ → ℝ} (ha : Memℓp a 1) (n : ℕ+) :
    discreteModifiedHardyOp a n =
      (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.Icc 1 n, a k) -
        (1 / ((n : ℝ) + 1)) * ∑' k : ℕ+, if n < k then a k else 0 := by
  have ha_sum := memℓp_one_iff_summable.mp ha
  have hpt : ∀ k : ℕ+, a k =
      (if k ∈ Finset.Icc 1 n then a k else 0) + (if n < k then a k else 0) := fun k ↦ by
    simp only [mem_Icc_one_pnat_iff]
    rcases le_or_gt k n with hle | hlt
    · simp [hle, not_lt.mpr hle]
    · simp [not_le.mpr hlt, hlt]
  have htsum_split : ∑' k : ℕ+, a k =
      (∑ k ∈ Finset.Icc 1 n, a k) + ∑' k : ℕ+, if n < k then a k else 0 := by
    rw [tsum_congr hpt,
      (summable_ite_of_summable ha_sum).tsum_add (summable_ite_of_summable ha_sum),
      tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by simp [hk]]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  rw [discreteModifiedHardyOp_def, discreteHardyOp_def, htsum_split]
  ring

/-- Subtype-indexed tail-splitting identity for `discreteModifiedHardyOp` on
$a \in \ell^1(\mathbb{N}_+)$. -/
theorem discreteModifiedHardyOp_eq_split_subtype {a : ℕ+ → ℝ} (ha : Memℓp a 1) (n : ℕ+) :
    discreteModifiedHardyOp a n =
      (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) * (∑ k ∈ Finset.Icc 1 n, a k) -
        (1 / ((n : ℝ) + 1)) * ∑' k : {k : ℕ+ // n < k}, a k := by
  rw [discreteModifiedHardyOp_eq_split ha n]
  have hsub : (∑' k : {k : ℕ+ // n < k}, a k) = ∑' k : ℕ+, if n < k then a k else 0 :=
    (_root_.tsum_subtype {k : ℕ+ | n < k} a).trans
      (tsum_congr fun k ↦ by simp [Set.indicator_apply])
  rw [hsub]

/-! ### 6. Sharp Logarithmic Characterization of $\tilde{\Gamma} a \in \ell^1$ -/

private noncomputable def modifiedHeadPart (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 n, a k

private noncomputable def modifiedTailPart (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∑' k : ℕ+, if n < k then a k else 0

private lemma discreteModifiedHardyOp_eq_head_sub_tail {a : ℕ+ → ℝ} (ha : Memℓp a 1) (n : ℕ+) :
    discreteModifiedHardyOp a n = modifiedHeadPart a n - modifiedTailPart a n :=
  discreteModifiedHardyOp_eq_split ha n

private lemma tsum_ite_le_discretePerturbSeq (k : ℕ+) :
    (∑' n : ℕ+, if k ≤ n then discretePerturbSeq n else 0) = 1 / (k : ℝ) := by
  have hpt : ∀ n : ℕ+, discretePerturbSeq n =
      (if n ∈ Finset.Ico 1 k then discretePerturbSeq n else 0) +
        (if k ≤ n then discretePerturbSeq n else 0) := fun n ↦ by
    simp only [mem_Ico_one_pnat_iff]
    rcases lt_or_ge n k with hlt | hle
    · simp [hlt, not_le.mpr hlt]
    · simp [not_lt.mpr hle, hle]
  have htot := tsum_discretePerturbSeq
  rw [tsum_congr hpt, (summable_ite_of_summable hasSum_discretePerturbSeq.summable).tsum_add
      (summable_ite_of_summable hasSum_discretePerturbSeq.summable),
    tsum_eq_sum (s := Finset.Ico 1 k) fun n hn ↦ by simp [hn]] at htot
  have hfin : (∑ n ∈ Finset.Ico 1 k, if n ∈ Finset.Ico 1 k then discretePerturbSeq n else 0) =
      1 - 1 / (k : ℝ) := by
    rw [Finset.sum_congr rfl (g := discretePerturbSeq) fun n hn ↦ by simp [hn],
      sum_Ico_pnat_eq_sum_range_succPNat, sum_range_discretePerturbSeq_succPNat,
      show ((k.natPred : ℝ) + 1) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel k.pos]
  linarith

private lemma summable_and_tsum_modifiedHeadPart_le {a : ℕ+ → ℝ} (ha : Memℓp a 1) :
    Summable (modifiedHeadPart a) ∧
      ∑' n : ℕ+, |modifiedHeadPart a n| ≤ ∑' k : ℕ+, |a k| := by
  have ha_abs := memℓp_one_iff_summable_abs.mp ha
  let g : ℕ+ → ℝ := fun n ↦ discretePerturbSeq n * ∑ k ∈ Finset.Icc 1 n, |a k|
  have hle_g : ∀ n : ℕ+, |modifiedHeadPart a n| ≤ g n := fun n ↦ by
    rw [modifiedHeadPart, ← discretePerturbSeq_eq_sub, abs_mul,
      abs_of_pos (discretePerturbSeq_pos n)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (discretePerturbSeq_nonneg n)
  have hg_enn : (∑' n : ℕ+, ENNReal.ofReal (g n)) =
      ∑' k : ℕ+, ENNReal.ofReal (|a k| * (1 / (k : ℝ))) := by
    have hstep1 : ∀ n : ℕ+, ENNReal.ofReal (g n) =
        ∑' k : ℕ+, if k ≤ n then ENNReal.ofReal (discretePerturbSeq n) * ENNReal.ofReal |a k|
          else 0 := fun n ↦ by
      rw [ENNReal.ofReal_mul (discretePerturbSeq_nonneg n),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), Finset.mul_sum,
        tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by
          rw [mem_Icc_one_pnat_iff] at hk; simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [mem_Icc_one_pnat_iff] at hk; simp [hk]
    simp_rw [hstep1]
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    have hcomm : (fun n : ℕ+ ↦ if k ≤ n then
          ENNReal.ofReal (discretePerturbSeq n) * ENNReal.ofReal |a k| else 0) =
        fun n : ℕ+ ↦ ENNReal.ofReal |a k| *
          ENNReal.ofReal (if k ≤ n then discretePerturbSeq n else 0) := by
      ext n; split_ifs <;> simp [mul_comm]
    have htail_nn : ∀ n : ℕ+, 0 ≤ (if k ≤ n then discretePerturbSeq n else 0) := fun n ↦ by
      split_ifs; exacts [discretePerturbSeq_nonneg n, le_rfl]
    rw [hcomm, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg htail_nn
        (summable_ite_of_summable hasSum_discretePerturbSeq.summable),
      tsum_ite_le_discretePerturbSeq, ENNReal.ofReal_mul (abs_nonneg _)]
  have hdiv_le : ∀ k : ℕ+, |a k| * (1 / (k : ℝ)) ≤ |a k| := fun k ↦
    mul_le_of_le_one_right (abs_nonneg _)
      (div_le_one_of_le₀ (Nat.one_le_cast.mpr k.pos) (by positivity))
  have hdiv_sum : Summable (fun k : ℕ+ ↦ |a k| * (1 / (k : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdiv_le ha_abs
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (discretePerturbSeq_nonneg n) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hg_sum : Summable g :=
    (ENNReal.summable_toReal (hg_enn ▸ hdiv_sum.tsum_ofReal_ne_top)).congr
      fun n ↦ ENNReal.toReal_ofReal (hg_nn n)
  have hhead_abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_g hg_sum
  have htsum_g :=
    tsum_eq_of_tsum_ofReal_eq hg_nn hg_sum (fun _ ↦ by positivity) hdiv_sum hg_enn
  refine ⟨summable_abs_iff.mp hhead_abs, ?_⟩
  calc ∑' n : ℕ+, |modifiedHeadPart a n|
      ≤ ∑' n : ℕ+, g n := hhead_abs.tsum_le_tsum hle_g hg_sum
    _ = ∑' k : ℕ+, |a k| * (1 / (k : ℝ)) := htsum_g
    _ ≤ ∑' k : ℕ+, |a k| := hdiv_sum.tsum_le_tsum hdiv_le ha_abs

private lemma sum_Ico_one_div_add_one_eq_harmonic_sub_one (k : ℕ+) :
    (∑ n ∈ Finset.Ico 1 k, (1 / ((n : ℝ) + 1))) = (harmonic (k : ℕ) : ℝ) - 1 := by
  have hk_eq : k.natPred + 1 = (k : ℕ) := Nat.sub_add_cancel k.pos
  have hharm : (harmonic (k : ℕ) : ℝ) =
      (∑ j ∈ Finset.range k.natPred, (1 / (((j + 1 : ℕ) : ℝ) + 1))) + 1 := by
    rw [harmonic, ← hk_eq, Rat.cast_sum,
      Finset.sum_range_succ' (fun i : ℕ ↦ (((↑(i + 1) : ℚ)⁻¹ : ℚ) : ℝ)) k.natPred]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    · simp
  rw [sum_Ico_pnat_eq_sum_range_succPNat]
  simp only [Nat.succPNat_coe]
  linarith

private lemma harmonic_sub_one_nonneg (k : ℕ+) : 0 ≤ (harmonic (k : ℕ) : ℝ) - 1 := by
  rw [← sum_Ico_one_div_add_one_eq_harmonic_sub_one]
  exact Finset.sum_nonneg fun n _ ↦ by positivity

private lemma harmonic_sub_one_le_log_add_one (k : ℕ+) :
    (harmonic (k : ℕ) : ℝ) - 1 ≤ Real.log ((k : ℝ) + 1) := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (k : ℕ)
  rw [Real.eulerMascheroniSeq] at h1
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

private lemma log_add_one_le_harmonic_sub_one_add_log_two (k : ℕ+) :
    Real.log ((k : ℝ) + 1) ≤ ((harmonic (k : ℕ) : ℝ) - 1) + Real.log 2 := by
  have hmono := Real.strictMono_eulerMascheroniSeq.monotone (Nat.succ_le_of_lt k.pos)
  have he1 : Real.eulerMascheroniSeq 1 = 1 - Real.log 2 := by rw [Real.eulerMascheroniSeq]; norm_num
  rw [he1, Real.eulerMascheroniSeq] at hmono
  linarith

private lemma ennreal_tsum_tail_eq_tsum_harmonic {b : ℕ+ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hb : Summable b) :
    (∑' n : ℕ+, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ∑' k : ℕ+, if n < k then b k else 0)) =
      ∑' k : ℕ+, ENNReal.ofReal (b k * ((harmonic (k : ℕ) : ℝ) - 1)) := by
  have hstep : ∀ n : ℕ+,
      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * ∑' k : ℕ+, if n < k then b k else 0) =
        ∑' k : ℕ+, if n < k then ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (b k)
          else 0 := fun n ↦ by
    have htail_nn : ∀ k : ℕ+, 0 ≤ (if n < k then b k else 0) := fun k ↦ by
      split_ifs; exacts [hb_nn k, le_rfl]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg htail_nn (summable_ite_of_summable hb),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by split_ifs <;> simp
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  have hfin : (∑' n : ℕ+, if n < k then
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (b k) else 0) =
      ENNReal.ofReal (b k) * ∑ n ∈ Finset.Ico 1 k, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [tsum_eq_sum (s := Finset.Ico 1 k) fun n hn ↦ by
      rw [mem_Ico_one_pnat_iff] at hn; simp [hn], Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [mem_Ico_one_pnat_iff] at hn; simp [hn, mul_comm]
  rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity),
    sum_Ico_one_div_add_one_eq_harmonic_sub_one, ENNReal.ofReal_mul (hb_nn k)]

private lemma summable_and_tsum_modifiedTailPart_le_of_log_summable {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (hlog : Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1))) :
    Summable (modifiedTailPart a) ∧
      ∑' n : ℕ+, |modifiedTailPart a n| ≤ ∑' k : ℕ+, |a k| * Real.log ((k : ℝ) + 1) := by
  have ha_abs := memℓp_one_iff_summable_abs.mp ha
  let g : ℕ+ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * ∑' k : ℕ+, if n < k then |a k| else 0
  have hle_g : ∀ n : ℕ+, |modifiedTailPart a n| ≤ g n := fun n ↦ by
    rw [modifiedTailPart, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_norm : Summable (fun k : ℕ+ ↦ ‖if n < k then a k else 0‖) :=
      ((summable_ite_of_summable (memℓp_one_iff_summable.mp ha) (p := fun k ↦ n < k)).abs).congr
        fun k ↦ (Real.norm_eq_abs _).symm
    have h1 := norm_tsum_le_tsum_norm hsum_norm
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq (tsum_congr fun k ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs <;> simp
  have hharm_nn : ∀ k : ℕ+, 0 ≤ |a k| * ((harmonic (k : ℕ) : ℝ) - 1) := fun k ↦
    mul_nonneg (abs_nonneg _) (harmonic_sub_one_nonneg k)
  have hharm_sum : Summable (fun k : ℕ+ ↦ |a k| * ((harmonic (k : ℕ) : ℝ) - 1)) :=
    Summable.of_nonneg_of_le hharm_nn
      (fun k ↦ mul_le_mul_of_nonneg_left (harmonic_sub_one_le_log_add_one k) (abs_nonneg _)) hlog
  have hg_enn := ennreal_tsum_tail_eq_tsum_harmonic (fun k ↦ abs_nonneg (a k)) ha_abs
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by split_ifs <;> positivity)
  have hg_sum : Summable g :=
    (ENNReal.summable_toReal (hg_enn ▸ hharm_sum.tsum_ofReal_ne_top)).congr
      fun n ↦ ENNReal.toReal_ofReal (hg_nn n)
  have htail_abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_g hg_sum
  have htsum_g := tsum_eq_of_tsum_ofReal_eq hg_nn hg_sum hharm_nn hharm_sum hg_enn
  refine ⟨summable_abs_iff.mp htail_abs, ?_⟩
  calc ∑' n : ℕ+, |modifiedTailPart a n|
      ≤ ∑' n : ℕ+, g n := htail_abs.tsum_le_tsum hle_g hg_sum
    _ = ∑' k : ℕ+, |a k| * ((harmonic (k : ℕ) : ℝ) - 1) := htsum_g
    _ ≤ ∑' k : ℕ+, |a k| * Real.log ((k : ℝ) + 1) := hharm_sum.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (harmonic_sub_one_le_log_add_one k) (abs_nonneg _)) hlog

/-- **Sufficiency of the logarithmic condition**: if $a \in \ell^1(\mathbb{N}_+)$ satisfies
$\sum_{k=1}^\infty |a_k| \ln(k + 1) < \infty$, then `discreteModifiedHardyOp a` belongs to
$\ell^1(\mathbb{N}_+)$. -/
theorem memℓp_one_discreteModifiedHardyOp_of_log_summable {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (hlog : Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1))) :
    Memℓp (discreteModifiedHardyOp a) 1 := by
  rw [memℓp_one_iff_summable]
  have hhead := (summable_and_tsum_modifiedHeadPart_le ha).1
  have htail := (summable_and_tsum_modifiedTailPart_le_of_log_summable ha hlog).1
  exact (hhead.sub htail).congr fun n ↦ (discreteModifiedHardyOp_eq_head_sub_tail ha n).symm

private lemma summable_and_tsum_mul_log_le_of_nonneg {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (ha_nn : ∀ n, 0 ≤ a n) (hΓ : Memℓp (discreteModifiedHardyOp a) 1) :
    Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1)) ∧
      ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) ≤
        (∑' n : ℕ+, |discreteModifiedHardyOp a n|) + (1 + Real.log 2) * ∑' k : ℕ+, a k := by
  have ha_sum := memℓp_one_iff_summable.mp ha
  have hhead := summable_and_tsum_modifiedHeadPart_le ha
  have hΓ_sum := memℓp_one_iff_summable.mp hΓ
  have htail_eq : modifiedTailPart a = fun n ↦ modifiedHeadPart a n - discreteModifiedHardyOp a n :=
    funext fun n ↦ by linarith [discreteModifiedHardyOp_eq_head_sub_tail ha n]
  have htail_sum : Summable (modifiedTailPart a) := htail_eq ▸ hhead.1.sub hΓ_sum
  have htail_nn : ∀ n, 0 ≤ modifiedTailPart a n := fun n ↦
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by split_ifs; exacts [ha_nn k, le_rfl])
  have henn : (∑' n : ℕ+, ENNReal.ofReal (modifiedTailPart a n)) =
      ∑' k : ℕ+, ENNReal.ofReal (a k * ((harmonic (k : ℕ) : ℝ) - 1)) :=
    ennreal_tsum_tail_eq_tsum_harmonic ha_nn ha_sum
  have hharm_nn : ∀ k : ℕ+, 0 ≤ a k * ((harmonic (k : ℕ) : ℝ) - 1) := fun k ↦
    mul_nonneg (ha_nn k) (harmonic_sub_one_nonneg k)
  have hharm_sum : Summable (fun k : ℕ+ ↦ a k * ((harmonic (k : ℕ) : ℝ) - 1)) :=
    (ENNReal.summable_toReal (henn ▸ htail_sum.tsum_ofReal_ne_top)).congr
      fun k ↦ ENNReal.toReal_ofReal (hharm_nn k)
  have htsum_harm := (tsum_eq_of_tsum_ofReal_eq htail_nn htail_sum hharm_nn hharm_sum henn).symm
  have hlog_nn : ∀ k : ℕ+, 0 ≤ a k * Real.log ((k : ℝ) + 1) := fun k ↦
    mul_nonneg (ha_nn k) (log_pnat_add_one_nonneg k)
  have hlog_le : ∀ k : ℕ+, a k * Real.log ((k : ℝ) + 1) ≤
      a k * ((harmonic (k : ℕ) : ℝ) - 1) + Real.log 2 * a k := fun k ↦ by
    linarith [mul_le_mul_of_nonneg_left (log_add_one_le_harmonic_sub_one_add_log_two k) (ha_nn k)]
  have hrhs_sum := hharm_sum.add (ha_sum.mul_left (Real.log 2))
  have hlog_sum := Summable.of_nonneg_of_le hlog_nn hlog_le hrhs_sum
  refine ⟨hlog_sum, ?_⟩
  have htail_bound : ∑' n : ℕ+, modifiedTailPart a n ≤
      (∑' k : ℕ+, a k) + ∑' n : ℕ+, |discreteModifiedHardyOp a n| := by
    have hpt : ∀ n : ℕ+, modifiedTailPart a n ≤
        |modifiedHeadPart a n| + |discreteModifiedHardyOp a n| := fun n ↦ by
      linarith [discreteModifiedHardyOp_eq_head_sub_tail ha n,
        le_abs_self (modifiedHeadPart a n), neg_le_abs (discreteModifiedHardyOp a n)]
    have h1 := htail_sum.tsum_le_tsum hpt (hhead.1.abs.add hΓ_sum.abs)
    rw [hhead.1.abs.tsum_add hΓ_sum.abs] at h1
    simp_rw [abs_of_nonneg (ha_nn _)] at hhead
    linarith [hhead.2]
  have h3 := hlog_sum.tsum_le_tsum hlog_le hrhs_sum
  rw [hharm_sum.tsum_add (ha_sum.mul_left (Real.log 2)), tsum_mul_left, htsum_harm] at h3
  linarith

/-- **Necessity of the logarithmic condition for nonnegative sequences**: if
$a \in \ell^1(\mathbb{N}_+)$ is nonnegative and $\tilde{\Gamma} a \in \ell^1(\mathbb{N}_+)$, then
$\sum_{k=1}^\infty |a_k| \ln(k + 1) < \infty$. -/
theorem summable_mul_log_of_memℓp_one_discreteModifiedHardyOp_nonneg {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (ha_nn : ∀ n, 0 ≤ a n) (hΓ : Memℓp (discreteModifiedHardyOp a) 1) :
    Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1)) := by
  refine (summable_and_tsum_mul_log_le_of_nonneg ha ha_nn hΓ).1.congr fun k ↦ ?_
  rw [abs_of_nonneg (ha_nn k)]

/-- **Necessity of the logarithmic condition for positive sequences**: if
$a \in \ell^1(\mathbb{N}_+)$ has strictly positive terms and
$\tilde{\Gamma} a \in \ell^1(\mathbb{N}_+)$, then
$\sum_{k=1}^\infty |a_k| \ln(k + 1) < \infty$. -/
theorem summable_mul_log_of_memℓp_one_discreteModifiedHardyOp {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (ha_pos : ∀ n, 0 < a n) (hΓ : Memℓp (discreteModifiedHardyOp a) 1) :
    Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1)) :=
  summable_mul_log_of_memℓp_one_discreteModifiedHardyOp_nonneg ha (fun n ↦ (ha_pos n).le) hΓ

/-! ### 7. Quantitative Bounds, Counterexample, Kernel & Repaired Graph-Norm Equivalence -/

/-- For a nonnegative sequence $a \in \ell^1(\mathbb{N}_+)$, $\tilde{\Gamma} a \in \ell^1$ if and
only if $\sum_{k=1}^\infty |a_k| \ln(k + 1) < \infty$. -/
theorem memℓp_one_discreteModifiedHardyOp_iff_of_nonneg {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (ha_nn : ∀ n, 0 ≤ a n) :
    Memℓp (discreteModifiedHardyOp a) 1 ↔
      Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1)) :=
  ⟨summable_mul_log_of_memℓp_one_discreteModifiedHardyOp_nonneg ha ha_nn,
    memℓp_one_discreteModifiedHardyOp_of_log_summable ha⟩

/-- For a positive sequence $a \in \ell^1(\mathbb{N}_+)$, $\tilde{\Gamma} a \in \ell^1$ if and
only if $\sum_{k=1}^\infty |a_k| \ln(k + 1) < \infty$. -/
theorem memℓp_one_discreteModifiedHardyOp_iff {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (ha_pos : ∀ n, 0 < a n) :
    Memℓp (discreteModifiedHardyOp a) 1 ↔
      Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1)) :=
  memℓp_one_discreteModifiedHardyOp_iff_of_nonneg ha (fun n ↦ (ha_pos n).le)

private lemma tsum_abs_discreteModifiedHardyOp_le_add {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (hlog : Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1))) :
    ∑' n : ℕ+, |discreteModifiedHardyOp a n| ≤
      (∑' k : ℕ+, |a k|) + ∑' k : ℕ+, |a k| * Real.log ((k : ℝ) + 1) := by
  have hhead := summable_and_tsum_modifiedHeadPart_le ha
  have htail := summable_and_tsum_modifiedTailPart_le_of_log_summable ha hlog
  have hΓ_abs := memℓp_one_iff_summable_abs.mp
    (memℓp_one_discreteModifiedHardyOp_of_log_summable ha hlog)
  have hpt : ∀ n : ℕ+, |discreteModifiedHardyOp a n| ≤
      |modifiedHeadPart a n| + |modifiedTailPart a n| := fun n ↦ by
    rw [discreteModifiedHardyOp_eq_head_sub_tail ha n]
    exact abs_sub _ _
  have hle := hΓ_abs.tsum_le_tsum hpt (hhead.1.abs.add htail.1.abs)
  rw [hhead.1.abs.tsum_add htail.1.abs] at hle
  linarith [hhead.2, htail.2]

/-- **Quantitative $\ell^1$ upper bound with the Euler–Mascheroni constant $\gamma$**: for any
nonnegative sequence $a \in \ell^1(\mathbb{N}_+)$ with $\sum_{k=1}^\infty a_k \ln(k + 1) < \infty$,
$\sum_{n=1}^\infty |(\tilde{\Gamma} a)_n| \le 2(\gamma \sum_{k=1}^\infty a_k +
\sum_{k=1}^\infty a_k \ln(k + 1))$. -/
theorem tsum_abs_discreteModifiedHardyOp_le {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (ha_nn : ∀ k, 0 ≤ a k)
    (hlog : Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1))) :
    ∑' n : ℕ+, |discreteModifiedHardyOp a n| ≤
      2 * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) := by
  have h1 := tsum_abs_discreteModifiedHardyOp_le_add ha
    (hlog.congr fun k ↦ by rw [abs_of_nonneg (ha_nn k)])
  simp_rw [abs_of_nonneg (ha_nn _)] at h1
  have ha_tsum_nn : 0 ≤ ∑' k : ℕ+, a k := tsum_nonneg ha_nn
  have hlog_tsum_nn : 0 ≤ ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) :=
    tsum_nonneg fun k ↦ mul_nonneg (ha_nn k) (log_pnat_add_one_nonneg k)
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hmul_γ : ∑' k : ℕ+, a k ≤ 2 * Real.eulerMascheroniConstant * ∑' k : ℕ+, a k :=
    le_mul_of_one_le_left ha_tsum_nn (by linarith)
  linarith

@[simp]
theorem discreteModifiedHardyOp_discretePerturbSeq (n : ℕ+) :
    discreteModifiedHardyOp discretePerturbSeq n = 0 := by
  rw [discreteModifiedHardyOp_def, discreteHardyOp_discretePerturbSeq, tsum_discretePerturbSeq,
    mul_one, one_div, sub_self]

/-- The $\ell^1$ norm of `discreteModifiedHardyOp discretePerturbSeq` vanishes identically. -/
theorem tsum_abs_discreteModifiedHardyOp_discretePerturbSeq :
    ∑' n : ℕ+, |discreteModifiedHardyOp discretePerturbSeq n| = 0 := by
  simp

/-- The logarithmically weighted series $\sum_{k=1}^\infty \frac{\ln(k + 1)}{k(k + 1)}$ is
summable. -/
theorem summable_discretePerturbSeq_mul_log :
    Summable (fun k : ℕ+ ↦ discretePerturbSeq k * Real.log ((k : ℝ) + 1)) := by
  have hΓ : Memℓp (discreteModifiedHardyOp discretePerturbSeq) 1 := by
    rw [show discreteModifiedHardyOp discretePerturbSeq = 0 from
      funext discreteModifiedHardyOp_discretePerturbSeq]
    exact zero_memℓp
  have h := summable_mul_log_of_memℓp_one_discreteModifiedHardyOp memℓp_one_discretePerturbSeq
    discretePerturbSeq_pos hΓ
  exact h.congr fun k ↦ by rw [abs_of_pos (discretePerturbSeq_pos k)]

/-- On `discretePerturbSeq`, the weighted quantity
$\gamma \sum_{k=1}^\infty \lambda_k + \sum_{k=1}^\infty \lambda_k \ln(k + 1)$ is strictly positive.
-/
theorem weighted_tsum_discretePerturbSeq_pos :
    0 < Real.eulerMascheroniConstant * ∑' k : ℕ+, discretePerturbSeq k +
      ∑' k : ℕ+, discretePerturbSeq k * Real.log ((k : ℝ) + 1) := by
  rw [tsum_discretePerturbSeq, mul_one]
  have hγ : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hnn : 0 ≤ ∑' k : ℕ+, discretePerturbSeq k * Real.log ((k : ℝ) + 1) :=
    tsum_nonneg fun k ↦ mul_nonneg (discretePerturbSeq_nonneg k) (log_pnat_add_one_nonneg k)
  linarith

/-- **Refutation of the homogeneous lower bound**: no positive universal constant $c > 0$ can bound
$\|\tilde{\Gamma} a\|_{\ell^1}$ from below by
$c(\gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1))$ across all positive summable
sequences, since `discretePerturbSeq` annihilates `discreteModifiedHardyOp`. -/
theorem not_exists_pos_lower_bound_discreteModifiedHardyOp :
    ¬ ∃ c > 0, ∀ a : ℕ+ → ℝ, Memℓp a 1 → (∀ k, 0 < a k) →
      Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1)) →
      c * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) ≤
        ∑' n : ℕ+, |discreteModifiedHardyOp a n| := by
  rintro ⟨c, hc, hbound⟩
  have h := hbound discretePerturbSeq memℓp_one_discretePerturbSeq discretePerturbSeq_pos
    summable_discretePerturbSeq_mul_log
  rw [tsum_abs_discreteModifiedHardyOp_discretePerturbSeq] at h
  have hpos := mul_pos hc weighted_tsum_discretePerturbSeq_pos
  linarith

/-- **Exact kernel characterization of `discreteModifiedHardyOp`**: a sequence $a : \mathbb{N}_+ \to
\mathbb{R}$ satisfies $\tilde{\Gamma} a = 0$ if and only if $a$ is the scalar multiple
$(\sum_{j=1}^\infty a_j)\,\lambda$ of `discretePerturbSeq`. -/
theorem discreteModifiedHardyOp_eq_zero_iff {a : ℕ+ → ℝ} :
    (∀ n, discreteModifiedHardyOp a n = 0) ↔
      ∀ k, a k = (∑' j : ℕ+, a j) * discretePerturbSeq k := by
  simp_rw [discreteModifiedHardyOp_eq_discreteHardyOp_sub, discreteHardyOp_eq_zero_iff,
    sub_eq_zero]

/-- Every sequence in the kernel of `discreteModifiedHardyOp` automatically belongs to
$\ell^1(\mathbb{N}_+)$. -/
theorem memℓp_one_of_discreteModifiedHardyOp_eq_zero {a : ℕ+ → ℝ}
    (h : ∀ n, discreteModifiedHardyOp a n = 0) : Memℓp a 1 := by
  rw [show a = (∑' j : ℕ+, a j) • discretePerturbSeq from
    funext (discreteModifiedHardyOp_eq_zero_iff.mp h)]
  exact memℓp_one_discretePerturbSeq.const_smul _

/-- **Kernel characterization on $\ell^1(\mathbb{N}_+, \mathbb{R})$**: an element
$x \in \ell^1(\mathbb{N}_+, \mathbb{R})$ lies in the kernel of `discreteModifiedHardyOp` if and
only if $x_k = (\sum_{j=1}^\infty x_j)\,\lambda_k$ for all $k$. -/
theorem discreteModifiedHardyOp_lp_eq_zero_iff (x : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    (∀ n, discreteModifiedHardyOp x n = 0) ↔
      ∀ k, x k = (∑' j : ℕ+, x j) * discretePerturbSeq k :=
  discreteModifiedHardyOp_eq_zero_iff

/-- **Repaired two-sided graph-norm bounds**: for every nonnegative sequence $a \in \ell^1$ with
$\sum_{k=1}^\infty a_k \ln(k + 1) < \infty$, the graph norm
$\|\tilde{\Gamma} a\|_{\ell^1} + \|a\|_{\ell^1}$ is equivalent to
$\gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1)$ with explicit universal constants
$c_1 = 1 / 3$ and $c_2 = 4$. -/
theorem discreteModifiedHardyOp_graph_norm_bounds {a : ℕ+ → ℝ} (ha : Memℓp a 1)
    (ha_nn : ∀ k, 0 ≤ a k)
    (hlog : Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1))) :
    (1 / 3 : ℝ) * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) ≤
      (∑' n : ℕ+, |discreteModifiedHardyOp a n|) + (∑' k : ℕ+, |a k|) ∧
    (∑' n : ℕ+, |discreteModifiedHardyOp a n|) + (∑' k : ℕ+, |a k|) ≤
      4 * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) := by
  have hlog_abs : Summable (fun k : ℕ+ ↦ |a k| * Real.log ((k : ℝ) + 1)) :=
    hlog.congr fun k ↦ by rw [abs_of_nonneg (ha_nn k)]
  have hΓ := memℓp_one_discreteModifiedHardyOp_of_log_summable ha hlog_abs
  have ha_tsum_nn : 0 ≤ ∑' k : ℕ+, a k := tsum_nonneg ha_nn
  have hΓ_tsum_nn : 0 ≤ ∑' n : ℕ+, |discreteModifiedHardyOp a n| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  have hlog_tsum_nn : 0 ≤ ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) :=
    tsum_nonneg fun k ↦ mul_nonneg (ha_nn k) (log_pnat_add_one_nonneg k)
  simp_rw [abs_of_nonneg (ha_nn _)]
  refine ⟨?_, ?_⟩
  · have hlow := (summable_and_tsum_mul_log_le_of_nonneg ha ha_nn hΓ).2
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hγ_hi := Real.eulerMascheroniConstant_lt_two_thirds
    have hcoef : (1 + Real.log 2 + Real.eulerMascheroniConstant) * ∑' k : ℕ+, a k ≤
        3 * ∑' k : ℕ+, a k := mul_le_mul_of_nonneg_right (by linarith) ha_tsum_nn
    linarith
  · have hup := tsum_abs_discreteModifiedHardyOp_le_add ha hlog_abs
    simp_rw [abs_of_nonneg (ha_nn _)] at hup
    have hγ_lo := Real.one_half_lt_eulerMascheroniConstant
    have hcoef : 2 * ∑' k : ℕ+, a k ≤ 4 * Real.eulerMascheroniConstant * ∑' k : ℕ+, a k :=
      mul_le_mul_of_nonneg_right (by linarith) ha_tsum_nn
    linarith

/-- Existential universal-constant formulation of the repaired two-sided graph-norm equivalence
for `discreteModifiedHardyOp`. -/
theorem exists_discreteModifiedHardyOp_graph_norm_equiv :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {a : ℕ+ → ℝ}, Memℓp a 1 → (∀ k, 0 ≤ a k) →
      Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1)) →
      c₁ * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
          ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) ≤
        (∑' n : ℕ+, |discreteModifiedHardyOp a n|) + (∑' k : ℕ+, |a k|) ∧
      (∑' n : ℕ+, |discreteModifiedHardyOp a n|) + (∑' k : ℕ+, |a k|) ≤
        c₂ * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
          ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) :=
  ⟨1 / 3, by norm_num, 4, by norm_num, fun ha ha_nn hlog ↦
    discreteModifiedHardyOp_graph_norm_bounds ha ha_nn hlog⟩

/-- `lp` norm formulation of the repaired two-sided graph-norm equivalence on
$\ell^1(\mathbb{N}_+, \mathbb{R})$. -/
theorem norm_lp_discreteModifiedHardyOp_add_norm_bounds
    (x : lp (fun _ : ℕ+ ↦ ℝ) 1) (hx_nn : ∀ k, 0 ≤ x k)
    (hlog : Summable (fun k : ℕ+ ↦ x k * Real.log ((k : ℝ) + 1))) :
    let hlog_abs : Summable (fun k : ℕ+ ↦ |x k| * Real.log ((k : ℝ) + 1)) :=
      hlog.congr fun k ↦ by rw [abs_of_nonneg (hx_nn k)]
    let y : lp (fun _ : ℕ+ ↦ ℝ) 1 :=
      ⟨discreteModifiedHardyOp x,
        memℓp_one_discreteModifiedHardyOp_of_log_summable x.2 hlog_abs⟩
    (1 / 3 : ℝ) * (Real.eulerMascheroniConstant * ∑' k : ℕ+, x k +
        ∑' k : ℕ+, x k * Real.log ((k : ℝ) + 1)) ≤ ‖y‖ + ‖x‖ ∧
    ‖y‖ + ‖x‖ ≤
      4 * (Real.eulerMascheroniConstant * ∑' k : ℕ+, x k +
        ∑' k : ℕ+, x k * Real.log ((k : ℝ) + 1)) := by
  intro hlog_abs y
  rw [norm_lp_one_eq_tsum y, norm_lp_one_eq_tsum x]
  exact discreteModifiedHardyOp_graph_norm_bounds x.2 hx_nn hlog

/-! ### Non-degenerate Positive Witness Outside the Kernel -/

/-- The geometric sequence $k \mapsto (1 / 2)^k$ on $\mathbb{N}_+$, providing a non-degenerate
strictly positive witness outside the kernel of `discreteModifiedHardyOp`. -/
noncomputable def geometricHalfSeq (k : ℕ+) : ℝ :=
  (1 / 2 : ℝ) ^ (k : ℕ)

/-- Explicit formula for `geometricHalfSeq`. -/
theorem geometricHalfSeq_def (k : ℕ+) :
    geometricHalfSeq k = (1 / 2 : ℝ) ^ (k : ℕ) := by
  rfl

/-- Every term of `geometricHalfSeq` is strictly positive. -/
theorem geometricHalfSeq_pos (k : ℕ+) : 0 < geometricHalfSeq k := by
  rw [geometricHalfSeq_def]; positivity

/-- The geometric series $\sum_{k=1}^\infty (1 / 2)^k$ sums to $1$. -/
theorem hasSum_geometricHalfSeq : HasSum geometricHalfSeq 1 := by
  rw [show geometricHalfSeq = fun k : ℕ+ ↦ (1 / 2 : ℝ) ^ (k : ℕ) from
      funext geometricHalfSeq_def,
    hasSum_pnat_iff (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)]
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  norm_num at h ⊢
  exact h

/-- `geometricHalfSeq` belongs to $\ell^1(\mathbb{N}_+)$. -/
theorem memℓp_one_geometricHalfSeq : Memℓp geometricHalfSeq 1 :=
  memℓp_one_iff_summable.mpr hasSum_geometricHalfSeq.summable

/-- The geometric series $\sum_{k=1}^\infty (1 / 2)^k$ equals $1$. -/
theorem tsum_geometricHalfSeq : ∑' k : ℕ+, geometricHalfSeq k = 1 :=
  hasSum_geometricHalfSeq.tsum_eq

private lemma natCast_le_three_halves_pow (n : ℕ) : (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    rcases eq_or_ne m 1 with rfl | hm1
    · norm_num
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    calc ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      _ ≤ (3 / 2 : ℝ) * (m : ℝ) := by linarith
      _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']

/-- At $n = 2$, `discreteModifiedHardyOp geometricHalfSeq 2 = 1 / 24`. -/
theorem discreteModifiedHardyOp_geometricHalfSeq_two :
    discreteModifiedHardyOp geometricHalfSeq 2 = 1 / 24 := by
  have hset : Finset.Icc (1 : ℕ+) 2 = {1, 2} := by decide
  rw [discreteModifiedHardyOp_def, discreteHardyOp_def, hset, tsum_geometricHalfSeq,
    Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2), geometricHalfSeq_def, geometricHalfSeq_def]
  norm_num

/-- Non-degeneracy witness: `geometricHalfSeq` is strictly positive, summable, logarithmically
summable, and mapped into $\ell^1(\mathbb{N}_+)$ with strictly positive $\ell^1$ image norm under
`discreteModifiedHardyOp`. -/
theorem geometricHalfSeq_spec :
    (∀ k, 0 < geometricHalfSeq k) ∧
      Memℓp geometricHalfSeq 1 ∧
      Summable (fun k : ℕ+ ↦ |geometricHalfSeq k| * Real.log ((k : ℝ) + 1)) ∧
      Memℓp (discreteModifiedHardyOp geometricHalfSeq) 1 ∧
      0 < ∑' n : ℕ+, |discreteModifiedHardyOp geometricHalfSeq n| := by
  have hlog : Summable (fun k : ℕ+ ↦ |geometricHalfSeq k| * Real.log ((k : ℝ) + 1)) := by
    have hgeom34 : Summable (fun k : ℕ+ ↦ (3 / 4 : ℝ) ^ (k : ℕ)) :=
      (summable_pnat_iff_summable_nat (f := fun n : ℕ ↦ (3 / 4 : ℝ) ^ n)).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (log_pnat_add_one_nonneg k)) (fun k ↦ ?_) hgeom34
    rw [abs_of_pos (geometricHalfSeq_pos k), geometricHalfSeq_def]
    have hlog_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    calc (1 / 2 : ℝ) ^ (k : ℕ) * Real.log ((k : ℝ) + 1)
        ≤ (1 / 2 : ℝ) ^ (k : ℕ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (k : ℕ) * (3 / 2 : ℝ) ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_left (natCast_le_three_halves_pow (k : ℕ)) (by positivity)
      _ = (3 / 4 : ℝ) ^ (k : ℕ) := by rw [← mul_pow]; norm_num
  have hΓ := memℓp_one_discreteModifiedHardyOp_of_log_summable memℓp_one_geometricHalfSeq hlog
  have hΓ_abs := memℓp_one_iff_summable_abs.mp hΓ
  have hpos : 0 < ∑' n : ℕ+, |discreteModifiedHardyOp geometricHalfSeq n| := by
    have hle := hΓ_abs.le_tsum (2 : ℕ+) (fun _ _ ↦ abs_nonneg _)
    rw [discreteModifiedHardyOp_geometricHalfSeq_two] at hle
    norm_num at hle ⊢; linarith
  exact ⟨geometricHalfSeq_pos, memℓp_one_geometricHalfSeq, hlog, hΓ, hpos⟩

/-- **Refutation of the homogeneous lower bound on non-kernel positive sequences**: even restricting
to strictly positive sequences $a \in \ell^1(\mathbb{N}_+)$ for which both
$\|\tilde{\Gamma} a\|_{\ell^1} > 0$ and
$\gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1) > 0$, no positive constant $c > 0$
satisfies $c(\gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1)) \le
\|\tilde{\Gamma} a\|_{\ell^1}$. -/
theorem not_exists_pos_lower_bound_discreteModifiedHardyOp_of_pos :
    ¬ ∃ c > 0, ∀ a : ℕ+ → ℝ, Memℓp a 1 → (∀ k, 0 < a k) →
      Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1)) →
      0 < ∑' n : ℕ+, |discreteModifiedHardyOp a n| →
      0 < Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) →
      c * (Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1)) ≤
        ∑' n : ℕ+, |discreteModifiedHardyOp a n| := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨hgeom_pos, hgeom_lp, hgeom_log_abs, _, hM_pos⟩ := geometricHalfSeq_spec
  set M : ℝ := ∑' n : ℕ+, |discreteModifiedHardyOp geometricHalfSeq n|
  set B₀ : ℝ := Real.eulerMascheroniConstant * ∑' k : ℕ+, discretePerturbSeq k +
    ∑' k : ℕ+, discretePerturbSeq k * Real.log ((k : ℝ) + 1)
  have hB₀_pos : 0 < B₀ := weighted_tsum_discretePerturbSeq_pos
  let ε : ℝ := (c * B₀) / (2 * M)
  have hε : 0 < ε := div_pos (mul_pos hc hB₀_pos) (mul_pos zero_lt_two hM_pos)
  let a : ℕ+ → ℝ := discretePerturbSeq + ε • geometricHalfSeq
  have ha_sum : Summable a :=
    hasSum_discretePerturbSeq.summable.add (hasSum_geometricHalfSeq.summable.mul_left ε)
  have ha_lp : Memℓp a 1 := memℓp_one_iff_summable.mpr ha_sum
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    add_pos (discretePerturbSeq_pos k) (mul_pos hε (hgeom_pos k))
  have hgeom_log : Summable (fun k : ℕ+ ↦ geometricHalfSeq k * Real.log ((k : ℝ) + 1)) :=
    hgeom_log_abs.congr fun k ↦ by rw [abs_of_pos (hgeom_pos k)]
  have ha_log : Summable (fun k : ℕ+ ↦ a k * Real.log ((k : ℝ) + 1)) :=
    (summable_discretePerturbSeq_mul_log.add (hgeom_log.mul_left ε)).congr fun k ↦ by
      simp only [a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hΓ_eq : ∑' n : ℕ+, |discreteModifiedHardyOp a n| = c * B₀ / 2 := by
    have hcongr : ∑' n : ℕ+, |discreteModifiedHardyOp a n| =
        ∑' n : ℕ+, ε * |discreteModifiedHardyOp geometricHalfSeq n| :=
      tsum_congr fun n ↦ by
        simp only [a]
        rw [discreteModifiedHardyOp_add memℓp_one_discretePerturbSeq (hgeom_lp.const_smul ε) n,
          discreteModifiedHardyOp_discretePerturbSeq n, zero_add, discreteModifiedHardyOp_smul,
          abs_mul, abs_of_pos hε]
    rw [hcongr, tsum_mul_left]
    change ε * M = c * B₀ / 2
    simp only [ε]
    field_simp [hM_pos.ne']
  have hB₀_le : B₀ ≤ Real.eulerMascheroniConstant * ∑' k : ℕ+, a k +
      ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) := by
    have hγ : 0 ≤ Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    have h1 : ∑' k : ℕ+, discretePerturbSeq k ≤ ∑' k : ℕ+, a k :=
      hasSum_discretePerturbSeq.summable.tsum_le_tsum
        (fun k ↦ le_add_of_nonneg_right (mul_nonneg hε.le (hgeom_pos k).le)) ha_sum
    have h2 : ∑' k : ℕ+, discretePerturbSeq k * Real.log ((k : ℝ) + 1) ≤
        ∑' k : ℕ+, a k * Real.log ((k : ℝ) + 1) :=
      summable_discretePerturbSeq_mul_log.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hε.le (hgeom_pos k).le))
        (log_pnat_add_one_nonneg k)) ha_log
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hγ) h2
  have hΓ_pos : 0 < ∑' n : ℕ+, |discreteModifiedHardyOp a n| := by rw [hΓ_eq]; positivity
  have hle := hbound a ha_lp ha_pos ha_log hΓ_pos (hB₀_pos.trans_le hB₀_le)
  rw [hΓ_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hB₀_le hc.le
  linarith [mul_pos hc hB₀_pos]

end Papers.arxiv_2603_21252
