module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.Coupling

/-!
# Counterexample Without Ergodic Weights: Lemma 4.3 and Proposition 1.4

This module completes Section 4 ("A counterexample in the general case") and proves Proposition 1.4
of Emmanuel Kammerer (`arXiv:2607.05366v1`) under standard Lean axioms:

1. **Lemma 4.3 (label `lemme hauteur au plus cinq demi`)**:
   $\mathbb{P}(d(\mathcal{T}_n(f_n)) \ge \frac{5}{2} \log n) \to 0$ as $n \to \infty$ for any
   `{1, 3}`-valued weight profile $f_\infty$ equal to `3` from depth $A$ onward and its truncation
   `truncatedWeight f_inf n`.
2. **Proposition 1.4 (label `lemme contre-exemple`)**: inductive construction of a weight
   function `counterexampleWeight : ℕ → ℝ` taking values in $\{1, 3\}$ such that, almost surely for
   every `IsDepthWeightedTreeProcess counterexampleWeight P T` (and specifically `canonicalTree`),
   $$\liminf_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \le \frac{5}{2}
     \qquad\text{and}\qquad
     \limsup_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \ge e.$$

## Main declarations

* `Papers.arxiv_2607_05366.lemma_depth_le_five_halves`,
  `Papers.arxiv_2607_05366.lemma_depth_le_five_halves_canonical`: Lemma 4.3.
* `Papers.arxiv_2607_05366.counterexampleWeight`,
  `Papers.arxiv_2607_05366.counterexampleWeight_mem_one_or_three`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_liminf_limsup_counterexampleWeight`,
  `Papers.arxiv_2607_05366.proposition_counterexample`: Proposition 1.4.

## Source correspondence

* Section 4, Lemma 4.3 (`depth_weighted_trees.tex`, label `lemme hauteur au plus cinq demi`,
  lines 1018–1070).
* Section 1, Proposition 1.4 (`depth_weighted_trees.tex`, label `lemme contre-exemple`,
  lines 252–258) and proof (lines 1072–1074).
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Numerical exponent bounds and Lemma 4.3 (label `lemme hauteur au plus cinq demi`) -/

private lemma exp_pow_nat_eq (x : ℝ) : ∀ m : ℕ, (Real.exp x) ^ m = Real.exp ((m : ℝ) * x)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, exp_pow_nat_eq x m, ← Real.exp_add]
    congr 1; push_cast; ring

private lemma log_three_le_bound : Real.log 3 ≤ 1105 / 1000 := by
  have h1 : 1 + (1105 / 128000 : ℝ) ≤ Real.exp (1105 / 128000) :=
    by linarith [Real.add_one_le_exp (1105 / 128000 : ℝ)]
  have hpow : (1 + (1105 / 128000 : ℝ)) ^ 128 ≤ (Real.exp (1105 / 128000)) ^ 128 :=
    pow_le_pow_left₀ (by norm_num) h1 128
  have hexp : ((128 : ℕ) : ℝ) * (1105 / 128000) = 1105 / 1000 := by norm_num
  rw [exp_pow_nat_eq, hexp] at hpow
  have h3 : (3 : ℝ) ≤ (1 + (1105 / 128000 : ℝ)) ^ 128 := by norm_num
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (h3.trans hpow)

private lemma exp_three_halves_le_bound : Real.exp (3 / 2) ≤ 453 / 100 := by
  have h1 : (253 / 256 : ℝ) ≤ Real.exp (-3 / 256) :=
    by linarith [Real.add_one_le_exp (-3 / 256 : ℝ)]
  have hpow : (253 / 256 : ℝ) ^ 128 ≤ (Real.exp (-3 / 256)) ^ 128 :=
    pow_le_pow_left₀ (by norm_num) h1 128
  have hexp : ((128 : ℕ) : ℝ) * (-3 / 256) = -(3 / 2) := by norm_num
  rw [exp_pow_nat_eq, hexp] at hpow
  have hfrac : (100 / 453 : ℝ) ≤ (253 / 256 : ℝ) ^ 128 := by norm_num
  have hm := mul_le_mul_of_nonneg_right (hfrac.trans hpow) (Real.exp_pos (3 / 2)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  linarith

private lemma counterexample_exponent_neg :
    2 * Real.log 3 - 15 / 4 + Real.exp (3 / 2) / 3 ≤ -1 / 50 := by
  linarith [log_three_le_bound, exp_three_halves_le_bound]

private lemma sum_inv_succ_Ico_one_le_log (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        let s : ℝ := ((m + 1 : ℕ) : ℝ)
        have hs_pos : 0 < s := by dsimp only [s]; positivity
        have hs1_pos : 0 < s + 1 := by linarith
        have h1 : s / (s + 1) ≤ Real.exp (-1 / (s + 1)) := by
          have ha := Real.add_one_le_exp (-1 / (s + 1))
          have hrew : -1 / (s + 1) + 1 = s / (s + 1) := by field_simp [hs1_pos.ne']; ring
          linarith
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / (s + 1))).le
        rw [show -1 / (s + 1) = -(1 / (s + 1)) by ring, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero] at hm
        have hm2 : Real.exp (1 / (s + 1)) ≤ (s + 1) / s := by
          have hmul := mul_le_mul_of_nonneg_left hm (div_nonneg hs1_pos.le hs_pos.le)
          have hlhs : ((s + 1) / s) * ((s / (s + 1)) * Real.exp (1 / (s + 1))) =
              Real.exp (1 / (s + 1)) := by
            field_simp [hs_pos.ne', hs1_pos.ne']
          rw [hlhs, mul_one] at hmul
          exact hmul
        have hlog := Real.log_le_log (Real.exp_pos _) hm2
        rw [Real.log_exp, Real.log_div hs1_pos.ne' hs_pos.ne'] at hlog
        have hs2 : ((m + 2 : ℕ) : ℝ) = s + 1 := by dsimp only [s]; push_cast; ring
        rw [hs2]
        exact hlog
      linarith

private lemma normProd_re_le_exp_invWeightSum {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    (normProd f c T n ω (x : ℂ)).re ≤
      Real.exp (Real.exp x * invWeightSum f c T n ω) := by
  rw [normProd_ofReal_re, invWeightSum_def, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ by
      positivity [Real.exp_pos x, (T k ω).totalWeight_pos hf])
    fun k _ ↦ ?_
  rw [mul_one_div]
  linarith [Real.add_one_le_exp (Real.exp x / (T k ω).totalWeight f)]

private lemma integral_profileMartingale_re_le_const {f : ℕ → ℝ} (hf1 : ∀ k, 1 ≤ f k)
    (hf : IsBoundedWeight f (1 / 3)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}
    (hT : IsDepthWeightedTreeProcess f P T) {n : ℕ} (hn : baseStep (1 / 3) ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    ∫ ω, (profileMartingale f (1 / 3) T n ω (x : ℂ)).re ∂P ≤
      ((baseStep (1 / 3) : ℝ) + 1) * Real.exp (x * (baseStep (1 / 3) : ℝ)) := by
  have hz : (x : ℂ) ∈ halfPlaneEPrime := mem_halfPlaneEPrime.mpr (by simpa using hx2)
  have heq := congrArg Complex.re (hT.integral_profileMartingale hf hz hn)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (hT.integrable_profileMartingale hf n hz),
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (hT.integrable_profileMartingale hf (baseStep (1 / 3)) hz)] at heq
  change (∫ ω, (profileMartingale f (1 / 3) T n ω (x : ℂ)).re ∂P) =
    ∫ ω, (profileMartingale f (1 / 3) T (baseStep (1 / 3)) ω (x : ℂ)).re ∂P at heq
  rw [heq]
  let n₀ := baseStep (1 / 3)
  have hpt : ∀ ω : Ω, (profileMartingale f (1 / 3) T n₀ ω (x : ℂ)).re ≤
      ((n₀ : ℝ) + 1) * Real.exp (x * (n₀ : ℝ)) := fun ω ↦ by
    rw [profileMartingale_baseStep, RecursiveTree.profileLaplace_ofReal_re]
    calc ∑ v : Fin (n₀ + 1),
            Real.exp (x * ((T n₀ ω).depth v : ℝ) - logWeightSum f ((T n₀ ω).depth v))
        ≤ ∑ _v : Fin (n₀ + 1), Real.exp (x * (n₀ : ℝ)) := by
          refine Finset.sum_le_sum fun v _ ↦ Real.exp_le_exp.mpr ?_
          have hS_nn : 0 ≤ logWeightSum f ((T n₀ ω).depth v) := by
            rw [logWeightSum_def]
            exact Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (hf1 j)
          have hd_le : ((T n₀ ω).depth v : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr ((T n₀ ω).depth_le v)
          have hm := mul_le_mul_of_nonneg_left hd_le hx0
          linarith
      _ = ((n₀ : ℝ) + 1) * Real.exp (x * (n₀ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hint_re : Integrable
      (fun ω ↦ (profileMartingale f (1 / 3) T n₀ ω (x : ℂ)).re) P :=
    Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf n₀ hz)
  calc ∫ ω, (profileMartingale f (1 / 3) T n₀ ω (x : ℂ)).re ∂P
      ≤ ∫ _ω, ((n₀ : ℝ) + 1) * Real.exp (x * (n₀ : ℝ)) ∂P :=
        integral_mono hint_re (integrable_const _) hpt
    _ = ((n₀ : ℝ) + 1) * Real.exp (x * (n₀ : ℝ)) := by simp

private lemma ae_invWeightSum_truncated_eventually_le {A : ℕ} {f_inf : ℕ → ℝ}
    (hf : IsOneOrThreeWeight f_inf) (hA : ∀ k ≥ A, f_inf k = 3) :
    ∀ᵐ ω ∂canonicalTreeMeasure, ∀ᶠ (n : ℕ) in Filter.atTop,
      invWeightSum (truncatedWeight f_inf n) (1 / 3)
        (coupledTreeSecond f_inf (truncatedWeight f_inf n)) n ω ≤
        (1 / 3 + 3 / 2000) * Real.log (n : ℝ) := by
  classical
  let ε_typ : ℝ := 1 / 1000
  have hε_pos : 0 < ε_typ := by norm_num
  filter_upwards [lemma_typical_depth_coupled hf hA hε_pos] with ω htyp
  let n₀ := baseStep (1 / 3)
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_llog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp ht_log
  have ht_ratio : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ)) + (n₀ : ℝ) + 1) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto
        (fun n : ℕ ↦ 2 / Real.sqrt (Real.log (n : ℝ)) + ((n₀ : ℝ) + 1) / Real.log (n : ℝ))
        Filter.atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht_log)).add
        (tendsto_const_nhds.div_atTop ht_log)
    rw [add_zero] at hsq
    refine squeeze_zero' ?_ ?_ hsq
    · filter_upwards [ht_llog.eventually_ge_atTop 0, ht_log.eventually_gt_atTop 0] with
        n hll hlog
      exact div_nonneg (by positivity) hlog.le
    · filter_upwards [ht_log.eventually_ge_atTop 1] with n hlog1
      have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
      have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hll_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
        have h1 : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤ Real.sqrt (Real.log (n : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        have h2 := Real.log_sqrt hlog_pos.le
        linarith
      have hdiv_sq : 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
          2 / Real.sqrt (Real.log (n : ℝ)) := by
        rw [div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne']
        have hsq_eq := Real.mul_self_sqrt hlog_pos.le
        calc 2 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))
            = 2 * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
          _ = 2 * Real.log (n : ℝ) := by rw [hsq_eq]
      calc (Real.log (Real.log (n : ℝ)) + (n₀ : ℝ) + 1) / Real.log (n : ℝ)
          ≤ (2 * Real.sqrt (Real.log (n : ℝ)) + ((n₀ : ℝ) + 1)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
        _ = 2 / Real.sqrt (Real.log (n : ℝ)) + ((n₀ : ℝ) + 1) / Real.log (n : ℝ) := by
            rw [add_div, hdiv_sq]
  let M_min : ℕ := max (max n₀ 1000) (Nat.ceil (Real.exp (2 * (A : ℝ))) + 1)
  filter_upwards [htyp,
    ht_log.eventually_ge_atTop (max 4 ((A : ℝ) + 4)),
    ht_llog.eventually_ge_atTop ((M_min : ℝ) + 1),
    (tendsto_order.mp ht_ratio).2 (1 / 2000) (by norm_num)] with
    n htyp_n hlog_ge hllog_ge hrat_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [le_max_left 4 ((A : ℝ) + 4)]
  let f_n := truncatedWeight f_inf n
  let T_n := coupledTreeSecond f_inf f_n
  let m_cut : ℕ := ⌊Real.log (Real.log (n : ℝ))⌋₊
  have hm_cut_ge : M_min ≤ m_cut :=
    Nat.le_floor (by linarith : (M_min : ℝ) ≤ Real.log (Real.log (n : ℝ)))
  have hm_cut_n0 : n₀ ≤ m_cut := (le_max_left n₀ 1000).trans ((le_max_left _ _).trans hm_cut_ge)
  have hm_cut_1000 : 1000 ≤ m_cut :=
    (le_max_right n₀ 1000).trans ((le_max_left _ _).trans hm_cut_ge)
  have hm_cut_expA : Real.exp (2 * (A : ℝ)) ≤ (m_cut : ℝ) := by
    have hceil : Nat.ceil (Real.exp (2 * (A : ℝ))) ≤ m_cut :=
      (Nat.le_succ _).trans ((le_max_right _ _).trans hm_cut_ge)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have hm_cut_le_log : (m_cut : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    Nat.floor_le (by
      have : (0 : ℝ) ≤ M_min := Nat.cast_nonneg M_min
      linarith)
  have hZ_ge1 : ∀ k : ℕ, 1 ≤ (T_n k ω).totalWeight f_n := fun k ↦ by
    rw [RecursiveTree.totalWeight_def]
    calc (1 : ℝ) ≤ ∑ _v : Fin (k + 1), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.succ_pos k
      _ ≤ ∑ v : Fin (k + 1), f_n ((T_n k ω).depth v) :=
          Finset.sum_le_sum fun v _ ↦ (hf.truncatedWeight n).one_le _
  have htail_Z : ∀ m : ℕ, m_cut ≤ m → m < n →
      1 / (T_n m ω).totalWeight f_n ≤ (1 / 3 + 1 / 1000) * (1 / ((m : ℝ) + 1)) := by
    intro m hm_lo hm_lt
    have hcard := htyp_n m hm_lo hm_lt.le
    let S_m := Finset.univ.filter fun v : Fin (m + 1) ↦
      (1 - ε_typ) * Real.log (m : ℝ) ≤ ((T_n m ω).depth v : ℝ) ∧
        ((T_n m ω).depth v : ℝ) ≤ (1 + ε_typ) * Real.log (m : ℝ)
    have hfn3 : ∀ v ∈ S_m, f_n ((T_n m ω).depth v) = 3 := fun v hv ↦ by
      obtain ⟨hd_lo, hd_hi⟩ := (Finset.mem_filter.mp hv).2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hlog_m_ge : 2 * (A : ℝ) ≤ Real.log (m : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _)
          (hm_cut_expA.trans (Nat.cast_le.mpr hm_lo))
        rwa [Real.log_exp] at this
      have hd_ge_A : A ≤ (T_n m ω).depth v := by
        have h1 : (A : ℝ) ≤ (1 - ε_typ) * Real.log (m : ℝ) := by
          dsimp only [ε_typ]
          have hA_nn : (0 : ℝ) ≤ A := Nat.cast_nonneg A
          linarith
        exact Nat.cast_le.mp (h1.trans hd_lo)
      have hd_le_L : (T_n m ω).depth v ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ := by
        have hlog_mn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hm_pos (Nat.cast_le.mpr hm_lt.le)
        have hfl_lt : Real.log (n : ℝ) < (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hfl_ge3 : (3 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
          have : 3 ≤ ⌊Real.log (n : ℝ)⌋₊ :=
            Nat.le_floor ((by norm_num : (3 : ℝ) ≤ 4).trans ((le_max_left _ _).trans hlog_ge))
          exact_mod_cast this
        have hd_lt : ((T_n m ω).depth v : ℝ) < ((2 * ⌊Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; dsimp only [ε_typ] at hd_hi; linarith
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hd_lt)
      dsimp only [f_n]
      rw [truncatedWeight_of_le f_inf hd_le_L]
      exact hA _ hd_ge_A
    have hZ_lb : 3 * (998 / 1000) * ((m : ℝ) + 1) ≤ (T_n m ω).totalWeight f_n := by
      have h1 : 3 * (S_m.card : ℝ) ≤ (T_n m ω).totalWeight f_n := by
        rw [RecursiveTree.totalWeight_def]
        calc 3 * (S_m.card : ℝ)
            = ∑ _v ∈ S_m, (3 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ = ∑ v ∈ S_m, f_n ((T_n m ω).depth v) :=
                Finset.sum_congr rfl fun v hv ↦ (hfn3 v hv).symm
          _ ≤ ∑ v : Fin (m + 1), f_n ((T_n m ω).depth v) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_m)
                  fun v _ _ ↦ (hf.truncatedWeight n).pos _ |>.le
      have hm1000 : (1000 : ℝ) ≤ m := by exact_mod_cast hm_cut_1000.trans hm_lo
      have hcard' : (1 - ε_typ) * (m : ℝ) ≤ (S_m.card : ℝ) := hcard
      dsimp only [ε_typ] at hcard'
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc 1 / (T_n m ω).totalWeight f_n
        ≤ 1 / (3 * (998 / 1000) * ((m : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) hZ_lb
      _ = (1000 / 2994) * (1 / ((m : ℝ) + 1)) := by field_simp [hm1_pos.ne']; ring
      _ ≤ (1 / 3 + 1 / 1000) * (1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  by_cases hmc_le_n : m_cut ≤ n
  · rw [invWeightSum_def, ← Finset.sum_Ico_consecutive _ hm_cut_n0 hmc_le_n]
    have hpref : ∑ k ∈ Finset.Ico n₀ m_cut, 1 / (T_n k ω).totalWeight f_n ≤ (m_cut : ℝ) := by
      calc ∑ k ∈ Finset.Ico n₀ m_cut, 1 / (T_n k ω).totalWeight f_n
          ≤ ∑ _k ∈ Finset.Ico n₀ m_cut, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ div_le_one_of_le₀ (hZ_ge1 k) (by linarith [hZ_ge1 k])
        _ = ((m_cut - n₀ : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        _ ≤ (m_cut : ℝ) := Nat.cast_le.mpr (Nat.sub_le m_cut n₀)
    have hsuf : ∑ k ∈ Finset.Ico m_cut n, 1 / (T_n k ω).totalWeight f_n ≤
        (1 / 3 + 1 / 1000) * Real.log (n : ℝ) := by
      have hm1 : 1 ≤ m_cut := by omega
      calc ∑ k ∈ Finset.Ico m_cut n, 1 / (T_n k ω).totalWeight f_n
          ≤ ∑ k ∈ Finset.Ico m_cut n, (1 / 3 + 1 / 1000) * (1 / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum fun k hk ↦
              htail_Z k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
        _ = (1 / 3 + 1 / 1000) * ∑ k ∈ Finset.Ico m_cut n, (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 3 + 1 / 1000) * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hm1 le_rfl)
                fun _ _ _ ↦ by positivity)
              (by norm_num)
        _ ≤ (1 / 3 + 1 / 1000) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_inv_succ_Ico_one_le_log n) (by norm_num)
    have hpref_small : (m_cut : ℝ) ≤ (1 / 2000) * Real.log (n : ℝ) := by
      have hr := (div_lt_iff₀ hlog_pos).mp hrat_lt
      have hn0_nn : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
      linarith
    linarith
  · push Not at hmc_le_n
    rw [invWeightSum_def]
    calc ∑ k ∈ Finset.Ico n₀ n, 1 / (T_n k ω).totalWeight f_n
        ≤ ∑ _k ∈ Finset.Ico n₀ n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ div_le_one_of_le₀ (hZ_ge1 k) (by linarith [hZ_ge1 k])
      _ = ((n - n₀ : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ (m_cut : ℝ) := Nat.cast_le.mpr ((Nat.sub_le n n₀).trans hmc_le_n.le)
      _ ≤ (1 / 2000) * Real.log (n : ℝ) := by
          have hr := (div_lt_iff₀ hlog_pos).mp hrat_lt
          have hn0_nn : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
          linarith
      _ ≤ (1 / 3 + 3 / 2000) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hlog_pos.le

/-- **Lemma 4.3 (label `lemme hauteur au plus cinq demi`)** for any sequence of depth-weighted
tree processes `(T_seq n)` having weight `truncatedWeight f_inf n` on `(Ω_seq n, P_seq n)`:
$$\mathbb{P}\!\left(d(\mathcal{T}_n(f_n)) \ge \frac{5}{2} \log n\right) \longrightarrow 0
  \quad (n \to \infty).$$ -/
theorem lemma_depth_le_five_halves {A : ℕ} {f_inf : ℕ → ℝ}
    (hf : IsOneOrThreeWeight f_inf) (hA : ∀ k ≥ A, f_inf k = 3)
    {Ω_seq : ℕ → Type*} [∀ n, MeasurableSpace (Ω_seq n)]
    {P_seq : (n : ℕ) → Measure (Ω_seq n)} [∀ n, IsProbabilityMeasure (P_seq n)]
    {T_seq : (n : ℕ) → (k : ℕ) → Ω_seq n → RecursiveTree k}
    (hT_seq : ∀ n, IsDepthWeightedTreeProcess (truncatedWeight f_inf n) (P_seq n) (T_seq n)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (P_seq n)
        {ω : Ω_seq n | (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((T_seq n n ω).treeDepth : ℝ)})
      Filter.atTop (nhds 0) := by
  classical
  let f_n : ℕ → ℕ → ℝ := fun n ↦ truncatedWeight f_inf n
  let T_c : (n : ℕ) → (k : ℕ) → CanonicalTreeSample → RecursiveTree k :=
    fun n ↦ coupledTreeSecond f_inf (f_n n)
  have hT_c : ∀ n, IsDepthWeightedTreeProcess (f_n n) canonicalTreeMeasure (T_c n) :=
    fun n ↦ coupledTreeSecond_isDepthWeightedTreeProcess hf.pos (hf.truncatedWeight n).pos
  let E_depth : ℕ → Set CanonicalTreeSample :=
    fun n ↦ {ω | (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((T_c n n ω).treeDepth : ℝ)}
  let E_good : ℕ → Set CanonicalTreeSample :=
    fun n ↦ {ω | invWeightSum (f_n n) (1 / 3) (T_c n) n ω ≤ (1 / 3 + 3 / 2000) * Real.log (n : ℝ)}
  let E_bad : ℕ → Set CanonicalTreeSample := fun n ↦ (E_good n)ᶜ
  have hEd_meas : ∀ n, MeasurableSet (E_depth n) := fun n ↦
    measurableSet_le measurable_const
      ((measurable_of_countable fun t : RecursiveTree n ↦ (t.treeDepth : ℝ)).comp
        ((hT_c n).measurable_tree n))
  have hEg_meas : ∀ n, MeasurableSet (E_good n) := fun n ↦
    measurableSet_le
      (((hT_c n).measurable_invWeightSum_filtration (1 / 3) n).mono
        ((treeFiltration (T_c n)).le n) le_rfl)
      measurable_const
  have ht_bad : Filter.Tendsto (fun n ↦ canonicalTreeMeasure.real (E_bad n))
      Filter.atTop (nhds 0) := by
    have hae_zero : ∀ᵐ ω ∂canonicalTreeMeasure,
        Filter.Tendsto (fun n : ℕ ↦ (E_bad n).indicator (fun _ ↦ (1 : ℝ)) ω)
          Filter.atTop (nhds 0) := by
      filter_upwards [ae_invWeightSum_truncated_eventually_le hf hA] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn_good
      have hnot : ω ∉ E_bad n := not_not.mpr hn_good
      simp [Set.indicator_of_notMem hnot]
    have hm_ind : ∀ n, AEStronglyMeasurable
        ((E_bad n).indicator (fun _ : CanonicalTreeSample ↦ (1 : ℝ))) canonicalTreeMeasure :=
      fun n ↦ (stronglyMeasurable_const.indicator (hEg_meas n).compl).aestronglyMeasurable
    have hbd_ind : ∀ n, ∀ᵐ ω ∂canonicalTreeMeasure,
        ‖(E_bad n).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
      fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ E_bad n <;> simp [h]
    have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hm_ind (integrable_const 1) hbd_ind hae_zero
    rw [integral_zero] at hint_lim
    refine hint_lim.congr fun n ↦ ?_
    rw [integral_indicator_const _ (hEg_meas n).compl, smul_eq_mul, mul_one]
  let n₀ := baseStep (1 / 3)
  let C_const : ℝ := Real.exp (Real.log 3 + 3 / 2) *
    (((n₀ : ℝ) + 1) * Real.exp ((3 / 2 : ℝ) * (n₀ : ℝ)))
  have ht_good : Filter.Tendsto (fun n ↦ canonicalTreeMeasure.real (E_depth n ∩ E_good n))
      Filter.atTop (nhds 0) := by
    have ht_pow : Filter.Tendsto (fun n : ℕ ↦ C_const * (n : ℝ) ^ (-(1 / 100 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
        tendsto_natCast_atTop_atTop).const_mul C_const
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ht_pow
    filter_upwards [Filter.eventually_ge_atTop (max n₀ 3)] with n hn_max
    have hn_n0 : n₀ ≤ n := (le_max_left _ _).trans hn_max
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn_max
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let k_n : ℕ := ⌊(5 / 2 : ℝ) * Real.log (n : ℝ)⌋₊
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hSn_ub : logWeightSum (f_n n) k_n ≤
        2 * Real.log 3 * Real.log (n : ℝ) + Real.log 3 := by
      rw [logWeightSum_def]
      let L := 2 * ⌊Real.log (n : ℝ)⌋₊
      have hterm_le : ∀ j : ℕ, Real.log (f_n n j) ≤ if j ≤ L then Real.log 3 else 0 := fun j ↦ by
        split_ifs with hj
        · exact Real.log_le_log ((hf.truncatedWeight n).pos j) ((hf.truncatedWeight n).le_three j)
        · dsimp only [f_n]
          rw [truncatedWeight_of_gt f_inf (lt_of_not_ge hj), Real.log_one]
      calc ∑ j ∈ Finset.range k_n, Real.log (f_n n j)
          ≤ ∑ j ∈ Finset.range k_n, (if j ≤ L then Real.log 3 else 0) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = ∑ j ∈ (Finset.range k_n).filter (fun j : ℕ ↦ j ≤ L), Real.log 3 := by
            rw [Finset.sum_filter]
        _ ≤ ∑ _j ∈ Finset.range (L + 1), Real.log 3 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
              (fun _ _ _ ↦ Real.log_nonneg (by norm_num))
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
        _ = ((L : ℝ) + 1) * Real.log 3 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ (2 * Real.log (n : ℝ) + 1) * Real.log 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
            have hfl : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le hlog_pos.le
            dsimp only [L]; push_cast; linarith
        _ = 2 * Real.log 3 * Real.log (n : ℝ) + Real.log 3 := by ring
    have hexp_coef : Real.exp (logWeightSum (f_n n) k_n - (3 / 2 : ℝ) * (k_n : ℝ) +
          Real.exp (3 / 2) * ((1 / 3 + 3 / 2000) * Real.log (n : ℝ))) ≤
        Real.exp (Real.log 3 + 3 / 2) * (n : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have hk_gt : (5 / 2 : ℝ) * Real.log (n : ℝ) - 1 ≤ (k_n : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hexp32_ub : Real.exp (3 / 2) ≤ 5 := by linarith [exp_three_halves_le_bound]
      have hc_neg := counterexample_exponent_neg
      have hlin_coef : 2 * Real.log 3 - 15 / 4 + Real.exp (3 / 2) * (1 / 3 + 3 / 2000) ≤
          -(1 / 100) := by linarith
      have hm_log := mul_le_mul_of_nonneg_right hlin_coef hlog_pos.le
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd_mul : Real.exp (3 / 2) * ((1 / 3 + 3 / 2000) * Real.log (n : ℝ)) =
          (Real.exp (3 / 2) * (1 / 3 + 3 / 2000)) * Real.log (n : ℝ) := by ring
      linarith
    have hpt_ind : ∀ ω : CanonicalTreeSample,
        (E_depth n ∩ E_good n).indicator (fun _ ↦ (1 : ℝ)) ω ≤
          (Real.exp (Real.log 3 + 3 / 2) * (n : ℝ) ^ (-(1 / 100 : ℝ))) *
            (profileMartingale (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re := fun ω ↦ by
      have hM_nn : 0 ≤ (profileMartingale (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re :=
        (profileMartingale_real_pos (hf.truncatedWeight n).pos (1 / 3) (T_c n) n ω (3 / 2)).le
      by_cases hmem : ω ∈ E_depth n ∩ E_good n
      · rw [Set.indicator_of_mem hmem]
        have hd_ge : k_n ≤ (T_c n n ω).treeDepth :=
          Nat.floor_le_of_le hmem.1
        have hL_ge1 : (1 : ℝ) ≤ ((T_c n n ω).levelCount k_n : ℝ) := by
          exact_mod_cast ((T_c n n ω).one_le_levelCount_iff_le_treeDepth k_n).mpr hd_ge
        have hkn_le_n : k_n < n + 1 := Nat.lt_succ_of_le (hd_ge.trans (T_c n n ω).treeDepth_le)
        have hLap_lb : ((T_c n n ω).levelCount k_n : ℝ) *
            Real.exp ((3 / 2 : ℝ) * (k_n : ℝ) - logWeightSum (f_n n) k_n) ≤
            ((T_c n n ω).profileLaplace (f_n n) ((3 / 2 : ℝ) : ℂ)).re := by
          rw [RecursiveTree.profileLaplace_ofReal_re_eq_sum_levelCount]
          exact Finset.single_le_sum
            (f := fun k : ℕ ↦ ((T_c n n ω).levelCount k : ℝ) *
              Real.exp ((3 / 2 : ℝ) * (k : ℝ) - logWeightSum (f_n n) k))
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr hkn_le_n)
        have hLap_ub : ((T_c n n ω).profileLaplace (f_n n) ((3 / 2 : ℝ) : ℂ)).re ≤
            Real.exp (Real.exp (3 / 2) * ((1 / 3 + 3 / 2000) * Real.log (n : ℝ))) *
              (profileMartingale (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re := by
          have hfac : ((T_c n n ω).profileLaplace (f_n n) ((3 / 2 : ℝ) : ℂ)).re =
              (normProd (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re *
                (profileMartingale (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re := by
            rw [profileMartingale_ofReal_re,
              mul_div_cancel₀ _
                (normProd_real_pos (hf.truncatedWeight n).pos (1 / 3) (T_c n) n ω (3 / 2)).ne']
          rw [hfac]
          refine mul_le_mul ?_ le_rfl hM_nn (Real.exp_pos _).le
          exact (normProd_re_le_exp_invWeightSum (hf.truncatedWeight n).pos (1 / 3)
            (T_c n) n ω (3 / 2)).trans (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hmem.2 (Real.exp_pos _).le))
        have h1_le := (mul_le_mul_of_nonneg_right hL_ge1 (Real.exp_pos _).le).trans
          (hLap_lb.trans hLap_ub)
        rw [one_mul] at h1_le
        have hm := mul_le_mul_of_nonneg_left h1_le
          (Real.exp_pos (logWeightSum (f_n n) k_n - (3 / 2 : ℝ) * (k_n : ℝ))).le
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hm
        have hzero : (logWeightSum (f_n n) k_n - (3 / 2 : ℝ) * (k_n : ℝ)) +
            ((3 / 2 : ℝ) * (k_n : ℝ) - logWeightSum (f_n n) k_n) = 0 := by ring
        rw [hzero, Real.exp_zero] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right hexp_coef hM_nn)
      · rw [Set.indicator_of_notMem hmem]
        positivity
    have hz : ((3 / 2 : ℝ) : ℂ) ∈ halfPlaneEPrime :=
      mem_halfPlaneEPrime.mpr (by simpa using (by norm_num : (3 / 2 : ℝ) < 2))
    have hint_M : Integrable
        (fun ω ↦ (profileMartingale (f_n n) (1 / 3) (T_c n) n ω ((3 / 2 : ℝ) : ℂ)).re)
        canonicalTreeMeasure :=
      Complex.reCLM.integrable_comp
        ((hT_c n).integrable_profileMartingale (hf.truncatedWeight n).isBoundedWeight n hz)
    have hint_ind : Integrable ((E_depth n ∩ E_good n).indicator (fun _ ↦ (1 : ℝ)))
        canonicalTreeMeasure :=
      (integrable_const (1 : ℝ)).indicator ((hEd_meas n).inter (hEg_meas n))
    have hint_ineq := integral_mono hint_ind (hint_M.const_mul _) hpt_ind
    rw [integral_indicator_const _ ((hEd_meas n).inter (hEg_meas n)), smul_eq_mul, mul_one,
      integral_const_mul] at hint_ineq
    have hEM := integral_profileMartingale_re_le_const (x := (3 / 2 : ℝ))
      (hf.truncatedWeight n).one_le (hf.truncatedWeight n).isBoundedWeight (hT_c n) hn_n0
      (by norm_num) (by norm_num)
    calc canonicalTreeMeasure.real (E_depth n ∩ E_good n)
        ≤ (Real.exp (Real.log 3 + 3 / 2) * (n : ℝ) ^ (-(1 / 100 : ℝ))) *
            (((n₀ : ℝ) + 1) * Real.exp ((3 / 2 : ℝ) * (n₀ : ℝ))) :=
          hint_ineq.trans (mul_le_mul_of_nonneg_left hEM (by positivity))
      _ = C_const * (n : ℝ) ^ (-(1 / 100 : ℝ)) := by dsimp only [C_const]; ring
  have ht_real_c : Filter.Tendsto (fun n ↦ canonicalTreeMeasure.real (E_depth n))
      Filter.atTop (nhds 0) := by
    have hsum0 := ht_good.add ht_bad
    rw [add_zero] at hsum0
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0
    have hsub : E_depth n ⊆ (E_depth n ∩ E_good n) ∪ E_bad n := fun ω hω ↦ by
      by_cases hg : ω ∈ E_good n
      · exact Or.inl ⟨hω, hg⟩
      · exact Or.inr hg
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (E_depth n ∩ E_good n) (E_bad n))
  have ht_enn_c : Filter.Tendsto (fun n ↦ canonicalTreeMeasure (E_depth n))
      Filter.atTop (nhds 0) := by
    have heq : (fun n ↦ canonicalTreeMeasure (E_depth n)) =
        fun n ↦ ENNReal.ofReal (canonicalTreeMeasure.real (E_depth n)) :=
      funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]
    have hc := (ENNReal.continuous_ofReal.tendsto 0).comp ht_real_c
    rwa [ENNReal.ofReal_zero] at hc
  refine ht_enn_c.congr fun n ↦ ?_
  let S_tree : Set (RecursiveTree n) :=
    {t | (5 / 2 : ℝ) * Real.log (n : ℝ) ≤ (t.treeDepth : ℝ)}
  have hmap_eq := (hT_c n).map_eq_of_eqOn (hT_seq n) (n := n) fun _ _ ↦ rfl
  have hm1 := Measure.map_apply (μ := canonicalTreeMeasure)
    ((hT_c n).measurable_tree n) (s := S_tree) trivial
  have hm2 := Measure.map_apply (μ := P_seq n)
    ((hT_seq n).measurable_tree n) (s := S_tree) trivial
  exact hm1.symm.trans ((congrArg (fun μ ↦ μ S_tree) hmap_eq).trans hm2)

/-- Specialization of **Lemma 4.3 (label `lemme hauteur au plus cinq demi`)** to the canonical
realization `canonicalTree (truncatedWeight f_inf n)`. -/
theorem lemma_depth_le_five_halves_canonical {A : ℕ} {f_inf : ℕ → ℝ}
    (hf : IsOneOrThreeWeight f_inf) (hA : ∀ k ≥ A, f_inf k = 3) :
    Filter.Tendsto
      (fun n : ℕ ↦ canonicalTreeMeasure
        {ω : CanonicalTreeSample |
          (5 / 2 : ℝ) * Real.log (n : ℝ) ≤
            ((canonicalTree (truncatedWeight f_inf n) n ω).treeDepth : ℝ)})
      Filter.atTop (nhds 0) :=
  lemma_depth_le_five_halves hf hA
    (fun n ↦ canonicalTree_isDepthWeightedTreeProcess (hf.truncatedWeight n).pos)

/-! ### Proposition 1.4 (label `lemme contre-exemple`): inductive `{1, 3}` construction -/

section CounterexampleConstruction

private structure StageState where
  B : ℕ
  nOdd : ℕ
  nEven : ℕ
  w : ℕ → ℝ
  hw : IsOneOrThreeWeight w

private lemma exists_odd_step {w : ℕ → ℝ} (hw : IsOneOrThreeWeight w) (B j : ℕ) :
    let g_odd : ℕ → ℝ := fun k ↦ if k < B then w k else 1
    ∃ n_odd : ℕ, max B 2 < n_odd ∧
      canonicalTreeMeasure {ω : CanonicalTreeSample |
        ((canonicalTree g_odd n_odd ω).treeDepth : ℝ) / Real.log (n_odd : ℝ) <
          Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1)} ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  intro g_odd
  have hg_13 : IsOneOrThreeWeight g_odd := isOneOrThreeWeight_iff.mpr fun k ↦ by
    dsimp only [g_odd]
    by_cases hk : k < B
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact isOneOrThreeWeight_iff.mp hw k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact Or.inl rfl
  have hg_erg : HasErgodicLogWeight g_odd 0 := by
    have hconst : ∀ k ≥ B, logWeightSum g_odd k = logWeightSum g_odd B := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ, logWeightSum_succ, ih (Nat.le_add_right B d),
          show g_odd (B + d) = 1 by
            dsimp only [g_odd]
            exact ite_eq_right_iff.mpr fun h ↦ by omega,
          Real.log_one, add_zero]
    rw [hasErgodicLogWeight_iff]
    have ht : Filter.Tendsto (fun n : ℕ ↦ logWeightSum g_odd B / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop B] with n hn
    rw [hconst n hn]
  have hT := canonicalTree_isDepthWeightedTreeProcess hg_13.pos
  have hae := hT.ae_tendsto_treeDepth_div_log hg_13.isBoundedWeight hg_erg
  let E_bad : ℕ → Set CanonicalTreeSample := fun n ↦
    {ω | ((canonicalTree g_odd n ω).treeDepth : ℝ) / Real.log (n : ℝ) <
      Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1)}
  have hm_bad : ∀ n, MeasurableSet (E_bad n) := fun n ↦
    measurableSet_lt
      (((measurable_of_countable fun t : RecursiveTree n ↦
        (t.treeDepth : ℝ) / Real.log (n : ℝ)).comp (hT.measurable_tree n)))
      measurable_const
  have hae_ind : ∀ᵐ ω ∂canonicalTreeMeasure,
      Filter.Tendsto (fun n : ℕ ↦ (E_bad n).indicator (fun _ ↦ (1 : ℝ)) ω)
        Filter.atTop (nhds 0) := by
    filter_upwards [hae] with ω hlim
    have hlt_e : Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1) < Real.exp 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
      linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hlim).1 _ hlt_e] with n hn_gt
    have hnot : ω ∉ E_bad n := not_lt.mpr hn_gt.le
    simp [Set.indicator_of_notMem hnot]
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (stronglyMeasurable_const.indicator (hm_bad n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ E_bad n <;> simp [h])
    hae_ind
  rw [integral_zero] at hint
  have hint_real : Filter.Tendsto (fun n ↦ canonicalTreeMeasure.real (E_bad n))
      Filter.atTop (nhds 0) :=
    hint.congr fun n ↦ by rw [integral_indicator_const _ (hm_bad n), smul_eq_mul, mul_one]
  have ht_enn : Filter.Tendsto (fun n ↦ canonicalTreeMeasure (E_bad n))
      Filter.atTop (nhds 0) := by
    have heq : (fun n ↦ canonicalTreeMeasure (E_bad n)) =
        fun n ↦ ENNReal.ofReal (canonicalTreeMeasure.real (E_bad n)) :=
      funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]
    have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hint_real
    rwa [ENNReal.ofReal_zero] at hc
  have hpow_pos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (j + 1) := ENNReal.pow_pos (by norm_num) _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_gt_atTop (max B 2)).and ((tendsto_order.mp ht_enn).2 _ hpow_pos))
  exact ⟨N, (hN N le_rfl).1, (hN N le_rfl).2.le⟩

private lemma exists_even_step {g_odd : ℕ → ℝ} (hg : IsOneOrThreeWeight g_odd) (n_odd j : ℕ) :
    let f_inf : ℕ → ℝ := fun k ↦ if k < n_odd then g_odd k else 3
    ∃ n_even : ℕ, n_odd < n_even ∧ n_odd ≤ 2 * ⌊Real.log (n_even : ℝ)⌋₊ ∧
      canonicalTreeMeasure {ω : CanonicalTreeSample |
        (5 / 2 : ℝ) <
          ((canonicalTree (truncatedWeight f_inf n_even) n_even ω).treeDepth : ℝ) /
            Real.log (n_even : ℝ)} ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  intro f_inf
  have hf_13 : IsOneOrThreeWeight f_inf := isOneOrThreeWeight_iff.mpr fun k ↦ by
    dsimp only [f_inf]
    by_cases hk : k < n_odd
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact isOneOrThreeWeight_iff.mp hg k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact Or.inr rfl
  have hf_A : ∀ k ≥ n_odd, f_inf k = 3 := fun k hk ↦ by
    dsimp only [f_inf]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)
  have ht := lemma_depth_le_five_halves_canonical hf_13 hf_A
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_pos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (j + 1) := ENNReal.pow_pos (by norm_num) _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_gt_atTop (max n_odd 2)).and
      ((ht_log.eventually_ge_atTop (n_odd : ℝ)).and
        ((tendsto_order.mp ht).2 _ hpow_pos)))
  obtain ⟨hgt, hlog_ge, hprob⟩ := hN N le_rfl
  have hn_odd_lt : n_odd < N := (le_max_left _ _).trans_lt hgt
  have hN2 : 2 < N := (le_max_right _ _).trans_lt hgt
  have hfl : n_odd ≤ 2 * ⌊Real.log (N : ℝ)⌋₊ := by
    have : n_odd ≤ ⌊Real.log (N : ℝ)⌋₊ := Nat.le_floor hlog_ge
    omega
  refine ⟨N, hn_odd_lt, hfl, ?_⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsub : {ω : CanonicalTreeSample |
      (5 / 2 : ℝ) <
        ((canonicalTree (truncatedWeight f_inf N) N ω).treeDepth : ℝ) / Real.log (N : ℝ)} ⊆
      {ω : CanonicalTreeSample |
        (5 / 2 : ℝ) * Real.log (N : ℝ) ≤
          ((canonicalTree (truncatedWeight f_inf N) N ω).treeDepth : ℝ)} :=
    fun ω hω ↦ ((lt_div_iff₀ hlog_pos).mp hω).le
  exact (measure_mono hsub).trans hprob.le

private noncomputable def nextStage (s : StageState) (j : ℕ) : StageState := by
  classical
  let g_odd : ℕ → ℝ := fun k ↦ if k < s.B then s.w k else 1
  have hg_13 : IsOneOrThreeWeight g_odd := isOneOrThreeWeight_iff.mpr fun k ↦ by
    dsimp only [g_odd]
    by_cases hk : k < s.B
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact isOneOrThreeWeight_iff.mp s.hw k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact Or.inl rfl
  let h_odd := exists_odd_step s.hw s.B j
  let n_odd := Classical.choose h_odd
  let f_inf : ℕ → ℝ := fun k ↦ if k < n_odd then g_odd k else 3
  have hf_13 : IsOneOrThreeWeight f_inf := isOneOrThreeWeight_iff.mpr fun k ↦ by
    dsimp only [f_inf]
    by_cases hk : k < n_odd
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact isOneOrThreeWeight_iff.mp hg_13 k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact Or.inr rfl
  let h_even := exists_even_step hg_13 n_odd j
  let n_even := Classical.choose h_even
  exact {
    B := n_even
    nOdd := n_odd
    nEven := n_even
    w := truncatedWeight f_inf n_even
    hw := hf_13.truncatedWeight n_even
  }

private noncomputable def stageSeq : ℕ → StageState
  | 0 => ⟨0, 0, 0, fun _ ↦ 1, isOneOrThreeWeight_iff.mpr fun _ ↦ Or.inl rfl⟩
  | j + 1 => nextStage (stageSeq j) j

private lemma stageSeq_step_props (j : ℕ) :
    let s := stageSeq j
    let s' := stageSeq (j + 1)
    let g_odd : ℕ → ℝ := fun k ↦ if k < s.B then s.w k else 1
    let f_inf : ℕ → ℝ := fun k ↦ if k < s'.nOdd then g_odd k else 3
    max s.B 2 < s'.nOdd ∧
      s'.nOdd < s'.nEven ∧
      s'.B = s'.nEven ∧
      s'.nOdd ≤ 2 * ⌊Real.log (s'.nEven : ℝ)⌋₊ ∧
      s'.w = truncatedWeight f_inf s'.nEven ∧
      (∀ k < s'.nOdd, s'.w k = g_odd k) ∧
      (∀ k < s.B, s'.w k = s.w k) ∧
      canonicalTreeMeasure {ω : CanonicalTreeSample |
        ((canonicalTree g_odd s'.nOdd ω).treeDepth : ℝ) / Real.log (s'.nOdd : ℝ) <
          Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1)} ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) ∧
      canonicalTreeMeasure {ω : CanonicalTreeSample |
        (5 / 2 : ℝ) <
          ((canonicalTree s'.w s'.nEven ω).treeDepth : ℝ) / Real.log (s'.nEven : ℝ)} ≤
        (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  classical
  dsimp only [stageSeq, nextStage]
  let s := stageSeq j
  let g_odd : ℕ → ℝ := fun k ↦ if k < s.B then s.w k else 1
  have hg_13 : IsOneOrThreeWeight g_odd := isOneOrThreeWeight_iff.mpr fun k ↦ by
    dsimp only [g_odd]
    by_cases hk : k < s.B
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact isOneOrThreeWeight_iff.mp s.hw k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact Or.inl rfl
  have h1 := Classical.choose_spec (exists_odd_step s.hw s.B j)
  set n_odd := Classical.choose (exists_odd_step s.hw s.B j)
  have h2 := Classical.choose_spec (exists_even_step hg_13 n_odd j)
  set n_even := Classical.choose (exists_even_step hg_13 n_odd j)
  let f_inf : ℕ → ℝ := fun k ↦ if k < n_odd then g_odd k else 3
  have hw_odd : ∀ k < n_odd, truncatedWeight f_inf n_even k = g_odd k := fun k hk ↦ by
    have hk_fl : k ≤ 2 * ⌊Real.log (n_even : ℝ)⌋₊ := hk.le.trans h2.2.1
    rw [truncatedWeight_of_le f_inf hk_fl]
    dsimp only [f_inf]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
  have hw_B : ∀ k < s.B, truncatedWeight f_inf n_even k = s.w k := fun k hk ↦ by
    have hk_odd : k < n_odd := hk.trans ((le_max_left s.B 2).trans_lt h1.1)
    rw [hw_odd k hk_odd]
    dsimp only [g_odd]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
  exact ⟨h1.1, h2.1, rfl, h2.2.1, rfl, hw_odd, hw_B, h1.2, h2.2.2⟩

private lemma stageSeq_B_strictMono : StrictMono (fun j ↦ (stageSeq j).B) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    obtain ⟨h1, h2, h3, _⟩ := stageSeq_step_props j
    rw [h3]
    exact ((le_max_left _ 2).trans_lt h1).trans h2

private lemma stageSeq_w_eq_of_le {i m : ℕ} (him : i ≤ m) {k : ℕ} (hk : k < (stageSeq i).B) :
    (stageSeq m).w k = (stageSeq i).w k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him
  clear him
  induction d with
  | zero => rfl
  | succ d ih =>
    have hk_id : k < (stageSeq (i + d)).B :=
      hk.trans_le (stageSeq_B_strictMono.monotone (Nat.le_add_right i d))
    obtain ⟨_, _, _, _, _, _, hw_B, _, _⟩ := stageSeq_step_props (i + d)
    rw [Nat.add_succ, hw_B k hk_id, ih]

/-- Explicit `{1, 3}`-valued weight sequence constructed in the proof of Proposition 1.4
(`depth_weighted_trees.tex`, lines 1072–1074) by alternating long constant-`1` blocks with
truncated `f_n`-blocks. -/
noncomputable def counterexampleWeight (k : ℕ) : ℝ :=
  (stageSeq (k + 1)).w k

/-- `counterexampleWeight` takes values exclusively in `{1, 3}`. -/
theorem counterexampleWeight_mem_one_or_three : IsOneOrThreeWeight counterexampleWeight :=
  isOneOrThreeWeight_iff.mpr fun k ↦ isOneOrThreeWeight_iff.mp (stageSeq (k + 1)).hw k

private lemma counterexampleWeight_eq_stageSeq {j k : ℕ} (hk : k < (stageSeq j).B) :
    counterexampleWeight k = (stageSeq j).w k := by
  have hk1 : k < (stageSeq (k + 1)).B :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (stageSeq_B_strictMono.id_le (k + 1))
  rcases le_total j (k + 1) with hle | hle
  · exact (stageSeq_w_eq_of_le hle hk : counterexampleWeight k = _)
  · exact (stageSeq_w_eq_of_le hle hk1).symm

private lemma ae_eventually_treeDepth_div_log_le {f : ℕ → ℝ} (hf : IsOneOrThreeWeight f)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T) :
    ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ) ≤ 25 := by
  filter_upwards [hT.ae_tendsto_profileMartingale_real hf.isBoundedWeight
    (by norm_num : (3 / 2 : ℝ) < 2)] with ω ⟨L, hL_nn, hM_lim⟩
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_rem : Filter.Tendsto
      (fun n : ℕ ↦ (Real.exp (3 / 2) + Real.log (L + 1)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_log
  filter_upwards [Filter.eventually_ge_atTop (max (baseStep (1 / 3)) 3),
    (tendsto_order.mp hM_lim).2 (L + 1) (by linarith),
    (tendsto_order.mp ht_rem).2 1 zero_lt_one] with n hn hM_lt hrem_lt
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let d_n := (T n ω).treeDepth
  have hlog3_le := log_three_le_bound
  have hS_ub : logWeightSum f d_n ≤ (1105 / 1000) * (d_n : ℝ) := by
    rw [logWeightSum_def]
    calc ∑ j ∈ Finset.range d_n, Real.log (f j)
        ≤ ∑ _j ∈ Finset.range d_n, Real.log 3 :=
          Finset.sum_le_sum fun j _ ↦ Real.log_le_log (hf.pos j) (hf.le_three j)
      _ = (d_n : ℝ) * Real.log 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (1105 / 1000) * (d_n : ℝ) := by
          have hd_nn : (0 : ℝ) ≤ d_n := Nat.cast_nonneg d_n
          have hm := mul_le_mul_of_nonneg_left hlog3_le hd_nn
          linarith
  have hLap_lb : Real.exp ((3 / 10 : ℝ) * (d_n : ℝ)) ≤
      ((T n ω).profileLaplace f ((3 / 2 : ℝ) : ℂ)).re := by
    have h1 : Real.exp ((3 / 10 : ℝ) * (d_n : ℝ)) ≤
        Real.exp ((3 / 2 : ℝ) * (d_n : ℝ) - logWeightSum f d_n) := by
      refine Real.exp_le_exp.mpr ?_
      have hd_nn : (0 : ℝ) ≤ d_n := Nat.cast_nonneg d_n
      linarith
    exact h1.trans ((T n ω).exp_treeDepth_le_profileLaplace_ofReal_re f (3 / 2))
  have hh_ub : invWeightSum f (1 / 3) T n ω ≤ 1 + Real.log (n : ℝ) := by
    rw [invWeightSum_def]
    have hZ_lb : ∀ k : ℕ, (k : ℝ) + 1 ≤ (T k ω).totalWeight f := fun k ↦ by
      rw [RecursiveTree.totalWeight_def]
      calc ((k : ℝ) + 1) = ∑ _v : Fin (k + 1), (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; rfl
        _ ≤ ∑ v : Fin (k + 1), f ((T k ω).depth v) :=
            Finset.sum_le_sum fun v _ ↦ hf.one_le _
    calc ∑ k ∈ Finset.Ico (baseStep (1 / 3)) n, 1 / (T k ω).totalWeight f
        ≤ ∑ k ∈ Finset.Ico (baseStep (1 / 3)) n, (1 : ℝ) / ((k : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (by positivity) (hZ_lb k)
      _ ≤ ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) + 1) := by
          have hb1 : 1 ≤ baseStep (1 / 3) := by rw [baseStep_def]; omega
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hb1 le_rfl)
            fun _ _ _ ↦ by positivity
      _ ≤ Real.log (n : ℝ) := sum_inv_succ_Ico_one_le_log n
      _ ≤ 1 + Real.log (n : ℝ) := by linarith
  have hLap_ub : ((T n ω).profileLaplace f ((3 / 2 : ℝ) : ℂ)).re ≤
      Real.exp (Real.exp (3 / 2) * (1 + Real.log (n : ℝ))) * (L + 1) := by
    have hfac : ((T n ω).profileLaplace f ((3 / 2 : ℝ) : ℂ)).re =
        (normProd f (1 / 3) T n ω ((3 / 2 : ℝ) : ℂ)).re *
          (profileMartingale f (1 / 3) T n ω ((3 / 2 : ℝ) : ℂ)).re := by
      rw [profileMartingale_ofReal_re,
        mul_div_cancel₀ _ (normProd_real_pos hf.pos (1 / 3) T n ω (3 / 2)).ne']
    rw [hfac]
    exact mul_le_mul
      ((normProd_re_le_exp_invWeightSum hf.pos (1 / 3) T n ω (3 / 2)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_ub (Real.exp_pos _).le)))
      hM_lt.le
      (profileMartingale_real_pos hf.pos (1 / 3) T n ω (3 / 2)).le (Real.exp_pos _).le
  have hlog_ineq := Real.log_le_log (Real.exp_pos _) (hLap_lb.trans hLap_ub)
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at hlog_ineq
  have hexp32_ub : Real.exp (3 / 2) ≤ 5 := by linarith [exp_three_halves_le_bound]
  have hdiv : (d_n : ℝ) / Real.log (n : ℝ) ≤
      (10 / 3 : ℝ) * (Real.exp (3 / 2) +
        (Real.exp (3 / 2) + Real.log (L + 1)) / Real.log (n : ℝ)) := by
    rw [div_le_iff₀ hlog_pos]
    have hrew : (10 / 3 : ℝ) * (Real.exp (3 / 2) +
          (Real.exp (3 / 2) + Real.log (L + 1)) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        (10 / 3 : ℝ) * (Real.exp (3 / 2) * (1 + Real.log (n : ℝ)) + Real.log (L + 1)) := by
      field_simp [hlog_pos.ne']; ring
    rw [hrew]
    linarith
  linarith

/-- **Proposition 1.4 (label `lemme contre-exemple`)** for any depth-weighted recursive tree
process driven by `counterexampleWeight`: almost surely,
$$\liminf_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \le \frac{5}{2}
  \qquad\text{and}\qquad
  \limsup_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \ge e.$$ -/
theorem IsDepthWeightedTreeProcess.ae_liminf_limsup_counterexampleWeight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k}
    (hT : IsDepthWeightedTreeProcess counterexampleWeight P T) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
        Filter.atTop ≤ 5 / 2 ∧
      Real.exp 1 ≤ Filter.limsup (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
        Filter.atTop := by
  let Bad_odd : ℕ → Set Ω := fun j ↦
    {ω | ((T (stageSeq (j + 1)).nOdd ω).treeDepth : ℝ) /
      Real.log ((stageSeq (j + 1)).nOdd : ℝ) < Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1)}
  let Bad_even : ℕ → Set Ω := fun j ↦
    {ω | (5 / 2 : ℝ) < ((T (stageSeq (j + 1)).nEven ω).treeDepth : ℝ) /
      Real.log ((stageSeq (j + 1)).nEven : ℝ)}
  have hP_odd : ∀ j : ℕ, P (Bad_odd j) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := fun j ↦ by
    obtain ⟨_, h_lt, hB_eq, _, _, hw_odd, _, hprob_odd, _⟩ := stageSeq_step_props j
    let s := stageSeq j
    let s' := stageSeq (j + 1)
    let g_odd : ℕ → ℝ := fun k ↦ if k < s.B then s.w k else 1
    have hg_pos : ∀ k, 0 < g_odd k := fun k ↦ by
      dsimp only [g_odd]
      split_ifs <;> [exact s.hw.pos k; exact zero_lt_one]
    have hagree : ∀ k < s'.nOdd, counterexampleWeight k = g_odd k := fun k hk ↦ by
      have hk_B : k < s'.B := hB_eq ▸ (hk.trans h_lt)
      rw [counterexampleWeight_eq_stageSeq hk_B, hw_odd k hk]
    have hmap := hT.map_eq_of_eqOn (canonicalTree_isDepthWeightedTreeProcess hg_pos) hagree
    let S_bad : Set (RecursiveTree s'.nOdd) :=
      {t | (t.treeDepth : ℝ) / Real.log (s'.nOdd : ℝ) < Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1)}
    have hm1 := Measure.map_apply (μ := P) (hT.measurable_tree s'.nOdd) (s := S_bad) trivial
    have hm2 := Measure.map_apply (μ := canonicalTreeMeasure)
      ((canonicalTree_isDepthWeightedTreeProcess hg_pos).measurable_tree s'.nOdd)
      (s := S_bad) trivial
    have heq : P (Bad_odd j) = canonicalTreeMeasure (canonicalTree g_odd s'.nOdd ⁻¹' S_bad) :=
      hm1.symm.trans ((congrArg (fun μ ↦ μ S_bad) hmap).trans hm2)
    exact heq.trans_le hprob_odd
  have hP_even : ∀ j : ℕ, P (Bad_even j) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := fun j ↦ by
    obtain ⟨_, _, hB_eq, _, _, _, _, _, hprob_even⟩ := stageSeq_step_props j
    let s' := stageSeq (j + 1)
    have hagree : ∀ k < s'.nEven, counterexampleWeight k = s'.w k := fun k hk ↦
      counterexampleWeight_eq_stageSeq (hB_eq ▸ hk)
    have hmap := hT.map_eq_of_eqOn (canonicalTree_isDepthWeightedTreeProcess s'.hw.pos) hagree
    let S_bad : Set (RecursiveTree s'.nEven) :=
      {t | (5 / 2 : ℝ) < (t.treeDepth : ℝ) / Real.log (s'.nEven : ℝ)}
    have hm1 := Measure.map_apply (μ := P) (hT.measurable_tree s'.nEven) (s := S_bad) trivial
    have hm2 := Measure.map_apply (μ := canonicalTreeMeasure)
      ((canonicalTree_isDepthWeightedTreeProcess s'.hw.pos).measurable_tree s'.nEven)
      (s := S_bad) trivial
    have heq : P (Bad_even j) = canonicalTreeMeasure (canonicalTree s'.w s'.nEven ⁻¹' S_bad) :=
      hm1.symm.trans ((congrArg (fun μ ↦ μ S_bad) hmap).trans hm2)
    exact heq.trans_le hprob_even
  have hgeom : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) ≠ ⊤ := by
    have hle : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j :=
      tsum_le_tsum fun j ↦ by
        rw [pow_succ]
        exact mul_le_of_le_one_right bot_le (by norm_num)
    rw [ENNReal.tsum_geometric_two] at hle
    exact (hle.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hsum_odd : (∑' j : ℕ, P (Bad_odd j)) ≠ ⊤ :=
    ((tsum_le_tsum hP_odd).trans_lt (lt_top_iff_ne_top.mpr hgeom)).ne
  have hsum_even : (∑' j : ℕ, P (Bad_even j)) ≠ ⊤ :=
    ((tsum_le_tsum hP_even).trans_lt (lt_top_iff_ne_top.mpr hgeom)).ne
  filter_upwards [ae_eventually_notMem hsum_odd, ae_eventually_notMem hsum_even,
    ae_eventually_treeDepth_div_log_le counterexampleWeight_mem_one_or_three hT] with
    ω h_odd h_even h_bdd_ev
  let u : ℕ → ℝ := fun n ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
    dsimp only [u]
    rcases n with _ | n
    · simp
    · exact div_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, hu_nn⟩
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of_eventually_le h_bdd_ev
  refine ⟨?_, ?_⟩
  · refine Filter.liminf_le_of_frequently_le ?_ hbdd_below
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp h_even
    rw [Filter.frequently_atTop]
    intro N
    let j := max J₀ N
    have hj_ge : J₀ ≤ j := le_max_left J₀ N
    have hnot_bad : ω ∉ Bad_even j := hJ₀ j hj_ge
    have hnEven_ge : N ≤ (stageSeq (j + 1)).nEven := by
      obtain ⟨_, _, hB_eq, _⟩ := stageSeq_step_props j
      have h1 : j + 1 ≤ (stageSeq (j + 1)).B := stageSeq_B_strictMono.id_le (j + 1)
      have hN : N ≤ j := le_max_right J₀ N
      omega
    exact ⟨(stageSeq (j + 1)).nEven, hnEven_ge, not_lt.mp hnot_bad⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub_le : Real.exp 1 - ε ≤ Filter.limsup u Filter.atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ hbdd_above
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp h_odd
      obtain ⟨J₁, hJ₁⟩ := exists_nat_one_div_lt hε
      rw [Filter.frequently_atTop]
      intro N
      let j := max (max J₀ J₁) N
      have hj0 : J₀ ≤ j := (le_max_left J₀ J₁).trans (le_max_left _ N)
      have hj1 : J₁ ≤ j := (le_max_right J₀ J₁).trans (le_max_left _ N)
      have hnot_bad : ω ∉ Bad_odd j := hJ₀ j hj0
      have hge : Real.exp 1 - (1 / 2 : ℝ) ^ (j + 1) ≤ u (stageSeq (j + 1)).nOdd :=
        not_lt.mp hnot_bad
      have hpow_lt : (1 / 2 : ℝ) ^ (j + 1) < ε := by
        have h2_ge : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast (Nat.lt_pow_self (n := j + 1) one_lt_two).le
        have h1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) h2_ge
        have h1_le_j : ((J₁ : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by
          push_cast; exact_mod_cast Nat.add_le_add_right hj1 1
        have h2 : 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((J₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) h1_le_j
        exact (h1.trans h2).trans_lt hJ₁
      have hnOdd_ge : N ≤ (stageSeq (j + 1)).nOdd := by
        obtain ⟨hB_lt, _⟩ := stageSeq_step_props j
        have hBj : j ≤ (stageSeq j).B := stageSeq_B_strictMono.id_le j
        have hN : N ≤ j := le_max_right _ N
        have : (stageSeq j).B < (stageSeq (j + 1)).nOdd := (le_max_left _ 2).trans_lt hB_lt
        omega
      exact ⟨(stageSeq (j + 1)).nOdd, hnOdd_ge, by linarith⟩
    linarith

end CounterexampleConstruction

/-- **Proposition 1.4 (label `lemme contre-exemple`)**: there exists a weight function
`f : ℕ → ℝ` taking its values in `{1, 3}` such that, for every depth-weighted recursive tree
process `(Ω, P, T)` driven by `f` (and specifically for `canonicalTree f` under
`canonicalTreeMeasure`), almost surely
$$\liminf_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \le \frac{5}{2}
  \qquad\text{and}\qquad
  \limsup_{n \to \infty} \frac{d(\mathcal{T}_n)}{\log n} \ge e.$$ -/
theorem proposition_counterexample :
    ∃ f : ℕ → ℝ, (∀ k : ℕ, f k = 1 ∨ f k = 3) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {T : (k : ℕ) → Ω → RecursiveTree k},
        IsDepthWeightedTreeProcess f P T →
        ∀ᵐ ω ∂P,
          Filter.liminf (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
            Filter.atTop ≤ 5 / 2 ∧
          Real.exp 1 ≤ Filter.limsup (fun n : ℕ ↦ ((T n ω).treeDepth : ℝ) / Real.log (n : ℝ))
            Filter.atTop) ∧
      (∀ᵐ ω ∂canonicalTreeMeasure,
        Filter.liminf
            (fun n : ℕ ↦ ((canonicalTree f n ω).treeDepth : ℝ) / Real.log (n : ℝ))
            Filter.atTop ≤ 5 / 2 ∧
        Real.exp 1 ≤ Filter.limsup
            (fun n : ℕ ↦ ((canonicalTree f n ω).treeDepth : ℝ) / Real.log (n : ℝ))
            Filter.atTop) :=
  ⟨counterexampleWeight, isOneOrThreeWeight_iff.mp counterexampleWeight_mem_one_or_three,
    fun hT ↦ hT.ae_liminf_limsup_counterexampleWeight,
    (canonicalTree_isDepthWeightedTreeProcess
      counterexampleWeight_mem_one_or_three.pos).ae_liminf_limsup_counterexampleWeight⟩

end Papers.arxiv_2607_05366
