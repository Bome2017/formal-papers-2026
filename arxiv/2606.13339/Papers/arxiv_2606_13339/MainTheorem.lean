module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13339.NormalizedProblem

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Theorem (Theorem 1.1) and Remark 1

This module proves the main characterization **Theorem 1.1** (`\label{thm1}`) of algebraic
$(s, t)$-weak tractability (`ALG-(s, t)-WT`) under the absolute error criterion
(`ErrorCriterion.abs`) when $\lambda_1 > 1$ and $\lambda_2 > 0$, together with **Remark 1**
comparing `ALG-(s, t)-WT`, `ALG-(t, t)-WT`, and `EXP-(s, t)-WT` for $s > t$.

## Main declarations

* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_imp`: necessity of $t > 1$ and the
  logarithmic decay condition `(1.3)` for `ALG-(s, t)-WT` under `ABS` when $\lambda_1 > 1,
  \lambda_2 > 0$.
* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_of_hasLogDecay`: sufficiency of $t > 1$ and
  `(1.3)` for `ALG-(s, t)-WT` under `ABS` when $\lambda_1 > 1$.
* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_of_one_lt`: **Theorem 1.1**
  (`\label{thm1}`), full equivalence `IsAlgWeaklyTractable .abs s t S₁ ↔ 1 < t ∧ HasLogDecay
  (univariateEigenvalue S₁) t`.
* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_diag`,
  `Papers.«arxiv-2606.13339».isExpWeaklyTractable_abs_iff_of_one_lt_of_le`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_isExpWeaklyTractable`: **Remark 1**,
  equivalence with `ALG-(t, t)-WT` and with `EXP-(s, t)-WT` when $s > t$.

## Source correspondence

From `wt8.tex`:
* Lines 515–524 (`\label{thm1}`): `isAlgWeaklyTractable_abs_imp`,
  `isAlgWeaklyTractable_abs_of_hasLogDecay`, `isAlgWeaklyTractable_abs_iff_of_one_lt`.
* Lines 526–540 (Remark 1): `isAlgWeaklyTractable_abs_iff_diag`,
  `isExpWeaklyTractable_abs_iff_of_one_lt_of_le`,
  `isAlgWeaklyTractable_abs_iff_isExpWeaklyTractable`.
* Lines 731–857 (Section 3, Proof of Theorem 1.1): `isAlgWeaklyTractable_abs_imp`,
  `isAlgWeaklyTractable_abs_of_hasLogDecay`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

section MainTheorem

variable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]

private lemma jCount_half_div_le_infoComplexity_abs_half {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : 1 < univariateEigenvalue S₁ 1) (d : ℕ+) :
    jCount (univariateEigenvalue S₁)
        ((1 / 2 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ≤
      infoComplexity .abs (1 / 2) (tensorOp S₁ d) := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let εd : ℝ := (1 / 2 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)
  have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
    Real.one_lt_rpow hlam1 (by positivity)
  have hεd_mem : εd ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by norm_num) (zero_lt_one.trans hpow_gt1), ?_⟩
    rw [div_lt_one (zero_lt_one.trans hpow_gt1)]
    linarith
  have hcri : 0 < critFactor .abs (tensorOp S₁ d) := by simp
  rw [jCount_of_mem_Ioo hεd_mem, infoComplexity_eq_ncard hS₁ .abs (by norm_num) d hcri]
  simp only [critFactor_abs, one_pow, mul_one]
  have hfin_prod :=
    finite_superlevel_tensorProductEigenvalue hS₁ d (by norm_num : (0 : ℝ) < (1 / 2) ^ 2)
  let embed : ℕ+ → (Fin d → ℕ+) := fun j k ↦ if k = 0 then j else 1
  have hinj :
      Set.InjOn embed {j : ℕ+ | εd ^ 2 * univariateEigenvalue S₁ 1 < univariateEigenvalue S₁ j} :=
    fun j₁ _ j₂ _ h ↦ by simpa [embed] using congr_fun h 0
  refine Set.ncard_le_ncard_of_injOn embed (fun j hj ↦ ?_) hinj hfin_prod
  simp only [Set.mem_ofPred_eq, tensorProductEigenvalue_def, embed] at hj ⊢
  have hprod : (∏ k : Fin d, univariateEigenvalue S₁ (if k = 0 then j else 1)) =
      univariateEigenvalue S₁ j * (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
    simp only [ite_true]
    congr 1
    have hcongr : (∏ k ∈ Finset.univ.erase (0 : Fin d),
        univariateEigenvalue S₁ (if k = 0 then j else 1)) =
        ∏ _k ∈ Finset.univ.erase (0 : Fin d), univariateEigenvalue S₁ 1 :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)),
      Finset.card_fin]
  rw [hprod]
  have hpow_eq : ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ 2 =
      univariateEigenvalue S₁ 1 * (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - 1) := by
    rw [← Real.rpow_natCast ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)),
      ← Real.rpow_mul hpos1.le,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_succ', Nat.sub_add_cancel d.pos]
  have hmul := mul_lt_mul_of_pos_right hj (pow_pos hpos1 ((d : ℕ) - 1))
  have hεd_sq :
      εd ^ 2 * univariateEigenvalue S₁ 1 * (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - 1) =
        (1 / 2 : ℝ) ^ 2 := by
    dsimp only [εd]
    rw [div_pow, mul_assoc, ← hpow_eq,
      div_mul_cancel₀ _ (sq_pos_of_pos (zero_lt_one.trans hpow_gt1)).ne']
  linarith

private lemma tendsto_rpow_nat_div_const_add_rpow (s : ℝ) {t : ℝ} (ht1 : 1 < t) :
    Tendsto (fun d : ℕ+ ↦ ((d : ℝ) ^ t) / ((2 : ℝ) ^ s + (d : ℝ) ^ t)) atTop (𝓝 1) := by
  have hd_real : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
      eventually_atTop.mpr ⟨N.succPNat, fun d hd ↦ le_trans (Nat.le_succ N) hd⟩)
  have hdt : Tendsto (fun d : ℕ+ ↦ (d : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop (zero_lt_one.trans ht1)).comp hd_real
  have hinv : Tendsto (fun d : ℕ+ ↦ (2 : ℝ) ^ s / (d : ℝ) ^ t + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hdt).add tendsto_const_nhds
  have hinv' := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv'
  refine hinv'.congr' ?_
  filter_upwards with d
  have hdt_pos : 0 < (d : ℝ) ^ t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _
  field_simp

/-- **Necessity in Theorem 1.1 (`\label{thm1}`).** When $\lambda_1 > 1$ and $\lambda_2 > 0$, if
the linear tensor product problem $S$ is `ALG-(s, t)-WT` under `ABS`, then $t > 1$ and the
logarithmic decay condition `(1.3)` holds with exponent $t$. -/
theorem isAlgWeaklyTractable_abs_imp {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (ht : 0 < t) (hWT : IsAlgWeaklyTractable .abs s t S₁) :
    1 < t ∧ HasLogDecay (univariateEigenvalue S₁) t := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  have heps : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hslice :=
    Tendsto.comp_fixed_eps ((isAlgWeaklyTractable_iff .abs s t S₁).mp hWT) ⟨1 / 2, heps⟩
  have hhalf_inv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  simp only [hhalf_inv] at hslice
  have hd_real : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
      eventually_atTop.mpr ⟨N.succPNat, fun d hd ↦ le_trans (Nat.le_succ N) hd⟩)
  have ht_gt1 : 1 < t := by
    by_contra! ht_le1
    obtain ⟨c, hc, a, ha, hlb⟩ := exists_exp_lower_bound_infoComplexity_abs hS₁ hlam1 hlam2
    have hloga : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    have hlin_lim :
        Tendsto (fun d : ℕ+ ↦ (Real.log c + (d : ℝ) * Real.log (1 + a)) / ((2 : ℝ) ^ s + (d : ℝ)))
          atTop (𝓝 (Real.log (1 + a))) := by
      have hnum : Tendsto (fun d : ℕ+ ↦ Real.log c / (d : ℝ) + Real.log (1 + a)) atTop
          (𝓝 (Real.log (1 + a))) := by
        simpa using (tendsto_const_nhds.div_atTop hd_real).add tendsto_const_nhds
      have hden : Tendsto (fun d : ℕ+ ↦ (2 : ℝ) ^ s / (d : ℝ) + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop hd_real).add tendsto_const_nhds
      have hquot := hnum.div hden one_ne_zero
      rw [div_one] at hquot
      refine hquot.congr' ?_
      filter_upwards with d
      dsimp only [Pi.div_apply]
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr d.pos).ne'
      field_simp
    have hle_ev :
        ∀ᶠ d : ℕ+ in atTop,
          (Real.log c + (d : ℝ) * Real.log (1 + a)) / ((2 : ℝ) ^ s + (d : ℝ)) ≤
            Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) /
              ((2 : ℝ) ^ s + (d : ℝ) ^ t) := by
      filter_upwards [(tendsto_atTop.mp hd_real) (|Real.log c| / Real.log (1 + a) + 1)] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      have hnum_pos : 0 < Real.log c + (d : ℝ) * Real.log (1 + a) := by
        have h1 : |Real.log c| < (d : ℝ) * Real.log (1 + a) := by
          have := (div_lt_iff₀ hloga).mp (lt_of_lt_of_le (by linarith) hd)
          linarith
        linarith [neg_abs_le (Real.log c)]
      have hpow_pos : 0 < c * (1 + a) ^ (d : ℕ) := mul_pos hc (pow_pos (by linarith) _)
      have hlog_le :
          Real.log c + (d : ℝ) * Real.log (1 + a) ≤
            Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) := by
        have h1 := Real.log_le_log hpow_pos (hlb (1 / 2) heps d)
        rwa [Real.log_mul hc.ne' (pow_pos (by linarith) _).ne', Real.log_pow] at h1
      have hdt_le : (d : ℝ) ^ t ≤ (d : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd1 ht_le1
      have hden1 : 0 < (2 : ℝ) ^ s + (d : ℝ) ^ t := by positivity
      calc (Real.log c + (d : ℝ) * Real.log (1 + a)) / ((2 : ℝ) ^ s + (d : ℝ))
          ≤ (Real.log c + (d : ℝ) * Real.log (1 + a)) / ((2 : ℝ) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_left hnum_pos.le hden1 (by linarith)
        _ ≤ Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) /
              ((2 : ℝ) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_right hlog_le hden1.le
    have hlim_le := le_of_tendsto_of_tendsto hlin_lim hslice hle_ev
    linarith
  refine ⟨ht_gt1, ?_⟩
  rw [hasLogDecay_univariateEigenvalue_iff hS₁ ht]
  let εSeq : ℕ+ → ℝ := fun d ↦ (1 / 2 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)
  have hεSeq_mem : ∀ d : ℕ+, εSeq d ∈ Set.Ioo (0 : ℝ) 1 := fun d ↦ by
    have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
      Real.one_lt_rpow hlam1 (by positivity)
    refine ⟨div_pos (by norm_num) (zero_lt_one.trans hpow_gt1), ?_⟩
    rw [div_lt_one (zero_lt_one.trans hpow_gt1)]; linarith
  have hj_lim_dt :
      Tendsto (fun d : ℕ+ ↦ Real.log (jCount (univariateEigenvalue S₁) (εSeq d) : ℝ) / (d : ℝ) ^ t)
        atTop (𝓝 0) := by
    have hj_lim_den :
        Tendsto
          (fun d : ℕ+ ↦
            Real.log (jCount (univariateEigenvalue S₁) (εSeq d) : ℝ) /
              ((2 : ℝ) ^ s + (d : ℝ) ^ t))
          atTop (𝓝 0) := by
      refine squeeze_zero (fun d ↦ ?_) (fun d ↦ ?_) hslice
      · exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hj1 : 1 ≤ jCount (univariateEigenvalue S₁) (εSeq d) :=
          one_le_jCount (antitone_univariateEigenvalue S₁)
            (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 (hεSeq_mem d)
        exact Real.log_le_log (by positivity)
          (by exact_mod_cast jCount_half_div_le_infoComplexity_abs_half hS₁ hlam1 d)
    have hquot := hj_lim_den.div (tendsto_rpow_nat_div_const_add_rpow s ht_gt1) one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr fun d ↦ ?_
    dsimp only [Pi.div_apply]
    have hden_ne : (2 : ℝ) ^ s + (d : ℝ) ^ t ≠ 0 := by positivity
    rw [div_div_div_cancel_right₀ hden_ne]
  have hlog_εSeq (d : ℕ+) :
      Real.log (εSeq d)⁻¹ = Real.log 2 + ((d : ℝ) / 2) * Real.log (univariateEigenvalue S₁ 1) := by
    have hinv : (εSeq d)⁻¹ = 2 * (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) := by
      dsimp only [εSeq]; field_simp
    rw [hinv, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hpos1 _).ne', Real.log_rpow hpos1]
  have hlog_ratio :
      Tendsto (fun d : ℕ+ ↦ Real.log (εSeq d)⁻¹ / (d : ℝ)) atTop
        (𝓝 (Real.log (univariateEigenvalue S₁ 1) / 2)) := by
    have h1 :
        Tendsto (fun d : ℕ+ ↦ Real.log 2 / (d : ℝ) + Real.log (univariateEigenvalue S₁ 1) / 2)
          atTop (𝓝 (Real.log (univariateEigenvalue S₁ 1) / 2)) := by
      simpa using (tendsto_const_nhds.div_atTop hd_real).add tendsto_const_nhds
    refine h1.congr fun d ↦ ?_
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr d.pos).ne'
    rw [hlog_εSeq d]; field_simp
  have hc_pos : 0 < Real.log (univariateEigenvalue S₁ 1) / 2 :=
    half_pos (Real.log_pos hlam1)
  have hj_seq_lim :
      Tendsto
        (fun d : ℕ+ ↦
          Real.log (jCount (univariateEigenvalue S₁) (εSeq d) : ℝ) / (Real.log (εSeq d)⁻¹) ^ t)
        atTop (𝓝 0) := by
    have hpow_inv :
        Tendsto (fun d : ℕ+ ↦ ((d : ℝ) / Real.log (εSeq d)⁻¹) ^ t) atTop
          (𝓝 ((Real.log (univariateEigenvalue S₁ 1) / 2)⁻¹ ^ t)) := by
      have hinv := hlog_ratio.inv₀ hc_pos.ne'
      exact (Real.continuousAt_rpow_const _ t (Or.inl (inv_ne_zero hc_pos.ne'))).tendsto.comp
        (hinv.congr fun d ↦ by simp [inv_div])
    have hprod := hj_lim_dt.mul hpow_inv
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards with d
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
    have hlog_pos : 0 < Real.log (εSeq d)⁻¹ :=
      Real.log_pos ((one_lt_inv₀ (hεSeq_mem d).1).mpr (hεSeq_mem d).2)
    rw [Real.div_rpow hd_pos.le hlog_pos.le]
    have hdt_ne : (d : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos hd_pos t).ne'
    field_simp
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hstep_lim :
      Tendsto (fun d : ℕ+ ↦ (Real.log (εSeq (d + 1))⁻¹ / Real.log (εSeq d)⁻¹) ^ t) atTop (𝓝 1) := by
    have hq :
        Tendsto (fun d : ℕ+ ↦ Real.log (εSeq (d + 1))⁻¹ / Real.log (εSeq d)⁻¹) atTop (𝓝 1) := by
      have hnum : Tendsto (fun d : ℕ+ ↦ Real.log (εSeq (d + 1))⁻¹ / (d : ℝ)) atTop
          (𝓝 (Real.log (univariateEigenvalue S₁ 1) / 2)) := by
        have h1 :
            Tendsto
              (fun d : ℕ+ ↦
                (Real.log 2 + Real.log (univariateEigenvalue S₁ 1) / 2) / (d : ℝ) +
                  Real.log (univariateEigenvalue S₁ 1) / 2)
              atTop (𝓝 (Real.log (univariateEigenvalue S₁ 1) / 2)) := by
          simpa using (tendsto_const_nhds.div_atTop hd_real).add tendsto_const_nhds
        refine h1.congr fun d ↦ ?_
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr d.pos).ne'
        rw [hlog_εSeq (d + 1)]
        have hcast : ((d + 1 : ℕ+) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [hcast]; field_simp; ring
      have hdiv := hnum.div hlog_ratio hc_pos.ne'
      rw [div_self hc_pos.ne'] at hdiv
      refine hdiv.congr fun d ↦ ?_
      dsimp only [Pi.div_apply]
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr d.pos).ne'
      field_simp
    have hcont := (Real.continuousAt_rpow_const 1 t (Or.inl one_ne_zero)).tendsto.comp hq
    rwa [Real.one_rpow] at hcont
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    (((tendsto_order.mp hj_seq_lim).2 (δ / 2) (half_pos hδ)).and
      ((tendsto_order.mp hstep_lim).2 2 one_lt_two))
  filter_upwards [Ioo_mem_nhdsGT (hεSeq_mem (D + 1)).1] with ε hε_small
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_small.1, hε_small.2.trans (hεSeq_mem (D + 1)).2⟩
  have hlog_lam1 : 0 < Real.log (univariateEigenvalue S₁ 1) := Real.log_pos hlam1
  have h2ε_pos : 0 < 2 * ε := mul_pos zero_lt_two hε_small.1
  have h2ε_lt1 : 2 * ε < 1 := by
    have : εSeq (D + 1) ≤ 1 / 2 := by
      dsimp only [εSeq]
      exact div_le_self (by norm_num) (Real.one_le_rpow hlam1.le (by positivity))
    linarith [hε_small.2]
  let idx : ℕ := Nat.floor (2 * Real.log (2 * ε)⁻¹ / Real.log (univariateEigenvalue S₁ 1))
  have hidx_ge : (D + 1 : ℕ) ≤ idx := by
    rw [Nat.le_floor_iff (div_nonneg
      (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ h2ε_pos).mpr h2ε_lt1.le)))
      hlog_lam1.le)]
    rw [le_div_iff₀ hlog_lam1]
    have hlt_log := Real.log_lt_log (inv_pos.mpr (mul_pos zero_lt_two (hεSeq_mem (D + 1)).1))
      ((inv_lt_inv₀ (mul_pos zero_lt_two (hεSeq_mem (D + 1)).1) h2ε_pos).mpr
        (mul_lt_mul_of_pos_left hε_small.2 zero_lt_two))
    have h2ε_eq :
        (2 * εSeq (D + 1))⁻¹ = (univariateEigenvalue S₁ 1) ^ (((D + 1 : ℕ+) : ℝ) / 2) := by
      dsimp only [εSeq]; field_simp
    rw [h2ε_eq, Real.log_rpow hpos1] at hlt_log
    have hcast : ((D + 1 : ℕ+) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    have hcast' : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlt_log
    rw [hcast']
    linarith
  let d : ℕ+ := ⟨idx, Nat.lt_of_lt_of_le (Nat.succ_pos _) hidx_ge⟩
  have hd_ge : D + 1 ≤ d := (PNat.coe_le_coe (D + 1) d).mp hidx_ge
  have hε_le_d : ε ≤ εSeq d := by
    have hfloor : (d : ℝ) ≤ 2 * Real.log (2 * ε)⁻¹ / Real.log (univariateEigenvalue S₁ 1) :=
      Nat.floor_le (div_nonneg
        (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ h2ε_pos).mpr h2ε_lt1.le)))
        hlog_lam1.le)
    have h1 := (le_div_iff₀ hlog_lam1).mp hfloor
    have h2 : Real.log ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ≤ Real.log (2 * ε)⁻¹ := by
      rw [Real.log_rpow hpos1]; linarith
    have h3 := (Real.log_le_log_iff (Real.rpow_pos_of_pos hpos1 _) (inv_pos.mpr h2ε_pos)).mp h2
    dsimp only [εSeq]
    rw [le_inv_comm₀ (Real.rpow_pos_of_pos hpos1 _) h2ε_pos] at h3
    calc ε = (1 / 2) * (2 * ε) := by ring
      _ ≤ (1 / 2) * ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2))⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 1 / 2 / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) := by ring
  have hd1_le_ε : εSeq (d + 1) ≤ ε := by
    have hlt_floor : 2 * Real.log (2 * ε)⁻¹ / Real.log (univariateEigenvalue S₁ 1) < (d : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1 := (div_lt_iff₀ hlog_lam1).mp hlt_floor
    have hcast : ((d + 1 : ℕ+) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    have h2 : Real.log (2 * ε)⁻¹ <
        Real.log ((univariateEigenvalue S₁ 1) ^ (((d + 1 : ℕ+) : ℝ) / 2)) := by
      rw [Real.log_rpow hpos1, hcast]; linarith
    have h3 := (Real.log_lt_log_iff (inv_pos.mpr h2ε_pos) (Real.rpow_pos_of_pos hpos1 _)).mp h2
    dsimp only [εSeq]
    rw [inv_lt_comm₀ h2ε_pos (Real.rpow_pos_of_pos hpos1 _)] at h3
    calc 1 / 2 / (univariateEigenvalue S₁ 1) ^ (((d + 1 : ℕ+) : ℝ) / 2)
        = (1 / 2) * ((univariateEigenvalue S₁ 1) ^ (((d + 1 : ℕ+) : ℝ) / 2))⁻¹ := by ring
      _ ≤ (1 / 2) * (2 * ε) := mul_le_mul_of_nonneg_left h3.le (by norm_num)
      _ = ε := by ring
  have hlog_ε_pos : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε_mem.1).mpr hε_mem.2)
  have hlog_d_pos : 0 < Real.log (εSeq d)⁻¹ :=
    Real.log_pos ((one_lt_inv₀ (hεSeq_mem d).1).mpr (hεSeq_mem d).2)
  have hlog_d1_pos : 0 < Real.log (εSeq (d + 1))⁻¹ :=
    Real.log_pos ((one_lt_inv₀ (hεSeq_mem (d + 1)).1).mpr (hεSeq_mem (d + 1)).2)
  have hj_mono :
      jCount (univariateEigenvalue S₁) ε ≤ jCount (univariateEigenvalue S₁) (εSeq (d + 1)) :=
    antitoneOn_jCount_Ioo (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) (hεSeq_mem (d + 1)) hε_mem hd1_le_ε
  have hj1_pos : 1 ≤ jCount (univariateEigenvalue S₁) ε :=
    one_le_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hε_mem
  have hj1_real : (1 : ℝ) ≤ (jCount (univariateEigenvalue S₁) ε : ℝ) := by exact_mod_cast hj1_pos
  have hden_mono : (Real.log (εSeq d)⁻¹) ^ t ≤ (Real.log ε⁻¹) ^ t :=
    Real.rpow_le_rpow hlog_d_pos.le
      (Real.log_le_log (inv_pos.mpr (hεSeq_mem d).1) (inv_anti₀ hε_mem.1 hε_le_d)) ht.le
  have hratio_nn : 0 ≤ Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) / (Real.log ε⁻¹) ^ t :=
    div_nonneg (Real.log_nonneg hj1_real) (Real.rpow_nonneg hlog_ε_pos.le t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
  have hstep1 :
      Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) / (Real.log ε⁻¹) ^ t ≤
        (Real.log (jCount (univariateEigenvalue S₁) (εSeq (d + 1)) : ℝ) /
            (Real.log (εSeq (d + 1))⁻¹) ^ t) *
          (Real.log (εSeq (d + 1))⁻¹ / Real.log (εSeq d)⁻¹) ^ t := by
    have hnum_le :
        Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) ≤
          Real.log (jCount (univariateEigenvalue S₁) (εSeq (d + 1)) : ℝ) :=
      Real.log_le_log (zero_lt_one.trans_le hj1_real) (Nat.cast_le.mpr hj_mono)
    have hdiv1 :
        Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) / (Real.log ε⁻¹) ^ t ≤
          Real.log (jCount (univariateEigenvalue S₁) (εSeq (d + 1)) : ℝ) /
            (Real.log (εSeq d)⁻¹) ^ t :=
      div_le_div₀ (Real.log_natCast_nonneg _) hnum_le
        (Real.rpow_pos_of_pos hlog_d_pos t) hden_mono
    refine hdiv1.trans_eq ?_
    rw [Real.div_rpow hlog_d1_pos.le hlog_d_pos.le, div_mul_div_comm,
      mul_comm ((Real.log (εSeq (d + 1))⁻¹) ^ t)]
    have hp_ne : (Real.log (εSeq (d + 1))⁻¹) ^ t ≠ 0 := (Real.rpow_pos_of_pos hlog_d1_pos t).ne'
    rw [mul_div_mul_right _ _ hp_ne]
  have hd_ge_D : D ≤ d := le_trans ((PNat.coe_le_coe D (D + 1)).mp (Nat.le_add_right D 1)) hd_ge
  have hd1_ge_D : D ≤ d + 1 :=
    le_trans hd_ge_D ((PNat.coe_le_coe d (d + 1)).mp (Nat.le_add_right d 1))
  obtain ⟨hd1_lt, -⟩ := hD (d + 1) hd1_ge_D
  obtain ⟨-, hstep_lt_d⟩ := hD d hd_ge_D
  have hprod_lt :
      (Real.log (jCount (univariateEigenvalue S₁) (εSeq (d + 1)) : ℝ) /
          (Real.log (εSeq (d + 1))⁻¹) ^ t) *
        (Real.log (εSeq (d + 1))⁻¹ / Real.log (εSeq d)⁻¹) ^ t < (δ / 2) * 2 :=
    mul_lt_mul'' hd1_lt hstep_lt_d
      (div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg hlog_d1_pos.le t))
      (Real.rpow_nonneg (div_nonneg hlog_d1_pos.le hlog_d_pos.le) t)
  linarith

omit [CompleteSpace H₁] in
private lemma tendsto_dim_log_div_alg {S₁ : H₁ →L[ℝ] G₁} {s t : ℝ} (hs : 0 < s) (ht1 : 1 < t) :
    Tendsto
      (fun p : IBCDomain ↦
        (p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) /
          (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
      tractabilityFilter (𝓝 0) := by
  rw [tendsto_tractabilityFilter_nhds_zero_iff]
  intro δ hδ
  have hI1_lim : Tendsto (fun d : ℕ+ ↦ (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) /
      (d : ℝ) ^ t) atTop (𝓝 0) := by
    have hlog_o := (isLittleO_log_rpow_atTop (sub_pos.mpr ht1)).tendsto_div_nhds_zero
    have hd_real : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
        eventually_atTop.mpr ⟨N.succPNat, fun d hd ↦ le_trans (Nat.le_succ N) hd⟩)
    have h1 : Tendsto (fun d : ℕ+ ↦ Real.log (topMultiplicity S₁ : ℝ) / (d : ℝ) ^ (t - 1) +
        Real.log (d : ℝ) / (d : ℝ) ^ (t - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (sub_pos.mpr ht1)).comp hd_real)).add (hlog_o.comp hd_real)
    refine h1.congr' ?_
    filter_upwards with d
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
    have hm_pos : (0 : ℝ) < (topMultiplicity S₁ : ℝ) := Nat.cast_pos.mpr (topMultiplicity S₁).pos
    rw [Real.log_mul hm_pos.ne' hd_pos.ne', Real.rpow_sub hd_pos, Real.rpow_one]
    have hdt_ne : (d : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos hd_pos t).ne'
    field_simp
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp ((tendsto_order.mp hI1_lim).2 δ hδ)
  let B₁ : ℝ := max 1 ((D₁ : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (D₁ : ℝ)))
  refine ⟨(D₁ : ℝ) + (B₁ / δ) ^ (1 / s) + 1, fun ε hε d hR ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
  have hεinv_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hden_pos : 0 < (ε⁻¹) ^ s + (d : ℝ) ^ t := by positivity
  have hnum_nn : 0 ≤ (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) :=
    mul_nonneg hd_pos.le (Real.log_nonneg (by
      have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) := by exact_mod_cast (topMultiplicity S₁).pos
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      nlinarith))
  rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  rcases le_or_gt D₁ d with hd_ge | hd_lt
  · have h1 := hD₁ d hd_ge
    exact (div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hd_pos t)
      (by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hεinv_gt1) s])).trans_lt h1
  · have hnum_le : (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) ≤ B₁ := by
      have hd_le_D1 : (d : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hd_lt.le
      have hlog_le : Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) ≤
          Real.log ((topMultiplicity S₁ : ℝ) * (D₁ : ℝ)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hd_le_D1 (Nat.cast_nonneg _))
      exact (mul_le_mul hd_le_D1 hlog_le (Real.log_nonneg (by
        have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) := by exact_mod_cast (topMultiplicity S₁).pos
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
        nlinarith)) (Nat.cast_nonneg _)).trans (le_max_right _ _)
    have hεinv_ge : (B₁ / δ) ^ (1 / s) < ε⁻¹ := by
      have hd_lt_D1 : (d : ℝ) < (D₁ : ℝ) := by exact_mod_cast hd_lt
      linarith
    have hεs_gt : B₁ / δ < (ε⁻¹) ^ s := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hεinv_ge hs
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at h1
    have hB1_lt : B₁ < δ * ((ε⁻¹) ^ s + (d : ℝ) ^ t) := by
      have := (div_lt_iff₀ hδ).mp hεs_gt
      nlinarith [Real.rpow_pos_of_pos hd_pos t]
    exact (div_lt_iff₀ hden_pos).mpr (hnum_le.trans_lt hB1_lt)

/-- **Sufficiency in Theorem 1.1 (`\label{thm1}`).** When $\lambda_1 > 1$, $t > 1$, and the
logarithmic decay condition `(1.3)` holds with exponent $t$, the linear tensor product problem $S$
is `ALG-(s, t)-WT` under `ABS` for every $s > 0$. -/
theorem isAlgWeaklyTractable_abs_of_hasLogDecay {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    (hdecay : HasLogDecay (univariateEigenvalue S₁) t) :
    IsAlgWeaklyTractable .abs s t S₁ := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let r : ℝ := (univariateEigenvalue S₁ 1) ^ (-(1 / 2 : ℝ))
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hpos1 _, Real.rpow_lt_one_of_one_lt_of_neg hlam1 (by norm_num)⟩
  obtain ⟨M, hM, hbM⟩ := exists_bdd_bRatio_on_Ioc (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) (zero_lt_one.trans ht) hdecay hr_mem
  have hsum_zero := tendsto_sum_bRatio_div_rpow hS₁ hlam1 ht hdecay
  have hlog_lam1 : 0 < Real.log (univariateEigenvalue S₁ 1) := Real.log_pos hlam1
  have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos zero_lt_two t
  have hcl_pos : 0 < (Real.log (univariateEigenvalue S₁ 1)) ^ t := Real.rpow_pos_of_pos hlog_lam1 t
  have hterm2 :
      Tendsto
        (fun p : IBCDomain ↦
          (2 : ℝ) ^ t * ((Real.log (p.1 : ℝ)⁻¹) ^ t / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) *
            ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
              bRatio (univariateEigenvalue S₁) t
                (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                (1 / (k : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    rw [tendsto_tractabilityFilter_nhds_zero_iff]
    intro δ hδ
    have hlog_o : Tendsto (fun u : ℝ ↦ (Real.log u) ^ t / u ^ s) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (s / t)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (div_pos hs (zero_lt_one.trans ht))).tendsto_div_nhds_zero
      have hpow : Tendsto (fun u : ℝ ↦ (Real.log u / u ^ (s / t)) ^ t) atTop (𝓝 0) := by
        have hcont :=
          (Real.continuousAt_rpow_const 0 t (Or.inr (zero_lt_one.trans ht).le)).tendsto.comp h0
        rw [Real.zero_rpow (zero_lt_one.trans ht).ne'] at hcont
        exact hcont
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      rw [Real.div_rpow (Real.log_nonneg hu) (Real.rpow_nonneg (zero_le_one.trans hu) _),
        ← Real.rpow_mul (zero_le_one.trans hu), div_mul_cancel₀ _ (zero_lt_one.trans ht).ne']
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlog_o).2 1 zero_lt_one)
    let U₁ : ℝ := max 2 U₀
    let C_bd : ℝ := (2 : ℝ) ^ t * (max 1 ((Real.log U₁) ^ t) + 1)
    have hC_pos : 0 < C_bd := by positivity
    obtain ⟨R, hR⟩ :=
      tendsto_tractabilityFilter_nhds_zero_iff.mp hsum_zero (δ / C_bd) (div_pos hδ hC_pos)
    refine ⟨R, fun ε hε d hRd ↦ ?_⟩
    have hεinv_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
    have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos hεinv_gt1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
    have hden_pos : 0 < (ε⁻¹) ^ s + (d : ℝ) ^ t := by positivity
    have hq_le : (2 : ℝ) ^ t * ((Real.log ε⁻¹) ^ t / ((ε⁻¹) ^ s + (d : ℝ) ^ t)) ≤ C_bd := by
      rcases le_or_gt U₁ ε⁻¹ with hu_ge | hu_lt
      · have h1 := hU₀ ε⁻¹ ((le_max_right 2 U₀).trans hu_ge)
        have hq1 :
            (Real.log ε⁻¹) ^ t / ((ε⁻¹) ^ s + (d : ℝ) ^ t) ≤ (Real.log ε⁻¹) ^ t / (ε⁻¹) ^ s :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hlog_pos.le t)
            (Real.rpow_pos_of_pos (zero_lt_one.trans hεinv_gt1) s)
            (by linarith [Real.rpow_pos_of_pos hd_pos t])
        calc (2 : ℝ) ^ t * ((Real.log ε⁻¹) ^ t / ((ε⁻¹) ^ s + (d : ℝ) ^ t))
            ≤ (2 : ℝ) ^ t * 1 := mul_le_mul_of_nonneg_left (hq1.trans h1.le) h2t_pos.le
          _ ≤ C_bd := by
              dsimp only [C_bd]
              have : 1 ≤ max 1 ((Real.log U₁) ^ t) + 1 := by
                linarith [le_max_left 1 ((Real.log U₁) ^ t)]
              nlinarith
      · have hlog_le : (Real.log ε⁻¹) ^ t ≤ (Real.log U₁) ^ t :=
          Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (zero_lt_one.trans hεinv_gt1) hu_lt.le)
            (zero_lt_one.trans ht).le
        have h1_le_den : 1 ≤ (ε⁻¹) ^ s + (d : ℝ) ^ t := by
          have : 1 ≤ (d : ℝ) ^ t :=
            Real.one_le_rpow (by exact_mod_cast d.pos) (zero_lt_one.trans ht).le
          linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hεinv_gt1) s]
        have hU1_ge1 : (1 : ℝ) ≤ U₁ := by
          have : (2 : ℝ) ≤ U₁ := le_max_left 2 U₀
          linarith
        calc (2 : ℝ) ^ t * ((Real.log ε⁻¹) ^ t / ((ε⁻¹) ^ s + (d : ℝ) ^ t))
            ≤ (2 : ℝ) ^ t * ((Real.log U₁) ^ t / 1) := by
              refine mul_le_mul_of_nonneg_left ?_ h2t_pos.le
              exact div_le_div₀ (Real.rpow_nonneg (Real.log_nonneg hU1_ge1) t)
                hlog_le zero_lt_one h1_le_den
          _ ≤ C_bd := by
              dsimp only [C_bd]
              have : (Real.log U₁) ^ t / 1 ≤ max 1 ((Real.log U₁) ^ t) + 1 := by
                rw [div_one]; linarith [le_max_right 1 ((Real.log U₁) ^ t)]
              nlinarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (d : ℕ),
        bRatio (univariateEigenvalue S₁) t
          ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (k : ℝ))) *
          (1 / (k : ℝ) ^ t) := by
      refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (by positivity)
      have hε'_pos : 0 < ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
        div_pos hε.1 (Real.rpow_pos_of_pos hpos1 _)
      have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) :=
        Real.one_lt_rpow hlam1 (by positivity)
      have hε'_lt1 : ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) < 1 := by
        rw [div_lt_one (zero_lt_one.trans hpow_gt1)]; linarith [hε.2]
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1)
      have hlog_nn :
          0 ≤ Real.log ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (k : ℝ)))⁻¹ :=
        Real.log_nonneg ((one_lt_inv₀ (Real.rpow_pos_of_pos hε'_pos _)).mpr
          (Real.rpow_lt_one hε'_pos.le hε'_lt1 (one_div_pos.mpr hk_pos))).le
      rw [bRatio_def]; exact div_nonneg Real.posLog_nonneg (Real.rpow_nonneg hlog_nn t)
    have hsum_lt := hR ε hε d hRd
    rw [abs_of_nonneg hsum_nn] at hsum_lt
    rw [abs_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
    calc (2 : ℝ) ^ t * ((Real.log ε⁻¹) ^ t / ((ε⁻¹) ^ s + (d : ℝ) ^ t)) *
            ∑ k ∈ Finset.Icc 1 (d : ℕ),
              bRatio (univariateEigenvalue S₁) t
                ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                (1 / (k : ℝ) ^ t)
        ≤ C_bd * ∑ k ∈ Finset.Icc 1 (d : ℕ),
              bRatio (univariateEigenvalue S₁) t
                ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                (1 / (k : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_right hq_le hsum_nn
      _ < C_bd * (δ / C_bd) := mul_lt_mul_of_pos_left hsum_lt hC_pos
      _ = δ := mul_div_cancel₀ _ hC_pos.ne'
  have hterm3 :
      Tendsto
        (fun p : IBCDomain ↦
          (Real.log (univariateEigenvalue S₁ 1)) ^ t *
            ((p.2 : ℝ) ^ t / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) *
            ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
              bRatio (univariateEigenvalue S₁) t
                (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                (1 / (k : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    have hupper := hsum_zero.const_mul ((Real.log (univariateEigenvalue S₁ 1)) ^ t)
    rw [mul_zero] at hupper
    have hsum_nn : ∀ p : IBCDomain,
        0 ≤ ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
          bRatio (univariateEigenvalue S₁) t
            (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
            (1 / (k : ℝ) ^ t) := by
      intro p
      refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (by positivity)
      have hε'_pos : 0 < (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) :=
        div_pos p.1.2.1 (Real.rpow_pos_of_pos hpos1 _)
      have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) :=
        Real.one_lt_rpow hlam1 (by positivity)
      have hε'_lt1 : (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) < 1 := by
        rw [div_lt_one (zero_lt_one.trans hpow_gt1)]; linarith [p.1.2.2]
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1)
      have hlog_nn :
          0 ≤ Real.log (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^
            (1 / (k : ℝ)))⁻¹ :=
        Real.log_nonneg ((one_lt_inv₀ (Real.rpow_pos_of_pos hε'_pos _)).mpr
          (Real.rpow_lt_one hε'_pos.le hε'_lt1 (one_div_pos.mpr hk_pos))).le
      rw [bRatio_def]; exact div_nonneg Real.posLog_nonneg (Real.rpow_nonneg hlog_nn t)
    refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) hupper
    · have hεinv_pos : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr p.1.2.1
      have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hden_pos : 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
      exact mul_nonneg
        (mul_nonneg hcl_pos.le (div_nonneg (Real.rpow_nonneg hd_pos.le t) hden_pos.le))
        (hsum_nn p)
    · refine mul_le_mul_of_nonneg_right ?_ (hsum_nn p)
      have hεinv_pos : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr p.1.2.1
      have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hden_pos : 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
      have hq_le1 : (p.2 : ℝ) ^ t / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith [Real.rpow_pos_of_pos hεinv_pos s])
      nlinarith [hcl_pos]
  rw [isAlgWeaklyTractable_iff]
  have hlim := ((tendsto_dim_log_div_alg (S₁ := S₁) hs ht).add hterm2).add hterm3
  rw [add_zero, add_zero] at hlim
  refine squeeze_zero
    (fun p ↦ ?_) (fun p ↦ ?_) hlim
  · have hεinv_pos : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr p.1.2.1
    have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
    have hden_pos : 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
    exact div_nonneg (Real.log_natCast_nonneg _) hden_pos.le
  · have hεinv_pos : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr p.1.2.1
    have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
    have hden_pos : 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
    have hbase := log_infoComplexity_abs_le_sum_bRatio hS₁ hlam1 ht p.1.2 p.2
    calc Real.log (infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
            (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)
        ≤ ((p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) +
            ((2 : ℝ) ^ t * (Real.log (p.1 : ℝ)⁻¹) ^ t +
              (p.2 : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) *
              ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
                bRatio (univariateEigenvalue S₁) t
                  (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                  (1 / (k : ℝ) ^ t)) /
            (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) :=
          div_le_div_of_nonneg_right hbase hden_pos.le
      _ = _ := by ring

/-- **Theorem 1.1 (`\label{thm1}`).** Consider a linear tensor product problem
$S = (S_d)_{d \in \mathbb{N}_+}$ with $\lambda_2 > 0$ in the worst-case setting for the absolute
error criterion (`ErrorCriterion.abs`) and the class $\Lambda^{\mathrm{all}}$. Assuming
$\lambda_1 > 1$ and $s, t > 0$, $S$ is `ALG-(s, t)-WT` if and only if $t > 1$ and
$$\lim_{j \to \infty} \frac{(\ln(1 / \lambda_j))^t}{\ln j} = \infty.$$ -/
theorem isAlgWeaklyTractable_abs_iff_of_one_lt {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractable .abs s t S₁ ↔ 1 < t ∧ HasLogDecay (univariateEigenvalue S₁) t :=
  ⟨isAlgWeaklyTractable_abs_imp hS₁ hlam1 hlam2 ht,
    fun ⟨ht1, hdec⟩ ↦ isAlgWeaklyTractable_abs_of_hasLogDecay hS₁ hlam1 hs ht1 hdec⟩

end MainTheorem

/-! ### Remark 1: Equivalence with `ALG-(t, t)-WT` and `EXP-(s, t)-WT` ($s > t$) -/

section RemarkOne

variable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]

/-- **Remark 1 (first equivalence).** Under `ABS` when $\lambda_1 > 1$, $\lambda_2 > 0$, and
$s, t > 0$, `ALG-(s, t)-WT` depends only on $t$ and is equivalent to `ALG-(t, t)-WT`. -/
theorem isAlgWeaklyTractable_abs_iff_diag {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractable .abs s t S₁ ↔ IsAlgWeaklyTractable .abs t t S₁ := by
  rw [isAlgWeaklyTractable_abs_iff_of_one_lt hS₁ hlam1 hlam2 hs ht,
    isAlgWeaklyTractable_abs_iff_of_one_lt hS₁ hlam1 hlam2 ht ht]

/-- **Exponential $(s, t)$-weak tractability characterization for $s \ge t$ (`[PPW17]`).** When
$\lambda_1 > 1$, $\lambda_2 > 0$, and $s \ge t > 0$, $S$ is `EXP-(s, t)-WT` under `ABS` if and
only if $t > 1$ and `HasLogDecay (univariateEigenvalue S₁) t`. -/
theorem isExpWeaklyTractable_abs_iff_of_one_lt_of_le {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    IsExpWeaklyTractable .abs s t S₁ ↔ 1 < t ∧ HasLogDecay (univariateEigenvalue S₁) t := by
  have hs : 0 < s := ht.trans_le hts
  constructor
  · intro hExp
    have hAlg : IsAlgWeaklyTractable .abs s t S₁ := by
      rw [isAlgWeaklyTractable_iff]
      refine squeeze_zero (fun p ↦ ?_)
        (fun p ↦ ?_) ((isExpWeaklyTractable_iff .abs s t S₁).mp hExp)
      · have hεinv_pos : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr p.1.2.1
        have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
        have hden : 0 < (p.1 : ℝ)⁻¹ ^ s + (p.2 : ℝ) ^ t := by positivity
        exact div_nonneg (Real.log_natCast_nonneg _) hden.le
      have hεinv_gt1 : 1 < (p.1 : ℝ)⁻¹ := (one_lt_inv₀ p.1.2.1).mpr p.1.2.2
      have hlog_pos : 0 < Real.log ((p.1 : ℝ)⁻¹) := Real.log_pos hεinv_gt1
      have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hden_pos : 0 < (1 + Real.log ((p.1 : ℝ)⁻¹)) ^ s + (p.2 : ℝ) ^ t := by positivity
      refine div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hden_pos ?_
      have hlog_le : 1 + Real.log ((p.1 : ℝ)⁻¹) ≤ (p.1 : ℝ)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hεinv_gt1)]
      have hpow_le : (1 + Real.log ((p.1 : ℝ)⁻¹)) ^ s ≤ ((p.1 : ℝ)⁻¹) ^ s :=
        Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + Real.log ((p.1 : ℝ)⁻¹)) hlog_le hs.le
      linarith
    exact isAlgWeaklyTractable_abs_imp hS₁ hlam1 hlam2 ht hAlg
  · rintro ⟨ht1, hdec⟩
    have hsum_zero := tendsto_sum_bRatio_div_rpow hS₁ hlam1 ht1 hdec
    have hlog_lam1 : 0 < Real.log (univariateEigenvalue S₁ 1) := Real.log_pos hlam1
    have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos zero_lt_two t
    have hcl_pos : 0 < (Real.log (univariateEigenvalue S₁ 1)) ^ t :=
      Real.rpow_pos_of_pos hlog_lam1 t
    have hterm1 :
        Tendsto
          (fun p : IBCDomain ↦
            (p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) /
              ((1 + Real.log ((p.1 : ℝ)⁻¹)) ^ s + (p.2 : ℝ) ^ t))
          tractabilityFilter (𝓝 0) := by
      rw [tendsto_tractabilityFilter_nhds_zero_iff]
      intro δ hδ
      have hI1_lim : Tendsto (fun d : ℕ+ ↦ (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) /
          (d : ℝ) ^ t) atTop (𝓝 0) := by
        have hlog_o := (isLittleO_log_rpow_atTop (sub_pos.mpr ht1)).tendsto_div_nhds_zero
        have hd_real : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
            eventually_atTop.mpr ⟨N.succPNat, fun d hd ↦ le_trans (Nat.le_succ N) hd⟩)
        have h1 : Tendsto (fun d : ℕ+ ↦ Real.log (topMultiplicity S₁ : ℝ) / (d : ℝ) ^ (t - 1) +
            Real.log (d : ℝ) / (d : ℝ) ^ (t - 1)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (sub_pos.mpr ht1)).comp hd_real)).add (hlog_o.comp hd_real)
        refine h1.congr' ?_
        filter_upwards with d
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
        have hm_pos : (0 : ℝ) < (topMultiplicity S₁ : ℝ) :=
          Nat.cast_pos.mpr (topMultiplicity S₁).pos
        rw [Real.log_mul hm_pos.ne' hd_pos.ne', Real.rpow_sub hd_pos, Real.rpow_one]
        have hdt_ne : (d : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos hd_pos t).ne'
        field_simp
      obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp ((tendsto_order.mp hI1_lim).2 δ hδ)
      let B₁ : ℝ := max 1 ((D₁ : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (D₁ : ℝ)))
      let U₁ : ℝ := Real.exp ((B₁ / δ) ^ (1 / s)) + 1
      refine ⟨(D₁ : ℝ) + U₁ + 1, fun ε hε d hR ↦ ?_⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
      have hεinv_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
      have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos hεinv_gt1
      have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by positivity
      have hnum_nn : 0 ≤ (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) :=
        mul_nonneg hd_pos.le (Real.log_nonneg (by
          have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) :=
            by exact_mod_cast (topMultiplicity S₁).pos
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
          nlinarith))
      rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
      rcases le_or_gt D₁ d with hd_ge | hd_lt
      · have h1 := hD₁ d hd_ge
        have h1_log : (0 : ℝ) < 1 + Real.log ε⁻¹ := by linarith
        exact (div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hd_pos t)
          (by linarith [Real.rpow_pos_of_pos h1_log s])).trans_lt h1
      · have hnum_le : (d : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) ≤ B₁ := by
          have hd_le_D1 : (d : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hd_lt.le
          have hlog_le : Real.log ((topMultiplicity S₁ : ℝ) * (d : ℝ)) ≤
              Real.log ((topMultiplicity S₁ : ℝ) * (D₁ : ℝ)) :=
            Real.log_le_log (by positivity)
              (mul_le_mul_of_nonneg_left hd_le_D1 (Nat.cast_nonneg _))
          exact (mul_le_mul hd_le_D1 hlog_le (Real.log_nonneg (by
            have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) :=
              by exact_mod_cast (topMultiplicity S₁).pos
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
            nlinarith)) (Nat.cast_nonneg _)).trans (le_max_right _ _)
        have hεinv_gt : Real.exp ((B₁ / δ) ^ (1 / s)) < ε⁻¹ := by
          have hd_lt_D1 : (d : ℝ) < (D₁ : ℝ) := by exact_mod_cast hd_lt
          dsimp only [U₁] at hR; linarith
        have hlog_gt : (B₁ / δ) ^ (1 / s) < 1 + Real.log ε⁻¹ := by
          have h1 := Real.log_lt_log (Real.exp_pos _) hεinv_gt
          rw [Real.log_exp] at h1; linarith
        have hpow_gt : B₁ / δ < (1 + Real.log ε⁻¹) ^ s := by
          have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlog_gt hs
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at h1
        have hB1_lt : B₁ < δ * ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) := by
          have := (div_lt_iff₀ hδ).mp hpow_gt
          nlinarith [Real.rpow_pos_of_pos hd_pos t]
        exact (div_lt_iff₀ hden_pos).mpr (hnum_le.trans_lt hB1_lt)
    have hcoeff_bdd :
        ∀ p : IBCDomain,
          0 ≤ (2 : ℝ) ^ t * ((Real.log (p.1 : ℝ)⁻¹) ^ t /
                ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) +
              (Real.log (univariateEigenvalue S₁ 1)) ^ t * ((p.2 : ℝ) ^ t /
                ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) ∧
            (2 : ℝ) ^ t * ((Real.log (p.1 : ℝ)⁻¹) ^ t /
                  ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) +
                (Real.log (univariateEigenvalue S₁ 1)) ^ t * ((p.2 : ℝ) ^ t /
                  ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) ≤
              (2 : ℝ) ^ t + (Real.log (univariateEigenvalue S₁ 1)) ^ t := by
      intro p
      have hεinv_gt1 : 1 < (p.1 : ℝ)⁻¹ := (one_lt_inv₀ p.1.2.1).mpr p.1.2.2
      have hlog_pos : 0 < Real.log (p.1 : ℝ)⁻¹ := Real.log_pos hεinv_gt1
      have hd_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have hden_pos : 0 < (1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
      have h1_le : 1 ≤ 1 + Real.log (p.1 : ℝ)⁻¹ := by linarith
      have hlog_rpow_le : (Real.log (p.1 : ℝ)⁻¹) ^ t ≤ (1 + Real.log (p.1 : ℝ)⁻¹) ^ s :=
        (Real.rpow_le_rpow hlog_pos.le (by linarith) ht.le).trans
          (Real.rpow_le_rpow_of_exponent_le h1_le hts)
      refine ⟨by positivity, ?_⟩
      have hq1 : (Real.log (p.1 : ℝ)⁻¹) ^ t /
          ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith [Real.rpow_pos_of_pos hd_pos t])
      have hq2 : (p.2 : ℝ) ^ t /
          ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) ≤ 1 :=
        (div_le_one hden_pos).mpr
          (by linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + Real.log (p.1 : ℝ)⁻¹) s])
      nlinarith
    have hsum_nn : ∀ p : IBCDomain,
        0 ≤ ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
          bRatio (univariateEigenvalue S₁) t
            (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
            (1 / (k : ℝ) ^ t) := by
      intro p
      refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (by positivity)
      have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
      have hε'_pos : 0 < (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) :=
        div_pos p.1.2.1 (Real.rpow_pos_of_pos hpos1 _)
      have hpow_gt1 : 1 < (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) :=
        Real.one_lt_rpow hlam1 (by positivity)
      have hε'_lt1 : (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) < 1 := by
        rw [div_lt_one (zero_lt_one.trans hpow_gt1)]; linarith [p.1.2.2]
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1)
      have hlog_nn :
          0 ≤ Real.log (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^
            (1 / (k : ℝ)))⁻¹ :=
        Real.log_nonneg ((one_lt_inv₀ (Real.rpow_pos_of_pos hε'_pos _)).mpr
          (Real.rpow_lt_one hε'_pos.le hε'_lt1 (one_div_pos.mpr hk_pos))).le
      rw [bRatio_def]; exact div_nonneg Real.posLog_nonneg (Real.rpow_nonneg hlog_nn t)
    have hterm23 :
        Tendsto
          (fun p : IBCDomain ↦
            ((2 : ℝ) ^ t * ((Real.log (p.1 : ℝ)⁻¹) ^ t /
                ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) +
              (Real.log (univariateEigenvalue S₁ 1)) ^ t * ((p.2 : ℝ) ^ t /
                ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))) *
              ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
                bRatio (univariateEigenvalue S₁) t
                  (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                  (1 / (k : ℝ) ^ t))
          tractabilityFilter (𝓝 0) := by
      have hupper := hsum_zero.const_mul ((2 : ℝ) ^ t + (Real.log (univariateEigenvalue S₁ 1)) ^ t)
      rw [mul_zero] at hupper
      refine squeeze_zero (fun p ↦ mul_nonneg (hcoeff_bdd p).1 (hsum_nn p))
        (fun p ↦ mul_le_mul_of_nonneg_right (hcoeff_bdd p).2 (hsum_nn p)) hupper
    rw [isExpWeaklyTractable_iff]
    have hsum_lim := hterm1.add hterm23
    rw [add_zero] at hsum_lim
    refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) hsum_lim
    · have hεinv_gt1 : 1 < (p.1 : ℝ)⁻¹ := (one_lt_inv₀ p.1.2.1).mpr p.1.2.2
      have hlog_pos : 0 < Real.log (p.1 : ℝ)⁻¹ := Real.log_pos hεinv_gt1
      exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    · have hεinv_gt1 : 1 < (p.1 : ℝ)⁻¹ := (one_lt_inv₀ p.1.2.1).mpr p.1.2.2
      have hlog_pos : 0 < Real.log (p.1 : ℝ)⁻¹ := Real.log_pos hεinv_gt1
      have hden_pos : 0 < (1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := by positivity
      have hbase := log_infoComplexity_abs_le_sum_bRatio hS₁ hlam1 ht1 p.1.2 p.2
      calc Real.log (infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
              ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)
          ≤ ((p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) +
              ((2 : ℝ) ^ t * (Real.log (p.1 : ℝ)⁻¹) ^ t +
                (p.2 : ℝ) ^ t * (Real.log (univariateEigenvalue S₁ 1)) ^ t) *
                ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
                  bRatio (univariateEigenvalue S₁) t
                    (((p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)) ^ (1 / (k : ℝ))) *
                    (1 / (k : ℝ) ^ t)) /
              ((1 + Real.log (p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) :=
            div_le_div_of_nonneg_right hbase hden_pos.le
        _ = _ := by ring

/-- **Remark 1 (second equivalence).** Under `ABS` when $\lambda_1 > 1$, $\lambda_2 > 0$, and
$s > t > 0$, `ALG-(s, t)-WT` holds if and only if `EXP-(s, t)-WT` holds. -/
theorem isAlgWeaklyTractable_abs_iff_isExpWeaklyTractable {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : 1 < univariateEigenvalue S₁ 1)
    (hlam2 : 0 < univariateEigenvalue S₁ 2) {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    IsAlgWeaklyTractable .abs s t S₁ ↔ IsExpWeaklyTractable .abs s t S₁ := by
  rw [isAlgWeaklyTractable_abs_iff_of_one_lt hS₁ hlam1 hlam2 (ht.trans hst) ht,
    isExpWeaklyTractable_abs_iff_of_one_lt_of_le hS₁ hlam1 hlam2 ht hst.le]

end RemarkOne

end Papers.arxiv_2606_13339
