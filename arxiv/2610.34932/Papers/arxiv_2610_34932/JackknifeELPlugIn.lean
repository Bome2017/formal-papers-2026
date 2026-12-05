module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.JackknifeEL

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Delete-One Plug-In Jackknife Empirical Likelihood Wilks Theorem for $\mathrm{CM}$

Unconditional formalization of the delete-one plug-in JEL Wilks limit theorem (`thm_jelci`,
Section 4, Eqs. `(11)`–`(12)`) of Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the plug-in pseudo-values $\widehat{V}_i(\theta)$ recompute $\widehat{p}_k^{-i}$ on each
leave-one-out sample and therefore fail the exact Quenouille–Tukey sum identity
(see `exists_sum_jelPseudoValue_ne_mul_jelEstEq` in `JackknifeEL`), this module establishes:

- Mean-square closeness of $\widehat{V}_i(\mathrm{CM})$ to the linearized pseudo-value
  `jelLinearPseudo` (`tendsto_measureReal_abs_avg_jelPseudoValue_sub_jelLinearPseudo_sq_ge`),
- Mean-square closeness of `jelLinearPseudo` to the full influence score `cmFullInfluenceScore`
  (`tendsto_measureReal_abs_avg_jelLinearPseudo_sub_score_sq_ge`),
- $O_p(n^{-1})$ shrinkage of the mean discrepancy $|\bar{V}(\mathrm{CM}) - S_{n+1}(\mathrm{CM})|$
  (`tendsto_measureReal_abs_sqrt_mul_empLikMean_jelPseudoValue_sub_jelEstEq_ge`), and
- Unconditional convergence $-2 \log R(\mathrm{CM}) \xrightarrow{d} \chi^2_1$ whenever
  $X \in L^2(\mu)$, $\forall k, 0 < p_k$, and $0 < \sigma_{\mathrm{plug}}^2$
  (`tendstoInDistribution_jelWilksStat`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

section PlugInWilks

/-- First-order linearized delete-one jackknife pseudo-value $\widehat{V}_i^{\mathrm{lin}}$. -/
@[expose] noncomputable def jelLinearPseudo {n R : ℕ} (μ : Measure (ℝ × Fin R))
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) : ℝ :=
  (jackknifePseudoValue uHat uHat z i - uStatMean μ uKernel) -
    ∑ k : Fin R,
      ((jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) /
          catProb μ k -
        (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
          ((if (z i).2 = k then (1 : ℝ) else 0) - catProb μ k))

/-- Defining formula for `jelLinearPseudo`. -/
lemma jelLinearPseudo_def {n R : ℕ} (μ : Measure (ℝ × Fin R))
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelLinearPseudo μ z i =
      (jackknifePseudoValue uHat uHat z i - uStatMean μ uKernel) -
        ∑ k : Fin R,
          ((jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) /
              catProb μ k -
            (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
              ((if (z i).2 = k then (1 : ℝ) else 0) - catProb μ k)) := rfl

/-- Borel measurability of `jelLinearPseudo μ z i`. -/
theorem measurable_jelLinearPseudo {n R : ℕ} (μ : Measure (ℝ × Fin R)) (i : Fin (n + 1)) :
    Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ jelLinearPseudo μ z i) := by
  have hrm : Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ i.removeNth z) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
  have hj {f : ∀ {m}, (Fin m → ℝ × Fin R) → ℝ} (hf : ∀ m, Measurable (@f m)) :
      Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ jackknifePseudoValue f f z i) := by
    simp only [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
    exact (measurable_const.mul (hf (n + 1))).sub (measurable_const.mul ((hf n).comp hrm))
  simp_rw [jelLinearPseudo_def]
  exact ((hj fun _ ↦ measurable_uHat).sub measurable_const).sub
    (Finset.measurable_fun_sum Finset.univ fun k _ ↦
      ((((hj fun _ ↦ measurable_uSubHat k).sub measurable_const).div_const _).sub
        (measurable_const.mul (((measurable_catInd k).comp (measurable_pi_apply i)).sub
          measurable_const))))

/-- Exact Hájek-remainder decomposition of
`jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i)`. -/
theorem jelLinearPseudo_sub_cmFullInfluenceScore_eq {n R : ℕ} (μ : Measure (ℝ × Fin R))
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i) =
      uStatJackknifeRem μ uKernel z i -
        ∑ k : Fin R, uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k := by
  have hj {h : (Fin 2 → ℝ × Fin R) → ℝ} :
      jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) z i - uStatMean μ h =
        2 * uStatProj1 μ h (z i) + uStatJackknifeRem μ h z i := by
    rw [uStatJackknifeRem_def]; push_cast; ring
  have hu : jackknifePseudoValue uHat uHat z i - uStatMean μ uKernel =
      2 * uStatProj1 μ uKernel (z i) + uStatJackknifeRem μ uKernel z i := by
    simpa only [jackknifePseudoValue_def, jackknifeReplicate_apply, uHat_def] using
      hj (h := uKernel)
  have huk (k : Fin R) : jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
      uStatMean μ (uSubKernel k) =
      2 * uStatProj1 μ (uSubKernel k) (z i) + uStatJackknifeRem μ (uSubKernel k) z i := by
    simpa only [jackknifePseudoValue_def, jackknifeReplicate_apply, uSubHat_def] using
      hj (h := uSubKernel k)
  rw [jelLinearPseudo_def, cmFullInfluenceScore_eq, hu]
  simp_rw [huk, add_div, sub_add_eq_sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

private lemma memLp_two_uStatJackknifeRem_local {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ)) (i : Fin (n + 1)) :
    MemLp (fun z : Fin (n + 1) → α ↦ uStatJackknifeRem μ h z i) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have hrm := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) ↦ μ) i.succAboveEmb
  have hV : MemLp (fun z : Fin (n + 1) → α ↦
      jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) z i) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
    simp only [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
    exact ((memLp_two_orderedUStatistic_pi μ hh2).const_mul _).sub
      (((memLp_two_orderedUStatistic_pi μ hh2).comp_measurePreserving hrm).const_mul _)
  exact (hV.sub (memLp_const _)).sub (((memLp_two_uStatProj1 μ hh2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i)).const_mul _)

/-- Average squared difference between `jelLinearPseudo` and `cmFullInfluenceScore` converges to
$0$ in probability when $X \in L^2(\mu)$. -/
theorem tendsto_measureReal_abs_avg_jelLinearPseudo_sub_score_sq_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i)) ^ 2})
      atTop (𝓝 0) := by
  let S (h : (Fin 2 → ℝ × Fin R) → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (uStatJackknifeRem μ h z i) ^ 2
  have hS_abs {h : (Fin 2 → ℝ × Fin R) → ℝ} (hm : Measurable h) (hs : IsSymmetricKernel h)
      (h2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ)) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real {z | δ ≤ |S h n z|})
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [zero_div] using
        (tendsto_integral_avg_uStatJackknifeRem_sq μ hm hs h2).div_const δ)
    have hnn (z) : 0 ≤ S h n z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (measureReal_mono fun z hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz ⊢; rwa [abs_of_nonneg (hnn z)] at hz).trans
      ((le_div_iff₀' hδ).mpr (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          (memLp_two_uStatJackknifeRem_local μ h2 i).integrable_sq).const_mul _) δ))
  let B (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    2 * S uKernel n z + ∑ k : Fin R, (2 * (R : ℝ) * (catProb μ k)⁻¹ ^ 2) * S (uSubKernel k) n z
  have hB_le (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) :
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i)) ^ 2 ≤ B n z := by
    have hpt (i : Fin (n + 1)) : (jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i)) ^ 2 ≤
        2 * (uStatJackknifeRem μ uKernel z i) ^ 2 + ∑ k : Fin R,
          (2 * (R : ℝ) * (catProb μ k)⁻¹ ^ 2) * (uStatJackknifeRem μ (uSubKernel k) z i) ^ 2 := by
      rw [jelLinearPseudo_sub_cmFullInfluenceScore_eq]
      have hsq1 : (uStatJackknifeRem μ uKernel z i -
          ∑ k : Fin R, uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k) ^ 2 ≤
          2 * (uStatJackknifeRem μ uKernel z i) ^ 2 +
            2 * (∑ k : Fin R, uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k) ^ 2 := by
        nlinarith [sq_nonneg (uStatJackknifeRem μ uKernel z i +
          ∑ k : Fin R, uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hcs' : 2 * (∑ k : Fin R, uStatJackknifeRem μ (uSubKernel k) z i / catProb μ k) ^ 2 ≤
          ∑ k : Fin R, (2 * (R : ℝ) * (catProb μ k)⁻¹ ^ 2) *
            (uStatJackknifeRem μ (uSubKernel k) z i) ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hcs zero_le_two).trans_eq ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_inv_mul, mul_pow]; ring
      linarith
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    refine congrArg₂ (· + ·) (by dsimp [S]; ring) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [S]; simp_rw [← Finset.mul_sum]; ring
  have hmono : ∀ n : ℕ, (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelLinearPseudo μ z i - cmFullInfluenceScore μ (z i)) ^ 2} ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ |B n z|} := fun n ↦
    measureReal_mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      exact hz.trans ((hB_le n z).trans (le_abs_self _))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hmono ?_
  exact tendsto_measureReal_abs_add_ge (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
    (fun _ hδ ↦ tendsto_measureReal_abs_const_mul_ge 2
      (fun _ hγ ↦ hS_abs measurable_uKernel isSymmetricKernel_uKernel
        (memLp_two_uKernel μ hX2) hγ) hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_finsetSum_ge Finset.univ (fun k _ _ hη ↦
      tendsto_measureReal_abs_const_mul_ge (2 * (R : ℝ) * (catProb μ k)⁻¹ ^ 2)
        (fun _ hγ ↦ hS_abs (measurable_uSubKernel k) (isSymmetricKernel_uSubKernel k)
          (memLp_two_uSubKernel μ hX2 k) hγ) hη) hδ) hε

/-- Weak law of large numbers for the second moment of `jelLinearPseudo` around
`cmPlugInVar μ`. -/
theorem tendsto_measureReal_abs_empLikSecondMoment_jelLinearPseudo_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R |
          ε ≤ |empLikSecondMoment (jelLinearPseudo μ z) - cmPlugInVar μ|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_empLikSecondMoment_sub_ge_of_avg_sq
    (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
    (U := fun _ z i ↦ cmFullInfluenceScore μ (z i)) (V := fun _ z i ↦ jelLinearPseudo μ z i)
    (cmPlugInVar_nonneg μ hX2)
    (fun _ hδ ↦ (tendsto_measureReal_abs_avg_sub_ge_pi μ
      (memLp_two_cmFullInfluenceScore μ hX2).integrable_sq hδ).congr fun n ↦
        congrArg (Measure.pi fun _ : Fin (n + 1) ↦ μ).real <| Set.ext fun z ↦ by
          simp only [Set.mem_ofPred_eq, empLikSecondMoment_def, Fintype.card_fin,
            cmPlugInVar_eq_integral_sq μ hX2])
    (fun _ hδ ↦ tendsto_measureReal_abs_avg_jelLinearPseudo_sub_score_sq_ge μ hX2 hδ) hε

/-- Maximal $o_p((n + 1)^{1/2})$ deviation bound for `jelLinearPseudo`. -/
theorem tendsto_measureReal_exists_abs_jelLinearPseudo_ge_sqrt {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R |
          ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |jelLinearPseudo μ z i|})
      atTop (𝓝 0) :=
  tendsto_measureReal_exists_abs_eval_ge_sqrt_of_avg_sq
    (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
    (U := fun _ z i ↦ cmFullInfluenceScore μ (z i)) (V := fun _ z i ↦ jelLinearPseudo μ z i)
    (fun _ hδ ↦ tendsto_measureReal_exists_abs_eval_ge_sqrt μ
      (memLp_two_cmFullInfluenceScore μ hX2) hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_avg_jelLinearPseudo_sub_score_sq_ge μ hX2 hδ) hε

private lemma succ_mul_pHat_eq_add_mul_pHat_removeNth {n R : ℕ} (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * pHat k z =
      (if (z i).2 = k then (1 : ℝ) else 0) + (n : ℝ) * pHat k (i.removeNth z) := by
  rw [pHat_def, pHat_def, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul,
    Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ if (z j).2 = k then (1 : ℝ) else 0) i]
  congr 1; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]; rfl

private lemma pHat_ind_sub_abs_le_one {n R : ℕ} (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    |(if (z i).2 = k then (1 : ℝ) else 0) - pHat k z| ≤ 1 := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hp0 : 0 ≤ pHat k z := mul_nonneg (inv_nonneg.mpr hn.le)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hp1 : pHat k z ≤ 1 := by
    rw [pHat_def]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦
      by split_ifs <;> norm_num) (inv_nonneg.mpr hn.le)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn.ne'])
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Convergence in probability $(\widehat{p}_k)^{-1} \xrightarrow{p} p_k^{-1}$. -/
lemma tendsto_measureReal_abs_pHat_inv_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hp : ∀ k : Fin R, 0 < catProb μ k) (k : Fin R)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ |(pHat k z)⁻¹ - (catProb μ k)⁻¹|})
      atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mpr (tendsto_measureReal_abs_inv_sub_ge (hp k)
    (fun _ hδ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hδ) hε)

private lemma tendsto_measureReal_abs_seq_mul_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A : (n : ℕ) → Ω n → ℝ} {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω - b|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |c n * A n ω|}) atTop (𝓝 0) := by
  have h1 (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ |(fun m _ ↦ c m) n ω - 0|}) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) δ hδ
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hemp : {_ω : Ω n | δ ≤ |c n - 0|} = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦
      not_le_of_gt (by simpa only [Real.dist_eq] using hN n hn) h
    rw [hemp, measureReal_empty]
  simpa only [zero_mul, sub_zero] using
    tendsto_measureReal_abs_mul_tendsto_zero (a := (0 : ℝ)) (b := b) h1 hA hε

/-- Arvesen second-moment consistency for `uSubKernel k`. -/
lemma tendsto_measureReal_abs_avg_jackknifePseudoValue_uSub_sq_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R |
          ε ≤ |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            (jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
              uStatMean μ (uSubKernel k)) ^ 2) -
            4 * Var[uStatProj1 μ (uSubKernel k); μ]|})
      atTop (𝓝 0) :=
  (tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge μ (measurable_uSubKernel k)
    (isSymmetricKernel_uSubKernel k) (memLp_two_uSubKernel μ hX2 k) hε).congr fun n ↦
      congrArg (Measure.pi fun _ : Fin (n + 1) ↦ μ).real <| Set.ext fun z ↦ by
        simp only [Set.mem_ofPred_eq]; rw [show (((1 + 1 : ℕ) : ℝ) ^ 2) = 4 by norm_num]; rfl

private lemma tendsto_measureReal_pHat_bad_event {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hp : ∀ k : Fin R, 0 < catProb μ k) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        (⋃ k : Fin R, {z : Fin (n + 1) → ℝ × Fin R | catProb μ k / 2 ≤ |pHat k z - catProb μ k|}))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_iUnion_fintype_le _) (by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_measureReal_abs_pHat_sub_ge μ k (half_pos (hp k))))

private lemma pHat_removeNth_lower_of_good {n R : ℕ} (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b)
    (hn_b : 1 ≤ (n : ℝ) * (b / 4)) {k : Fin R} {z : Fin (n + 1) → ℝ × Fin R}
    (hz : |pHat k z - b| < b / 2) (i : Fin (n + 1)) :
    b / 2 < pHat k z ∧ b / 4 ≤ pHat k (i.removeNth z) := by
  have hB1 : b / 2 < pHat k z := by linarith [(abs_lt.mp hz).1]
  have hI : (if (z i).2 = k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hsucc : (n : ℝ) * (b / 4) ≤ (n : ℝ) * pHat k (i.removeNth z) := by
    have hmul : (n : ℝ) * (b / 2) ≤ ((n + 1 : ℕ) : ℝ) * pHat k z := by push_cast; nlinarith
    linarith [succ_mul_pHat_eq_add_mul_pHat_removeNth k z i]
  exact ⟨hB1, le_of_mul_le_mul_left hsucc (Nat.cast_pos.mpr hn)⟩

private lemma exists_nat_pHat_threshold {R : ℕ} (μ : Measure (ℝ × Fin R))
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ k : Fin R, 1 ≤ (n : ℝ) * (catProb μ k / 4) := by
  choose f hf using fun k : Fin R ↦ exists_nat_ge (4 / catProb μ k)
  refine ⟨max 2 (Finset.univ.sup f), le_max_left _ _, fun n hn k ↦ ?_⟩
  have hfk : 4 / catProb μ k ≤ (n : ℝ) := (hf k).trans (Nat.cast_le.mpr
    ((Finset.le_sup (Finset.mem_univ k)).trans ((le_max_right _ _).trans hn)))
  calc 1 = (4 / catProb μ k) * (catProb μ k / 4) := by field_simp [(hp k).ne']
    _ ≤ (n : ℝ) * (catProb μ k / 4) :=
      mul_le_mul_of_nonneg_right hfk (div_nonneg (hp k).le (by norm_num))

private lemma inv_mul_pHat_prod_le {n : ℕ} (hn : 1 ≤ n) {b B1 B0 : ℝ}
    (hb : 0 < b) (hB1 : b / 2 < B1) (hB0 : b / 4 ≤ B0) :
    ((n : ℝ) * B0 * B1)⁻¹ ≤ (n : ℝ)⁻¹ * (8 / b ^ 2) ∧
      ((n : ℝ) * B0 * B1 ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ * (16 / b ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB0_pos : 0 < B0 := lt_of_lt_of_le (div_pos hb (by norm_num)) hB0
  have hB1_sq : b ^ 2 / 4 ≤ B1 ^ 2 := by
    have : (b / 2) ^ 2 ≤ B1 ^ 2 := pow_le_pow_left₀ (half_pos hb).le hB1.le 2; linarith
  have h1 : (n : ℝ) * (b ^ 2 / 8) ≤ (n : ℝ) * B0 * B1 := by
    calc (n : ℝ) * (b ^ 2 / 8) = (n : ℝ) * ((b / 4) * (b / 2)) := by ring
      _ ≤ (n : ℝ) * (B0 * B1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hB0 hB1.le (half_pos hb).le hB0_pos.le) hn_pos.le
      _ = (n : ℝ) * B0 * B1 := by ring
  have h2 : (n : ℝ) * (b ^ 3 / 16) ≤ (n : ℝ) * B0 * B1 ^ 2 := by
    calc (n : ℝ) * (b ^ 3 / 16) = (n : ℝ) * ((b / 4) * (b ^ 2 / 4)) := by ring
      _ ≤ (n : ℝ) * (B0 * B1 ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hB0 hB1_sq (div_nonneg (sq_nonneg b) (by norm_num)) hB0_pos.le) hn_pos.le
      _ = (n : ℝ) * B0 * B1 ^ 2 := by ring
  have h1p : (0 : ℝ) < (n : ℝ) * (b ^ 2 / 8) :=
    mul_pos hn_pos (div_pos (sq_pos_of_pos hb) (by norm_num))
  have h2p : (0 : ℝ) < (n : ℝ) * (b ^ 3 / 16) :=
    mul_pos hn_pos (div_pos (pow_pos hb 3) (by norm_num))
  exact ⟨(inv_anti₀ h1p h1).trans_eq (by field_simp [hn_pos.ne', hb.ne']),
    (inv_anti₀ h2p h2).trans_eq (by field_simp [hn_pos.ne', hb.ne'])⟩

private lemma tendsto_measureReal_abs_abs_uSubHat_sub_abs_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ |(|uSubHat k z| - |uStatMean μ (uSubKernel k)|)|})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono fun _ hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢; exact le_trans hz (abs_abs_sub_abs_le_abs_sub _ _))
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_measureReal_abs_uSubHat_sub_ge μ hX2 k hε))

private lemma sum_removeNth_orderedUStatistic {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    (h : (Fin 2 → α) → ℝ) (z : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), orderedUStatistic h (i.removeNth z) =
      ((n + 1 : ℕ) : ℝ) * orderedUStatistic h z := by
  have hm := congrArg (((n + 1 : ℕ) : ℝ) * ·) (jackknifeMean_orderedUStatistic (r := 1) hn h z)
  rwa [jackknifeMean_def, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul] at hm

/-- Average squared deviation of the $k$-th within-category $U$-statistic jackknife
pseudo-values around $U_k$. -/
@[expose] noncomputable def jelSubAvgSq {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
    (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2

/-- Defining formula for `jelSubAvgSq`. -/
lemma jelSubAvgSq_def {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) :
    jelSubAvgSq μ k z = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2 := rfl

private noncomputable def jelDiffTerm {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) : ℝ :=
  (((n + 1 : ℕ) : ℝ) * (uSubHat k z / pHat k z) -
      (n : ℝ) * (uSubHat k (i.removeNth z) / pHat k (i.removeNth z)) -
      uStatMean μ (uSubKernel k) / catProb μ k) -
    ((jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) /
        catProb μ k - (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
        ((if (z i).2 = k then (1 : ℝ) else 0) - catProb μ k))

private noncomputable def jelDiffC0 {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  |uSubHat k z / pHat k z - uStatMean μ (uSubKernel k) / catProb μ k| +
    |uSubHat k z / pHat k z ^ 2 - uStatMean μ (uSubKernel k) / catProb μ k ^ 2| +
    |uSubHat k z| * (16 / ((n : ℝ) * catProb μ k ^ 3))

private noncomputable def jelDiffC1 {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  |(pHat k z)⁻¹ - (catProb μ k)⁻¹| + 8 / ((n : ℝ) * catProb μ k ^ 2)

private noncomputable def jelDiffK {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  2 * (jelDiffC0 μ k z) ^ 2 +
    2 * ((jelDiffC1 μ k z) ^ 2 * (2 * jelSubAvgSq μ k z + 2 * uStatMean μ (uSubKernel k) ^ 2))

private noncomputable def jelMeanErrK {n R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
  (8 / catProb μ k ^ 2) * (|uSubHat k z| + |uStatMean μ (uSubKernel k)| + 1 + jelSubAvgSq μ k z) +
    (16 / catProb μ k ^ 3) * |uSubHat k z|

private lemma jelPseudoValue_sub_jelLinearPseudo_k_sq_le {n R : ℕ} (hn1 : 1 ≤ n)
    (μ : Measure (ℝ × Fin R)) (k : Fin R) (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1))
    (hb : 0 < catProb μ k) (hB1 : catProb μ k / 2 < pHat k z)
    (hB0 : catProb μ k / 4 ≤ pHat k (i.removeNth z)) :
    (jelDiffTerm μ k z i) ^ 2 ≤ 2 * (jelDiffC0 μ k z) ^ 2 + 2 * (jelDiffC1 μ k z) ^ 2 *
        (2 * (jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
          uStatMean μ (uSubKernel k)) ^ 2 + 2 * uStatMean μ (uSubKernel k) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hB1_pos : 0 < pHat k z := lt_trans (half_pos hb) hB1
  have hB0_pos : 0 < pHat k (i.removeNth z) := lt_of_lt_of_le (div_pos hb (by norm_num)) hB0
  obtain ⟨hinv_b_prod, hratio_b_prod⟩ := inv_mul_pHat_prod_le (n := n) hn1 hb hB1 hB0
  have hIB1 := pHat_ind_sub_abs_le_one k z i
  have hrel : (n : ℝ) * pHat k z - (n : ℝ) * pHat k (i.removeNth z) =
      (if (z i).2 = k then (1 : ℝ) else 0) - pHat k z := by
    have hsucc := succ_mul_pHat_eq_add_mul_pHat_removeNth k z i; push_cast at hsucc; linarith
  have hterm_eq : jelDiffTerm μ k z i =
      (uSubHat k z / pHat k z - uStatMean μ (uSubKernel k) / catProb μ k) +
        jackknifePseudoValue (uSubHat k) (uSubHat k) z i *
          ((pHat k (i.removeNth z))⁻¹ - (catProb μ k)⁻¹) -
        (if (z i).2 = k then (1 : ℝ) else 0) *
          (uSubHat k z / (pHat k z * pHat k (i.removeNth z)) -
            uStatMean μ (uSubKernel k) / catProb μ k ^ 2) := by
    dsimp [jelDiffTerm]
    rw [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul, smul_eq_mul]
    have hcat : (if (z i).2 = k then (1 : ℝ) else 0) =
        ((n + 1 : ℕ) : ℝ) * pHat k z - (n : ℝ) * pHat k (i.removeNth z) := by
      push_cast; linarith
    rw [hcat]; push_cast; field_simp [hB1_pos.ne', hB0_pos.ne', hb.ne']; ring
  have hinv_b : |(pHat k (i.removeNth z))⁻¹ - (catProb μ k)⁻¹| ≤ jelDiffC1 μ k z :=
    (abs_sub_le _ (pHat k z)⁻¹ _).trans (by
      have hdiff : |(pHat k (i.removeNth z))⁻¹ - (pHat k z)⁻¹| ≤
          8 / ((n : ℝ) * catProb μ k ^ 2) := by
        rw [show (pHat k (i.removeNth z))⁻¹ - (pHat k z)⁻¹ = ((if (z i).2 = k then (1 : ℝ) else 0) -
            pHat k z) / ((n : ℝ) * pHat k (i.removeNth z) * pHat k z) by
            rw [← hrel]; field_simp [hB0_pos.ne', hB1_pos.ne', hn_pos.ne'],
          div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos (mul_pos (mul_pos hn_pos hB0_pos) hB1_pos)]
        exact (mul_le_mul hIB1 hinv_b_prod (inv_nonneg.mpr (by positivity)) zero_le_one).trans_eq
          (by rw [one_mul]; ring)
      dsimp [jelDiffC1]; rw [add_comm (|(pHat k z)⁻¹ - (catProb μ k)⁻¹|)]; linarith)
  have hratio_b : |uSubHat k z / (pHat k z * pHat k (i.removeNth z)) -
        uStatMean μ (uSubKernel k) / catProb μ k ^ 2| ≤
      |uSubHat k z / pHat k z ^ 2 - uStatMean μ (uSubKernel k) / catProb μ k ^ 2| +
        |uSubHat k z| * (16 / ((n : ℝ) * catProb μ k ^ 3)) :=
    (abs_sub_le _ (uSubHat k z / pHat k z ^ 2) _).trans (by
      have hdiff :
          |uSubHat k z / (pHat k z * pHat k (i.removeNth z)) - uSubHat k z / pHat k z ^ 2| ≤
            |uSubHat k z| * (16 / ((n : ℝ) * catProb μ k ^ 3)) := by
        rw [show uSubHat k z / (pHat k z * pHat k (i.removeNth z)) - uSubHat k z / pHat k z ^ 2 =
            uSubHat k z * ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) /
              ((n : ℝ) * pHat k (i.removeNth z) * pHat k z ^ 2) by
            rw [← hrel]; field_simp [hB0_pos.ne', hB1_pos.ne', hn_pos.ne'],
          div_eq_mul_inv, abs_mul, abs_mul, abs_inv,
          abs_of_pos (mul_pos (mul_pos hn_pos hB0_pos) (sq_pos_of_pos hB1_pos))]
        exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hIB1) hratio_b_prod
          (inv_nonneg.mpr (by positivity)) (abs_nonneg _)).trans_eq (by ring)
      linarith)
  have htri1 :
      |uSubHat k z / pHat k z - uStatMean μ (uSubKernel k) / catProb μ k +
        jackknifePseudoValue (uSubHat k) (uSubHat k) z i *
          ((pHat k (i.removeNth z))⁻¹ - (catProb μ k)⁻¹)| ≤
      |uSubHat k z / pHat k z - uStatMean μ (uSubKernel k) / catProb μ k| +
        jelDiffC1 μ k z * |jackknifePseudoValue (uSubHat k) (uSubHat k) z i| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_b (abs_nonneg _)
  have htri2 : |(if (z i).2 = k then (1 : ℝ) else 0) *
      (uSubHat k z / (pHat k z * pHat k (i.removeNth z)) -
        uStatMean μ (uSubKernel k) / catProb μ k ^ 2)| ≤
      |uSubHat k z / pHat k z ^ 2 - uStatMean μ (uSubKernel k) / catProb μ k ^ 2| +
        |uSubHat k z| * (16 / ((n : ℝ) * catProb μ k ^ 3)) := by
    rw [abs_mul]
    exact (mul_le_mul (by split_ifs <;> norm_num) hratio_b (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hbound : |jelDiffTerm μ k z i| ≤
      jelDiffC0 μ k z + jelDiffC1 μ k z * |jackknifePseudoValue (uSubHat k) (uSubHat k) z i| := by
    rw [hterm_eq]
    refine ((abs_sub _ _).trans (add_le_add htri1 htri2)).trans_eq ?_
    dsimp only [jelDiffC0]; ring
  refine ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hbound 2)).trans ?_
  have hsq1 : (jelDiffC0 μ k z + jelDiffC1 μ k z *
      |jackknifePseudoValue (uSubHat k) (uSubHat k) z i|) ^ 2 ≤ 2 * (jelDiffC0 μ k z) ^ 2 +
        2 * (jelDiffC1 μ k z) ^ 2 * |jackknifePseudoValue (uSubHat k) (uSubHat k) z i| ^ 2 := by
    nlinarith [sq_nonneg (jelDiffC0 μ k z -
      jelDiffC1 μ k z * |jackknifePseudoValue (uSubHat k) (uSubHat k) z i|)]
  refine hsq1.trans (add_le_add le_rfl ?_); rw [sq_abs]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [sq_nonneg (jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
      2 * uStatMean μ (uSubKernel k))]) (mul_nonneg zero_le_two (sq_nonneg _))

private lemma tendsto_measureReal_abs_jelDiffK_zero {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (k : Fin R) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | γ ≤ |jelDiffK μ k z|}) atTop (𝓝 0) := by
  let P_pi (n : ℕ) : Measure (Fin (n + 1) → ℝ × Fin R) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hu_lim : ∀ τ > 0, Tendsto (fun n ↦ (P_pi n).real
      {z | τ ≤ |uSubHat k z - uStatMean μ (uSubKernel k)|}) atTop (𝓝 0) := fun _ hτ ↦
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_measureReal_abs_uSubHat_sub_ge μ hX2 k hτ)
  have hC0_lim {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (P_pi n).real {z | δ ≤ |jelDiffC0 μ k z|}) atTop (𝓝 0) := by
    simp_rw [jelDiffC0]
    refine tendsto_measureReal_abs_add_ge (P := P_pi) (fun _ hτ ↦
      tendsto_measureReal_abs_add_ge (P := P_pi)
        (fun _ hσ ↦ by
          simp_rw [abs_abs, div_eq_mul_inv]
          exact tendsto_measureReal_abs_mul_tendsto_zero (P := P_pi)
            (a := uStatMean μ (uSubKernel k)) (b := (catProb μ k)⁻¹)
            hu_lim (fun _ hη ↦ tendsto_measureReal_abs_pHat_inv_sub_ge μ hp k hη) hσ)
        (fun _ hσ ↦ by
          simp_rw [abs_abs, div_eq_mul_inv, sq, mul_inv]
          exact tendsto_measureReal_abs_mul_tendsto_zero (P := P_pi)
            (a := uStatMean μ (uSubKernel k)) (b := (catProb μ k)⁻¹ * (catProb μ k)⁻¹)
            hu_lim (fun _ hη ↦ tendsto_measureReal_abs_mul_tendsto_zero (P := P_pi)
              (a := (catProb μ k)⁻¹) (b := (catProb μ k)⁻¹)
              (fun _ hα ↦ tendsto_measureReal_abs_pHat_inv_sub_ge μ hp k hα)
              (fun _ hα ↦ tendsto_measureReal_abs_pHat_inv_sub_ge μ hp k hα) hη) hσ) hτ)
      (fun _ hτ ↦ by
        simp_rw [mul_comm (|uSubHat k _|)]
        exact tendsto_measureReal_abs_seq_mul_tendsto_zero (P := P_pi)
          (b := |uStatMean μ (uSubKernel k)|)
          (((tendsto_const_nhds (x := 16 / catProb μ k ^ 3)).div_atTop
            tendsto_natCast_atTop_atTop).congr fun _ ↦ by ring)
          (fun _ hη ↦ tendsto_measureReal_abs_abs_uSubHat_sub_abs_ge μ hX2 k hη) hτ) hδ
  have hC1_lim {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (P_pi n).real {z | δ ≤ |jelDiffC1 μ k z|}) atTop (𝓝 0) := by
    simp_rw [jelDiffC1]
    refine tendsto_measureReal_abs_add_ge (P := P_pi)
      (Y := fun n _ ↦ 8 / ((n : ℝ) * catProb μ k ^ 2))
      (fun _ hτ ↦ (tendsto_measureReal_abs_pHat_inv_sub_ge μ hp k hτ).congr fun n ↦
        congrArg (P_pi n).real <| Set.ext fun z ↦ by simp only [Set.mem_ofPred_eq, abs_abs])
      (fun τ hτ ↦ ?_) hδ
    have hdiv := (tendsto_const_nhds (x := 8 / catProb μ k ^ 2)).div_atTop
      tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiv τ hτ
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hlt : |8 / ((n : ℝ) * catProb μ k ^ 2)| < τ := by
      simpa only [Real.dist_eq, sub_zero, div_div, mul_comm (catProb μ k ^ 2) (n : ℝ)] using hN n hn
    have hemp : {_z : Fin (n + 1) → ℝ × Fin R | τ ≤ |8 / ((n : ℝ) * catProb μ k ^ 2)|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hlt h
    rw [hemp, measureReal_empty]
  have hWk_lim {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n : ℕ ↦ (P_pi n).real {z | δ ≤
      |(2 * jelSubAvgSq μ k z + 2 * uStatMean μ (uSubKernel k) ^ 2) -
        (2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) + 2 * uStatMean μ (uSubKernel k) ^ 2)|})
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun z hz ↦ ?_)
      (tendsto_measureReal_abs_avg_jackknifePseudoValue_uSub_sq_ge μ hX2 k (half_pos hδ))
    simp only [Set.mem_ofPred_eq, jelSubAvgSq_def] at hz ⊢
    rw [show 2 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2) +
        2 * uStatMean μ (uSubKernel k) ^ 2 - (2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) +
          2 * uStatMean μ (uSubKernel k) ^ 2) =
      2 * ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2) -
        4 * Var[uStatProj1 μ (uSubKernel k); μ]) by ring, abs_mul, abs_of_pos two_pos] at hz
    linarith
  simp_rw [jelDiffK]
  exact tendsto_measureReal_abs_add_ge (P := P_pi)
    (fun _ hτ ↦ tendsto_measureReal_abs_const_mul_ge (P := P_pi) 2
      (fun _ hδ ↦ tendsto_measureReal_abs_sq_zero (P := P_pi) (fun _ hσ ↦ hC0_lim hσ) hδ) hτ)
    (fun _ hτ ↦ tendsto_measureReal_abs_const_mul_ge (P := P_pi) 2 (fun _ hη ↦ by
      simpa only [zero_mul, sub_zero] using tendsto_measureReal_abs_mul_tendsto_zero (P := P_pi)
        (a := (0 : ℝ))
        (b := 2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) + 2 * uStatMean μ (uSubKernel k) ^ 2)
        (fun _ hσ ↦ by simpa only [sub_zero] using
          tendsto_measureReal_abs_sq_zero (P := P_pi) (fun _ hδ ↦ hC1_lim hδ) hσ)
        (fun _ hδ ↦ hWk_lim hδ) hη) hτ) hγ

/-- Average squared difference between `jelPseudoValue (cmUnivariate μ)` and `jelLinearPseudo μ`
converges to $0$ in probability when $X \in L^2(\mu)$ and $p_k > 0$ for all $k$. -/
theorem tendsto_measureReal_abs_avg_jelPseudoValue_sub_jelLinearPseudo_sq_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelPseudoValue (cmUnivariate μ) z i - jelLinearPseudo μ z i) ^ 2})
      atTop (𝓝 0) := by
  let P_pi (n : ℕ) : Measure (Fin (n + 1) → ℝ × Fin R) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hB_lim : Tendsto (fun n : ℕ ↦ (P_pi n).real
      {z | ε ≤ (R : ℝ) * ∑ k : Fin R, jelDiffK μ k z}) atTop (𝓝 0) :=
    (tendsto_measureReal_abs_const_mul_ge (P := P_pi) (R : ℝ)
      (fun _ hδ ↦ tendsto_measureReal_abs_finsetSum_ge (P := P_pi) Finset.univ
        (fun k _ _ hγ ↦ tendsto_measureReal_abs_jelDiffK_zero μ hX2 hp k hγ) hδ) hε).congr
      fun n ↦ congrArg (P_pi n).real <| Set.ext fun z ↦ by
        have hjk (k : Fin R) : 0 ≤ jelDiffK μ k z := by
          have hs : 0 ≤ jelSubAvgSq μ k z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp [jelDiffK]; positivity
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ hjk k))]
  obtain ⟨N₀, _, hN₀_b⟩ := exists_nat_pHat_threshold μ hp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (tendsto_measureReal_pHat_bad_event μ hp).add hB_lim)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P_pi n) _ _)
  intro z hz; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hz ⊢
  by_cases hbad : ∃ k : Fin R, catProb μ k / 2 ≤ |pHat k z - catProb μ k|
  · exact Or.inl hbad
  · push Not at hbad; refine Or.inr (hz.trans ?_)
    have hgood (k : Fin R) := fun i : Fin (n + 1) ↦
      pHat_removeNth_lower_of_good (by omega) (catProb μ k) (hp k) (hN₀_b n hn k) (hbad k) i
    have hpt (i : Fin (n + 1)) : (jelPseudoValue (cmUnivariate μ) z i - jelLinearPseudo μ z i) ^ 2 ≤
        (R : ℝ) * ∑ k : Fin R, (2 * (jelDiffC0 μ k z) ^ 2 + 2 * (jelDiffC1 μ k z) ^ 2 *
          (2 * (jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
            uStatMean μ (uSubKernel k)) ^ 2 + 2 * uStatMean μ (uSubKernel k) ^ 2)) := by
      have hdiff_i : jelPseudoValue (cmUnivariate μ) z i - jelLinearPseudo μ z i =
          -∑ k : Fin R, jelDiffTerm μ k z i := by
        simp only [jelPseudoValue_def, jackknifePseudoValue_def, jackknifeReplicate_apply,
          jelEstEq_def, cmHat_def, cmUnivariate_eq_sub_sum μ hX2, jelLinearPseudo_def, jelDiffTerm,
          smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        push_cast; simp_rw [add_mul, Finset.sum_add_distrib]; ring
      rw [hdiff_i, neg_sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ jelDiffTerm μ k z i)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        jelPseudoValue_sub_jelLinearPseudo_k_sq_le (by omega) μ k z i (hp k) (hgood k 0).1
          (hgood k i).2) (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    refine congrArg ((R : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [jelDiffK, jelSubAvgSq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma empLikMean_jelPseudoValue_sub_jelEstEq_eq {n R : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (hpz : ∀ k : Fin R, pHat k z ≠ 0)
    (hp_rm : ∀ (i : Fin (n + 1)) (k : Fin R), pHat k (i.removeNth z) ≠ 0) :
    empLikMean (jelPseudoValue θ z) - jelEstEq θ z =
      ∑ k : Fin R, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ((uSubHat k z - jackknifePseudoValue (uSubHat k) (uSubHat k) z i) *
            ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) /
              ((n : ℝ) * pHat k (i.removeNth z) * pHat k z) +
          uSubHat k z * ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) ^ 2 /
            ((n : ℝ) * pHat k (i.removeNth z) * pHat k z ^ 2)) := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmean_sub : empLikMean (jelPseudoValue θ z) - jelEstEq θ z =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ((n : ℝ) * (uHat z - uHat (i.removeNth z)) + ∑ k : Fin R, (n : ℝ) *
          (uSubHat k (i.removeNth z) / pHat k (i.removeNth z) - uSubHat k z / pHat k z)) := by
    rw [empLikMean_def, Fintype.card_fin, show jelEstEq θ z =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), jelEstEq θ z by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul], ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [jelPseudoValue_def, jackknifePseudoValue_def, jackknifeReplicate_apply,
      jelEstEq_def, cmHat_def, smul_eq_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    push_cast; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hu_zero : ∑ i : Fin (n + 1), (n : ℝ) * (uHat z - uHat (i.removeNth z)) = 0 := by
    simp_rw [uHat_def, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_removeNth_orderedUStatistic hn (@uKernel R) z, sub_self, mul_zero]
  rw [hmean_sub, Finset.sum_add_distrib, hu_zero, zero_add, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·) ?_
  have husub_sum : ∑ i : Fin (n + 1), (uSubHat k (i.removeNth z) - uSubHat k z) = 0 := by
    simp_rw [uSubHat_def]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_removeNth_orderedUStatistic hn (@uSubKernel R k) z,
      sub_self]
  have hp_sum : ∑ i : Fin (n + 1), (pHat k (i.removeNth z) - pHat k z) = 0 := by
    have hjm := jackknifeMean_sampleMean (by omega : 1 ≤ n)
      (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) z
    simp only [jackknifeMean_def, jackknifeReplicate_apply, smul_eq_mul] at hjm
    have hjm' : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), pHat k (i.removeNth z) = pHat k z := by
      simpa only [pHat_def] using hjm
    have hm := congrArg (((n + 1 : ℕ) : ℝ) * ·) hjm'
    rw [mul_inv_cancel_left₀ hn1_ne] at hm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hm, sub_self]
  have hlin0 : ∑ i : Fin (n + 1), ((n : ℝ) * (uSubHat k (i.removeNth z) - uSubHat k z) /
      pHat k z - (uSubHat k z / pHat k z ^ 2) *
        ((n : ℝ) * (pHat k (i.removeNth z) - pHat k z))) = 0 := by
    simp_rw [Finset.sum_sub_distrib, div_eq_mul_inv, mul_comm ((n : ℝ) * _) (pHat k z)⁻¹,
      ← mul_assoc (pHat k z)⁻¹, ← mul_assoc _ (n : ℝ), ← Finset.mul_sum, husub_sum, hp_sum,
      mul_zero, sub_zero]
  conv_lhs => rw [← sub_zero (∑ i : Fin (n + 1), _), ← hlin0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul, smul_eq_mul,
    show (if (z i).2 = k then (1 : ℝ) else 0) =
      ((n + 1 : ℕ) : ℝ) * pHat k z - (n : ℝ) * pHat k (i.removeNth z) by
      have hsucc := succ_mul_pHat_eq_add_mul_pHat_removeNth k z i; push_cast at hsucc ⊢; linarith]
  push_cast; field_simp [hpz k, hp_rm i k, (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]; ring

/-- The scaled difference
$\sqrt{n + 1}\,|\mathrm{empLikMean}(\widehat{V}(\theta)) - S_{n+1}(\theta)|$
converges to $0$ in probability when $X \in L^2(\mu)$ and $p_k > 0$ for all $k$. -/
theorem tendsto_measureReal_abs_sqrt_mul_empLikMean_jelPseudoValue_sub_jelEstEq_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ √((n + 1 : ℕ) : ℝ) *
          |empLikMean (jelPseudoValue (cmUnivariate μ) z) - jelEstEq (cmUnivariate μ) z|})
      atTop (𝓝 0) := by
  let P_pi (n : ℕ) : Measure (Fin (n + 1) → ℝ × Fin R) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let a (k : Fin R) : ℝ := uStatMean μ (uSubKernel k); let b (k : Fin R) : ℝ := catProb μ k
  let c (k : Fin R) : ℝ := (8 / b k ^ 2) * (2 * |a k| + 1 +
    4 * Var[uStatProj1 μ (uSubKernel k); μ]) + (16 / b k ^ 3) * |a k|
  have hsqrt_div_n : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_const_nhds (x := √2)).div_atTop tendsto_sqrt_natCast_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    calc √((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ √(2 * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) hn_pos.le
      _ = (√2 * √(n : ℝ)) / (n : ℝ) := by rw [Real.sqrt_mul zero_le_two]
      _ = √2 / √(n : ℝ) := by
          rw [div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', mul_assoc,
            Real.mul_self_sqrt hn_pos.le]
  have hG_lim (k : Fin R) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (P_pi n).real {z | δ ≤ |jelMeanErrK μ k z - c k|}) atTop (𝓝 0) := by
    simp_rw [show ∀ (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R), jelMeanErrK μ k z - c k =
        (8 / b k ^ 2) * ((|uSubHat k z| - |a k|) + (jelSubAvgSq μ k z -
          4 * Var[uStatProj1 μ (uSubKernel k); μ])) + (16 / b k ^ 3) * (|uSubHat k z| - |a k|)
      from fun _ _ ↦ by dsimp [jelMeanErrK, a, b, c]; ring]
    exact tendsto_measureReal_abs_add_ge (P := P_pi)
      (fun _ hτ ↦ tendsto_measureReal_abs_const_mul_ge (P := P_pi) (8 / b k ^ 2) (fun _ hγ ↦
        tendsto_measureReal_abs_add_ge (P := P_pi)
          (fun _ hη ↦ tendsto_measureReal_abs_abs_uSubHat_sub_abs_ge μ hX2 k hη)
          (fun _ hη ↦
            tendsto_measureReal_abs_avg_jackknifePseudoValue_uSub_sq_ge μ hX2 k hη) hγ) hτ)
      (fun _ hτ ↦ tendsto_measureReal_abs_const_mul_ge (P := P_pi) (16 / b k ^ 3)
        (fun _ hη ↦ tendsto_measureReal_abs_abs_uSubHat_sub_abs_ge μ hX2 k hη) hτ) hδ
  have hsum_lim := tendsto_measureReal_abs_seq_mul_tendsto_zero (P := P_pi)
    (A := fun _ z ↦ ∑ k : Fin R, jelMeanErrK μ k z) (b := ∑ k : Fin R, c k) hsqrt_div_n
    (fun _ hδ ↦ (tendsto_measureReal_abs_finsetSum_ge (P := P_pi) Finset.univ
      (fun k _ _ hγ ↦ hG_lim k hγ) hδ).congr fun n ↦
        congrArg (P_pi n).real <| Set.ext fun z ↦ by
          simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib])
    hε
  obtain ⟨N₀, hN₀_2, hN₀_b⟩ := exists_nat_pHat_threshold μ hp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (tendsto_measureReal_pHat_bad_event μ hp).add hsum_lim)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P_pi n) _ _)
  intro z hz; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hz ⊢
  by_cases hbad : ∃ k : Fin R, b k / 2 ≤ |pHat k z - b k|
  · exact Or.inl hbad
  · push Not at hbad; refine Or.inr (hz.trans ?_)
    have hn2 : 2 ≤ n := le_trans hN₀_2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlow (k : Fin R) (i : Fin (n + 1)) :=
      pHat_removeNth_lower_of_good (by omega) (b k) (hp k) (hN₀_b n hn k) (hbad k) i
    have hterm_le (k : Fin R) : |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((uSubHat k z - jackknifePseudoValue (uSubHat k) (uSubHat k) z i) *
              ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) /
                ((n : ℝ) * pHat k (i.removeNth z) * pHat k z) +
            uSubHat k z * ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) ^ 2 /
              ((n : ℝ) * pHat k (i.removeNth z) * pHat k z ^ 2))| ≤
          (n : ℝ)⁻¹ * jelMeanErrK μ k z := by
      have hpt_i (i : Fin (n + 1)) :
          |(uSubHat k z - jackknifePseudoValue (uSubHat k) (uSubHat k) z i) *
              ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) /
                ((n : ℝ) * pHat k (i.removeNth z) * pHat k z) +
            uSubHat k z * ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) ^ 2 /
              ((n : ℝ) * pHat k (i.removeNth z) * pHat k z ^ 2)| ≤
            (n : ℝ)⁻¹ * ((8 / b k ^ 2) * (|uSubHat k z| + |a k| + 1 +
              (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k) ^ 2) +
              (16 / b k ^ 3) * |uSubHat k z|) := by
        have hB1 := (hlow k i).1; have hB0 := (hlow k i).2
        have hB1_pos : 0 < pHat k z := lt_trans (half_pos (hp k)) hB1
        have hB0_pos : 0 < pHat k (i.removeNth z) :=
          lt_of_lt_of_le (div_pos (hp k) (by norm_num)) hB0
        obtain ⟨hinv_p, hrat_p⟩ := inv_mul_pHat_prod_le (n := n) (by omega) (hp k) hB1 hB0
        have hIB := pHat_ind_sub_abs_le_one k z i
        have hdiff : |uSubHat k z - jackknifePseudoValue (uSubHat k) (uSubHat k) z i| ≤
            |uSubHat k z| + |a k| + 1 +
              (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k) ^ 2 := by
          have htri := abs_sub_le (uSubHat k z) (a k)
            (jackknifePseudoValue (uSubHat k) (uSubHat k) z i)
          have h1 := abs_sub (uSubHat k z) (a k)
          have h2 : |a k - jackknifePseudoValue (uSubHat k) (uSubHat k) z i| ≤
              1 + (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k) ^ 2 := by
            rw [abs_sub_comm]
            have hnn := abs_nonneg (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k)
            have hsq := sq_nonneg (|jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k| - 1)
            rw [sub_sq, sq_abs] at hsq
            linarith
          linarith
        have h1 : |(uSubHat k z - jackknifePseudoValue (uSubHat k) (uSubHat k) z i) *
            ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) /
              ((n : ℝ) * pHat k (i.removeNth z) * pHat k z)| ≤
            (n : ℝ)⁻¹ * ((8 / b k ^ 2) * (|uSubHat k z| + |a k| + 1 +
              (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - a k) ^ 2)) := by
          rw [div_eq_mul_inv, abs_mul, abs_mul, abs_inv,
            abs_of_pos (mul_pos (mul_pos hn_pos hB0_pos) hB1_pos)]
          exact (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hIB).trans hdiff)
            hinv_p (inv_nonneg.mpr (by positivity)) (by positivity)).trans_eq (by ring)
        have h2 : |uSubHat k z * ((if (z i).2 = k then (1 : ℝ) else 0) - pHat k z) ^ 2 /
            ((n : ℝ) * pHat k (i.removeNth z) * pHat k z ^ 2)| ≤
            (n : ℝ)⁻¹ * ((16 / b k ^ 3) * |uSubHat k z|) := by
          rw [div_eq_mul_inv, abs_mul, abs_mul, abs_sq, abs_inv,
            abs_of_pos (mul_pos (mul_pos hn_pos hB0_pos) (sq_pos_of_pos hB1_pos))]
          exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _)
            (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hIB)) hrat_p
              (inv_nonneg.mpr (by positivity)) (abs_nonneg _)).trans_eq (by ring)
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (mul_add _ _ _).symm)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hpt_i i)) (inv_nonneg.mpr hn1_pos.le)).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [jelMeanErrK, jelSubAvgSq, a, b]; field_simp [hn1_pos.ne', hn_pos.ne', (hp k).ne']
    have hmean_le : |empLikMean (jelPseudoValue (cmUnivariate μ) z) - jelEstEq (cmUnivariate μ) z| ≤
        (n : ℝ)⁻¹ * ∑ k : Fin R, jelMeanErrK μ k z := by
      rw [empLikMean_jelPseudoValue_sub_jelEstEq_eq hn2 _ z
        (fun k ↦ (lt_trans (half_pos (hp k)) (hlow k 0).1).ne')
        (fun i k ↦ (lt_of_lt_of_le (div_pos (hp k) (by norm_num)) (hlow k i).2).ne')]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq
        (Finset.mul_sum _ _ _).symm)
    have hG_nn : 0 ≤ ∑ k : Fin R, jelMeanErrK μ k z := Finset.sum_nonneg fun k _ ↦ by
      have hp_nn := (hp k).le
      have hss : 0 ≤ jelSubAvgSq μ k z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp [jelMeanErrK]; positivity
    exact ((mul_le_mul_of_nonneg_left hmean_le (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc, div_eq_mul_inv])).trans_eq
      (abs_of_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hn_pos.le) hG_nn)).symm

/-- **Unconditional Plug-In JEL Wilks Theorem (`main.tex`, `thm_jelci`)**: when $X \in L^2(\mu)$,
every category probability $p_k > 0$, and the true plug-in asymptotic variance satisfies
$0 < \sigma_{\mathrm{plug}}^2 = \mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$, the
delete-one plug-in JEL Wilks statistic $-2 \log R(\mathrm{CM})$ converges in distribution under
$\mu^{\otimes (n + 1)}$ to any $\chi^2_1$-distributed random variable $W$. -/
theorem tendstoInDistribution_jelWilksStat {Ω'' : Type*} [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure 1) P'') {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (hσ : 0 < cmPlugInVar μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ jelWilksStat (cmUnivariate μ) z)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  let θ := cmUnivariate μ; let σSq := cmPlugInVar μ
  let V : (n : ℕ) → (Fin (n + 1) → ℝ × Fin R) → Fin (n + 1) → ℝ := fun _ z i ↦ jelPseudoValue θ z i
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨σSq, hσ.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hbase := tendstoInDistribution_cmHat_deltaMethod μ hX2 hp
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ √((n + 1 : ℕ) : ℝ) * jelEstEq θ z)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (gaussianReal 0 ⟨σSq, hσ.le⟩) :=
    ⟨fun n ↦ hbase.forall_aemeasurable (n + 1), hbase.aemeasurable_limit,
      hbase.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hclt : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n z))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (gaussianReal 0 ⟨σSq, hσ.le⟩) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hclt_base
      (fun n ↦ (measurable_const.mul (measurable_empLikMean.comp
        (measurable_pi_iff.mpr (measurable_jelPseudoValue θ)))).aemeasurable)
      fun _ hε ↦ (tendsto_measureReal_abs_sqrt_mul_empLikMean_jelPseudoValue_sub_jelEstEq_ge
        μ hX2 hp hε).congr fun n ↦
          congrArg (Measure.pi fun _ : Fin (n + 1) ↦ μ).real <| Set.ext fun z ↦ by
            simp only [Set.mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _), V, θ]
  have havg_sq : ∀ δ > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {z | δ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        (V n z i - jelLinearPseudo μ z i) ^ 2}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_abs_avg_jelPseudoValue_sub_jelLinearPseudo_sq_ge μ hX2 hp hδ
  exact tendstoInDistribution_empLikWilksStat hσ
    (fun _ i ↦ (measurable_jelPseudoValue θ i).aemeasurable) HasLaw.id hW hclt
    (fun _ hε ↦ tendsto_measureReal_abs_empLikSecondMoment_sub_ge_of_avg_sq hσ.le
      (fun _ hδ ↦ tendsto_measureReal_abs_empLikSecondMoment_jelLinearPseudo_ge μ hX2 hδ)
      havg_sq hε)
    (fun _ hε ↦ tendsto_measureReal_exists_abs_eval_ge_sqrt_of_avg_sq
      (fun _ hδ ↦ tendsto_measureReal_exists_abs_jelLinearPseudo_ge_sqrt μ hX2 hδ) havg_sq hε)

end PlugInWilks

end Papers.arxiv_2610_34932
