module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20821.LinearizingKernel

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Asymptotic Normality of Empirical Ball-Codifference

Lean 4 formalization (under standard Lean axioms) of Assumption `\label{ass:main}`, Theorem
`\label{thm:asymptotic_normality}` (`\eqref{eq:asymptotic_normality}`), the Appendix B
$V$-statistic and Hájek projection linearizations, the degenerate
zero-variance limit, and a concrete positive-variance intended-domain witness from Mohsen Rezapour
and Vahed Maroufy, *Ball-Codifference Screening for Heavy-Tailed Predictors*
(`arXiv:2607.20821v1`), inside `namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.integral_sum_sq_empBallVec_sub_popBallVec_le_of_pi`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_sqrt_empBallCodiffSq_sub_empVFunctional`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_sqrt_empBallCodiffSq_sub_uStatHajekProj`:
  leave-two-out $O(n^{-1})$ $L^2$ concentration bound and $o_p(1)$ $V$-statistic and Hájek
  projection linearizations (`\eqref{eq:Phi_delta_app}`, `\eqref{eq:Hoeffding_app}`).
* `Papers.arxiv_2607_20821.tendstoInDistribution_empBallCodiffSq_pi`,
  `Papers.arxiv_2607_20821.tendstoInDistribution_empBallCodiffSq`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_abs_sqrt_empBallCodiffSq_sub_ge_of_var_zero`:
  product-space and general i.i.d. central limit theorems and
  degenerate zero-variance convergence in probability.
* `Papers.arxiv_2607_20821.ballCodiffSq_twoPoint_zero_halfPi`,
  `Papers.arxiv_2607_20821.ballCodiffAsymptoticVar_twoPoint_zero_halfPi`,
  `Papers.arxiv_2607_20821.exists_ballCodiffSq_asymptotic_normality_pos_var_witness`: exact
  intended-domain witness with $\mathrm{BCodif}_s^2(F_0) = 1 / 64 > 0$ and
  $\sigma_{\mathrm{BCodif}}^2(F_0) = 1 / 1024 > 0$.

## Source correspondence

* `ball_codifference.tex`: Section 4 (`\label{ass:main}`, `\eqref{eq:asymptotic_normality}`) and
  Appendix B
  (`\label{app:proof_clt}`, Steps 2–3, `\eqref{eq:Phi_delta_app}`, `\eqref{eq:Hoeffding_app}`).

## Formalization Notes

See `Papers/arxiv_2607_20821/DenominatorSupport.lean`,
`Papers/arxiv_2607_20821/TrimmedEstimator.lean`, and
`Papers/arxiv_2607_20821/TrimmingDivergence.lean` for the finite-support consequence of
`\label{ass:main}`(iii), non-polynomiality of `ballCodiffSq`, and trimmed-estimator rates.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Main Theorem: Asymptotic Normality -/

@[elab_as_elim]
private lemma fin_six_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (c : Fin 6) : P c := by
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · omega

private lemma sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ c : Fin 6, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]; rfl

section AsymptoticNormalityMain

private noncomputable abbrev empScore {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  empBallCodiffSq (fun k ↦ (z k).1) (fun k ↦ (z k).2)

private lemma measurable_empBallVec (n : ℕ) (i j : Fin n) (c : Fin 6) :
    Measurable fun z : Fin n → ℝ × ℝ ↦ empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c := by
  have heq : (fun z : Fin n → ℝ × ℝ ↦ empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c) =
      fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, atomBallVec (z i) (z j) (z k) c :=
    funext fun z ↦ (avg_atomBallVec_eq_empBallVec _ _ i j c).symm
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_atomBallVec_comp (measurable_pi_apply i) (measurable_pi_apply j)
      (measurable_pi_apply k) c)

private lemma measurable_empScore (n : ℕ) : Measurable (empScore (n := n)) := by
  have heq : (empScore (n := n)) = fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 *
      ∑ i : Fin n, ∑ j : Fin n,
        psiBallCodiff (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) :=
    funext fun z ↦ empBallCodiffSq_eq_avg_psiBallCodiff _ _
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_psiBallCodiff.comp (measurable_pi_iff.mpr fun c ↦ measurable_empBallVec n i j c))

private lemma measurable_sq_empBallVec_sub_popBallVec (F : Measure (ℝ × ℝ))
    [IsFiniteMeasure F] (n : ℕ) (i j : Fin n) (c : Fin 6) :
    Measurable fun z : Fin n → ℝ × ℝ ↦
      (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
        popBallVec F (z i) (z j) c) ^ 2 :=
  ((measurable_empBallVec n i j c).sub
    ((measurable_popBallVec_apply F c).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))).pow_const 2

private lemma sq_empBallVec_sub_popBallVec_le_four (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] {n : ℕ} (z : Fin n → ℝ × ℝ) (i j : Fin n) (c : Fin 6) :
    (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
      popBallVec F (z i) (z j) c) ^ 2 ≤ 4 := by
  have ha : |empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
      popBallVec F (z i) (z j) c| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [abs_empBallVec_le_one (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c,
        abs_popBallVec_le_one F (z i) (z j) c])
  have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hp; exact hp.trans_eq (by norm_num)

private lemma measureReal_not_forall_mem_support_eq_zero (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ F).real {z : Fin n → ℝ × ℝ | ¬ ∀ k : Fin n, z k ∈ F.support} =
      0 := by
  rw [measureReal_def, ae_iff.mp (ae_forall_mem_support_pi F n)]; simp

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration bound for the $6$-coordinate empirical ball vector
`empBallVec` around `popBallVec F` under $F^{\otimes n}$ for $n \ge 3$. -/
theorem integral_sum_sq_empBallVec_sub_popBallVec_le_of_pi
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ∑ c : Fin 6,
          (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
            popBallVec F (z i) (z j) c) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      15 / (2 * ((n - 2 : ℕ) : ℝ)) + 120 / (n : ℝ) ^ 2 := by
  let πn := Measure.pi fun _ : Fin n ↦ F
  let T (c : Fin 6) (z : Fin n → ℝ × ℝ) : ℝ :=
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c - popBallVec F (z i) (z j) c) ^ 2
  have hT_int (c : Fin 6) : Integrable (T c) πn := by
    have hm : Measurable (T c) := measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_sq_empBallVec_sub_popBallVec F n i j c)
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun z ↦ ?_)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    calc T c z ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, ∑ _j : Fin n, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            sq_empBallVec_sub_popBallVec_le_four F z i j c) (sq_nonneg _)
      _ = 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnpos.ne']
  have heq : (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ∑ c : Fin 6, (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
          popBallVec F (z i) (z j) c) ^ 2) = fun z : Fin n → ℝ × ℝ ↦ ∑ c : Fin 6, T c z := by
    funext z; dsimp only [T]; simp_rw [Finset.mul_sum]
    have hswap (i : Fin n) :
        ∑ j : Fin n, ∑ c : Fin 6, (n : ℝ)⁻¹ ^ 2 *
          (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c - popBallVec F (z i) (z j) c) ^ 2 =
        ∑ c : Fin 6, ∑ j : Fin n, (n : ℝ)⁻¹ ^ 2 *
          (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c - popBallVec F (z i) (z j) c) ^ 2 :=
      Finset.sum_comm
    simp_rw [hswap]; exact Finset.sum_comm
  rw [heq, integral_finsetSum Finset.univ (fun c _ ↦ hT_int c),
    sum_fin_six (f := fun c : Fin 6 ↦ ∫ z, T c z ∂πn)]
  have h0 : ∫ z, T 0 z ∂πn ≤ 1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_zero, popBallVec_zero] using
      integral_sq_empDeltaXY_sub_piBall_le_of_pi F hn
  have h1 : ∫ z, T 1 z ∂πn ≤ 1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_one, popBallVec_one] using
      integral_sq_empDeltaX_sub_piBallX_le_of_pi F hn
  have h2 : ∫ z, T 2 z ∂πn ≤ 1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_two, popBallVec_two] using
      integral_sq_empDeltaY_sub_piBallY_le_of_pi F hn
  have h3 : ∫ z, T 3 z ∂πn ≤ 2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_three, popBallVec_three] using
      integral_sq_empC1_sub_le_of_pi F hn
  have h4 : ∫ z, T 4 z ∂πn ≤ 2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_four, popBallVec_four] using
      integral_sq_empC2_sub_le_of_pi F hn
  have h5 : ∫ z, T 5 z ∂πn ≤ 2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
    simpa only [T, πn, empBallVec_five, popBallVec_five] using
      integral_sq_empC3_sub_le_of_pi F hn
  have hcomb : 3 * (1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2) +
      3 * (2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2) =
      15 / (2 * ((n - 2 : ℕ) : ℝ)) + 120 / (n : ℝ) ^ 2 := by ring
  linarith

private def finThreeFunEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ (Fin n × Fin n) × Fin n where
  toFun ι := ((ι 0, ι 1), ι 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv ι := by funext m; fin_cases m <;> rfl
  right_inv _ := rfl

private lemma empVFunctional_ballCodiffLinearKernel_eq (F : Measure (ℝ × ℝ)) {n : ℕ}
    (z : Fin n → ℝ × ℝ) (hpos : ∀ i j : Fin n, 0 < piBall F (z i) (z j)) :
    empVFunctional 3 n (ballCodiffLinearKernel F) z =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (psiBallCodiff (popBallVec F (z i) (z j)) +
          ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (z i) (z j)) c *
            (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
              popBallVec F (z i) (z j) c)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [empVFunctional_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empVFunctional_def]
  have hsum_reindex : ∑ ι : Fin 3 → Fin n, ballCodiffLinearKernel F (z ∘ ι) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ballCodiffLinearKernel F ![z i, z j, z k] := by
    rw [← Equiv.sum_comp (finThreeFunEquiv n).symm
      (fun ι : Fin 3 → Fin n ↦ ballCodiffLinearKernel F (z ∘ ι)),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ congrArg (ballCodiffLinearKernel F)
        (funext fun m ↦ by dsimp [finThreeFunEquiv]; fin_cases m <;> rfl)
  have hinner (i j : Fin n) :
      (n : ℝ)⁻¹ * ∑ k : Fin n, ballCodiffLinearKernel F ![z i, z j, z k] =
        psiBallCodiff (popBallVec F (z i) (z j)) +
          ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (z i) (z j)) c *
            (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
              popBallVec F (z i) (z j) c) := by
    have hk (k : Fin n) : ballCodiffLinearKernel F ![z i, z j, z k] =
        psiBallCodiff (popBallVec F (z i) (z j)) +
          ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (z i) (z j)) c *
            (atomBallVec (z i) (z j) (z k) c - popBallVec F (z i) (z j) c) := by
      have h0 : (![z i, z j, z k] : Fin 3 → ℝ × ℝ) 0 = z i := rfl
      have h1 : (![z i, z j, z k] : Fin 3 → ℝ × ℝ) 1 = z j := rfl
      have h2 : (![z i, z j, z k] : Fin 3 → ℝ × ℝ) 2 = z k := rfl
      rw [ballCodiffLinearKernel_def, h0, h1, h2, ite_eq_right (hpos i j).ne']
    simp_rw [hk, Finset.sum_add_distrib, mul_add]; congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn_pos.ne']
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have havg := avg_atomBallVec_eq_empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_sub,
        mul_left_comm (n : ℝ)⁻¹ _ (∑ _ : Fin n, _), havg]
      field_simp [hn_pos.ne']
  rw [hsum_reindex]
  calc ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ballCodiffLinearKernel F ![z i, z j, z k]
      = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ballCodiffLinearKernel F ![z i, z j, z k]) := by
        rw [← inv_pow, show (n : ℝ)⁻¹ ^ 3 = (n : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹ by ring, mul_assoc]
        congr 1; simp_rw [Finset.mul_sum]
    _ = _ := by simp_rw [hinner]

/-- **$o_p(1)$ $V$-statistic linearization (`\eqref{eq:Phi_delta_app}`)**: under
`[IsProbabilityMeasure F]`, `0 < π₀`, `∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2`, and
`IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)`, the $\sqrt{n}$-scaled difference between
$\widehat{\mathrm{BCodif}}_s^2(X, Y)$ and $V_{g_F}(F_n)$ converges to $0$ in probability. -/
theorem tendsto_measureReal_sqrt_empBallCodiffSq_sub_empVFunctional
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real
      {z : Fin n → ℝ × ℝ | ε ≤
        |√(n : ℝ) * (empBallCodiffSq (fun k ↦ (z k).1) (fun k ↦ (z k).2) - ballCodiffSq F) -
          √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)|})
      atTop (𝓝 0) := by
  let η : ℝ := π₀ / 2; have hη : 0 < η := half_pos hπ₀
  let C : ℝ := 128 * η⁻¹ ^ 5; have hC_pos : 0 < C := by positivity
  let E₁ (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
    {z | ∃ i j : Fin n, empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < η}
  let E₂ (n : ℕ) : Set (Fin n → ℝ × ℝ) := {z | ¬ ∀ k : Fin n, z k ∈ F.support}
  let Q (n : ℕ) (z : Fin n → ℝ × ℝ) : ℝ :=
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin 6,
      (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c - popBallVec F (z i) (z j) c) ^ 2
  let E₃ (n : ℕ) : Set (Fin n → ℝ × ℝ) := {z | ε / (√(n : ℝ) * C) ≤ Q n z}
  have hsub (n : ℕ) (hn : 1 ≤ n) :
      {z : Fin n → ℝ × ℝ | ε ≤ |√(n : ℝ) * (empScore z - ballCodiffSq F) -
        √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)|} ⊆
      E₁ n ∪ E₂ n ∪ E₃ n := by
    intro z hz
    by_cases h1 : z ∈ E₁ n; · exact Or.inl (Or.inl h1)
    by_cases h2 : z ∈ E₂ n; · exact Or.inl (Or.inr h2)
    refine Or.inr ?_
    simp only [E₁, E₂, Set.mem_ofPred_eq, not_exists, not_lt, not_not] at h1 h2
    have hpi_ge (i j : Fin n) : π₀ ≤ piBall F (z i) (z j) :=
      support_piBall_ge_of_ae_prod F hae (z i) (h2 i) (z j) (h2 j)
    have hdiff_eq : empScore z - empVFunctional 3 n (ballCodiffLinearKernel F) z =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (psiBallCodiff (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) -
            psiBallCodiff (popBallVec F (z i) (z j)) -
            ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (z i) (z j)) c *
              (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
                popBallVec F (z i) (z j) c)) := by
      rw [empScore, empBallCodiffSq_eq_avg_psiBallCodiff,
        empVFunctional_ballCodiffLinearKernel_eq F z fun i j ↦ lt_of_lt_of_le hπ₀ (hpi_ge i j),
        ← mul_sub]
      congr 1; simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have habs_diff :
        |empScore z - empVFunctional 3 n (ballCodiffLinearKernel F) z| ≤ C * Q n z := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hsum : |∑ i : Fin n, ∑ j : Fin n,
            (psiBallCodiff (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) -
              psiBallCodiff (popBallVec F (z i) (z j)) -
              ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (z i) (z j)) c *
                (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
                  popBallVec F (z i) (z j) c))| ≤
          ∑ i : Fin n, ∑ j : Fin n, C * ∑ c : Fin 6,
            (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
              popBallVec F (z i) (z j) c) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            abs_psiBallCodiff_sub_linear_le hη (by rw [empBallVec_zero]; exact h1 i j)
              (by rw [popBallVec_zero]; dsimp only [η]; linarith [hpi_ge i j, hπ₀])
              (abs_empBallVec_le_one _ _ i j) (abs_popBallVec_le_one F (z i) (z j))))
      calc (n : ℝ)⁻¹ ^ 2 * |∑ i : Fin n, ∑ j : Fin n, _|
          ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, C * ∑ c : Fin 6,
              (empBallVec (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j c -
                popBallVec F (z i) (z j) c) ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
        _ = C * Q n z := by dsimp only [Q]; simp_rw [← Finset.mul_sum]; ring
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hz' : ε ≤ √(n : ℝ) * |empScore z - empVFunctional 3 n (ballCodiffLinearKernel F) z| := by
      simp only [Set.mem_ofPred_eq] at hz
      have hfac : √(n : ℝ) * (empScore z - ballCodiffSq F) -
          √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F) =
          √(n : ℝ) * (empScore z - empVFunctional 3 n (ballCodiffLinearKernel F) z) := by ring
      rwa [hfac, abs_mul, abs_of_pos hsqrt_pos] at hz
    exact (div_le_iff₀' (mul_pos hsqrt_pos hC_pos)).mpr
      (hz'.trans ((mul_le_mul_of_nonneg_left habs_diff hsqrt_pos.le).trans_eq (by ring)))
  have hQ_nn (n : ℕ) (z : Fin n → ℝ × ℝ) : 0 ≤ Q n z :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQ_int (n : ℕ) : Integrable (Q n) (Measure.pi fun _ : Fin n ↦ F) := by
    have hm : Measurable (Q n) := measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦
        measurable_sq_empBallVec_sub_popBallVec F n i j c)
    refine Integrable.of_bound hm.aestronglyMeasurable 24 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nn n z)]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos; · simp [Q]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    calc Q n z ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, ∑ _j : Fin n, ∑ _c : Fin 6, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun c _ ↦
              sq_empBallVec_sub_popBallVec_le_four F z i j c) (sq_nonneg _)
      _ = 24 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnpos.ne']; ring
  have hE₃_rate : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real (E₃ n)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ ↦ (45 * C / ε) / √(n : ℝ))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have ht_pos : 0 < ε / (√(n : ℝ) * C) := by positivity
    have hreal_mk : (Measure.pi fun _ : Fin n ↦ F).real (E₃ n) ≤
        (∫ z, Q n z ∂(Measure.pi fun _ : Fin n ↦ F)) / (ε / (√(n : ℝ) * C)) :=
      (le_div_iff₀' ht_pos).mpr (by
        simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ (hQ_nn n)) (hQ_int n) (ε / (√(n : ℝ) * C)))
    have h4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hn2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hL2_45 : 15 / (2 * ((n - 2 : ℕ) : ℝ)) + 120 / (n : ℝ) ^ 2 ≤ 45 / (n : ℝ) := by
      have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) hn_pos hn2
      have hb : 120 / (n : ℝ) ^ 2 ≤ 30 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
      have hadd : 15 / (n : ℝ) + 30 / (n : ℝ) = 45 / (n : ℝ) := by ring
      linarith
    refine hreal_mk.trans ?_
    calc (∫ z, Q n z ∂(Measure.pi fun _ : Fin n ↦ F)) / (ε / (√(n : ℝ) * C))
        ≤ (45 / (n : ℝ)) / (ε / (√(n : ℝ) * C)) :=
          div_le_div_of_nonneg_right
            ((integral_sum_sq_empBallVec_sub_popBallVec_le_of_pi F (by omega)).trans hL2_45)
            ht_pos.le
      _ = (45 * C / ε) / √(n : ℝ) := by
          field_simp [hn_pos.ne', hsqrt_pos.ne', hC_pos.ne', hε.ne']
          rw [Real.sq_sqrt hn_pos.le]
  have htend_sum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ F).real (E₁ n) + (Measure.pi fun _ : Fin n ↦ F).real (E₂ n) +
        (Measure.pi fun _ : Fin n ↦ F).real (E₃ n)) atTop (𝓝 0) := by
    rw [← show (0 : ℝ) + 0 + 0 = 0 by norm_num]
    exact ((tendsto_measureReal_exists_empDeltaXY_lt_pi F hπ₀ hae hgc).add
      (tendsto_const_nhds.congr fun n ↦
        (measureReal_not_forall_mem_support_eq_zero F n).symm)).add hE₃_rate
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend_sum
  filter_upwards [eventually_ge_atTop 1] with n hn
  let μn := Measure.pi fun _ : Fin n ↦ F
  have := measureReal_union_le (μ := μn) (E₁ n) (E₂ n)
  have := measureReal_union_le (μ := μn) (E₁ n ∪ E₂ n) (E₃ n)
  exact (measureReal_mono (hsub n hn)).trans (by linarith)

/-- **$o_p(1)$ Hájek projection linearization (`\eqref{eq:Hoeffding_app}`)**: under
`[IsProbabilityMeasure F]`, `0 < π₀`, `∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2`, and
`IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)`,
$\sqrt{n}(\widehat{\mathrm{BCodif}}_s^2(X, Y) - \mathrm{BCodif}_s^2(F) - \hat{U}_n(h_F)) \to 0$
in probability under $F^{\otimes n}$. -/
theorem tendsto_measureReal_sqrt_empBallCodiffSq_sub_uStatHajekProj
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real
      {z : Fin n → ℝ × ℝ | ε ≤
        |√(n : ℝ) * (empBallCodiffSq (fun k ↦ (z k).1) (fun k ↦ (z k).2) - ballCodiffSq F) -
          √(n : ℝ) * uStatHajekProj F (ballCodiffSymmKernel F) z|})
      atTop (𝓝 0) := by
  let g_t := truncBallLinearKernel F π₀; let h_t := symmetrizeKernel g_t
  let M : ℝ := 8 * π₀⁻¹ ^ 2 + 288 * π₀⁻¹ ^ 3
  have hh2 : MemLp h_t 2 (Measure.pi fun _ : Fin 3 ↦ F) :=
    MemLp.of_bound
      (measurable_symmetrizeKernel (measurable_truncBallLinearKernel F π₀)).aestronglyMeasurable M
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_symmetrizeKernel_le (abs_truncBallLinearKernel_le F hπ₀) w)
  have hg_int : Integrable g_t (Measure.pi fun _ : Fin 3 ↦ F) :=
    Integrable.of_bound (measurable_truncBallLinearKernel F π₀).aestronglyMeasurable M
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact abs_truncBallLinearKernel_le F hπ₀ w)
  have hmean_eq : uStatMean F h_t = ballCodiffSq F := by
    rw [uStatMean_def, ← vFunctional_def, vFunctional_symmetrizeKernel hg_int, vFunctional_def,
      ← integral_congr_ae (ae_eq_truncBallLinearKernel F hπ₀ hae), ← vFunctional_def]
    exact vFunctional_ballCodiffLinearKernel_eq F hπ₀ hae
  let E₂ (n : ℕ) : Set (Fin n → ℝ × ℝ) := {z | ¬ ∀ k : Fin n, z k ∈ F.support}
  let A₁ (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
    {z | ε / 3 ≤ |√(n : ℝ) * (empScore z - ballCodiffSq F) -
      √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)|}
  let A₂ (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
    {z | ε / 3 ≤ |√(n : ℝ) * (empVFunctional 3 n g_t z - orderedUStatistic h_t z)|}
  let A₃ (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
    {z | ε / 3 ≤ |√(n : ℝ) * (orderedUStatistic h_t z - uStatMean F h_t - uStatHajekProj F h_t z)|}
  have hA₂_rate : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real (A₂ n)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (2 * M * (2 + 1 : ℝ) ^ 2) / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hr.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))]
      with n hn3 hnε
    rw [Set.eq_empty_of_forall_notMem (s := A₂ n) fun z hz ↦ not_lt_of_ge hz
      ((abs_sqrt_mul_empVFunctional_sub_orderedUStatistic_le (r := 2) hn3
        (abs_truncBallLinearKernel_le F hπ₀) z).trans_lt hnε), measureReal_empty]
  have hsub (n : ℕ) :
      {z : Fin n → ℝ × ℝ | ε ≤ |√(n : ℝ) * (empScore z - ballCodiffSq F) -
        √(n : ℝ) * uStatHajekProj F (ballCodiffSymmKernel F) z|} ⊆
      E₂ n ∪ A₁ n ∪ A₂ n ∪ A₃ n := by
    intro z hz
    by_cases h2 : z ∈ E₂ n; · exact Or.inl (Or.inl (Or.inl h2))
    simp only [E₂, Set.mem_ofPred_eq, not_not] at h2
    have hV_eq : empVFunctional 3 n (ballCodiffLinearKernel F) z = empVFunctional 3 n g_t z := by
      rw [empVFunctional_def, empVFunctional_def]; congr 1
      exact Finset.sum_congr rfl fun ι _ ↦
        (truncBallLinearKernel_eq_of_mem_support F hπ₀ hae (h2 (ι 0)) (h2 (ι 1))).symm
    have hH_eq : uStatHajekProj F (ballCodiffSymmKernel F) z = uStatHajekProj F h_t z := by
      rw [uStatHajekProj_def, uStatHajekProj_def]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ uStatProj1_ballCodiffSymmKernel_eq_trunc F hπ₀ hae (h2 k)
    simp only [Set.mem_ofPred_eq, hH_eq] at hz
    have hsplit : √(n : ℝ) * (empScore z - ballCodiffSq F) - √(n : ℝ) * uStatHajekProj F h_t z =
        (√(n : ℝ) * (empScore z - ballCodiffSq F) -
          √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)) +
        √(n : ℝ) * (empVFunctional 3 n g_t z - orderedUStatistic h_t z) +
        √(n : ℝ) * (orderedUStatistic h_t z - uStatMean F h_t - uStatHajekProj F h_t z) := by
      rw [hV_eq, hmean_eq]; ring
    rw [hsplit] at hz
    have := abs_add_le
      ((√(n : ℝ) * (empScore z - ballCodiffSq F) -
        √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)) +
        √(n : ℝ) * (empVFunctional 3 n g_t z - orderedUStatistic h_t z))
      (√(n : ℝ) * (orderedUStatistic h_t z - uStatMean F h_t - uStatHajekProj F h_t z))
    have := abs_add_le
      (√(n : ℝ) * (empScore z - ballCodiffSq F) -
        √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F))
      (√(n : ℝ) * (empVFunctional 3 n g_t z - orderedUStatistic h_t z))
    by_cases ha1 : z ∈ A₁ n; · exact Or.inl (Or.inl (Or.inr ha1))
    by_cases ha2 : z ∈ A₂ n; · exact Or.inl (Or.inr ha2)
    refine Or.inr ?_
    simp only [A₁, A₂, A₃, Set.mem_ofPred_eq, not_le] at ha1 ha2 hz ⊢; linarith
  have htend_sum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ F).real (E₂ n) + (Measure.pi fun _ : Fin n ↦ F).real (A₁ n) +
        (Measure.pi fun _ : Fin n ↦ F).real (A₂ n) +
        (Measure.pi fun _ : Fin n ↦ F).real (A₃ n)) atTop (𝓝 0) := by
    rw [← show (((0 : ℝ) + 0) + 0) + 0 = 0 by norm_num]
    exact (((tendsto_const_nhds.congr fun n ↦
          (measureReal_not_forall_mem_support_eq_zero F n).symm).add
        (tendsto_measureReal_sqrt_empBallCodiffSq_sub_empVFunctional F hπ₀ hae hgc
          (by positivity : 0 < ε / 3))).add hA₂_rate).add
        (tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge F
          (isSymmetricKernel_symmetrizeKernel g_t) hh2 (by positivity : 0 < ε / 3))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htend_sum
  let μn := Measure.pi fun _ : Fin n ↦ F
  have := measureReal_union_le (μ := μn) (E₂ n) (A₁ n)
  have := measureReal_union_le (μ := μn) (E₂ n ∪ A₁ n) (A₂ n)
  have := measureReal_union_le (μ := μn) (E₂ n ∪ A₁ n ∪ A₂ n) (A₃ n)
  exact (measureReal_mono (hsub n)).trans (by linarith)

/-- **Product-space asymptotic normality**: under `[IsProbabilityMeasure F]`, `0 < π₀`,
`∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2`, and
`IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)`,
$\sqrt{n}(\widehat{\mathrm{BCodif}}_s^2(X, Y) - \mathrm{BCodif}_s^2(F)) \xrightarrow{d}
\mathcal{N}(0, \sigma_{\mathrm{BCodif}}^2(F))$ under $F^{\otimes n}$. -/
theorem tendstoInDistribution_empBallCodiffSq_pi
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
        √(n : ℝ) * (empBallCodiffSq (fun k ↦ (z k).1) (fun k ↦ (z k).2) - ballCodiffSq F))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ F)
      (gaussianReal 0 (NNReal.mk (ballCodiffAsymptoticVar F)
        (ballCodiffAsymptoticVar_nonneg F))) := by
  let g_t := truncBallLinearKernel F π₀
  have hclt_t := tendstoInDistribution_empVFunctional (r := 2) F
    (measurable_truncBallLinearKernel F π₀) (abs_truncBallLinearKernel_le F hπ₀)
  have hvar_eq : NNReal.mk (((2 : ℕ) + 1 : ℝ) ^ 2 *
        Var[uStatProj1 F (symmetrizeKernel (truncBallLinearKernel F π₀)); F])
      (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
      NNReal.mk (ballCodiffAsymptoticVar F) (ballCodiffAsymptoticVar_nonneg F) := by
    ext
    simp only [NNReal.coe_mk]
    rw [ballCodiffAsymptoticVar_eq_trunc F hπ₀ hae]
    norm_num
  rw [hvar_eq] at hclt_t
  have hv_eq : vFunctional 3 g_t F = ballCodiffSq F := by
    rw [vFunctional_def, ← integral_congr_ae (ae_eq_truncBallLinearKernel F hπ₀ hae),
      ← vFunctional_def]
    exact vFunctional_ballCodiffLinearKernel_eq F hπ₀ hae
  have hmeas_seq (n : ℕ) : AEMeasurable (fun z : Fin n → ℝ × ℝ ↦
        √(n : ℝ) * (empScore z - ballCodiffSq F)) (Measure.pi fun _ : Fin n ↦ F) :=
    (measurable_const.mul ((measurable_empScore n).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_t hmeas_seq fun ε hε ↦ ?_
  let E₂ (n : ℕ) : Set (Fin n → ℝ × ℝ) := {z | ¬ ∀ k : Fin n, z k ∈ F.support}
  have hsub (n : ℕ) :
      {z : Fin n → ℝ × ℝ | ε ≤ dist (√(n : ℝ) * (empScore z - ballCodiffSq F))
        (√(n : ℝ) * (empVFunctional 3 n g_t z - vFunctional 3 g_t F))} ⊆
      E₂ n ∪ {z : Fin n → ℝ × ℝ | ε ≤ |√(n : ℝ) * (empScore z - ballCodiffSq F) -
        √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)|} := by
    intro z hz
    by_cases h2 : z ∈ E₂ n; · exact Or.inl h2
    refine Or.inr ?_
    simp only [E₂, Set.mem_ofPred_eq, not_not, Real.dist_eq, hv_eq] at h2 hz ⊢
    have hV_eq : empVFunctional 3 n g_t z = empVFunctional 3 n (ballCodiffLinearKernel F) z := by
      rw [empVFunctional_def, empVFunctional_def]; congr 1
      exact Finset.sum_congr rfl fun ι _ ↦
        truncBallLinearKernel_eq_of_mem_support F hπ₀ hae (h2 (ι 0)) (h2 (ι 1))
    rwa [hV_eq] at hz
  have htend_sum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ F).real (E₂ n) + (Measure.pi fun _ : Fin n ↦ F).real
        {z : Fin n → ℝ × ℝ | ε ≤ |√(n : ℝ) * (empScore z - ballCodiffSq F) -
          √(n : ℝ) * (empVFunctional 3 n (ballCodiffLinearKernel F) z - ballCodiffSq F)|})
      atTop (𝓝 0) := by
    rw [← show (0 : ℝ) + 0 = 0 by norm_num]
    exact (tendsto_const_nhds.congr fun n ↦
        (measureReal_not_forall_mem_support_eq_zero F n).symm).add
      (tendsto_measureReal_sqrt_empBallCodiffSq_sub_empVFunctional F hπ₀ hae hgc hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htend_sum
  exact (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)

private lemma tendstoInDistribution_comp_iid
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (F : Measure α) [IsProbabilityMeasure F]
    {T : (n : ℕ) → (Fin n → α) → E} (hT : ∀ n, Measurable (T n))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hpi : TendstoInDistribution T atTop (id : E → E) (fun n ↦ Measure.pi fun _ : Fin n ↦ F) ν)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {W : (n : ℕ) → Fin n → Ω n → α}
    (hW_meas : ∀ n k, Measurable (W n k))
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n k, HasLaw (W n k) F (P n)) :
    TendstoInDistribution (fun n ω ↦ T n (fun k ↦ W n k ω)) atTop (id : E → E) P ν := by
  have hWm (n : ℕ) : Measurable (fun ω : Ω n ↦ fun k : Fin n ↦ W n k ω) :=
    measurable_pi_iff.mpr (hW_meas n)
  change TendstoInDistribution (fun n ↦ T n ∘ fun ω k ↦ W n k ω) atTop (id : E → E) P ν
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((hT n).comp (hWm n)).aemeasurable) hpi.aemeasurable_limit]
  intro f
  have hpi_f := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hT n).aemeasurable) hpi.aemeasurable_limit).mp hpi f
  refine hpi_f.congr fun n ↦ ?_
  rw [← ((hW_indep n).hasLaw_pi (hW_law n)).map_eq]
  exact integral_map (hWm n).aemeasurable
    (f.continuous.measurable.comp (hT n)).aestronglyMeasurable

/-- **Asymptotic Normality** (`\label{thm:asymptotic_normality}`,
`\eqref{eq:asymptotic_normality}`): under Assumption `\label{ass:main}` (`0 < π₀`,
`π₀ ≤ piBall F` a.s. under $F \otimes F$, and
`IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)`), for any sequence of measurable i.i.d.
sample pairs $(X_{n, k}, Y_{n, k})_{1 \le k \le n}$ with common distribution $F$,
$\sqrt{n}(\widehat{\mathrm{BCodif}}_s^2(X_n, Y_n) - \mathrm{BCodif}_s^2(F)) \xrightarrow{d}
\mathcal{N}(0, \sigma_{\mathrm{BCodif}}^2(F))$. -/
theorem tendstoInDistribution_empBallCodiffSq
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ} {Y : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        √(n : ℝ) * (empBallCodiffSq (fun k ↦ X n k ω) (fun k ↦ Y n k ω) - ballCodiffSq F))
      atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (NNReal.mk (ballCodiffAsymptoticVar F)
        (ballCodiffAsymptoticVar_nonneg F))) :=
  tendstoInDistribution_comp_iid F
    (T := fun n z ↦ √(n : ℝ) * (empScore z - ballCodiffSq F))
    (fun n ↦ measurable_const.mul ((measurable_empScore n).sub measurable_const))
    (tendstoInDistribution_empBallCodiffSq_pi F hπ₀ hae hgc)
    (W := fun n k ω ↦ (X n k ω, Y n k ω))
    (fun n k ↦ (hX n k).prodMk (hY n k)) hW_indep hW_law

private lemma tendsto_measureReal_abs_ge_of_tendstoInDistribution_dirac_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : (n : ℕ) → Ω n → ℝ} (hT : ∀ n, Measurable (T n))
    {v : ℝ≥0} (hv : (v : ℝ) = 0)
    (hclt : TendstoInDistribution T atTop (id : ℝ → ℝ) P (gaussianReal 0 v))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n | ε ≤ |T n ω|}) atTop (𝓝 0) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min 1 (|x| / ε), continuous_const.min (continuous_abs.div_const ε)⟩ 1 fun x y ↦ by
      have hx0 : 0 ≤ min 1 (|x| / ε) := le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)
      have hy0 : 0 ≤ min 1 (|y| / ε) := le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)
      change |min 1 (|x| / ε) - min 1 (|y| / ε)| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [min_le_left (1 : ℝ) (|x| / ε), min_le_left (1 : ℝ) (|y| / ε)],
        by linarith [min_le_left (1 : ℝ) (|x| / ε), min_le_left (1 : ℝ) (|y| / ε)]⟩
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ ω, f (T n ω) ∂(P n)) atTop (𝓝 0) := by
    have ht := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt) f
    rw [show v = 0 from NNReal.coe_injective hv, gaussianReal_zero_var, integral_dirac] at ht
    simpa [f] using ht
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htend_int
  let S : Set (Ω n) := {ω : Ω n | ε ≤ |T n ω|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (hT n).norm
  have hle : S.indicator (fun _ ↦ (1 : ℝ)) ≤ fun ω ↦ f (T n ω) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp [hω, f, min_eq_left ((one_le_div hε).mpr hω)]
    · simp [hω, f, le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)]
  have hint_f : Integrable (fun ω ↦ f (T n ω)) (P n) :=
    Integrable.of_bound (f.continuous.measurable.comp (hT n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        change |min 1 (|T n ω| / ε)| ≤ 1
        rw [abs_of_nonneg (le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le))]
        exact min_le_left _ _)
  simpa [S, integral_indicator hS_meas] using
    integral_mono ((integrable_const (1 : ℝ)).indicator hS_meas) hint_f hle

/-- **Degenerate zero-variance convergence (`\label{app:proof_clt}`, Step 3)**: when
$\sigma_{\mathrm{BCodif}}^2(F) = 0$,
$\sqrt{n}(\widehat{\mathrm{BCodif}}_s^2(X_n, Y_n) - \mathrm{BCodif}_s^2(F)) \to 0$
in probability. -/
theorem tendsto_measureReal_abs_sqrt_empBallCodiffSq_sub_ge_of_var_zero
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ))
    (hvar : ballCodiffAsymptoticVar F = 0)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ} {Y : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω : Ω n | ε ≤
        |√(n : ℝ) * (empBallCodiffSq (fun k ↦ X n k ω) (fun k ↦ Y n k ω) - ballCodiffSq F)|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_ge_of_tendstoInDistribution_dirac_zero
    (v := NNReal.mk (ballCodiffAsymptoticVar F) (ballCodiffAsymptoticVar_nonneg F))
    (fun n ↦ (measurable_const.mul ((measurable_empScore n).sub measurable_const)).comp
      (measurable_pi_iff.mpr fun k ↦ (hX n k).prodMk (hY n k)))
    hvar (tendstoInDistribution_empBallCodiffSq F hπ₀ hae hgc hX hY hW_indep hW_law) hε

end AsymptoticNormalityMain

/-! ### 2. Positive-Variance Intended-Domain CLT Witness -/

section PositiveVarianceWitness

private noncomputable def twoPointZeroHalfPi : Measure (ℝ × ℝ) :=
  twoPointBallMeasure (0, 0) (Real.pi / 2, Real.pi / 2)

private instance instIsProbTwoPointZeroHalfPi : IsProbabilityMeasure twoPointZeroHalfPi :=
  isProbabilityMeasure_twoPointBallMeasure _ _

private lemma measureReal_half_dirac {α : Type*} [MeasurableSpace α] (a b : α) {s : Set α}
    (hs : MeasurableSet s) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b).real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) a + s.indicator (fun _ ↦ (1 / 2 : ℝ)) b := by
  have hfin (x : α) : s.indicator (1 : α → ℝ≥0∞) x ≠ ∞ := by by_cases hx : x ∈ s <;> simp [hx]
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (hfin _))
      (ENNReal.mul_ne_top (by norm_num) (hfin _))]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]

private lemma measureReal_twoPointZeroHalfPi {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    twoPointZeroHalfPi.real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) (0, 0) +
        s.indicator (fun _ ↦ (1 / 2 : ℝ)) (Real.pi / 2, Real.pi / 2) := by
  simpa [twoPointZeroHalfPi, twoPointBallMeasure_def, one_div] using
    measureReal_half_dirac (0, 0) (Real.pi / 2, Real.pi / 2) hs

private lemma setIntegral_twoPointZeroHalfPi {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (f : ℝ × ℝ → ℝ) :
    ∫ w in s, f w ∂twoPointZeroHalfPi =
      (1 / 2 : ℝ) * s.indicator f (0, 0) +
        (1 / 2 : ℝ) * s.indicator f (Real.pi / 2, Real.pi / 2) := by
  rw [← integral_indicator hs, twoPointZeroHalfPi, twoPointBallMeasure_def, integral_add_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private lemma integral_twoPointZeroHalfPi (f : ℝ × ℝ → ℝ) :
    ∫ w, f w ∂twoPointZeroHalfPi =
      (1 / 2 : ℝ) * f (0, 0) + (1 / 2 : ℝ) * f (Real.pi / 2, Real.pi / 2) := by
  simpa [Set.indicator_univ] using setIntegral_twoPointZeroHalfPi MeasurableSet.univ f

private lemma ae_twoPointZeroHalfPi :
    ∀ᵐ x ∂twoPointZeroHalfPi, x = (0, 0) ∨ x = (Real.pi / 2, Real.pi / 2) := by
  rw [twoPointZeroHalfPi, twoPointBallMeasure_def, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _,
    Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _⟩

private lemma hae_piBall_twoPointZeroHalfPi :
    ∀ᵐ p ∂(twoPointZeroHalfPi.prod twoPointZeroHalfPi),
      1 / 2 ≤ piBall twoPointZeroHalfPi p.1 p.2 := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (measurable_piBall _))]
  filter_upwards [ae_twoPointZeroHalfPi] with x hx; filter_upwards with y
  rw [piBall_def, measureReal_twoPointZeroHalfPi (measurableSet_prodMetricBall _ _)]
  rcases hx with rfl | rfl
  · rw [Set.indicator_of_mem (fst_mem_prodMetricBall (0, 0) y)]
    have hnn : 0 ≤ (prodMetricBall (0, 0) y).indicator (fun _ ↦ (1 / 2 : ℝ))
        (Real.pi / 2, Real.pi / 2) :=
      Set.indicator_nonneg (fun _ _ ↦ by norm_num) (Real.pi / 2, Real.pi / 2)
    linarith
  · rw [Set.indicator_of_mem (fst_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) y)]
    have hnn : 0 ≤ (prodMetricBall (Real.pi / 2, Real.pi / 2) y).indicator
        (fun _ ↦ (1 / 2 : ℝ)) (0, 0) :=
      Set.indicator_nonneg (fun _ _ ↦ by norm_num) (0, 0)
    linarith

private lemma isGlivenkoCantelli_twoPointZeroHalfPi :
    IsGlivenkoCantelli twoPointZeroHalfPi (productBallIndicatorClass ℝ ℝ) := by
  refine isGlivenkoCantelli_productBallIndicatorClass_of_finite_support twoPointZeroHalfPi
    (S := {(0, 0), (Real.pi / 2, Real.pi / 2)}) ?_
  have hs : MeasurableSet ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ))ᶜ := by measurability
  simp [twoPointZeroHalfPi, twoPointBallMeasure_def, Measure.dirac_apply' _ hs]

private lemma halfPi_notMem_zero_ball : Real.pi / 2 ∉ closedMetricBall (0 : ℝ) 0 := by
  rw [mem_closedMetricBall, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos Real.pi_pos)]
  linarith [half_pos Real.pi_pos]

private lemma zero_notMem_halfPi_ball : (0 : ℝ) ∉ closedMetricBall (Real.pi / 2) (Real.pi / 2) := by
  rw [mem_closedMetricBall, dist_self, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (half_pos Real.pi_pos)]
  linarith [half_pos Real.pi_pos]

private lemma popBallVec_twoPointZeroHalfPi :
    popBallVec twoPointZeroHalfPi (0, 0) (0, 0) = ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] ∧
    popBallVec twoPointZeroHalfPi (0, 0) (Real.pi / 2, Real.pi / 2) = ![1, 1, 1, 1, 1 / 2, 1 / 2] ∧
    popBallVec twoPointZeroHalfPi (Real.pi / 2, Real.pi / 2) (0, 0) = ![1, 1, 1, 1, 1 / 2, 1 / 2] ∧
    popBallVec twoPointZeroHalfPi (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2) =
      ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 0] := by
  have hab_n : (Real.pi / 2, Real.pi / 2) ∉ prodMetricBall ((0 : ℝ), (0 : ℝ)) (0, 0) :=
    fun h ↦ halfPi_notMem_zero_ball (mem_prodMetricBall.mp h).1
  have hba_n : ((0 : ℝ), (0 : ℝ)) ∉
      prodMetricBall (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2) :=
    fun h ↦ zero_notMem_halfPi_ball (mem_prodMetricBall.mp h).1
  have ha_aa := fst_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (0, 0)
  have ha_ab := fst_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (Real.pi / 2, Real.pi / 2)
  have hb_ab := snd_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (Real.pi / 2, Real.pi / 2)
  have hb_ba := fst_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) ((0 : ℝ), (0 : ℝ))
  have ha_ba := snd_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) ((0 : ℝ), (0 : ℝ))
  have hb_bb := fst_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2)
  have h0_00 : (0 : ℝ) ∈ closedMetricBall 0 0 := left_mem_closedMetricBall 0 0
  have h0_0p : (0 : ℝ) ∈ closedMetricBall 0 (Real.pi / 2) :=
    left_mem_closedMetricBall 0 (Real.pi / 2)
  have hp_0p : Real.pi / 2 ∈ closedMetricBall 0 (Real.pi / 2) :=
    right_mem_closedMetricBall 0 (Real.pi / 2)
  have hp_p0 : Real.pi / 2 ∈ closedMetricBall (Real.pi / 2) 0 :=
    left_mem_closedMetricBall (Real.pi / 2) 0
  have h0_p0 : (0 : ℝ) ∈ closedMetricBall (Real.pi / 2) 0 :=
    right_mem_closedMetricBall (Real.pi / 2) 0
  have hp_pp : Real.pi / 2 ∈ closedMetricBall (Real.pi / 2) (Real.pi / 2) :=
    left_mem_closedMetricBall (Real.pi / 2) (Real.pi / 2)
  have hfst : twoPointZeroHalfPi.fst =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (Real.pi / 2) := by
    rw [Measure.fst, twoPointZeroHalfPi, twoPointBallMeasure_def, Measure.map_add,
      Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, one_div] <;> fun_prop
  have hsnd : twoPointZeroHalfPi.snd =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (Real.pi / 2) := by
    rw [Measure.snd, twoPointZeroHalfPi, twoPointBallMeasure_def, Measure.map_add,
      Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, one_div] <;> fun_prop
  have htwo_inv : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext c <;> refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c <;>
    simp [piBall_def, piBallX_def, piBallY_def, hfst, hsnd, measureReal_half_dirac,
      measureReal_twoPointZeroHalfPi, setIntegral_twoPointZeroHalfPi, measurableSet_prodMetricBall,
      measurableSet_closedMetricBall, ha_aa, ha_ab, hb_ab, hb_ba, ha_ba, hb_bb, hab_n, hba_n,
      h0_00, h0_0p, hp_0p, hp_p0, h0_p0, hp_pp, Matrix.cons_val_three, Matrix.cons_val_four,
      Real.pi_pos, htwo_inv]

private lemma ballCodiffLinearKernel_twoPointZeroHalfPi {w₀ w₁ w₂ : ℝ × ℝ}
    (hw0 : w₀ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ)))
    (hw1 : w₁ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ)))
    (hw2 : w₂ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ))) :
    ballCodiffLinearKernel twoPointZeroHalfPi ![w₀, w₁, w₂] =
      if w₀ = (Real.pi / 2, Real.pi / 2) ∧ w₁ = (Real.pi / 2, Real.pi / 2) then 1 / 16 else 0 := by
  have hpt_ne : ((0 : ℝ), (0 : ℝ)) ≠ (Real.pi / 2, Real.pi / 2) :=
    fun h ↦ (half_pos Real.pi_pos).ne (congrArg Prod.fst h)
  have hab_n : (Real.pi / 2, Real.pi / 2) ∉ prodMetricBall ((0 : ℝ), (0 : ℝ)) (0, 0) :=
    fun h ↦ halfPi_notMem_zero_ball (mem_prodMetricBall.mp h).1
  have hba_n : ((0 : ℝ), (0 : ℝ)) ∉
      prodMetricBall (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2) :=
    fun h ↦ zero_notMem_halfPi_ball (mem_prodMetricBall.mp h).1
  have ha_aa := fst_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (0, 0)
  have ha_ab := fst_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (Real.pi / 2, Real.pi / 2)
  have hb_ab := snd_mem_prodMetricBall ((0 : ℝ), (0 : ℝ)) (Real.pi / 2, Real.pi / 2)
  have hb_ba := fst_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) ((0 : ℝ), (0 : ℝ))
  have ha_ba := snd_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) ((0 : ℝ), (0 : ℝ))
  have hb_bb := fst_mem_prodMetricBall (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2)
  have h0_00 : (0 : ℝ) ∈ closedMetricBall 0 0 := left_mem_closedMetricBall 0 0
  have h0_0p : (0 : ℝ) ∈ closedMetricBall 0 (Real.pi / 2) :=
    left_mem_closedMetricBall 0 (Real.pi / 2)
  have hp_0p : Real.pi / 2 ∈ closedMetricBall 0 (Real.pi / 2) :=
    right_mem_closedMetricBall 0 (Real.pi / 2)
  have hp_p0 : Real.pi / 2 ∈ closedMetricBall (Real.pi / 2) 0 :=
    left_mem_closedMetricBall (Real.pi / 2) 0
  have h0_p0 : (0 : ℝ) ∈ closedMetricBall (Real.pi / 2) 0 :=
    right_mem_closedMetricBall (Real.pi / 2) 0
  have hp_pp : Real.pi / 2 ∈ closedMetricBall (Real.pi / 2) (Real.pi / 2) :=
    left_mem_closedMetricBall (Real.pi / 2) (Real.pi / 2)
  have hind_0_pp : (closedMetricBall (Real.pi / 2) (Real.pi / 2)).indicator (fun _ ↦ (1 : ℝ)) 0 =
      0 := Set.indicator_of_notMem zero_notMem_halfPi_ball _
  obtain ⟨hp_aa, hp_ab, hp_ba, hp_bb⟩ := popBallVec_twoPointZeroHalfPi
  have hpi_aa : piBall twoPointZeroHalfPi (0, 0) (0, 0) = 1 / 2 := by
    rw [← popBallVec_zero, hp_aa]; rfl
  have hpi_ab : piBall twoPointZeroHalfPi (0, 0) (Real.pi / 2, Real.pi / 2) = 1 := by
    rw [← popBallVec_zero, hp_ab]; rfl
  have hpi_ba : piBall twoPointZeroHalfPi (Real.pi / 2, Real.pi / 2) (0, 0) = 1 := by
    rw [← popBallVec_zero, hp_ba]; rfl
  have hpi_bb : piBall twoPointZeroHalfPi (Real.pi / 2, Real.pi / 2) (Real.pi / 2, Real.pi / 2) =
      1 / 2 := by rw [← popBallVec_zero, hp_bb]; rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 hw1 hw2
  rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
    (rw [ballCodiffLinearKernel_def]
     simp [sum_fin_six, Matrix.cons_val_three, Matrix.cons_val_four, hp_aa, hp_ab, hp_ba, hp_bb,
       hpi_aa, hpi_ab, hpi_ba, hpi_bb, psiBallCodiff_def, ha_aa, ha_ab, hb_ab, hb_ba, ha_ba, hb_bb,
       hab_n, hba_n, h0_00, h0_0p, hp_0p, hp_p0, h0_p0, hp_pp, hind_0_pp, hpt_ne]) <;>
    norm_num

private def finSixToPermThree : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _ | 1 => Equiv.swap 1 2 | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2 | 4 => Equiv.swap 0 2 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2

private lemma ballCodiffSymmKernel_twoPointZeroHalfPi {w₀ w₁ w₂ : ℝ × ℝ}
    (hw0 : w₀ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ)))
    (hw1 : w₁ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ)))
    (hw2 : w₂ ∈ ({(0, 0), (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ))) :
    ballCodiffSymmKernel twoPointZeroHalfPi ![w₀, w₁, w₂] =
      (1 / 48 : ℝ) *
        ((if w₀ = (Real.pi / 2, Real.pi / 2) ∧ w₁ = (Real.pi / 2, Real.pi / 2) then 1 else 0) +
         (if w₁ = (Real.pi / 2, Real.pi / 2) ∧ w₂ = (Real.pi / 2, Real.pi / 2) then 1 else 0) +
         (if w₀ = (Real.pi / 2, Real.pi / 2) ∧ w₂ = (Real.pi / 2, Real.pi / 2) then 1 else 0)) := by
  have hpt_ne : (0, 0) ≠ (Real.pi / 2, Real.pi / 2) :=
    fun h ↦ (half_pos Real.pi_pos).ne (congrArg Prod.fst h)
  rw [ballCodiffSymmKernel_def, symmetrizeKernel_def,
    ← Fintype.sum_bijective finSixToPermThree (by decide) _ _ (fun _ ↦ rfl), sum_fin_six]
  have hc (p : Equiv.Perm (Fin 3)) (a b c : ℝ × ℝ)
      (h : ∀ i : Fin 3, (![w₀, w₁, w₂] : Fin 3 → ℝ × ℝ) (p i) = ![a, b, c] i) :
      (![w₀, w₁, w₂] : Fin 3 → ℝ × ℝ) ∘ p = ![a, b, c] := funext h
  rw [hc _ w₀ w₁ w₂ (fun i ↦ by fin_cases i <;> rfl),
    hc _ w₀ w₂ w₁ (fun i ↦ by fin_cases i <;> rfl),
    hc _ w₁ w₀ w₂ (fun i ↦ by fin_cases i <;> rfl),
    hc _ w₁ w₂ w₀ (fun i ↦ by fin_cases i <;> rfl),
    hc _ w₂ w₀ w₁ (fun i ↦ by fin_cases i <;> rfl),
    hc _ w₂ w₁ w₀ (fun i ↦ by fin_cases i <;> rfl),
    ballCodiffLinearKernel_twoPointZeroHalfPi hw0 hw1 hw2,
    ballCodiffLinearKernel_twoPointZeroHalfPi hw0 hw2 hw1,
    ballCodiffLinearKernel_twoPointZeroHalfPi hw1 hw0 hw2,
    ballCodiffLinearKernel_twoPointZeroHalfPi hw1 hw2 hw0,
    ballCodiffLinearKernel_twoPointZeroHalfPi hw2 hw0 hw1,
    ballCodiffLinearKernel_twoPointZeroHalfPi hw2 hw1 hw0]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 hw1 hw2
  rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
    simp [Nat.factorial_succ, Nat.factorial_zero, hpt_ne] <;> norm_num

private lemma integral_pi_three_twoPointZeroHalfPi {f : (Fin 3 → ℝ × ℝ) → ℝ} {M : ℝ}
    (hf : Measurable f) (hf_bd : ∀ w, |f w| ≤ M) :
    ∫ w, f w ∂(Measure.pi fun _ : Fin 3 ↦ twoPointZeroHalfPi) =
      (1 / 8 : ℝ) *
        (f ![(0, 0), (0, 0), (0, 0)] + f ![(0, 0), (0, 0), (Real.pi / 2, Real.pi / 2)] +
         f ![(0, 0), (Real.pi / 2, Real.pi / 2), (0, 0)] +
         f ![(0, 0), (Real.pi / 2, Real.pi / 2), (Real.pi / 2, Real.pi / 2)] +
         f ![(Real.pi / 2, Real.pi / 2), (0, 0), (0, 0)] +
         f ![(Real.pi / 2, Real.pi / 2), (0, 0), (Real.pi / 2, Real.pi / 2)] +
         f ![(Real.pi / 2, Real.pi / 2), (Real.pi / 2, Real.pi / 2), (0, 0)] +
         f ![(Real.pi / 2, Real.pi / 2), (Real.pi / 2, Real.pi / 2),
           (Real.pi / 2, Real.pi / 2)]) := by
  let a : ℝ × ℝ := (0, 0); let b : ℝ × ℝ := (Real.pi / 2, Real.pi / 2)
  let G : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := f ∘ (finThreeProdMeasEquiv (ℝ × ℝ)).symm
  have hG_int :
      Integrable G ((twoPointZeroHalfPi.prod twoPointZeroHalfPi).prod twoPointZeroHalfPi) :=
    Integrable.of_bound
      (hf.comp (finThreeProdMeasEquiv (ℝ × ℝ)).symm.measurable).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)
  have h1 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ∫ z, G (p, z) ∂twoPointZeroHalfPi =
      (1 / 2 : ℝ) * G (p, a) + (1 / 2 : ℝ) * G (p, b) := integral_twoPointZeroHalfPi _
  have hcomp : ∫ w, f w ∂(Measure.pi fun _ : Fin 3 ↦ twoPointZeroHalfPi) =
      ∫ w, G (finThreeProdMeasEquiv (ℝ × ℝ) w) ∂(Measure.pi fun _ : Fin 3 ↦ twoPointZeroHalfPi) :=
    integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only [G, Function.comp_apply]; rw [(finThreeProdMeasEquiv (ℝ × ℝ)).symm_apply_apply])
  rw [hcomp, (measurePreserving_finThreeProdMeasEquiv twoPointZeroHalfPi).integral_comp' (g := G),
    integral_prod _ hG_int]
  simp_rw [h1]
  rw [integral_prod _ ((hG_int.integral_prod_left).congr (ae_of_all _ h1))]
  simp_rw [integral_twoPointZeroHalfPi]
  dsimp only [G, Function.comp_apply]
  simp only [finThreeProdMeasEquiv_symm_apply, a, b]
  ring

/-- Exact population Ball-codifference $\mathrm{BCodif}_s^2(F_0) = 1 / 64$ on
$F_0 = \frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(\pi/2, \pi/2)}$. -/
theorem ballCodiffSq_twoPoint_zero_halfPi :
    ballCodiffSq (twoPointBallMeasure (0, 0) (Real.pi / 2, Real.pi / 2)) = 1 / 64 := by
  have hne : (0 : ℝ) ≠ Real.pi / 2 := (half_pos Real.pi_pos).ne
  rw [ballCodiffSq_twoPointBallMeasure hne hne]; simp [Real.cos_zero, Real.cos_pi_div_two]

/-- Exact asymptotic variance $\sigma_{\mathrm{BCodif}}^2(F_0) = 1 / 1024 > 0$ on
$F_0 = \frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(\pi/2, \pi/2)}$. -/
theorem ballCodiffAsymptoticVar_twoPoint_zero_halfPi :
    ballCodiffAsymptoticVar (twoPointBallMeasure (0, 0) (Real.pi / 2, Real.pi / 2)) = 1 / 1024 := by
  change ballCodiffAsymptoticVar twoPointZeroHalfPi = 1 / 1024
  let a : ℝ × ℝ := (0, 0); let b : ℝ × ℝ := (Real.pi / 2, Real.pi / 2)
  have hne : a ≠ b := fun h ↦ (half_pos Real.pi_pos).ne (congrArg Prod.fst h)
  have ha_mem : a ∈ ({a, b} : Set (ℝ × ℝ)) := by simp
  have hb_mem : b ∈ ({a, b} : Set (ℝ × ℝ)) := by simp
  let h_t := symmetrizeKernel (truncBallLinearKernel twoPointZeroHalfPi (1 / 2))
  have hh_meas : Measurable h_t :=
    measurable_symmetrizeKernel (measurable_truncBallLinearKernel twoPointZeroHalfPi (1 / 2))
  have hh_bd : ∀ w, |h_t w| ≤ 8 * (1 / 2 : ℝ)⁻¹ ^ 2 + 288 * (1 / 2 : ℝ)⁻¹ ^ 3 :=
    abs_symmetrizeKernel_le (abs_truncBallLinearKernel_le twoPointZeroHalfPi (by norm_num))
  have hh_val {w₀ w₁ w₂ : ℝ × ℝ} (hw0 : w₀ ∈ ({a, b} : Set _)) (hw1 : w₁ ∈ ({a, b} : Set _))
      (hw2 : w₂ ∈ ({a, b} : Set _)) :
      h_t ![w₀, w₁, w₂] = (1 / 48 : ℝ) *
        ((if w₀ = b ∧ w₁ = b then 1 else 0) + (if w₁ = b ∧ w₂ = b then 1 else 0) +
         (if w₀ = b ∧ w₂ = b then 1 else 0)) := by
    have hsupp (x : ℝ × ℝ) (hx : x ∈ ({a, b} : Set _)) : x ∈ twoPointZeroHalfPi.support := by
      rw [Measure.mem_support_iff_forall]; intro U hU
      have hlt : (0 : ℝ) < twoPointZeroHalfPi.real {x} := by
        rw [measureReal_twoPointZeroHalfPi (measurableSet_singleton x)]
        rcases hx with rfl | rfl
        · rw [Set.indicator_of_mem (Set.mem_singleton a)]
          have hnn : 0 ≤ ({a} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) b :=
            Set.indicator_nonneg (fun _ _ ↦ by norm_num) b
          linarith
        · rw [Set.indicator_of_mem (Set.mem_singleton b)]
          have hnn : 0 ≤ ({b} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) a :=
            Set.indicator_nonneg (fun _ _ ↦ by norm_num) a
          linarith
      exact (ENNReal.toReal_pos_iff.mp hlt).1.trans_le
        (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    have heq_w : h_t ![w₀, w₁, w₂] = ballCodiffSymmKernel twoPointZeroHalfPi ![w₀, w₁, w₂] := by
      rw [ballCodiffSymmKernel_def]
      change symmetrizeKernel _ ![w₀, w₁, w₂] = symmetrizeKernel _ ![w₀, w₁, w₂]
      rw [symmetrizeKernel_def, symmetrizeKernel_def]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hidx (i : Fin 3) : (![w₀, w₁, w₂] : Fin 3 → ℝ × ℝ) i ∈ twoPointZeroHalfPi.support := by
        fin_cases i <;> exact hsupp _ (by assumption)
      exact truncBallLinearKernel_eq_of_mem_support twoPointZeroHalfPi (by norm_num)
        hae_piBall_twoPointZeroHalfPi (hidx (σ 0)) (hidx (σ 1))
    rw [heq_w]; exact ballCodiffSymmKernel_twoPointZeroHalfPi hw0 hw1 hw2
  have hmean : uStatMean twoPointZeroHalfPi h_t = 1 / 64 := by
    rw [uStatMean_def, integral_pi_three_twoPointZeroHalfPi hh_meas hh_bd,
      hh_val ha_mem ha_mem ha_mem, hh_val ha_mem ha_mem hb_mem, hh_val ha_mem hb_mem ha_mem,
      hh_val ha_mem hb_mem hb_mem, hh_val hb_mem ha_mem ha_mem, hh_val hb_mem ha_mem hb_mem,
      hh_val hb_mem hb_mem ha_mem, hh_val hb_mem hb_mem hb_mem]
    simp [hne]; norm_num
  have hproj (x : ℝ × ℝ) (hx : x ∈ ({a, b} : Set _)) :
      uStatProj1 twoPointZeroHalfPi h_t x = if x = a then -1 / 96 else 1 / 96 := by
    have hm_upd : Measurable fun y : Fin 3 → ℝ × ℝ ↦ h_t (Function.update y 0 x) :=
      hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [measurable_const]
        · simp [hi, measurable_pi_apply])
    rw [uStatProj1_def, integral_pi_three_twoPointZeroHalfPi hm_upd (fun _ ↦ hh_bd _), hmean]
    have hupd (u v w : ℝ × ℝ) : Function.update ![u, v, w] 0 x = ![x, v, w] := by
      funext i; fin_cases i <;> rfl
    simp_rw [hupd]
    rw [hh_val hx ha_mem ha_mem, hh_val hx ha_mem hb_mem, hh_val hx hb_mem ha_mem,
      hh_val hx hb_mem hb_mem]
    rcases hx with rfl | rfl
    · simp only [↓reduceIte, hne]; norm_num
    · simp only [hne, hne.symm, ↓reduceIte]; norm_num
  have hvar1 : Var[uStatProj1 twoPointZeroHalfPi h_t; twoPointZeroHalfPi] = 1 / 9216 := by
    have hp1_meas : Measurable (uStatProj1 twoPointZeroHalfPi h_t) := by
      have hm_pair : Measurable fun q : (ℝ × ℝ) × (Fin 3 → ℝ × ℝ) ↦
          h_t (Function.update q.2 0 q.1) :=
        hh_meas.comp (measurable_pi_iff.mpr fun i ↦ by
          by_cases hi : i = 0
          · subst hi; simp [measurable_fst]
          · simp only [Function.update_of_ne hi]
            exact (measurable_pi_apply i).comp measurable_snd)
      change Measurable fun x ↦
        (∫ y, h_t (Function.update y 0 x) ∂(Measure.pi fun _ : Fin 3 ↦ twoPointZeroHalfPi)) -
          uStatMean twoPointZeroHalfPi h_t
      exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable.sub measurable_const
    have hmean_p1 : ∫ x, uStatProj1 twoPointZeroHalfPi h_t x ∂twoPointZeroHalfPi = 0 := by
      rw [integral_twoPointZeroHalfPi, hproj a ha_mem, hproj b hb_mem]; simp [hne.symm]; norm_num
    rw [variance_eq_integral hp1_meas.aemeasurable, hmean_p1]
    simp_rw [sub_zero]
    rw [integral_twoPointZeroHalfPi, hproj a ha_mem, hproj b hb_mem]; simp [hne.symm]; norm_num
  rw [ballCodiffAsymptoticVar_eq_trunc twoPointZeroHalfPi (by norm_num)
    hae_piBall_twoPointZeroHalfPi, hvar1]
  norm_num

/-- **Joint non-vacuity and positive-variance CLT witness**:
there exists a Borel probability measure $F_0$ on $\mathbb{R} \times \mathbb{R}$ satisfying all
hypotheses of `\label{ass:main}`, with $\mathrm{BCodif}_s^2(F_0) = 1 / 64 > 0$,
$\sigma_{\mathrm{BCodif}}^2(F_0) = 1 / 1024 > 0$, and non-degenerate Gaussian weak convergence. -/
theorem exists_ballCodiffSq_asymptotic_normality_pos_var_witness :
    ∃ (F₀ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure F₀) (π₀ : ℝ),
      0 < π₀ ∧
      (∀ᵐ p ∂(F₀.prod F₀), π₀ ≤ piBall F₀ p.1 p.2) ∧
      IsGlivenkoCantelli F₀ (productBallIndicatorClass ℝ ℝ) ∧
      0 < ballCodiffSq F₀ ∧
      0 < ballCodiffAsymptoticVar F₀ ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × ℝ) ↦
          √(n : ℝ) * (empBallCodiffSq (fun k ↦ (z k).1) (fun k ↦ (z k).2) - ballCodiffSq F₀))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ F₀)
        (gaussianReal 0 (NNReal.mk (ballCodiffAsymptoticVar F₀)
          (ballCodiffAsymptoticVar_nonneg F₀))) := by
  refine ⟨twoPointZeroHalfPi, inferInstance, 1 / 2, by norm_num, hae_piBall_twoPointZeroHalfPi,
    isGlivenkoCantelli_twoPointZeroHalfPi, ?_, ?_,
    tendstoInDistribution_empBallCodiffSq_pi twoPointZeroHalfPi (by norm_num)
      hae_piBall_twoPointZeroHalfPi isGlivenkoCantelli_twoPointZeroHalfPi⟩
  · change 0 < ballCodiffSq (twoPointBallMeasure (0, 0) (Real.pi / 2, Real.pi / 2))
    rw [ballCodiffSq_twoPoint_zero_halfPi]; norm_num
  · change 0 < ballCodiffAsymptoticVar (twoPointBallMeasure (0, 0) (Real.pi / 2, Real.pi / 2))
    rw [ballCodiffAsymptoticVar_twoPoint_zero_halfPi]; norm_num

end PositiveVarianceWitness

end Papers.arxiv_2607_20821
