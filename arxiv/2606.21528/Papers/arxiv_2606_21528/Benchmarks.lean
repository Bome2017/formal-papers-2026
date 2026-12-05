module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Jianxin You, Simon
   Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel, "Accelerated and Stable Convergence with
   Anchored Generalized Optimistic Method", arXiv:2606.21528v2, https://arxiv.org/abs/2606.21528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2606_21528.Stochastic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stochastic Finite-Sum Oracle and Monotone QP Benchmark (`arXiv:2606.21528v2`)

Formalization of the additive-noise and finite-sum multiplicative-noise oracle verifications and
the monotone quadratic programming benchmark from Sohrabi, You, Lacoste-Julien, Gorbunov, and
Gidel (`arXiv:2606.21528v2`):

1. **Finite-sum state-dependent stochastic oracle (Section 6.2.2 & Appendix C.4)**:
   - Proof that uniform sampling over `n` bilinear saddle components satisfies `IsStochasticOracle`
     (Assumption 3) with `\sigma^2 = 2 V_0 + 4\Lambda^2 \|z^\star\|^2` and
     `\kappa = 1 + 4\Lambda^2 / \sigma_{\min}(\bar{A})^2`.
   - Instantiation on the `n = d = 10` diagonal benchmark with `\kappa > 1` and specialization of
     Theorem 4.
2. **Additive zero-mean noise oracle (Section 6.2.1)**:
   - Proof that `\widehat{F}(z, \xi) = F(z) + \xi` satisfies `IsStochasticOracle` with `\kappa = 1`
     and `\sigma = \sqrt{\mathbb{E}\|\xi\|^2}`.
3. **Monotone quadratic programming Lagrangian (Appendix C.5)**:
   - Proof that the Yoon–Ryu QP saddle operator is monotone and `1`-Lipschitz for all `n`, admits
     an explicit saddle point `(x^\star, y^\star)` for `n = 200`, and satisfies the
     `264 / (k + 6)^2` last-iterate rate of Theorem 1.

## Main declarations

- `Papers.arxiv_2606_21528.finiteSumSaddle_isStochasticOracle`,
  `Papers.arxiv_2606_21528.finiteSumSaddle10_isStochasticOracle`,
  `Papers.arxiv_2606_21528.finiteSumSaddle10_last_iterate_bound`: finite-sum multiplicative-noise
  oracle verification and Theorem 4 instantiation (Section 6.2.2 & Appendix C.4).
- `Papers.arxiv_2606_21528.additiveNoise_isStochasticOracle`: additive zero-mean noise oracle
  verification with `\kappa = 1` (Section 6.2.1).
- `Papers.arxiv_2606_21528.qpLagrangian`,
  `Papers.arxiv_2606_21528.isMonotoneOperator_qpSaddleOp`,
  `Papers.arxiv_2606_21528.isLipschitzOperator_qpSaddleOp`,
  `Papers.arxiv_2606_21528.isSaddlePoint_qpLagrangian200`,
  `Papers.arxiv_2606_21528.qp200_goma_last_iterate_bound`: monotone `1`-Lipschitz QP saddle
  operator for `n = 200` and Theorem 1 instantiation (Appendix C.5).

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Section 6.2.1 (Additive zero-mean noise benchmark).
- Section 6.2.2 & Appendix C.4 (Finite-sum multiplicative-noise stochastic benchmark).
- Appendix C.5 (Monotone quadratic programming benchmark).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace MeasureTheory

namespace Papers.arxiv_2606_21528

/-! ### Section 6.2.2 & Appendix C.4: Finite-Sum Multiplicative-Noise Oracle -/

section FiniteSumStochasticOracle

/-- Sample-mean linear map `\bar{A} = \frac{1}{n} \sum_{i=1}^n A_i`. -/
noncomputable def finiteSumSaddleMeanA {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, A i

/-- Sample-mean vector `\bar{v} = \frac{1}{n} \sum_{i=1}^n v_i`. -/
noncomputable def finiteSumSaddleMeanVec {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, v i

/-- Single-sample stochastic saddle oracle
`F_i(\theta, \varphi) = (b_i + A_i \varphi, -(A_i^\top \theta + c_i))`. -/
noncomputable def finiteSumSaddleOracle {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (i : Fin n) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (b i + A i z.ofLp.2, -((A i).adjoint z.ofLp.1 + c i))

/-- Mean finite-sum saddle operator
`F(\theta, \varphi) = (\bar{b} + \bar{A} \varphi, -(\bar{A}^\top \theta + \bar{c}))`. -/
noncomputable def finiteSumSaddleOp {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2
    (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A z.ofLp.2,
     -((finiteSumSaddleMeanA A).adjoint z.ofLp.1 + finiteSumSaddleMeanVec c))

private lemma finiteSumSaddle_mean_eq {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, finiteSumSaddleOracle A b c z i =
      finiteSumSaddleOp A b c z := by
  apply WithLp.ofLp_injective
  ext j
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp, Prod.smul_fst, Prod.fst_sum,
      Finset.sum_add_distrib, smul_add, finiteSumSaddleOracle, finiteSumSaddleOp,
      finiteSumSaddleMeanVec, finiteSumSaddleMeanA, FunLike.coe_smul, FunLike.coe_sum,
      Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_add]
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp, Prod.smul_snd, Prod.snd_sum,
      Finset.sum_neg_distrib, smul_neg, Finset.sum_add_distrib, finiteSumSaddleOracle,
      finiteSumSaddleOp, finiteSumSaddleMeanVec, finiteSumSaddleMeanA, map_smul, map_sum,
      FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_add]

private lemma finiteSumSaddle_var_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) (u : Fin n → E) (ubar : E)
    (hubar : ubar = ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, u i) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ‖u i‖ ^ 2 =
      ‖ubar‖ ^ 2 + (1 / (n : ℝ)) * ∑ i : Fin n, ‖u i - ubar‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_u : ∑ i : Fin n, u i = (n : ℝ) • ubar := by
    rw [hubar, ← mul_smul]
    have hid : ((n : ℝ) * (1 / (n : ℝ))) = 1 := by field_simp
    rw [hid, one_smul]
  have hdev : ∑ i : Fin n, ‖u i - ubar‖ ^ 2 =
      (∑ i : Fin n, ‖u i‖ ^ 2) - (n : ℝ) * ‖ubar‖ ^ 2 := by
    have h1 : ∑ i : Fin n, ‖u i - ubar‖ ^ 2 =
        ∑ i : Fin n, (‖u i‖ ^ 2 - 2 * ⟪u i, ubar⟫_ℝ + ‖ubar‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (u i) ubar
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, hsum_u, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [hdev]
  field_simp
  ring

/-- **State-dependent second-moment verification for finite-sum bilinear saddle games**:
For uniform sampling `i \sim \mathrm{Unif}(\{1,\dots,n\})`, the stochastic oracle `F_i` satisfies
`IsStochasticOracle` with
$$\sigma^2 = 2 V_0 + 4\Lambda^2 \|z^\star\|^2, \qquad
  \kappa = 1 + \frac{4\Lambda^2}{\sigma_{\min}(\bar{A})^2}.$$ -/
theorem finiteSumSaddle_isStochasticOracle {n d : ℕ} (hn : 0 < n)
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d))
    (zStar : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hzStar : finiteSumSaddleOp A b c zStar = 0)
    {σmin : ℝ} (hσmin_pos : 0 < σmin)
    (hσmin₁ : ∀ v : EuclideanSpace ℝ (Fin d), σmin * ‖v‖ ≤ ‖finiteSumSaddleMeanA A v‖)
    (hσmin₂ : ∀ u : EuclideanSpace ℝ (Fin d),
      σmin * ‖u‖ ≤ ‖(finiteSumSaddleMeanA A).adjoint u‖) :
    let ν : Measure (Fin n) := Measure.uniformOfFinset Finset.univ
    let F := finiteSumSaddleOp A b c
    let FHat := finiteSumSaddleOracle A b c
    let V₀ : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n,
      (‖b i - finiteSumSaddleMeanVec b‖ ^ 2 + ‖c i - finiteSumSaddleMeanVec c‖ ^ 2)
    let Λsq : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ‖A i - finiteSumSaddleMeanA A‖ ^ 2
    let σ : ℝ := Real.sqrt (2 * V₀ + 4 * Λsq * ‖zStar‖ ^ 2)
    let κ : ℝ := 1 + 4 * Λsq / σmin ^ 2
    IsStochasticOracle ν F FHat σ κ := by
  intro ν F FHat V₀ Λsq σ κ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_ne : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    have hfilt : (Finset.univ.filter (fun x : Fin n ↦ x ∈ Set.univ)) = Finset.univ := by
      ext y; simp
    have heq : ((Finset.univ.filter (fun x : Fin n ↦ x ∈ Set.univ)).card : ENNReal) /
        (Finset.univ : Finset (Fin n)).card = 1 := by
      rw [hfilt, Finset.card_univ, Fintype.card_fin,
        ENNReal.div_self hn_ne (ENNReal.natCast_ne_top n)]
    calc ν Set.univ
        = 1 := by simpa [ν, Measure.uniformOfFinset_apply] using heq
      _ < ⊤ := ENNReal.one_lt_top⟩
  have hV₀_nonneg : 0 ≤ V₀ := by
    dsimp only [V₀]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hΛ_nonneg : 0 ≤ Λsq := by
    dsimp only [Λsq]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    positivity
  have hmeas : Measurable (Function.uncurry FHat) := by
    have hcont : Continuous (Function.uncurry FHat) := by
      rw [continuous_prod_of_discrete_right]
      intro i
      change Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        WithLp.toLp 2 (b i + A i z.ofLp.2, -((A i).adjoint z.ofLp.1 + c i)))
      fun_prop
    exact hcont.measurable
  have hint_sq : ∀ z, Integrable (fun i : Fin n ↦ ‖FHat z i‖ ^ 2) ν :=
    fun _ ↦ Integrable.of_finite
  have hunif : ∀ i : Fin n, ν.real {i} = 1 / (n : ℝ) := by
    intro i
    dsimp only [ν]
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i),
      Finset.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hunbiased : ∀ z, ∫ i : Fin n, FHat z i ∂ν = F z := by
    intro z
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hunif, ← Finset.smul_sum]
    exact finiteSumSaddle_mean_eq A b c z
  refine ⟨hσ_nonneg, hκ_pos, hmeas, hint_sq, hunbiased, fun z ↦ ?_⟩
  have hint_eq : ∫ i : Fin n, ‖FHat z i‖ ^ 2 ∂ν =
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖FHat z i‖ ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hunif, smul_eq_mul, ← Finset.mul_sum]
  rw [hint_eq, finiteSumSaddle_var_decomp hn (FHat z) (F z)
    (finiteSumSaddle_mean_eq A b c z).symm]
  have hdev_bound : (1 / (n : ℝ)) * ∑ i : Fin n, ‖FHat z i - F z‖ ^ 2 ≤
      2 * V₀ + 2 * Λsq * ‖z‖ ^ 2 := by
    have hterm : ∀ i : Fin n, ‖FHat z i - F z‖ ^ 2 ≤
        2 * (‖b i - finiteSumSaddleMeanVec b‖ ^ 2 + ‖c i - finiteSumSaddleMeanVec c‖ ^ 2) +
          2 * ‖A i - finiteSumSaddleMeanA A‖ ^ 2 * ‖z‖ ^ 2 := by
      intro i
      have h1 : ‖FHat z i - F z‖ ^ 2 =
          ‖(b i - finiteSumSaddleMeanVec b) +
              (A i - finiteSumSaddleMeanA A) z.ofLp.2‖ ^ 2 +
            ‖(A i - finiteSumSaddleMeanA A).adjoint z.ofLp.1 +
              (c i - finiteSumSaddleMeanVec c)‖ ^ 2 := by
        dsimp only [FHat, F, finiteSumSaddleOracle, finiteSumSaddleOp]
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖b i + A i z.ofLp.2 -
              (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A z.ofLp.2)‖ ^ 2 +
            ‖-((A i).adjoint z.ofLp.1 + c i) -
              -((finiteSumSaddleMeanA A).adjoint z.ofLp.1 + finiteSumSaddleMeanVec c)‖ ^ 2 = _
        have heq1 : b i + A i z.ofLp.2 -
              (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A z.ofLp.2) =
            (b i - finiteSumSaddleMeanVec b) +
              (A i - finiteSumSaddleMeanA A) z.ofLp.2 := by
          rw [sub_apply]
          abel
        have heq2 : -((A i).adjoint z.ofLp.1 + c i) -
              -((finiteSumSaddleMeanA A).adjoint z.ofLp.1 + finiteSumSaddleMeanVec c) =
            -((A i - finiteSumSaddleMeanA A).adjoint z.ofLp.1 +
              (c i - finiteSumSaddleMeanVec c)) := by
          rw [map_sub, sub_apply]
          abel
        rw [heq1, heq2, norm_neg]
      have h2 : ‖(b i - finiteSumSaddleMeanVec b) +
            (A i - finiteSumSaddleMeanA A) z.ofLp.2‖ ^ 2 ≤
          2 * ‖b i - finiteSumSaddleMeanVec b‖ ^ 2 +
            2 * ‖A i - finiteSumSaddleMeanA A‖ ^ 2 * ‖z.ofLp.2‖ ^ 2 := by
        have ha := norm_add_sq_le_two_mul_sq (b i - finiteSumSaddleMeanVec b)
          ((A i - finiteSumSaddleMeanA A) z.ofLp.2)
        have hb : ‖(A i - finiteSumSaddleMeanA A) z.ofLp.2‖ ^ 2 ≤
            ‖A i - finiteSumSaddleMeanA A‖ ^ 2 * ‖z.ofLp.2‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        nlinarith
      have h3 : ‖(A i - finiteSumSaddleMeanA A).adjoint z.ofLp.1 +
            (c i - finiteSumSaddleMeanVec c)‖ ^ 2 ≤
          2 * ‖A i - finiteSumSaddleMeanA A‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 +
            2 * ‖c i - finiteSumSaddleMeanVec c‖ ^ 2 := by
        have ha := norm_add_sq_le_two_mul_sq ((A i - finiteSumSaddleMeanA A).adjoint z.ofLp.1)
          (c i - finiteSumSaddleMeanVec c)
        have hadj : ‖(A i - finiteSumSaddleMeanA A).adjoint‖ = ‖A i - finiteSumSaddleMeanA A‖ :=
          ContinuousLinearMap.adjoint.norm_map (A i - finiteSumSaddleMeanA A)
        have hb : ‖(A i - finiteSumSaddleMeanA A).adjoint z.ofLp.1‖ ^ 2 ≤
            ‖A i - finiteSumSaddleMeanA A‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 := by
          rw [← hadj, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        nlinarith
      have hz_sq : ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 = ‖z‖ ^ 2 :=
        (WithLp.prod_norm_sq_eq_of_L2 z).symm
      nlinarith
    have hsum_le : ∑ i : Fin n, ‖FHat z i - F z‖ ^ 2 ≤
        2 * (∑ i : Fin n, (‖b i - finiteSumSaddleMeanVec b‖ ^ 2 +
          ‖c i - finiteSumSaddleMeanVec c‖ ^ 2)) +
        2 * (∑ i : Fin n, ‖A i - finiteSumSaddleMeanA A‖ ^ 2) * ‖z‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h1
      exact h1
    have hn_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_le hn_nonneg
    dsimp only [V₀, Λsq]
    linarith
  have hFz_lower : σmin ^ 2 * ‖z - zStar‖ ^ 2 ≤ ‖F z‖ ^ 2 := by
    have hz_norm_sq : ‖z - zStar‖ ^ 2 =
        ‖z.ofLp.1 - zStar.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - zStar.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z - zStar)
    have hFz_diff : F z = F z - F zStar := by
      dsimp only [F]
      rw [hzStar, sub_zero]
    rw [hz_norm_sq, hFz_diff]
    dsimp only [F, finiteSumSaddleOp]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change σmin ^ 2 * (‖z.ofLp.1 - zStar.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - zStar.ofLp.2‖ ^ 2) ≤
        ‖finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A z.ofLp.2 -
          (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A zStar.ofLp.2)‖ ^ 2 +
        ‖-((finiteSumSaddleMeanA A).adjoint z.ofLp.1 + finiteSumSaddleMeanVec c) -
          -((finiteSumSaddleMeanA A).adjoint zStar.ofLp.1 + finiteSumSaddleMeanVec c)‖ ^ 2
    have h1 : finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A z.ofLp.2 -
          (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A zStar.ofLp.2) =
        finiteSumSaddleMeanA A (z.ofLp.2 - zStar.ofLp.2) := by
      rw [map_sub]
      abel
    have h2 : -((finiteSumSaddleMeanA A).adjoint z.ofLp.1 + finiteSumSaddleMeanVec c) -
          -((finiteSumSaddleMeanA A).adjoint zStar.ofLp.1 + finiteSumSaddleMeanVec c) =
        -((finiteSumSaddleMeanA A).adjoint (z.ofLp.1 - zStar.ofLp.1)) := by
      rw [map_sub]
      abel
    rw [h1, h2, norm_neg]
    have hlow1 : σmin ^ 2 * ‖z.ofLp.2 - zStar.ofLp.2‖ ^ 2 ≤
        ‖finiteSumSaddleMeanA A (z.ofLp.2 - zStar.ofLp.2)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hσmin₁ _) 2
    have hlow2 : σmin ^ 2 * ‖z.ofLp.1 - zStar.ofLp.1‖ ^ 2 ≤
        ‖(finiteSumSaddleMeanA A).adjoint (z.ofLp.1 - zStar.ofLp.1)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hσmin₂ _) 2
    linarith
  have hz_split : ‖z‖ ^ 2 ≤ 2 * ‖z - zStar‖ ^ 2 + 2 * ‖zStar‖ ^ 2 := by
    have h1 : z = (z - zStar) + zStar := by abel
    have h2 := norm_add_sq_le_two_mul_sq (z - zStar) zStar
    rwa [← h1] at h2
  have hσ_sq : σ ^ 2 = 2 * V₀ + 4 * Λsq * ‖zStar‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hΛ_term : 2 * Λsq * ‖z‖ ^ 2 ≤
      4 * Λsq * ‖zStar‖ ^ 2 + (4 * Λsq / σmin ^ 2) * ‖F z‖ ^ 2 := by
    have h1 : 2 * Λsq * ‖z‖ ^ 2 ≤ 4 * Λsq * ‖z - zStar‖ ^ 2 + 4 * Λsq * ‖zStar‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hz_split (by positivity : 0 ≤ 2 * Λsq)
      linarith
    have h2 : 4 * Λsq * ‖z - zStar‖ ^ 2 ≤ (4 * Λsq / σmin ^ 2) * ‖F z‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hσmin_pos)]
      have h := mul_le_mul_of_nonneg_left hFz_lower (by positivity : 0 ≤ 4 * Λsq)
      linarith
    linarith
  dsimp only [κ]
  linarith

/-- Diagonal rank-1 linear map sending `v` to `c * v k` in coordinate `k`. -/
noncomputable def diagEntryLin (d : ℕ) (k : Fin d) (c : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j = k then c * v k else 0)
      map_add' := fun u v ↦ by
        ext j
        by_cases h : j = k <;> simp [h, mul_add]
      map_smul' := fun r v ↦ by
        ext j
        by_cases h : j = k
        · simp [h]; ring
        · simp [h] }

/-- **Explicit `n = d = 10` finite-sum multiplicative-noise oracle verification**:
With `A_i = \mathrm{diag}(0, \dots, \lambda_i, \dots, 0)` where
`\lambda_i = 0.1 + 0.1 i \in [0.1, 1]`, uniform sampling over `Fin 10` satisfies
`IsStochasticOracle` with `\sigma_{\min}(\bar{A}) = 1/100` and strictly multiplicative variance
growth `\kappa > 1`. -/
theorem finiteSumSaddle10_isStochasticOracle :
    let A : Fin 10 → EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
      fun i ↦ diagEntryLin 10 i ((1 + (i : ℝ)) / 10)
    let b : Fin 10 → EuclideanSpace ℝ (Fin 10) := fun _ ↦ 0
    let c : Fin 10 → EuclideanSpace ℝ (Fin 10) := fun _ ↦ 0
    let ν : Measure (Fin 10) := Measure.uniformOfFinset Finset.univ
    let F := finiteSumSaddleOp A b c
    let FHat := finiteSumSaddleOracle A b c
    let Λsq : ℝ := (1 / (10 : ℝ)) * ∑ i : Fin 10, ‖A i - finiteSumSaddleMeanA A‖ ^ 2
    let κ : ℝ := 1 + 4 * Λsq / (1 / 100 : ℝ) ^ 2
    IsStochasticOracle ν F FHat 0 κ ∧ 1 < κ := by
  intro A b c ν F FHat Λsq κ
  have hzStar : F 0 = 0 := by
    apply WithLp.ofLp_injective
    ext j <;> simp [F, finiteSumSaddleOp, finiteSumSaddleMeanVec, b, c]
  have hmean_apply : ∀ (v : EuclideanSpace ℝ (Fin 10)) (j : Fin 10),
      (finiteSumSaddleMeanA A v) j = ((1 + (j : ℝ)) / 100) * v j := by
    intro v j
    simp only [finiteSumSaddleMeanA, FunLike.coe_smul, FunLike.coe_sum,
      Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, smul_eq_mul]
    have hdiag : ∀ i : Fin 10, (A i v).ofLp j =
        if j = i then ((1 + (i : ℝ)) / 10) * v.ofLp i else 0 := by
      intro i
      dsimp only [A, diagEntryLin]
      rfl
    simp_rw [hdiag]
    rw [Finset.sum_ite_eq Finset.univ j (fun k ↦ ((1 + (k : ℝ)) / 10) * v.ofLp k)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hmean_selfAdj : (finiteSumSaddleMeanA A).adjoint = finiteSumSaddleMeanA A := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hmean_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hσmin₁ : ∀ v : EuclideanSpace ℝ (Fin 10),
      (1 / 100 : ℝ) * ‖v‖ ≤ ‖finiteSumSaddleMeanA A v‖ := by
    intro v
    have hsq : ((1 / 100 : ℝ) * ‖v‖) ^ 2 ≤ ‖finiteSumSaddleMeanA A v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hmean_apply, mul_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hle : (1 / 100 : ℝ) ^ 2 ≤ ((1 + (j : ℝ)) / 100) ^ 2 := by
        gcongr
        linarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
  have hσmin₂ : ∀ u : EuclideanSpace ℝ (Fin 10),
      (1 / 100 : ℝ) * ‖u‖ ≤ ‖(finiteSumSaddleMeanA A).adjoint u‖ := by
    rw [hmean_selfAdj]
    exact hσmin₁
  have horacle := finiteSumSaddle_isStochasticOracle (by norm_num : 0 < 10) A b c 0 hzStar
    (by norm_num : (0 : ℝ) < 1 / 100) hσmin₁ hσmin₂
  dsimp only at horacle
  have hV₀ : (1 / (10 : ℝ)) * ∑ i : Fin 10,
      (‖b i - finiteSumSaddleMeanVec b‖ ^ 2 + ‖c i - finiteSumSaddleMeanVec c‖ ^ 2) = 0 := by
    simp [b, c, finiteSumSaddleMeanVec]
  have hσ_zero : Real.sqrt (2 * ((1 / (10 : ℝ)) * ∑ i : Fin 10,
      (‖b i - finiteSumSaddleMeanVec b‖ ^ 2 + ‖c i - finiteSumSaddleMeanVec c‖ ^ 2)) +
      4 * ((1 / (10 : ℝ)) * ∑ i : Fin 10, ‖A i - finiteSumSaddleMeanA A‖ ^ 2) *
        ‖(0 : WithLp 2 (EuclideanSpace ℝ (Fin 10) ×
          EuclideanSpace ℝ (Fin 10)))‖ ^ 2) = 0 := by
    rw [hV₀]
    simp
  have horacle' : IsStochasticOracle ν F FHat 0 κ := by
    convert horacle using 2
    simpa [Λsq] using hσ_zero.symm
  refine ⟨horacle', ?_⟩
  have hpos_term : 0 < ‖A 0 - finiteSumSaddleMeanA A‖ ^ 2 := by
    have heval : (9 / 100 : ℝ) ≤ ‖(A 0 - finiteSumSaddleMeanA A) (EuclideanSpace.single 0 1)‖ := by
      have h0 :
          ((A 0 - finiteSumSaddleMeanA A) (EuclideanSpace.single 0 1)) 0 = (9 / 100 : ℝ) := by
        rw [sub_apply, PiLp.sub_apply]
        have hs0 : (EuclideanSpace.single (0 : Fin 10) (1 : ℝ)) 0 = 1 := by simp
        have hA0 : (A 0 (EuclideanSpace.single 0 (1 : ℝ))) 0 = (1 / 10 : ℝ) := by
          dsimp only [A, diagEntryLin]
          simp
        have hm0 := hmean_apply (EuclideanSpace.single 0 (1 : ℝ)) 0
        rw [hs0, mul_one] at hm0
        rw [hA0, hm0]
        norm_num
      have hnorm0 : ‖((A 0 - finiteSumSaddleMeanA A) (EuclideanSpace.single 0 1)) 0‖ ≤
          ‖(A 0 - finiteSumSaddleMeanA A) (EuclideanSpace.single 0 1)‖ :=
        PiLp.norm_apply_le _ 0
      rw [h0, Real.norm_of_nonneg (by norm_num)] at hnorm0
      exact hnorm0
    have hunit : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 10))‖ = 1 := by
      simp
    have hop : (9 / 100 : ℝ) ≤ ‖A 0 - finiteSumSaddleMeanA A‖ := by
      have h1 := ContinuousLinearMap.le_opNorm (A 0 - finiteSumSaddleMeanA A)
        (EuclideanSpace.single 0 (1 : ℝ))
      rw [hunit, mul_one] at h1
      linarith
    positivity
  have hΛ_pos : 0 < Λsq := by
    dsimp only [Λsq]
    have hmem : (0 : Fin 10) ∈ Finset.univ := Finset.mem_univ 0
    have hle := Finset.single_le_sum (f := fun i : Fin 10 ↦ ‖A i - finiteSumSaddleMeanA A‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) hmem
    exact mul_pos (by positivity) (lt_of_lt_of_le hpos_term hle)
  have hdiv_pos : 0 < 4 * Λsq / (1 / 100 : ℝ) ^ 2 := div_pos (by positivity) (by positivity)
  dsimp only [κ]
  linarith

end FiniteSumStochasticOracle

/-! ### Appendix C.5: Monotone 1-Lipschitz QP Lagrangian -/

section MonotoneQPLagrangian

/-- Upper-bidiagonal linear operator `A : ℝ^n → ℝ^n` (after Yoon–Ryu):
`(A x)_i = \frac{1}{4}(-x_i + x_{i+1})` for `i + 1 < n` and
`(A x)_{n-1} = \frac{1}{4} x_{n-1}`. -/
noncomputable def qpALin (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦
    if h : i.1 + 1 < n then (1 / 4 : ℝ) * (-x i + x ⟨i.1 + 1, h⟩) else (1 / 4 : ℝ) * x i)
  map_add' x y := by
    ext i
    by_cases h : i.1 + 1 < n <;> simp [h] <;> ring
  map_smul' r x := by
    ext i
    by_cases h : i.1 + 1 < n <;> simp [h] <;> ring

/-- Continuous linear operator `qpA n` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def qpA (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (qpALin n).toContinuousLinearMap

private lemma qpA_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (qpA n x) i =
      if h : i.1 + 1 < n then (1 / 4 : ℝ) * (-x i + x ⟨i.1 + 1, h⟩) else (1 / 4 : ℝ) * x i :=
  rfl

/-- Norm bound `‖A x‖^2 ≤ \frac{1}{4} ‖x‖^2` (`‖A‖ ≤ 1/2`) for all `n`. -/
theorem norm_qpA_apply_sq_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖qpA n x‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, qpA_apply]
  have hterm : ∀ i : Fin n,
      (if h : i.1 + 1 < n then (1 / 4 : ℝ) * (-x i + x ⟨i.1 + 1, h⟩) else (1 / 4 : ℝ) * x i) ^ 2 ≤
        (1 / 8 : ℝ) * (x i) ^ 2 +
          (if h : i.1 + 1 < n then (1 / 8 : ℝ) * (x ⟨i.1 + 1, h⟩) ^ 2 else 0) := by
    intro i
    split_ifs with h
    · nlinarith [sq_nonneg (x i + x ⟨i.1 + 1, h⟩)]
    · nlinarith [sq_nonneg (x i)]
  have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n)
  let shift : Fin n → Fin n := fun i ↦ if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i
  have hshift_sum :
      (∑ i : Fin n, if h : i.1 + 1 < n then (1 / 8 : ℝ) * (x ⟨i.1 + 1, h⟩) ^ 2 else 0) ≤
        (1 / 8 : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
    have hfilt :
        (∑ i : Fin n, if h : i.1 + 1 < n then (1 / 8 : ℝ) * (x ⟨i.1 + 1, h⟩) ^ 2 else 0) =
          ∑ i ∈ s, (1 / 8 : ℝ) * (x (shift i)) ^ 2 := by
      have h1 :
          (∑ i : Fin n, if h : i.1 + 1 < n then (1 / 8 : ℝ) * (x ⟨i.1 + 1, h⟩) ^ 2 else 0) =
            ∑ i ∈ Finset.univ, if i ∈ s then (1 / 8 : ℝ) * (x (shift i)) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : i.1 + 1 < n
        · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          simp [h, his, shift]
        · have his : i ∉ s := fun hc ↦ h (Finset.mem_filter.mp hc).2
          simp [h, his]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    have hinj : Set.InjOn shift s := by
      intro i hi j hj hij
      have hi' : i.1 + 1 < n := (Finset.mem_filter.mp hi).2
      have hj' : j.1 + 1 < n := (Finset.mem_filter.mp hj).2
      simp only [shift, hi', hj', ↓reduceDIte, Fin.mk.injEq] at hij
      exact Fin.ext (by omega)
    have himg : ∑ i ∈ s, (1 / 8 : ℝ) * (x (shift i)) ^ 2 =
        ∑ j ∈ s.image shift, (1 / 8 : ℝ) * (x j) ^ 2 :=
      (Finset.sum_image (f := fun j : Fin n ↦ (1 / 8 : ℝ) * (x j) ^ 2)
        (fun i hi j hj hij ↦ hinj hi hj hij)).symm
    have hsub : ∑ j ∈ s.image shift, (1 / 8 : ℝ) * (x j) ^ 2 ≤
        ∑ j : Fin n, (1 / 8 : ℝ) * (x j) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
    rw [hfilt, himg]
    exact hsub.trans_eq (Finset.mul_sum _ _ _).symm
  linarith

/-- Operator norm bound `‖qpA n‖ ≤ 1/2`. -/
theorem norm_qpA_le_half (n : ℕ) : ‖qpA n‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖qpA n x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
    have h1 := norm_qpA_apply_sq_le n x
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Right-hand side vector `b = \frac{1}{4}(1, \dots, 1)^\top`. -/
noncomputable def qpB (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 4 : ℝ))

/-- Linear objective vector `h = \frac{1}{4}(0, \dots, 0, 1)^\top`. -/
noncomputable def qpHVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.1 + 1 = n then (1 / 4 : ℝ) else 0)

/-- Quadratic programming Lagrangian
`L(x, y) = \frac{1}{2} x^\top H x - h^\top x - \langle A x - b, y \rangle`
with `H = 2 A^\top A`. -/
noncomputable def qpLagrangian (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖qpA n z.1‖ ^ 2 - ⟪qpHVec n, z.1⟫_ℝ - ⟪qpA n z.1 - qpB n, z.2⟫_ℝ

/-- Explicit formula for the saddle gradient operator
`G(x, y) = (2 A^\top A x - h - A^\top y, A x - b)` of `qpLagrangian n`. -/
theorem saddleGradOp_qpLagrangian_eq (n : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    saddleGradOp (qpLagrangian n) z =
      WithLp.toLp 2
        ((2 : ℝ) • (qpA n).adjoint (qpA n z.ofLp.1) - qpHVec n - (qpA n).adjoint z.ofLp.2,
         qpA n z.ofLp.1 - qpB n) := by
  rw [saddleGradOp_def]
  set x := z.ofLp.1
  set y := z.ofLp.2
  have hx : gradient (fun u : EuclideanSpace ℝ (Fin n) ↦ qpLagrangian n (u, y)) x =
      (2 : ℝ) • (qpA n).adjoint (qpA n x) - qpHVec n - (qpA n).adjoint y := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨4 * c, by positivity, fun x' hx' ↦ ?_⟩
    set h := x' - x
    have hx'eq : x' = x + h := (add_sub_cancel x x').symm
    have hdiff : qpLagrangian n (x', y) - qpLagrangian n (x, y) -
        ⟪(2 : ℝ) • (qpA n).adjoint (qpA n x) - qpHVec n - (qpA n).adjoint y, h⟫_ℝ =
        ‖qpA n h‖ ^ 2 := by
      rw [hx'eq]
      dsimp only [qpLagrangian]
      rw [map_add, norm_add_sq_real, inner_add_right]
      have hadj1 : ⟪qpA n x, qpA n h⟫_ℝ = ⟪(qpA n).adjoint (qpA n x), h⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left (qpA n) h (qpA n x)).symm
      have hsub_add : qpA n x + qpA n h - qpB n = (qpA n x - qpB n) + qpA n h := by abel
      rw [hsub_add, inner_add_left]
      have hadj2 : ⟪qpA n h, y⟫_ℝ = ⟪(qpA n).adjoint y, h⟫_ℝ := by
        rw [real_inner_comm]
        exact (ContinuousLinearMap.adjoint_inner_left (qpA n) h y).symm
      have hlin :
          ⟪(2 : ℝ) • (qpA n).adjoint (qpA n x) - qpHVec n - (qpA n).adjoint y, h⟫_ℝ =
          2 * ⟪(qpA n).adjoint (qpA n x), h⟫_ℝ - ⟪qpHVec n, h⟫_ℝ - ⟪(qpA n).adjoint y, h⟫_ℝ := by
        simp only [inner_sub_left, real_inner_smul_left]
      rw [hadj1, hadj2, hlin]
      ring
    rw [hdiff, Real.norm_of_nonneg (sq_nonneg _)]
    have hAh : ‖qpA n h‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖h‖ ^ 2 := norm_qpA_apply_sq_le n h
    have hh_norm : ‖h‖ < 4 * c := by simpa [h, dist_eq_norm] using hx'
    nlinarith [norm_nonneg h]
  have hy : gradient (fun v : EuclideanSpace ℝ (Fin n) ↦ qpLagrangian n (x, v)) y =
      -(qpA n x - qpB n) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_isLittleO]
    have hzero : (fun y' : EuclideanSpace ℝ (Fin n) ↦
        qpLagrangian n (x, y') - qpLagrangian n (x, y) - ⟪-(qpA n x - qpB n), y' - y⟫_ℝ) = 0 := by
      ext y'
      dsimp only [qpLagrangian, Pi.zero_apply]
      have hy'eq : y' = y + (y' - y) := by abel
      rw [hy'eq, inner_add_right, inner_neg_left]
      simp only [add_sub_cancel_left]
      ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  rw [hx, hy, neg_neg]

/-- The saddle gradient operator of `qpLagrangian n` is monotone for every `n : ℕ`. -/
theorem isMonotoneOperator_qpSaddleOp (n : ℕ) :
    IsMonotoneOperator (saddleGradOp (qpLagrangian n)) := by
  intro u v
  rw [saddleGradOp_qpLagrangian_eq, saddleGradOp_qpLagrangian_eq]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  set dx := u.ofLp.1 - v.ofLp.1
  set dy := u.ofLp.2 - v.ofLp.2
  have h1 : (2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n -
        (qpA n).adjoint u.ofLp.2 -
      ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n -
        (qpA n).adjoint v.ofLp.2) =
      (2 : ℝ) • (qpA n).adjoint (qpA n dx) - (qpA n).adjoint dy := by
    have hadj_dx : (qpA n).adjoint (qpA n u.ofLp.1) - (qpA n).adjoint (qpA n v.ofLp.1) =
        (qpA n).adjoint (qpA n dx) := by
      rw [← map_sub, ← map_sub]
    have hadj_dy : (qpA n).adjoint u.ofLp.2 - (qpA n).adjoint v.ofLp.2 = (qpA n).adjoint dy := by
      rw [← map_sub]
    calc (2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n - (qpA n).adjoint u.ofLp.2 -
          ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n - (qpA n).adjoint v.ofLp.2)
        = (2 : ℝ) • ((qpA n).adjoint (qpA n u.ofLp.1) - (qpA n).adjoint (qpA n v.ofLp.1)) -
            ((qpA n).adjoint u.ofLp.2 - (qpA n).adjoint v.ofLp.2) := by
          rw [smul_sub]
          abel
      _ = (2 : ℝ) • (qpA n).adjoint (qpA n dx) - (qpA n).adjoint dy := by
          rw [hadj_dx, hadj_dy]
  have h2 : qpA n u.ofLp.1 - qpB n - (qpA n v.ofLp.1 - qpB n) = qpA n dx := by
    have hsub : qpA n u.ofLp.1 - qpA n v.ofLp.1 = qpA n dx := (map_sub (qpA n) _ _).symm
    calc qpA n u.ofLp.1 - qpB n - (qpA n v.ofLp.1 - qpB n)
        = qpA n u.ofLp.1 - qpA n v.ofLp.1 := by abel
      _ = qpA n dx := hsub
  have hadj1 : ⟪(qpA n).adjoint (qpA n dx), dx⟫_ℝ = ‖qpA n dx‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left (qpA n) dx (qpA n dx), real_inner_self_eq_norm_sq]
  have hadj2 : ⟪(qpA n).adjoint dy, dx⟫_ℝ = ⟪qpA n dx, dy⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left (qpA n) dx dy, real_inner_comm]
  rw [h1, h2, inner_sub_left, real_inner_smul_left, hadj1, hadj2]
  linarith [sq_nonneg ‖qpA n dx‖]

/-- The saddle gradient operator of `qpLagrangian n` is `1`-Lipschitz for every `n : ℕ`. -/
theorem isLipschitzOperator_qpSaddleOp (n : ℕ) :
    IsLipschitzOperator 1 (saddleGradOp (qpLagrangian n)) := by
  intro u v
  rw [saddleGradOp_qpLagrangian_eq, saddleGradOp_qpLagrangian_eq]
  set dx := u.ofLp.1 - v.ofLp.1
  set dy := u.ofLp.2 - v.ofLp.2
  have hnormA : ‖qpA n‖ ≤ 1 / 2 := norm_qpA_le_half n
  have hnormAdj : ‖(qpA n).adjoint‖ ≤ 1 / 2 := by
    simpa [ContinuousLinearMap.adjoint.norm_map] using hnormA
  have hdx_sq : ‖qpA n dx‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖dx‖ ^ 2 := norm_qpA_apply_sq_le n dx
  have hdy_sq : ‖(qpA n).adjoint dy‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖dy‖ ^ 2 := by
    have h1 : ‖(qpA n).adjoint dy‖ ≤ (1 / 2 : ℝ) * ‖dy‖ :=
      (ContinuousLinearMap.le_opNorm _ dy).trans
        (mul_le_mul_of_nonneg_right hnormAdj (norm_nonneg _))
    have h2 : ‖(qpA n).adjoint dy‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖dy‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have h2Adx_sq : ‖(2 : ℝ) • (qpA n).adjoint (qpA n dx)‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖dx‖ ^ 2 := by
    have h1 : ‖(qpA n).adjoint (qpA n dx)‖ ≤ (1 / 2 : ℝ) * ‖qpA n dx‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hnormAdj (norm_nonneg _))
    have h2 : ‖(2 : ℝ) • (qpA n).adjoint (qpA n dx)‖ = 2 * ‖(qpA n).adjoint (qpA n dx)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h3 : ‖(2 : ℝ) • (qpA n).adjoint (qpA n dx)‖ ≤ ‖qpA n dx‖ := by linarith
    have h4 : ‖(2 : ℝ) • (qpA n).adjoint (qpA n dx)‖ ^ 2 ≤ ‖qpA n dx‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    exact h4.trans hdx_sq
  have hsq :
      ‖WithLp.toLp 2
          ((2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n - (qpA n).adjoint u.ofLp.2,
           qpA n u.ofLp.1 - qpB n) -
        WithLp.toLp 2
          ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n - (qpA n).adjoint v.ofLp.2,
           qpA n v.ofLp.1 - qpB n)‖ ^ 2 ≤
      ((1 : ℝ) * ‖u - v‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n - (qpA n).adjoint u.ofLp.2 -
          ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n - (qpA n).adjoint v.ofLp.2)‖ ^ 2 +
        ‖qpA n u.ofLp.1 - qpB n - (qpA n v.ofLp.1 - qpB n)‖ ^ 2 ≤
      ((1 : ℝ) * ‖u - v‖) ^ 2
    have h1 : (2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n -
          (qpA n).adjoint u.ofLp.2 -
        ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n -
          (qpA n).adjoint v.ofLp.2) =
        (2 : ℝ) • (qpA n).adjoint (qpA n dx) - (qpA n).adjoint dy := by
      have hsub1 : qpA n u.ofLp.1 - qpA n v.ofLp.1 = qpA n dx := (map_sub (qpA n) _ _).symm
      have hsub2 : (qpA n).adjoint (qpA n u.ofLp.1) - (qpA n).adjoint (qpA n v.ofLp.1) =
          (qpA n).adjoint (qpA n dx) := by
        rw [← map_sub, hsub1]
      have hsub3 : (qpA n).adjoint u.ofLp.2 - (qpA n).adjoint v.ofLp.2 = (qpA n).adjoint dy :=
        (map_sub (qpA n).adjoint _ _).symm
      calc (2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) - qpHVec n - (qpA n).adjoint u.ofLp.2 -
            ((2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1) - qpHVec n - (qpA n).adjoint v.ofLp.2)
          = ((2 : ℝ) • (qpA n).adjoint (qpA n u.ofLp.1) -
              (2 : ℝ) • (qpA n).adjoint (qpA n v.ofLp.1)) -
              ((qpA n).adjoint u.ofLp.2 - (qpA n).adjoint v.ofLp.2) := by abel
        _ = (2 : ℝ) • (qpA n).adjoint (qpA n dx) - (qpA n).adjoint dy := by
            rw [← smul_sub, hsub2, hsub3]
    have h2 : qpA n u.ofLp.1 - qpB n - (qpA n v.ofLp.1 - qpB n) = qpA n dx := by
      have hsub : qpA n u.ofLp.1 - qpA n v.ofLp.1 = qpA n dx := (map_sub (qpA n) _ _).symm
      calc qpA n u.ofLp.1 - qpB n - (qpA n v.ofLp.1 - qpB n)
          = qpA n u.ofLp.1 - qpA n v.ofLp.1 := by abel
        _ = qpA n dx := hsub
    rw [h1, h2]
    have htri := norm_sub_sq_le_two_mul_sq ((2 : ℝ) • (qpA n).adjoint (qpA n dx))
      ((qpA n).adjoint dy)
    have huv : ‖u - v‖ ^ 2 = ‖dx‖ ^ 2 + ‖dy‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [one_mul, huv]
    nlinarith [sq_nonneg ‖dx‖, sq_nonneg ‖dy‖]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Explicit primal saddle-point coordinate `x^\star_i = i - 198` for `n = 200`. -/
noncomputable def qpXStar200 : EuclideanSpace ℝ (Fin 200) :=
  WithLp.toLp 2 (fun i : Fin 200 ↦ (i : ℝ) - 198)

/-- Explicit dual saddle-point coordinate `y^\star_i = -1/2` (`i = 199`) and `1/2` (`i < 199`)
for `n = 200`. -/
noncomputable def qpYStar200 : EuclideanSpace ℝ (Fin 200) :=
  WithLp.toLp 2 (fun i : Fin 200 ↦ if i.1 + 1 = 200 then (-1 / 2 : ℝ) else (1 / 2 : ℝ))

private lemma qpA_qpXStar200 : qpA 200 qpXStar200 = qpB 200 := by
  ext i
  rw [qpA_apply]
  simp only [qpXStar200, qpB, WithLp.ofLp_toLp]
  split_ifs with h
  · change (1 / 4 : ℝ) * (-((i : ℝ) - 198) + (((i.1 + 1 : ℕ) : ℝ) - 198)) = 1 / 4
    push_cast
    ring
  · have hi : i.1 = 199 := by omega
    rw [hi]
    norm_num

private lemma qpA_adjoint_eLast (n : ℕ) :
    (qpA n).adjoint (WithLp.toLp 2 (fun i : Fin n ↦ if i.1 + 1 = n then (1 : ℝ) else 0)) =
      qpHVec n := by
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i.1 + 1 = n then (1 : ℝ) else 0)
  have hinner : ∀ w : EuclideanSpace ℝ (Fin n), ⟪(qpA n).adjoint z - qpHVec n, w⟫_ℝ = 0 := by
    intro w
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left (qpA n) w z]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, qpA_apply,
      qpHVec, z]
    have hsum : ∑ i : Fin n,
        (if i.1 + 1 = n then (1 : ℝ) else 0) *
          (if h : i.1 + 1 < n then (1 / 4 : ℝ) * (-w.ofLp i + w.ofLp ⟨i.1 + 1, h⟩)
            else (1 / 4 : ℝ) * w.ofLp i) =
        ∑ i : Fin n, (if i.1 + 1 = n then (1 / 4 : ℝ) else 0) * w.ofLp i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases heq : i.1 + 1 = n
      · simp only [heq, ↓reduceIte, one_mul]
        split_ifs with hlt
        · exact False.elim (lt_irrefl n hlt)
        · ring
      · simp only [heq, ↓reduceIte, zero_mul]
    have hcomm : ∑ x : Fin n,
        (if h : x.1 + 1 < n then (1 / 4 : ℝ) * (-w.ofLp x + w.ofLp ⟨x.1 + 1, h⟩)
          else (1 / 4 : ℝ) * w.ofLp x) *
        (if x.1 + 1 = n then (1 : ℝ) else 0) =
        ∑ i : Fin n, (if i.1 + 1 = n then (1 : ℝ) else 0) *
          (if h : i.1 + 1 < n then (1 / 4 : ℝ) * (-w.ofLp i + w.ofLp ⟨i.1 + 1, h⟩)
            else (1 / 4 : ℝ) * w.ofLp i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcomm2 : ∑ x : Fin n, w.ofLp x * (if x.1 + 1 = n then (1 / 4 : ℝ) else 0) =
        ∑ i : Fin n, (if i.1 + 1 = n then (1 / 4 : ℝ) else 0) * w.ofLp i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change (∑ x : Fin n,
        (if h : x.1 + 1 < n then (1 / 4 : ℝ) * (-w.ofLp x + w.ofLp ⟨x.1 + 1, h⟩)
          else (1 / 4 : ℝ) * w.ofLp x) *
        (if x.1 + 1 = n then (1 : ℝ) else 0)) -
      (∑ x : Fin n, w.ofLp x * (if x.1 + 1 = n then (1 / 4 : ℝ) else 0)) = 0
    rw [hcomm, hcomm2, hsum, sub_self]
  have hnorm : ‖(qpA n).adjoint z - qpHVec n‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- `(qpXStar200, qpYStar200)` is a zero of `saddleGradOp (qpLagrangian 200)`. -/
theorem saddleGradOp_qpLagrangian200_eq_zero :
    saddleGradOp (qpLagrangian 200) (WithLp.toLp 2 (qpXStar200, qpYStar200)) = 0 := by
  rw [saddleGradOp_qpLagrangian_eq]
  have hz : (2 : ℝ) • qpB 200 - qpYStar200 =
      WithLp.toLp 2 (fun i : Fin 200 ↦ if i.1 + 1 = 200 then (1 : ℝ) else 0) := by
    ext i
    dsimp only [qpB, qpYStar200]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    by_cases hi : i.1 + 1 = 200
    · have hi' : i.1 = 199 := by omega
      simp [hi']
      norm_num
    · have hi' : i.1 ≠ 199 := by omega
      simp [hi']
      norm_num
  have h1 : (2 : ℝ) • (qpA 200).adjoint (qpA 200 qpXStar200) - qpHVec 200 -
      (qpA 200).adjoint qpYStar200 = 0 := by
    rw [qpA_qpXStar200]
    have hlin : (2 : ℝ) • (qpA 200).adjoint (qpB 200) - qpHVec 200 -
        (qpA 200).adjoint qpYStar200 =
        (qpA 200).adjoint ((2 : ℝ) • qpB 200 - qpYStar200) - qpHVec 200 := by
      rw [map_sub, map_smul]
      abel
    rw [hlin, hz, qpA_adjoint_eLast 200, sub_self]
  have h2 : qpA 200 qpXStar200 - qpB 200 = 0 := sub_eq_zero.mpr qpA_qpXStar200
  apply WithLp.ofLp_injective
  ext i
  · simp [h1]
  · simp [h2]

/-- `(qpXStar200, qpYStar200)` is a saddle point of `qpLagrangian 200`. -/
theorem isSaddlePoint_qpLagrangian200 :
    IsSaddlePoint (qpLagrangian 200) (qpXStar200, qpYStar200) := by
  intro x y
  have h_y : qpLagrangian 200 (qpXStar200, y) = qpLagrangian 200 (qpXStar200, qpYStar200) := by
    dsimp only [qpLagrangian]
    rw [qpA_qpXStar200, sub_self, inner_zero_left, inner_zero_left]
  refine ⟨h_y.le, ?_⟩
  have hz : (2 : ℝ) • qpB 200 - qpYStar200 =
      WithLp.toLp 2 (fun i : Fin 200 ↦ if i.1 + 1 = 200 then (1 : ℝ) else 0) := by
    ext i
    dsimp only [qpB, qpYStar200]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    by_cases hi : i.1 + 1 = 200
    · have hi' : i.1 = 199 := by omega
      simp [hi']
      norm_num
    · have hi' : i.1 ≠ 199 := by omega
      simp [hi']
      norm_num
  have hh_inner : ∀ u : EuclideanSpace ℝ (Fin 200),
      ⟪qpHVec 200, u⟫_ℝ = 2 * ⟪qpB 200, qpA 200 u⟫_ℝ - ⟪qpA 200 u, qpYStar200⟫_ℝ := by
    intro u
    rw [← qpA_adjoint_eLast 200, ← hz,
      ContinuousLinearMap.adjoint_inner_left (qpA 200) u ((2 : ℝ) • qpB 200 - qpYStar200),
      inner_sub_left, real_inner_smul_left, real_inner_comm qpYStar200]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 200),
      qpLagrangian 200 (u, qpYStar200) =
        ‖qpA 200 u - qpB 200‖ ^ 2 - ‖qpB 200‖ ^ 2 + ⟪qpB 200, qpYStar200⟫_ℝ := by
    intro u
    dsimp only [qpLagrangian]
    rw [hh_inner u, norm_sub_sq_real, inner_sub_left, real_inner_comm (qpA 200 u) (qpB 200)]
    ring
  rw [hquad x, hquad qpXStar200, qpA_qpXStar200, sub_self, norm_zero, zero_pow (by norm_num)]
  linarith [sq_nonneg ‖qpA 200 x - qpB 200‖]

/-- **Last-iterate Case I GOMA convergence bound on the `n = 200` monotone QP Lagrangian**:
For any initialization `x₀`, Case I GOMA with largest step size `\eta_\ast = \frac{1}{2\sqrt{3}}`
satisfies `‖G(x_k)‖^2 \le \frac{264}{(k+6)^2} ‖x_0 - x^\star‖^2`. -/
theorem qp200_goma_last_iterate_bound
    (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 200) × EuclideanSpace ℝ (Fin 200))) (k : ℕ) :
    let G := saddleGradOp (qpLagrangian 200)
    let η : ℝ := 1 / (2 * Real.sqrt 3)
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    let xStar : WithLp 2 (EuclideanSpace ℝ (Fin 200) × EuclideanSpace ℝ (Fin 200)) :=
      WithLp.toLp 2 (qpXStar200, qpYStar200)
    ‖G (x k)‖ ^ 2 ≤ 264 * (1 : ℝ) ^ 2 / ((k : ℝ) + 6) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  simpa using gomaTriangle_last_iterate_edge_bound
    (isMonotoneOperator_qpSaddleOp 200) (isLipschitzOperator_qpSaddleOp 200)
    zero_lt_one x₀ (WithLp.toLp 2 (qpXStar200, qpYStar200))
    saddleGradOp_qpLagrangian200_eq_zero k

/-- Hessian norm bound `‖2 A^\top A‖ ≤ 1/2`. -/
theorem norm_qpH_le_half (n : ℕ) :
    ‖(2 : ℝ) • ((qpA n).adjoint.comp (qpA n))‖ ≤ 1 / 2 := by
  have hnormA : ‖qpA n‖ ≤ 1 / 2 := norm_qpA_le_half n
  have hnormAdj : ‖(qpA n).adjoint‖ ≤ 1 / 2 := by
    simpa [ContinuousLinearMap.adjoint.norm_map] using hnormA
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hcomp : ‖(qpA n).adjoint.comp (qpA n)‖ ≤ ‖(qpA n).adjoint‖ * ‖qpA n‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  nlinarith [norm_nonneg (qpA n), norm_nonneg (qpA n).adjoint]

end MonotoneQPLagrangian

/-! ### Section 6.2.1 and Finite-Sum Last-Iterate Instantiation -/

section BenchmarkInstantiations

/-- **Additive zero-mean noise oracle (`\kappa = 1`)**: For any continuous operator `F : E → E`
and mean-zero square-integrable noise `\xi : \Omega → E`, the additive oracle
`\widehat{F}(z, \omega) = F(z) + \xi(\omega)` satisfies `IsStochasticOracle` with
`\sigma = \sqrt{\mathbb{E}\|\xi\|^2}` and `\kappa = 1`. -/
theorem additiveNoise_isStochasticOracle {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {F : E → E} (hF : Continuous F)
    {ξ : Ω → E} (hξ_meas : Measurable ξ) (hξ_mean : ∫ ω, ξ ω ∂μ = 0)
    (hξ_sq : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ) :
    IsStochasticOracle μ F (fun z ω ↦ F z + ξ ω)
      (Real.sqrt (∫ ω, ‖ξ ω‖ ^ 2 ∂μ)) 1 := by
  have hmeas : Measurable (Function.uncurry (fun (z : E) (ω : Ω) ↦ F z + ξ ω)) :=
    (hF.measurable.comp measurable_fst).add (hξ_meas.comp measurable_snd)
  have hξ_int : Integrable ξ μ := by
    refine Integrable.mono ((integrable_const (1 : ℝ)).add hξ_sq)
      hξ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hpos : (0 : ℝ) ≤ (1 : ℝ) + ‖ξ ω‖ ^ 2 := by positivity
    change ‖ξ ω‖ ≤ ‖(1 : ℝ) + ‖ξ ω‖ ^ 2‖
    rw [Real.norm_of_nonneg hpos]
    nlinarith [sq_nonneg (‖ξ ω‖ - 1)]
  have hint_sq : ∀ z : E, Integrable (fun ω ↦ ‖F z + ξ ω‖ ^ 2) μ := by
    intro z
    have hcont : Continuous (fun v : E ↦ ‖F z + v‖ ^ 2) := by fun_prop
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖F z + ξ ω‖ ^ 2) μ :=
      (hcont.measurable.comp hξ_meas).aestronglyMeasurable
    refine Integrable.mono' ((integrable_const (2 * ‖F z‖ ^ 2)).add (hξ_sq.const_mul 2)) hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_add_sq_le_two_mul_sq (F z) (ξ ω)
  have hunbiased : ∀ z : E, ∫ ω, (F z + ξ ω) ∂μ = F z := by
    intro z
    rw [integral_add (integrable_const _) hξ_int, hξ_mean, add_zero]
    simp [Measure.real]
  refine ⟨Real.sqrt_nonneg _, zero_lt_one, hmeas, hint_sq, hunbiased, fun z ↦ ?_⟩
  have hsqrt_sq : Real.sqrt (∫ ω, ‖ξ ω‖ ^ 2 ∂μ) ^ 2 = ∫ ω, ‖ξ ω‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪F z, ξ ω⟫_ℝ) μ := by
    have h1 : Integrable (fun ω ↦ ⟪F z, ξ ω⟫_ℝ) μ := by
      simpa [InnerProductSpace.toDual_apply_apply] using
        (InnerProductSpace.toDual ℝ E (F z)).integrable_comp hξ_int
    exact h1.const_mul 2
  have hinner_zero : ∫ ω, 2 * ⟪F z, ξ ω⟫_ℝ ∂μ = 0 := by
    have hcomm := (InnerProductSpace.toDual ℝ E (F z)).integral_comp_comm hξ_int
    simp only [InnerProductSpace.toDual_apply_apply] at hcomm
    rw [integral_const_mul, hcomm, hξ_mean, inner_zero_right, mul_zero]
  have hexp : (fun ω ↦ ‖F z + ξ ω‖ ^ 2) =
      fun ω ↦ ‖F z‖ ^ 2 + 2 * ⟪F z, ξ ω⟫_ℝ + ‖ξ ω‖ ^ 2 := by
    ext ω
    exact norm_add_sq_real (F z) (ξ ω)
  have hadd1 : Integrable (fun ω ↦ ‖F z‖ ^ 2 + 2 * ⟪F z, ξ ω⟫_ℝ) μ :=
    (integrable_const _).add hinner_int
  have hint_lhs : ∫ ω, ‖F z + ξ ω‖ ^ 2 ∂μ =
      (∫ _ : Ω, ‖F z‖ ^ 2 ∂μ) + (∫ ω, 2 * ⟪F z, ξ ω⟫_ℝ ∂μ) +
        (∫ ω, ‖ξ ω‖ ^ 2 ∂μ) := by
    rw [hexp, integral_add hadd1 hξ_sq, integral_add (integrable_const _) hinner_int]
  have hconst : (∫ _ : Ω, ‖F z‖ ^ 2 ∂μ) = ‖F z‖ ^ 2 := by
    rw [integral_const, smul_eq_mul]
    simp [Measure.real]
  rw [hint_lhs, hconst, hinner_zero, add_zero, hsqrt_sq, one_mul, add_comm]

/-- The finite-sum bilinear saddle operator `finiteSumSaddleOp A b c` is monotone. -/
theorem isMonotoneOperator_finiteSumSaddleOp {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMonotoneOperator (finiteSumSaddleOp A b c) := by
  intro u v
  dsimp only [finiteSumSaddleOp]
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  have h1 : finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A u.ofLp.2 -
        (finiteSumSaddleMeanVec b + finiteSumSaddleMeanA A v.ofLp.2) =
      finiteSumSaddleMeanA A (u.ofLp.2 - v.ofLp.2) := by
    rw [map_sub]
    abel
  have h2 : -((finiteSumSaddleMeanA A).adjoint u.ofLp.1 + finiteSumSaddleMeanVec c) -
        -((finiteSumSaddleMeanA A).adjoint v.ofLp.1 + finiteSumSaddleMeanVec c) =
      -((finiteSumSaddleMeanA A).adjoint (u.ofLp.1 - v.ofLp.1)) := by
    rw [map_sub]
    abel
  rw [h1, h2, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  linarith

/-- The finite-sum bilinear saddle operator `finiteSumSaddleOp A b c` is Lipschitz with
constant `‖finiteSumSaddleMeanA A‖ + 1 > 0`. -/
theorem isLipschitzOperator_finiteSumSaddleOp {n d : ℕ}
    (A : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b c : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLipschitzOperator (‖finiteSumSaddleMeanA A‖ + 1) (finiteSumSaddleOp A b c) := by
  intro u v
  set M := finiteSumSaddleMeanA A
  have hM_nonneg : 0 ≤ ‖M‖ := norm_nonneg M
  have hadj_norm : ‖M.adjoint‖ = ‖M‖ := ContinuousLinearMap.adjoint.norm_map M
  have hsq : ‖finiteSumSaddleOp A b c u - finiteSumSaddleOp A b c v‖ ^ 2 ≤
      ((‖M‖ + 1) * ‖u - v‖) ^ 2 := by
    dsimp only [finiteSumSaddleOp]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖finiteSumSaddleMeanVec b + M u.ofLp.2 -
          (finiteSumSaddleMeanVec b + M v.ofLp.2)‖ ^ 2 +
        ‖-(M.adjoint u.ofLp.1 + finiteSumSaddleMeanVec c) -
          -(M.adjoint v.ofLp.1 + finiteSumSaddleMeanVec c)‖ ^ 2 ≤
      ((‖M‖ + 1) * ‖u - v‖) ^ 2
    have h1 : finiteSumSaddleMeanVec b + M u.ofLp.2 -
          (finiteSumSaddleMeanVec b + M v.ofLp.2) = M (u.ofLp.2 - v.ofLp.2) := by
      rw [map_sub]
      abel
    have h2 : -(M.adjoint u.ofLp.1 + finiteSumSaddleMeanVec c) -
          -(M.adjoint v.ofLp.1 + finiteSumSaddleMeanVec c) =
        -(M.adjoint (u.ofLp.1 - v.ofLp.1)) := by
      rw [map_sub]
      abel
    rw [h1, h2, norm_neg]
    have hb1 : ‖M (u.ofLp.2 - v.ofLp.2)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖u.ofLp.2 - v.ofLp.2‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm M _) 2
    have hb2 : ‖M.adjoint (u.ofLp.1 - v.ofLp.1)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖u.ofLp.1 - v.ofLp.1‖ ^ 2 := by
      rw [← hadj_norm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm M.adjoint _) 2
    have huv : ‖u - v‖ ^ 2 = ‖u.ofLp.1 - v.ofLp.1‖ ^ 2 + ‖u.ofLp.2 - v.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hle : ‖M‖ ^ 2 * ‖u - v‖ ^ 2 ≤ ((‖M‖ + 1) * ‖u - v‖) ^ 2 := by
      rw [mul_pow]
      have hMle : ‖M‖ ^ 2 ≤ (‖M‖ + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hMle (sq_nonneg _)
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- **Last-iterate stochastic GOMA bound on the `n = d = 10` finite-sum multiplicative-noise
game**:
For i.i.d. uniform index sampling over `Fin 10`, single-query stochastic GOMA converges at rate
`\mathcal{O}(1/\sqrt{N + 1})` with `\sigma = 0` and multiplicative noise factor `\kappa > 1`. -/
theorem finiteSumSaddle10_last_iterate_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin 10} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = Measure.uniformOfFinset Finset.univ)
    (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 10) × EuclideanSpace ℝ (Fin 10))) (N : ℕ) :
    let A : Fin 10 → EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
      fun i ↦ diagEntryLin 10 i ((1 + (i : ℝ)) / 10)
    let b : Fin 10 → EuclideanSpace ℝ (Fin 10) := fun _ ↦ 0
    let c : Fin 10 → EuclideanSpace ℝ (Fin 10) := fun _ ↦ 0
    let F := finiteSumSaddleOp A b c
    let FHat := finiteSumSaddleOracle A b c
    let L : ℝ := ‖finiteSumSaddleMeanA A‖ + 1
    let Λsq : ℝ := (1 / (10 : ℝ)) * ∑ i : Fin 10, ‖A i - finiteSumSaddleMeanA A‖ ^ 2
    let κ : ℝ := 1 + 4 * Λsq / (1 / 100 : ℝ) ^ 2
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let x := stochasticGomaX FHat x₀ β η ξ
    (∫ ω, ‖F (x N ω)‖ ^ 2 ∂μ ≤
      1570 * L ^ 2 * κ * ‖x₀‖ ^ 2 / Real.sqrt ((N : ℝ) + 1)) ∧ 1 < κ := by
  intro A b c F FHat L Λsq κ β η x
  have h10 := finiteSumSaddle10_isStochasticOracle
  dsimp only at h10
  rcases h10 with ⟨hOracle, hκ_gt⟩
  have hProb : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 10))) := by
    refine ⟨?_⟩
    have hfilt : (Finset.univ.filter (fun x : Fin 10 ↦ x ∈ Set.univ)) = Finset.univ := by
      ext y; simp
    have heq : ((Finset.univ.filter (fun x : Fin 10 ↦ x ∈ Set.univ)).card : ENNReal) /
        (Finset.univ : Finset (Fin 10)).card = 1 := by
      rw [hfilt, Finset.card_univ, Fintype.card_fin,
        ENNReal.div_self (by positivity) (by norm_num)]
    simpa [Measure.uniformOfFinset_apply] using heq
  have hzStar : F 0 = 0 := by
    apply WithLp.ofLp_injective
    ext j <;> simp [F, finiteSumSaddleOp, finiteSumSaddleMeanVec, b, c]
  have hL_pos : 0 < L := by
    dsimp only [L]
    linarith [norm_nonneg (finiteSumSaddleMeanA A)]
  have hbound := stochasticGoma_last_iterate_bound μ
    (isMonotoneOperator_finiteSumSaddleOp A b c)
    (isLipschitzOperator_finiteSumSaddleOp A b c)
    hL_pos hOracle hκ_gt.le hξ hIndep hLaw x₀ 0 hzStar N
  refine ⟨?_, hκ_gt⟩
  simpa [F, FHat, L, Λsq, κ, β, η, x] using hbound

end BenchmarkInstantiations

end Papers.arxiv_2606_21528
