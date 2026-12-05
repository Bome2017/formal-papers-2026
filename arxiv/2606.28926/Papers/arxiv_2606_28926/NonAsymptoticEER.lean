module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28926.AsymptoticBounds
public import Papers.arxiv_2606_28926.AsymptoticEER
public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.ExpFamilyCalc
public import Papers.arxiv_2606_28926.GaussianFamily
public import Papers.arxiv_2606_28926.MatrixProperties
public import Papers.arxiv_2606_28926.NonAsymptoticCoeffs
public import Papers.arxiv_2606_28926.ScoreMoments

/-!
# Non-Asymptotic Expected Excessive Risk Bound for Conditional Exponential Families

Formalizes Section IV of *A Theoretical Interpretation of In-Context Learning via Probabilistic
Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`): the non-asymptotic upper
bound on the expected excessive risk (EER) $\ell(x_{\mathrm{Q}}; x^n)$ for conditional exponential
families without assuming large $n$, including the higher-order Taylor expansions of the
conditional KL divergence and empirical average score function, the four-term decomposition
$\ell(x_{\mathrm{Q}}; x^n) = e_1 + e_2 + e_3 + e_0$, automatic integrability and individual moment
bounds on $e_1, e_2, e_3, e_0$, the general scale-invariant bound (`eer_le_nonAsymp_scaled_bound`),
the verbatim $c_2 \ge 1$ bound (`eer_le_nonAsymp_bound_of_one_le`), the exact Gaussian
specialization, and joint non-vacuity witnesses.

## Main declarations

* `ConditionalExponentialFamily.klThirdOrderRemainder`,
  `ConditionalExponentialFamily.condKLDiv_eq_quadratic_add_klThirdOrderRemainder`,
  `ConditionalExponentialFamily.abs_klThirdOrderRemainder_le`: third-order Taylor expansion of the
  conditional KL divergence and its $O(\|\underline{\alpha}^* - \underline{\alpha}\|^3)$ bound.
* `ConditionalDensityFamily.scoreSecondOrderRemainder`,
  `ConditionalDensityFamily.neg_avgScore_eq_avgHessian_mulVec_add_scoreSecondOrderRemainder`,
  `ConditionalDensityFamily.sub_eq_inv_sampleNegHessian_mulVec_avgScore_add_scoreRem`:
  second-order Taylor expansion of the empirical score vector and first-order inversion.
* `ConditionalDensityFamily.vecNorm_scoreSecondOrderRemainder_le`,
  `ConditionalDensityFamily.vecNorm_sub_le_inv_mul_vecNorm_avgScore_of_convex`: remainder and
  first-order MLE error bound $\|\underline{\alpha}^* - \underline{\alpha}\| \le c_2^{-1}
  \|l(\underline{\alpha}; Y^n)\|$.
* `ConditionalExponentialFamily.nonAsympMatrixG`, `ConditionalExponentialFamily.eerTermE1`,
  `ConditionalExponentialFamily.eerTermE2`, `ConditionalExponentialFamily.eerTermE3`,
  `ConditionalExponentialFamily.eerTermE0`, `ConditionalExponentialFamily.integrable_eerTermE1`,
  `ConditionalExponentialFamily.integrable_eerTermE2`,
  `ConditionalExponentialFamily.integrable_eerTermE3`,
  `ConditionalExponentialFamily.integrable_eerTermE0`,
  `ConditionalExponentialFamily.eer_eq_eerTermE1_add_eerTermE2_add_eerTermE3_add_eerTermE0`,
  `ConditionalExponentialFamily.eerTermE1_eq_eerCoeff_div_n`,
  `ConditionalExponentialFamily.abs_eerTermE2_le`,
  `ConditionalExponentialFamily.abs_eerTermE3_le`,
  `ConditionalExponentialFamily.abs_eerTermE0_le`: the four-term EER decomposition
  $\ell(x_{\mathrm{Q}}; x^n) = e_1 + e_2 + e_3 + e_0$, automatic integrability, and individual term
  bounds.
* `ConditionalExponentialFamily.eer_le_nonAsymp_scaled_bound`,
  `ConditionalExponentialFamily.eer_le_nonAsymp_bound_of_one_le`,
  `gaussianExpFamily_eer_eq_eerCoeff_mul_inv_n`,
  `gaussianExpFamily_eer_le_nonAsymp_scaled_bound`,
  `gaussianExpFamily_eer_le_nonAsymp_bound`,
  `nonAsymptoticEER_nonvacuity_witness_K2`:
  the non-asymptotic EER upper bound in general scale-invariant form, verbatim $c_2 \ge 1$ form,
  Gaussian specialization, and joint non-vacuity witness.

## Source correspondence

* Section IV, lines 340–390, Eqs. `\label{eq:non_asymp_ub}`,
  `\label{eq:kld_taylor_third_order}`, `\label{eq:l_expansion_second_order}`.

## Source notes

* In Section IV (lines 349–351 and 384–388 of `ICL-ISIT-2026-V2.tex`, `arXiv:2606.28926v1`), the
  displayed formulas for $a_1, a_2, a_3$ omit the additional factors of $c_2^{-2}, c_2^{-3},
  c_2^{-4}$ coming from the bound $\|\underline{\alpha}^* - \underline{\alpha}\| \le c_2^{-1}
  \|l(\underline{\alpha}; Y^n)\|$ when substituting $\|u\| \le \frac{1}{2} c_3 K^{3/2}
  \|\underline{\alpha}^* - \underline{\alpha}\|^2$ and $|e_0| \le \frac{1}{6} c_3 K^{3/2}
  \|\underline{\alpha}^* - \underline{\alpha}\|^3$ into $e_2, e_3, e_0$ (and line 388 has a minor
  typographical label `$|e_4|$` for `$|e_0|$`). The scale-invariant coefficients `nonAsympScaledA1`,
  `nonAsympScaledA2`, `nonAsympScaledA3` (`NonAsymptoticCoeffs.lean`) hold for all $c_2 > 0$
  (`eer_le_nonAsymp_scaled_bound`), while the unscaled formulas `nonAsympCoeffA1`,
  `nonAsympCoeffA2`, `nonAsympCoeffA3` hold verbatim whenever $c_2 \ge 1$
  (`eer_le_nonAsymp_bound_of_one_le`).
-/

@[expose] public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Part 1: Higher-Order Taylor Expansions of KL Divergence and Score -/

namespace ConditionalExponentialFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- The third-order Taylor remainder $e_0(y^n)$ of the conditional KL divergence
$D_{\mathrm{KL}}(P_{Y|X}^{(\underline{\alpha})} \parallel P_{Y|X}^{(\underline{\alpha}^*)})$ around
$\underline{\alpha}$ at query input $x_{\mathrm{Q}}$. -/
noncomputable def klThirdOrderRemainder (E : ConditionalExponentialFamily K 𝒳 𝒴)
    (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) : ℝ :=
  E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ -
    (1 / 2 : ℝ) *
      ((αEst - αTrue) ⬝ᵥ (hessian (fun α' ↦ E.logPartition α' xQ) αTrue *ᵥ (αEst - αTrue)))

/-- Definitional expansion of `klThirdOrderRemainder`. -/
theorem klThirdOrderRemainder_def (E : ConditionalExponentialFamily K 𝒳 𝒴)
    (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) :
    E.klThirdOrderRemainder αTrue αEst xQ =
      E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ -
        (1 / 2 : ℝ) *
          ((αEst - αTrue) ⬝ᵥ (hessian (fun α' ↦ E.logPartition α' xQ) αTrue *ᵥ
            (αEst - αTrue))) := rfl

/-- Third-order Taylor decomposition of the conditional KL divergence in an exponential family:
$$D_{\mathrm{KL}}(P_{Y|X}^{(\underline{\alpha})} \parallel P_{Y|X}^{(\underline{\alpha}^*)})
  = \frac{1}{2} (\underline{\alpha}^* - \underline{\alpha})^{\mathrm{T}}
    \nabla^2 b(\underline{\alpha}, x_{\mathrm{Q}}) (\underline{\alpha}^* - \underline{\alpha}) +
    e_0.$$ -/
theorem condKLDiv_eq_quadratic_add_klThirdOrderRemainder
    (E : ConditionalExponentialFamily K 𝒳 𝒴) (αTrue αEst : Fin K → ℝ) (xQ : 𝒳) :
    E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ =
      (1 / 2 : ℝ) *
        ((αEst - αTrue) ⬝ᵥ (hessian (fun α' ↦ E.logPartition α' xQ) αTrue *ᵥ (αEst - αTrue))) +
        E.klThirdOrderRemainder αTrue αEst xQ := by
  rw [klThirdOrderRemainder_def]; ring

/-- Lagrange third-order Taylor remainder representation of `klThirdOrderRemainder` at a point
$\xi$ on the line segment connecting $\alpha_{\mathrm{true}}$ and $\alpha_{\mathrm{est}}$. -/
theorem exists_memLineSegment_klThirdOrderRemainder_eq
    (E : ConditionalExponentialFamily K 𝒳 𝒴) (hConv : Convex ℝ E.paramDomain)
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (hαEst : αEst ∈ E.paramDomain)
    (xQ : 𝒳) :
    ∃ ξ, MemLineSegment αTrue αEst ξ ∧
      E.klThirdOrderRemainder αTrue αEst xQ =
        (1 / 6 : ℝ) * ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K,
          partialDeriv3 j k l (fun α' ↦ E.logPartition α' xQ) ξ *
            (αEst - αTrue) j * (αEst - αTrue) k * (αEst - αTrue) l := by
  have hb3 := E.contDiffOn_logPartition_three xQ
  have hseg : ∀ ζ, MemLineSegment αTrue αEst ζ → ζ ∈ E.paramDomain :=
    fun ζ hζ ↦ mem_of_memLineSegment hConv hαTrue hαEst hζ
  obtain ⟨ξ, hξ, htaylor⟩ := exists_memLineSegment_taylor_third_order_of_segment
    (φ := fun α' ↦ E.logPartition α' xQ) (α₀ := αTrue) (α₁ := αEst)
    (fun ζ hζ ↦ diffAt_of_contDiffOn E.isOpen_paramDomain hb3 (hseg ζ hζ))
    (fun ζ hζ j ↦ diffAt_partialDeriv_of_contDiffOn E.isOpen_paramDomain hb3 j (hseg ζ hζ))
    (fun ζ hζ j k ↦ diffAt_partialDeriv2_of_contDiffOn E.isOpen_paramDomain hb3 j k (hseg ζ hζ))
  refine ⟨ξ, hξ, ?_⟩
  rw [klThirdOrderRemainder_def, E.condKLDiv_toConditionalDensityFamily hαTrue hαEst xQ, htaylor]

/-- Cubic Euclidean-norm upper bound on `klThirdOrderRemainder`:
$$|e_0| \le \frac{1}{6} c_3 K^{3/2} \|\underline{\alpha}^* - \underline{\alpha}\|^3.$$ -/
theorem abs_klThirdOrderRemainder_le (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} (hConv : Convex ℝ E.paramDomain)
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (hαEst : αEst ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₃ : ℝ}
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃) :
    |E.klThirdOrderRemainder αTrue αEst xQ| ≤
      (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αEst - αTrue) ^ 3 := by
  obtain ⟨hc₃, h3Q, _⟩ :=
    (ConditionalDensityFamily.hasBoundedThirdPartialDeriv_iff _ _ _ _).mp hThird
  obtain ⟨ξ, hξ_seg, hrem⟩ :=
    E.exists_memLineSegment_klThirdOrderRemainder_eq hConv hαTrue hαEst xQ
  have hξ_mem : ξ ∈ E.paramDomain := mem_of_memLineSegment hConv hαTrue hαEst hξ_seg
  have hprob := E.isProbabilityMeasure_condMeasure hαTrue xQ
  have hne : Nonempty 𝒴 := MeasureTheory.Measure.nonempty_of_neZero (E.condMeasure αTrue xQ)
  let y₀ : 𝒴 := Classical.arbitrary 𝒴
  have hbound : ∀ j k l : Fin K,
      |partialDeriv3 j k l (fun α' ↦ E.logPartition α' xQ) ξ| ≤ c₃ := fun j k l ↦ by
    rw [← abs_neg, ← E.partialDeriv3_toConditionalDensityFamily hξ_mem xQ y₀ j k l]
    exact h3Q ξ (by rwa [toConditionalDensityFamily_paramDomain]) y₀ j k l
  rw [hrem, show (3 / 2 : ℝ) = (1.5 : ℝ) by norm_num]
  exact abs_third_order_remainder_le hc₃ hbound (αEst - αTrue)

end ConditionalExponentialFamily

export ConditionalExponentialFamily
  (klThirdOrderRemainder klThirdOrderRemainder_def
   condKLDiv_eq_quadratic_add_klThirdOrderRemainder
   exists_memLineSegment_klThirdOrderRemainder_eq abs_klThirdOrderRemainder_le)

namespace ConditionalDensityFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- The second-order score Taylor remainder vector
$$u(y^n) := -l(\underline{\alpha}; y^n) - \nabla^{\mathrm{T}} l(\underline{\alpha}; y^n)
  (\underline{\alpha}^* - \underline{\alpha})
  = A_n (\underline{\alpha}^* - \underline{\alpha}) - l(\underline{\alpha}; y^n).$$ -/
noncomputable def scoreSecondOrderRemainder (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue αEst : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : Fin K → ℝ :=
  -P.avgScore αTrue x y - P.avgHessian αTrue x y *ᵥ (αEst - αTrue)

/-- Definitional expansion of `scoreSecondOrderRemainder`. -/
theorem scoreSecondOrderRemainder_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue αEst : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.scoreSecondOrderRemainder αTrue αEst x y =
      -P.avgScore αTrue x y - P.avgHessian αTrue x y *ᵥ (αEst - αTrue) := rfl

/-- Coordinatewise evaluation of `scoreSecondOrderRemainder`. -/
@[simp, grind =]
theorem scoreSecondOrderRemainder_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue αEst : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) (k : Fin K) :
    P.scoreSecondOrderRemainder αTrue αEst x y k =
      -P.avgScore αTrue x y k - (P.avgHessian αTrue x y *ᵥ (αEst - αTrue)) k := rfl

/-- Second-order Taylor decomposition of the empirical average score vector:
$$-l(\underline{\alpha}; y^n) =
  \nabla^{\mathrm{T}} l(\underline{\alpha}; y^n) (\underline{\alpha}^* - \underline{\alpha}) +
  u(y^n).$$ -/
theorem neg_avgScore_eq_avgHessian_mulVec_add_scoreSecondOrderRemainder
    (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue αEst : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    -P.avgScore αTrue x y =
      P.avgHessian αTrue x y *ᵥ (αEst - αTrue) + P.scoreSecondOrderRemainder αTrue αEst x y := by
  ext k; simp

/-- The sum $l(\underline{\alpha}; y^n) + u(y^n)$ equals
$A_n (\underline{\alpha}^* - \underline{\alpha})$. -/
theorem avgScore_add_scoreSecondOrderRemainder_eq_sampleNegHessian_mulVec
    (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue αEst : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.avgScore αTrue x y + P.scoreSecondOrderRemainder αTrue αEst x y =
      P.sampleNegHessian αTrue x y *ᵥ (αEst - αTrue) := by
  rw [scoreSecondOrderRemainder_def, sampleNegHessian_def, Matrix.neg_mulVec]
  ext k; simp; ring

/-- Inversion of the second-order score Taylor expansion: when $\sigma_{\min}(\nabla^{\mathrm{T}}
l(\underline{\alpha}; y^n)) \ge c_2 > 0$,
$$\underline{\alpha}^* - \underline{\alpha} =
  A_n^{-1} \bigl(l(\underline{\alpha}; y^n) + u(y^n)\bigr).$$ -/
theorem sub_eq_inv_sampleNegHessian_mulVec_avgScore_add_scoreSecondOrderRemainder
    (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue αEst : Fin K → ℝ} {x : Fin n → 𝒳} {y : Fin n → 𝒴} {c₂ : ℝ}
    (hc₂ : 0 < c₂) (hH : c₂ ≤ minSingularValue (P.avgHessian αTrue x y)) :
    αEst - αTrue =
      (P.sampleNegHessian αTrue x y)⁻¹ *ᵥ
        (P.avgScore αTrue x y + P.scoreSecondOrderRemainder αTrue αEst x y) := by
  have hH' : c₂ ≤ minSingularValue (P.sampleNegHessian αTrue x y) := by
    rwa [minSingularValue_sampleNegHessian]
  rw [P.avgScore_add_scoreSecondOrderRemainder_eq_sampleNegHessian_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_le_minSingularValue hc₂ hH'),
    Matrix.one_mulVec]

/-- Coordinatewise bound on `scoreSecondOrderRemainder` at a stationary point
$l(\underline{\alpha}^*; y^n) = 0$:
$$|u_k(y^n)| \le \frac{1}{2} c_3 K \|\underline{\alpha}^* - \underline{\alpha}\|^2.$$ -/
theorem abs_scoreSecondOrderRemainder_apply_le (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (hαEst : αEst ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {y : Fin n → 𝒴} {c₃ : ℝ}
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
    (hSmooth : ∀ i : Fin n, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain)
    (hStat : P.avgScore αEst x y = 0) (k : Fin K) :
    |P.scoreSecondOrderRemainder αTrue αEst x y k| ≤
      (1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm (αEst - αTrue) ^ 2 := by
  obtain ⟨hc₃, _, h3x⟩ := (P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird
  let v := αEst - αTrue
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hseg : ∀ ζ, MemLineSegment αTrue αEst ζ → ζ ∈ P.paramDomain :=
    fun ζ hζ ↦ mem_of_memLineSegment hConv hαTrue hαEst hζ
  have hsingle : ∀ i : Fin n,
      |P.score αEst (x i) (y i) k - P.score αTrue (x i) (y i) k -
          (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k| ≤
        (1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm v ^ 2 := fun i ↦ by
    let φ := fun α' : Fin K → ℝ ↦ P.logDensity α' (x i) (y i)
    obtain ⟨ξ, hξ_seg, htaylor⟩ := exists_memLineSegment_taylor_second_order_of_segment
      (φ := partialDeriv k φ) (α₀ := αTrue) (α₁ := αEst)
      (fun ζ hζ ↦ diffAt_partialDeriv_of_contDiffOn hOpen (hSmooth i) k (hseg ζ hζ))
      (fun ζ hζ j ↦ diffAt_partialDeriv2_of_contDiffOn hOpen (hSmooth i) k j (hseg ζ hζ))
    have hgrad_eq : grad (partialDeriv k φ) αTrue ⬝ᵥ v =
        (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k := by
      simp only [dotProduct, Matrix.mulVec, grad_apply, logDensityHessian_apply, φ]
    have hhess_eq : v ⬝ᵥ (hessian (partialDeriv k φ) ξ *ᵥ v) =
        ∑ j : Fin K, ∑ l : Fin K, partialDeriv3 k j l φ ξ * v j * v l := by
      simp only [dotProduct, Matrix.mulVec, hessian_apply, partialDeriv3_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [ConditionalDensityFamily.score_apply]
    rw [← hgrad_eq, htaylor, hhess_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le :
        |∑ j : Fin K, ∑ l : Fin K, partialDeriv3 k j l φ ξ * v j * v l| ≤
          c₃ * vecL1Norm v ^ 2 := by
      calc |∑ j : Fin K, ∑ l : Fin K, partialDeriv3 k j l φ ξ * v j * v l|
          ≤ ∑ j : Fin K, ∑ l : Fin K, |partialDeriv3 k j l φ ξ * v j * v l| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j : Fin K, ∑ l : Fin K, c₃ * |v j| * |v l| := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            simp only [abs_mul]; gcongr; exact h3x ξ (hseg ξ hξ_seg) (y i) i k j l
        _ = c₃ * vecL1Norm v ^ 2 := by
            simp only [vecL1Norm_def, sq, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hL1_sq : vecL1Norm v ^ 2 ≤ (K : ℝ) * vecNorm v ^ 2 :=
      (pow_le_pow_left₀ (vecL1Norm_nonneg v) (vecL1Norm_le_sqrt_mul_vecNorm v) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)])
    calc (1 / 2 : ℝ) * |∑ j : Fin K, ∑ l : Fin K, partialDeriv3 k j l φ ξ * v j * v l|
        ≤ (1 / 2 : ℝ) * (c₃ * vecL1Norm v ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (c₃ * ((K : ℝ) * vecNorm v ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_sq hc₃) (by norm_num)
      _ = (1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm v ^ 2 := by ring
  have hstat_k : P.avgScore αEst x y k = 0 := by rw [hStat, Pi.zero_apply]
  have havg_eq : P.scoreSecondOrderRemainder αTrue αEst x y k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (P.score αEst (x i) (y i) k - P.score αTrue (x i) (y i) k -
        (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k) := by
    have hhess_avg : (P.avgHessian αTrue x y *ᵥ v) k =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k := by
      simp only [Matrix.mulVec, dotProduct, avgHessian_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [scoreSecondOrderRemainder_apply, ← zero_sub (P.avgScore αTrue x y k), ← hstat_k,
      avgScore_apply, avgScore_apply, hhess_avg]
    simp only [Finset.sum_sub_distrib]; ring
  rw [havg_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (P.score αEst (x i) (y i) k - P.score αTrue (x i) (y i) k -
          (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k)|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |P.score αEst (x i) (y i) k - P.score αTrue (x i) (y i) k -
          (P.logDensityHessian αTrue (x i) (y i) *ᵥ v) k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm v ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsingle i)
          (inv_nonneg.mpr hn_pos.le)
    _ = (1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm v ^ 2 := by simp [inv_mul_cancel_left₀ hn_pos.ne']

/-- Euclidean norm bound on `scoreSecondOrderRemainder` at a stationary point
$l(\underline{\alpha}^*; y^n) = 0$:
$$\|u(y^n)\| \le \frac{1}{2} c_3 K^{3/2} \|\underline{\alpha}^* - \underline{\alpha}\|^2.$$ -/
theorem vecNorm_scoreSecondOrderRemainder_le (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (hαEst : αEst ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {y : Fin n → 𝒴} {c₃ : ℝ}
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
    (hSmooth : ∀ i : Fin n, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain)
    (hStat : P.avgScore αEst x y = 0) :
    vecNorm (P.scoreSecondOrderRemainder αTrue αEst x y) ≤
      (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αEst - αTrue) ^ 2 := by
  obtain ⟨hc₃, _, _⟩ := (P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird
  have hrhs_nonneg :
      0 ≤ (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αEst - αTrue) ^ 2 := by positivity
  have hK32 : (K : ℝ) * (K : ℝ) ^ 2 = ((K : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
    have hexp : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]; ring
  have hsq : vecNorm (P.scoreSecondOrderRemainder αTrue αEst x y) ^ 2 ≤
      ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αEst - αTrue) ^ 2) ^ 2 := by
    rw [sq_vecNorm]
    calc ∑ k : Fin K, (P.scoreSecondOrderRemainder αTrue αEst x y k) ^ 2
        ≤ ∑ _k : Fin K, ((1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm (αEst - αTrue) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (P.abs_scoreSecondOrderRemainder_apply_le hOpen hConv hαTrue hαEst hThird hSmooth
              hStat k) 2
      _ = (K : ℝ) * ((1 / 2 : ℝ) * c₃ * (K : ℝ) * vecNorm (αEst - αTrue) ^ 2) ^ 2 := by simp
      _ = ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αEst - αTrue) ^ 2) ^ 2 := by
          linear_combination ((1 / 2 * c₃) ^ 2 * (vecNorm (αEst - αTrue) ^ 2) ^ 2) * hK32
  exact (pow_le_pow_iff_left₀ (vecNorm_nonneg _) hrhs_nonneg two_ne_zero).mp hsq

/-- Partial derivative of the empirical average log-likelihood
$(n : \mathbb{R})^{-1} \sum_{i=1}^n \log P_{Y|X}^{(\alpha)}(y_i \mid x_i)$ equals the empirical
average score `avgScore`. -/
theorem partialDeriv_inv_mul_jointLogLikelihood (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (k : Fin K) (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) α) :
    partialDeriv k (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) α =
      P.avgScore α x y k := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, P.logDensity (Function.update α k t) (x i) (y i))
      (∑ i : Fin n, partialDeriv k (fun α' ↦ P.logDensity α' (x i) (y i)) α) (α k) :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_update_of_differentiableAt k (hdiff i)
  rw [partialDeriv_const_mul, avgScore_apply]
  congr 1
  rw [partialDeriv_def]
  simp_rw [jointLogLikelihood_def, ConditionalDensityFamily.score_apply]
  exact hsum.deriv

/-- Coordinate gradient of
$(n : \mathbb{R})^{-1} \sum_{i=1}^n \log P_{Y|X}^{(\alpha)}(y_i \mid x_i)$ equals `avgScore`. -/
theorem grad_inv_mul_jointLogLikelihood (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) α) :
    grad (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) α = P.avgScore α x y := by
  ext k; exact P.partialDeriv_inv_mul_jointLogLikelihood k α x y hdiff

/-- Coordinate Hessian of $(n : \mathbb{R})^{-1} \sum_{i=1}^n \log P_{Y|X}^{(\alpha)}(y_i \mid x_i)$
equals `avgHessian` on open `P.paramDomain`. -/
theorem hessian_inv_mul_jointLogLikelihood (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hOpen : IsOpen P.paramDomain) {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (hSmooth : ∀ i : Fin n, ContDiffOn ℝ 2 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain) :
    hessian (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) α = P.avgHessian α x y := by
  have hdiff : ∀ β ∈ P.paramDomain, ∀ i : Fin n,
      DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) β :=
    fun β hβ i ↦ ((hSmooth i).differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hβ)
  have hdiff_score : ∀ i : Fin n, ∀ j : Fin K,
      DifferentiableAt ℝ (fun α' ↦ P.score α' (x i) (y i) j) α := fun i j ↦ by
    simp_rw [ConditionalDensityFamily.score_apply]
    have hSi : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (fun α' ↦ P.logDensity α' (x i) (y i))
        P.paramDomain := hSmooth i
    exact ((contDiffOn_partialDeriv (n := 1) j hOpen hSi).differentiableOn
      (by decide)).differentiableAt (hOpen.mem_nhds hα)
  ext j k
  have hpd_eq : partialDeriv j (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) =ᶠ[nhds α]
      fun α' ↦ P.avgScore α' x y j := by
    filter_upwards [hOpen.mem_nhds hα] with β hβ
    exact P.partialDeriv_inv_mul_jointLogLikelihood j β x y (hdiff β hβ)
  rw [hessian_apply, partialDeriv_congr_of_eventuallyEq k hpd_eq, ← jacobian_apply,
    P.jacobian_avgScore_eq_avgHessian α x y hdiff_score]

/-- First-order MLE estimation error bound on convex open `P.paramDomain`:
$$\|\underline{\alpha}^* - \underline{\alpha}\| \le c_2^{-1} \|l(\underline{\alpha}; y^n)\|.$$ -/
theorem vecNorm_sub_le_inv_mul_vecNorm_avgScore_of_convex
    (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (hαEst : αEst ∈ P.paramDomain)
    {x : Fin n → 𝒳} {y : Fin n → 𝒴} {c₂ : ℝ}
    (hH_sv : P.HasHessianSingularValueLowerBound x c₂)
    (hH_psd : ∀ ξ ∈ P.paramDomain, (P.sampleNegHessian ξ x y).PosSemidef)
    (hSmooth : ∀ i : Fin n, ContDiffOn ℝ 2 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain)
    (hStat : P.avgScore αEst x y = 0) :
    vecNorm (αEst - αTrue) ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
  obtain ⟨hc₂, hH_lb⟩ := (P.hasHessianSingularValueLowerBound_iff x c₂).mp hH_sv
  by_cases hv0 : vecNorm (αEst - αTrue) = 0
  · rw [hv0]; exact mul_nonneg (inv_nonneg.mpr hc₂.le) (vecNorm_nonneg _)
  · have hv_pos : 0 < vecNorm (αEst - αTrue) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hv0)
    let Lbar := fun α' : Fin K → ℝ ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y
    have hLbar : ContDiffOn ℝ 2 Lbar P.paramDomain := by
      rw [show Lbar = fun α' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensity α' (x i) (y i) from
        funext fun α' ↦ by dsimp [Lbar]; rw [P.jointLogLikelihood_def]]
      exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hSmooth i)
    have hdiff_L : ∀ ζ ∈ P.paramDomain, DifferentiableAt ℝ Lbar ζ :=
      fun ζ hζ ↦ (hLbar.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hζ)
    have hpd_L : ∀ ζ ∈ P.paramDomain, ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j Lbar) ζ :=
      fun ζ hζ j ↦ ((contDiffOn_partialDeriv (n := 1) j hOpen hLbar).differentiableOn
        (by decide)).differentiableAt (hOpen.mem_nhds hζ)
    have hdiff : ∀ ζ ∈ P.paramDomain, ∀ i : Fin n,
        DifferentiableAt ℝ (fun α' ↦ P.logDensity α' (x i) (y i)) ζ :=
      fun ζ hζ i ↦ ((hSmooth i).differentiableOn (by decide)).differentiableAt
        (hOpen.mem_nhds hζ)
    obtain ⟨ξ₁, hξ₁_seg, ht₁⟩ := exists_memLineSegment_taylor_second_order_of_segment
      (φ := Lbar) (α₀ := αTrue) (α₁ := αEst)
      (fun ζ hζ ↦ hdiff_L ζ (mem_of_memLineSegment hConv hαTrue hαEst hζ))
      (fun ζ hζ j ↦ hpd_L ζ (mem_of_memLineSegment hConv hαTrue hαEst hζ) j)
    obtain ⟨ξ₂, hξ₂_seg, ht₂⟩ := exists_memLineSegment_taylor_second_order_of_segment
      (φ := Lbar) (α₀ := αEst) (α₁ := αTrue)
      (fun ζ hζ ↦ hdiff_L ζ (mem_of_memLineSegment hConv hαEst hαTrue hζ))
      (fun ζ hζ j ↦ hpd_L ζ (mem_of_memLineSegment hConv hαEst hαTrue hζ) j)
    have hξ₁ := mem_of_memLineSegment hConv hαTrue hαEst hξ₁_seg
    have hξ₂ := mem_of_memLineSegment hConv hαEst hαTrue hξ₂_seg
    dsimp only [Lbar] at ht₁ ht₂
    rw [P.grad_inv_mul_jointLogLikelihood αTrue x y (hdiff αTrue hαTrue),
      P.hessian_inv_mul_jointLogLikelihood hOpen hξ₁ x y hSmooth,
      P.avgHessian_eq_neg_sampleNegHessian ξ₁ x y, Matrix.neg_mulVec, dotProduct_neg] at ht₁
    rw [P.grad_inv_mul_jointLogLikelihood αEst x y (hdiff αEst hαEst), hStat,
      P.hessian_inv_mul_jointLogLikelihood hOpen hξ₂ x y hSmooth,
      P.avgHessian_eq_neg_sampleNegHessian ξ₂ x y,
      show αTrue - αEst = -(αEst - αTrue) from (neg_sub αEst αTrue).symm,
      Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, neg_dotProduct, zero_dotProduct,
      sub_zero] at ht₂
    have hlb : ∀ ξ ∈ P.paramDomain, c₂ * vecNorm (αEst - αTrue) ^ 2 ≤
        (αEst - αTrue) ⬝ᵥ (P.sampleNegHessian ξ x y *ᵥ (αEst - αTrue)) := fun ξ hξ ↦
      ((mul_le_mul_of_nonneg_right (hH_lb ξ hξ y) (sq_nonneg _)).trans_eq
        (by rw [minSingularValue_sampleNegHessian])).trans
        (minSingularValue_mul_sq_vecNorm_le_dotProduct_mulVec_of_posSemidef
          (hH_psd ξ hξ) (αEst - αTrue))
    have hcs := (le_abs_self (P.avgScore αTrue x y ⬝ᵥ (αEst - αTrue))).trans
      (abs_dotProduct_le_vecNorm_mul_vecNorm (P.avgScore αTrue x y) (αEst - αTrue))
    have hquad_le : (c₂ * vecNorm (αEst - αTrue)) * vecNorm (αEst - αTrue) ≤
        vecNorm (P.avgScore αTrue x y) * vecNorm (αEst - αTrue) := by
      linarith [hlb ξ₁ hξ₁, hlb ξ₂ hξ₂,
        show (c₂ * vecNorm (αEst - αTrue)) * vecNorm (αEst - αTrue) =
          c₂ * vecNorm (αEst - αTrue) ^ 2 by ring]
    calc vecNorm (αEst - αTrue)
        = c₂⁻¹ * (c₂ * vecNorm (αEst - αTrue)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul]
      _ ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) :=
          mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hquad_le hv_pos) (inv_nonneg.mpr hc₂.le)

end ConditionalDensityFamily

export ConditionalDensityFamily
  (scoreSecondOrderRemainder scoreSecondOrderRemainder_def scoreSecondOrderRemainder_apply
   neg_avgScore_eq_avgHessian_mulVec_add_scoreSecondOrderRemainder
   avgScore_add_scoreSecondOrderRemainder_eq_sampleNegHessian_mulVec
   sub_eq_inv_sampleNegHessian_mulVec_avgScore_add_scoreSecondOrderRemainder
   abs_scoreSecondOrderRemainder_apply_le vecNorm_scoreSecondOrderRemainder_le
   partialDeriv_inv_mul_jointLogLikelihood grad_inv_mul_jointLogLikelihood
   hessian_inv_mul_jointLogLikelihood vecNorm_sub_le_inv_mul_vecNorm_avgScore_of_convex)

/-! ### Part 2: Four-Term Non-Asymptotic EER Decomposition and Theorem 2 -/

namespace ConditionalExponentialFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- The deterministic Section IV matrix
$$G_n := \bigl(\nabla^{\mathrm{T}} l(\underline{\alpha}; Y^n)\bigr)^{-1}
  \nabla^2 b(\underline{\alpha}, x_{\mathrm{Q}})
  \bigl(\nabla^{\mathrm{T}} l(\underline{\alpha}; Y^n)\bigr)^{-1}
  = \bar{J}(\underline{\alpha}; x^n)^{-1}
    \nabla^2 b(\underline{\alpha}, x_{\mathrm{Q}})
    \bar{J}(\underline{\alpha}; x^n)^{-1}.$$ -/
noncomputable def nonAsympMatrixG (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) : Matrix (Fin K) (Fin K) ℝ :=
  (E.toConditionalDensityFamily.avgDemFIM αTrue x)⁻¹ *
    hessian (fun α' ↦ E.logPartition α' xQ) αTrue *
    (E.toConditionalDensityFamily.avgDemFIM αTrue x)⁻¹

/-- Definitional expansion of `nonAsympMatrixG`. -/
theorem nonAsympMatrixG_def (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) :
    E.nonAsympMatrixG αTrue xQ x =
      (E.toConditionalDensityFamily.avgDemFIM αTrue x)⁻¹ *
        hessian (fun α' ↦ E.logPartition α' xQ) αTrue *
        (E.toConditionalDensityFamily.avgDemFIM αTrue x)⁻¹ := rfl

/-- When $\alpha_{\mathrm{true}} \in \mathcal{A}$, the Hessian
$\nabla^2 b(\underline{\alpha}, x_{\mathrm{Q}})$ is symmetric (`IsSymm`). -/
theorem isSymm_hessian_logPartition (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (xQ : 𝒳) :
    (hessian (fun α' ↦ E.logPartition α' xQ) αTrue).IsSymm :=
  isSymm_hessian_of_contDiffOn E.isOpen_paramDomain
    ((E.contDiffOn_logPartition_three xQ).of_le (by decide)) hαTrue

private lemma isSymm_avgDemFIM (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : Fin n → 𝒳) :
    (E.toConditionalDensityFamily.avgDemFIM α x).IsSymm := by
  rw [Matrix.IsSymm]
  simpa using (E.posSemidef_avgDemFIM hα x).isHermitian.eq

/-- Pointwise quadratic decomposition of the conditional KL divergence into the four terms whose
expectations define $e_1, e_2, e_3, e_0$:
$$D_{\mathrm{KL}}(P_{Y|X}^{(\underline{\alpha})} \parallel P_{Y|X}^{(\underline{\alpha}^*)})
  = \frac{1}{2} l^{\mathrm{T}} G_n l + u^{\mathrm{T}} G_n l + \frac{1}{2} u^{\mathrm{T}} G_n u +
    e_0.$$ -/
theorem condKLDiv_eq_four_terms (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue αEst : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {y : Fin n → 𝒴} {c₂ : ℝ}
    (hc₂ : 0 < c₂)
    (hH : c₂ ≤ minSingularValue (E.toConditionalDensityFamily.avgHessian αTrue x y)) :
    E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ =
      (1 / 2 : ℝ) * (E.toConditionalDensityFamily.avgScore αTrue x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y)) +
        (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue αEst x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y)) +
        (1 / 2 : ℝ) * (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue αEst x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ
            E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue αEst x y)) +
        E.klThirdOrderRemainder αTrue αEst xQ := by
  let P := E.toConditionalDensityFamily
  let l := P.avgScore αTrue x y; let u := P.scoreSecondOrderRemainder αTrue αEst x y
  let Jbar := P.avgDemFIM αTrue x; let HQ := hessian (fun α' ↦ E.logPartition α' xQ) αTrue
  have hsub := P.sub_eq_inv_sampleNegHessian_mulVec_avgScore_add_scoreSecondOrderRemainder
    (αEst := αEst) hc₂ hH
  rw [E.sampleNegHessian_eq_avgDemFIM hαTrue x y] at hsub
  have hJbar_symm : Jbar.IsSymm := E.isSymm_avgDemFIM hαTrue x
  have hJbar_inv_symm : (Jbar⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hJbar_symm.eq]
  have hHQ_symm : HQ.IsSymm := E.isSymm_hessian_logPartition hαTrue xQ
  have hquad :
      (αEst - αTrue) ⬝ᵥ (HQ *ᵥ (αEst - αTrue)) =
        (l + u) ⬝ᵥ (E.nonAsympMatrixG αTrue xQ x *ᵥ (l + u)) := by
    rw [hsub, nonAsympMatrixG_def]
    exact dotProduct_mulVec_mulVec_of_isSymm (l + u) hJbar_inv_symm HQ
  have hG_symm : (E.nonAsympMatrixG αTrue xQ x).IsSymm := by
    rw [Matrix.IsSymm, nonAsympMatrixG_def, Matrix.transpose_mul, Matrix.transpose_mul,
      hJbar_inv_symm.eq, hHQ_symm.eq, Matrix.mul_assoc]
  have hlu_comm : l ⬝ᵥ (E.nonAsympMatrixG αTrue xQ x *ᵥ u) =
      u ⬝ᵥ (E.nonAsympMatrixG αTrue xQ x *ᵥ l) := by
    rw [Matrix.dotProduct_mulVec, ← hG_symm.eq, Matrix.vecMul_transpose,
      dotProduct_comm, hG_symm.eq]
  rw [E.condKLDiv_eq_quadratic_add_klThirdOrderRemainder αTrue αEst xQ]
  change (1 / 2 : ℝ) * ((αEst - αTrue) ⬝ᵥ (HQ *ᵥ (αEst - αTrue))) +
      E.klThirdOrderRemainder αTrue αEst xQ = _
  rw [hquad]; simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hlu_comm]; ring

/-- The leading term $e_1 = \frac{1}{2} \mathbb{E}[l(\underline{\alpha}; Y^n)^{\mathrm{T}} G_n
l(\underline{\alpha}; Y^n) \mid x^n]$ in the Section IV non-asymptotic EER decomposition. -/
noncomputable def eerTermE1 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : Fin n → 𝒴,
    (1 / 2 : ℝ) * (E.toConditionalDensityFamily.avgScore αTrue x y ⬝ᵥ
      (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y))
    ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x)

/-- Definitional expansion of `eerTermE1`. -/
theorem eerTermE1_def (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) :
    E.eerTermE1 αTrue xQ x =
      ∫ y : Fin n → 𝒴,
        (1 / 2 : ℝ) * (E.toConditionalDensityFamily.avgScore αTrue x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y))
        ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x) := rfl

/-- The cross term $e_2 = \mathbb{E}[u(Y^n)^{\mathrm{T}} G_n l(\underline{\alpha}; Y^n) \mid x^n]$
in the Section IV non-asymptotic EER decomposition. -/
noncomputable def eerTermE2 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : Fin n → 𝒴,
    (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
      (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y))
    ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x)

/-- Definitional expansion of `eerTermE2`. -/
theorem eerTermE2_def (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) :
    E.eerTermE2 αTrue αMLE xQ x =
      ∫ y : Fin n → 𝒴,
        (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y))
        ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x) := rfl

/-- The quadratic remainder term $e_3 = \frac{1}{2} \mathbb{E}[u(Y^n)^{\mathrm{T}} G_n u(Y^n) \mid
x^n]$ in the Section IV non-asymptotic EER decomposition. -/
noncomputable def eerTermE3 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : Fin n → 𝒴,
    (1 / 2 : ℝ) *
      (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
        (E.nonAsympMatrixG αTrue xQ x *ᵥ
          E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y))
    ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x)

/-- Definitional expansion of `eerTermE3`. -/
theorem eerTermE3_def (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) :
    E.eerTermE3 αTrue αMLE xQ x =
      ∫ y : Fin n → 𝒴,
        (1 / 2 : ℝ) *
          (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
            (E.nonAsympMatrixG αTrue xQ x *ᵥ
              E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y))
        ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x) := rfl

/-- The third-order KL remainder expectation $e_0 = \mathbb{E}[\mathrm{klThirdOrderRemainder} \mid
x^n]$ in the Section IV non-asymptotic EER decomposition. -/
noncomputable def eerTermE0 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : Fin n → 𝒴, E.klThirdOrderRemainder αTrue (αMLE y) xQ
    ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x)

/-- Definitional expansion of `eerTermE0`. -/
theorem eerTermE0_def (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (xQ : 𝒳) (x : Fin n → 𝒳) :
    E.eerTermE0 αTrue αMLE xQ x =
      ∫ y : Fin n → 𝒴, E.klThirdOrderRemainder αTrue (αMLE y) xQ
        ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x) := rfl

/-- The integrand of `eerTermE1` is automatically integrable for $\alpha_{\mathrm{true}} \in
\mathcal{A}$. -/
theorem integrable_eerTermE1 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (xQ : 𝒳) (x : Fin n → 𝒳) :
    Integrable
      (fun y : Fin n → 𝒴 ↦
        (1 / 2 : ℝ) * (E.toConditionalDensityFamily.avgScore αTrue x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y)))
      (E.toConditionalDensityFamily.jointCondMeasure αTrue x) := by
  let P := E.toConditionalDensityFamily; let G := E.nonAsympMatrixG αTrue xQ x
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hCov := E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x
  have hexp :
      (fun y : Fin n → 𝒴 ↦ (1 / 2 : ℝ) * (P.avgScore αTrue x y ⬝ᵥ (G *ᵥ P.avgScore αTrue x y))) =
      fun y : Fin n → 𝒴 ↦ (1 / 2 : ℝ) * ∑ j : Fin K, ∑ k : Fin K,
        G j k * (P.avgScore αTrue x y j * P.avgScore αTrue x y k) := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; congr 1; funext j
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (P.integrable_avgScore_mul_avgScore hαP hCov j k).const_mul (G j k)).const_mul (1 / 2 : ℝ)

private lemma pow_three_le_one_add_pow_four_nonneg {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ 1 + t ^ 4 := by
  linarith [show 0 ≤ (t - 1) ^ 2 * ((t + 1 / 2) ^ 2 + 3 / 4) + t by positivity]

private lemma nonneg_of_fourth {n : ℕ} [NeZero n]
    {P : ConditionalDensityFamily K 𝒳 𝒴} {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} {c₄ : ℝ}
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) : 0 ≤ c₄ := by
  have h0 := ((P.hasBoundedScoreFourthMoment_iff αTrue x c₄).mp hFourth ⟨0, NeZero.pos n⟩).2
  exact (integral_nonneg fun _ ↦ pow_nonneg (vecNorm_nonneg _) 4).trans h0

private lemma measurable_avgScore_expFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (x : Fin n → 𝒳) (k : Fin K) :
    Measurable (fun y : Fin n → 𝒴 ↦ E.toConditionalDensityFamily.avgScore αTrue x y k) := by
  simp_rw [ConditionalDensityFamily.avgScore_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact (E.toConditionalDensityFamily.measurable_score
    (by rw [toConditionalDensityFamily_paramDomain]; exact E.isOpen_paramDomain) (x i)
    (fun y_i ↦ by
      rw [toConditionalDensityFamily_paramDomain]
      exact E.contDiffOn_logDensity_three (x i) y_i)
    (by rwa [toConditionalDensityFamily_paramDomain]) k).comp (measurable_pi_apply i)

private lemma measurable_scoreSecondOrderRemainder_mle (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) (k : Fin K) :
    Measurable (fun y : Fin n → 𝒴 ↦
      E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y k) := by
  let P := E.toConditionalDensityFamily
  have hMeas := E.measurable_of_isMLE hConv hH hMLE
  have hrew : (fun y : Fin n → 𝒴 ↦ P.scoreSecondOrderRemainder αTrue (αMLE y) x y k) =
      fun y ↦ -P.avgScore αTrue x y k -
        ∑ j : Fin K, (-P.avgDemFIM αTrue x j k) * (αMLE y j - αTrue j) := by
    ext y
    rw [ConditionalDensityFamily.scoreSecondOrderRemainder_apply,
      P.avgHessian_eq_neg_sampleNegHessian, E.sampleNegHessian_eq_avgDemFIM hαTrue x y,
      Matrix.mulVec, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      have hsymm : (P.avgDemFIM αTrue x).IsSymm := E.isSymm_avgDemFIM hαTrue x
      rw [Matrix.neg_apply, hsymm.apply k j, Pi.sub_apply]
  rw [hrew]
  exact (E.measurable_avgScore_expFamily hαTrue x k).neg.sub
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply j).comp hMeas).sub measurable_const))

private lemma abs_dotProduct_G_mulVec_le (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (v w : Fin K → ℝ) :
    |v ⬝ᵥ (E.nonAsympMatrixG αTrue xQ x *ᵥ w)| ≤ (c₁ / c₂ ^ 2) * vecNorm v * vecNorm w := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  obtain ⟨hc₁, hFIM_Q, _⟩ := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  obtain ⟨hc₂, hH_lb⟩ := (P.hasHessianSingularValueLowerBound_iff x c₂).mp hH
  have hprob := E.isProbabilityMeasure_condMeasure hαTrue xQ
  have hne : Nonempty 𝒴 := MeasureTheory.Measure.nonempty_of_neZero (E.condMeasure αTrue xQ)
  let y₀ : Fin n → 𝒴 := fun _ ↦ Classical.arbitrary 𝒴
  have hJbar_symm : (P.avgDemFIM αTrue x).IsSymm := E.isSymm_avgDemFIM hαTrue x
  have hJbar_sv : c₂ ≤ minSingularValue (P.avgDemFIM αTrue x) := by
    rw [← E.sampleNegHessian_eq_avgDemFIM hαTrue x y₀,
      ConditionalDensityFamily.minSingularValue_sampleNegHessian]
    exact hH_lb αTrue hαP y₀
  have hHQ_eq : hessian (fun α' ↦ E.logPartition α' xQ) αTrue = P.fim αTrue xQ :=
    (E.fim_toConditionalDensityFamily hαTrue xQ).symm
  exact abs_dotProduct_inv_mul_mul_inv_mulVec_le hc₁.le hc₂ hJbar_symm hJbar_sv
    (by rw [hHQ_eq]; exact E.posSemidef_fim_toConditionalDensityFamily hαTrue xQ)
    (by rw [hHQ_eq]; exact hFIM_Q αTrue hαP) v w

private lemma vecNorm_scoreSecondOrderRemainder_mle_le
    (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₂ c₃ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y))
    (y : Fin n → 𝒴) :
    vecNorm (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y) ≤
      ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) *
        vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 2 := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hOpenP : IsOpen P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact E.isOpen_paramDomain
  have hConvP : Convex ℝ P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact hConv
  obtain ⟨hc₂, _⟩ := (P.hasHessianSingularValueLowerBound_iff x c₂).mp hH
  obtain ⟨hc₃, _, _⟩ := (P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird
  have hαMLE_mem : αMLE y ∈ P.paramDomain := ((P.isMLE_iff x y (αMLE y)).mp (hMLE y)).1
  have hSmooth3 : ∀ i : Fin n,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain := fun i ↦ by
    rw [toConditionalDensityFamily_paramDomain]; exact E.contDiffOn_logDensity_three (x i) (y i)
  have hStat : P.avgScore (αMLE y) x y = 0 :=
    P.avgScore_eq_zero_of_isMLE (hMLE y) (by rwa [hOpenP.interior_eq])
      fun i ↦ diffAt_of_contDiffOn hOpenP (hSmooth3 i) hαMLE_mem
  have hu := P.vecNorm_scoreSecondOrderRemainder_le hOpenP hConvP hαP hαMLE_mem hThird
    hSmooth3 hStat
  have herr : vecNorm (αMLE y - αTrue) ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
    rw [vecNorm_sub_comm]
    exact P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpenP hSmooth3 hConvP hαP (hMLE y) hH
  have herr_sq : vecNorm (αMLE y - αTrue) ^ 2 ≤ (c₂ ^ 2)⁻¹ * vecNorm (P.avgScore αTrue x y) ^ 2 :=
    (pow_le_pow_left₀ (vecNorm_nonneg _) herr 2).trans_eq (by rw [mul_pow, inv_pow])
  calc vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y)
      ≤ (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αMLE y - αTrue) ^ 2 := hu
    _ ≤ (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) *
          ((c₂ ^ 2)⁻¹ * vecNorm (P.avgScore αTrue x y) ^ 2) :=
        mul_le_mul_of_nonneg_left herr_sq (by positivity)
    _ = ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) *
          vecNorm (P.avgScore αTrue x y) ^ 2 := by ring

private lemma abs_dotProduct_scoreSecondOrderRemainder_G_avgScore_le
    (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n] (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y))
    (y : Fin n → 𝒴) :
    |E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
        (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y)| ≤
      ((1 / (2 * c₂ ^ 4)) * c₁ * c₃ * (K : ℝ) ^ (3 / 2 : ℝ)) *
        (vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 2 *
          vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y)) := by
  let P := E.toConditionalDensityFamily
  have hc₁ := ((P.hasBoundedFIM_iff xQ x c₁).mp hFIM).1
  have hc₂ := ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1
  have hG := E.abs_dotProduct_G_mulVec_le hαTrue hFIM hH
    (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) (P.avgScore αTrue x y)
  have hu := E.vecNorm_scoreSecondOrderRemainder_mle_le hConv hαTrue hH hThird hMLE y
  calc |P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ P.avgScore αTrue x y)|
      ≤ (c₁ / c₂ ^ 2) * vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) *
          vecNorm (P.avgScore αTrue x y) := hG
    _ ≤ (c₁ / c₂ ^ 2) * (((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) *
            vecNorm (P.avgScore αTrue x y) ^ 2) * vecNorm (P.avgScore αTrue x y) := by
        gcongr
    _ = ((1 / (2 * c₂ ^ 4)) * c₁ * c₃ * (K : ℝ) ^ (3 / 2 : ℝ)) *
          (vecNorm (P.avgScore αTrue x y) ^ 2 * vecNorm (P.avgScore αTrue x y)) := by ring

private lemma abs_half_dotProduct_scoreSecondOrderRemainder_G_self_le
    (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n] (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y))
    (y : Fin n → 𝒴) :
    |(1 / 2 : ℝ) *
        (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ
            E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y))| ≤
      ((1 / 2 : ℝ) * (c₁ / c₂ ^ 2) *
          ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) ^ 2) *
        (vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 2 *
          vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 2) := by
  let P := E.toConditionalDensityFamily
  have hc₁ := ((P.hasBoundedFIM_iff xQ x c₁).mp hFIM).1
  have hc₂ := ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1
  have hG := E.abs_dotProduct_G_mulVec_le hαTrue hFIM hH
    (P.scoreSecondOrderRemainder αTrue (αMLE y) x y)
    (P.scoreSecondOrderRemainder αTrue (αMLE y) x y)
  have hu := E.vecNorm_scoreSecondOrderRemainder_mle_le hConv hαTrue hH hThird hMLE y
  have hu_sq : vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) ^ 2 ≤
      ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) ^ 2 *
        (vecNorm (P.avgScore αTrue x y) ^ 2) ^ 2 :=
    (pow_le_pow_left₀ (vecNorm_nonneg _) hu 2).trans_eq (by ring)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ
            P.scoreSecondOrderRemainder αTrue (αMLE y) x y)|
      ≤ (1 / 2 : ℝ) * ((c₁ / c₂ ^ 2) *
          vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 1 / 2),
          show (c₁ / c₂ ^ 2) * vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) *
            vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) =
            (c₁ / c₂ ^ 2) * vecNorm (P.scoreSecondOrderRemainder αTrue (αMLE y) x y) ^ 2 by ring]
    _ ≤ ((1 / 2 : ℝ) * (c₁ / c₂ ^ 2) *
          ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) ^ 2) *
          (vecNorm (P.avgScore αTrue x y) ^ 2 * vecNorm (P.avgScore αTrue x y) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hu_sq (by positivity : 0 ≤
          (1 / 2 : ℝ) * (c₁ / c₂ ^ 2))
        linarith

private lemma abs_klThirdOrderRemainder_mle_le
    (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₂ c₃ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y))
    (y : Fin n → 𝒴) :
    |E.klThirdOrderRemainder αTrue (αMLE y) xQ| ≤
      ((1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) / c₂ ^ 3) *
        vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 3 := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hOpenP : IsOpen P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact E.isOpen_paramDomain
  have hConvP : Convex ℝ P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact hConv
  have hc₂ := ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1
  have hc₃ := ((P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird).1
  have hαMLE_mem : αMLE y ∈ E.paramDomain := by
    have hm := ((P.isMLE_iff x y (αMLE y)).mp (hMLE y)).1
    rwa [toConditionalDensityFamily_paramDomain] at hm
  have hSmooth3 : ∀ i : Fin n,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain := fun i ↦ by
    rw [toConditionalDensityFamily_paramDomain]; exact E.contDiffOn_logDensity_three (x i) (y i)
  have herr : vecNorm (αMLE y - αTrue) ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
    rw [vecNorm_sub_comm]
    exact P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpenP hSmooth3 hConvP hαP (hMLE y) hH
  have herr_cube : vecNorm (αMLE y - αTrue) ^ 3 ≤ (c₂ ^ 3)⁻¹ * vecNorm (P.avgScore αTrue x y) ^ 3 :=
    (pow_le_pow_left₀ (vecNorm_nonneg _) herr 3).trans_eq (by rw [mul_pow, inv_pow])
  calc |E.klThirdOrderRemainder αTrue (αMLE y) xQ|
      ≤ (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * vecNorm (αMLE y - αTrue) ^ 3 :=
        E.abs_klThirdOrderRemainder_le hConv hαTrue hαMLE_mem hThird
    _ ≤ (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) *
          ((c₂ ^ 3)⁻¹ * vecNorm (P.avgScore αTrue x y) ^ 3) :=
        mul_le_mul_of_nonneg_left herr_cube (by positivity)
    _ = ((1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) / c₂ ^ 3) *
          vecNorm (P.avgScore αTrue x y) ^ 3 := by ring

/-- Automatic integrability of the `eerTermE2` integrand from convexity of $\mathcal{A}$,
Assumptions 2–5, and `IsMLE`. -/
theorem integrable_eerTermE2 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    Integrable
      (fun y : Fin n → 𝒴 ↦
        E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ E.toConditionalDensityFamily.avgScore αTrue x y))
      (E.toConditionalDensityFamily.jointCondMeasure αTrue x) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hprob := P.isProbabilityMeasure_jointCondMeasure hαP x
  have hc₁ := ((P.hasBoundedFIM_iff xQ x c₁).mp hFIM).1
  have hc₂ := ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1
  have hc₃ := ((P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird).1
  let C : ℝ := (1 / (2 * c₂ ^ 4)) * c₁ * c₃ * (K : ℝ) ^ (3 / 2 : ℝ)
  have hmeas : Measurable (fun y : Fin n → 𝒴 ↦
      P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
        (E.nonAsympMatrixG αTrue xQ x *ᵥ P.avgScore αTrue x y)) := by
    simp_rw [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (E.measurable_scoreSecondOrderRemainder_mle hConv hαTrue hH hMLE j).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (E.measurable_avgScore_expFamily hαTrue x k))
  refine (((integrable_const (1 : ℝ)).add (P.integrable_pow_four_vecNorm_avgScore hαP
    (E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x) hFourth)).const_mul C).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have h34 : vecNorm (P.avgScore αTrue x y) ^ 2 * vecNorm (P.avgScore αTrue x y) ≤
      1 + vecNorm (P.avgScore αTrue x y) ^ 4 := by
    simpa [pow_succ] using pow_three_le_one_add_pow_four_nonneg
      (vecNorm_nonneg (P.avgScore αTrue x y))
  exact (E.abs_dotProduct_scoreSecondOrderRemainder_G_avgScore_le hConv hαTrue hFIM hH hThird hMLE
    y).trans (mul_le_mul_of_nonneg_left h34 (by positivity))

/-- Automatic integrability of the `eerTermE3` integrand from convexity of $\mathcal{A}$,
Assumptions 2–5, and `IsMLE`. -/
theorem integrable_eerTermE3 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    Integrable
      (fun y : Fin n → 𝒴 ↦
        (1 / 2 : ℝ) *
          (E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
            (E.nonAsympMatrixG αTrue xQ x *ᵥ
              E.toConditionalDensityFamily.scoreSecondOrderRemainder αTrue (αMLE y) x y)))
      (E.toConditionalDensityFamily.jointCondMeasure αTrue x) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  let C : ℝ := (1 / 2 : ℝ) * (c₁ / c₂ ^ 2) *
    ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) ^ 2
  have hmeas : Measurable (fun y : Fin n → 𝒴 ↦
      (1 / 2 : ℝ) * (P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
        (E.nonAsympMatrixG αTrue xQ x *ᵥ P.scoreSecondOrderRemainder αTrue (αMLE y) x y))) := by
    simp_rw [dotProduct, Matrix.mulVec]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (E.measurable_scoreSecondOrderRemainder_mle hConv hαTrue hH hMLE j).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (E.measurable_scoreSecondOrderRemainder_mle hConv hαTrue hH hMLE k)))
  refine ((P.integrable_pow_four_vecNorm_avgScore hαP
    (E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x) hFourth).const_mul C).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (E.abs_half_dotProduct_scoreSecondOrderRemainder_G_self_le hConv hαTrue hFIM hH hThird hMLE
    y).trans_eq (by dsimp [C]; ring)

/-- Automatic integrability of the `eerTermE0` integrand from convexity of $\mathcal{A}$,
Assumptions 3–5, and `IsMLE`. -/
theorem integrable_eerTermE0 (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₂ c₃ c₄ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    Integrable
      (fun y : Fin n → 𝒴 ↦ E.klThirdOrderRemainder αTrue (αMLE y) xQ)
      (E.toConditionalDensityFamily.jointCondMeasure αTrue x) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hprob := P.isProbabilityMeasure_jointCondMeasure hαP x
  have hc₂ := ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1
  have hc₃ := ((P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird).1
  have hMeas := E.measurable_of_isMLE hConv hH hMLE
  have hmem_all : ∀ y, αMLE y ∈ E.paramDomain := fun y ↦ by
    have hm := ((P.isMLE_iff x y (αMLE y)).mp (hMLE y)).1
    rwa [toConditionalDensityFamily_paramDomain] at hm
  have hKL_meas : Measurable (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) := by
    rw [show (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) =
        fun y ↦ E.logPartition (αMLE y) xQ - E.logPartition αTrue xQ -
          ∑ k : Fin K, grad (fun α' ↦ E.logPartition α' xQ) αTrue k * (αMLE y k - αTrue k)
      from funext fun y ↦ E.condKLDiv_toConditionalDensityFamily hαTrue (hmem_all y) xQ]
    exact ((measurable_comp_of_continuousOn_open E.isOpen_paramDomain
      (E.contDiffOn_logPartition_three xQ).continuousOn hMeas hmem_all).sub measurable_const).sub
      (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (((measurable_pi_apply k).comp hMeas).sub measurable_const))
  have hmeas : Measurable (fun y : Fin n → 𝒴 ↦ E.klThirdOrderRemainder αTrue (αMLE y) xQ) := by
    simp_rw [klThirdOrderRemainder_def, dotProduct, Matrix.mulVec]
    exact hKL_meas.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp hMeas).sub measurable_const).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (((measurable_pi_apply k).comp hMeas).sub measurable_const))))
  let C : ℝ := (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) / c₂ ^ 3
  refine (((integrable_const (1 : ℝ)).add (P.integrable_pow_four_vecNorm_avgScore hαP
    (E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x) hFourth)).const_mul C).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (E.abs_klThirdOrderRemainder_mle_le hConv hαTrue hH hThird hMLE y).trans
    (mul_le_mul_of_nonneg_left (pow_three_le_one_add_pow_four_nonneg (vecNorm_nonneg _))
      (by positivity))

/-- Four-term decomposition of the expected excessive risk in a conditional exponential family:
$$\ell(x_{\mathrm{Q}}; x^n) = e_1 + e_2 + e_3 + e_0.$$ -/
theorem eer_eq_eerTermE1_add_eerTermE2_add_eerTermE3_add_eerTermE0
    (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    E.toConditionalDensityFamily.eer αTrue αMLE xQ x =
      E.eerTermE1 αTrue xQ x + E.eerTermE2 αTrue αMLE xQ x +
        E.eerTermE3 αTrue αMLE xQ x + E.eerTermE0 αTrue αMLE xQ x := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  obtain ⟨hc₂, hH_lb⟩ := (P.hasHessianSingularValueLowerBound_iff x c₂).mp hH
  have hInt1 := E.integrable_eerTermE1 hαTrue xQ x
  have hInt2 := E.integrable_eerTermE2 hConv hαTrue hFIM hH hThird hFourth hMLE
  have hInt3 := E.integrable_eerTermE3 hConv hαTrue hFIM hH hThird hFourth hMLE
  have hInt0 := E.integrable_eerTermE0 hConv hαTrue hH hThird hFourth hMLE
  rw [ConditionalDensityFamily.eer_def,
    show (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) = fun y ↦
      (((1 / 2 : ℝ) * (P.avgScore αTrue x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ P.avgScore αTrue x y)) +
        (P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ P.avgScore αTrue x y))) +
        (1 / 2 : ℝ) * (P.scoreSecondOrderRemainder αTrue (αMLE y) x y ⬝ᵥ
          (E.nonAsympMatrixG αTrue xQ x *ᵥ
            P.scoreSecondOrderRemainder αTrue (αMLE y) x y))) +
        E.klThirdOrderRemainder αTrue (αMLE y) xQ
    from funext fun y ↦ E.condKLDiv_eq_four_terms hαTrue hc₂ (hH_lb αTrue hαP y)]
  have h12 := integral_add hInt1 hInt2
  have h123 := integral_add (hInt1.add hInt2) hInt3
  have h1230 := integral_add ((hInt1.add hInt2).add hInt3) hInt0
  exact h1230.trans (congrArg (· + _) (h123.trans (congrArg (· + _) h12)))

/-- Exact evaluation of the leading term $e_1$:
$$e_1 = \frac{r(x_{\mathrm{Q}}; x^n)}{n}.$$ -/
theorem eerTermE1_eq_eerCoeff_div_n (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain) (xQ : 𝒳) {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂) :
    E.eerTermE1 αTrue xQ x =
      E.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) := by
  let P := E.toConditionalDensityFamily; let Jbar := P.avgDemFIM αTrue x
  let HQ := hessian (fun α' ↦ E.logPartition α' xQ) αTrue
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  rw [eerTermE1_def, integral_const_mul,
    P.integral_dotProduct_mulVec_avgScore E.hasZeroMeanScore_toConditionalDensityFamily hαP
      (E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x) (E.nonAsympMatrixG αTrue xQ x),
    E.eerCoeff_eq_expFamilyEERCoeff hαTrue xQ hH, expFamilyEERCoeff_def,
    E.fim_toConditionalDensityFamily hαTrue xQ]
  have htr : (E.nonAsympMatrixG αTrue xQ x * Jbar).trace = (HQ * Jbar⁻¹).trace := by
    rw [nonAsympMatrixG_def, Matrix.trace_mul_comm (Jbar⁻¹ * HQ * Jbar⁻¹) Jbar,
      show Jbar * (Jbar⁻¹ * HQ * Jbar⁻¹) = (Jbar * Jbar⁻¹ * HQ) * Jbar⁻¹ by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (Jbar * Jbar⁻¹ * HQ) Jbar⁻¹,
      show Jbar⁻¹ * (Jbar * Jbar⁻¹ * HQ) = (Jbar⁻¹ * Jbar * Jbar⁻¹) * HQ by
        simp only [Matrix.mul_assoc],
      nonsing_inv_mul_self_mul_nonsing_inv, Matrix.trace_mul_comm]
  rw [htr]; ring

private lemma integrable_sq_vecNorm_avgScore_local {n : ℕ}
    (P : ConditionalDensityFamily K 𝒳 𝒴) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2)
      (P.jointCondMeasure αTrue x) := by
  rw [show (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2) = fun y ↦
      ((n : ℝ) ^ 2)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 2 from funext fun y ↦ by
    rw [ConditionalDensityFamily.avgScore_eq_inv_smul_sum_score, vecNorm_smul, abs_inv,
      Nat.abs_cast, mul_pow, inv_pow]]
  exact (P.integrable_sq_vecNorm_sum_score hαTrue hCov Finset.univ).const_mul _

private lemma fourthMoment_avgScore_bound_setup (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄) :
    0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      Integrable (fun y : Fin n → 𝒴 ↦
          vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 4)
        (E.toConditionalDensityFamily.jointCondMeasure αTrue x) ∧
      ∫ y : Fin n → 𝒴, vecNorm (E.toConditionalDensityFamily.avgScore αTrue x y) ^ 4
          ∂(E.toConditionalDensityFamily.jointCondMeasure αTrue x) ≤
        ((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hCov := E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x
  exact ⟨((P.hasBoundedFIM_iff xQ x c₁).mp hFIM).1,
    ((P.hasHessianSingularValueLowerBound_iff x c₂).mp hH).1,
    ((P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird).1,
    nonneg_of_fourth hFourth,
    P.integrable_pow_four_vecNorm_avgScore hαP hCov hFourth,
    P.integral_pow_four_vecNorm_avgScore_le E.hasZeroMeanScore_toConditionalDensityFamily hαP hFIM
      hCov hFourth⟩

/-- Non-asymptotic upper bound on $|e_2|$:
$$|e_2| \le \frac{\tilde{a}_1}{n^{1.5}}.$$ -/
theorem abs_eerTermE2_le (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    |E.eerTermE2 αTrue αMLE xQ x| ≤
      nonAsympScaledA1 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ (1.5 : ℝ)) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hCov := E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hZ4_int, hZ4_le⟩ :=
    E.fourthMoment_avgScore_bound_setup hαTrue hFIM hH hThird hFourth
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let M : ℝ := ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)
  let A : ℝ := ((n : ℝ) ^ 2)⁻¹ * M; let B : ℝ := c₁ * (K : ℝ) / (n : ℝ)
  have hM : 0 ≤ M := by positivity
  have hcs := abs_integral_le_of_le_mul_sq_mul hZ4_int
    (integrable_sq_vecNorm_avgScore_local P hαP hCov)
    (E.integrable_eerTermE2 hConv hαTrue hFIM hH hThird hFourth hMLE)
    hZ4_le
    (P.integral_sq_vecNorm_avgScore_le E.hasZeroMeanScore_toConditionalDensityFamily hαP hFIM hCov)
    (by positivity) (by positivity) (by positivity)
    (E.abs_dotProduct_scoreSecondOrderRemainder_G_avgScore_le hConv hαTrue hFIM hH hThird hMLE)
  rw [eerTermE2_def]; refine hcs.trans (le_of_eq ?_)
  have hA_half : A ^ (1 / 2 : ℝ) = (n : ℝ)⁻¹ * M ^ (1 / 2 : ℝ) := by
    dsimp [A]; rw [Real.mul_rpow (by positivity) hM, Real.inv_rpow (sq_nonneg (n : ℝ)),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hB_half : B ^ (1 / 2 : ℝ) =
      c₁ ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    dsimp [B]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hn_pos.le),
      Real.mul_rpow hc₁.le (Nat.cast_nonneg K), Real.inv_rpow hn_pos.le]
  have hc1_pow : c₁ * c₁ ^ (1 / 2 : ℝ) = c₁ ^ (3 / 2 : ℝ) := by
    calc c₁ * c₁ ^ (1 / 2 : ℝ) = c₁ ^ (1 : ℝ) * c₁ ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = c₁ ^ ((1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hc₁ 1 (1 / 2 : ℝ)).symm
      _ = c₁ ^ (3 / 2 : ℝ) := by norm_num
  have hK_pow : (K : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) = (K : ℝ) ^ 2 := by
    rw [← Real.rpow_add' (Nat.cast_nonneg K) (by norm_num),
      show (3 / 2 : ℝ) + (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn_pow : (n : ℝ)⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 1 / (n : ℝ) ^ (1.5 : ℝ) := by
    rw [← mul_inv, ← one_div]; congr 1
    calc (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hn_pos 1 (1 / 2 : ℝ)).symm
      _ = (n : ℝ) ^ (1.5 : ℝ) := by norm_num
  rw [hA_half, hB_half, nonAsympScaledA1_def, nonAsympCoeffA1_def]; dsimp [M]
  calc (1 / (2 * c₂ ^ 4)) * c₁ * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) *
        ((n : ℝ)⁻¹ * M ^ (1 / 2 : ℝ) *
          (c₁ ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹))
      = (1 / (2 * c₂ ^ 2)) * (c₁ * c₁ ^ (1 / 2 : ℝ)) * c₃ *
          ((K : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ)) *
          M ^ (1 / 2 : ℝ) / c₂ ^ 2 * ((n : ℝ)⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
        field_simp [hc₂.ne']
    _ = (1 / (2 * c₂ ^ 2)) * c₁ ^ (3 / 2 : ℝ) * c₃ * (K : ℝ) ^ 2 *
          M ^ (1 / 2 : ℝ) / c₂ ^ 2 * (1 / (n : ℝ) ^ (1.5 : ℝ)) := by
        rw [hc1_pow, hK_pow, hn_pow]

/-- Non-asymptotic upper bound on $|e_3|$:
$$|e_3| \le \frac{\tilde{a}_3}{n^2}.$$ -/
theorem abs_eerTermE3_le (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    |E.eerTermE3 αTrue αMLE xQ x| ≤
      nonAsympScaledA3 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ 2) := by
  let P := E.toConditionalDensityFamily
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hZ4_int, hZ4_le⟩ :=
    E.fourthMoment_avgScore_bound_setup hαTrue hFIM hH hThird hFourth
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let A : ℝ := ((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ))
  have hA : 0 ≤ A := by positivity
  have hcs := abs_integral_le_of_le_mul_sq_mul
    (Z := fun y ↦ vecNorm (P.avgScore αTrue x y))
    (W := fun y ↦ vecNorm (P.avgScore αTrue x y) ^ 2)
    hZ4_int (by convert hZ4_int using 2; ring)
    (E.integrable_eerTermE3 hConv hαTrue hFIM hH hThird hFourth hMLE)
    hZ4_le (by convert hZ4_le using 3; ring) hA hA (by positivity)
    (E.abs_half_dotProduct_scoreSecondOrderRemainder_G_self_le hConv hαTrue hFIM hH hThird hMLE)
  rw [eerTermE3_def]; refine hcs.trans (le_of_eq ?_)
  have hA_sq : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by
    rw [← Real.rpow_add' hA (by norm_num)]; norm_num
  have hK3 : ((K : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (K : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg K),
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hA_sq, nonAsympScaledA3_def, nonAsympCoeffA3_def]; dsimp [A]
  calc (1 / 2 : ℝ) * (c₁ / c₂ ^ 2) *
        ((1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) * (c₂ ^ 2)⁻¹) ^ 2 *
        (((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)))
      = (1 / 8 : ℝ) * (c₁ / c₂ ^ 2) * c₃ ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ)) ^ 2 *
          (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) / c₂ ^ 4 *
          (1 / (n : ℝ) ^ 2) := by
        field_simp [hc₂.ne', hn_pos.ne']; ring
    _ = (1 / 8 : ℝ) * (c₁ / c₂ ^ 2) * c₃ ^ 2 * (K : ℝ) ^ 3 *
          (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) / c₂ ^ 4 *
          (1 / (n : ℝ) ^ 2) := by rw [hK3]

/-- Non-asymptotic upper bound on $|e_0|$:
$$|e_0| \le \frac{\tilde{a}_2}{n^{1.5}}.$$ -/
theorem abs_eerTermE0_le (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    |E.eerTermE0 αTrue αMLE xQ x| ≤
      nonAsympScaledA2 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ (1.5 : ℝ)) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hprob := P.isProbabilityMeasure_jointCondMeasure hαP x
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hZ4_int, hZ4_le⟩ :=
    E.fourthMoment_avgScore_bound_setup hαTrue hFIM hH hThird hFourth
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let M : ℝ := ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)
  let A : ℝ := ((n : ℝ) ^ 2)⁻¹ * M
  have hM : 0 ≤ M := by positivity
  have hy := abs_integral_le_of_le_mul_pow_three hZ4_int
    (E.integrable_eerTermE0 hConv hαTrue hH hThird hFourth hMLE)
    hZ4_le (by positivity) (by positivity)
    (E.abs_klThirdOrderRemainder_mle_le hConv hαTrue hH hThird hMLE)
  rw [eerTermE0_def]; refine hy.trans (le_of_eq ?_)
  have hA_34 : A ^ (3 / 4 : ℝ) = (1 / (n : ℝ) ^ (1.5 : ℝ)) * M ^ (3 / 4 : ℝ) := by
    dsimp [A]; rw [Real.mul_rpow (by positivity) hM, Real.inv_rpow (sq_nonneg (n : ℝ)),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, one_div,
      show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = (1.5 : ℝ) by norm_num]
  rw [hA_34, nonAsympScaledA2_def, nonAsympCoeffA2_def]; dsimp [M]; ring

/-- **Main non-asymptotic EER upper bound (Theorem 2, scale-invariant form)**: for any conditional
exponential family on a convex open parameter domain $\mathcal{A}$ satisfying Assumptions 2–5 and
`IsMLE`, and for every $n \ge 1$,
$$\ell(x_{\mathrm{Q}}; x^n) \le \frac{r(x_{\mathrm{Q}}; x^n)}{n} +
  \frac{\tilde{a}_1 + \tilde{a}_2}{n^{1.5}} + \frac{\tilde{a}_3}{n^2},$$
where $\tilde{a}_1 = a_1 / c_2^2$, $\tilde{a}_2 = a_2 / c_2^3$, and $\tilde{a}_3 = a_3 / c_2^4$. -/
theorem eer_le_nonAsymp_scaled_bound (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    E.toConditionalDensityFamily.eer αTrue αMLE xQ x ≤
      E.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) +
        (nonAsympScaledA1 K n c₁ c₂ c₃ c₄ + nonAsympScaledA2 K n c₁ c₂ c₃ c₄) *
          (1 / (n : ℝ) ^ (1.5 : ℝ)) +
        nonAsympScaledA3 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ 2) := by
  have hdecomp := E.eer_eq_eerTermE1_add_eerTermE2_add_eerTermE3_add_eerTermE0
    hConv hαTrue hFIM hH hThird hFourth hMLE
  have he1 := E.eerTermE1_eq_eerCoeff_div_n hαTrue xQ hH
  have he2 := (le_abs_self _).trans (E.abs_eerTermE2_le hConv hαTrue hFIM hH hThird hFourth hMLE)
  have he3 := (le_abs_self _).trans (E.abs_eerTermE3_le hConv hαTrue hFIM hH hThird hFourth hMLE)
  have he0 := (le_abs_self _).trans (E.abs_eerTermE0_le hConv hαTrue hFIM hH hThird hFourth hMLE)
  rw [hdecomp, he1]
  linarith [show (nonAsympScaledA1 K n c₁ c₂ c₃ c₄ + nonAsympScaledA2 K n c₁ c₂ c₃ c₄) *
      (1 / (n : ℝ) ^ (1.5 : ℝ)) =
      nonAsympScaledA1 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ (1.5 : ℝ)) +
        nonAsympScaledA2 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ (1.5 : ℝ)) by ring]

/-- **Main non-asymptotic EER upper bound (Theorem 2, verbatim $c_2 \ge 1$ form)**: under the
hypotheses of `eer_le_nonAsymp_scaled_bound` with $c_2 \ge 1$, the bound holds verbatim with the
paper's unscaled constants $a_1, a_2, a_3$:
$$\ell(x_{\mathrm{Q}}; x^n) \le \frac{r(x_{\mathrm{Q}}; x^n)}{n} +
  \frac{a_1 + a_2}{n^{1.5}} + \frac{a_3}{n^2}.$$ -/
theorem eer_le_nonAsymp_bound_of_one_le (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hc₂_ge : 1 ≤ c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    E.toConditionalDensityFamily.eer αTrue αMLE xQ x ≤
      E.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) +
        (nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ + nonAsympCoeffA2 K n c₁ c₃ c₄) *
          (1 / (n : ℝ) ^ (1.5 : ℝ)) +
        nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ 2) := by
  let P := E.toConditionalDensityFamily
  have hc₁ : 0 ≤ c₁ := ((P.hasBoundedFIM_iff xQ x c₁).mp hFIM).1.le
  have hc₃ : 0 ≤ c₃ := ((P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird).1
  have hc₄ : 0 ≤ c₄ := nonneg_of_fourth hFourth
  have hscaled := E.eer_le_nonAsymp_scaled_bound hConv hαTrue hFIM hH hThird hFourth hMLE
  have h12 := mul_le_mul_of_nonneg_right (add_le_add
    (nonAsympScaledA1_le_nonAsympCoeffA1_of_one_le K n hc₁ hc₂_ge hc₃ hc₄)
    (nonAsympScaledA2_le_nonAsympCoeffA2_of_one_le K n c₁ hc₂_ge hc₃ hc₄))
    (by positivity : 0 ≤ 1 / (n : ℝ) ^ (1.5 : ℝ))
  have h3 := mul_le_mul_of_nonneg_right
    (nonAsympScaledA3_le_nonAsympCoeffA3_of_one_le K n (c₃ := c₃) hc₁ hc₂_ge hc₄)
    (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
  linarith

end ConditionalExponentialFamily

export ConditionalExponentialFamily
  (nonAsympMatrixG nonAsympMatrixG_def isSymm_hessian_logPartition
   condKLDiv_eq_four_terms
   eerTermE1 eerTermE1_def eerTermE2 eerTermE2_def
   eerTermE3 eerTermE3_def eerTermE0 eerTermE0_def
   integrable_eerTermE1 integrable_eerTermE2 integrable_eerTermE3 integrable_eerTermE0
   eer_eq_eerTermE1_add_eerTermE2_add_eerTermE3_add_eerTermE0
   eerTermE1_eq_eerCoeff_div_n
   abs_eerTermE2_le abs_eerTermE3_le abs_eerTermE0_le
   eer_le_nonAsymp_scaled_bound eer_le_nonAsymp_bound_of_one_le)

/-! ### Part 3: Gaussian Specialization and Joint Non-Vacuity Witness -/

/-- Exact finite-$n$ equality $\ell(x_{\mathrm{Q}}; x^n) = r(x_{\mathrm{Q}}; x^n) / n$ for the
Gaussian conditional exponential family (reflecting $c_3 = 0$). -/
theorem gaussianExpFamily_eer_eq_eerCoeff_mul_inv_n {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.eer αTrue (gaussianMLE x) xQ x =
      gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) := by
  rw [gaussianExpFamily_eer_eq_eerCoeff_div, div_eq_mul_inv, one_div]

/-- Non-asymptotic EER upper bound specialized to the Gaussian conditional exponential family:
holds for all nonnegative regularity constants $c_1, c_2, c_3, c_4 \ge 0$ (and with exact
equality when $c_3 = 0$). -/
theorem gaussianExpFamily_eer_le_nonAsymp_scaled_bound {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K)
    {c₁ c₂ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    gaussianExpFamily.toConditionalDensityFamily.eer αTrue (gaussianMLE x) xQ x ≤
      gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) +
        (nonAsympScaledA1 K n c₁ c₂ c₃ c₄ + nonAsympScaledA2 K n c₁ c₂ c₃ c₄) *
          (1 / (n : ℝ) ^ (1.5 : ℝ)) +
        nonAsympScaledA3 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ 2) := by
  rw [gaussianExpFamily_eer_eq_eerCoeff_mul_inv_n αTrue xQ x]
  have ha1 := nonAsympScaledA1_nonneg K n (c₂ := c₂) hc₁ hc₃ hc₄
  have ha2 := nonAsympScaledA2_nonneg K n c₁ hc₂ hc₃ hc₄
  have ha3 := nonAsympScaledA3_nonneg K n (c₃ := c₃) hc₁ hc₂ hc₄
  linarith [mul_nonneg (add_nonneg ha1 ha2) (by positivity : 0 ≤ 1 / (n : ℝ) ^ (1.5 : ℝ)),
    mul_nonneg ha3 (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)]

/-- Verbatim non-asymptotic EER upper bound specialized to the Gaussian conditional exponential
family for all nonnegative regularity constants $c_1, c_2, c_3, c_4 \ge 0$. -/
theorem gaussianExpFamily_eer_le_nonAsymp_bound {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K)
    {c₁ c₂ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    gaussianExpFamily.toConditionalDensityFamily.eer αTrue (gaussianMLE x) xQ x ≤
      gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x * (1 / (n : ℝ)) +
        (nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ + nonAsympCoeffA2 K n c₁ c₃ c₄) *
          (1 / (n : ℝ) ^ (1.5 : ℝ)) +
        nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ * (1 / (n : ℝ) ^ 2) := by
  rw [gaussianExpFamily_eer_eq_eerCoeff_mul_inv_n αTrue xQ x]
  have ha1 := nonAsympCoeffA1_nonneg K n (c₂ := c₂) hc₁ hc₃ hc₄
  have ha2 := nonAsympCoeffA2_nonneg K n c₁ hc₃ hc₄
  have ha3 := nonAsympCoeffA3_nonneg K n (c₂ := c₂) (c₃ := c₃) hc₁ hc₄
  linarith [mul_nonneg (add_nonneg ha1 ha2) (by positivity : 0 ≤ 1 / (n : ℝ) ^ (1.5 : ℝ)),
    mul_nonneg ha3 (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)]

/-- Concrete $K = 2, n = 2$ heterogeneous non-vacuity witness on `gaussianExpFamily`
simultaneously satisfying every hypothesis of `eer_le_nonAsymp_scaled_bound` and
`eer_le_nonAsymp_bound_of_one_le` (with $c_1 = 4$, $c_2 = 1 \ge 1$, $c_3 = 0$, $c_4 = 128$) and
establishing both non-asymptotic bounds. -/
theorem nonAsymptoticEER_nonvacuity_witness_K2 (αTrue : Fin 2 → ℝ) :
    let E := gaussianExpFamily (K := 2)
    let P := E.toConditionalDensityFamily
    let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
    let x : Fin 2 → PosScaleVec 2 :=
      ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
        ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
    Convex ℝ E.paramDomain ∧
      αTrue ∈ E.paramDomain ∧
      P.HasBoundedFIM xQ x 4 ∧
      P.HasHessianSingularValueLowerBound x 1 ∧
      (1 : ℝ) ≤ 1 ∧
      P.HasBoundedThirdPartialDeriv xQ x 0 ∧
      P.HasBoundedScoreFourthMoment αTrue x 128 ∧
      (∀ y, P.IsMLE x y (gaussianMLE x y)) ∧
      P.eer αTrue (gaussianMLE x) xQ x ≤
        P.eerCoeff αTrue xQ x * (1 / (2 : ℝ)) +
          (nonAsympScaledA1 2 2 4 1 0 128 + nonAsympScaledA2 2 2 4 1 0 128) *
            (1 / (2 : ℝ) ^ (1.5 : ℝ)) +
          nonAsympScaledA3 2 2 4 1 0 128 * (1 / (2 : ℝ) ^ 2) ∧
      P.eer αTrue (gaussianMLE x) xQ x ≤
        P.eerCoeff αTrue xQ x * (1 / (2 : ℝ)) +
          (nonAsympCoeffA1 2 2 4 1 0 128 + nonAsympCoeffA2 2 2 4 0 128) *
            (1 / (2 : ℝ) ^ (1.5 : ℝ)) +
          nonAsympCoeffA3 2 2 4 1 0 128 * (1 / (2 : ℝ) ^ 2) := by
  dsimp only
  let E := gaussianExpFamily (K := 2)
  let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
  let x : Fin 2 → PosScaleVec 2 :=
    ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
      ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
  have hConv : Convex ℝ E.paramDomain := by rw [gaussianExpFamily_paramDomain]; exact convex_univ
  have hα : αTrue ∈ E.paramDomain := by rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  obtain ⟨_, hFIM, hH, hThird, hFourth, _⟩ := gaussianExpFamily_joint_assumptions_witness αTrue
  have hMLE : ∀ y, E.toConditionalDensityFamily.IsMLE x y (gaussianMLE x y) := isMLE_gaussianMLE x
  refine ⟨hConv, hα, hFIM, hH, le_rfl, hThird, hFourth, hMLE, ?_, ?_⟩
  · exact E.eer_le_nonAsymp_scaled_bound hConv hα hFIM hH hThird hFourth hMLE
  · exact E.eer_le_nonAsymp_bound_of_one_le hConv hα hFIM hH le_rfl hThird hFourth hMLE

end Papers.arxiv_2606_28926

end
