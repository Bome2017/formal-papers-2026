module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13464.ClosedFormPid

/-!
# Gain-Sweep 2D Benchmark and Optimal Cross-Covariance Initialization

This module formalizes two concrete analytical constructions from the supplementary material of
`arXiv:2610.13464v1`, serving simultaneously as faithful formalizations of the paper's analytical
examples and as intended-domain non-vacuity witnesses for Theorem 1 (`gaussian_broja_pid`) and
Corollary 1 (`gaussian_broja_full_pid`) on multidimensional (`d_M = 2`) Gaussian systems:

1. **Gain-sweep 2D benchmark (Section 6 `fig:gain_sweep`, Appendix D.2
   `subsec:supp-benchmark-examples`, `Main_Paper.tex:1546-1596`)**:
   * Two-dimensional independent standard Gaussian target `M = (M₁, M₂) ~ N(0, I₂)` on `Fin 2`,
     with sources `X = H_X M + ε_X` (`H_X = diag(α, 1)`) and `Y = H_Y M + ε_Y`
     (`H_Y = diag(1, √2)`), where `ε_X, ε_Y ~ N(0, I₂)` are mutually independent and independent
     of `M`.
   * Explicit posterior covariances `Γ_X = diag((1 + α²)⁻¹, 2⁻¹)` (`gainSweepCondCovX`) and
     `Γ_Y = diag(2⁻¹, 3⁻¹)` (`gainSweepCondCovY`).
   * Generalized eigenvalues `(1 + α²) / 2` along direction `M₁` and `2 / 3` along direction `M₂`.
   * Exact closed-form BROJA unique informations, union information, redundancy, and synergy for
     every gain `α : ℝ`, proving the regime switch at `|α| = 1`:
     - For `|α| ≤ 1`: `UI_X^{BROJA} = 0` and `UI_Y^{BROJA} > 0` (`Y` dominates both directions).
     - For `|α| > 1`: **both** `UI_X^{BROJA} = (1/2) log_2 ((1 + α²) / 2) > 0` **and**
       `UI_Y^{BROJA} = (1/2) log_2 (3 / 2) > 0` are strictly positive simultaneously — a
       genuinely multidimensional phenomenon impossible for `d_M = 1`
       (`gaussian_broja_mmi_of_unique`).

2. **Eigen-PID optimal cross-covariance and whitened initialization (Appendix D.3
   `sec:optimal-covariance-initialization`, Equations `eq:sigma-xy-star`–
   `eq:optimal-whitened-initialization`, `Main_Paper.tex:1614-1668`)**:
   * Optimal source cross-covariance `Σ_{XY}^\star := Σ_{XM} (S_M - Γ^\star)^† Σ_{MY}`
     (`optSourceCrossCov`), assembled `3 × 3` block covariance `Σ^\star` (`optJointCov`), and
     whitened noise cross-correlation `S^\star := N_X^{-1/2} (Σ_{XY}^\star - Σ_{XM} S_M⁻¹ Σ_{MY})
     N_Y^{-1/2}` (`optWhitenedInit`).
   * Theorems under Assumption 1 proving positive semidefiniteness of `Σ^\star`
     (`posSemidef_optJointCov`), target–source marginal preservation (`optJointCov_submatrix_inl`,
     `optJointCov_submatrix_inr`), conditional covariance optimality
     `Σ^\star.gaussianCondCov = Γ^\star` (`gaussianCondCov_optJointCov`), and validity of the
     whitened source-noise cross-covariance (`channelNoiseCov_sqrt_mul_optWhitenedInit`,
     `posSemidef_fromBlocks_optWhitenedInit`).

## Main declarations

* `gainSweepGainX`, `gainSweepGainX_def`, `gainSweepGainY`, `gainSweepGainY_def`,
  `gainSweepJointCov`, `gainSweepJointCov_def`, `posDef_gainSweepJointCov`, `gainSweepLaw`,
  `gainSweepLaw_def`, `gainSweepMarginalX`, `gainSweepMarginalX_def`, `gainSweepMarginalY`,
  `gainSweepMarginalY_def`.
* `gainSweepCondCovX`, `gainSweepCondCovY`, `gainSweep_uniqueInfoX_eq`, `gainSweep_uniqueInfoY_eq`,
  `gainSweep_regime_subcritical`, `gainSweep_regime_critical`, `gainSweep_regime_supercritical`.
* `optSourceCrossCov`, `optSourceCrossCov_def`, `optWhitenedInit`, `optWhitenedInit_def`,
  `optJointCov`, `optJointCov_def`, `optJointCov_submatrix_inl`, `optJointCov_submatrix_inr`,
  `posSemidef_optJointCov`, `gaussianCondCov_optJointCov`,
  `channelNoiseCov_sqrt_mul_optWhitenedInit`, `posSemidef_fromBlocks_optWhitenedInit`.

## Source correspondence

Formalizes Section 6 (`sec:numerical`, `fig:gain_sweep`, line 926), Appendix D.2
(`subsec:supp-benchmark-examples`, lines 1546–1596), and Appendix D.3
(`sec:optimal-covariance-initialization`, Equations (115)–(122), `eq:sigma-xy-star`–
`eq:optimal-whitened-initialization`, lines 1614–1668) of Ohad Sheelo, Tal Golan, and
Ari Pakman, "Gaussian BROJA Partial Information Decomposition in Closed Form"
(`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2610_13464

section GainSweepBenchmark

/-! ### 1. Two-Dimensional Gain-Sweep Model (`Fin 2`, Appendix D.2) -/

/-- Channel gain matrix `H_X(α) = diag(α, 1)` on `Fin 2` (`subsec:supp-benchmark-examples`). -/
def gainSweepGainX (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![α, 1]

/-- Definitional unfolding of `gainSweepGainX`. -/
theorem gainSweepGainX_def (α : ℝ) :
    gainSweepGainX α = Matrix.diagonal ![α, 1] := by
  rfl

/-- Channel gain matrix `H_Y = diag(1, √2)` on `Fin 2` (`subsec:supp-benchmark-examples`). -/
def gainSweepGainY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, √2]

/-- Definitional unfolding of `gainSweepGainY`. -/
theorem gainSweepGainY_def :
    gainSweepGainY = Matrix.diagonal ![1, √2] := by
  rfl

/-- Joint covariance matrix `S(α)` of `(M, (X, Y))` in the 2D gain-sweep model with
`M ~ N(0, I₂)` and independent noises `ε_X, ε_Y ~ N(0, I₂)`:
`H_{XY}(α) = fromRows (gainSweepGainX α) gainSweepGainY`, `R_{XY} = I_{Fin 2 ⊕ Fin 2}`. -/
def gainSweepJointCov (α : ℝ) : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℝ :=
  linearChannelJointCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.fromRows (gainSweepGainX α) gainSweepGainY)
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)

/-- Definitional unfolding of `gainSweepJointCov`. -/
theorem gainSweepJointCov_def (α : ℝ) :
    gainSweepJointCov α =
      linearChannelJointCov 1 (Matrix.fromRows (gainSweepGainX α) gainSweepGainY) 1 := by
  rfl

/-- The joint covariance `gainSweepJointCov α` of the 2D gain-sweep model is strictly positive
definite for every gain `α : ℝ`, witnessing joint satisfiability of all hypotheses of Theorem 1
(`gaussian_broja_pid`) and Corollary 1 (`gaussian_broja_full_pid`) on `Fin 2`. -/
theorem posDef_gainSweepJointCov (α : ℝ) : (gainSweepJointCov α).PosDef :=
  posDef_linearChannelJointCov Matrix.PosDef.one Matrix.PosDef.one _

private lemma gainSweepSubmatrix_X (α : ℝ) :
    (gainSweepJointCov α).submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl) =
      linearChannelJointCov 1 (gainSweepGainX α) 1 := by
  ext (i | i) (j | j)
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def, Matrix.mul_apply, Matrix.one_apply]

private lemma gainSweepSubmatrix_Y (α : ℝ) :
    (gainSweepJointCov α).submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr) =
      linearChannelJointCov 1 gainSweepGainY 1 := by
  ext (i | i) (j | j)
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def]
  · simp [gainSweepJointCov_def, linearChannelJointCov_def, Matrix.mul_apply, Matrix.one_apply]

private lemma diagonal_inv_fin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  rw [inv_diagonal_eq (by intro i; fin_cases i <;> assumption)]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Posterior covariance `Γ_X(α) = Cov(M | X) = diag((1 + α²)⁻¹, 1/2)` in the 2D gain-sweep
model (`Main_Paper.tex:1590-1594`). -/
theorem gainSweepCondCovX (α : ℝ) :
    ((gainSweepJointCov α).submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)).gaussianCondCov =
      Matrix.diagonal ![(1 + α ^ 2)⁻¹, (2 : ℝ)⁻¹] := by
  rw [gainSweepSubmatrix_X]
  obtain ⟨hpd, hinv⟩ := inv_gaussianCondCov_linearChannelJointCov
    (Matrix.PosDef.one (n := Fin 2)) (Matrix.PosDef.one (n := Fin 2)) (gainSweepGainX α)
  have hprecision : (linearChannelJointCov 1 (gainSweepGainX α) 1).gaussianCondCov⁻¹ =
      Matrix.diagonal ![1 + α ^ 2, 2] := by
    rw [hinv, inv_one, Matrix.mul_one, gainSweepGainX_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]; ring
  calc (linearChannelJointCov 1 (gainSweepGainX α) 1).gaussianCondCov
      = ((linearChannelJointCov 1 (gainSweepGainX α) 1).gaussianCondCov⁻¹)⁻¹ :=
        (Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)).symm
    _ = (Matrix.diagonal ![1 + α ^ 2, 2])⁻¹ := by rw [hprecision]
    _ = Matrix.diagonal ![(1 + α ^ 2)⁻¹, (2 : ℝ)⁻¹] :=
        diagonal_inv_fin2 (by positivity) (by norm_num)

/-- Posterior covariance `Γ_Y = Cov(M | Y) = diag(1/2, 1/3)` in the 2D gain-sweep model
(`Main_Paper.tex:1590-1594`). -/
theorem gainSweepCondCovY (α : ℝ) :
    ((gainSweepJointCov α).submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr)).gaussianCondCov =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (3 : ℝ)⁻¹] := by
  rw [gainSweepSubmatrix_Y]
  obtain ⟨hpd, hinv⟩ := inv_gaussianCondCov_linearChannelJointCov
    (Matrix.PosDef.one (n := Fin 2)) (Matrix.PosDef.one (n := Fin 2)) gainSweepGainY
  have hprecision : (linearChannelJointCov 1 gainSweepGainY 1).gaussianCondCov⁻¹ =
      Matrix.diagonal ![2, 3] := by
    rw [hinv, inv_one, Matrix.mul_one, gainSweepGainY_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  calc (linearChannelJointCov 1 gainSweepGainY 1).gaussianCondCov
      = ((linearChannelJointCov 1 gainSweepGainY 1).gaussianCondCov⁻¹)⁻¹ :=
        (Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)).symm
    _ = (Matrix.diagonal ![2, 3])⁻¹ := by rw [hprecision]
    _ = Matrix.diagonal ![(2 : ℝ)⁻¹, (3 : ℝ)⁻¹] :=
        diagonal_inv_fin2 (by norm_num) (by norm_num)

private lemma sum_genEigenvalues_diagonal_fin2 {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hY : (Matrix.diagonal ![b₁, b₂]).IsHermitian) (f : ℝ → ℝ) :
    ∑ i : Fin 2, f (genEigenvalues (Matrix.diagonal ![a₁, a₂]) (Matrix.diagonal ![b₁, b₂]) hY i) =
      f (b₁ / a₁) + f (b₂ / a₂) := by
  have ha_pos : ∀ i : Fin 2, 0 < ![a₁, a₂] i := by
    intro i; fin_cases i <;> assumption
  have hW_eq : whitenedTarget (Matrix.diagonal ![a₁, a₂]) (Matrix.diagonal ![b₁, b₂]) =
      Matrix.diagonal ![b₁ / a₁, b₂ / a₂] := by
    rw [whitenedTarget_def, invSqrt_diagonal_eq ha_pos,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · calc (Real.sqrt a₁)⁻¹ * b₁ * (Real.sqrt a₁)⁻¹
          = b₁ * (Real.sqrt a₁ * Real.sqrt a₁)⁻¹ := by rw [mul_inv]; ring
        _ = b₁ / a₁ := by rw [Real.mul_self_sqrt ha₁.le, div_eq_mul_inv]
    · calc (Real.sqrt a₂)⁻¹ * b₂ * (Real.sqrt a₂)⁻¹
          = b₂ * (Real.sqrt a₂ * Real.sqrt a₂)⁻¹ := by rw [mul_inv]; ring
        _ = b₂ / a₂ := by rw [Real.mul_self_sqrt ha₂.le, div_eq_mul_inv]
  let hW_herm := isHermitian_whitenedTarget (Matrix.diagonal ![a₁, a₂])
    (Matrix.diagonal ![b₁, b₂]) hY
  have hroots : Multiset.map hW_herm.eigenvalues Finset.univ.val =
      (b₁ / a₁) ::ₘ {b₂ / a₂} := by
    have hr1 : (whitenedTarget (Matrix.diagonal ![a₁, a₂])
        (Matrix.diagonal ![b₁, b₂])).charpoly.roots =
        Multiset.map hW_herm.eigenvalues Finset.univ.val := by
      simpa [Function.comp_def] using hW_herm.roots_charpoly_eq_eigenvalues
    rw [← hr1, hW_eq, Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  have hsum := congrArg (fun m : Multiset ℝ ↦ (Multiset.map f m).sum) hroots
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hsum
  rw [← Finset.sum_eq_multiset_sum] at hsum
  rw [genEigenvalues_def]
  exact hsum

/-- Joint probability law `P_{MXY}(α)` of `(M, (X, Y))` in the 2D gain-sweep benchmark on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def gainSweepLaw (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian 0 (gainSweepJointCov α)).map fun x ↦
    ((EuclideanSpace.sumEquivProd x).1,
      EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2)

/-- Definitional unfolding of `gainSweepLaw`. -/
theorem gainSweepLaw_def (α : ℝ) :
    gainSweepLaw α =
      (multivariateGaussian 0 (gainSweepJointCov α)).map fun x ↦
        ((EuclideanSpace.sumEquivProd x).1,
          EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd x).2) := by
  rfl

/-- Target–source `(M, X)` marginal `P_{MX}(α)` of `gainSweepLaw α`. -/
def gainSweepMarginalX (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (gainSweepLaw α).map fun q ↦ (q.1, q.2.1)

/-- Definitional unfolding of `gainSweepMarginalX`. -/
theorem gainSweepMarginalX_def (α : ℝ) :
    gainSweepMarginalX α = (gainSweepLaw α).map fun q ↦ (q.1, q.2.1) := by
  rfl

/-- Target–source `(M, Y)` marginal `P_{MY}(α)` of `gainSweepLaw α`. -/
def gainSweepMarginalY (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (gainSweepLaw α).map fun q ↦ (q.1, q.2.2)

/-- Definitional unfolding of `gainSweepMarginalY`. -/
theorem gainSweepMarginalY_def (α : ℝ) :
    gainSweepMarginalY α = (gainSweepLaw α).map fun q ↦ (q.1, q.2.2) := by
  rfl

/-- Exact closed-form BROJA unique information `UI_X^{BROJA}(α)` in the 2D gain-sweep model:
`UI_X^{BROJA}(α) = (1/2) max(log_2 ((1 + α²) / 2), 0)`. -/
theorem gainSweep_uniqueInfoX_eq (α : ℝ) :
    brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) =
      (((2 : ℝ)⁻¹ * max (Real.logb 2 ((1 + α ^ 2) / 2)) 0 : ℝ) : EReal) := by
  obtain ⟨_, huix, _, _, _⟩ := gaussian_broja_full_pid 0 (posDef_gainSweepJointCov α)
  rw [gainSweepMarginalX_def, gainSweepMarginalY_def, gainSweepLaw_def, huix]
  congr 1
  congr 1
  have hX := gainSweepCondCovX α
  have hY := gainSweepCondCovY α
  have hsum : ∀ (Γ_X Γ_Y : Matrix (Fin 2) (Fin 2) ℝ) (hYh : Γ_Y.IsHermitian),
      Γ_X = Matrix.diagonal ![(1 + α ^ 2)⁻¹, (2 : ℝ)⁻¹] →
      Γ_Y = Matrix.diagonal ![(2 : ℝ)⁻¹, (3 : ℝ)⁻¹] →
      ∑ i : Fin 2, max (Real.logb 2 (genEigenvalues Γ_X Γ_Y hYh i)) 0 =
        max (Real.logb 2 ((1 + α ^ 2) / 2)) 0 := by
    rintro _ _ hYh rfl rfl
    rw [sum_genEigenvalues_diagonal_fin2 (by positivity : 0 < (1 + α ^ 2)⁻¹)
      (by norm_num : 0 < (2 : ℝ)⁻¹) hYh (fun x ↦ max (Real.logb 2 x) 0)]
    have hr1 : (2 : ℝ)⁻¹ / (1 + α ^ 2)⁻¹ = (1 + α ^ 2) / 2 := by
      have hpos : 1 + α ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
    have hr2 : (3 : ℝ)⁻¹ / (2 : ℝ)⁻¹ = 2 / 3 := by norm_num
    have hlog2 : max (Real.logb 2 (2 / 3)) 0 = 0 :=
      max_eq_right (Real.logb_neg one_lt_two (by norm_num) (by norm_num)).le
    rw [hr1, hr2, hlog2, add_zero]
  exact hsum _ _ _ hX hY

/-- Exact closed-form BROJA unique information `UI_Y^{BROJA}(α)` in the 2D gain-sweep model:
`UI_Y^{BROJA}(α) = (1/2) (max(log_2 (2 / (1 + α²)), 0) + log_2 (3 / 2))`. -/
theorem gainSweep_uniqueInfoY_eq (α : ℝ) :
    brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) =
      (((2 : ℝ)⁻¹ * (max (Real.logb 2 (2 / (1 + α ^ 2))) 0 + Real.logb 2 (3 / 2)) : ℝ) :
        EReal) := by
  obtain ⟨_, _, huiy, _, _⟩ := gaussian_broja_full_pid 0 (posDef_gainSweepJointCov α)
  rw [gainSweepMarginalX_def, gainSweepMarginalY_def, gainSweepLaw_def, huiy]
  congr 1
  congr 1
  have hX := gainSweepCondCovX α
  have hY := gainSweepCondCovY α
  have hsum : ∀ (Γ_X Γ_Y : Matrix (Fin 2) (Fin 2) ℝ) (hYh : Γ_Y.IsHermitian),
      Γ_X = Matrix.diagonal ![(1 + α ^ 2)⁻¹, (2 : ℝ)⁻¹] →
      Γ_Y = Matrix.diagonal ![(2 : ℝ)⁻¹, (3 : ℝ)⁻¹] →
      ∑ i : Fin 2, max (-Real.logb 2 (genEigenvalues Γ_X Γ_Y hYh i)) 0 =
        max (Real.logb 2 (2 / (1 + α ^ 2))) 0 + Real.logb 2 (3 / 2) := by
    rintro _ _ hYh rfl rfl
    rw [sum_genEigenvalues_diagonal_fin2 (by positivity : 0 < (1 + α ^ 2)⁻¹)
      (by norm_num : 0 < (2 : ℝ)⁻¹) hYh (fun x ↦ max (-Real.logb 2 x) 0)]
    have hr1 : (2 : ℝ)⁻¹ / (1 + α ^ 2)⁻¹ = (1 + α ^ 2) / 2 := by
      have hpos : 1 + α ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
    have hr2 : (3 : ℝ)⁻¹ / (2 : ℝ)⁻¹ = 2 / 3 := by norm_num
    have hneg1 : -Real.logb 2 ((1 + α ^ 2) / 2) = Real.logb 2 (2 / (1 + α ^ 2)) := by
      rw [← Real.logb_inv, inv_div]
    have hneg2 : -Real.logb 2 (2 / 3) = Real.logb 2 (3 / 2) := by
      rw [← Real.logb_inv]; norm_num
    have hpos2 : 0 ≤ Real.logb 2 (3 / 2) :=
      Real.logb_nonneg one_lt_two (by norm_num)
    rw [hr1, hr2, hneg1, hneg2, max_eq_left hpos2]
  exact hsum _ _ _ hX hY

/-- **Subcritical gain-sweep regime (`|α| < 1`, Appendix D.2)**:
`Y` is strictly more informative along both target directions, so `UI_X^{BROJA} = 0` while
`UI_Y^{BROJA} > 0`. -/
theorem gainSweep_regime_subcritical {α : ℝ} (hα : |α| < 1) :
    brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) = 0 ∧
      0 < brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) := by
  obtain ⟨hα1, hα2⟩ := abs_lt.mp hα
  have hsq : α ^ 2 < 1 := by nlinarith
  have hfrac : (1 + α ^ 2) / 2 < 1 := by linarith
  have hlog1 : Real.logb 2 ((1 + α ^ 2) / 2) ≤ 0 :=
    (Real.logb_neg one_lt_two (by positivity) hfrac).le
  refine ⟨?_, ?_⟩
  · rw [gainSweep_uniqueInfoX_eq α, max_eq_right hlog1, mul_zero, EReal.coe_zero]
  · rw [gainSweep_uniqueInfoY_eq α, EReal.coe_pos]
    have hlog32 : 0 < Real.logb 2 (3 / 2) :=
      Real.logb_pos one_lt_two (by norm_num)
    have hmax_nonneg : 0 ≤ max (Real.logb 2 (2 / (1 + α ^ 2))) 0 := le_max_right _ _
    positivity

/-- **Critical gain-sweep threshold (`|α| = 1`, Appendix D.2)**:
at `|α| = 1`, `X₁` and `Y₁` are equally informative along `M₁`, so `UI_X^{BROJA} = 0` and
`UI_Y^{BROJA} = (1/2) log_2 (3 / 2) > 0`. -/
theorem gainSweep_regime_critical {α : ℝ} (hα : |α| = 1) :
    brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) = 0 ∧
      brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) =
        (((2 : ℝ)⁻¹ * Real.logb 2 (3 / 2) : ℝ) : EReal) := by
  have hsq : α ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  have hf1 : (1 + α ^ 2) / 2 = 1 := by rw [hsq]; norm_num
  have hf2 : 2 / (1 + α ^ 2) = 1 := by rw [hsq]; norm_num
  refine ⟨?_, ?_⟩
  · rw [gainSweep_uniqueInfoX_eq α, hf1, Real.logb_one, max_self, mul_zero, EReal.coe_zero]
  · rw [gainSweep_uniqueInfoY_eq α, hf2, Real.logb_one, max_self, zero_add]

/-- **Supercritical gain-sweep regime (`1 < |α|`, Appendix D.2)**:
`X` is strictly more informative along `M₁` while `Y` remains strictly more informative along `M₂`,
yielding **simultaneously positive** unique informations `UI_X^{BROJA} > 0` and `UI_Y^{BROJA} > 0`
(demonstrating genuine multidimensional target behavior beyond `d_M = 1`). -/
theorem gainSweep_regime_supercritical {α : ℝ} (hα : 1 < |α|) :
    brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) =
        (((2 : ℝ)⁻¹ * Real.logb 2 ((1 + α ^ 2) / 2) : ℝ) : EReal) ∧
      brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) =
        (((2 : ℝ)⁻¹ * Real.logb 2 (3 / 2) : ℝ) : EReal) ∧
      0 < brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) ∧
      0 < brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) := by
  have hsq : 1 < α ^ 2 := by
    have h1 := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) hα
    rwa [mul_one, ← sq, sq_abs] at h1
  have hgt1 : 1 < (1 + α ^ 2) / 2 := by linarith
  have hlt1 : 2 / (1 + α ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlog_pos : 0 < Real.logb 2 ((1 + α ^ 2) / 2) := Real.logb_pos one_lt_two hgt1
  have hlog_neg : Real.logb 2 (2 / (1 + α ^ 2)) ≤ 0 :=
    (Real.logb_neg one_lt_two (by positivity) hlt1).le
  have hlog32 : 0 < Real.logb 2 (3 / 2) := Real.logb_pos one_lt_two (by norm_num)
  have huix : brojaUniqueInfoX (gainSweepMarginalX α) (gainSweepMarginalY α) =
      (((2 : ℝ)⁻¹ * Real.logb 2 ((1 + α ^ 2) / 2) : ℝ) : EReal) := by
    rw [gainSweep_uniqueInfoX_eq α, max_eq_left hlog_pos.le]
  have huiy : brojaUniqueInfoY (gainSweepMarginalX α) (gainSweepMarginalY α) =
      (((2 : ℝ)⁻¹ * Real.logb 2 (3 / 2) : ℝ) : EReal) := by
    rw [gainSweep_uniqueInfoY_eq α, max_eq_right hlog_neg, zero_add]
  refine ⟨huix, huiy, ?_, ?_⟩
  · rw [huix, EReal.coe_pos]; positivity
  · rw [huiy, EReal.coe_pos]; positivity

/-! ### 2. Optimal Source Cross-Covariance and Whitened Initialization (Appendix D.3) -/

/-- Optimal compatible source cross-covariance
`Σ_{XY}^\star := Σ_{XM} (S_M - Γ^\star)^† Σ_{MY}` from Equation `eq:sigma-xy-star`
(Appendix D.3 `sec:optimal-covariance-initialization`). -/
def optSourceCrossCov {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) : Matrix ιX ιY ℝ :=
  S_MX.submatrix Sum.inr Sum.inl *
    (S_MX.submatrix Sum.inl Sum.inl -
      optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
        hS_MY.gaussianCondCov.isHermitian).covariancePseudoInverse *
    S_MY.submatrix Sum.inl Sum.inr

/-- Definitional unfolding of `optSourceCrossCov`. -/
theorem optSourceCrossCov_def {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) :
    optSourceCrossCov S_MX S_MY hS_MY =
      S_MX.submatrix Sum.inr Sum.inl *
        (S_MX.submatrix Sum.inl Sum.inl -
          optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian).covariancePseudoInverse *
        S_MY.submatrix Sum.inl Sum.inr := by
  rfl

/-- Optimal whitened source-noise cross-covariance initialization
`S^\star := N_X^{-1/2} (Σ_{XY}^\star - Σ_{XM} S_M⁻¹ Σ_{MY}) N_Y^{-1/2}` from Equation
`eq:optimal-whitened-initialization` (Appendix D.3 `sec:optimal-covariance-initialization`),
where `N_X = channelNoiseCov S_MX` and `N_Y = channelNoiseCov S_MY`. -/
def optWhitenedInit {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) : Matrix ιX ιY ℝ :=
  invSqrt (channelNoiseCov S_MX) *
    (optSourceCrossCov S_MX S_MY hS_MY -
      S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
        S_MY.submatrix Sum.inl Sum.inr) *
    invSqrt (channelNoiseCov S_MY)

/-- Definitional unfolding of `optWhitenedInit`. -/
theorem optWhitenedInit_def {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) :
    optWhitenedInit S_MX S_MY hS_MY =
      invSqrt (channelNoiseCov S_MX) *
        (optSourceCrossCov S_MX S_MY hS_MY -
          S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
            S_MY.submatrix Sum.inl Sum.inr) *
        invSqrt (channelNoiseCov S_MY) := by
  rfl

/-- Assembled `3 × 3` block joint covariance matrix `Σ^\star` of `(M, (X, Y))` obtained by
setting the `(X, Y)` cross-covariance block to `optSourceCrossCov S_MX S_MY hS_MY` while keeping
the target–source marginals `(S_MX, S_MY)` fixed (`Main_Paper.tex:1646-1649`). -/
def optJointCov {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) : Matrix (ιM ⊕ (ιX ⊕ ιY)) (ιM ⊕ (ιX ⊕ ιY)) ℝ :=
  Matrix.fromBlocks (S_MX.submatrix Sum.inl Sum.inl)
    (Matrix.fromCols (S_MX.submatrix Sum.inl Sum.inr) (S_MY.submatrix Sum.inl Sum.inr))
    (Matrix.fromRows (S_MX.submatrix Sum.inr Sum.inl) (S_MY.submatrix Sum.inr Sum.inl))
    (Matrix.fromBlocks (S_MX.submatrix Sum.inr Sum.inr) (optSourceCrossCov S_MX S_MY hS_MY)
      (optSourceCrossCov S_MX S_MY hS_MY)ᵀ (S_MY.submatrix Sum.inr Sum.inr))

/-- Definitional unfolding of `optJointCov`. -/
theorem optJointCov_def {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) :
    optJointCov S_MX S_MY hS_MY =
      Matrix.fromBlocks (S_MX.submatrix Sum.inl Sum.inl)
        (Matrix.fromCols (S_MX.submatrix Sum.inl Sum.inr) (S_MY.submatrix Sum.inl Sum.inr))
        (Matrix.fromRows (S_MX.submatrix Sum.inr Sum.inl) (S_MY.submatrix Sum.inr Sum.inl))
        (Matrix.fromBlocks (S_MX.submatrix Sum.inr Sum.inr) (optSourceCrossCov S_MX S_MY hS_MY)
          (optSourceCrossCov S_MX S_MY hS_MY)ᵀ (S_MY.submatrix Sum.inr Sum.inr)) := by
  rfl

/-- `optJointCov` preserves the `(M, X)` target–source covariance marginal `S_MX`
(`Main_Paper.tex:1646`). -/
theorem optJointCov_submatrix_inl {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef) :
    (optJointCov S_MX S_MY hS_MY).submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl) = S_MX := by
  ext (i | i) (j | j) <;> rfl

/-- `optJointCov` preserves the `(M, Y)` target–source covariance marginal `S_MY` under the
target-compatibility assumption `hS_M_eq` (`Main_Paper.tex:1646`). -/
theorem optJointCov_submatrix_inr {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    (S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ)
    (S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ)
    (hS_MY : S_MY.PosDef)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    (optJointCov S_MX S_MY hS_MY).submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr) = S_MY := by
  ext (i | i) (j | j)
  · simpa [optJointCov_def] using congrFun (congrFun hS_M_eq i) j
  · rfl
  · rfl
  · rfl

private lemma fromBlocks_diagonal_psd {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · change (Matrix.fromBlocks A 0 0 B).IsHermitian
    rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, Matrix.conjTranspose_zero, rfl, hB.isHermitian⟩
  · have hsplit : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
          star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hsplit]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma fromBlocks_optC_psd_aux {ιM ιA : Type*}
    [Finite ιM] [Fintype ιA] [DecidableEq ιA]
    {S_MA : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ} (hS_MA : S_MA.PosDef)
    {C_star : Matrix ιM ιM ℝ} (hC_herm : C_star.IsHermitian)
    (hC_ge : S_MA.submatrix Sum.inl Sum.inl - S_MA.gaussianCondCov ≤ C_star) :
    (Matrix.fromBlocks C_star (S_MA.submatrix Sum.inl Sum.inr)
      (S_MA.submatrix Sum.inr Sum.inl) (S_MA.submatrix Sum.inr Sum.inr)).PosSemidef := by
  classical
  let := Fintype.ofFinite ιM
  let S₁₂ := S_MA.submatrix Sum.inl Sum.inr
  let S₂₁ := S_MA.submatrix Sum.inr Sum.inl
  let S₂₂ := S_MA.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS_MA.submatrix Sum.inr_injective
  have hS₂₁ : S₂₁ = S₁₂ᴴ := by
    ext i j; exact (hS_MA.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  cases hS₂₂.isUnit.nonempty_invertible
  have hschur : (C_star - S₁₂ * S₂₂⁻¹ * S₁₂ᴴ).PosSemidef := by
    have hsub : S_MA.submatrix Sum.inl Sum.inl - S₁₂ * S₂₂⁻¹ * S₂₁ = S_MA.gaussianCondCov := by
      rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
    rw [← hS₂₁]
    have hdiff : C_star - S₁₂ * S₂₂⁻¹ * S₂₁ =
        C_star - (S_MA.submatrix Sum.inl Sum.inl - S_MA.gaussianCondCov) := by
      rw [← hsub]; abel
    rw [hdiff]
    exact posSemidef_sub_of_le hC_ge
  have hblk := (Matrix.PosDef.fromBlocks₂₂ C_star S₁₂ hS₂₂).mpr hschur
  have hblk' : (Matrix.fromBlocks C_star S₁₂ S₁₂ᴴ S₂₂).PosSemidef := by
    have hHerm : (Matrix.fromBlocks C_star S₁₂ S₁₂ᴴ S₂₂).IsHermitian :=
      Matrix.isHermitian_fromBlocks_iff.mpr
        ⟨hC_herm, rfl, Matrix.conjTranspose_conjTranspose S₁₂, hS₂₂.isHermitian⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hblk ⊢
    exact ⟨hHerm, fun x ↦ hblk.2 x⟩
  simpa only [← hS₂₁] using hblk'

private lemma optJointCov_decomp {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    let S_M := S_MX.submatrix Sum.inl Sum.inl
    let Γ_star := optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
      hS_MY.gaussianCondCov.isHermitian
    let C_star := S_M - Γ_star
    let C_pinv := C_star.covariancePseudoInverse
    let K_X := S_MX.submatrix Sum.inr Sum.inl * C_pinv
    let K_Y := S_MY.submatrix Sum.inr Sum.inl * C_pinv
    let B : Matrix (ιM ⊕ (ιX ⊕ ιY)) ιM ℝ :=
      Matrix.fromRows 1 (Matrix.fromRows K_X K_Y)
    let A_X := S_MX.submatrix Sum.inr Sum.inr - K_X * S_MX.submatrix Sum.inl Sum.inr
    let A_Y := S_MY.submatrix Sum.inr Sum.inr - K_Y * S_MY.submatrix Sum.inl Sum.inr
    C_star.PosSemidef ∧
      A_X.PosSemidef ∧
      A_Y.PosSemidef ∧
      K_X * C_star = S_MX.submatrix Sum.inr Sum.inl ∧
      K_Y * C_star = S_MY.submatrix Sum.inr Sum.inl ∧
      optJointCov S_MX S_MY hS_MY =
        B * C_star * Bᵀ +
          Matrix.fromBlocks Γ_star 0 0 (Matrix.fromBlocks A_X 0 0 A_Y) := by
  intro S_M Γ_star C_star C_pinv K_X K_Y B A_X A_Y
  have hΓ_X : S_MX.gaussianCondCov.PosDef := hS_MX.gaussianCondCov
  have hΓ_Y : S_MY.gaussianCondCov.PosDef := hS_MY.gaussianCondCov
  have hΓ_X_le : Γ_star ≤ S_MX.gaussianCondCov :=
    optPostCov_le_left hΓ_X hΓ_Y.isHermitian
  have hΓ_Y_le : Γ_star ≤ S_MY.gaussianCondCov :=
    optPostCov_le_right hΓ_X hΓ_Y.isHermitian
  have hSM_X_le : Γ_star ≤ S_M :=
    hΓ_X_le.trans
      (gaussianCondCov_le_submatrix hS_MX.isHermitian (hS_MX.submatrix Sum.inr_injective))
  have hC_psd : C_star.PosSemidef := posSemidef_sub_of_le hSM_X_le
  have hC_ge_X : S_M - S_MX.gaussianCondCov ≤ C_star := by
    rw [Matrix.le_iff]
    have hsub : C_star - (S_M - S_MX.gaussianCondCov) = S_MX.gaussianCondCov - Γ_star := by
      dsimp only [C_star]; abel
    rw [hsub]
    exact posSemidef_sub_of_le hΓ_X_le
  have hC_ge_Y : S_MY.submatrix Sum.inl Sum.inl - S_MY.gaussianCondCov ≤ C_star := by
    rw [Matrix.le_iff, ← hS_M_eq]
    have hsub : C_star - (S_M - S_MY.gaussianCondCov) = S_MY.gaussianCondCov - Γ_star := by
      dsimp only [C_star]; abel
    rw [hsub]
    exact posSemidef_sub_of_le hΓ_Y_le
  have hblk_X := fromBlocks_optC_psd_aux hS_MX hC_psd.isHermitian hC_ge_X
  have hblk_Y := fromBlocks_optC_psd_aux hS_MY hC_psd.isHermitian hC_ge_Y
  have h21_X : S_MX.submatrix Sum.inr Sum.inl = (S_MX.submatrix Sum.inl Sum.inr)ᴴ := by
    ext i j; exact (hS_MX.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have h21_Y : S_MY.submatrix Sum.inr Sum.inl = (S_MY.submatrix Sum.inl Sum.inr)ᴴ := by
    ext i j; exact (hS_MY.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have h12T_X : (S_MX.submatrix Sum.inl Sum.inr)ᵀ = S_MX.submatrix Sum.inr Sum.inl := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h21_X.symm
  have h12T_Y : (S_MY.submatrix Sum.inl Sum.inr)ᵀ = S_MY.submatrix Sum.inr Sum.inl := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h21_Y.symm
  have h21T_X : (S_MX.submatrix Sum.inr Sum.inl)ᵀ = S_MX.submatrix Sum.inl Sum.inr := by
    rw [← h12T_X, Matrix.transpose_transpose]
  have h21T_Y : (S_MY.submatrix Sum.inr Sum.inl)ᵀ = S_MY.submatrix Sum.inl Sum.inr := by
    rw [← h12T_Y, Matrix.transpose_transpose]
  have hC_T : C_starᵀ = C_star := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC_psd.isHermitian.eq
  have hCpinv_T : C_pinvᵀ = C_pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_covariancePseudoInverse C_star).isHermitian.eq
  have hAX_psd : A_X.PosSemidef := by
    have hblk_X' : (Matrix.fromBlocks C_star (S_MX.submatrix Sum.inl Sum.inr)
        (S_MX.submatrix Sum.inl Sum.inr)ᴴ (S_MX.submatrix Sum.inr Sum.inr)).PosSemidef := by
      simpa only [← h21_X] using hblk_X
    have h := hblk_X'.schur_complement₁₁_covariancePseudoInverse
    simpa only [A_X, K_X, ← h21_X, Matrix.mul_assoc] using h
  have hAY_psd : A_Y.PosSemidef := by
    have hblk_Y' : (Matrix.fromBlocks C_star (S_MY.submatrix Sum.inl Sum.inr)
        (S_MY.submatrix Sum.inl Sum.inr)ᴴ (S_MY.submatrix Sum.inr Sum.inr)).PosSemidef := by
      simpa only [← h21_Y] using hblk_Y
    have h := hblk_Y'.schur_complement₁₁_covariancePseudoInverse
    simpa only [A_Y, K_Y, ← h21_Y, Matrix.mul_assoc] using h
  have hKX_C : K_X * C_star = S_MX.submatrix Sum.inr Sum.inl := by
    have hswap := (hblk_X.submatrix Sum.swap).toBlocks₁₂_mul_covariancePseudoInverse_mul
    have h12 :
        ((Matrix.fromBlocks C_star (S_MX.submatrix Sum.inl Sum.inr)
          (S_MX.submatrix Sum.inr Sum.inl) (S_MX.submatrix Sum.inr Sum.inr)).submatrix
            Sum.swap Sum.swap).toBlocks₁₂ = S_MX.submatrix Sum.inr Sum.inl := by
      ext i j; rfl
    have h22 :
        ((Matrix.fromBlocks C_star (S_MX.submatrix Sum.inl Sum.inr)
          (S_MX.submatrix Sum.inr Sum.inl) (S_MX.submatrix Sum.inr Sum.inr)).submatrix
            Sum.swap Sum.swap).toBlocks₂₂ = C_star := by
      ext i j; rfl
    simpa only [h12, h22] using hswap
  have hKY_C : K_Y * C_star = S_MY.submatrix Sum.inr Sum.inl := by
    have hswap := (hblk_Y.submatrix Sum.swap).toBlocks₁₂_mul_covariancePseudoInverse_mul
    have h12 :
        ((Matrix.fromBlocks C_star (S_MY.submatrix Sum.inl Sum.inr)
          (S_MY.submatrix Sum.inr Sum.inl) (S_MY.submatrix Sum.inr Sum.inr)).submatrix
            Sum.swap Sum.swap).toBlocks₁₂ = S_MY.submatrix Sum.inr Sum.inl := by
      ext i j; rfl
    have h22 :
        ((Matrix.fromBlocks C_star (S_MY.submatrix Sum.inl Sum.inr)
          (S_MY.submatrix Sum.inr Sum.inl) (S_MY.submatrix Sum.inr Sum.inr)).submatrix
            Sum.swap Sum.swap).toBlocks₂₂ = C_star := by
      ext i j; rfl
    simpa only [h12, h22] using hswap
  refine ⟨hC_psd, hAX_psd, hAY_psd, hKX_C, hKY_C, ?_⟩
  have hKXT : K_Xᵀ = C_pinv * S_MX.submatrix Sum.inl Sum.inr := by
    simp only [K_X, Matrix.transpose_mul, hCpinv_T, h21T_X]
  have hKYT : K_Yᵀ = C_pinv * S_MY.submatrix Sum.inl Sum.inr := by
    simp only [K_Y, Matrix.transpose_mul, hCpinv_T, h21T_Y]
  have hBT : Bᵀ = Matrix.fromCols (1 : Matrix ιM ιM ℝ) (Matrix.fromCols K_Xᵀ K_Yᵀ) := by
    ext k (i | (j | j)) <;> simp [B, Matrix.one_apply, eq_comm]
  have hKXC_KXT : K_X * C_star * K_Xᵀ = K_X * S_MX.submatrix Sum.inl Sum.inr := by
    rw [Matrix.mul_assoc, hKXT, ← Matrix.mul_assoc, hKX_C, Matrix.mul_assoc]
  have hKYC_KYT : K_Y * C_star * K_Yᵀ = K_Y * S_MY.submatrix Sum.inl Sum.inr := by
    rw [Matrix.mul_assoc, hKYT, ← Matrix.mul_assoc, hKY_C, Matrix.mul_assoc]
  have hKXC_KYT : K_X * C_star * K_Yᵀ = optSourceCrossCov S_MX S_MY hS_MY := by
    rw [hKX_C, hKYT, optSourceCrossCov_def, Matrix.mul_assoc]
  have hKYC_KXT : K_Y * C_star * K_Xᵀ = (optSourceCrossCov S_MX S_MY hS_MY)ᵀ := by
    rw [hKY_C, hKXT, optSourceCrossCov_def, Matrix.transpose_mul, Matrix.transpose_mul,
      show (S_MX.submatrix Sum.inl Sum.inl -
        optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
          hS_MY.gaussianCondCov.isHermitian).covariancePseudoInverseᵀ = C_pinv from hCpinv_T,
      h21T_X, h12T_Y]
  have hC_KXT : C_star * K_Xᵀ = S_MX.submatrix Sum.inl Sum.inr := by
    have h := congrArg Matrix.transpose hKX_C
    rw [Matrix.transpose_mul, hC_T, h21T_X] at h
    exact h
  have hC_KYT : C_star * K_Yᵀ = S_MY.submatrix Sum.inl Sum.inr := by
    have h := congrArg Matrix.transpose hKY_C
    rw [Matrix.transpose_mul, hC_T, h21T_Y] at h
    exact h
  rw [hBT]
  simp only [B, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.mul_one, Matrix.one_mul]
  ext (i | (i | i)) (j | (j | j))
  · simp [C_star, optJointCov_def]; rfl
  · simpa [Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl, optJointCov_def] using
      (congrFun (congrFun hC_KXT i) j).symm
  · simpa [Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inr, optJointCov_def] using
      (congrFun (congrFun hC_KYT i) j).symm
  · simpa [Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, optJointCov_def] using
      (congrFun (congrFun hKX_C i) j).symm
  · have hsum : (K_X * C_star * K_Xᵀ) i j + A_X i j =
        S_MX.submatrix Sum.inr Sum.inr i j := by
      rw [hKXC_KXT]; simp [A_X]
    simpa [optJointCov_def, Matrix.mul_assoc] using hsum.symm
  · simpa [optJointCov_def, Matrix.mul_assoc] using (congrFun (congrFun hKXC_KYT i) j).symm
  · simpa [Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, optJointCov_def] using
      (congrFun (congrFun hKY_C i) j).symm
  · simpa [optJointCov_def, Matrix.mul_assoc] using (congrFun (congrFun hKYC_KXT i) j).symm
  · have hsum : (K_Y * C_star * K_Yᵀ) i j + A_Y i j =
        S_MY.submatrix Sum.inr Sum.inr i j := by
      rw [hKYC_KYT]; simp [A_Y]
    simpa [optJointCov_def, Matrix.mul_assoc] using hsum.symm

/-- **Appendix D.3 positive semidefiniteness (`Main_Paper.tex:1646-1649`)**:
under Assumption 1 (`hS_MX`, `hS_MY`, `hS_M_eq`), replacing only the `(X, Y)` and `(Y, X)`
cross-covariance blocks by `optSourceCrossCov` yields a valid positive-semidefinite joint
covariance matrix `Σ^\star` (`optJointCov`), even when `C^\star = S_M - Γ^\star` or the
source block `Σ_{(X,Y)}^\star` is singular. -/
theorem posSemidef_optJointCov {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    (optJointCov S_MX S_MY hS_MY).PosSemidef := by
  obtain ⟨hC_psd, hAX_psd, hAY_psd, _, _, hdecomp⟩ :=
    optJointCov_decomp hS_MX hS_MY hS_M_eq
  rw [hdecomp]
  have hΓ_star : (optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
      hS_MY.gaussianCondCov.isHermitian).PosDef :=
    posDef_optPostCov hS_MX.gaussianCondCov hS_MY.gaussianCondCov
  have hB := hC_psd.mul_mul_conjTranspose_same (Matrix.fromRows (1 : Matrix ιM ιM ℝ)
    (Matrix.fromRows (S_MX.submatrix Sum.inr Sum.inl *
        (S_MX.submatrix Sum.inl Sum.inl -
          optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian).covariancePseudoInverse)
      (S_MY.submatrix Sum.inr Sum.inl *
        (S_MX.submatrix Sum.inl Sum.inl -
          optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
            hS_MY.gaussianCondCov.isHermitian).covariancePseudoInverse)))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  have hdiagXY := fromBlocks_diagonal_psd hAX_psd hAY_psd
  have hdiag := fromBlocks_diagonal_psd hΓ_star.posSemidef hdiagXY
  exact hB.add hdiag

/-- **Appendix D.3 optimality (`Main_Paper.tex:1646-1649`)**:
under Assumption 1 (`hS_MX`, `hS_MY`, `hS_M_eq`), the assembled joint covariance matrix `Σ^\star`
(`optJointCov`) has generalized conditional covariance `Σ_{M \mid X, Y}^\star = Γ^\star`
(`(optJointCov S_MX S_MY hS_MY).gaussianCondCov = optPostCov ...`). -/
theorem gaussianCondCov_optJointCov {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    (optJointCov S_MX S_MY hS_MY).gaussianCondCov =
      optPostCov S_MX.gaussianCondCov S_MY.gaussianCondCov
        hS_MY.gaussianCondCov.isHermitian := by
  let S_star := optJointCov S_MX S_MY hS_MY
  let S_M := S_MX.submatrix Sum.inl Sum.inl
  let Γ_X := S_MX.gaussianCondCov
  let Γ_Y := S_MY.gaussianCondCov
  let Γ_star := optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
  let C_star := S_M - Γ_star
  let C_pinv := C_star.covariancePseudoInverse
  let K_X := S_MX.submatrix Sum.inr Sum.inl * C_pinv
  let K_Y := S_MY.submatrix Sum.inr Sum.inl * C_pinv
  let B : Matrix (ιM ⊕ (ιX ⊕ ιY)) ιM ℝ := Matrix.fromRows 1 (Matrix.fromRows K_X K_Y)
  let A_X := S_MX.submatrix Sum.inr Sum.inr - K_X * S_MX.submatrix Sum.inl Sum.inr
  let A_Y := S_MY.submatrix Sum.inr Sum.inr - K_Y * S_MY.submatrix Sum.inl Sum.inr
  obtain ⟨hC_psd, hAX_psd, hAY_psd, hKX_C, hKY_C, hdecomp⟩ :=
    optJointCov_decomp hS_MX hS_MY hS_M_eq
  have hS_star_psd : S_star.PosSemidef := posSemidef_optJointCov hS_MX hS_MY hS_M_eq
  have hS_star_cond_psd : S_star.gaussianCondCov.PosSemidef := hS_star_psd.gaussianCondCov
  have hΓ_star_herm : Γ_star.IsHermitian :=
    isHermitian_optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
  have hdiff_psd : (S_star - Matrix.fromBlocks Γ_star 0 0 0).PosSemidef := by
    have h1 : S_star - Matrix.fromBlocks Γ_star 0 0 0 =
        B * C_star * Bᵀ + Matrix.fromBlocks (0 : Matrix ιM ιM ℝ) 0 0
          (Matrix.fromBlocks A_X 0 0 A_Y) := by
      change optJointCov S_MX S_MY hS_MY - Matrix.fromBlocks Γ_star 0 0 0 = _
      rw [hdecomp]
      have hsub : Matrix.fromBlocks Γ_star (0 : Matrix ιM (ιX ⊕ ιY) ℝ) 0
          (Matrix.fromBlocks A_X 0 0 A_Y) - Matrix.fromBlocks Γ_star 0 0 0 =
          Matrix.fromBlocks (0 : Matrix ιM ιM ℝ) 0 0 (Matrix.fromBlocks A_X 0 0 A_Y) := by
        ext (i | i) (j | j) <;> simp
      rw [add_sub_assoc, hsub]
    rw [h1]
    have hB : (B * C_star * Bᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hC_psd.mul_mul_conjTranspose_same _
    have hdiagXY : (Matrix.fromBlocks A_X 0 0 A_Y).PosSemidef :=
      fromBlocks_diagonal_psd hAX_psd hAY_psd
    exact hB.add (fromBlocks_diagonal_psd Matrix.PosSemidef.zero hdiagXY)
  let K_star : Matrix ιM (ιX ⊕ ιY) ℝ :=
    S_star.submatrix Sum.inl Sum.inr * (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  have hcancel : K_star * S_star.submatrix Sum.inr Sum.inr = S_star.submatrix Sum.inl Sum.inr := by
    simpa only [K_star, Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
      hS_star_psd.toBlocks₁₂_mul_covariancePseudoInverse_mul
  have h12T : (S_star.submatrix Sum.inl Sum.inr)ᵀ = S_star.submatrix Sum.inr Sum.inl := by
    ext i j; exact hS_star_psd.isHermitian.apply (Sum.inr i) (Sum.inl j)
  have h22_psd : (S_star.submatrix Sum.inr Sum.inr).PosSemidef :=
    hS_star_psd.submatrix Sum.inr
  have hquad_K (u : ιM → ℝ) :
      u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) =
        Sum.elim u (-(K_starᵀ *ᵥ u)) ⬝ᵥ (S_star *ᵥ Sum.elim u (-(K_starᵀ *ᵥ u))) := by
    let v := Sum.elim u (-(K_starᵀ *ᵥ u))
    have hblocks : S_star = Matrix.fromBlocks (S_star.submatrix Sum.inl Sum.inl)
        (S_star.submatrix Sum.inl Sum.inr) (S_star.submatrix Sum.inr Sum.inl)
        (S_star.submatrix Sum.inr Sum.inr) := by
      ext (i | i) (j | j) <;> rfl
    have hv_rhs : v ⬝ᵥ (S_star *ᵥ v) =
        u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inl *ᵥ u) -
          2 * (u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u))) +
          (K_starᵀ *ᵥ u) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
      conv_lhs => rw [hblocks]
      simp only [v, Matrix.fromBlocks_mulVec]
      rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
      have hcross : (-(K_starᵀ *ᵥ u)) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inl *ᵥ u) =
          -(u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u))) := by
        rw [neg_dotProduct, ← h12T, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
      have hneg1 : u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ -(K_starᵀ *ᵥ u)) =
          -(u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u))) := by
        rw [Matrix.mulVec_neg, dotProduct_neg]
      have hneg2 : (-(K_starᵀ *ᵥ u)) ⬝ᵥ
            (S_star.submatrix Sum.inr Sum.inr *ᵥ -(K_starᵀ *ᵥ u)) =
          (K_starᵀ *ᵥ u) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
        rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      have hcompL : (Sum.elim u (-(K_starᵀ *ᵥ u))) ∘ Sum.inl = u := rfl
      have hcompR : (Sum.elim u (-(K_starᵀ *ᵥ u))) ∘ Sum.inr = -(K_starᵀ *ᵥ u) := rfl
      rw [hcompL, hcompR, hcross, hneg1, hneg2]
      ring
    have hK_mid : (K_starᵀ *ᵥ u) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) =
        u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
      calc (K_starᵀ *ᵥ u) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u))
          = (u ᵥ* K_star) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
            rw [Matrix.mulVec_transpose]
        _ = (u ᵥ* K_star ᵥ* S_star.submatrix Sum.inr Sum.inr) ⬝ᵥ (K_starᵀ *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec]
        _ = (u ᵥ* (K_star * S_star.submatrix Sum.inr Sum.inr)) ⬝ᵥ (K_starᵀ *ᵥ u) := by
            rw [Matrix.vecMul_vecMul]
        _ = u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
            rw [hcancel, ← Matrix.dotProduct_mulVec]
    have hcond_eq : u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) =
        u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inl *ᵥ u) -
          u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
      rw [Matrix.gaussianCondCov_def, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      have hTpinv : (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverseᵀ =
          (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_covariancePseudoInverse _).isHermitian.eq
      have hKT : K_starᵀ = (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          S_star.submatrix Sum.inr Sum.inl := by
        simp only [K_star, Matrix.transpose_mul, hTpinv, h12T]
      have hvec : (S_star.submatrix Sum.inl Sum.inr *
            (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
            S_star.submatrix Sum.inr Sum.inl) *ᵥ u =
          S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u) := by
        rw [hKT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hvec]
    linarith
  have hquad_ge (u : ιM → ℝ) :
      u ⬝ᵥ (Γ_star *ᵥ u) ≤ u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) := by
    rw [hquad_K]
    let v := Sum.elim u (-(K_starᵀ *ᵥ u))
    have hnonneg := hdiff_psd.dotProduct_mulVec_nonneg v
    have hfrom : v ⬝ᵥ ((Matrix.fromBlocks Γ_star 0 0 0) *ᵥ v) = u ⬝ᵥ (Γ_star *ᵥ u) := by
      simp [v, Matrix.fromBlocks_mulVec]
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, hfrom] at hnonneg
    exact hnonneg
  have hquad_le (u : ιM → ℝ) :
      u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) ≤ u ⬝ᵥ (Γ_star *ᵥ u) := by
    have hany (w : ιX ⊕ ιY → ℝ) :
        u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) ≤
          Sum.elim u (-w) ⬝ᵥ (S_star *ᵥ Sum.elim u (-w)) := by
      let v := Sum.elim u (-w)
      have hblocks : S_star = Matrix.fromBlocks (S_star.submatrix Sum.inl Sum.inl)
          (S_star.submatrix Sum.inl Sum.inr) (S_star.submatrix Sum.inr Sum.inl)
          (S_star.submatrix Sum.inr Sum.inr) := by
        ext (i | i) (j | j) <;> rfl
      have hdiff_w := h22_psd.dotProduct_mulVec_nonneg (w - K_starᵀ *ᵥ u)
      have hv_exp : v ⬝ᵥ (S_star *ᵥ v) =
          u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inl *ᵥ u) -
            2 * (u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ w)) +
            w ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ w) := by
        conv_lhs => rw [hblocks]
        simp only [v, Matrix.fromBlocks_mulVec]
        rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
        have hcross : (-w) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inl *ᵥ u) =
            -(u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ w)) := by
          rw [neg_dotProduct, ← h12T, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
        have hneg1 : u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ -w) =
            -(u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ w)) := by
          rw [Matrix.mulVec_neg, dotProduct_neg]
        have hneg2 : (-w) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ -w) =
            w ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ w) := by
          rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
        have hcompL : (Sum.elim u (-w)) ∘ Sum.inl = u := rfl
        have hcompR : (Sum.elim u (-w)) ∘ Sum.inr = -w := rfl
        rw [hcompL, hcompR, hcross, hneg1, hneg2]
        ring
      have hsymm_22 (x y : ιX ⊕ ιY → ℝ) :
          x ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ y) =
            y ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ x) := by
        have hT22 : (S_star.submatrix Sum.inr Sum.inr)ᵀ = S_star.submatrix Sum.inr Sum.inr := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h22_psd.isHermitian.eq
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT22, dotProduct_comm]
      have hK_cross (z : ιX ⊕ ιY → ℝ) :
          u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ z) =
            z ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
        calc u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ z)
            = u ⬝ᵥ ((K_star * S_star.submatrix Sum.inr Sum.inr) *ᵥ z) := by rw [hcancel]
          _ = u ᵥ* K_star ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ z) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = (K_starᵀ *ᵥ u) ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ z) := by
              rw [Matrix.mulVec_transpose]
          _ = z ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := hsymm_22 _ _
      have hdiff_id : (w - K_starᵀ *ᵥ u) ⬝ᵥ
            (S_star.submatrix Sum.inr Sum.inr *ᵥ (w - K_starᵀ *ᵥ u)) =
          w ⬝ᵥ (S_star.submatrix Sum.inr Sum.inr *ᵥ w) -
            2 * (u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ w)) +
            u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        rw [hsymm_22 (K_starᵀ *ᵥ u) w, ← hK_cross w, ← hK_cross (K_starᵀ *ᵥ u)]
        ring
      have hcond_eq : u ⬝ᵥ (S_star.gaussianCondCov *ᵥ u) =
          u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inl *ᵥ u) -
            u ⬝ᵥ (S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u)) := by
        rw [Matrix.gaussianCondCov_def, Matrix.sub_mulVec, dotProduct_sub]
        congr 1
        have hTpinv : (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverseᵀ =
            (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact (Matrix.posSemidef_covariancePseudoInverse _).isHermitian.eq
        have hKT : K_starᵀ = (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
            S_star.submatrix Sum.inr Sum.inl := by
          simp only [K_star, Matrix.transpose_mul, hTpinv, h12T]
        have hvec : (S_star.submatrix Sum.inl Sum.inr *
              (S_star.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
              S_star.submatrix Sum.inr Sum.inl) *ᵥ u =
            S_star.submatrix Sum.inl Sum.inr *ᵥ (K_starᵀ *ᵥ u) := by
          rw [hKT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hvec]
      have hnonneg' : 0 ≤ (w - K_starᵀ *ᵥ u) ⬝ᵥ
          (S_star.submatrix Sum.inr Sum.inr *ᵥ (w - K_starᵀ *ᵥ u)) := by
        simpa [star_trivial] using hdiff_w
      linarith
    let T := simDiagTransform Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
    have hT : IsUnit T :=
      isUnit_simDiagTransform hS_MX.gaussianCondCov hS_MY.gaussianCondCov.isHermitian
    let lam := genEigenvalues Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
    let c := (T⁻¹)ᵀ *ᵥ u
    let c_X : ιM → ℝ := fun i ↦ if 1 ≤ lam i then c i else 0
    let c_Y : ιM → ℝ := fun i ↦ if 1 ≤ lam i then 0 else c i
    let u_X : ιM → ℝ := Tᵀ *ᵥ c_X
    let u_Y : ιM → ℝ := Tᵀ *ᵥ c_Y
    have hu_split : u = u_X + u_Y := by
      have hc : c_X + c_Y = c := by
        ext i; simp only [Pi.add_apply, c_X, c_Y]; split_ifs <;> ring
      have hTT : Tᵀ * (T⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT), Matrix.transpose_one]
      calc u = (1 : Matrix ιM ιM ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = Tᵀ *ᵥ ((T⁻¹)ᵀ *ᵥ u) := by rw [← hTT, Matrix.mulVec_mulVec]
        _ = Tᵀ *ᵥ (c_X + c_Y) := by rw [hc]
        _ = u_X + u_Y := Matrix.mulVec_add Tᵀ c_X c_Y
    have hinvL : T⁻¹ * T = 1 :=
      Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
    have hinvR : T * T⁻¹ = 1 :=
      Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
    have hTT_inv : (T⁻¹)ᵀ * Tᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinvR, Matrix.transpose_one]
    have hTT_rinv : Tᵀ * (T⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinvL, Matrix.transpose_one]
    have hΓ_X_eq : Γ_X = T⁻¹ * (T⁻¹)ᵀ := by
      have hleft :=
        simDiagTransform_mul_left hS_MX.gaussianCondCov hS_MY.gaussianCondCov.isHermitian
      calc Γ_X = (T⁻¹ * T) * Γ_X * (Tᵀ * (T⁻¹)ᵀ) := by
            rw [hinvL, hTT_rinv, Matrix.one_mul, Matrix.mul_one]
        _ = T⁻¹ * (T * Γ_X * Tᵀ) * (T⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = T⁻¹ * (T⁻¹)ᵀ := by rw [hleft, Matrix.mul_one]
    have hΓ_Y_eq : Γ_Y = T⁻¹ * Matrix.diagonal lam * (T⁻¹)ᵀ := by
      have hright := simDiagTransform_mul_right Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian
      calc Γ_Y = (T⁻¹ * T) * Γ_Y * (Tᵀ * (T⁻¹)ᵀ) := by
            rw [hinvL, hTT_rinv, Matrix.one_mul, Matrix.mul_one]
        _ = T⁻¹ * (T * Γ_Y * Tᵀ) * (T⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = T⁻¹ * Matrix.diagonal lam * (T⁻¹)ᵀ := by rw [hright]
    have hu_X_match : Γ_star *ᵥ u_X = Γ_X *ᵥ u_X := by
      have hdiag : optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *ᵥ c_X = c_X := by
        ext i
        simp only [optDiagMatrix_def, Matrix.mulVec_diagonal, optDiagEntries_apply, c_X]
        split_ifs with h
        · rw [min_eq_left h, one_mul]
        · rw [mul_zero]
      have hΓstar_def : Γ_star = T⁻¹ * optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *
          (T⁻¹)ᵀ := by
        rw [show Γ_star = optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian from rfl,
          optPostCov_def]
      calc Γ_star *ᵥ u_X
          = (T⁻¹ * optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian * (T⁻¹)ᵀ) *ᵥ
              (Tᵀ *ᵥ c_X) := by rw [hΓstar_def]
        _ = T⁻¹ *ᵥ (optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *ᵥ
              (((T⁻¹)ᵀ * Tᵀ) *ᵥ c_X)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = T⁻¹ *ᵥ c_X := by rw [hTT_inv, Matrix.one_mulVec, hdiag]
        _ = T⁻¹ *ᵥ (((T⁻¹)ᵀ * Tᵀ) *ᵥ c_X) := by rw [hTT_inv, Matrix.one_mulVec]
        _ = Γ_X *ᵥ u_X := by
            rw [hΓ_X_eq]; simp only [u_X, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hu_Y_match : Γ_star *ᵥ u_Y = Γ_Y *ᵥ u_Y := by
      have hdiag : optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *ᵥ c_Y =
          Matrix.diagonal lam *ᵥ c_Y := by
        ext i
        simp only [optDiagMatrix_def, Matrix.mulVec_diagonal, optDiagEntries_apply, c_Y]
        split_ifs with h
        · simp
        · push Not at h; rw [min_eq_right h.le]
      have hΓstar_def : Γ_star = T⁻¹ * optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *
          (T⁻¹)ᵀ := by
        rw [show Γ_star = optPostCov Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian from rfl,
          optPostCov_def]
      calc Γ_star *ᵥ u_Y
          = (T⁻¹ * optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian * (T⁻¹)ᵀ) *ᵥ
              (Tᵀ *ᵥ c_Y) := by rw [hΓstar_def]
        _ = T⁻¹ *ᵥ (optDiagMatrix Γ_X Γ_Y hS_MY.gaussianCondCov.isHermitian *ᵥ
              (((T⁻¹)ᵀ * Tᵀ) *ᵥ c_Y)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = T⁻¹ *ᵥ (Matrix.diagonal lam *ᵥ c_Y) := by rw [hTT_inv, Matrix.one_mulVec, hdiag]
        _ = T⁻¹ *ᵥ (Matrix.diagonal lam *ᵥ (((T⁻¹)ᵀ * Tᵀ) *ᵥ c_Y)) := by
            rw [hTT_inv, Matrix.one_mulVec]
        _ = Γ_Y *ᵥ u_Y := by
            rw [hΓ_Y_eq]; simp only [u_Y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    let S_X := S_MX.submatrix Sum.inr Sum.inr
    let S_Y := S_MY.submatrix Sum.inr Sum.inr
    have hSX_pd : S_X.PosDef := hS_MX.submatrix Sum.inr_injective
    have hSY_pd : S_Y.PosDef := hS_MY.submatrix Sum.inr_injective
    let w_X : ιX → ℝ := (S_X⁻¹ * S_MX.submatrix Sum.inr Sum.inl) *ᵥ u_X
    let w_Y : ιY → ℝ := (S_Y⁻¹ * S_MY.submatrix Sum.inr Sum.inl) *ᵥ u_Y
    let w := Sum.elim w_X w_Y
    have hCX : S_MX.submatrix Sum.inl Sum.inr *ᵥ w_X = (S_M - Γ_X) *ᵥ u_X := by
      have hsch :
          Γ_X = S_M - S_MX.submatrix Sum.inl Sum.inr * S_X⁻¹ * S_MX.submatrix Sum.inr Sum.inl :=
        Matrix.gaussianCondCov_of_posDef hSX_pd
      have hdiff : S_M - Γ_X =
          S_MX.submatrix Sum.inl Sum.inr * S_X⁻¹ * S_MX.submatrix Sum.inr Sum.inl := by
        rw [hsch]; abel
      rw [hdiff]
      simp only [w_X, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hCY : S_MY.submatrix Sum.inl Sum.inr *ᵥ w_Y = (S_M - Γ_Y) *ᵥ u_Y := by
      have hsch : Γ_Y = S_MY.submatrix Sum.inl Sum.inl -
          S_MY.submatrix Sum.inl Sum.inr * S_Y⁻¹ * S_MY.submatrix Sum.inr Sum.inl :=
        Matrix.gaussianCondCov_of_posDef hSY_pd
      rw [← hS_M_eq] at hsch
      have hdiff : S_M - Γ_Y =
          S_MY.submatrix Sum.inl Sum.inr * S_Y⁻¹ * S_MY.submatrix Sum.inr Sum.inl := by
        rw [hsch]; abel
      rw [hdiff]
      simp only [w_Y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hC_sum : C_star *ᵥ u =
        S_MX.submatrix Sum.inl Sum.inr *ᵥ w_X + S_MY.submatrix Sum.inl Sum.inr *ᵥ w_Y := by
      rw [hCX, hCY, hu_split]
      calc C_star *ᵥ (u_X + u_Y)
          = (S_M *ᵥ u_X - Γ_star *ᵥ u_X) + (S_M *ᵥ u_Y - Γ_star *ᵥ u_Y) := by
            simp only [C_star, Matrix.mulVec_add, Matrix.sub_mulVec]
        _ = (S_M - Γ_X) *ᵥ u_X + (S_M - Γ_Y) *ᵥ u_Y := by
            rw [hu_X_match, hu_Y_match, Matrix.sub_mulVec, Matrix.sub_mulVec]
    have h21_X : S_MX.submatrix Sum.inr Sum.inl = (S_MX.submatrix Sum.inl Sum.inr)ᵀ := by
      ext i j; exact (hS_MX.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
    have h21_Y : S_MY.submatrix Sum.inr Sum.inl = (S_MY.submatrix Sum.inl Sum.inr)ᵀ := by
      ext i j; exact (hS_MY.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
    have h12T_X : (S_MX.submatrix Sum.inl Sum.inr)ᵀ = S_MX.submatrix Sum.inr Sum.inl := h21_X.symm
    have h12T_Y : (S_MY.submatrix Sum.inl Sum.inr)ᵀ = S_MY.submatrix Sum.inr Sum.inl := h21_Y.symm
    have hwX_AX : w_X ⬝ᵥ (A_X *ᵥ w_X) = 0 := by
      have hwX_SX : w_X ⬝ᵥ (S_X *ᵥ w_X) = u_X ⬝ᵥ (C_star *ᵥ u_X) := by
        have hwX_S : S_X *ᵥ w_X = S_MX.submatrix Sum.inr Sum.inl *ᵥ u_X := by
          dsimp only [w_X]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSX_pd.isUnit),
            Matrix.one_mul]
        rw [hwX_S]
        have hdot : w_X ⬝ᵥ (S_MX.submatrix Sum.inr Sum.inl *ᵥ u_X) =
            u_X ⬝ᵥ (S_MX.submatrix Sum.inl Sum.inr *ᵥ w_X) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h21_X,
            Matrix.transpose_transpose, dotProduct_comm]
        rw [hdot, hCX]
        simp only [C_star, Matrix.sub_mulVec, hu_X_match]
      have hwX_K : w_X ⬝ᵥ ((K_X * S_MX.submatrix Sum.inl Sum.inr) *ᵥ w_X) =
          u_X ⬝ᵥ (C_star *ᵥ u_X) := by
        have hC_uX : S_MX.submatrix Sum.inl Sum.inr *ᵥ w_X = C_star *ᵥ u_X := by
          rw [hCX]; simp only [C_star, Matrix.sub_mulVec, hu_X_match]
        have hC_T : C_starᵀ = C_star := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC_psd.isHermitian.eq
        calc w_X ⬝ᵥ ((K_X * S_MX.submatrix Sum.inl Sum.inr) *ᵥ w_X)
            = w_X ⬝ᵥ (K_X *ᵥ (C_star *ᵥ u_X)) := by
              rw [← Matrix.mulVec_mulVec, hC_uX]
          _ = w_X ⬝ᵥ (S_MX.submatrix Sum.inr Sum.inl *ᵥ (C_pinv *ᵥ (C_star *ᵥ u_X))) := by
              dsimp only [K_X]; rw [← Matrix.mulVec_mulVec]
          _ = ((S_MX.submatrix Sum.inl Sum.inr) *ᵥ w_X) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_X)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h21_X,
                Matrix.transpose_transpose]
          _ = (C_star *ᵥ u_X) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_X)) := by rw [hC_uX]
          _ = (u_X ᵥ* C_star) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_X)) := by
              rw [← Matrix.mulVec_transpose, hC_T]
          _ = (u_X ᵥ* C_star ᵥ* C_pinv) ⬝ᵥ (C_star *ᵥ u_X) := by
              rw [Matrix.dotProduct_mulVec]
          _ = (u_X ᵥ* (C_star * C_pinv)) ⬝ᵥ (C_star *ᵥ u_X) := by
              rw [Matrix.vecMul_vecMul]
          _ = u_X ⬝ᵥ ((C_star * C_pinv) *ᵥ (C_star *ᵥ u_X)) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = u_X ⬝ᵥ ((C_star * C_pinv * C_star) *ᵥ u_X) := by
              rw [Matrix.mulVec_mulVec]
          _ = u_X ⬝ᵥ (C_star *ᵥ u_X) := by
              rw [Matrix.mul_covariancePseudoInverse_mul hC_psd]
      rw [Matrix.sub_mulVec, dotProduct_sub, hwX_SX, hwX_K, sub_self]
    have hwY_AY : w_Y ⬝ᵥ (A_Y *ᵥ w_Y) = 0 := by
      have hwY_SY : w_Y ⬝ᵥ (S_Y *ᵥ w_Y) = u_Y ⬝ᵥ (C_star *ᵥ u_Y) := by
        have hwY_S : S_Y *ᵥ w_Y = S_MY.submatrix Sum.inr Sum.inl *ᵥ u_Y := by
          dsimp only [w_Y]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSY_pd.isUnit),
            Matrix.one_mul]
        rw [hwY_S]
        have hdot : w_Y ⬝ᵥ (S_MY.submatrix Sum.inr Sum.inl *ᵥ u_Y) =
            u_Y ⬝ᵥ (S_MY.submatrix Sum.inl Sum.inr *ᵥ w_Y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h21_Y,
            Matrix.transpose_transpose, dotProduct_comm]
        rw [hdot, hCY]
        simp only [C_star, Matrix.sub_mulVec, hu_Y_match]
      have hwY_K : w_Y ⬝ᵥ ((K_Y * S_MY.submatrix Sum.inl Sum.inr) *ᵥ w_Y) =
          u_Y ⬝ᵥ (C_star *ᵥ u_Y) := by
        have hC_uY : S_MY.submatrix Sum.inl Sum.inr *ᵥ w_Y = C_star *ᵥ u_Y := by
          rw [hCY]; simp only [C_star, Matrix.sub_mulVec, hu_Y_match]
        have hC_T : C_starᵀ = C_star := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC_psd.isHermitian.eq
        calc w_Y ⬝ᵥ ((K_Y * S_MY.submatrix Sum.inl Sum.inr) *ᵥ w_Y)
            = w_Y ⬝ᵥ (K_Y *ᵥ (C_star *ᵥ u_Y)) := by
              rw [← Matrix.mulVec_mulVec, hC_uY]
          _ = w_Y ⬝ᵥ (S_MY.submatrix Sum.inr Sum.inl *ᵥ (C_pinv *ᵥ (C_star *ᵥ u_Y))) := by
              dsimp only [K_Y]; rw [← Matrix.mulVec_mulVec]
          _ = ((S_MY.submatrix Sum.inl Sum.inr) *ᵥ w_Y) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_Y)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h21_Y,
                Matrix.transpose_transpose]
          _ = (C_star *ᵥ u_Y) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_Y)) := by rw [hC_uY]
          _ = (u_Y ᵥ* C_star) ⬝ᵥ (C_pinv *ᵥ (C_star *ᵥ u_Y)) := by
              rw [← Matrix.mulVec_transpose, hC_T]
          _ = (u_Y ᵥ* C_star ᵥ* C_pinv) ⬝ᵥ (C_star *ᵥ u_Y) := by
              rw [Matrix.dotProduct_mulVec]
          _ = (u_Y ᵥ* (C_star * C_pinv)) ⬝ᵥ (C_star *ᵥ u_Y) := by
              rw [Matrix.vecMul_vecMul]
          _ = u_Y ⬝ᵥ ((C_star * C_pinv) *ᵥ (C_star *ᵥ u_Y)) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = u_Y ⬝ᵥ ((C_star * C_pinv * C_star) *ᵥ u_Y) := by
              rw [Matrix.mulVec_mulVec]
          _ = u_Y ⬝ᵥ (C_star *ᵥ u_Y) := by
              rw [Matrix.mul_covariancePseudoInverse_mul hC_psd]
      rw [Matrix.sub_mulVec, dotProduct_sub, hwY_SY, hwY_K, sub_self]
    have hB_vanish : C_star *ᵥ (Bᵀ *ᵥ Sum.elim u (-w)) = 0 := by
      have hBT : Bᵀ = Matrix.fromCols (1 : Matrix ιM ιM ℝ) (Matrix.fromCols K_Xᵀ K_Yᵀ) := by
        ext k (i | (j | j)) <;> simp [B, Matrix.one_apply, eq_comm]
      have hBT_v : Bᵀ *ᵥ Sum.elim u (-w) = u - K_Xᵀ *ᵥ w_X - K_Yᵀ *ᵥ w_Y := by
        rw [hBT]
        ext i
        change ((Matrix.fromCols (1 : Matrix ιM ιM ℝ) (Matrix.fromCols K_Xᵀ K_Yᵀ)) *ᵥ
            Sum.elim u (-w)) i = _
        rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, Matrix.one_mulVec]
        have hcomp1 : ((Sum.elim u (-w)) ∘ Sum.inl) = u := rfl
        have hcomp2 : ((Sum.elim u (-w)) ∘ Sum.inr) ∘ Sum.inl = -w_X := rfl
        have hcomp3 : ((Sum.elim u (-w)) ∘ Sum.inr) ∘ Sum.inr = -w_Y := rfl
        rw [hcomp1, hcomp2, hcomp3, Matrix.mulVec_neg, Matrix.mulVec_neg]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
        ring
      have hC_T : C_starᵀ = C_star := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC_psd.isHermitian.eq
      have hCpinv_T : C_pinvᵀ = C_pinv := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_covariancePseudoInverse C_star).isHermitian.eq
      have hCKX : C_star * K_Xᵀ = S_MX.submatrix Sum.inl Sum.inr := by
        have h := congrArg Matrix.transpose hKX_C
        change (S_MX.submatrix Sum.inr Sum.inl * C_pinv * C_star)ᵀ =
            (S_MX.submatrix Sum.inr Sum.inl)ᵀ at h
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hC_T, hCpinv_T, h12T_X.symm] at h
        simpa only [K_X, Matrix.transpose_mul, hCpinv_T, h21_X,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          Matrix.mul_assoc] using h
      have hCKY : C_star * K_Yᵀ = S_MY.submatrix Sum.inl Sum.inr := by
        have h := congrArg Matrix.transpose hKY_C
        change (S_MY.submatrix Sum.inr Sum.inl * C_pinv * C_star)ᵀ =
            (S_MY.submatrix Sum.inr Sum.inl)ᵀ at h
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hC_T, hCpinv_T, h12T_Y.symm] at h
        simpa only [K_Y, Matrix.transpose_mul, hCpinv_T, h21_Y,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          Matrix.mul_assoc] using h
      have hmX : C_star *ᵥ (K_Xᵀ *ᵥ w_X) = S_MX.submatrix Sum.inl Sum.inr *ᵥ w_X := by
        rw [Matrix.mulVec_mulVec, hCKX]
      have hmY : C_star *ᵥ (K_Yᵀ *ᵥ w_Y) = S_MY.submatrix Sum.inl Sum.inr *ᵥ w_Y := by
        rw [Matrix.mulVec_mulVec, hCKY]
      rw [hBT_v, Matrix.mulVec_sub, Matrix.mulVec_sub, hmX, hmY, hC_sum]
      abel
    have hS_val : Sum.elim u (-w) ⬝ᵥ (S_star *ᵥ Sum.elim u (-w)) = u ⬝ᵥ (Γ_star *ᵥ u) := by
      let v := Sum.elim u (-w)
      change v ⬝ᵥ (optJointCov S_MX S_MY hS_MY *ᵥ v) = u ⬝ᵥ (Γ_star *ᵥ u)
      rw [hdecomp, Matrix.add_mulVec, dotProduct_add]
      have hvB : v ⬝ᵥ ((B * C_star * Bᵀ) *ᵥ v) = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB_vanish, Matrix.mulVec_zero,
          dotProduct_zero]
      have hvD :
          v ⬝ᵥ ((Matrix.fromBlocks Γ_star 0 0 (Matrix.fromBlocks A_X 0 0 A_Y)) *ᵥ v) =
            u ⬝ᵥ (Γ_star *ᵥ u) := by
        have hdiag_v : (Matrix.fromBlocks Γ_star 0 0 (Matrix.fromBlocks A_X 0 0 A_Y)) *ᵥ v =
            Sum.elim (Γ_star *ᵥ u) (Sum.elim (A_X *ᵥ (-w_X)) (A_Y *ᵥ (-w_Y))) := by
          ext (i | (i | i))
          · simp [v, Matrix.fromBlocks_mulVec]
          · simp [v, w, Matrix.fromBlocks_mulVec]; rfl
          · simp [v, w, Matrix.fromBlocks_mulVec]; rfl
        rw [hdiag_v]
        simp only [v, w, sumElim_dotProduct_sumElim, Matrix.mulVec_neg,
          dotProduct_neg, neg_dotProduct, hwX_AX, hwY_AY]
        ring
      rw [hvB, zero_add, hvD]
    exact (hany w).trans_eq hS_val
  have hdiff_zero : S_star.gaussianCondCov - Γ_star = 0 := by
    have hHerm : (S_star.gaussianCondCov - Γ_star).IsHermitian :=
      hS_star_cond_psd.isHermitian.sub hΓ_star_herm
    have hdiag0 : ∀ u : ιM → ℝ, u ⬝ᵥ ((S_star.gaussianCondCov - Γ_star) *ᵥ u) = 0 := by
      intro u
      rw [Matrix.sub_mulVec, dotProduct_sub]
      exact sub_eq_zero.mpr (le_antisymm (hquad_le u) (hquad_ge u))
    ext i j
    have h1 := hdiag0 (Pi.single i 1 + Pi.single j 1)
    have hi := hdiag0 (Pi.single i 1)
    have hj := hdiag0 (Pi.single j 1)
    have hsym : (S_star.gaussianCondCov - Γ_star) j i =
        (S_star.gaussianCondCov - Γ_star) i j := by
      simpa only [star_trivial] using hHerm.apply i j
    have hexpand : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
          ((S_star.gaussianCondCov - Γ_star) *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        Pi.single i (1 : ℝ) ⬝ᵥ ((S_star.gaussianCondCov - Γ_star) *ᵥ Pi.single i 1) +
          Pi.single j (1 : ℝ) ⬝ᵥ ((S_star.gaussianCondCov - Γ_star) *ᵥ Pi.single j 1) +
          2 * (S_star.gaussianCondCov - Γ_star) i j := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
        single_dotProduct, one_mul, Matrix.col_apply, hsym]
      ring
    rw [hexpand, hi, hj] at h1
    simp only [Matrix.zero_apply]
    linarith
  exact sub_eq_zero.mp hdiff_zero

/-- **Appendix D.3 whitened cross-covariance identity (`eq:optimal-whitened-initialization`,
`Main_Paper.tex:1651-1668`)**:
reconstructing the centered residual cross-covariance from `optWhitenedInit`:
`N_X^{1/2} S^\star N_Y^{1/2} = Σ_{XY}^\star - Σ_{XM} S_M⁻¹ Σ_{MY}`. -/
theorem channelNoiseCov_sqrt_mul_optWhitenedInit {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef) :
    CFC.sqrt (channelNoiseCov S_MX) * optWhitenedInit S_MX S_MY hS_MY *
        CFC.sqrt (channelNoiseCov S_MY) =
      optSourceCrossCov S_MX S_MY hS_MY -
        S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
          S_MY.submatrix Sum.inl Sum.inr := by
  have hNX : (channelNoiseCov S_MX).PosDef := posDef_channelNoiseCov hS_MX
  have hNY : (channelNoiseCov S_MY).PosDef := posDef_channelNoiseCov hS_MY
  have hL : CFC.sqrt (channelNoiseCov S_MX) * invSqrt (channelNoiseCov S_MX) = 1 := by
    rw [← invSqrt_inv hNX]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invSqrt hNX))
  have hR : invSqrt (channelNoiseCov S_MY) * CFC.sqrt (channelNoiseCov S_MY) = 1 := by
    rw [← invSqrt_inv hNY]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invSqrt hNY))
  rw [optWhitenedInit_def]
  calc CFC.sqrt (channelNoiseCov S_MX) *
        (invSqrt (channelNoiseCov S_MX) *
          (optSourceCrossCov S_MX S_MY hS_MY -
            S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MY.submatrix Sum.inl Sum.inr) *
          invSqrt (channelNoiseCov S_MY)) *
        CFC.sqrt (channelNoiseCov S_MY)
      = (CFC.sqrt (channelNoiseCov S_MX) * invSqrt (channelNoiseCov S_MX)) *
          (optSourceCrossCov S_MX S_MY hS_MY -
            S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MY.submatrix Sum.inl Sum.inr) *
          (invSqrt (channelNoiseCov S_MY) * CFC.sqrt (channelNoiseCov S_MY)) := by
        simp only [Matrix.mul_assoc]
    _ = optSourceCrossCov S_MX S_MY hS_MY -
          S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
            S_MY.submatrix Sum.inl Sum.inr := by
        rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

/-- **Appendix D.3 valid whitened cross-correlation matrix (`Main_Paper.tex:1651-1668`)**:
under Assumption 1 (`hS_MX`, `hS_MY`, `hS_M_eq`), `optWhitenedInit` satisfies the block
correlation constraint `[[I, S^\star]; [(S^\star)ᵀ, I]] ⪰ 0`, equivalently characterizing
a valid Gaussian conditional coupling `(N_X, N_Y)` given `M`. -/
theorem posSemidef_fromBlocks_optWhitenedInit {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY]
    {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl) :
    (Matrix.fromBlocks (1 : Matrix ιX ιX ℝ) (optWhitenedInit S_MX S_MY hS_MY)
      (optWhitenedInit S_MX S_MY hS_MY)ᵀ (1 : Matrix ιY ιY ℝ)).PosSemidef := by
  let S_star := optJointCov S_MX S_MY hS_MY
  have hS_star_psd : S_star.PosSemidef := posSemidef_optJointCov hS_MX hS_MY hS_M_eq
  have hS_M : (S_MX.submatrix Sum.inl Sum.inl).PosDef := hS_MX.submatrix Sum.inl_injective
  cases hS_M.isUnit.nonempty_invertible
  let S_swap : Matrix ((ιX ⊕ ιY) ⊕ ιM) ((ιX ⊕ ιY) ⊕ ιM) ℝ :=
    S_star.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)
  have hswap_psd : S_swap.PosSemidef := hS_star_psd.submatrix _
  have hcond_N_psd : S_swap.gaussianCondCov.PosSemidef := hswap_psd.gaussianCondCov
  have h22_eq : S_swap.submatrix Sum.inr Sum.inr = S_MX.submatrix Sum.inl Sum.inl := by
    ext i j; rfl
  have h22_M : (S_swap.submatrix Sum.inr Sum.inr).PosDef := h22_eq ▸ hS_M
  let D : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ :=
    Matrix.fromBlocks (invSqrt (channelNoiseCov S_MX)) 0 0 (invSqrt (channelNoiseCov S_MY))
  have hNX : (channelNoiseCov S_MX).PosDef := posDef_channelNoiseCov hS_MX
  have hNY : (channelNoiseCov S_MY).PosDef := posDef_channelNoiseCov hS_MY
  have hDT : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j)
    · simpa [D] using congrFun (congrFun (invSqrt_transpose (channelNoiseCov S_MX)) i) j
    · simp [D]
    · simp [D]
    · simpa [D] using congrFun (congrFun (invSqrt_transpose (channelNoiseCov S_MY)) i) j
  have hdiag : D * S_swap.gaussianCondCov * Dᴴ =
      Matrix.fromBlocks (1 : Matrix ιX ιX ℝ) (optWhitenedInit S_MX S_MY hS_MY)
        (optWhitenedInit S_MX S_MY hS_MY)ᵀ (1 : Matrix ιY ιY ℝ) := by
    rw [Matrix.gaussianCondCov_of_posDef h22_M, hDT, h22_eq]
    have hcond_eq : S_swap.submatrix Sum.inl Sum.inl -
        S_swap.submatrix Sum.inl Sum.inr * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
          S_swap.submatrix Sum.inr Sum.inl =
        Matrix.fromBlocks (channelNoiseCov S_MX)
          (optSourceCrossCov S_MX S_MY hS_MY -
            S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MY.submatrix Sum.inl Sum.inr)
          (optSourceCrossCov S_MX S_MY hS_MY -
            S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MY.submatrix Sum.inl Sum.inr)ᵀ
          (channelNoiseCov S_MY) := by
      have h12_M : (S_MX.submatrix Sum.inr Sum.inl)ᵀ = S_MX.submatrix Sum.inl Sum.inr := by
        ext i j; exact hS_MX.isHermitian.apply (Sum.inl i) (Sum.inr j)
      have h21_MY : (S_MY.submatrix Sum.inl Sum.inr)ᵀ = S_MY.submatrix Sum.inr Sum.inl := by
        ext i j; exact hS_MY.isHermitian.apply (Sum.inr i) (Sum.inl j)
      have hMinvT :
          ((S_MX.submatrix Sum.inl Sum.inl)⁻¹)ᵀ = (S_MX.submatrix Sum.inl Sum.inl)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_M.inv.isHermitian.eq
      have hT_cross :
          (optSourceCrossCov S_MX S_MY hS_MY -
            S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MY.submatrix Sum.inl Sum.inr)ᵀ =
          (optSourceCrossCov S_MX S_MY hS_MY)ᵀ -
            S_MY.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
              S_MX.submatrix Sum.inl Sum.inr := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h12_M, h21_MY,
          hMinvT, Matrix.mul_assoc]
      rw [hT_cross]
      ext (i | i) (j | j)
      · simp [S_swap, S_star, optJointCov_def, channelNoiseCov_def, Matrix.mul_apply,
          Matrix.submatrix_apply, Equiv.sumComm_apply]
      · simp [S_swap, S_star, optJointCov_def, Matrix.mul_apply, Matrix.submatrix_apply,
          Equiv.sumComm_apply]
      · simp [S_swap, S_star, optJointCov_def, Matrix.mul_apply, Matrix.submatrix_apply,
          Equiv.sumComm_apply]
      · simp [S_swap, S_star, optJointCov_def, channelNoiseCov_def, hS_M_eq, Matrix.mul_apply,
          Matrix.submatrix_apply, Equiv.sumComm_apply]
    rw [hcond_eq]
    dsimp only [D]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have h11 : invSqrt (channelNoiseCov S_MX) * channelNoiseCov S_MX *
        invSqrt (channelNoiseCov S_MX) = 1 :=
      invSqrt_mul_self_mul_invSqrt hNX
    have h22 : invSqrt (channelNoiseCov S_MY) * channelNoiseCov S_MY *
        invSqrt (channelNoiseCov S_MY) = 1 :=
      invSqrt_mul_self_mul_invSqrt hNY
    have h21 : invSqrt (channelNoiseCov S_MY) *
        (optSourceCrossCov S_MX S_MY hS_MY -
          S_MX.submatrix Sum.inr Sum.inl * (S_MX.submatrix Sum.inl Sum.inl)⁻¹ *
            S_MY.submatrix Sum.inl Sum.inr)ᵀ *
        invSqrt (channelNoiseCov S_MX) = (optWhitenedInit S_MX S_MY hS_MY)ᵀ := by
      rw [optWhitenedInit_def, Matrix.transpose_mul, Matrix.transpose_mul,
        invSqrt_transpose (channelNoiseCov S_MY), invSqrt_transpose (channelNoiseCov S_MX),
        Matrix.mul_assoc]
    rw [h11, h22, h21]
    rfl
  rw [← hdiag]
  exact hcond_N_psd.mul_mul_conjTranspose_same D

end GainSweepBenchmark

end Papers.arxiv_2610_13464
