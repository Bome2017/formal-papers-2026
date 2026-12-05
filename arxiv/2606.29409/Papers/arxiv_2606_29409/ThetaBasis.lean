module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.Defs
import PaperLib.NumberTheory.QSeries.ThetaFactorization
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Fin.VecNotation

/-!
# Theta Basis Spanning and Specialization Reductions

Formalizes the three-dimensional theta-function basis spanning argument and the six
specialization reductions connecting `genGasperIntegrand` and `genGasperRHS` to the specialized
Gasper integral on permuted parameters.

## Main declarations

* `Papers.arxiv_2606_29409.thetaBasisFn`: multiplicative three-factor theta basis function
  $\prod_{i=0}^2 \theta_q(\mu_i z)$.
* `Papers.arxiv_2606_29409.specMu`: the six specialization parameter vectors
  $(q/b_j,\, a_k,\, q b_j / (a_k b_0 b_1 b_2))$.
* `Papers.arxiv_2606_29409.thetaBasisFn_analyticOnNhd`,
  `Papers.arxiv_2606_29409.thetaBasisFn_isQuasiPeriodic`: holomorphy and quasi-periodicity of
  `thetaBasisFn`.
* `Papers.arxiv_2606_29409.isQuasiPeriodic_eq_linear_comb`: triangular three-basis spanning
  theorem for holomorphic $q$-quasi-periodic functions on $\mathbb{C} \setminus \{0\}$.
* `Papers.arxiv_2606_29409.permA`, `Papers.arxiv_2606_29409.permB`: index permutations for
  the six specializations.
* `Papers.arxiv_2606_29409.genGasperIntegrand_specMu`,
  `Papers.arxiv_2606_29409.genGasperRHS_specMu`: specialization identities reducing
  `genGasperIntegrand` and `genGasperRHS` at `thetaBasisFn q (specMu q a b j k)` to
  `gasperIntegrand` and `gasperRHS` on permuted parameters.

## Source correspondence

Corresponds to Appendix A of `main.tex` (`arXiv:2606.29409v1`,
L354–358):

* Basis functions $\theta(\mu_1 z, \mu_2 z, \mu_3 z; q)$ and specializations
  $\mu = (q / b_j, a_k, q b_j / (a_k b_1 b_2 b_3))$: `thetaBasisFn`, `specMu`, `specMu_prod`.
* Three-dimensional spanning of admissible quasi-periodic functions:
  `isQuasiPeriodic_eq_linear_comb`.
* Reduction of the generalized integral and right-hand side to the specialized Gasper identity:
  `genGasperIntegrand_specMu_zero_zero`, `genGasperRHS_specMu_zero_zero`,
  `genGasperIntegrand_specMu`, `genGasperRHS_specMu`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Metric Set TauCeti

/-! ### Basis theta functions and specialization parameters -/

/-- Three-factor multiplicative Jacobi theta basis function
$\prod_{i=0}^2 \theta_q(\mu_i z)$. -/
noncomputable def thetaBasisFn (q : ℂ) (μ : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin 3, qTheta q (μ i * z)

theorem thetaBasisFn_def (q : ℂ) (μ : Fin 3 → ℂ) (z : ℂ) :
    thetaBasisFn q μ z = ∏ i : Fin 3, qTheta q (μ i * z) := by
  rw [thetaBasisFn]

/-- Specialization parameter tuple $(q / b_j,\, a_k,\, q b_j / (a_k b_0 b_1 b_2))$ indexed by
$j \in \{0, 1, 2\}$ and $k \in \{0, 1\}$. -/
noncomputable def specMu (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) : Fin 3 → ℂ :=
  ![q / b j, a k.castSucc, q * b j / (a k.castSucc * b 0 * b 1 * b 2)]

theorem specMu_def (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) :
    specMu q a b j k =
      ![q / b j, a k.castSucc, q * b j / (a k.castSucc * b 0 * b 1 * b 2)] := by
  rw [specMu]

@[simp]
theorem specMu_zero (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) :
    specMu q a b j k 0 = q / b j := by
  simp [specMu_def]

@[simp]
theorem specMu_one (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) :
    specMu q a b j k 1 = a k.castSucc := by
  simp [specMu_def]

@[simp]
theorem specMu_two (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) :
    specMu q a b j k 2 = q * b j / (a k.castSucc * b 0 * b 1 * b 2) := by
  simp [specMu_def]

/-- Permutation on `Fin 3` bringing `a k.castSucc` to index `0` (`1` for `k = 0`, `swap 0 1` for
`k = 1`). -/
def permA (k : Fin 2) : Equiv.Perm (Fin 3) :=
  if k = 0 then 1 else Equiv.swap 0 1

theorem permA_def (k : Fin 2) : permA k = if k = 0 then 1 else Equiv.swap 0 1 := by
  rw [permA]

@[simp]
theorem permA_zero : permA 0 = 1 := by
  simp [permA_def]

@[simp]
theorem permA_one : permA 1 = Equiv.swap 0 1 := by
  simp [permA_def]

@[simp]
theorem permA_apply_zero (k : Fin 2) : permA k 0 = k.castSucc := by
  fin_cases k <;> simp

/-- Permutation on `Fin 3` swapping `0` and `j`, bringing `b j` to index `0`. -/
def permB (j : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 j

theorem permB_def (j : Fin 3) : permB j = Equiv.swap 0 j := by
  rw [permB]

@[simp]
theorem permB_apply_zero (j : Fin 3) : permB j 0 = j := by
  simp [permB_def]

theorem specMu_comp_perm (q : ℂ) (a b : Fin 3 → ℂ) (j : Fin 3) (k : Fin 2) :
    specMu q (a ∘ permA k) (b ∘ permB j) 0 0 = specMu q a b j k := by
  have hbprod :
      b (permB j 0) * b (permB j 1) * b (permB j 2) = b 0 * b 1 * b 2 := by
    simpa [Fin.prod_univ_three, mul_assoc] using Equiv.prod_comp (permB j) b
  ext i
  fin_cases i
  · simp
  · simp
  · change specMu q (a ∘ permA k) (b ∘ permB j) 0 0 2 = specMu q a b j k 2
    simp only [specMu_two, Function.comp_apply, permB_apply_zero, permA_apply_zero,
      Fin.castSucc_zero]
    have hbprod' : b j * b (permB j 1) * b (permB j 2) = b 0 * b 1 * b 2 := by
      simpa using hbprod
    rw [show a k.castSucc * b j * b (permB j 1) * b (permB j 2) =
        a k.castSucc * (b j * b (permB j 1) * b (permB j 2)) by ring, hbprod']
    ring

/-! ### Analyticity and quasi-periodicity of `thetaBasisFn` -/

private lemma differentiableOn_qTheta_const_mul {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ qTheta q (c * z)) {0}ᶜ := by
  have heq : (fun z : ℂ ↦ qTheta q (c * z)) =
      fun z : ℂ ↦ qPochhammerInf (c * z) q * qPochhammerInf (q * (c⁻¹ * z⁻¹)) q := by
    ext z
    rw [qTheta_eq_qPochhammerInf_mul hq, mul_inv]
  rw [heq]
  have hd : Differentiable ℂ fun w : ℂ ↦ qPochhammerInf w q :=
    differentiable_qPochhammerInf_left hq
  refine (hd.comp (differentiable_id.const_mul c)).differentiableOn.mul ?_
  exact hd.comp_differentiableOn ((differentiableOn_inv.const_mul c⁻¹).const_mul q)

/-- For $\lVert q \rVert < 1$, `thetaBasisFn q μ` is complex analytic on
$\mathbb{C} \setminus \{0\}$. -/
theorem thetaBasisFn_analyticOnNhd {q : ℂ} (hq1 : ‖q‖ < 1) (μ : Fin 3 → ℂ) :
    AnalyticOnNhd ℂ (thetaBasisFn q μ) {0}ᶜ := by
  have hfn : thetaBasisFn q μ = fun z : ℂ ↦ ∏ i : Fin 3, qTheta q (μ i * z) := by
    ext z
    exact thetaBasisFn_def q μ z
  rw [hfn]
  refine (DifferentiableOn.fun_finsetProd fun i _ ↦ ?_).analyticOnNhd isOpen_compl_singleton
  exact differentiableOn_qTheta_const_mul hq1 (μ i)

/-- Under $0 < \lVert q \rVert < 1$, $\mu_i \ne 0$, and $\prod_{i=0}^2 \mu_i = q^2 / (b_0 b_1 b_2)$,
`thetaBasisFn q μ` satisfies the theta quasi-periodicity relation `IsQuasiPeriodic q b`. -/
theorem thetaBasisFn_isQuasiPeriodic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {b μ : Fin 3 → ℂ}
    (hμ : ∀ i, μ i ≠ 0) (hprod : ∏ i : Fin 3, μ i = q ^ 2 / (b 0 * b 1 * b 2)) :
    IsQuasiPeriodic q b (thetaBasisFn q μ) := by
  have hμprod_ne : ∏ i : Fin 3, μ i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hμ i
  have hbprod_ne : b 0 * b 1 * b 2 ≠ 0 := by
    intro hb0
    apply hμprod_ne
    rw [hprod, hb0, div_zero]
  rw [isQuasiPeriodic_def]
  intro z hz
  rw [thetaBasisFn_def, thetaBasisFn_def]
  have hfac : ∀ i : Fin 3,
      qTheta q (μ i * (q * z)) = -(μ i * z)⁻¹ * qTheta q (μ i * z) := by
    intro i
    rw [show μ i * (q * z) = q * (μ i * z) by ring]
    exact qTheta_mul_left hq1 hq0 (mul_ne_zero (hμ i) hz)
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hprod' : μ 0 * μ 1 * μ 2 = q ^ 2 / (b 0 * b 1 * b 2) := by
    simpa [Fin.prod_univ_three, mul_assoc] using hprod
  have hcoeff : (∏ i : Fin 3, -(μ i * z)⁻¹) = -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) := by
    rw [Fin.prod_univ_three, show (-(μ 0 * z)⁻¹) * (-(μ 1 * z)⁻¹) * (-(μ 2 * z)⁻¹) =
      -((μ 0 * μ 1 * μ 2) * z ^ 3)⁻¹ by ring, hprod',
      show q ^ 2 / (b 0 * b 1 * b 2) * z ^ 3 = (q ^ 2 * z ^ 3) / (b 0 * b 1 * b 2) by ring,
      inv_div]
  rw [hcoeff]

/-- Product identity $\prod_{i=0}^2 \mu_i = q^2 / (b_0 b_1 b_2)$ for the specialization
parameters `specMu q a b j k`. -/
theorem specMu_prod {q : ℂ} {a b : Fin 3 → ℂ} {j : Fin 3} {k : Fin 2}
    (hb0 : ∀ i, b i ≠ 0) (ha : a k.castSucc ≠ 0) :
    ∏ i : Fin 3, specMu q a b j k i = q ^ 2 / (b 0 * b 1 * b 2) := by
  rw [Fin.prod_univ_three, specMu_zero, specMu_one, specMu_two]
  field_simp [ha, hb0 j, hb0 0, hb0 1, hb0 2]

/-- Every component of `specMu q a b j k` is nonzero when `q ≠ 0`, `a k.castSucc ≠ 0`, and
`∀ i, b i ≠ 0`. -/
theorem specMu_ne_zero {q : ℂ} (hq0 : q ≠ 0) {a b : Fin 3 → ℂ} {j : Fin 3} {k : Fin 2}
    (ha : a k.castSucc ≠ 0) (hb0 : ∀ i, b i ≠ 0) (i : Fin 3) :
    specMu q a b j k i ≠ 0 := by
  fin_cases i
  · simp [div_ne_zero hq0 (hb0 j)]
  · simpa using ha
  · change specMu q a b j k 2 ≠ 0
    rw [specMu_two]
    exact div_ne_zero (mul_ne_zero hq0 (hb0 j))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (hb0 0)) (hb0 1)) (hb0 2))

/-- For $0 < \lVert q \rVert < 1$, `a k.castSucc ≠ 0`, and `∀ i, b i ≠ 0`, the basis function
`thetaBasisFn q (specMu q a b j k)` satisfies `IsQuasiPeriodic q b`. -/
theorem thetaBasisFn_specMu_isQuasiPeriodic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} {j : Fin 3} {k : Fin 2} (ha : a k.castSucc ≠ 0) (hb0 : ∀ i, b i ≠ 0) :
    IsQuasiPeriodic q b (thetaBasisFn q (specMu q a b j k)) :=
  thetaBasisFn_isQuasiPeriodic hq0 hq1 (specMu_ne_zero hq0 ha hb0) (specMu_prod hb0 ha)

/-! ### Triangular three-basis spanning theorem -/

private lemma thetaBasisFn_prod_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {μ : Fin 3 → ℂ} {z : ℂ}
    (h0 : ∀ k : ℤ, μ 0 * z ≠ q ^ k) (h1 : ∀ k : ℤ, μ 1 * z ≠ q ^ k)
    (h2 : ∀ k : ℤ, μ 2 * z ≠ q ^ k) :
    thetaBasisFn q μ z ≠ 0 := by
  rw [thetaBasisFn_def, Fin.prod_univ_three]
  exact mul_ne_zero (mul_ne_zero (qTheta_ne_zero hq1 h0) (qTheta_ne_zero hq1 h1))
    (qTheta_ne_zero hq1 h2)

/-- Any holomorphic function $f$ on $\mathbb{C} \setminus \{0\}$ satisfying the theta
quasi-periodicity relation `IsQuasiPeriodic q b f` lies in the linear span of the three basis
functions `thetaBasisFn q (specMu q a b 0 1)`, `thetaBasisFn q (specMu q a b 1 0)`, and
`thetaBasisFn q (specMu q a b 0 0)`. -/
theorem isQuasiPeriodic_eq_linear_comb {q : ℂ} {a b : Fin 3 → ℂ} {f : ℂ → ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k)
    (ha0b0 : ∀ k : ℤ, a 0 * b 0 ≠ q ^ k)
    (ha1b0 : ∀ k : ℤ, a 1 * b 0 ≠ q ^ k)
    (hb01 : ∀ k : ℤ, b 0 * (b 1)⁻¹ ≠ q ^ k)
    (ha0b2 : ∀ k : ℤ, a 0 * b 2 ≠ q ^ k)
    (hprod : ∀ k : ℤ, q / (a 0 * a 1 * b 1 * b 2) ≠ q ^ k)
    (hf_an : AnalyticOnNhd ℂ f {0}ᶜ) (hf_qp : IsQuasiPeriodic q b f) :
    ∃ c₀ c₁ c₂ : ℂ, ∀ z : ℂ, z ≠ 0 →
      f z = c₀ * thetaBasisFn q (specMu q a b 0 1) z +
            c₁ * thetaBasisFn q (specMu q a b 1 0) z +
            c₂ * thetaBasisFn q (specMu q a b 0 0) z := by
  let φ₀ := thetaBasisFn q (specMu q a b 0 1)
  let φ₁ := thetaBasisFn q (specMu q a b 1 0)
  let φ₂ := thetaBasisFn q (specMu q a b 0 0)
  have hqq : qTheta q q = 0 := by simpa using qTheta_zpow_eq_zero hq1 hq0 1
  have hφ₀_b0 : φ₀ (b 0) = 0 := by
    dsimp [φ₀]
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_zero, div_mul_cancel₀ _ (hb0 0),
      hqq, zero_mul, zero_mul]
  have hφ₀_a1 : φ₀ (a 1)⁻¹ = 0 := by
    dsimp [φ₀]
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_one, Fin.castSucc_one,
      mul_inv_cancel₀ (ha0 1), qTheta_one, mul_zero, zero_mul]
  have hφ₁_a0 : φ₁ (a 0)⁻¹ = 0 := by
    dsimp [φ₁]
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_one, Fin.castSucc_zero,
      mul_inv_cancel₀ (ha0 0), qTheta_one, mul_zero, zero_mul]
  have hφ₂_a0 : φ₂ (a 0)⁻¹ = 0 := by
    dsimp [φ₂]
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_one, Fin.castSucc_zero,
      mul_inv_cancel₀ (ha0 0), qTheta_one, mul_zero, zero_mul]
  have hφ₂_b0 : φ₂ (b 0) = 0 := by
    dsimp [φ₂]
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_zero, div_mul_cancel₀ _ (hb0 0),
      hqq, zero_mul, zero_mul]
  have hφ₀_ne : φ₀ (a 0)⁻¹ ≠ 0 := by
    dsimp [φ₀]
    refine thetaBasisFn_prod_ne_zero hq1 ?_ ?_ ?_
    · intro k hk
      rw [specMu_zero] at hk
      apply ha0b0 (1 - k)
      have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
      rw [zpow_sub₀ hq0, zpow_one]
      calc a 0 * b 0 = q / (q / b 0 * (a 0)⁻¹) := by field_simp [ha0 0, hb0 0, hq0]
        _ = q / q ^ k := by rw [hk]
    · intro k hk
      rw [specMu_one] at hk
      apply ha01 (-k)
      have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
      rw [zpow_neg]
      calc a 0 * (a 1)⁻¹ = (a 1 * (a 0)⁻¹)⁻¹ := by field_simp [ha0 0, ha0 1]
        _ = (q ^ k)⁻¹ := by simpa using congrArg Inv.inv hk
    · intro k hk
      rw [specMu_two] at hk
      apply hprod k
      calc q / (a 0 * a 1 * b 1 * b 2)
          = q * b 0 / (a 1 * b 0 * b 1 * b 2) * (a 0)⁻¹ := by field_simp [ha0 0, ha0 1, hb0 0]
        _ = q ^ k := by simpa using hk
  have hφ₁_ne : φ₁ (b 0) ≠ 0 := by
    dsimp [φ₁]
    refine thetaBasisFn_prod_ne_zero hq1 ?_ ?_ ?_
    · intro k hk
      rw [specMu_zero] at hk
      apply hb01 (k - 1)
      rw [zpow_sub₀ hq0, zpow_one]
      calc b 0 * (b 1)⁻¹ = (q / b 1 * b 0) / q := by field_simp [hq0, hb0 1]
        _ = q ^ k / q := by rw [hk]
    · intro k hk
      rw [specMu_one] at hk
      apply ha0b0 k
      simpa using hk
    · intro k hk
      rw [specMu_two] at hk
      apply ha0b2 (1 - k)
      rw [zpow_sub₀ hq0, zpow_one]
      calc a 0 * b 2 = q / (q * b 1 / (a 0 * b 0 * b 1 * b 2) * b 0) := by
            field_simp [hq0, ha0 0, hb0 0, hb0 1, hb0 2]
        _ = q / q ^ k := by simpa using congrArg (fun x ↦ q / x) hk
  have hφ₂_ne : φ₂ (a 1)⁻¹ ≠ 0 := by
    dsimp [φ₂]
    refine thetaBasisFn_prod_ne_zero hq1 ?_ ?_ ?_
    · intro k hk
      rw [specMu_zero] at hk
      apply ha1b0 (1 - k)
      rw [zpow_sub₀ hq0, zpow_one]
      calc a 1 * b 0 = q / (q / b 0 * (a 1)⁻¹) := by field_simp [hq0, ha0 1, hb0 0]
        _ = q / q ^ k := by rw [hk]
    · intro k hk
      rw [specMu_one] at hk
      apply ha01 k
      simpa using hk
    · intro k hk
      rw [specMu_two] at hk
      apply hprod k
      calc q / (a 0 * a 1 * b 1 * b 2)
          = q * b 0 / (a 0 * b 0 * b 1 * b 2) * (a 1)⁻¹ := by field_simp [ha0 0, ha0 1, hb0 0]
        _ = q ^ k := by simpa using hk
  let c₀ : ℂ := f (a 0)⁻¹ / φ₀ (a 0)⁻¹
  let c₁ : ℂ := f (b 0) / φ₁ (b 0)
  let c₂ : ℂ := (f (a 1)⁻¹ - c₁ * φ₁ (a 1)⁻¹) / φ₂ (a 1)⁻¹
  refine ⟨c₀, c₁, c₂, ?_⟩
  let g : ℂ → ℂ := fun z ↦ f z - (c₀ * φ₀ z + c₁ * φ₁ z + c₂ * φ₂ z)
  have hg_a0 : g (a 0)⁻¹ = 0 := by
    dsimp [g, c₀]
    rw [hφ₁_a0, hφ₂_a0, mul_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ hφ₀_ne,
      sub_self]
  have hg_b0 : g (b 0) = 0 := by
    dsimp [g, c₁]
    rw [hφ₀_b0, hφ₂_b0, mul_zero, mul_zero, zero_add, add_zero, div_mul_cancel₀ _ hφ₁_ne,
      sub_self]
  have hg_a1 : g (a 1)⁻¹ = 0 := by
    dsimp [g, c₂]
    rw [hφ₀_a1, mul_zero, zero_add, div_mul_cancel₀ _ hφ₂_ne]
    ring
  have hg_zero : ∀ z : ℂ, z ≠ 0 → g z = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀, hgx₀⟩ := hne
    have hg_an : AnalyticOnNhd ℂ g {0}ᶜ := by
      have hlin : AnalyticOnNhd ℂ (fun z ↦ c₀ * φ₀ z + c₁ * φ₁ z + c₂ * φ₂ z) {0}ᶜ :=
        ((analyticOnNhd_const.mul (thetaBasisFn_analyticOnNhd hq1 _)).add
          (analyticOnNhd_const.mul (thetaBasisFn_analyticOnNhd hq1 _))).add
          (analyticOnNhd_const.mul (thetaBasisFn_analyticOnNhd hq1 _))
      exact hf_an.sub hlin
    have hg_qp : IsQuasiPeriodic q b g := by
      refine hf_qp.sub (((thetaBasisFn_specMu_isQuasiPeriodic hq0 hq1 (ha0 1) hb0).const_mul c₀).add
        ((thetaBasisFn_specMu_isQuasiPeriodic hq0 hq1 (ha0 0) hb0).const_mul c₁) |>.add
        ((thetaBasisFn_specMu_isQuasiPeriodic hq0 hq1 (ha0 0) hb0).const_mul c₂))
    let ω : ℂ := q ^ 2 / (b 0 * b 1 * b 2)
    have hω : ω ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hq0) (mul_ne_zero (mul_ne_zero (hb0 0) (hb0 1)) (hb0 2))
    have hg_eq : ∀ x : ℂ, x ≠ 0 → g x = ω * (-x) ^ 3 * g (q * x) := fun x hx ↦
      hg_qp.mul_neg_cube hq0 hb0 hx
    obtain ⟨Θ₀, z, hΘ₀, hz_ne, hz_prod, hg_fac⟩ :=
      QSeries.exists_eq_const_mul_prod_qTheta hg_an hq0 hq1 hω (by decide : 1 ≤ 3) hg_eq hx₀ hgx₀
    let w : Fin 3 → ℂ := ![(a 0)⁻¹, b 0, (a 1)⁻¹]
    have hw_ne : ∀ i : Fin 3, w i ≠ 0 := by
      intro i
      fin_cases i
      · exact inv_ne_zero (ha0 0)
      · exact hb0 0
      · exact inv_ne_zero (ha0 1)
    have hgw : ∀ i : Fin 3, g (w i) = 0 := by
      intro i
      fin_cases i
      · exact hg_a0
      · exact hg_b0
      · exact hg_a1
    have hzero_k : ∀ i : Fin 3, ∃ (k : Fin 3) (m : ℤ), w i = q ^ m * z k := by
      intro i
      have hfac0 := hgw i
      rw [hg_fac (w i) (hw_ne i)] at hfac0
      have hprod0 : (∏ k : Fin 3, qTheta q (w i / z k)) = 0 :=
        (mul_eq_zero.mp hfac0).resolve_left hΘ₀
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod0
      rw [qTheta_eq_zero_iff hq1 (div_ne_zero (hw_ne i) (hz_ne k))] at hk
      obtain ⟨m, hm⟩ := hk
      refine ⟨k, m, ?_⟩
      exact (div_eq_iff (hz_ne k)).mp hm
    choose κ m hwm using hzero_k
    have hκ_inj : Function.Injective κ := by
      intro i₁ i₂ hki
      by_contra hij
      have hrel : w i₁ * (w i₂)⁻¹ = q ^ (m i₁ - m i₂) := by
        rw [hwm i₁, hwm i₂, hki, zpow_sub₀ hq0]
        field_simp [hz_ne (κ i₂)]
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hij
      · apply ha0b0 (m 1 - m 0)
        have hrel' : (a 0)⁻¹ * (b 0)⁻¹ = q ^ (m 0 - m 1) := by simpa [w] using hrel
        rw [show m 1 - m 0 = -(m 0 - m 1) by omega, zpow_neg]
        calc a 0 * b 0 = ((a 0)⁻¹ * (b 0)⁻¹)⁻¹ := by field_simp [ha0 0, hb0 0]
          _ = (q ^ (m 0 - m 1))⁻¹ := congrArg Inv.inv hrel'
      · apply ha01 (m 2 - m 0)
        have hrel' : (a 0)⁻¹ * a 1 = q ^ (m 0 - m 2) := by simpa [w] using hrel
        rw [show m 2 - m 0 = -(m 0 - m 2) by omega, zpow_neg]
        calc a 0 * (a 1)⁻¹ = ((a 0)⁻¹ * a 1)⁻¹ := by field_simp [ha0 0, ha0 1]
          _ = (q ^ (m 0 - m 2))⁻¹ := congrArg Inv.inv hrel'
      · apply ha0b0 (m 1 - m 0)
        have hrel' : b 0 * a 0 = q ^ (m 1 - m 0) := by simpa [w] using hrel
        calc a 0 * b 0 = b 0 * a 0 := mul_comm _ _
          _ = q ^ (m 1 - m 0) := hrel'
      · exact absurd rfl hij
      · apply ha1b0 (m 1 - m 2)
        have hrel' : b 0 * a 1 = q ^ (m 1 - m 2) := by simpa [w] using hrel
        calc a 1 * b 0 = b 0 * a 1 := mul_comm _ _
          _ = q ^ (m 1 - m 2) := hrel'
      · apply ha01 (m 2 - m 0)
        have hrel' : (a 1)⁻¹ * a 0 = q ^ (m 2 - m 0) := by simpa [w] using hrel
        calc a 0 * (a 1)⁻¹ = (a 1)⁻¹ * a 0 := mul_comm _ _
          _ = q ^ (m 2 - m 0) := hrel'
      · apply ha1b0 (m 1 - m 2)
        have hrel' : (a 1)⁻¹ * (b 0)⁻¹ = q ^ (m 2 - m 1) := by simpa [w] using hrel
        rw [show m 1 - m 2 = -(m 2 - m 1) by omega, zpow_neg]
        calc a 1 * b 0 = ((a 1)⁻¹ * (b 0)⁻¹)⁻¹ := by field_simp [ha0 1, hb0 0]
          _ = (q ^ (m 2 - m 1))⁻¹ := congrArg Inv.inv hrel'
      · exact absurd rfl hij
    have hκ_bij : Function.Bijective κ := Finite.injective_iff_bijective.mp hκ_inj
    have hz_perm : (∏ i : Fin 3, z (κ i)) = ∏ k : Fin 3, z k :=
      Equiv.prod_comp (Equiv.ofBijective κ hκ_bij) z
    have hw_prod : (∏ i : Fin 3, w i) = q ^ (m 0 + m 1 + m 2) * ω⁻¹ := by
      calc (∏ i : Fin 3, w i)
          = ∏ i : Fin 3, q ^ m i * z (κ i) := Finset.prod_congr rfl fun i _ ↦ hwm i
        _ = (∏ i : Fin 3, q ^ m i) * (∏ i : Fin 3, z (κ i)) := Finset.prod_mul_distrib
        _ = q ^ (m 0 + m 1 + m 2) * ω⁻¹ := by
          rw [hz_perm, hz_prod, Fin.prod_univ_three, ← zpow_add₀ hq0, ← zpow_add₀ hq0, add_assoc]
    have hw_eval : (∏ i : Fin 3, w i) = b 0 / (a 0 * a 1) := by
      rw [Fin.prod_univ_three]
      simp [w]
      ring
    apply hprod (m 0 + m 1 + m 2 - 1)
    rw [hw_eval] at hw_prod
    have hqM : q ^ (m 0 + m 1 + m 2 - 1) = q ^ (m 0 + m 1 + m 2) * q⁻¹ := by
      rw [zpow_sub₀ hq0, zpow_one, div_eq_mul_inv]
    rw [hqM]
    calc q / (a 0 * a 1 * b 1 * b 2)
        = (b 0 / (a 0 * a 1)) * (q / (b 0 * b 1 * b 2)) := by
          field_simp [hq0, ha0 0, ha0 1, hb0 0, hb0 1, hb0 2]
      _ = (q ^ (m 0 + m 1 + m 2) * ω⁻¹) * (q / (b 0 * b 1 * b 2)) := by rw [hw_prod]
      _ = q ^ (m 0 + m 1 + m 2) * q⁻¹ := by
          dsimp [ω]
          field_simp [hq0, hb0 0, hb0 1, hb0 2]
  intro z hz
  exact sub_eq_zero.mp (hg_zero z hz)

/-! ### Permutation invariance and specialization identities -/

/-- `genGasperIntegrand` is invariant under any permutation of the interior parameters `b`. -/
theorem genGasperIntegrand_perm_right (q : ℂ) (a b : Fin 3 → ℂ) (τ : Equiv.Perm (Fin 3))
    (f : ℂ → ℂ) (z : ℂ) :
    genGasperIntegrand q a (b ∘ τ) f z = genGasperIntegrand q a b f z := by
  rw [genGasperIntegrand_def, genGasperIntegrand_def]
  congr 1
  simp only [Finset.prod_mul_distrib, Function.comp_apply]
  congr 1
  exact Equiv.prod_comp τ fun i ↦ qPochhammerInf (b i * z⁻¹) q

/-- `genGasperIntegrand` is invariant under any permutation of the exterior parameters `a`. -/
theorem genGasperIntegrand_perm_left (q : ℂ) (a b : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3))
    (f : ℂ → ℂ) (z : ℂ) :
    genGasperIntegrand q (a ∘ σ) b f z = genGasperIntegrand q a b f z := by
  rw [genGasperIntegrand_def, genGasperIntegrand_def]
  congr 1
  simp only [Finset.prod_mul_distrib, Function.comp_apply]
  congr 1
  exact Equiv.prod_comp σ fun i ↦ qPochhammerInf (z * a i) q

/-- `genGasperRHS` is invariant under any permutation of the interior parameters `b`. -/
theorem genGasperRHS_perm_right (q : ℂ) (a b : Fin 3 → ℂ) (τ : Equiv.Perm (Fin 3))
    (f : ℂ → ℂ) :
    genGasperRHS q a (b ∘ τ) f = genGasperRHS q a b f := by
  rw [genGasperRHS_def, genGasperRHS_def]
  simp only [Function.comp_apply]
  have hb0 : (∏ i : Fin 3, qTheta q (a 0 * b (τ i))) = ∏ i : Fin 3, qTheta q (a 0 * b i) :=
    Equiv.prod_comp τ fun i ↦ qTheta q (a 0 * b i)
  have hb1 : (∏ i : Fin 3, qTheta q (a 1 * b (τ i))) = ∏ i : Fin 3, qTheta q (a 1 * b i) :=
    Equiv.prod_comp τ fun i ↦ qTheta q (a 1 * b i)
  have hden : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b (τ j)) q) =
      ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q :=
    Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp τ fun j ↦ qPochhammerInf (a i * b j) q
  rw [hb0, hb1, hden]

/-- `genGasperRHS` is invariant under swapping `a 0` and `a 1` provided `a 0 ≠ 0` and
`a 1 ≠ 0`. -/
theorem genGasperRHS_swap_left (q : ℂ) {a b : Fin 3 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (f : ℂ → ℂ) :
    genGasperRHS q (a ∘ Equiv.swap 0 1) b f = genGasperRHS q a b f := by
  rw [genGasperRHS_def, genGasperRHS_def]
  simp only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hθ : a 0 * qTheta q (a 1 * (a 0)⁻¹) = -(a 1 * qTheta q (a 0 * (a 1)⁻¹)) := by
    have hinv : a 1 * (a 0)⁻¹ = (a 0 * (a 1)⁻¹)⁻¹ := by field_simp [ha0, ha1]
    rw [hinv, qTheta_inv_right q (mul_ne_zero ha0 (inv_ne_zero ha1))]
    field_simp [ha0, ha1]
  have hden : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a (Equiv.swap 0 1 i) * b j) q) =
      ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q :=
    Equiv.prod_comp (Equiv.swap 0 1) fun i ↦ ∏ j : Fin 3, qPochhammerInf (a i * b j) q
  rw [hden, show qPochhammerInf q q * a 0 * qTheta q (a 1 * (a 0)⁻¹) =
      qPochhammerInf q q * (a 0 * qTheta q (a 1 * (a 0)⁻¹)) by ring, hθ]
  have hnum : a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * b i)) -
        a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * b i)) =
      -(a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * b i)) -
        a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * b i))) := by ring
  have hden' : qPochhammerInf q q * -(a 1 * qTheta q (a 0 * (a 1)⁻¹)) *
        (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q) =
      -(qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
        (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q)) := by ring
  rw [hnum, hden', neg_div_neg_eq]

/-- `genGasperRHS` is invariant under permuting `a` by `permA k` provided `a 0 ≠ 0` and
`a 1 ≠ 0`. -/
theorem genGasperRHS_permA (q : ℂ) {a b : Fin 3 → ℂ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (k : Fin 2) (f : ℂ → ℂ) :
    genGasperRHS q (a ∘ permA k) b f = genGasperRHS q a b f := by
  fin_cases k
  · simp
  · simpa using genGasperRHS_swap_left q ha0 ha1 f

/-- Specialization identity for `genGasperIntegrand` at `specMu q a b 0 0`. -/
theorem genGasperIntegrand_specMu_zero_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (hb0 : b 0 ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (hza0 : qPochhammerInf (z * a 0) q ≠ 0) (hb0z : qPochhammerInf (b 0 * z⁻¹) q ≠ 0) :
    genGasperIntegrand q a b (thetaBasisFn q (specMu q a b 0 0)) z = gasperIntegrand q a b z := by
  rw [genGasperIntegrand_def, thetaBasisFn_def, Fin.prod_univ_three, Fin.prod_univ_three,
    gasperIntegrand_def, specMu_zero, specMu_one, specMu_two, Fin.castSucc_zero]
  have h0 : qTheta q (q / b 0 * z) =
      qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (b 0 * z⁻¹) q := by
    rw [show q / b 0 * z = z * q * (b 0)⁻¹ by ring, qTheta_eq_qPochhammerInf_mul hq1]
    congr 2
    field_simp [hq0, hz0, hb0]
  have h1 : qTheta q (a 0 * z) =
      qPochhammerInf (z * a 0) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q := by
    rw [mul_comm (a 0) z, qTheta_eq_qPochhammerInf_mul hq1, mul_inv, mul_comm z⁻¹ (a 0)⁻¹]
    ring
  have h2 : qTheta q (q * b 0 / (a 0 * b 0 * b 1 * b 2) * z) =
      qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹) := by
    congr 1
    field_simp [hb0]
  rw [h0, h1, h2]
  have hnum : (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (b 0 * z⁻¹) q) *
        (qPochhammerInf (z * a 0) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q) *
        qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹) =
      (qPochhammerInf (z * a 0) q * qPochhammerInf (b 0 * z⁻¹) q) *
        (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
          qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) := by ring
  have hden : (qPochhammerInf (z * a 0) q * qPochhammerInf (b 0 * z⁻¹) q) *
        (qPochhammerInf (z * a 1) q * qPochhammerInf (b 1 * z⁻¹) q) *
        (qPochhammerInf (z * a 2) q * qPochhammerInf (b 2 * z⁻¹) q) =
      (qPochhammerInf (z * a 0) q * qPochhammerInf (b 0 * z⁻¹) q) *
        (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hza0 hb0z)]

/-- Specialization identity for `genGasperRHS` at `specMu q a b 0 0`. -/
theorem genGasperRHS_specMu_zero_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : qTheta q (a 0 * (a 1)⁻¹) ≠ 0)
    (hab : ∀ i j : Fin 3, qPochhammerInf (a i * b j) q ≠ 0) :
    genGasperRHS q a b (thetaBasisFn q (specMu q a b 0 0)) = gasperRHS q a b := by
  rw [genGasperRHS_def, gasperRHS_def]
  have hfa0 : thetaBasisFn q (specMu q a b 0 0) (a 0)⁻¹ = 0 := by
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_one, Fin.castSucc_zero,
      mul_inv_cancel₀ (ha0 0), qTheta_one, mul_zero, zero_mul]
  have hbal' : a 0 * a 1 * a 2 * b 0 * b 1 * b 2 = q := by
    rw [Fin.prod_univ_three] at hbal
    linear_combination hbal
  have hfa1 : thetaBasisFn q (specMu q a b 0 0) (a 1)⁻¹ =
      qTheta q (a 1 * b 0) * qTheta q (a 0 * (a 1)⁻¹) * qTheta q (a 2 * b 0) := by
    rw [thetaBasisFn_def, Fin.prod_univ_three, specMu_zero, specMu_one, specMu_two,
      Fin.castSucc_zero]
    have h0 : qTheta q (q / b 0 * (a 1)⁻¹) = qTheta q (a 1 * b 0) := by
      rw [show q / b 0 * (a 1)⁻¹ = q * (a 1 * b 0)⁻¹ by ring]
      exact qTheta_mul_inv_self hq1 hq0 (mul_ne_zero (ha0 1) (hb0 0))
    have h2 : q * b 0 / (a 0 * b 0 * b 1 * b 2) * (a 1)⁻¹ = a 2 * b 0 := by
      rw [← hbal']
      field_simp [ha0 0, ha0 1, hb0 0, hb0 1, hb0 2]
    rw [h0, h2]
  have hexp : ∀ i j : Fin 3, qTheta q (a i * b j) =
      qPochhammerInf (a i * b j) q * qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) q := fun i j ↦ by
    rw [qTheta_eq_qPochhammerInf_mul hq1, mul_inv]
    ring
  rw [hfa0, hfa1, mul_zero, zero_mul, sub_zero, Fin.prod_univ_three, hexp 0 0, hexp 1 0,
    hexp 2 0, hexp 0 1, hexp 0 2]
  have hprod_den : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q) =
      (qPochhammerInf (a 0 * b 0) q * qPochhammerInf (a 1 * b 0) q *
        qPochhammerInf (a 2 * b 0) q * qPochhammerInf (a 0 * b 1) q *
        qPochhammerInf (a 0 * b 2) q) *
      (qPochhammerInf (a 1 * b 1) q * qPochhammerInf (a 2 * b 1) q *
        qPochhammerInf (a 1 * b 2) q * qPochhammerInf (a 2 * b 2) q) := by
    simp only [Fin.prod_univ_three]
    ring
  rw [hprod_den]
  let C : ℂ := a 1 * qTheta q (a 0 * (a 1)⁻¹) *
    (qPochhammerInf (a 0 * b 0) q * qPochhammerInf (a 1 * b 0) q *
      qPochhammerInf (a 2 * b 0) q * qPochhammerInf (a 0 * b 1) q *
      qPochhammerInf (a 0 * b 2) q)
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ha0 1) ha01)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hab 0 0) (hab 1 0)) (hab 2 0))
        (hab 0 1)) (hab 0 2))
  have hnum : a 1 * ((qPochhammerInf (a 1 * b 0) q * qPochhammerInf (q * (a 1)⁻¹ * (b 0)⁻¹) q) *
          qTheta q (a 0 * (a 1)⁻¹) *
          (qPochhammerInf (a 2 * b 0) q * qPochhammerInf (q * (a 2)⁻¹ * (b 0)⁻¹) q)) *
        ((qPochhammerInf (a 0 * b 0) q * qPochhammerInf (q * (a 0)⁻¹ * (b 0)⁻¹) q) *
         (qPochhammerInf (a 0 * b 1) q * qPochhammerInf (q * (a 0)⁻¹ * (b 1)⁻¹) q) *
         (qPochhammerInf (a 0 * b 2) q * qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q)) =
      C * (qPochhammerInf (q * (a 0)⁻¹ * (b 0)⁻¹) q *
        qPochhammerInf (q * (a 1)⁻¹ * (b 0)⁻¹) q *
        qPochhammerInf (q * (a 2)⁻¹ * (b 0)⁻¹) q *
        qPochhammerInf (q * (a 0)⁻¹ * (b 1)⁻¹) q *
        qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q) := by
    dsimp [C]
    ring
  have hden : qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
        ((qPochhammerInf (a 0 * b 0) q * qPochhammerInf (a 1 * b 0) q *
          qPochhammerInf (a 2 * b 0) q * qPochhammerInf (a 0 * b 1) q *
          qPochhammerInf (a 0 * b 2) q) *
        (qPochhammerInf (a 1 * b 1) q * qPochhammerInf (a 2 * b 1) q *
          qPochhammerInf (a 1 * b 2) q * qPochhammerInf (a 2 * b 2) q)) =
      C * (qPochhammerInf q q *
        qPochhammerInf (a 1 * b 1) q * qPochhammerInf (a 2 * b 1) q *
        qPochhammerInf (a 1 * b 2) q * qPochhammerInf (a 2 * b 2) q) := by
    dsimp [C]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hC]

/-- Specialization identity for `genGasperIntegrand` at `specMu q a b j k` for all
$j \in \{0, 1, 2\}$ and $k \in \{0, 1\}$. -/
theorem genGasperIntegrand_specMu {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} {j : Fin 3} {k : Fin 2} (hbj : b j ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (hzak : qPochhammerInf (z * a k.castSucc) q ≠ 0) (hbjz : qPochhammerInf (b j * z⁻¹) q ≠ 0) :
    genGasperIntegrand q a b (thetaBasisFn q (specMu q a b j k)) z =
      gasperIntegrand q (a ∘ permA k) (b ∘ permB j) z := by
  rw [← specMu_comp_perm, ← genGasperIntegrand_perm_left q a b (permA k),
    ← genGasperIntegrand_perm_right q (a ∘ permA k) b (permB j)]
  refine genGasperIntegrand_specMu_zero_zero hq0 hq1 ?_ hz0 ?_ ?_
  · simpa using hbj
  · simpa using hzak
  · simpa using hbjz

/-- Specialization identity for `genGasperRHS` at `specMu q a b j k` for all
$j \in \{0, 1, 2\}$ and $k \in \{0, 1\}$. -/
theorem genGasperRHS_specMu {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : qTheta q (a 0 * (a 1)⁻¹) ≠ 0)
    (hab : ∀ i j : Fin 3, qPochhammerInf (a i * b j) q ≠ 0)
    {j : Fin 3} {k : Fin 2} :
    genGasperRHS q a b (thetaBasisFn q (specMu q a b j k)) =
      gasperRHS q (a ∘ permA k) (b ∘ permB j) := by
  rw [← specMu_comp_perm, ← genGasperRHS_permA q (ha0 0) (ha0 1) k,
    ← genGasperRHS_perm_right q (a ∘ permA k) b (permB j)]
  have hbal' : ∏ i : Fin 3, (a ∘ permA k) i * (b ∘ permB j) i = q := by
    simpa [Finset.prod_mul_distrib, Equiv.prod_comp (permA k) a,
      Equiv.prod_comp (permB j) b] using hbal
  have ha01' : qTheta q ((a ∘ permA k) 0 * ((a ∘ permA k) 1)⁻¹) ≠ 0 := by
    fin_cases k
    · simpa using ha01
    · change qTheta q (a (permA 1 0) * (a (permA 1 1))⁻¹) ≠ 0
      simp only [permA_one, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hinv : a 1 * (a 0)⁻¹ = (a 0 * (a 1)⁻¹)⁻¹ := by field_simp [ha0 0, ha0 1]
      rw [hinv, qTheta_inv_right q (mul_ne_zero (ha0 0) (inv_ne_zero (ha0 1)))]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (ha0 0) (inv_ne_zero (ha0 1)))))
        ha01
  exact genGasperRHS_specMu_zero_zero hq0 hq1 (fun i ↦ ha0 (permA k i)) (fun i ↦ hb0 (permB j i))
    hbal' ha01' (fun i l ↦ hab (permA k i) (permB j l))

end Papers.arxiv_2606_29409
