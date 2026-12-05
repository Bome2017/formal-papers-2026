module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_07292.BaselineAssouad
public import Papers.arxiv_2610_07292.BooleanMomentBound

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Two-Point Missing-Covariate Construction and Complete-Data Model Validity

Two-point hypothesis pair $(P_0, \theta_0)$ and $(P_1, \theta_1)$ on
`EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))` for assumption-lean logistic regression with MCAR
covariates (`arXiv:2610.07292v1`, Section 4.2.1, Appendix B.2, and Appendix B.4), including latent
independence of $V = Y B$ and complete-data Radon–Nikodym derivatives. Second-moment matrices, the
$r = 0$ patch covariance, observed-data likelihood ratios, and observed $\chi^2$-divergence bounds
are proved in `Papers.arxiv_2610_07292.TwoPointDivergence`.

## Main declarations

- `Papers.arxiv_2610_07292.twoPointVec`, `Papers.arxiv_2610_07292.twoPointTheta0`,
  `Papers.arxiv_2610_07292.twoPointTheta1`, `Papers.arxiv_2610_07292.indepFun_twoPointLatentV`
- `Papers.arxiv_2610_07292.twoPointCovariateLaw0`,
  `Papers.arxiv_2610_07292.twoPointCompleteLaw0`,
  `Papers.arxiv_2610_07292.isWellSpecifiedLogistic_twoPointCompleteLaw0`
- `Papers.arxiv_2610_07292.twoPointCovariateLaw1`,
  `Papers.arxiv_2610_07292.twoPointCompleteLaw1`,
  `Papers.arxiv_2610_07292.isWellSpecifiedLogistic_twoPointCompleteLaw1`,
  `Papers.arxiv_2610_07292.toReal_rnDeriv_twoPointCovariateLaw1`,
  `Papers.arxiv_2610_07292.toReal_rnDeriv_twoPointCompleteLaw1`

## Source correspondence & errata

`main.tex` (`arXiv:2610.07292v1`), Section 4.2.1, Appendix B.2
((a, b)), and Appendix B.4. Errata:
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory InformationTheory Set
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_sq)
open scoped BigOperators ENNReal NNReal InnerProductSpace

private abbrev LatentTriple (r : ℕ) : Type := Bool × Bool × (Fin (2 * r + 1) → Bool)
private abbrev ESpace (r : ℕ) : Type := EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))

/-! ### Latent sign couplings, two-point vectors, and regression parameters -/

/-- Latent auxiliary sign coupling $A_j = Y T_j$ mapping `y : Bool` (`respSign`) and
`t : Fin m → Bool` (`boolSign`) to `a : Fin m → Bool` (`boolSign`). -/
def twoPointLatentA {m : ℕ} (y : Bool) (t : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if y then t j else !(t j)
lemma twoPointLatentA_def {m : ℕ} (y : Bool) (t : Fin m → Bool) :
    twoPointLatentA y t = fun j ↦ if y then t j else !(t j) := rfl
@[simp, grind =] lemma twoPointLatentA_apply {m : ℕ} (y : Bool) (t : Fin m → Bool) (j : Fin m) :
    twoPointLatentA y t j = if y then t j else !(t j) := rfl
@[grind =] lemma boolSign_twoPointLatentA {m : ℕ} (y : Bool) (t : Fin m → Bool) (j : Fin m) :
    boolSign (twoPointLatentA y t j) = respSign y * boolSign (t j) := by
  cases y <;> simp [boolSign_not]
@[simp, grind =] lemma twoPointLatentA_involutive {m : ℕ} (y : Bool) (t : Fin m → Bool) :
    twoPointLatentA y (twoPointLatentA y t) = t := by ext j; cases y <;> simp
@[simp] lemma dualWitnessJ_twoPointLatentA (r : ℕ) (lam : ℝ) (y : Bool)
    (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam (twoPointLatentA y t) = respSign y * dualWitnessJ r lam t := by
  cases y <;> simp [twoPointLatentA_def]
/-- Latent interaction bit $V = Y B$ under `respSign`, represented on `Bool` by `(y == b)`. -/
def twoPointLatentV (y b : Bool) : Bool := (y == b)
lemma twoPointLatentV_def (y b : Bool) : twoPointLatentV y b = (y == b) := rfl
@[simp, grind =] lemma respSign_twoPointLatentV (y b : Bool) :
    respSign (twoPointLatentV y b) = respSign y * respSign b := by
  cases y <;> cases b <;> simp [twoPointLatentV_def]
@[simp, grind =] lemma twoPointLatentV_involutive (y v : Bool) :
    twoPointLatentV y (twoPointLatentV y v) = v := by cases y <;> cases v <;> rfl

/-- Two-point covariate vector $x(a, b) = (a_1 / \sqrt{2m}, \ldots, a_m / \sqrt{2m}, b / \sqrt{2})$
in `EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))` with $m = 2r + 1$. -/
noncomputable def twoPointVec (r : ℕ) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (respSign b / Real.sqrt 2)
    (fun j : Fin (2 * r + 1) ↦ boolSign (a j) / Real.sqrt (2 * (2 * r + 1 : ℝ))))
lemma twoPointVec_def (r : ℕ) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    twoPointVec r a b = WithLp.toLp 2 (Fin.lastCases (respSign b / Real.sqrt 2)
      (fun j : Fin (2 * r + 1) ↦ boolSign (a j) / Real.sqrt (2 * (2 * r + 1 : ℝ)))) := rfl
@[simp, grind =] lemma twoPointVec_castSucc (r : ℕ) (a : Fin (2 * r + 1) → Bool) (b : Bool)
    (j : Fin (2 * r + 1)) :
    twoPointVec r a b j.castSucc = boolSign (a j) / Real.sqrt (2 * (2 * r + 1 : ℝ)) := by
  simp [twoPointVec_def]
@[simp, grind =] lemma twoPointVec_last (r : ℕ) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    twoPointVec r a b (Fin.last (2 * r + 1)) = respSign b / Real.sqrt 2 := by simp [twoPointVec_def]
/-- Equality of two-point covariate vectors holds iff both `a` and `b` coincide. -/
theorem twoPointVec_eq_iff (r : ℕ) {a₁ a₂ : Fin (2 * r + 1) → Bool} {b₁ b₂ : Bool} :
    twoPointVec r a₁ b₁ = twoPointVec r a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  · ext j; have hj := congrArg (fun x : ESpace r ↦ x j.castSucc) h
    have hpos : (0 : ℝ) < Real.sqrt (2 * (2 * r + 1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hbs : boolSign (a₁ j) = boolSign (a₂ j) := (div_left_inj₀ hpos.ne').mp (by simpa using hj)
    cases h1 : a₁ j <;> cases h2 : a₂ j <;> first | rfl |
      (exfalso; rw [h1, h2] at hbs; norm_num [boolSign_false, boolSign_true] at hbs)
  · have hl := congrArg (fun x : ESpace r ↦ x (Fin.last (2 * r + 1))) h
    have hrs : respSign b₁ = respSign b₂ :=
      (div_left_inj₀ (Real.sqrt_pos.mpr zero_lt_two).ne').mp (by simpa using hl)
    cases b₁ <;> cases b₂ <;> first | rfl |
      (exfalso; norm_num [respSign_false, respSign_true] at hrs)
theorem twoPointVec_injective (r : ℕ) : Function.Injective (Function.uncurry (twoPointVec r)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨rfl, rfl⟩ := (twoPointVec_eq_iff r).mp h; rfl
/-- Every realization of `twoPointVec` has unit Euclidean norm. -/
theorem norm_twoPointVec (r : ℕ) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    ‖twoPointVec r a b‖ = 1 := by
  have hm_pos : (0 : ℝ) < 2 * (2 * r + 1 : ℝ) := by positivity
  have hsq : ‖twoPointVec r a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, twoPointVec_last]
    simp_rw [twoPointVec_castSucc, div_pow, boolSign_sq, respSign_sq, Real.sq_sqrt hm_pos.le,
      Real.sq_sqrt zero_le_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_pos.ne']; ring
  nlinarith [norm_nonneg (twoPointVec r a b)]
/-- Scaled auxiliary coordinate sum $s(a) := \lambda \sum_{j=1}^m \sigma(a_j)$. -/
def twoPointScaleSum {m : ℕ} (lam : ℝ) (a : Fin m → Bool) : ℝ := lam * ∑ j : Fin m, boolSign (a j)
lemma twoPointScaleSum_def {m : ℕ} (lam : ℝ) (a : Fin m → Bool) :
    twoPointScaleSum lam a = lam * ∑ j : Fin m, boolSign (a j) := rfl
@[simp] lemma twoPointScaleSum_twoPointLatentA {m : ℕ} (lam : ℝ) (y : Bool) (t : Fin m → Bool) :
    twoPointScaleSum lam (twoPointLatentA y t) = respSign y * twoPointScaleSum lam t := by
  simp only [twoPointScaleSum_def, boolSign_twoPointLatentA, ← Finset.mul_sum]; ring

/-- Null logistic parameter $\theta_0 = 2 \sqrt{2m}\,\lambda\,(\mathbf{1}_m^\top, 0)$. -/
noncomputable def twoPointTheta0 (r : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) :=
  WithLp.toLp 2 (Fin.lastCases 0
    (fun _ : Fin (2 * r + 1) ↦ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam))
lemma twoPointTheta0_def (r : ℕ) (lam : ℝ) : twoPointTheta0 r lam = WithLp.toLp 2 (Fin.lastCases 0
    (fun _ : Fin (2 * r + 1) ↦ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam)) := rfl
@[simp, grind =] lemma twoPointTheta0_castSucc (r : ℕ) (lam : ℝ) (j : Fin (2 * r + 1)) :
    twoPointTheta0 r lam j.castSucc = 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam := by
  simp [twoPointTheta0_def]
@[simp, grind =] lemma twoPointTheta0_last (r : ℕ) (lam : ℝ) :
    twoPointTheta0 r lam (Fin.last (2 * r + 1)) = 0 := by simp [twoPointTheta0_def]

/-- Alternative logistic parameter $\theta_1 := \theta_0 + 2 \sqrt{2}\,\alpha\,e_{m+1}$. -/
noncomputable def twoPointTheta1 (r : ℕ) (lam α : ℝ) : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) :=
  twoPointTheta0 r lam + (2 * Real.sqrt 2 * α) • EuclideanSpace.single (Fin.last (2 * r + 1)) 1
lemma twoPointTheta1_def (r : ℕ) (lam α : ℝ) : twoPointTheta1 r lam α = twoPointTheta0 r lam +
    (2 * Real.sqrt 2 * α) • EuclideanSpace.single (Fin.last (2 * r + 1)) 1 := rfl
@[simp, grind =] lemma twoPointTheta1_castSucc (r : ℕ) (lam α : ℝ) (j : Fin (2 * r + 1)) :
    twoPointTheta1 r lam α j.castSucc = 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam := by
  simp [twoPointTheta1_def, Fin.castSucc_ne_last]
@[simp, grind =] lemma twoPointTheta1_last (r : ℕ) (lam α : ℝ) :
    twoPointTheta1 r lam α (Fin.last (2 * r + 1)) = 2 * Real.sqrt 2 * α := by
  simp [twoPointTheta1_def]

/-- Half linear predictor $\frac{1}{2}\langle x(a, b), \theta_0 \rangle = s(a)$ under $\theta_0$. -/
theorem half_inner_twoPointVec_twoPointTheta0 (r : ℕ) (lam : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    ⟪twoPointVec r a b, twoPointTheta0 r lam⟫_ℝ / 2 = twoPointScaleSum lam a := by
  have hs : (0 : ℝ) < Real.sqrt (2 * (2 * r + 1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, twoPointTheta0_last]
  simp only [twoPointVec_castSucc, twoPointTheta0_castSucc, RCLike.inner_apply, conj_trivial,
    zero_mul, add_zero]
  simp_rw [show ∀ j : Fin (2 * r + 1), 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam *
      (boolSign (a j) / Real.sqrt (2 * (2 * r + 1 : ℝ))) = 2 * (lam * boolSign (a j)) from
    fun _ ↦ by field_simp [hs.ne'], ← Finset.mul_sum, twoPointScaleSum_def]; ring
/-- Half linear predictor $\frac{1}{2}\langle x(a, b), \theta_1 \rangle = s(a) + \alpha b$. -/
theorem half_inner_twoPointVec_twoPointTheta1 (r : ℕ) (lam α : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) : ⟪twoPointVec r a b, twoPointTheta1 r lam α⟫_ℝ / 2 =
      twoPointScaleSum lam a + α * respSign b := by
  rw [twoPointTheta1_def, inner_add_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, twoPointVec_last, add_div,
    half_inner_twoPointVec_twoPointTheta0]
  congr 1; simp only [one_mul, conj_trivial]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Squared Euclidean norm $\|\theta_0\|_2^2 = 8 m^2 \lambda^2$. -/
theorem norm_twoPointTheta0_sq (r : ℕ) (lam : ℝ) :
    ‖twoPointTheta0 r lam‖ ^ 2 = 8 * (2 * r + 1 : ℝ) ^ 2 * lam ^ 2 := by
  have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, twoPointTheta0_last]
  simp_rw [twoPointTheta0_castSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_pow,
    Real.sq_sqrt hm_nn]; ring
/-- Squared Euclidean norm $\|\theta_1\|_2^2 = 8 m^2 \lambda^2 + 8 \alpha^2$. -/
theorem norm_twoPointTheta1_sq (r : ℕ) (lam α : ℝ) :
    ‖twoPointTheta1 r lam α‖ ^ 2 = 8 * (2 * r + 1 : ℝ) ^ 2 * lam ^ 2 + 8 * α ^ 2 := by
  have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, twoPointTheta1_last]
  simp_rw [twoPointTheta1_castSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_pow,
    Real.sq_sqrt hm_nn, Real.sq_sqrt zero_le_two]; ring
/-- Parameter separation identity $\|\theta_1 - \theta_0\|_2^2 = 8 \alpha^2$. -/
theorem norm_twoPointTheta1_sub_sq (r : ℕ) (lam α : ℝ) :
    ‖twoPointTheta1 r lam α - twoPointTheta0 r lam‖ ^ 2 = 8 * α ^ 2 := by
  have h1 : ‖EuclideanSpace.single (Fin.last (2 * r + 1)) (1 : ℝ)‖ = 1 := by simp
  rw [twoPointTheta1_def, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs,
    mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring

/-! ### Null latent law, latent independence of $V = Y B$, and null model validity -/

/-- Uniform Bernoulli `(1/2)` distribution on `Bool`. -/
noncomputable def twoPointUnifBool : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
lemma twoPointUnifBool_def :
    twoPointUnifBool = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
instance instIsProbabilityMeasureTwoPointUnifBool : IsProbabilityMeasure twoPointUnifBool := by
  rw [twoPointUnifBool_def]; infer_instance
lemma twoPointUnifBool_real_singleton (b : Bool) : twoPointUnifBool.real {b} = 1 / 2 := by
  cases b
  · rw [twoPointUnifBool_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) rfl]; norm_num
  · rw [twoPointUnifBool_def]; exact bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)
lemma integral_twoPointUnifBool (f : Bool → ℝ) :
    (∫ b, f b ∂twoPointUnifBool) = (f false + f true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, twoPointUnifBool_real_singleton]; ring
lemma integral_respSign_twoPointUnifBool : (∫ v, respSign v ∂twoPointUnifBool) = 0 := by
  rw [integral_twoPointUnifBool]; simp
lemma integral_exp_mul_respSign_twoPointUnifBool (α : ℝ) :
    (∫ v, Real.exp (α * respSign v) ∂twoPointUnifBool) = Real.cosh α := by
  rw [integral_twoPointUnifBool, Real.cosh_eq]; simp [add_comm]
lemma integral_respSign_mul_exp_twoPointUnifBool (α : ℝ) :
    (∫ v, respSign v * Real.exp (α * respSign v) ∂twoPointUnifBool) = Real.sinh α := by
  rw [integral_twoPointUnifBool, Real.sinh_eq]; simp; ring

/-- Null latent distribution of $(Y, B, T)$ on `Bool × Bool × (Fin (2 * r + 1) → Bool)`. -/
noncomputable def twoPointNullLatentLaw (r : ℕ) (lam : ℝ) :
    Measure (Bool × Bool × (Fin (2 * r + 1) → Bool)) :=
  twoPointUnifBool.prod (twoPointUnifBool.prod (biasedCubeMeasure (2 * r + 1) lam))
lemma twoPointNullLatentLaw_def (r : ℕ) (lam : ℝ) : twoPointNullLatentLaw r lam =
    twoPointUnifBool.prod (twoPointUnifBool.prod (biasedCubeMeasure (2 * r + 1) lam)) := rfl
instance instIsProbabilityMeasureTwoPointNullLatentLaw (r : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (twoPointNullLatentLaw r lam) := by
  rw [twoPointNullLatentLaw_def]; infer_instance
lemma twoPointNullLatentLaw_real_singleton (r : ℕ) (lam : ℝ) (y b : Bool)
    (t : Fin (2 * r + 1) → Bool) : (twoPointNullLatentLaw r lam).real {(y, b, t)} =
      (1 / 4) * (biasedCubeMeasure (2 * r + 1) lam).real {t} := by
  have hs1 : ({(y, b, t)} : Set (LatentTriple r)) = {y} ×ˢ {(b, t)} := by ext ⟨_, _, _⟩; simp
  have hs2 : ({(b, t)} : Set (Bool × (Fin (2 * r + 1) → Bool))) = {b} ×ˢ {t} := by ext ⟨_, _⟩; simp
  rw [twoPointNullLatentLaw_def, measureReal_def, hs1, Measure.prod_prod, hs2, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, twoPointUnifBool_real_singleton, twoPointUnifBool_real_singleton]; ring
/-- Product expectation factorization on `twoPointNullLatentLaw r lam`. -/
lemma integral_twoPointNullLatentLaw_prod (r : ℕ) (lam : ℝ) (f₁ f₂ : Bool → ℝ)
    (f₃ : (Fin (2 * r + 1) → Bool) → ℝ) :
    (∫ q, f₁ q.1 * f₂ q.2.1 * f₃ q.2.2 ∂(twoPointNullLatentLaw r lam)) =
      (∫ v, f₁ v ∂twoPointUnifBool) * (∫ y, f₂ y ∂twoPointUnifBool) *
        (∫ t, f₃ t ∂(biasedCubeMeasure (2 * r + 1) lam)) := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, smul_eq_mul, twoPointNullLatentLaw_real_singleton,
    twoPointUnifBool_real_singleton, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Measure-preserving reparameterization $(Y, B, T) \mapsto (V, Y, T)$ with $V = Y B$. -/
theorem map_twoPointLatentV_twoPointNullLatentLaw (r : ℕ) (lam : ℝ) :
    (twoPointNullLatentLaw r lam).map
        (fun p : Bool × Bool × (Fin (2 * r + 1) → Bool) ↦ (twoPointLatentV p.1 p.2.1, p.1, p.2.2)) =
      twoPointNullLatentLaw r lam := by
  let φ : LatentTriple r → LatentTriple r := fun p ↦ (twoPointLatentV p.1 p.2.1, p.1, p.2.2)
  refine Measure.ext_of_singleton fun ⟨v, y, t⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (v, y, t)),
    show φ ⁻¹' {(v, y, t)} = {(y, twoPointLatentV y v, t)} by
      ext ⟨y', b', t'⟩; simp only [φ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨hv, hy, ht⟩ ↦ ⟨hy, by subst hy; rw [← hv, twoPointLatentV_involutive], ht⟩,
        fun ⟨hy, hb, ht⟩ ↦ by subst hy hb ht; exact ⟨twoPointLatentV_involutive _ _, rfl, rfl⟩⟩]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (by rw [← measureReal_def, ← measureReal_def, twoPointNullLatentLaw_real_singleton,
      twoPointNullLatentLaw_real_singleton])
/-- Integral reparameterization $(Y, B, T) \leftrightarrow (V, Y, T)$ on `twoPointNullLatentLaw`. -/
lemma integral_twoPointNullLatentLaw_swapV (r : ℕ) (lam : ℝ)
    (G : Bool × Bool × (Fin (2 * r + 1) → Bool) → ℝ) : (∫ p, G p ∂(twoPointNullLatentLaw r lam)) =
      ∫ q, G (q.2.1, twoPointLatentV q.2.1 q.1, q.2.2) ∂(twoPointNullLatentLaw r lam) := by
  let φ : LatentTriple r → LatentTriple r := fun p ↦ (twoPointLatentV p.1 p.2.1, p.1, p.2.2)
  let H : LatentTriple r → ℝ := fun q ↦ G (q.2.1, twoPointLatentV q.2.1 q.1, q.2.2)
  conv_rhs => rw [← map_twoPointLatentV_twoPointNullLatentLaw r lam]
  rw [integral_map (φ := φ) Measurable.of_discrete.aemeasurable
    (Measurable.of_discrete : Measurable H).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ⟨_, _, _⟩ ↦ by simp [H, φ])
/-- Under `twoPointNullLatentLaw r lam`, $V = Y B$ has uniform Bernoulli `(1/2)` marginal law. -/
theorem map_twoPointLatentV_eq_unifBool (r : ℕ) (lam : ℝ) : (twoPointNullLatentLaw r lam).map
      (fun p : Bool × Bool × (Fin (2 * r + 1) → Bool) ↦ twoPointLatentV p.1 p.2.1) =
    twoPointUnifBool := by
  rw [show (fun p : LatentTriple r ↦ twoPointLatentV p.1 p.2.1) =
      Prod.fst ∘ (fun p ↦ (twoPointLatentV p.1 p.2.1, p.1, p.2.2)) from rfl,
    ← Measure.map_map measurable_fst Measurable.of_discrete,
    map_twoPointLatentV_twoPointNullLatentLaw, twoPointNullLatentLaw_def]; exact Measure.fst_prod
/-- Under `twoPointNullLatentLaw r lam`, $V = Y B$ is independent of $(Y, T)$. -/
theorem indepFun_twoPointLatentV (r : ℕ) (lam : ℝ) :
    IndepFun (fun p : Bool × Bool × (Fin (2 * r + 1) → Bool) ↦ twoPointLatentV p.1 p.2.1)
      (fun p ↦ (p.1, p.2.2)) (twoPointNullLatentLaw r lam) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hmap_yt : (twoPointNullLatentLaw r lam).map (fun p : LatentTriple r ↦ (p.1, p.2.2)) =
      twoPointUnifBool.prod (biasedCubeMeasure (2 * r + 1) lam) := by
    rw [show (fun p : LatentTriple r ↦ (p.1, p.2.2)) =
        Prod.snd ∘ (fun p ↦ (twoPointLatentV p.1 p.2.1, p.1, p.2.2)) from rfl,
      ← Measure.map_map measurable_snd Measurable.of_discrete,
      map_twoPointLatentV_twoPointNullLatentLaw, twoPointNullLatentLaw_def]; exact Measure.snd_prod
  rw [map_twoPointLatentV_eq_unifBool, hmap_yt, ← twoPointNullLatentLaw_def]
  exact map_twoPointLatentV_twoPointNullLatentLaw r lam

/-- Null marginal covariate distribution $P_{0, X}$. -/
noncomputable def twoPointCovariateLaw0 (r : ℕ) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) :=
  (twoPointNullLatentLaw r lam).map (fun p ↦ twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1)
lemma twoPointCovariateLaw0_def (r : ℕ) (lam : ℝ) : twoPointCovariateLaw0 r lam =
    (twoPointNullLatentLaw r lam).map (fun p ↦ twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1) :=
  rfl
instance instIsProbabilityMeasureTwoPointCovariateLaw0 (r : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (twoPointCovariateLaw0 r lam) := by
  rw [twoPointCovariateLaw0_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
/-- Null complete-data distribution $P_0 = \mathsf{Law}(X, Y)$. -/
noncomputable def twoPointCompleteLaw0 (r : ℕ) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool) :=
  (twoPointNullLatentLaw r lam).map (fun p ↦ (twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1))
lemma twoPointCompleteLaw0_def (r : ℕ) (lam : ℝ) : twoPointCompleteLaw0 r lam =
    (twoPointNullLatentLaw r lam).map
      (fun p ↦ (twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1)) := rfl
instance instIsProbabilityMeasureTwoPointCompleteLaw0 (r : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (twoPointCompleteLaw0 r lam) := by
  rw [twoPointCompleteLaw0_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
/-- Exact singleton PMF of `twoPointCompleteLaw0`:
$P_0(X = x(a, b), Y = y) = \frac{\exp(y s(a))}{4 (2 \cosh \lambda)^m}$. -/
theorem twoPointCompleteLaw0_real_singleton (r : ℕ) (lam : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b y : Bool) :
    (twoPointCompleteLaw0 r lam).real {(twoPointVec r a b, y)} =
      Real.exp (respSign y * twoPointScaleSum lam a) / (4 * (2 * Real.cosh lam) ^ (2 * r + 1)) := by
  rw [twoPointCompleteLaw0_def,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
    show (fun p : LatentTriple r ↦ (twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1)) ⁻¹'
        {(twoPointVec r a b, y)} = {(y, b, twoPointLatentA y a)} by
      ext ⟨_, _, _⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        twoPointVec_eq_iff]
      exact ⟨fun ⟨⟨ha, hb⟩, hy⟩ ↦ by
          subst hy hb; exact ⟨rfl, rfl, by rw [← ha, twoPointLatentA_involutive]⟩,
        fun ⟨hy, hb, ht⟩ ↦ by subst hy hb ht; exact ⟨⟨twoPointLatentA_involutive _ _, rfl⟩, rfl⟩⟩,
    twoPointNullLatentLaw_real_singleton, biasedCubeMeasure_real_singleton_eq_exp_sum,
    ← twoPointScaleSum_def, twoPointScaleSum_twoPointLatentA]; ring
/-- Exact singleton PMF of `twoPointCovariateLaw0`:
$P_{0, X}(X = x(a, b)) = \frac{\cosh(s(a))}{2 (2 \cosh \lambda)^m}$. -/
theorem twoPointCovariateLaw0_real_singleton (r : ℕ) (lam : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    (twoPointCovariateLaw0 r lam).real {twoPointVec r a b} =
      Real.cosh (twoPointScaleSum lam a) / (2 * (2 * Real.cosh lam) ^ (2 * r + 1)) := by
  have hfst : twoPointCovariateLaw0 r lam = (twoPointCompleteLaw0 r lam).map Prod.fst := by
    rw [twoPointCovariateLaw0_def, twoPointCompleteLaw0_def,
      Measure.map_map measurable_fst Measurable.of_discrete]; rfl
  rw [hfst, map_measureReal_apply measurable_fst (measurableSet_singleton _),
    show (Prod.fst : ESpace r × Bool → _) ⁻¹' {twoPointVec r a b} =
        {(twoPointVec r a b, false)} ∪ {(twoPointVec r a b, true)} by ext ⟨_, y⟩; cases y <;> simp,
    measureReal_union (by simp) (measurableSet_singleton _),
    twoPointCompleteLaw0_real_singleton, twoPointCompleteLaw0_real_singleton,
    Real.cosh_eq (twoPointScaleSum lam a)]
  simp only [respSign_false, respSign_true, neg_one_mul, one_mul]; ring
/-- Conditional response probability under the null logistic kernel at $x(a, b)$. -/
theorem logisticKernel_twoPointTheta0_real_singleton (r : ℕ) (lam : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b y : Bool) :
    (logisticKernel (twoPointTheta0 r lam) (twoPointVec r a b)).real {y} =
      Real.exp (respSign y * twoPointScaleSum lam a) /
        (2 * Real.cosh (twoPointScaleSum lam a)) := by
  rw [logisticKernel_real_singleton_eq_exp_div_two_mul_cosh,
    mul_div_assoc, half_inner_twoPointVec_twoPointTheta0]

/-- `twoPointCompleteLaw0 r lam` coincides identically with the logistic model
`completeLaw (twoPointCovariateLaw0 r lam) (twoPointTheta0 r lam)`. -/
theorem twoPointCompleteLaw0_eq_completeLaw (r : ℕ) (lam : ℝ) :
    twoPointCompleteLaw0 r lam =
      completeLaw (twoPointCovariateLaw0 r lam) (twoPointTheta0 r lam) := by
  let g : (Fin (2 * r + 1) → Bool) × Bool → ESpace r := Function.uncurry (twoPointVec r)
  have hg : Measurable g := Measurable.of_discrete
  let μ_ab := (twoPointNullLatentLaw r lam).map (fun p ↦ (twoPointLatentA p.1 p.2.2, p.2.1))
  have _ : IsProbabilityMeasure μ_ab :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  let ν_aby := (twoPointNullLatentLaw r lam).map (fun p ↦ ((twoPointLatentA p.1 p.2.2, p.2.1), p.1))
  have _ : IsProbabilityMeasure ν_aby :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hcov : twoPointCovariateLaw0 r lam = μ_ab.map g := by
    rw [twoPointCovariateLaw0_def, Measure.map_map hg Measurable.of_discrete]; rfl
  have hcomp0 : twoPointCompleteLaw0 r lam = ν_aby.map (Prod.map g id) := by
    rw [twoPointCompleteLaw0_def, Measure.map_map (hg.prodMap measurable_id) Measurable.of_discrete]
    rfl
  rw [completeLaw_def, hcov,
    ← Measure.map_prodMap_compProd_comap μ_ab (logisticKernel (twoPointTheta0 r lam)) hg, hcomp0]
  congr 1; refine Measure.ext_of_singleton fun ⟨⟨a, b⟩, y⟩ ↦ ?_
  have h1 : ν_aby.real {((a, b), y)} = (twoPointCompleteLaw0 r lam).real {(g (a, b), y)} := by
    rw [hcomp0, map_measureReal_apply (hg.prodMap measurable_id) (measurableSet_singleton _),
      show Prod.map g id ⁻¹' {(g (a, b), y)} = {((a, b), y)} by
        ext ⟨⟨_, _⟩, _⟩; simp [g, twoPointVec_eq_iff]]
  have h2 : μ_ab.real {(a, b)} = (twoPointCovariateLaw0 r lam).real {g (a, b)} := by
    rw [hcov, map_measureReal_apply hg (measurableSet_singleton _),
      show g ⁻¹' {g (a, b)} = {(a, b)} by ext ⟨_, _⟩; simp [g, twoPointVec_eq_iff]]
  let κ := (logisticKernel (twoPointTheta0 r lam)).comap g hg
  have hsing : (μ_ab ⊗ₘ κ) {((a, b), y)} = κ (a, b) {y} * μ_ab {(a, b)} := by
    rw [Measure.compProd_apply (measurableSet_singleton ((a, b), y)), lintegral_fintype,
      Finset.sum_eq_single (a, b) (fun ab' _ hne ↦ by
        rw [show Prod.mk ab' ⁻¹' {((a, b), y)} = (∅ : Set Bool) by ext; simp [hne],
          measure_empty, zero_mul]) (fun hmem ↦ absurd (Finset.mem_univ (a, b)) hmem),
      show Prod.mk (a, b) ⁻¹' {((a, b), y)} = ({y} : Set Bool) by ext; simp]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h1.trans (Eq.symm ?_))
  rw [measureReal_def, hsing, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h2]
  change (logisticKernel (twoPointTheta0 r lam) (twoPointVec r a b)).real {y} *
      (twoPointCovariateLaw0 r lam).real {twoPointVec r a b} =
    (twoPointCompleteLaw0 r lam).real {(twoPointVec r a b, y)}
  rw [logisticKernel_twoPointTheta0_real_singleton, twoPointCovariateLaw0_real_singleton,
    twoPointCompleteLaw0_real_singleton]
  have hpow : (2 * Real.cosh lam) ^ (2 * r + 1) ≠ 0 :=
    pow_ne_zero _ (mul_pos zero_lt_two (Real.cosh_pos lam)).ne'
  field_simp [(Real.cosh_pos (twoPointScaleSum lam a)).ne', hpow]; ring

/-- `twoPointCompleteLaw0 r lam` is a well-specified logistic model under `twoPointTheta0`. -/
theorem isWellSpecifiedLogistic_twoPointCompleteLaw0 (r : ℕ) (lam : ℝ) :
    IsWellSpecifiedLogistic (twoPointTheta0 r lam) (twoPointCompleteLaw0 r lam) := by
  rw [twoPointCompleteLaw0_eq_completeLaw]; exact isWellSpecifiedLogistic_completeLaw _ _

/-- Under `twoPointCovariateLaw0 r lam`, covariates have unit Euclidean norm almost surely. -/
theorem ae_norm_twoPointCovariateLaw0_eq_one (r : ℕ) (lam : ℝ) :
    ∀ᵐ x ∂(twoPointCovariateLaw0 r lam), ‖x‖ = 1 := by
  rw [twoPointCovariateLaw0_def, ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Filter.Eventually.of_forall fun _ ↦ norm_twoPointVec r _ _
lemma measure_compl_range_twoPointCovariateLaw0 (r : ℕ) (lam : ℝ) :
    twoPointCovariateLaw0 r lam (Set.range (Function.uncurry (twoPointVec r)))ᶜ = 0 := by
  rw [twoPointCovariateLaw0_def, Measure.map_apply Measurable.of_discrete
    (Set.finite_range (Function.uncurry (twoPointVec r))).measurableSet.compl]
  convert measure_empty (μ := twoPointNullLatentLaw r lam)
  ext p; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, Set.mem_empty_iff_false,
    iff_false, not_not]; exact ⟨(twoPointLatentA p.1 p.2.2, p.2.1), rfl⟩

/-! ### Alternative covariate and complete-data laws and Radon–Nikodym derivatives -/

/-- Perturbation factor $F_\alpha(a, b) := \cosh(\alpha) - \mathrm{respSign}(b)\,\sinh(\alpha)\,
J_{r, \lambda}(a)$ in the alternative covariate density. -/
noncomputable def twoPointFactorF (r : ℕ) (lam α : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) : ℝ :=
  Real.cosh α - respSign b * Real.sinh α * dualWitnessJ r lam a
lemma twoPointFactorF_def (r : ℕ) (lam α : ℝ) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    twoPointFactorF r lam α a b = Real.cosh α - respSign b * Real.sinh α * dualWitnessJ r lam a :=
  rfl
lemma twoPointFactorF_twoPointLatentA (r : ℕ) (lam α : ℝ) (y b : Bool)
    (t : Fin (2 * r + 1) → Bool) : twoPointFactorF r lam α (twoPointLatentA y t) b =
      Real.cosh α - respSign (twoPointLatentV y b) * Real.sinh α * dualWitnessJ r lam t := by
  rw [twoPointFactorF_def, dualWitnessJ_twoPointLatentA, respSign_twoPointLatentV]; ring

/-- Radon–Nikodym density of $P_{1, X}$ with respect to $P_{0, X}$, equal to
$F_\alpha(a, b)\,\frac{\cosh(s(a) + \alpha b)}{\cosh(s(a))}$ on `twoPointVec r a b` and `1` outside
`Set.range (Function.uncurry (twoPointVec r))`. -/
noncomputable def twoPointCovariateDensity (r : ℕ) (lam α : ℝ)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) : ℝ := by
  classical exact 1 + ∑ ab : (Fin (2 * r + 1) → Bool) × Bool,
    if x = twoPointVec r ab.1 ab.2 then twoPointFactorF r lam α ab.1 ab.2 *
      Real.cosh (twoPointScaleSum lam ab.1 + α * respSign ab.2) /
      Real.cosh (twoPointScaleSum lam ab.1) - 1 else 0
@[simp] lemma twoPointCovariateDensity_twoPointVec (r : ℕ) (lam α : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    twoPointCovariateDensity r lam α (twoPointVec r a b) = twoPointFactorF r lam α a b *
      Real.cosh (twoPointScaleSum lam a + α * respSign b) / Real.cosh (twoPointScaleSum lam a) := by
  classical unfold twoPointCovariateDensity
  rw [Finset.sum_eq_single (a, b) (fun ab' _ hne ↦ by
    split_ifs with h <;> [exact absurd (Prod.ext ((twoPointVec_eq_iff r).mp h).1.symm
      ((twoPointVec_eq_iff r).mp h).2.symm) hne; rfl])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp
lemma twoPointCovariateDensity_of_notMem_range (r : ℕ) (lam α : ℝ)
    {x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))}
    (hx : x ∉ Set.range (Function.uncurry (twoPointVec r))) :
    twoPointCovariateDensity r lam α x = 1 := by
  classical unfold twoPointCovariateDensity
  rw [Finset.sum_eq_zero fun ab _ ↦ by
    split_ifs with h <;> [exact absurd ⟨ab, h.symm⟩ hx; rfl], add_zero]
@[fun_prop] lemma measurable_twoPointCovariateDensity (r : ℕ) (lam α : ℝ) :
    Measurable (twoPointCovariateDensity r lam α) := by
  classical unfold twoPointCovariateDensity
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun _ _ ↦
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)

/-- Alternative marginal covariate distribution $P_{1, X}$. -/
noncomputable def twoPointCovariateLaw1 (r : ℕ) (lam α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) := (twoPointCovariateLaw0 r lam).withDensity
  (fun x ↦ ENNReal.ofReal (twoPointCovariateDensity r lam α x))
lemma twoPointCovariateLaw1_def (r : ℕ) (lam α : ℝ) :
    twoPointCovariateLaw1 r lam α = (twoPointCovariateLaw0 r lam).withDensity
      (fun x ↦ ENNReal.ofReal (twoPointCovariateDensity r lam α x)) := rfl

/-- Alternative complete-data distribution $P_1 := P_{1, X} \otimes P_{Y \mid X; \theta_1}$. -/
noncomputable def twoPointCompleteLaw1 (r : ℕ) (lam α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool) :=
  completeLaw (twoPointCovariateLaw1 r lam α) (twoPointTheta1 r lam α)
lemma twoPointCompleteLaw1_def (r : ℕ) (lam α : ℝ) : twoPointCompleteLaw1 r lam α =
    completeLaw (twoPointCovariateLaw1 r lam α) (twoPointTheta1 r lam α) := rfl

/-- Complete-data likelihood ratio $L_\alpha(x, y)$, equal on `(twoPointVec r a b, y)` to
$\exp(\alpha y b)\,F_\alpha(a, b)$ and `1` outside the range of `twoPointVec r`. -/
noncomputable def twoPointCompleteLikelihoodRatio (r : ℕ) (lam α : ℝ)
    (xy : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool) : ℝ := by
  classical exact 1 + ∑ ab : (Fin (2 * r + 1) → Bool) × Bool,
    if xy.1 = twoPointVec r ab.1 ab.2 then
      Real.exp (α * respSign xy.2 * respSign ab.2) * twoPointFactorF r lam α ab.1 ab.2 - 1 else 0
@[simp] lemma twoPointCompleteLikelihoodRatio_twoPointVec (r : ℕ) (lam α : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b y : Bool) :
    twoPointCompleteLikelihoodRatio r lam α (twoPointVec r a b, y) =
      Real.exp (α * respSign y * respSign b) * twoPointFactorF r lam α a b := by
  classical unfold twoPointCompleteLikelihoodRatio
  rw [Finset.sum_eq_single (a, b) (fun ab' _ hne ↦ by
    split_ifs with h <;> [exact absurd (Prod.ext ((twoPointVec_eq_iff r).mp h).1.symm
      ((twoPointVec_eq_iff r).mp h).2.symm) hne; rfl])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp
lemma twoPointCompleteLikelihoodRatio_latent (r : ℕ) (lam α : ℝ) (v y : Bool)
    (t : Fin (2 * r + 1) → Bool) : twoPointCompleteLikelihoodRatio r lam α
        (twoPointVec r (twoPointLatentA y t) (twoPointLatentV y v), y) =
      Real.exp (α * respSign v) *
        (Real.cosh α - respSign v * Real.sinh α * dualWitnessJ r lam t) := by
  rw [twoPointCompleteLikelihoodRatio_twoPointVec, twoPointFactorF_twoPointLatentA,
    twoPointLatentV_involutive, mul_assoc α, ← respSign_twoPointLatentV, twoPointLatentV_involutive]
lemma twoPointCompleteLikelihoodRatio_of_notMem_range (r : ℕ) (lam α : ℝ)
    {xy : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool}
    (hx : xy.1 ∉ Set.range (Function.uncurry (twoPointVec r))) :
    twoPointCompleteLikelihoodRatio r lam α xy = 1 := by
  classical unfold twoPointCompleteLikelihoodRatio
  rw [Finset.sum_eq_zero fun ab _ ↦ by
    split_ifs with h <;> [exact absurd ⟨ab, h.symm⟩ hx; rfl], add_zero]
@[fun_prop] lemma measurable_twoPointCompleteLikelihoodRatio (r : ℕ) (lam α : ℝ) :
    Measurable (twoPointCompleteLikelihoodRatio r lam α) := by
  classical unfold twoPointCompleteLikelihoodRatio
  have hy : Measurable fun xy : ESpace r × Bool ↦ respSign xy.2 :=
    (Measurable.of_discrete : Measurable respSign).comp measurable_snd
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun ab _ ↦ Measurable.ite
    ((measurableSet_singleton (twoPointVec r ab.1 ab.2)).preimage measurable_fst)
    (((Real.continuous_exp.measurable.comp ((measurable_const.mul hy).mul_const _)).mul
      measurable_const).sub measurable_const) measurable_const)

/-- Sufficient analytic condition ensuring $\alpha |J_{r, \lambda}(t)| \le 1 / 2$ uniformly. -/
lemma mul_abs_dualWitnessJ_le_half_of_sinh_bound (r : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hbound : α * (2 + 1 / Real.sinh lam ^ 2) ^ (((2 * r + 1 : ℕ) : ℝ) / 2) ≤ 1 / 2)
    (t : Fin (2 * r + 1) → Bool) : α * |dualWitnessJ r lam t| ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (abs_dualWitnessJ_le r hlam t) hα).trans hbound

private lemma sinh_le_mul_cosh_of_nonneg {α : ℝ} (hα : 0 ≤ α) : Real.sinh α ≤ α * Real.cosh α := by
  let g : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hd : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := fun x ↦
    (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by ring)
  have h0 : g 0 ≤ g α := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd x).deriv]
      exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hα hα
  dsimp [g] at h0; linarith [Real.sinh_zero]

/-- Strict positivity lower bound $F_\alpha(a, b) \ge \frac{1}{2} \cosh(\alpha)$. -/
theorem half_mul_cosh_le_twoPointFactorF (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    (1 / 2) * Real.cosh α ≤ twoPointFactorF r lam α a b := by
  rw [twoPointFactorF_def]
  have hprod_le : respSign b * Real.sinh α * dualWitnessJ r lam a ≤
      Real.sinh α * |dualWitnessJ r lam a| := (le_abs_self _).trans_eq
    (by rw [abs_mul, abs_mul, abs_respSign, one_mul, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hα)])
  have h1 : Real.sinh α * |dualWitnessJ r lam a| ≤ (1 / 2) * Real.cosh α :=
    (mul_le_mul_of_nonneg_right (sinh_le_mul_cosh_of_nonneg hα) (abs_nonneg _)).trans
      (by nlinarith [hJ a, Real.cosh_pos α])
  linarith
theorem twoPointFactorF_pos (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) : 0 < twoPointFactorF r lam α a b :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.cosh_pos α))
    (half_mul_cosh_le_twoPointFactorF r hα hJ a b)
/-- Strict positivity of `twoPointCovariateDensity r lam α x` everywhere on Euclidean space. -/
theorem twoPointCovariateDensity_pos (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) : 0 < twoPointCovariateDensity r lam α x := by
  by_cases hx : x ∈ Set.range (Function.uncurry (twoPointVec r))
  · rcases hx with ⟨⟨a, b⟩, rfl⟩; dsimp only [Function.uncurry]
    rw [twoPointCovariateDensity_twoPointVec]
    exact div_pos (mul_pos (twoPointFactorF_pos r hα hJ a b) (Real.cosh_pos _)) (Real.cosh_pos _)
  · rw [twoPointCovariateDensity_of_notMem_range r lam α hx]; exact zero_lt_one
theorem twoPointCompleteLikelihoodRatio_pos (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (xy : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool) :
    0 < twoPointCompleteLikelihoodRatio r lam α xy := by
  by_cases hx : xy.1 ∈ Set.range (Function.uncurry (twoPointVec r))
  · rcases xy with ⟨x, y⟩; rcases hx with ⟨⟨a, b⟩, rfl⟩; dsimp only [Function.uncurry]
    rw [twoPointCompleteLikelihoodRatio_twoPointVec]
    exact mul_pos (Real.exp_pos _) (twoPointFactorF_pos r hα hJ a b)
  · rw [twoPointCompleteLikelihoodRatio_of_notMem_range r lam α hx]; exact zero_lt_one

lemma integral_latent_likelihood_eq_one (r : ℕ) {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    (∫ q, Real.exp (α * respSign q.1) *
        (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2)
      ∂(twoPointNullLatentLaw r lam)) = 1 := by
  rw [show (fun q : LatentTriple r ↦ Real.exp (α * respSign q.1) *
        (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2)) =
      fun q ↦ (Real.cosh α * Real.exp (α * respSign q.1)) * (1 : ℝ) * (1 : ℝ) -
        (Real.sinh α * (respSign q.1 * Real.exp (α * respSign q.1))) * (1 : ℝ) *
          dualWitnessJ r lam q.2.2 by funext q; ring,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_twoPointNullLatentLaw_prod r lam (fun v ↦ Real.cosh α * Real.exp (α * respSign v))
      (fun _ ↦ 1) (fun _ ↦ 1), integral_twoPointNullLatentLaw_prod r lam
      (fun v ↦ Real.sinh α * (respSign v * Real.exp (α * respSign v))) (fun _ ↦ 1)
      (dualWitnessJ r lam), integral_const_mul, integral_const_mul,
    integral_exp_mul_respSign_twoPointUnifBool, integral_respSign_mul_exp_twoPointUnifBool,
    integral_dualWitnessJ_eq_one r hlam.ne']
  simp only [integral_const, probReal_univ, one_smul, mul_one, ← sq]
  exact Real.cosh_sq_sub_sinh_sq α
/-- Unit null expectation of the complete-data likelihood ratio $L_\alpha(X, Y)$. -/
theorem integral_twoPointCompleteLikelihoodRatio_eq_one (r : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) :
    (∫ xy, twoPointCompleteLikelihoodRatio r lam α xy ∂(twoPointCompleteLaw0 r lam)) = 1 := by
  rw [twoPointCompleteLaw0_def, integral_map Measurable.of_discrete.aemeasurable
    (measurable_twoPointCompleteLikelihoodRatio r lam α).aestronglyMeasurable,
    integral_twoPointNullLatentLaw_swapV]
  simp_rw [twoPointCompleteLikelihoodRatio_latent]; exact integral_latent_likelihood_eq_one r hlam α

private lemma integral_logisticKernel_theta1_mul_density (r : ℕ) (lam α : ℝ)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) (h : Bool → ℝ) :
    twoPointCovariateDensity r lam α (twoPointVec r a b) *
        (∫ y, h y ∂(logisticKernel (twoPointTheta1 r lam α) (twoPointVec r a b))) =
      ∫ y, twoPointCompleteLikelihoodRatio r lam α (twoPointVec r a b, y) * h y
        ∂(logisticKernel (twoPointTheta0 r lam) (twoPointVec r a b)) := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul, twoPointCovariateDensity_twoPointVec,
    twoPointCompleteLikelihoodRatio_twoPointVec,
    logisticKernel_real_singleton_eq_exp_div_two_mul_cosh, mul_div_assoc,
    half_inner_twoPointVec_twoPointTheta0, half_inner_twoPointVec_twoPointTheta1]
  rw [show respSign y * (twoPointScaleSum lam a + α * respSign b) =
      respSign y * twoPointScaleSum lam a + α * respSign y * respSign b by ring, Real.exp_add]
  field_simp [(Real.cosh_pos (twoPointScaleSum lam a)).ne',
    (Real.cosh_pos (twoPointScaleSum lam a + α * respSign b)).ne']

/-- Unit expectation $\mathbb{E}_{0, X}[\mathrm{d}P_{1, X} / \mathrm{d}P_{0, X}] = 1$. -/
theorem integral_twoPointCovariateDensity_eq_one (r : ℕ) {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    (∫ x, twoPointCovariateDensity r lam α x ∂(twoPointCovariateLaw0 r lam)) = 1 := by
  have hint : Integrable (twoPointCompleteLikelihoodRatio r lam α)
      (twoPointCovariateLaw0 r lam ⊗ₘ logisticKernel (twoPointTheta0 r lam)) := by
    rw [← completeLaw_def, ← twoPointCompleteLaw0_eq_completeLaw, twoPointCompleteLaw0_def]
    exact (integrable_map_measure
      (measurable_twoPointCompleteLikelihoodRatio r lam α).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  have hae : (fun x ↦ twoPointCovariateDensity r lam α x) =ᵐ[twoPointCovariateLaw0 r lam]
      fun x ↦ ∫ y, twoPointCompleteLikelihoodRatio r lam α (x, y)
        ∂(logisticKernel (twoPointTheta0 r lam) x) := by
    rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
    refine measure_mono_null ?_ (measure_compl_range_twoPointCovariateLaw0 r lam)
    rintro x hx ⟨⟨a, b⟩, rfl⟩; dsimp only [Function.uncurry] at hx
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
    exact hx (by simpa only [integral_const, probReal_univ, one_smul, mul_one] using
      integral_logisticKernel_theta1_mul_density r lam α a b (fun _ ↦ 1))
  rw [integral_congr_ae hae, ← Measure.integral_compProd hint, ← completeLaw_def,
    ← twoPointCompleteLaw0_eq_completeLaw]
  exact integral_twoPointCompleteLikelihoodRatio_eq_one r hlam α

/-- Under `0 < lam`, `0 ≤ α`, and `∀ t, α * |dualWitnessJ r lam t| ≤ 1 / 2`,
`twoPointCovariateLaw1 r lam α` is a valid probability measure. -/
theorem isProbabilityMeasure_twoPointCovariateLaw1 (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    IsProbabilityMeasure (twoPointCovariateLaw1 r lam α) := by
  refine ⟨?_⟩
  have hint : Integrable (twoPointCovariateDensity r lam α) (twoPointCovariateLaw0 r lam) := by
    rw [twoPointCovariateLaw0_def]
    exact (integrable_map_measure (measurable_twoPointCovariateDensity r lam α).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  rw [twoPointCovariateLaw1_def, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ (twoPointCovariateDensity_pos r hα hJ x).le),
    integral_twoPointCovariateDensity_eq_one r hlam α, ENNReal.ofReal_one]

/-- Absolute continuity $P_{1, X} \ll P_{0, X}$ of the alternative covariate law. -/
theorem twoPointCovariateLaw1_absolutelyContinuous (r : ℕ) (lam α : ℝ) :
    twoPointCovariateLaw1 r lam α ≪ twoPointCovariateLaw0 r lam := by
  rw [twoPointCovariateLaw1_def]; exact withDensity_absolutelyContinuous _ _
/-- Under `twoPointCovariateLaw1 r lam α`, covariates have unit Euclidean norm almost surely. -/
theorem ae_norm_twoPointCovariateLaw1_eq_one (r : ℕ) (lam α : ℝ) :
    ∀ᵐ x ∂(twoPointCovariateLaw1 r lam α), ‖x‖ = 1 :=
  (twoPointCovariateLaw1_absolutelyContinuous r lam α).ae_le
    (ae_norm_twoPointCovariateLaw0_eq_one r lam)
/-- Almost-everywhere Radon–Nikodym derivative of $P_{1, X}$ with respect to $P_{0, X}$. -/
theorem rnDeriv_twoPointCovariateLaw1_ae (r : ℕ) (lam α : ℝ) :
    (twoPointCovariateLaw1 r lam α).rnDeriv (twoPointCovariateLaw0 r lam) =ᵐ[
      twoPointCovariateLaw0 r lam] fun x ↦ ENNReal.ofReal (twoPointCovariateDensity r lam α x) := by
  rw [twoPointCovariateLaw1_def]; exact Measure.rnDeriv_withDensity (twoPointCovariateLaw0 r lam)
    (measurable_twoPointCovariateDensity r lam α).ennreal_ofReal

private lemma toReal_rnDeriv_withDensity_of_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : α → ℝ} (hf : Measurable f)
    {x : α} (hμ : 0 < μ.real {x}) (hfx : 0 ≤ f x) :
    ((μ.withDensity (fun y ↦ ENNReal.ofReal (f y))).rnDeriv μ x).toReal = f x := by
  have hpt : (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))).rnDeriv μ x = ENNReal.ofReal (f x) := by
    by_contra hne; have h0 : μ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hne)
      (Measure.rnDeriv_withDensity μ hf.ennreal_ofReal); simp [measureReal_def, h0] at hμ
  rw [hpt, ENNReal.toReal_ofReal hfx]
/-- Exact evaluation of $\frac{\mathrm{d}P_{1, X}}{\mathrm{d}P_{0, X}}(x(a, b))$. -/
theorem toReal_rnDeriv_twoPointCovariateLaw1 (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    ((twoPointCovariateLaw1 r lam α).rnDeriv (twoPointCovariateLaw0 r lam)
        (twoPointVec r a b)).toReal = twoPointFactorF r lam α a b *
      Real.cosh (twoPointScaleSum lam a + α * respSign b) / Real.cosh (twoPointScaleSum lam a) := by
  have hc1 := Real.cosh_pos lam; have hc2 := Real.cosh_pos (twoPointScaleSum lam a)
  rw [twoPointCovariateLaw1_def, toReal_rnDeriv_withDensity_of_pos
    (measurable_twoPointCovariateDensity r lam α)
    (by rw [twoPointCovariateLaw0_real_singleton]; positivity)
    (twoPointCovariateDensity_pos r hα hJ _).le, twoPointCovariateDensity_twoPointVec]
/-- `twoPointCompleteLaw1 r lam α` is a well-specified logistic model under `twoPointTheta1`. -/
theorem isWellSpecifiedLogistic_twoPointCompleteLaw1 (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    IsWellSpecifiedLogistic (twoPointTheta1 r lam α) (twoPointCompleteLaw1 r lam α) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
  rw [twoPointCompleteLaw1_def]; exact isWellSpecifiedLogistic_completeLaw _ _

/-- `twoPointCompleteLaw1 r lam α` equals `twoPointCompleteLaw0 r lam` weighted by
`twoPointCompleteLikelihoodRatio r lam α`. -/
theorem twoPointCompleteLaw1_eq_withDensity (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    twoPointCompleteLaw1 r lam α = (twoPointCompleteLaw0 r lam).withDensity
      (fun xy ↦ ENNReal.ofReal (twoPointCompleteLikelihoodRatio r lam α xy)) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ; refine Measure.ext fun s hs ↦ ?_
  rw [twoPointCompleteLaw1_def, completeLaw_def, Measure.compProd_apply hs,
    twoPointCovariateLaw1_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_twoPointCovariateDensity r lam α).ennreal_ofReal
      (Kernel.measurable_kernel_prodMk_left hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, twoPointCompleteLaw0_eq_completeLaw,
    completeLaw_def, Measure.lintegral_compProd
      ((measurable_twoPointCompleteLikelihoodRatio r lam α).ennreal_ofReal.indicator hs)]
  refine lintegral_congr_ae ?_; rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
  refine measure_mono_null ?_ (measure_compl_range_twoPointCovariateLaw0 r lam)
  rintro x hx ⟨⟨a, b⟩, rfl⟩; dsimp only [Function.uncurry] at hx
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.mul_apply] at hx; refine hx ?_
  have hid := integral_logisticKernel_theta1_mul_density r lam α a b
    (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) (twoPointVec r a b, y))
  have hlhs : ENNReal.ofReal (twoPointCovariateDensity r lam α (twoPointVec r a b)) *
        (logisticKernel (twoPointTheta1 r lam α) (twoPointVec r a b))
          (Prod.mk (twoPointVec r a b) ⁻¹' s) =
      ENNReal.ofReal (twoPointCovariateDensity r lam α (twoPointVec r a b) *
        ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) (twoPointVec r a b, y)
          ∂(logisticKernel (twoPointTheta1 r lam α) (twoPointVec r a b))) := by
    rw [ENNReal.ofReal_mul (twoPointCovariateDensity_pos r hα hJ _).le]; congr 1
    rw [show (fun y : Bool ↦ s.indicator (fun _ ↦ (1 : ℝ)) (twoPointVec r a b, y)) =
        (Prod.mk (twoPointVec r a b) ⁻¹' s).indicator 1 by
          funext y; by_cases hy : (twoPointVec r a b, y) ∈ s <;> simp [hy],
      integral_indicator_one MeasurableSet.of_discrete, ofReal_measureReal (measure_ne_top _ _)]
  rw [hlhs, lintegral_congr (fun y : Bool ↦ by
      by_cases hy : (twoPointVec r a b, y) ∈ s <;> simp [hy] :
      ∀ y : Bool, s.indicator (fun xy ↦ ENNReal.ofReal (twoPointCompleteLikelihoodRatio r lam α xy))
        (twoPointVec r a b, y) = ENNReal.ofReal
          (twoPointCompleteLikelihoodRatio r lam α (twoPointVec r a b, y) *
            s.indicator (fun _ ↦ (1 : ℝ)) (twoPointVec r a b, y))),
    ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun y ↦ mul_nonneg (twoPointCompleteLikelihoodRatio_pos r hα hJ _).le
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)), hid]
/-- Absolute continuity $P_1 \ll P_0$ of the alternative complete-data law. -/
theorem twoPointCompleteLaw1_absolutelyContinuous (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    twoPointCompleteLaw1 r lam α ≪ twoPointCompleteLaw0 r lam := by
  rw [twoPointCompleteLaw1_eq_withDensity r hlam hα hJ]; exact withDensity_absolutelyContinuous _ _
/-- Exact evaluation of $\frac{\mathrm{d}P_1}{\mathrm{d}P_0}(x(a, b), y)$. -/
theorem toReal_rnDeriv_twoPointCompleteLaw1 (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (a : Fin (2 * r + 1) → Bool) (b y : Bool) :
    ((twoPointCompleteLaw1 r lam α).rnDeriv (twoPointCompleteLaw0 r lam)
        (twoPointVec r a b, y)).toReal =
      Real.exp (α * respSign y * respSign b) * twoPointFactorF r lam α a b := by
  have hc1 := Real.cosh_pos lam
  rw [twoPointCompleteLaw1_eq_withDensity r hlam hα hJ, toReal_rnDeriv_withDensity_of_pos
    (measurable_twoPointCompleteLikelihoodRatio r lam α)
    (by rw [twoPointCompleteLaw0_real_singleton]; positivity)
    (twoPointCompleteLikelihoodRatio_pos r hα hJ _).le, twoPointCompleteLikelihoodRatio_twoPointVec]
/-- Bochner integral transfer from `twoPointCompleteLaw1` to `twoPointCompleteLaw0`. -/
theorem integral_twoPointCompleteLaw1_eq (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (g : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1)) × Bool → ℝ) :
    (∫ xy, g xy ∂(twoPointCompleteLaw1 r lam α)) =
      ∫ xy, twoPointCompleteLikelihoodRatio r lam α xy * g xy ∂(twoPointCompleteLaw0 r lam) := by
  rw [twoPointCompleteLaw1_eq_withDensity r hlam hα hJ,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_twoPointCompleteLikelihoodRatio r lam α).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun xy ↦ by
    simp [smul_eq_mul, ENNReal.toReal_ofReal (twoPointCompleteLikelihoodRatio_pos r hα hJ xy).le])

end Papers.arxiv_2610_07292
