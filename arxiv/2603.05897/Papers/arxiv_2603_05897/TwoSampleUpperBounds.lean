module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.UpperBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sample Local $k$-NN Excess-Risk Bounds

Formalization under standard Lean axioms of the two-sample / multi-source local $k$-NN
regression estimator and four-region pointwise risk decomposition from Section 4.2 and
Appendix A.6 (`\label{th.rates.local.k.two.sample.proof}`) of Petr Zamolodtchikov's preprint
*A Minimax Theory of Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».twoSampleLocalKNN`,
  `Papers.«arxiv-2603.05897».measurable_uncurry_twoSampleLocalKNN`,
  `Papers.«arxiv-2603.05897».integrable_sq_twoSampleLocalKNN_sub`: two-sample plug-in local $k$-NN
  regression estimator, joint measurability, and sample-wise $L^2(Q)$ integrability.
* `Papers.«arxiv-2603.05897».multiSourceRateENNReal`,
  `Papers.«arxiv-2603.05897».multiSourceRate`: extended-real and real multi-source minimax rates
  for $(P_1, P_2, Q)$ generalizing `minimaxRate`.
* `Papers.«arxiv-2603.05897».constTwoSampleK`, `Papers.«arxiv-2603.05897».constTwoSampleDelta`,
  `Papers.«arxiv-2603.05897».constTwoSampleGamma`,
  `Papers.«arxiv-2603.05897».constTwoSampleTheta`,
  `Papers.«arxiv-2603.05897».constTwoSampleWedge`,
  `Papers.«arxiv-2603.05897».constTwoSampleAccel`,
  `Papers.«arxiv-2603.05897».constTwoSampleOut`: explicit non-asymptotic rate constants.
* `Papers.«arxiv-2603.05897».twoSample_pointwise_bounds`: four-region pointwise excess-risk
  bounds for `twoSampleLocalKNN` on the high-probability good event.

## Source correspondence

From `main.tex`: Section 3.1 (multi-source remark at line 462),
Section 4.2 (`\label{eq.two.sample.local.knn}`), and Appendix A.6
(`\label{eq.two.sample.local.knn.appendix}` and `\label{th.rates.local.k.two.sample.proof}`).

## Source notes

* `\label{th.rates.local.k.two.sample.proof}` (`main.tex:1639-1680, 1805-1826`): ceiling bounds
  $\lceil u \rceil \le 2 u$ on $k_P(x), k_Q(x), \ell$ contribute explicit powers of $2$ in
  $K_P, K_Q$, $C_{\Gamma_P}, C_{\Gamma_Q}$, and the low-density upper bound on $\widehat q$
  (`main.tex:1667`) carries the floor $\max(C_q \theta / c_1, 1)$ rather than $a \theta / c_1$;
  all constants are tracked explicitly here and absorbed into `constTwoSampleOut`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

/-! ### 1. Two-sample local $k$-NN estimator, measurability, and support lemmas -/

section EstimatorAndSupport

/-- Two-sample / multi-source plug-in local `(k₁, k₂)`-NN regression estimator from Section 4.2
and Appendix A.6 (`main.tex:1544-1551`), using `knnDensityEst` with `ℓ₁, ℓ₂` and
`logArg = log (n * m)`. -/
@[expose] noncomputable def twoSampleLocalKNN {d : ℕ} (n m ℓ₁ ℓ₂ : ℕ) (β κ₁ κ₂ : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  twoSampleKNN
    (localKNbr n (Real.log ((n : ℝ) * m)) β κ₁ (knnDensityEst n ℓ₁ X₁))
    (localKNbr m (Real.log ((n : ℝ) * m)) β κ₂ (knnDensityEst m ℓ₂ X₂))
    X₁ Y₁ X₂ Y₂ x

/-- Definitional unfolding of `twoSampleLocalKNN`. -/
lemma twoSampleLocalKNN_def {d : ℕ} (n m ℓ₁ ℓ₂ : ℕ) (β κ₁ κ₂ : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ Y₁ X₂ Y₂ x =
      twoSampleKNN
        (localKNbr n (Real.log ((n : ℝ) * m)) β κ₁ (knnDensityEst n ℓ₁ X₁))
        (localKNbr m (Real.log ((n : ℝ) * m)) β κ₂ (knnDensityEst m ℓ₂ X₂))
        X₁ Y₁ X₂ Y₂ x := rfl

/-- Joint measurability of `((X₁, Y₁), (X₂, Y₂), x) ↦ twoSampleLocalKNN ... x`. -/
theorem measurable_uncurry_twoSampleLocalKNN {d n m ℓ₁ ℓ₂ : ℕ} (β κ₁ κ₂ : ℝ) :
    Measurable (fun p :
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  simp_rw [twoSampleLocalKNN_def]
  exact measurable_uncurry_twoSampleKNN
    (fun X₁ x ↦ localKNbr n (Real.log ((n : ℝ) * m)) β κ₁ (knnDensityEst n ℓ₁ X₁) x)
    (fun X₂ x ↦ localKNbr m (Real.log ((n : ℝ) * m)) β κ₂ (knnDensityEst m ℓ₂ X₂) x)
    (measurable_uncurry_localKNbr _ β κ₁) (measurable_uncurry_localKNbr _ β κ₂)
    (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ min_le_left _ _)

/-- Sample-wise `L^2(Q)` integrability of `(twoSampleLocalKNN ... x - f_star x)^2`. -/
theorem integrable_sq_twoSampleLocalKNN_sub {d n m ℓ₁ ℓ₂ : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (β κ₁ κ₂ : ℝ)
    (X₁ : Fin n → EuclideanSpace ℝ (Fin d)) (Y₁ : Fin n → ℝ)
    (X₂ : Fin m → EuclideanSpace ℝ (Fin d)) (Y₂ : Fin m → ℝ)
    {L : ℝ} (hβ : 0 < β) {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f_star ∈ holderBall d L β) :
    Integrable (fun x ↦
      (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ Y₁ X₂ Y₂ x - f_star x) ^ 2) Q := by
  simp_rw [twoSampleLocalKNN_def]
  exact integrable_sq_twoSampleKNN_sub
    (fun X₁' ↦ localKNbr n (Real.log ((n : ℝ) * m)) β κ₁ (knnDensityEst n ℓ₁ X₁'))
    (fun X₂' ↦ localKNbr m (Real.log ((n : ℝ) * m)) β κ₂ (knnDensityEst m ℓ₂ X₂'))
    (measurable_uncurry_localKNbr _ β κ₁) (measurable_uncurry_localKNbr _ β κ₂)
    (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ min_le_left _ _) X₁ Y₁ X₂ Y₂ hβ hf

/-- If `transferFn P Q γ < ⊤` for some `γ > 0`, `P ∈ InLocalMassClass D θ`, and `Q ≪ volume`,
then `Q P.supportᶜ = 0`. -/
theorem measure_compl_support_eq_zero_of_transferFn_lt_top {d : ℕ} {D θ γ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) (hγ : 0 < γ) (hfin : transferFn P Q γ < ⊤) :
    Q P.supportᶜ = 0 := by
  by_contra hne
  have hpos : 0 < Q P.supportᶜ := pos_iff_ne_zero.mpr hne
  have hle : ⊤ * Q P.supportᶜ ≤ transferFn P Q γ := by
    rw [transferFn_eq_lintegral_localDensity hP hQ γ, ← setLIntegral_const]
    refine (setLIntegral_mono' P.isOpen_compl_support.measurableSet fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [localDensity_eq_zero_of_notMem_support hP hx, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.top_rpow_of_pos hγ]
  rw [ENNReal.top_mul hpos.ne'] at hle
  exact (top_le_iff.mp hle).not_lt hfin

/-- If `0 < integrabilityIndex P Q`, `P ∈ InLocalMassClass D θ`, and `Q ≪ volume`,
then `Q P.supportᶜ = 0`. -/
theorem measure_compl_support_eq_zero_of_zero_lt_integrabilityIndex {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) (hlt : 0 < integrabilityIndex P Q) :
    Q P.supportᶜ = 0 := by
  have hlt' : ENNReal.ofReal 0 < integrabilityIndex P Q := by simpa using hlt
  obtain ⟨γ', hfin, hγ'_pos⟩ := (ofReal_lt_integrabilityIndex_iff le_rfl).mp hlt'
  exact measure_compl_support_eq_zero_of_transferFn_lt_top hP hQ hγ'_pos hfin

/-- Extended-real multi-source convergence rate for source distributions `(P₁, P₂)` and target
distribution `Q`. Specializes definitionally to `minimaxRateENNReal` when `P₁ = P, P₂ = Q`. -/
@[expose] noncomputable def multiSourceRateENNReal {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) : ℝ≥0∞ :=
  let rBeta := smoothnessRate d β
  let logTerm := Real.log ((n : ℝ) * m)
  if isAccelRegime rBeta γ s n m then
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    transferFn P₁ Q γ ^ a * transferFn P₂ Q s ^ b *
      ENNReal.ofReal (logTerm / n) ^ (γ * a) *
      ENNReal.ofReal (logTerm / m) ^ (s * b)
  else
    min
      (transferFn P₁ Q (min γ rBeta) * ENNReal.ofReal (logTerm / n) ^ (min γ rBeta))
      (transferFn P₂ Q (min s rBeta) * ENNReal.ofReal (logTerm / m) ^ (min s rBeta))

/-- Definitional unfolding of `multiSourceRateENNReal`. -/
lemma multiSourceRateENNReal_def {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) :
    multiSourceRateENNReal P₁ P₂ Q β γ s n m =
      let rBeta := smoothnessRate d β
      let logTerm := Real.log ((n : ℝ) * m)
      if isAccelRegime rBeta γ s n m then
        let a := (rBeta - s) / (γ - s)
        let b := (γ - rBeta) / (γ - s)
        transferFn P₁ Q γ ^ a * transferFn P₂ Q s ^ b *
          ENNReal.ofReal (logTerm / n) ^ (γ * a) *
          ENNReal.ofReal (logTerm / m) ^ (s * b)
      else
        min
          (transferFn P₁ Q (min γ rBeta) * ENNReal.ofReal (logTerm / n) ^ (min γ rBeta))
          (transferFn P₂ Q (min s rBeta) * ENNReal.ofReal (logTerm / m) ^ (min s rBeta)) := rfl

/-- Specialization of `multiSourceRateENNReal` at `(P, Q, Q)` equals `minimaxRateENNReal P Q`. -/
@[simp]
lemma multiSourceRateENNReal_self {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) :
    multiSourceRateENNReal P Q Q β γ s n m = minimaxRateENNReal P Q β γ s n m := rfl

/-- Real-valued multi-source convergence rate, guarded to `0` unless `2 ≤ n * m`. -/
@[expose] noncomputable def multiSourceRate {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) : ℝ :=
  if 2 ≤ n * m then (multiSourceRateENNReal P₁ P₂ Q β γ s n m).toReal else 0

/-- Definitional unfolding of `multiSourceRate`. -/
lemma multiSourceRate_def {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) :
    multiSourceRate P₁ P₂ Q β γ s n m =
      if 2 ≤ n * m then (multiSourceRateENNReal P₁ P₂ Q β γ s n m).toReal else 0 := rfl

/-- Specialization of `multiSourceRate` at `(P, Q, Q)` equals `minimaxRate P Q`. -/
@[simp]
lemma multiSourceRate_self {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) :
    multiSourceRate P Q Q β γ s n m = minimaxRate P Q β γ s n m := rfl

/-- Nonnegativity of `multiSourceRate`. -/
lemma multiSourceRate_nonneg {d : ℕ}
    (P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))) (β γ s : ℝ) (n m : ℕ) :
    0 ≤ multiSourceRate P₁ P₂ Q β γ s n m := by
  rw [multiSourceRate_def]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Explicit real formula for `multiSourceRate` in the acceleration regime when `2 ≤ n * m`. -/
theorem multiSourceRate_of_isAccelRegime {d : ℕ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))} {β γ s : ℝ} {n m : ℕ} (hnm : 2 ≤ n * m)
    (hacc : isAccelRegime (smoothnessRate d β) γ s n m) :
    let rBeta := smoothnessRate d β
    let logTerm := Real.log ((n : ℝ) * m)
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    multiSourceRate P₁ P₂ Q β γ s n m =
      (transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b *
        (logTerm / n) ^ (γ * a) * (logTerm / m) ^ (s * b) := by
  dsimp only
  have hlog := log_mul_div_pos hnm
  rw [multiSourceRate_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h),
    multiSourceRateENNReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hacc h)]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hlog.1.le, ENNReal.toReal_ofReal hlog.2.le]

/-- Explicit real formula for `multiSourceRate` in the wedge regime when `2 ≤ n * m` and both
transfer-function factors are finite. -/
theorem multiSourceRate_of_not_isAccelRegime {d : ℕ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))} {β γ s : ℝ} {n m : ℕ} (hnm : 2 ≤ n * m)
    (hnot : ¬ isAccelRegime (smoothnessRate d β) γ s n m)
    (hP₁ : transferFn P₁ Q (min γ (smoothnessRate d β)) < ⊤)
    (hP₂ : transferFn P₂ Q (min s (smoothnessRate d β)) < ⊤) :
    let rBeta := smoothnessRate d β
    let logTerm := Real.log ((n : ℝ) * m)
    multiSourceRate P₁ P₂ Q β γ s n m =
      min
        ((transferFn P₁ Q (min γ rBeta)).toReal * (logTerm / n) ^ (min γ rBeta))
        ((transferFn P₂ Q (min s rBeta)).toReal * (logTerm / m) ^ (min s rBeta)) := by
  dsimp only
  have hlog := log_mul_div_pos hnm
  rw [multiSourceRate_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h),
    multiSourceRateENNReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have h1_ne : transferFn P₁ Q (min γ (smoothnessRate d β)) *
      ENNReal.ofReal (Real.log ((n : ℝ) * m) / n) ^ (min γ (smoothnessRate d β)) ≠ ⊤ :=
    ENNReal.mul_ne_top hP₁.ne
      (ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr hlog.1) ENNReal.ofReal_ne_top)
  have h2_ne : transferFn P₂ Q (min s (smoothnessRate d β)) *
      ENNReal.ofReal (Real.log ((n : ℝ) * m) / m) ^ (min s (smoothnessRate d β)) ≠ ⊤ :=
    ENNReal.mul_ne_top hP₂.ne
      (ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr hlog.2) ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_min h1_ne h2_ne]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hlog.1.le, ENNReal.toReal_ofReal hlog.2.le]

end EstimatorAndSupport

/-! ### 2. Explicit two-sample constants and pointwise 4-region risk bounds -/

section ConstantsAndPointwise

/-- Bias multiplier `K(κ) = (2 * κ)^((2β+d)/d) * (S_τ * θ / c₁)^(2β/d)` for plug-in local
$k$-NN regression (`main.tex:1640`, retaining the $2^{(2\beta+d)/d}$ ceiling factor). -/
@[expose] noncomputable def constTwoSampleK (d : ℕ) (θ β τ κ : ℝ) : ℝ :=
  (2 * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
    (constS d θ τ * θ / constC1) ^ (2 * β / (d : ℝ))

/-- Definitional unfolding of `constTwoSampleK`. -/
lemma constTwoSampleK_def (d : ℕ) (θ β τ κ : ℝ) :
    constTwoSampleK d θ β τ κ =
      (2 * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
        (constS d θ τ * θ / constC1) ^ (2 * β / (d : ℝ)) := rfl

/-- Nonnegativity of `constTwoSampleK`. -/
lemma constTwoSampleK_nonneg (d : ℕ) {θ β τ κ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (hκ : 0 < κ) :
    0 ≤ constTwoSampleK d θ β τ κ := by
  rw [constTwoSampleK_def]
  have hS := constS_pos d hθ hτ
  have hc1 := constC1_pos_lt_one.1
  positivity

/-- Auxiliary low-density neighbor multiplier `M(κ)` for `Γ₁` / `Γ₂`. -/
@[expose] noncomputable def constTwoSampleLowM (d : ℕ) (θ β τ κ : ℝ) : ℝ :=
  max (κ * (2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^ smoothnessRate d β) 1

/-- Definitional unfolding of `constTwoSampleLowM`. -/
lemma constTwoSampleLowM_def (d : ℕ) (θ β τ κ : ℝ) :
    constTwoSampleLowM d θ β τ κ =
      max (κ * (2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^
        smoothnessRate d β) 1 := rfl

/-- `1 ≤ constTwoSampleLowM d θ β τ κ`. -/
lemma one_le_constTwoSampleLowM (d : ℕ) (θ β τ κ : ℝ) :
    1 ≤ constTwoSampleLowM d θ β τ κ :=
  le_max_right _ _

/-- Bulk-region pointwise constant `C_Δ`. -/
@[expose] noncomputable def constTwoSampleDelta (d : ℕ) (θ α ν L β τ κ₁ κ₂ : ℝ) : ℝ :=
  (2 * constNoiseC d α ν τ +
      8 * L ^ 2 * (constTwoSampleK d θ β τ κ₁ + constTwoSampleK d θ β τ κ₂)) *
    constS d θ τ ^ smoothnessRate d β

/-- Definitional unfolding of `constTwoSampleDelta`. -/
lemma constTwoSampleDelta_def (d : ℕ) (θ α ν L β τ κ₁ κ₂ : ℝ) :
    constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ =
      (2 * constNoiseC d α ν τ +
          8 * L ^ 2 * (constTwoSampleK d θ β τ κ₁ + constTwoSampleK d θ β τ κ₂)) *
        constS d θ τ ^ smoothnessRate d β := rfl

/-- Nonnegativity of `constTwoSampleDelta`. -/
lemma constTwoSampleDelta_nonneg (d : ℕ) {θ α ν L β τ κ₁ κ₂ : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    0 ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ := by
  rw [constTwoSampleDelta_def]
  have hCτ := constNoiseC_nonneg d α ν τ
  have hS := constS_pos d hθ hτ
  have hK₁ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₁
  have hK₂ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₂
  positivity

/-- Mixed-region pointwise constant `C_Γ(κ₁, κ₂)`. -/
@[expose] noncomputable def constTwoSampleGamma (d : ℕ) (θ α ν L β τ κ₁ κ₂ : ℝ) : ℝ :=
  (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
      16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂) *
    constS d θ τ ^ smoothnessRate d β / κ₁

/-- Definitional unfolding of `constTwoSampleGamma`. -/
lemma constTwoSampleGamma_def (d : ℕ) (θ α ν L β τ κ₁ κ₂ : ℝ) :
    constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ =
      (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
          16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂) *
        constS d θ τ ^ smoothnessRate d β / κ₁ := rfl

/-- Nonnegativity of `constTwoSampleGamma`. -/
lemma constTwoSampleGamma_nonneg (d : ℕ) {θ α ν L β τ κ₁ κ₂ : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hκ₁ : 0 < κ₁) :
    0 ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ := by
  rw [constTwoSampleGamma_def]
  have hCτ := constNoiseC_nonneg d α ν τ
  have hS := constS_pos d hθ hτ
  have hK₁ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₁
  have hM := le_trans zero_le_one (one_le_constTwoSampleLowM d θ β τ κ₂)
  positivity

/-- Low-density region pointwise constant `C_Θ = 8 * L ^ 2 + C_τ`. -/
@[expose] noncomputable def constTwoSampleTheta (d : ℕ) (α ν L τ : ℝ) : ℝ :=
  8 * L ^ 2 + constNoiseC d α ν τ

/-- Definitional unfolding of `constTwoSampleTheta`. -/
lemma constTwoSampleTheta_def (d : ℕ) (α ν L τ : ℝ) :
    constTwoSampleTheta d α ν L τ = 8 * L ^ 2 + constNoiseC d α ν τ := rfl

/-- Nonnegativity of `constTwoSampleTheta`. -/
lemma constTwoSampleTheta_nonneg (d : ℕ) (α ν L τ : ℝ) :
    0 ≤ constTwoSampleTheta d α ν L τ := by
  rw [constTwoSampleTheta_def]
  have hCτ := constNoiseC_nonneg d α ν τ
  positivity

/-- Positivity of `constTwoSampleTheta` when `0 < α` or `0 < ν` and `0 < τ`. -/
lemma constTwoSampleTheta_pos (d : ℕ) {α ν L τ : ℝ} (hα : 0 ≤ α)
    (hpos : 0 < ν ∨ 0 < α) (hτ : 0 < τ) :
    0 < constTwoSampleTheta d α ν L τ := by
  rw [constTwoSampleTheta_def]
  have hCτ := constNoiseC_pos d hα hpos hτ
  positivity

/-- Unified wedge-regime outer constant depending only on `(d, θ, L, α, ν, β, τ, κ₁, κ₂)`. -/
@[expose] noncomputable def constTwoSampleWedge (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) : ℝ :=
  let rBeta := smoothnessRate d β
  let C₁ := constThresh d θ β τ κ₁
  let C₂ := constThresh d θ β τ κ₂
  let V_τ := constV d τ
  constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹ +
    constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (1 + (2 * C₂ * V_τ) ^ rBeta) +
    constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (1 + (2 * C₁ * V_τ) ^ rBeta) +
    constTwoSampleTheta d α ν L τ * max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta)

/-- Definitional unfolding of `constTwoSampleWedge`. -/
lemma constTwoSampleWedge_def (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) :
    constTwoSampleWedge d θ L α ν β τ κ₁ κ₂ =
      let rBeta := smoothnessRate d β
      let C₁ := constThresh d θ β τ κ₁
      let C₂ := constThresh d θ β τ κ₂
      let V_τ := constV d τ
      constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹ +
        constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (1 + (2 * C₂ * V_τ) ^ rBeta) +
        constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (1 + (2 * C₁ * V_τ) ^ rBeta) +
        constTwoSampleTheta d α ν L τ * max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) :=
  rfl

/-- Unified acceleration-regime outer constant depending only on `(d, θ, L, α, ν, β, τ, κ₁, κ₂)`.
-/
@[expose] noncomputable def constTwoSampleAccel (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) : ℝ :=
  let rBeta := smoothnessRate d β
  let C₁ := constThresh d θ β τ κ₁
  let C₂ := constThresh d θ β τ κ₂
  let V_τ := constV d τ
  constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) +
    constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta +
    constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta +
    constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta)

/-- Definitional unfolding of `constTwoSampleAccel`. -/
lemma constTwoSampleAccel_def (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) :
    constTwoSampleAccel d θ L α ν β τ κ₁ κ₂ =
      let rBeta := smoothnessRate d β
      let C₁ := constThresh d θ β τ κ₁
      let C₂ := constThresh d θ β τ κ₂
      let V_τ := constV d τ
      constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) +
        constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta +
        constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta +
        constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) := rfl

/-- Combined outer constant for `th_rates_local_k_two_sample_at`, independent of
`(P₁, P₂, Q, γ, s, n, m, ℓ₁, ℓ₂, f_star)`. -/
@[expose] noncomputable def constTwoSampleOut (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) : ℝ :=
  max (constTwoSampleWedge d θ L α ν β τ κ₁ κ₂) (constTwoSampleAccel d θ L α ν β τ κ₁ κ₂)

/-- Definitional unfolding of `constTwoSampleOut`. -/
lemma constTwoSampleOut_def (d : ℕ) (θ L α ν β τ κ₁ κ₂ : ℝ) :
    constTwoSampleOut d θ L α ν β τ κ₁ κ₂ =
      max (constTwoSampleWedge d θ L α ν β τ κ₁ κ₂)
        (constTwoSampleAccel d θ L α ν β τ κ₁ κ₂) := rfl

/-- Positivity of `constTwoSampleOut` under `1 ≤ θ`, `0 < τ`, `0 < κ₁`, `0 < κ₂`, `0 < α`. -/
lemma constTwoSampleOut_pos (d : ℕ) {θ L α ν β τ κ₁ κ₂ : ℝ}
    (hθ : 1 ≤ θ) (hτ : 0 < τ) (hβ : 0 ≤ β) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hα : 0 < α) :
    0 < constTwoSampleOut d θ L α ν β τ κ₁ κ₂ := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hrBeta_nn : 0 ≤ smoothnessRate d β := smoothnessRate_nonneg hβ
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hC₁_ge : 1 ≤ constThresh d θ β τ κ₁ := (one_le_constS_and_constThresh d hθ hτ).2
  have hC₂_ge : 1 ≤ constThresh d θ β τ κ₂ := (one_le_constS_and_constThresh d hθ hτ).2
  have hDelta := constTwoSampleDelta_nonneg d (L := L) (α := α) (ν := ν) (β := β) hθ_pos hτ hκ₁ hκ₂
  have hG₁ := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₂)
    hθ_pos hτ hκ₁
  have hG₂ := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₁)
    hθ_pos hτ hκ₂
  have hTheta := constTwoSampleTheta_pos d (L := L) (ν := ν) hα.le (Or.inr hα) hτ
  have h2C₁V : 1 ≤ 2 * constThresh d θ β τ κ₁ * constV d τ := by nlinarith
  have h2C₂V : 1 ≤ 2 * constThresh d θ β τ κ₂ * constV d τ := by nlinarith
  have hpow₁ : 1 ≤ (2 * constThresh d θ β τ κ₁ * constV d τ) ^ smoothnessRate d β :=
    Real.one_le_rpow h2C₁V hrBeta_nn
  have hpow₂ : 1 ≤ (2 * constThresh d θ β τ κ₂ * constV d τ) ^ smoothnessRate d β :=
    Real.one_le_rpow h2C₂V hrBeta_nn
  have hwedge_pos : 0 < constTwoSampleWedge d θ L α ν β τ κ₁ κ₂ := by
    rw [constTwoSampleWedge_def]
    have ht1 : 0 ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹ :=
      mul_nonneg hDelta (le_trans (by positivity) (le_max_left _ _))
    have ht2 : 0 ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ *
        (1 + (2 * constThresh d θ β τ κ₂ * constV d τ) ^ smoothnessRate d β) :=
      mul_nonneg hG₁ (by linarith)
    have ht3 : 0 ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ *
        (1 + (2 * constThresh d θ β τ κ₁ * constV d τ) ^ smoothnessRate d β) :=
      mul_nonneg hG₂ (by linarith)
    have ht4 : 0 < constTwoSampleTheta d α ν L τ *
        max ((2 * constThresh d θ β τ κ₁ * constV d τ) ^ smoothnessRate d β)
          ((2 * constThresh d θ β τ κ₂ * constV d τ) ^ smoothnessRate d β) :=
      mul_pos hTheta (lt_of_lt_of_le zero_lt_one (hpow₁.trans (le_max_left _ _)))
    linarith
  exact lt_of_lt_of_le hwedge_pos (le_max_left _ _)

private lemma plug_in_high_density_bias_variance {d n ℓ : ℕ} (hd : 1 ≤ d)
    {D θ τ β L κ logArg : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hτ : 0 < τ) (hβ : 0 < β) (_hL : 0 ≤ L) (hκ : 0 < κ) (hlog_ge : 1 ≤ logArg)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hL_ev : X ∈ lowerRadiusEvent d n ℓ P) (hU_ev : X ∈ upperRadiusEvent d n ℓ P τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hxΔ : x ∈ highDensityLevel (localDensity hP) n (constThresh d θ β τ κ) ℓ)
    (hinc : logArg ≤ κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * knnDensityEst n ℓ X x) ^ (2 * β / (2 * β + (d : ℝ))) ∧
        κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * knnDensityEst n ℓ X x) ^ (2 * β / (2 * β + (d : ℝ))) ≤ (n : ℝ) ∧
        localKNbr n logArg β κ (knnDensityEst n ℓ X) x =
          Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((n : ℝ) * knnDensityEst n ℓ X x) ^ (2 * β / (2 * β + (d : ℝ))))) :
    let k := localKNbr n logArg β κ (knnDensityEst n ℓ X)
    let rBeta := smoothnessRate d β
    let S_τ := constS d θ τ
    (0 < localDensity hP x) ∧
      (κ / S_τ ^ rBeta) * ((n : ℝ) * localDensity hP x / logArg) ^ rBeta ≤
        (k x : ℝ) / logArg ∧
      (k x : ℝ) * (8 * L ^ 2 * (S_τ * (k x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
        (2 * β / (d : ℝ))) ≤ 8 * L ^ 2 * constTwoSampleK d θ β τ κ * logArg := by
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hn1 : 1 ≤ n := hℓ1.trans hℓn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hC_pos : 0 < constThresh d θ β τ κ := constThresh_pos d β κ hθ hτ
  have hlog_pos : 0 < logArg := lt_of_lt_of_le zero_lt_one hlog_ge
  have hpx_pos : 0 < localDensity hP x :=
    lt_of_lt_of_le (div_pos (mul_pos hC_pos hℓ_pos) hn_pos) hxΔ
  obtain ⟨hcS, hcC2, _, _⟩ := constThresh_components d θ β τ κ
  have hx_two := highDensityLevel_subset_of_le (localDensity hP) n (max_le hcS hcC2) ℓ hxΔ
  obtain ⟨h_lo_ratio, h_hi_ratio⟩ :=
    lem_density_ratio_twoSided hd hP hℓ1 hℓn hτ hL_ev hU_ev hx_two
  have hpHat_lo : (constS d θ τ)⁻¹ * localDensity hP x ≤ knnDensityEst n ℓ X x := by
    have := mul_le_mul_of_nonneg_right h_lo_ratio hpx_pos.le
    rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
  have hpHat_hi : knnDensityEst n ℓ X x ≤ (θ / constC1) * localDensity hP x := by
    have := mul_le_mul_of_nonneg_right h_hi_ratio hpx_pos.le
    rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
  let rBeta := smoothnessRate d β
  let S_τ := constS d θ τ
  let u := κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
    ((n : ℝ) * knnDensityEst n ℓ X x) ^ (2 * β / (2 * β + (d : ℝ)))
  have hu_ge1 : 1 ≤ u := hlog_ge.trans hinc.1
  have hk_eq : localKNbr n logArg β κ (knnDensityEst n ℓ X) x = Nat.ceil u := hinc.2.2
  have hk_ge_u : u ≤ (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) := by
    rw [hk_eq]; exact Nat.le_ceil u
  have hk_le_2u : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ≤ 2 * u := by
    rw [hk_eq]; exact nat_ceil_le_two_mul hu_ge1
  have hexp_sum : (d : ℝ) / (2 * β + (d : ℝ)) + rBeta = 1 := by
    dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hv_pos.ne']; ring
  have hk_div_ge : (κ / S_τ ^ rBeta) * ((n : ℝ) * localDensity hP x / logArg) ^ rBeta ≤
      (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) / logArg := by
    have hnp_lo : (n : ℝ) * (S_τ⁻¹ * localDensity hP x) ≤ (n : ℝ) * knnDensityEst n ℓ X x :=
      mul_le_mul_of_nonneg_left hpHat_lo hn_pos.le
    have hrpow_lo : ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta ≤
        ((n : ℝ) * knnDensityEst n ℓ X x) ^ rBeta :=
      Real.rpow_le_rpow (by positivity) hnp_lo (smoothnessRate_pos hβ).le
    have hu_eq : κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
        ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta / logArg =
        (κ / S_τ ^ rBeta) * ((n : ℝ) * localDensity hP x / logArg) ^ rBeta := by
      have hlog_div : logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) / logArg =
          (logArg ^ rBeta)⁻¹ := by
        have h1 : logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) * logArg ^ rBeta = logArg := by
          rw [← Real.rpow_add hlog_pos, hexp_sum, Real.rpow_one]
        field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hlog_pos rBeta).ne']
        linarith
      rw [Real.mul_rpow hn_pos.le (by positivity), Real.mul_rpow (by positivity) hpx_pos.le,
        Real.inv_rpow hS_pos.le, Real.div_rpow (mul_nonneg hn_pos.le hpx_pos.le) hlog_pos.le,
        Real.mul_rpow hn_pos.le hpx_pos.le]
      calc κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((n : ℝ) ^ rBeta * ((S_τ ^ rBeta)⁻¹ * localDensity hP x ^ rBeta)) / logArg
          = (κ / S_τ ^ rBeta) * ((n : ℝ) ^ rBeta * localDensity hP x ^ rBeta) *
              (logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) / logArg) := by ring
        _ = (κ / S_τ ^ rBeta) * ((n : ℝ) ^ rBeta * localDensity hP x ^ rBeta) *
              (logArg ^ rBeta)⁻¹ := by rw [hlog_div]
        _ = (κ / S_τ ^ rBeta) * ((n : ℝ) ^ rBeta * localDensity hP x ^ rBeta / logArg ^ rBeta) := by
              ring
    rw [← hu_eq]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    exact (mul_le_mul_of_nonneg_left hrpow_lo (by positivity)).trans hk_ge_u
  have hbias_le : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
        (8 * L ^ 2 * (S_τ * (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) /
          ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ))) ≤
      8 * L ^ 2 * constTwoSampleK d θ β τ κ * logArg := by
    have hnp_hi : (n : ℝ) * knnDensityEst n ℓ X x ≤ (n : ℝ) * ((θ / constC1) * localDensity hP x) :=
      mul_le_mul_of_nonneg_left hpHat_hi hn_pos.le
    have hrpow_hi : ((n : ℝ) * knnDensityEst n ℓ X x) ^ rBeta ≤
        ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta :=
      Real.rpow_le_rpow (mul_nonneg hn_pos.le (knnDensityEst_nonneg n ℓ X x)) hnp_hi
        (smoothnessRate_pos hβ).le
    have hk_le' : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ≤
        2 * κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta := by
      calc (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ≤ 2 * u := hk_le_2u
        _ ≤ 2 * (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_hi (by positivity))
              zero_le_two
        _ = _ := by ring
    have hexp_k : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^
          ((2 * β + (d : ℝ)) / (d : ℝ)) ≤
        (2 * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * logArg *
          ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ (2 * β / (d : ℝ)) := by
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le' (by positivity :
        0 ≤ (2 * β + (d : ℝ)) / (d : ℝ))
      have he1 : (d : ℝ) / (2 * β + (d : ℝ)) * ((2 * β + (d : ℝ)) / (d : ℝ)) = 1 := by
        field_simp [hd_pos.ne', hv_pos.ne']
      have he2 : rBeta * ((2 * β + (d : ℝ)) / (d : ℝ)) = 2 * β / (d : ℝ) := by
        dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hd_pos.ne', hv_pos.ne']
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
        ← Real.rpow_mul hlog_pos.le, ← Real.rpow_mul (by positivity),
        he1, he2, Real.rpow_one] at hp
      exact hp
    have hk_pow_split : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
          (S_τ * (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) /
            ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ)) =
        S_τ ^ (2 * β / (d : ℝ)) *
          (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) /
          ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) := by
      have h1 : (1 : ℝ) + 2 * β / (d : ℝ) = (2 * β + (d : ℝ)) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      have hk_nn : 0 ≤ (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) := Nat.cast_nonneg _
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hS_pos.le hk_nn]
      have hprod : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
          (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ (2 * β / (d : ℝ)) =
          (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) := by
        by_cases hk0 : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) = 0
        · have hne1 : 2 * β / (d : ℝ) ≠ 0 := by positivity
          have hne2 : (2 * β + (d : ℝ)) / (d : ℝ) ≠ 0 := by positivity
          simp [hk0, hne1, hne2]
        · have hk_pos' : 0 < (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) :=
            lt_of_le_of_ne hk_nn (Ne.symm hk0)
          nth_rw 1 [← Real.rpow_one (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ)]
          rw [← Real.rpow_add hk_pos', h1]
      calc (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
            (S_τ ^ (2 * β / (d : ℝ)) *
              (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ (2 * β / (d : ℝ)) /
              ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)))
          = S_τ ^ (2 * β / (d : ℝ)) *
              ((localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
                (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ (2 * β / (d : ℝ))) /
              ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) := by ring
        _ = S_τ ^ (2 * β / (d : ℝ)) *
              (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) /
              ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) := by rw [hprod]
    have hcore : (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
          (S_τ * (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) /
            ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ)) ≤
        constTwoSampleK d θ β τ κ * logArg := by
      rw [hk_pow_split]
      calc S_τ ^ (2 * β / (d : ℝ)) *
              (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) /
              ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ))
          ≤ S_τ ^ (2 * β / (d : ℝ)) *
              ((2 * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * logArg *
                ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ (2 * β / (d : ℝ))) /
              ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_k (by positivity)) (by positivity)
        _ = constTwoSampleK d θ β τ κ * logArg := by
            have hmul1 :
                ((θ / constC1) * ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ)) =
                  (θ / constC1) ^ (2 * β / (d : ℝ)) *
                    ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) :=
              Real.mul_rpow (by positivity) (by positivity)
            have hmul2 : (S_τ * (θ / constC1)) ^ (2 * β / (d : ℝ)) =
                S_τ ^ (2 * β / (d : ℝ)) * (θ / constC1) ^ (2 * β / (d : ℝ)) :=
              Real.mul_rpow hS_pos.le (by positivity)
            rw [show (n : ℝ) * ((θ / constC1) * localDensity hP x) =
                (θ / constC1) * ((n : ℝ) * localDensity hP x) by ring, hmul1,
              constTwoSampleK_def, show S_τ * θ / constC1 = S_τ * (θ / constC1) by ring, hmul2]
            have hnp_ne : ((n : ℝ) * localDensity hP x) ^ (2 * β / (d : ℝ)) ≠ 0 :=
              (Real.rpow_pos_of_pos (mul_pos hn_pos hpx_pos) _).ne'
            field_simp [hnp_ne]
    calc (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
          (8 * L ^ 2 * (S_τ * (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) /
            ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ)))
        = 8 * L ^ 2 * ((localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) *
            (S_τ * (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) /
              ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ))) := by ring
      _ ≤ 8 * L ^ 2 * (constTwoSampleK d θ β τ κ * logArg) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = 8 * L ^ 2 * constTwoSampleK d θ β τ κ * logArg := by ring
  exact ⟨hpx_pos, hk_div_ge, hbias_le⟩

private lemma plug_in_low_density_k_le {d n ℓ : ℕ} (hd : 1 ≤ d)
    {D θ τ β κ logArg : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hτ : 0 < τ) (hβ : 0 < β) (hκ : 0 < κ) (hlog_ge : 1 ≤ logArg)
    (hℓ_lo : constV d τ * logArg ≤ (ℓ : ℝ)) (hℓ_le_2V : (ℓ : ℝ) ≤ 2 * constV d τ * logArg)
    (hℓn : ℓ ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hL_ev : X ∈ lowerRadiusEvent d n ℓ P)
    {x : EuclideanSpace ℝ (Fin d)} (hx_supp : x ∈ P.support)
    (hxΔc : x ∉ highDensityLevel (localDensity hP) n (constThresh d θ β τ κ) ℓ) :
    (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ) ≤
      2 * constTwoSampleLowM d θ β τ κ * logArg := by
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hC_pos : 0 < constThresh d θ β τ κ := constThresh_pos d β κ hθ hτ
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hlog_pos : 0 < logArg := lt_of_lt_of_le zero_lt_one hlog_ge
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge).trans hℓ_lo
    exact_mod_cast this
  have hn1 : 1 ≤ n := hℓ1.trans hℓn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hv_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hexp_sum : (d : ℝ) / (2 * β + (d : ℝ)) + smoothnessRate d β = 1 := by
    rw [smoothnessRate_def]; field_simp [hv_pos.ne']; ring
  have hx_le : localDensity hP x ≤ constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ) := by
    rw [mem_highDensityLevel_iff, not_le] at hxΔc
    exact hxΔc.le
  have hpHat_le : knnDensityEst n ℓ X x ≤
      max (constThresh d θ β τ κ * θ / constC1) 1 * ((ℓ : ℝ) / (n : ℝ)) :=
    knnDensityEst_le_of_low_density hd hP hℓ1 hℓn hC_pos hL_ev hx_supp hx_le
  have hnp_le : (n : ℝ) * knnDensityEst n ℓ X x ≤
      2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ * logArg := by
    calc (n : ℝ) * knnDensityEst n ℓ X x
        ≤ (n : ℝ) * (max (constThresh d θ β τ κ * θ / constC1) 1 * ((ℓ : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpHat_le hn_pos.le
      _ = max (constThresh d θ β τ κ * θ / constC1) 1 * (ℓ : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ max (constThresh d θ β τ κ * θ / constC1) 1 * (2 * constV d τ * logArg) :=
          mul_le_mul_of_nonneg_left hℓ_le_2V (le_trans zero_le_one (le_max_right _ _))
      _ = 2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ * logArg := by ring
  let rBeta := smoothnessRate d β
  have hrBeta_nn : 0 ≤ rBeta := (smoothnessRate_pos hβ).le
  have hnp_rpow : ((n : ℝ) * knnDensityEst n ℓ X x) ^ rBeta ≤
      (2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^ rBeta * logArg ^ rBeta := by
    rw [← Real.mul_rpow (by positivity) hlog_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hn_pos.le (knnDensityEst_nonneg n ℓ X x)) hnp_le hrBeta_nn
  let u := κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
    ((n : ℝ) * knnDensityEst n ℓ X x) ^ rBeta
  have hu_le : u ≤ constTwoSampleLowM d θ β τ κ * logArg := by
    calc u ≤ κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^ rBeta *
            logArg ^ rBeta) :=
          mul_le_mul_of_nonneg_left hnp_rpow (by positivity)
      _ = (κ * (2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^ rBeta) *
            (logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) * logArg ^ rBeta) := by ring
      _ = (κ * (2 * max (constThresh d θ β τ κ * θ / constC1) 1 * constV d τ) ^ rBeta) *
            logArg := by rw [← Real.rpow_add hlog_pos, hexp_sum, Real.rpow_one]
      _ ≤ constTwoSampleLowM d θ β τ κ * logArg :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
  have hk_le_ceil : localKNbr n logArg β κ (knnDensityEst n ℓ X) x ≤
      Nat.ceil (max u logArg) := by
    rw [localKNbr_def]
    refine (min_le_right _ _).trans ?_
    exact max_le (Nat.ceil_mono (le_max_left _ _)) (Nat.ceil_mono (le_max_right _ _))
  have hmax_ge1 : 1 ≤ max u logArg := hlog_ge.trans (le_max_right _ _)
  have hmax_le : max u logArg ≤ constTwoSampleLowM d θ β τ κ * logArg :=
    max_le hu_le (le_mul_of_one_le_left hlog_pos.le (one_le_constTwoSampleLowM d θ β τ κ))
  calc (localKNbr n logArg β κ (knnDensityEst n ℓ X) x : ℝ)
      ≤ (Nat.ceil (max u logArg) : ℝ) := by exact_mod_cast hk_le_ceil
    _ ≤ 2 * max u logArg := nat_ceil_le_two_mul hmax_ge1
    _ ≤ 2 * (constTwoSampleLowM d θ β τ κ * logArg) := mul_le_mul_of_nonneg_left hmax_le zero_le_two
    _ = 2 * constTwoSampleLowM d θ β τ κ * logArg := by ring

/-- Pointwise squared-error bounds on the four regions `Δ₁ ∩ Δ₂`, `Δ₁ ∩ Δ₂ᶜ`, `Δ₁ᶜ ∩ Δ₂`,
and `Δ₁ᶜ ∩ Δ₂ᶜ` on the combined good event for `twoSampleLocalKNN`. -/
theorem twoSample_pointwise_bounds {Ω : Type*} {d n m ℓ₁ ℓ₂ : ℕ} (hd : 1 ≤ d)
    {D θ α ν L β τ κ₁ κ₂ logArg : ℝ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂)
    (hn3 : 3 ≤ n) (hm3 : 3 ≤ m) (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hlog_eq : logArg = Real.log ((n : ℝ) * m)) (hlog_ge : 1 ≤ logArg)
    (hℓ₁_lo : constV d τ * logArg ≤ (ℓ₁ : ℝ)) (hℓ₁_2V : (ℓ₁ : ℝ) ≤ 2 * constV d τ * logArg)
    (hℓ₁n : ℓ₁ ≤ n)
    (hℓ₂_lo : constV d τ * logArg ≤ (ℓ₂ : ℝ)) (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * constV d τ * logArg)
    (hℓ₂m : ℓ₂ ≤ m)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y₁ : Fin n → Ω → ℝ}
    {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y₂ : Fin m → Ω → ℝ} {ω : Ω}
    (hL₁ : (fun i ↦ X₁ i ω) ∈ lowerRadiusEvent d n ℓ₁ P₁)
    (hU₁ : (fun i ↦ X₁ i ω) ∈ upperRadiusEvent d n ℓ₁ P₁ τ)
    (hU₁_all : (fun i ↦ X₁ i ω) ∈ upperRadiusEventAll d n P₁ τ)
    (hV₁ : ω ∈ varNoiseEvent α ν τ
      (fun X' x ↦ localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ X') x) X₁ f_star Y₁)
    (hL₂ : (fun j ↦ X₂ j ω) ∈ lowerRadiusEvent d m ℓ₂ P₂)
    (hU₂ : (fun j ↦ X₂ j ω) ∈ upperRadiusEvent d m ℓ₂ P₂ τ)
    (hU₂_all : (fun j ↦ X₂ j ω) ∈ upperRadiusEventAll d m P₂ τ)
    (hV₂ : ω ∈ varNoiseEvent α ν τ
      (fun X' x ↦ localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ X') x) X₂ f_star Y₂)
    (hΔ₁_sub : highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁ ⊆
      varHighDensitySet (localDensity hP₁) n (constS d θ τ)
        (localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ (fun i ↦ X₁ i ω))))
    (hΔ₂_sub : highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂ ⊆
      varHighDensitySet (localDensity hP₂) m (constS d θ τ)
        (localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ (fun j ↦ X₂ j ω))))
    (hinc₁ : ∀ x ∈ highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁,
      logArg ≤ κ₁ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * knnDensityEst n ℓ₁ (fun i ↦ X₁ i ω) x) ^ (2 * β / (2 * β + (d : ℝ))) ∧
        κ₁ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * knnDensityEst n ℓ₁ (fun i ↦ X₁ i ω) x) ^ (2 * β / (2 * β + (d : ℝ))) ≤
            (n : ℝ) ∧
        localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ (fun i ↦ X₁ i ω)) x =
          Nat.ceil (κ₁ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((n : ℝ) * knnDensityEst n ℓ₁ (fun i ↦ X₁ i ω) x) ^ (2 * β / (2 * β + (d : ℝ)))))
    (hinc₂ : ∀ x ∈ highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂,
      logArg ≤ κ₂ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((m : ℝ) * knnDensityEst m ℓ₂ (fun j ↦ X₂ j ω) x) ^ (2 * β / (2 * β + (d : ℝ))) ∧
        κ₂ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((m : ℝ) * knnDensityEst m ℓ₂ (fun j ↦ X₂ j ω) x) ^ (2 * β / (2 * β + (d : ℝ))) ≤
            (m : ℝ) ∧
        localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ (fun j ↦ X₂ j ω)) x =
          Nat.ceil (κ₂ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((m : ℝ) * knnDensityEst m ℓ₂ (fun j ↦ X₂ j ω) x) ^ (2 * β / (2 * β + (d : ℝ))))) :
    let Δ₁ := highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁
    let Δ₂ := highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂
    let rBeta := smoothnessRate d β
    let err : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂
        (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x - f_star x) ^ 2
    (∀ x ∈ Δ₁ ∩ Δ₂,
      err x ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
        min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
          (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta))) ∧
    (∀ x ∈ Δ₁ ∩ Δ₂ᶜ, x ∈ P₂.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
        ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) ∧
    (∀ x ∈ Δ₁ᶜ ∩ Δ₂, x ∈ P₁.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * logArg ^ rBeta *
        ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) ∧
    (∀ x ∈ Δ₁ᶜ ∩ Δ₂ᶜ, err x ≤ constTwoSampleTheta d α ν L τ) := by
  classical
  have hθ := hP₁.theta_pos
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hCτ_nn : 0 ≤ constNoiseC d α ν τ := constNoiseC_nonneg d α ν τ
  have hlog_pos : 0 < logArg := lt_of_lt_of_le zero_lt_one hlog_ge
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hℓ₁1 : 1 ≤ ℓ₁ := by
    have : (1 : ℝ) ≤ (ℓ₁ : ℝ) := (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge).trans hℓ₁_lo
    exact_mod_cast this
  have hℓ₂1 : 1 ≤ ℓ₂ := by
    have : (1 : ℝ) ≤ (ℓ₂ : ℝ) := (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge).trans hℓ₂_lo
    exact_mod_cast this
  have hlog_n_le : Real.log (n : ℝ) ≤ logArg := by
    rw [hlog_eq]
    exact Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le (by exact_mod_cast hm1))
  have hlog_m_le : Real.log (m : ℝ) ≤ logArg := by
    rw [hlog_eq]
    exact Real.log_le_log hm_pos (le_mul_of_one_le_left hm_pos.le (by exact_mod_cast hn1))
  have hlogArg_ceil_n : Nat.ceil logArg ≤ n := by
    refine (Nat.ceil_mono (le_mul_of_one_le_left hlog_pos.le hV_ge)).trans ?_
    exact (Nat.ceil_le.mpr hℓ₁_lo).trans hℓ₁n
  have hlogArg_ceil_m : Nat.ceil logArg ≤ m := by
    refine (Nat.ceil_mono (le_mul_of_one_le_left hlog_pos.le hV_ge)).trans ?_
    exact (Nat.ceil_le.mpr hℓ₂_lo).trans hℓ₂m
  let X₁ω := fun i ↦ X₁ i ω
  let Y₁ω := fun i ↦ Y₁ i ω
  let X₂ω := fun j ↦ X₂ j ω
  let Y₂ω := fun j ↦ Y₂ j ω
  let k₁ := localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ X₁ω)
  let k₂ := localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ X₂ω)
  have hk₁_bds : ∀ x, Nat.ceil (Real.log (n : ℝ)) ≤ k₁ x ∧ k₁ x ≤ n := fun x ↦
    ⟨(Nat.ceil_mono hlog_n_le).trans (localKNbr_mem_Icc logArg β κ₁ _ hlogArg_ceil_n x).1,
      (localKNbr_mem_Icc logArg β κ₁ _ hlogArg_ceil_n x).2⟩
  have hk₂_bds : ∀ x, Nat.ceil (Real.log (m : ℝ)) ≤ k₂ x ∧ k₂ x ≤ m := fun x ↦
    ⟨(Nat.ceil_mono hlog_m_le).trans (localKNbr_mem_Icc logArg β κ₂ _ hlogArg_ceil_m x).1,
      (localKNbr_mem_Icc logArg β κ₂ _ hlogArg_ceil_m x).2⟩
  have hk₁_ge_log : ∀ x, logArg ≤ (k₁ x : ℝ) := fun x ↦
    (Nat.le_ceil logArg).trans
      (by exact_mod_cast (localKNbr_mem_Icc logArg β κ₁ _ hlogArg_ceil_n x).1)
  have hk₂_ge_log : ∀ x, logArg ≤ (k₂ x : ℝ) := fun x ↦
    (Nat.le_ceil logArg).trans
      (by exact_mod_cast (localKNbr_mem_Icc logArg β κ₂ _ hlogArg_ceil_m x).1)
  have hk₁_pos : ∀ x, 0 < (k₁ x : ℝ) := fun x ↦ hlog_pos.trans_le (hk₁_ge_log x)
  have hk₂_pos : ∀ x, 0 < (k₂ x : ℝ) := fun x ↦ hlog_pos.trans_le (hk₂_ge_log x)
  have hk_sum1 : ∀ x, 1 ≤ k₁ x + k₂ x := fun x ↦ by
    have h1 : 1 ≤ k₁ x := (Nat.one_le_ceil_iff.mpr hlog_pos).trans
      (localKNbr_mem_Icc logArg β κ₁ _ hlogArg_ceil_n x).1
    omega
  have hdec₁ := fun x ↦ prop_decomp_knn hd hn3 hP₁ hτ hβ hf
    (k := fun X' z ↦ localKNbr n logArg β κ₁ (knnDensityEst n ℓ₁ X') z)
    hk₁_bds hΔ₁_sub hU₁_all hV₁ x
  have hdec₂ := fun x ↦ prop_decomp_knn hd hm3 hP₂ hτ hβ hf
    (k := fun X' z ↦ localKNbr m logArg β κ₂ (knnDensityEst m ℓ₂ X') z)
    hk₂_bds hΔ₂_sub hU₂_all hV₂ x
  have herr_sub : ∀ x, (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2 ≤
      ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (nnRegEstimator k₁ X₁ Y₁ ω x - f_star x) ^ 2 +
        ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (nnRegEstimator k₂ X₂ Y₂ ω x - f_star x) ^ 2 := fun x ↦ by
    rw [twoSampleLocalKNN_def, ← hlog_eq]
    exact twoSampleKNN_sub_sq_le k₁ k₂ X₁ω Y₁ω X₂ω Y₂ω f_star (hk_sum1 x)
  have hvar_split : ∀ x,
      ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
        ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ)) =
      2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := fun x ↦ by
    have hk₁ne := (hk₁_pos x).ne'
    have hk₂ne := (hk₂_pos x).ne'
    have hlog_add : Real.log (n : ℝ) + Real.log (m : ℝ) = logArg := by
      rw [hlog_eq, Real.log_mul hn_pos.ne' hm_pos.ne']
    calc ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
            (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
          ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
            (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ))
        = 2 * constNoiseC d α ν τ * (Real.log (n : ℝ) + Real.log (m : ℝ)) /
            ((k₁ x : ℝ) + (k₂ x : ℝ)) := by field_simp [hk₁ne, hk₂ne]
      _ = 2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by rw [hlog_add]
  have hvar_mono : ∀ x,
      ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
        ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ)) ≤
      4 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := fun x ↦ by
    rw [hvar_split x]
    have hden_pos : 0 < (k₁ x : ℝ) + (k₂ x : ℝ) := add_pos (hk₁_pos x) (hk₂_pos x)
    exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hCτ_nn hlog_pos.le]) hden_pos.le
  let rBeta := smoothnessRate d β
  let S_τ := constS d θ τ
  refine ⟨fun x ⟨hx₁, hx₂⟩ ↦ ?_, fun x ⟨hx₁, hx₂⟩ hx₂_supp ↦ ?_,
      fun x ⟨hx₁, hx₂⟩ hx₁_supp ↦ ?_, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
  · have hd₁ := hdec₁ x
    have hd₂ := hdec₂ x
    simp only [hx₁, ↓reduceIte] at hd₁
    simp only [hx₂, ↓reduceIte] at hd₂
    obtain ⟨hpx_pos, hk₁_div_ge, hbias₁_le⟩ := plug_in_high_density_bias_variance hd hP₁ hτ hβ hL
      hκ₁ hlog_ge hℓ₁1 hℓ₁n hL₁ hU₁ hx₁ (hinc₁ x hx₁)
    obtain ⟨hqx_pos, hk₂_div_ge, hbias₂_le⟩ := plug_in_high_density_bias_variance hd hP₂ hτ hβ hL
      hκ₂ hlog_ge hℓ₂1 hℓ₂m hL₂ hU₂ hx₂ (hinc₂ x hx₂)
    have hden_pos : 0 < (k₁ x : ℝ) + (k₂ x : ℝ) := add_pos (hk₁_pos x) (hk₂_pos x)
    have hw₁ := div_nonneg (Nat.cast_nonneg (k₁ x)) hden_pos.le
    have hw₂ := div_nonneg (Nat.cast_nonneg (k₂ x)) hden_pos.le
    have hcomb := (herr_sub x).trans (add_le_add
      (mul_le_mul_of_nonneg_left hd₁ hw₁) (mul_le_mul_of_nonneg_left hd₂ hw₂))
    have hb₁ : ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ))) ≤
        8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      rw [show ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ))) =
          ((k₁ x : ℝ) * (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ)))) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hbias₁_le hden_pos.le
    have hb₂ : ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ))) ≤
        8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      rw [show ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ))) =
          ((k₂ x : ℝ) * (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ)))) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hbias₂_le hden_pos.le
    have h1 : (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2 ≤
        (2 * constNoiseC d α ν τ +
          8 * L ^ 2 * (constTwoSampleK d θ β τ κ₁ + constTwoSampleK d θ β τ κ₂)) /
          (((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg) := by
      calc (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2
          ≤ ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ) +
                  8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
                    (2 * β / (d : ℝ))) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ) +
                  8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
                    (2 * β / (d : ℝ))) := hcomb
        _ = (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ))) +
            (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
                  (2 * β / (d : ℝ))) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
                  (2 * β / (d : ℝ)))) := by ring
        _ ≤ 2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
            (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
              8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ))) := by
              rw [hvar_split x]; exact add_le_add le_rfl (add_le_add hb₁ hb₂)
        _ = (2 * constNoiseC d α ν τ +
              8 * L ^ 2 * (constTwoSampleK d θ β τ κ₁ + constTwoSampleK d θ β τ κ₂)) /
              (((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg) := by
            field_simp [hden_pos.ne', hlog_pos.ne']
    let lowSum : ℝ := (κ₁ / S_τ ^ rBeta) * ((n : ℝ) * localDensity hP₁ x / logArg) ^ rBeta +
      (κ₂ / S_τ ^ rBeta) * ((m : ℝ) * localDensity hP₂ x / logArg) ^ rBeta
    have hlowSum_pos : 0 < lowSum := by positivity
    have hlowSum_le : lowSum ≤ ((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg := by
      rw [add_div]; exact add_le_add hk₁_div_ge hk₂_div_ge
    have hnum_nn : 0 ≤ 2 * constNoiseC d α ν τ +
        8 * L ^ 2 * (constTwoSampleK d θ β τ κ₁ + constTwoSampleK d θ β τ κ₂) := by
      have hK₁ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₁
      have hK₂ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₂
      positivity
    have h2 : (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2 ≤
        constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ /
          (κ₁ * ((n : ℝ) * localDensity hP₁ x / logArg) ^ rBeta +
            κ₂ * ((m : ℝ) * localDensity hP₂ x / logArg) ^ rBeta) := by
      refine h1.trans ((div_le_div_of_nonneg_left hnum_nn hlowSum_pos hlowSum_le).trans_eq ?_)
      rw [constTwoSampleDelta_def]
      dsimp [lowSum, S_τ, rBeta]
      have hS_pow_ne : (constS d θ τ ^ smoothnessRate d β) ≠ 0 :=
        (Real.rpow_pos_of_pos hS_pos _).ne'
      field_simp [hS_pow_ne]
    have hA_pos : 0 < κ₁ * ((n : ℝ) * localDensity hP₁ x / logArg) ^ rBeta := by positivity
    have hB_pos : 0 < κ₂ * ((m : ℝ) * localDensity hP₂ x / logArg) ^ rBeta := by positivity
    have hmin_le :
        constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ /
            (κ₁ * ((n : ℝ) * localDensity hP₁ x / logArg) ^ rBeta +
              κ₂ * ((m : ℝ) * localDensity hP₂ x / logArg) ^ rBeta) ≤
          constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
            min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
              (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) := by
      have hDelta_nn := constTwoSampleDelta_nonneg d (L := L) (α := α) (ν := ν) (β := β)
        hθ hτ hκ₁ hκ₂
      have hr1 : 1 / (κ₁ * ((n : ℝ) * localDensity hP₁ x / logArg) ^ rBeta) =
          logArg ^ rBeta * (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) := by
        rw [Real.div_rpow (mul_nonneg hn_pos.le hpx_pos.le) hlog_pos.le,
          Real.rpow_neg (mul_nonneg hn_pos.le hpx_pos.le)]
        field_simp [hκ₁.ne', (Real.rpow_pos_of_pos (mul_pos hn_pos hpx_pos) rBeta).ne',
          (Real.rpow_pos_of_pos hlog_pos rBeta).ne']
      have hr2 : 1 / (κ₂ * ((m : ℝ) * localDensity hP₂ x / logArg) ^ rBeta) =
          logArg ^ rBeta * (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) := by
        rw [Real.div_rpow (mul_nonneg hm_pos.le hqx_pos.le) hlog_pos.le,
          Real.rpow_neg (mul_nonneg hm_pos.le hqx_pos.le)]
        field_simp [hκ₂.ne', (Real.rpow_pos_of_pos (mul_pos hm_pos hqx_pos) rBeta).ne',
          (Real.rpow_pos_of_pos hlog_pos rBeta).ne']
      rw [mul_assoc, mul_min_of_nonneg _ _ (Real.rpow_nonneg hlog_pos.le rBeta), ← hr1, ← hr2]
      rw [mul_min_of_nonneg _ _ hDelta_nn]
      refine le_min ?_ ?_
      · rw [mul_one_div]; exact div_le_div_of_nonneg_left hDelta_nn hA_pos (by linarith)
      · rw [mul_one_div]; exact div_le_div_of_nonneg_left hDelta_nn hB_pos (by linarith)
    exact h2.trans hmin_le
  · have hd₁ := hdec₁ x
    have hd₂ := hdec₂ x
    simp only [hx₁, ↓reduceIte] at hd₁
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₂)] at hd₂
    obtain ⟨hpx_pos, hk₁_div_ge, hbias₁_le⟩ := plug_in_high_density_bias_variance hd hP₁ hτ hβ hL
      hκ₁ hlog_ge hℓ₁1 hℓ₁n hL₁ hU₁ hx₁ (hinc₁ x hx₁)
    have hk₂_low := plug_in_low_density_k_le hd hP₂ hτ hβ hκ₂ hlog_ge hℓ₂_lo hℓ₂_2V hℓ₂m hL₂
      hx₂_supp hx₂
    have hden_pos : 0 < (k₁ x : ℝ) + (k₂ x : ℝ) := add_pos (hk₁_pos x) (hk₂_pos x)
    have hw₁ := div_nonneg (Nat.cast_nonneg (k₁ x)) hden_pos.le
    have hw₂ := div_nonneg (Nat.cast_nonneg (k₂ x)) hden_pos.le
    have hcomb := (herr_sub x).trans (add_le_add
      (mul_le_mul_of_nonneg_left hd₁ hw₁) (mul_le_mul_of_nonneg_left hd₂ hw₂))
    have hb₁ : ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ))) ≤
        8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      rw [show ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ))) =
          ((k₁ x : ℝ) * (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
            (2 * β / (d : ℝ)))) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hbias₁_le hden_pos.le
    have hb₂ : ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) ≤
        16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      have hmul : (k₂ x : ℝ) * (8 * L ^ 2) ≤
          16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂ * logArg := by
        calc (k₂ x : ℝ) * (8 * L ^ 2)
            ≤ (2 * constTwoSampleLowM d θ β τ κ₂ * logArg) * (8 * L ^ 2) :=
              mul_le_mul_of_nonneg_right hk₂_low (by positivity)
          _ = 16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂ * logArg := by ring
      rw [show ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) =
          (k₂ x : ℝ) * (8 * L ^ 2) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hmul hden_pos.le
    have h1 : (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2 ≤
        (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
            16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂) /
          ((k₁ x : ℝ) / logArg) := by
      have hden_le : (k₁ x : ℝ) / logArg ≤ ((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (k₂ x)]) hlog_pos.le
      have hnum_nn : 0 ≤ 8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
          16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂ := by
        have hK₁ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₁
        have hM₂ := le_trans zero_le_one (one_le_constTwoSampleLowM d θ β τ κ₂)
        positivity
      calc (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2
          ≤ (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ))) +
            (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (8 * L ^ 2 * (S_τ * (k₁ x : ℝ) / ((n : ℝ) * localDensity hP₁ x)) ^
                  (2 * β / (d : ℝ))) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2)) := by
                refine hcomb.trans_eq ?_; ring
        _ ≤ 4 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
            (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
              16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ))) :=
            add_le_add (hvar_mono x) (add_le_add hb₁ hb₂)
        _ = (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
              16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂) /
              (((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg) := by
            field_simp [hden_pos.ne', hlog_pos.ne']; ring
        _ ≤ (8 * L ^ 2 * constTwoSampleK d θ β τ κ₁ + 4 * constNoiseC d α ν τ +
              16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₂) / ((k₁ x : ℝ) / logArg) :=
            div_le_div_of_nonneg_left hnum_nn (div_pos (hk₁_pos x) hlog_pos) hden_le
    refine h1.trans ((div_le_div_of_nonneg_left (by
        have hK₁ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₁
        have hM₂ := le_trans zero_le_one (one_le_constTwoSampleLowM d θ β τ κ₂)
        positivity) (by positivity) hk₁_div_ge).trans_eq ?_)
    rw [constTwoSampleGamma_def, Real.div_rpow (mul_nonneg hn_pos.le hpx_pos.le) hlog_pos.le,
      Real.rpow_neg (mul_nonneg hn_pos.le hpx_pos.le)]
    have hS_pow_ne : (S_τ ^ rBeta) ≠ 0 := (Real.rpow_pos_of_pos hS_pos rBeta).ne'
    have hnp_ne : ((n : ℝ) * localDensity hP₁ x) ^ rBeta ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos hn_pos hpx_pos) rBeta).ne'
    have hlog_ne : logArg ^ rBeta ≠ 0 := (Real.rpow_pos_of_pos hlog_pos rBeta).ne'
    field_simp [hκ₁.ne', hS_pow_ne, hnp_ne, hlog_ne]
  · have hd₁ := hdec₁ x
    have hd₂ := hdec₂ x
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₁)] at hd₁
    simp only [hx₂, ↓reduceIte] at hd₂
    obtain ⟨hqx_pos, hk₂_div_ge, hbias₂_le⟩ := plug_in_high_density_bias_variance hd hP₂ hτ hβ hL
      hκ₂ hlog_ge hℓ₂1 hℓ₂m hL₂ hU₂ hx₂ (hinc₂ x hx₂)
    have hk₁_low := plug_in_low_density_k_le hd hP₁ hτ hβ hκ₁ hlog_ge hℓ₁_lo hℓ₁_2V hℓ₁n hL₁
      hx₁_supp hx₁
    have hden_pos : 0 < (k₁ x : ℝ) + (k₂ x : ℝ) := add_pos (hk₁_pos x) (hk₂_pos x)
    have hw₁ := div_nonneg (Nat.cast_nonneg (k₁ x)) hden_pos.le
    have hw₂ := div_nonneg (Nat.cast_nonneg (k₂ x)) hden_pos.le
    have hcomb := (herr_sub x).trans (add_le_add
      (mul_le_mul_of_nonneg_left hd₁ hw₁) (mul_le_mul_of_nonneg_left hd₂ hw₂))
    have hb₂ : ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ))) ≤
        8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      rw [show ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
          (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ))) =
          ((k₂ x : ℝ) * (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
            (2 * β / (d : ℝ)))) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hbias₂_le hden_pos.le
    have hb₁ : ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) ≤
        16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) := by
      have hmul : (k₁ x : ℝ) * (8 * L ^ 2) ≤
          16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁ * logArg := by
        calc (k₁ x : ℝ) * (8 * L ^ 2)
            ≤ (2 * constTwoSampleLowM d θ β τ κ₁ * logArg) * (8 * L ^ 2) :=
              mul_le_mul_of_nonneg_right hk₁_low (by positivity)
          _ = 16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁ * logArg := by ring
      rw [show ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) =
          (k₁ x : ℝ) * (8 * L ^ 2) / ((k₁ x : ℝ) + (k₂ x : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hmul hden_pos.le
    have h1 : (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2 ≤
        (8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ + 4 * constNoiseC d α ν τ +
            16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁) /
          ((k₂ x : ℝ) / logArg) := by
      have hden_le : (k₂ x : ℝ) / logArg ≤ ((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (k₁ x)]) hlog_pos.le
      have hnum_nn : 0 ≤ 8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ + 4 * constNoiseC d α ν τ +
          16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁ := by
        have hK₂ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₂
        have hM₁ := le_trans zero_le_one (one_le_constTwoSampleLowM d θ β τ κ₁)
        positivity
      calc (twoSampleLocalKNN n m ℓ₁ ℓ₂ β κ₁ κ₂ X₁ω Y₁ω X₂ω Y₂ω x - f_star x) ^ 2
          ≤ (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ))) +
            (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (8 * L ^ 2 * (S_τ * (k₂ x : ℝ) / ((m : ℝ) * localDensity hP₂ x)) ^
                  (2 * β / (d : ℝ)))) := by
                refine hcomb.trans_eq ?_; ring
        _ ≤ 4 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
            (16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
              8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ))) :=
            add_le_add (hvar_mono x) (add_le_add hb₁ hb₂)
        _ = (8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ + 4 * constNoiseC d α ν τ +
              16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁) /
              (((k₁ x : ℝ) + (k₂ x : ℝ)) / logArg) := by
            field_simp [hden_pos.ne', hlog_pos.ne']; ring
        _ ≤ (8 * L ^ 2 * constTwoSampleK d θ β τ κ₂ + 4 * constNoiseC d α ν τ +
              16 * L ^ 2 * constTwoSampleLowM d θ β τ κ₁) / ((k₂ x : ℝ) / logArg) :=
            div_le_div_of_nonneg_left hnum_nn (div_pos (hk₂_pos x) hlog_pos) hden_le
    refine h1.trans ((div_le_div_of_nonneg_left (by
        have hK₂ := constTwoSampleK_nonneg d (β := β) hθ hτ hκ₂
        have hM₁ := le_trans zero_le_one (one_le_constTwoSampleLowM d θ β τ κ₁)
        positivity) (by positivity) hk₂_div_ge).trans_eq ?_)
    rw [constTwoSampleGamma_def, Real.div_rpow (mul_nonneg hm_pos.le hqx_pos.le) hlog_pos.le,
      Real.rpow_neg (mul_nonneg hm_pos.le hqx_pos.le)]
    have hS_pow_ne : (S_τ ^ rBeta) ≠ 0 := (Real.rpow_pos_of_pos hS_pos rBeta).ne'
    have hmq_ne : ((m : ℝ) * localDensity hP₂ x) ^ rBeta ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos hm_pos hqx_pos) rBeta).ne'
    have hlog_ne : logArg ^ rBeta ≠ 0 := (Real.rpow_pos_of_pos hlog_pos rBeta).ne'
    field_simp [hκ₂.ne', hS_pow_ne, hmq_ne, hlog_ne]
  · have hd₁ := hdec₁ x
    have hd₂ := hdec₂ x
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₁)] at hd₁
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₂)] at hd₂
    have hden_pos : 0 < (k₁ x : ℝ) + (k₂ x : ℝ) := add_pos (hk₁_pos x) (hk₂_pos x)
    have hw₁ := div_nonneg (Nat.cast_nonneg (k₁ x)) hden_pos.le
    have hw₂ := div_nonneg (Nat.cast_nonneg (k₂ x)) hden_pos.le
    have hw_sum : (k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
        (k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ)) = 1 := by field_simp [hden_pos.ne']
    have hvar_bd : 2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) ≤
        constNoiseC d α ν τ := by
      have hden_ge : 2 * logArg ≤ (k₁ x : ℝ) + (k₂ x : ℝ) := by
        linarith [hk₁_ge_log x, hk₂_ge_log x]
      rw [div_le_iff₀ hden_pos]
      calc 2 * constNoiseC d α ν τ * logArg = constNoiseC d α ν τ * (2 * logArg) := by ring
        _ ≤ constNoiseC d α ν τ * ((k₁ x : ℝ) + (k₂ x : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_ge hCτ_nn
    have hcomb := (herr_sub x).trans (add_le_add
      (mul_le_mul_of_nonneg_left hd₁ hw₁) (mul_le_mul_of_nonneg_left hd₂ hw₂))
    have heq : ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
            (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ) + 8 * L ^ 2) +
          ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
            (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ) + 8 * L ^ 2) =
        2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) + 8 * L ^ 2 := by
      calc _ = (((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k₁ x : ℝ)) +
              ((k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) *
                (2 * constNoiseC d α ν τ * Real.log (m : ℝ) / (k₂ x : ℝ))) +
              ((k₁ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ)) +
                (k₂ x : ℝ) / ((k₁ x : ℝ) + (k₂ x : ℝ))) * (8 * L ^ 2) := by ring
        _ = 2 * constNoiseC d α ν τ * logArg / ((k₁ x : ℝ) + (k₂ x : ℝ)) + 8 * L ^ 2 := by
            rw [hvar_split x, hw_sum, one_mul]
    rw [heq] at hcomb
    rw [constTwoSampleTheta_def]
    linarith

end ConstantsAndPointwise

end Papers.arxiv_2603_05897
