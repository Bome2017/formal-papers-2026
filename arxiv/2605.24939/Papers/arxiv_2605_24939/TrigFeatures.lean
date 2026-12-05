module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ZeroSet
public import Papers.arxiv_2605_24939.RadialUnboundedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Trigonometric Features for Full Affine Span (`ex:trig_func_mdp`)

Formalization of Example `ex:trig_func_mdp` (`L389–409`) in `arXiv:2605.24939v1`: for any
compact state and action sets `S ⊂ ℝ^{d₁}` and `A ⊂ ℝ^{d₂}` and any finite non-redundant family
of nonzero integer action frequencies `k_j ∈ ℤ^{d₂} \ {0}` paired with state frequencies `ℓ_j`,
the trigonometric feature map satisfies `AspAffineMaxSet` with respect to any Lebesgue-absolutely
continuous probability measure `μ` on `A`.

## Main declarations

- `Papers.arxiv_2605_24939.trigDotInt`, `Papers.arxiv_2605_24939.trigDotReal`,
  `Papers.arxiv_2605_24939.trigFeature`, `Papers.arxiv_2605_24939.trigFeatureNormalized`:
  trigonometric feature maps and Euclidean unit-norm normalization.
- `Papers.arxiv_2605_24939.inner_trigFeature_eq_phase_shift`: phase-shift rotation identity
  preserving squared amplitudes (`L400–401`).
- `Papers.arxiv_2605_24939.trigSum_eq_const_implies_zero`: linear independence of
  `{1} ∪ {cos(k_j · a), sin(k_j · a)}` on `ℝ^{d₂}` for non-redundant integer modes (`L398`,
  `L403`).
- `Papers.arxiv_2605_24939.volume_argmax_trigFeature_eq_zero`,
  `Papers.arxiv_2605_24939.aspAffineMaxSet_trigFeature`: Lebesgue zero-measure maximizer set
  and verification of `AspAffineMaxSet` (`ex:trig_func_mdp`, `L389–409`).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `ex:trig_func_mdp` (`L389–409`): `trigFeature`, `trigFeatureNormalized`,
  `inner_trigFeature_eq_phase_shift`, `trigSum_eq_const_implies_zero`,
  `volume_argmax_trigFeature_eq_zero`, `aspAffineMaxSet_trigFeature`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2605_24939

/-! ### Trigonometric Feature Maps and Phase-Shift Identity -/

section TrigonometricFeatures

/-- Integer-frequency inner product `∑ r, (k r : ℝ) * a r` on `Fin d → ℝ`. -/
def trigDotInt {d : ℕ} (k : Fin d → ℤ) (a : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, (k r : ℝ) * a r

theorem trigDotInt_def {d : ℕ} (k : Fin d → ℤ) (a : Fin d → ℝ) :
    trigDotInt k a = ∑ r : Fin d, (k r : ℝ) * a r := by rfl

/-- Real-frequency inner product `∑ r, ℓ r * s r` on `Fin d → ℝ`. -/
def trigDotReal {d : ℕ} (ℓ s : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, ℓ r * s r

theorem trigDotReal_def {d : ℕ} (ℓ s : Fin d → ℝ) :
    trigDotReal ℓ s = ∑ r : Fin d, ℓ r * s r := by rfl

/-- Unnormalized trigonometric feature vector with coordinates `cos(k_j · a + ℓ_j · s)` and
`sin(k_j · a + ℓ_j · s)` for `j : Fin m`. -/
def trigFeature {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) : EuclideanSpace ℝ (Fin (m + m)) :=
  WithLp.toLp 2 (Fin.addCases
    (fun j ↦ Real.cos (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1))
    (fun j ↦ Real.sin (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1)))

theorem trigFeature_def {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    trigFeature k ℓ sa = WithLp.toLp 2 (Fin.addCases
      (fun j ↦ Real.cos (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1))
      (fun j ↦ Real.sin (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1))) := by rfl

@[simp]
theorem trigFeature_castAdd {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) (j : Fin m) :
    trigFeature k ℓ sa (Fin.castAdd m j) =
      Real.cos (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1) := by
  rw [trigFeature_def]
  simp

@[simp]
theorem trigFeature_natAdd {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) (j : Fin m) :
    trigFeature k ℓ sa (Fin.natAdd m j) =
      Real.sin (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1) := by
  rw [trigFeature_def]
  simp

/-- Normalized trigonometric feature vector satisfying `‖trigFeatureNormalized k ℓ sa‖ ≤ 1`. -/
def trigFeatureNormalized {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) : EuclideanSpace ℝ (Fin (m + m)) :=
  Real.sqrt (m : ℝ)⁻¹ • trigFeature k ℓ sa

theorem trigFeatureNormalized_def {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    trigFeatureNormalized k ℓ sa = Real.sqrt (m : ℝ)⁻¹ • trigFeature k ℓ sa := by rfl

theorem norm_sq_trigFeature {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    ‖trigFeature k ℓ sa‖ ^ 2 = (m : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp only [Real.norm_eq_abs, sq_abs, trigFeature_castAdd, trigFeature_natAdd]
  rw [← Finset.sum_add_distrib]
  simp only [Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem norm_trigFeatureNormalized_le_one {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    ‖trigFeatureNormalized k ℓ sa‖ ≤ 1 := by
  rw [trigFeatureNormalized_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hm : ‖trigFeature k ℓ sa‖ = Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_trigFeature]
  rw [hm, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg m))]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [inv_mul_cancel₀ hpos, Real.sqrt_one]

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hsum : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [hfun]
      exact (hf a).add ih
  exact hsum Finset.univ

private lemma continuous_trigDotInt {d : ℕ} (k : Fin d → ℤ) :
    Continuous (trigDotInt k) :=
  continuous_sum_fin (fun r (a : Fin d → ℝ) ↦ (k r : ℝ) * a r) fun r ↦
    continuous_const.mul (continuous_apply r)

private lemma continuous_trigDotReal {d : ℕ} (ℓ : Fin d → ℝ) :
    Continuous (trigDotReal ℓ) :=
  continuous_sum_fin (fun r (s : Fin d → ℝ) ↦ ℓ r * s r) fun r ↦
    continuous_const.mul (continuous_apply r)

theorem continuous_trigFeature {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) : Continuous (trigFeature k ℓ) := by
  rw [show trigFeature k ℓ = fun sa ↦ WithLp.toLp 2 (Fin.addCases
      (fun j ↦ Real.cos (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1))
      (fun j ↦ Real.sin (trigDotInt (k j) sa.2 + trigDotReal (ℓ j) sa.1))) from
    funext (trigFeature_def k ℓ)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + m) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left,
    Fin.addCases_right]
  · exact Real.continuous_cos.comp
      (((continuous_trigDotInt (k j)).comp continuous_snd).add
        ((continuous_trigDotReal (ℓ j)).comp continuous_fst))
  · exact Real.continuous_sin.comp
      (((continuous_trigDotInt (k j)).comp continuous_snd).add
        ((continuous_trigDotReal (ℓ j)).comp continuous_fst))

theorem continuous_trigFeatureNormalized {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) : Continuous (trigFeatureNormalized k ℓ) := by
  rw [show trigFeatureNormalized k ℓ = fun sa ↦
      Real.sqrt (m : ℝ)⁻¹ • trigFeature k ℓ sa from funext (trigFeatureNormalized_def k ℓ)]
  exact (continuous_const : Continuous (fun _ : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦
    Real.sqrt (m : ℝ)⁻¹)).smul (continuous_trigFeature k ℓ)

theorem measurable_trigFeatureNormalized {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) : Measurable (trigFeatureNormalized k ℓ) :=
  (continuous_trigFeatureNormalized k ℓ).measurable

/-- Phase-shift trigonometric expansion identity (`L400–401`): for fixed `s`,
`⟪θ, trigFeature k ℓ (s, a)⟫_ℝ = ∑ j, (α̃_j(s) cos(k_j · a) + β̃_j(s) sin(k_j · a))` with
`α̃_j(s)^2 + β̃_j(s)^2 = α_j^2 + β_j^2`. -/
theorem inner_trigFeature_eq_phase_shift {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) (θ : EuclideanSpace ℝ (Fin (m + m)))
    (s : Fin d₁ → ℝ) (a : Fin d₂ → ℝ) :
    let αTilde : Fin m → ℝ := fun j ↦
      θ (Fin.castAdd m j) * Real.cos (trigDotReal (ℓ j) s) +
        θ (Fin.natAdd m j) * Real.sin (trigDotReal (ℓ j) s)
    let βTilde : Fin m → ℝ := fun j ↦
      -θ (Fin.castAdd m j) * Real.sin (trigDotReal (ℓ j) s) +
        θ (Fin.natAdd m j) * Real.cos (trigDotReal (ℓ j) s)
    ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ =
        ∑ j : Fin m, (αTilde j * Real.cos (trigDotInt (k j) a) +
          βTilde j * Real.sin (trigDotInt (k j) a)) ∧
      ∀ j : Fin m, αTilde j ^ 2 + βTilde j ^ 2 =
        θ (Fin.castAdd m j) ^ 2 + θ (Fin.natAdd m j) ^ 2 := by
  intro αTilde βTilde
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp only [RCLike.inner_apply, conj_trivial, trigFeature_castAdd, trigFeature_natAdd]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.cos_add, Real.sin_add]
    dsimp only [αTilde, βTilde]
    ring
  · dsimp only [αTilde, βTilde]
    calc (θ (Fin.castAdd m j) * Real.cos (trigDotReal (ℓ j) s) +
            θ (Fin.natAdd m j) * Real.sin (trigDotReal (ℓ j) s)) ^ 2 +
          (-θ (Fin.castAdd m j) * Real.sin (trigDotReal (ℓ j) s) +
            θ (Fin.natAdd m j) * Real.cos (trigDotReal (ℓ j) s)) ^ 2
        = (θ (Fin.castAdd m j) ^ 2 + θ (Fin.natAdd m j) ^ 2) *
            (Real.cos (trigDotReal (ℓ j) s) ^ 2 + Real.sin (trigDotReal (ℓ j) s) ^ 2) := by
          ring
      _ = θ (Fin.castAdd m j) ^ 2 + θ (Fin.natAdd m j) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]

/-! ### Trigonometric Orthogonality and Frequency Separation -/

private lemma intervalIntegral_sum_fin {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i : ι, f i t = ∑ i : ι, ∫ t in a..b, f i t := by
  classical
  have hsum : ∀ s : Finset ι,
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hint : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
        clear ih hi
        induction s using Finset.induction with
        | empty => simp
        | @insert j s' hj ih' =>
          simp only [Finset.sum_insert hj]
          exact (hf j).add ih'
      rw [intervalIntegral.integral_add (hf i) hint, ih]
  exact hsum Finset.univ

private lemma intervalIntegral_cos_int_mul (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) =
      if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x ↦ (n : ℝ) * x) (n : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h1).div_const (n : ℝ)
      exact h2.congr_deriv (by field_simp [hnr])
    have hint : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * n)
    simp [hsin]

private lemma intervalIntegral_sin_int_mul (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x ↦ -Real.cos ((n : ℝ) * x) / (n : ℝ)) (Real.sin ((n : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x ↦ (n : ℝ) * x) (n : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have h2 := ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h1).neg.div_const (n : ℝ)
      exact h2.congr_deriv (by field_simp [hnr])
    have hint : IntervalIntegrable (fun t ↦ Real.sin ((n : ℝ) * t)) volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hcos : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
      rw [show (n : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) from rfl]
      simpa [mul_comm, mul_assoc] using Real.cos_int_mul_two_pi n
    simp [hcos]

private lemma intervalIntegral_cos_mul_cos_int {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) =
      if m = n then Real.pi else if m = -n then Real.pi else 0 := by
  have heq : (fun t : ℝ ↦ Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
      fun t ↦ (Real.cos (((m - n : ℤ) : ℝ) * t) + Real.cos (((m + n : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have h := Real.two_mul_cos_mul_cos ((m : ℝ) * t) ((n : ℝ) * t)
    have hsub : ((m - n : ℤ) : ℝ) * t = (m : ℝ) * t - (n : ℝ) * t := by push_cast; ring
    have hadd : ((m + n : ℤ) : ℝ) * t = (m : ℝ) * t + (n : ℝ) * t := by push_cast; ring
    rw [hsub, hadd]
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ Real.cos (((m - n : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ Real.cos (((m + n : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral_cos_int_mul (m - n), intervalIntegral_cos_int_mul (m + n)]
  by_cases hmn : m = n
  · subst hmn
    have h2 : m + m ≠ 0 := by omega
    simp [sub_self, h2]
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h))]
    by_cases hneg : m = -n
    · subst hneg
      simp
    · have hadd : m + n ≠ 0 := fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadd h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
      norm_num

private lemma intervalIntegral_sin_mul_sin_int {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      if m = n then Real.pi else if m = -n then -Real.pi else 0 := by
  have heq : (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t ↦ (Real.cos (((m - n : ℤ) : ℝ) * t) - Real.cos (((m + n : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have h := Real.two_mul_sin_mul_sin ((m : ℝ) * t) ((n : ℝ) * t)
    have hsub : ((m - n : ℤ) : ℝ) * t = (m : ℝ) * t - (n : ℝ) * t := by push_cast; ring
    have hadd : ((m + n : ℤ) : ℝ) * t = (m : ℝ) * t + (n : ℝ) * t := by push_cast; ring
    rw [hsub, hadd]
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ Real.cos (((m - n : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ Real.cos (((m + n : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral_cos_int_mul (m - n), intervalIntegral_cos_int_mul (m + n)]
  by_cases hmn : m = n
  · subst hmn
    have h2 : m + m ≠ 0 := by omega
    simp [sub_self, h2]
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h))]
    by_cases hneg : m = -n
    · subst hneg
      simp
      ring
    · have hadd : m + n ≠ 0 := fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadd h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
      norm_num

private lemma intervalIntegral_cos_mul_sin_int (m n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) = 0 := by
  have heq : (fun t : ℝ ↦ Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t ↦ (Real.sin (((n + m : ℤ) : ℝ) * t) + Real.sin (((n - m : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have h := Real.two_mul_sin_mul_cos ((n : ℝ) * t) ((m : ℝ) * t)
    have hadd : ((n + m : ℤ) : ℝ) * t = (n : ℝ) * t + (m : ℝ) * t := by push_cast; ring
    have hsub : ((n - m : ℤ) : ℝ) * t = (n : ℝ) * t - (m : ℝ) * t := by push_cast; ring
    rw [hadd, hsub]
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ Real.sin (((n + m : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ Real.sin (((n - m : ℤ) : ℝ) * t))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral_sin_int_mul (n + m), intervalIntegral_sin_int_mul (n - m)]
  norm_num

private lemma sum_int_mul_pow_ne_zero :
    ∀ {d : ℕ} {B : ℤ}, 1 ≤ B → ∀ {w : Fin d → ℤ},
      (∀ r : Fin d, |w r| < B) → w ≠ 0 →
      ∑ r : Fin d, w r * B ^ r.1 ≠ 0
  | 0, _, _, w, _, hw => by
      exfalso
      apply hw
      ext r
      exact r.elim0
  | d + 1, B, hB, w, hlt, hw => by
      intro hsum
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
      have hmul : ∑ x : Fin d, w x.succ * (B * B ^ x.1) =
          B * ∑ x : Fin d, w x.succ * B ^ x.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul] at hsum
      have hdvd : B ∣ w 0 := ⟨-(∑ x : Fin d, w x.succ * B ^ x.1), by linarith⟩
      have hw0 : w 0 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        by_cases hq0 : q = 0
        · simp [hq, hq0]
        · have habs : B ≤ |w 0| := by
            rw [hq, abs_mul, abs_of_nonneg (by omega)]
            exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hq0)
          have := hlt 0
          omega
      have hw_tail : (fun x : Fin d ↦ w x.succ) ≠ 0 := by
        intro ht
        apply hw
        ext r
        refine Fin.cases hw0 (fun x ↦ congrFun ht x) r
      rw [hw0, zero_add] at hsum
      have htail0 : ∑ x : Fin d, w x.succ * B ^ x.1 = 0 := by
        rcases mul_eq_zero.mp hsum with hB0 | hrest
        · omega
        · exact hrest
      exact sum_int_mul_pow_ne_zero hB (fun x ↦ hlt x.succ) hw_tail htail0

private lemma exists_separating_dir {d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (hk_ne : ∀ j, k j ≠ 0) (hk_inj : Function.Injective k)
    (hk_neg : ∀ i j, k i ≠ -k j) :
    ∃ v : Fin d₂ → ℝ, ∃ n : Fin m → ℤ,
      (∀ j, (n j : ℝ) = ∑ r : Fin d₂, (k j r : ℝ) * v r) ∧
      (∀ j, n j ≠ 0) ∧
      (∀ i j, i ≠ j → n i ≠ n j ∧ n i ≠ -n j) := by
  let M : ℤ := 1 + ∑ j : Fin m, ∑ r : Fin d₂, |k j r|
  let B : ℤ := 2 * M + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ j : Fin m, ∑ r : Fin d₂, |k j r| :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _
    omega
  have hB : 1 ≤ B := by omega
  let vInt : Fin d₂ → ℤ := fun r ↦ B ^ r.1
  let v : Fin d₂ → ℝ := fun r ↦ (vInt r : ℝ)
  let n : Fin m → ℤ := fun j ↦ ∑ r : Fin d₂, k j r * vInt r
  have hbound : ∀ (j : Fin m) (r : Fin d₂), |k j r| ≤ ∑ j' : Fin m, ∑ r' : Fin d₂, |k j' r'| :=
    fun j r ↦
      (Finset.single_le_sum (fun r' _ ↦ abs_nonneg (k j r')) (Finset.mem_univ r)).trans
        (Finset.single_le_sum (f := fun j' ↦ ∑ r' : Fin d₂, |k j' r'|)
          (fun j' _ ↦ Finset.sum_nonneg fun r' _ ↦ abs_nonneg _) (Finset.mem_univ j))
  refine ⟨v, n, fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · dsimp only [n, v]; push_cast; rfl
  · refine sum_int_mul_pow_ne_zero hB (fun r ↦ ?_) (hk_ne j)
    have hle := hbound j r
    omega
  · intro heq
    have hsub : ∑ r : Fin d₂, (k i r - k j r) * B ^ r.1 = 0 := by
      have h0 : n i - n j = 0 := sub_eq_zero.mpr heq
      rw [← h0]
      dsimp only [n, vInt]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hne : (fun r ↦ k i r - k j r) ≠ 0 := by
      intro h0
      apply hij
      apply hk_inj
      ext r
      exact sub_eq_zero.mp (congrFun h0 r)
    refine sum_int_mul_pow_ne_zero hB (fun r ↦ ?_) hne hsub
    have hi := hbound i r
    have hj := hbound j r
    have htri := abs_sub (k i r) (k j r)
    omega
  · intro heq
    have hadd : ∑ r : Fin d₂, (k i r + k j r) * B ^ r.1 = 0 := by
      have h0 : n i + n j = 0 := add_eq_zero_iff_eq_neg.mpr heq
      rw [← h0]
      dsimp only [n, vInt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hne : (fun r ↦ k i r + k j r) ≠ 0 := by
      intro h0
      apply hk_neg i j
      ext r
      exact add_eq_zero_iff_eq_neg.mp (congrFun h0 r)
    refine sum_int_mul_pow_ne_zero hB (fun r ↦ ?_) hne hadd
    have hi := hbound i r
    have hj := hbound j r
    have htri := abs_add_le (k i r) (k j r)
    omega

/-- Linear independence of `{1} ∪ {cos(k_j · a), sin(k_j · a)}` on `ℝ^{d₂}` when `k` has
nonzero, distinct, non-opposite integer frequency vectors (`L398`, `L403`). -/
theorem trigSum_eq_const_implies_zero {d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (hk_ne : ∀ j, k j ≠ 0) (hk_inj : Function.Injective k)
    (hk_neg : ∀ i j, k i ≠ -k j) (A B : Fin m → ℝ) (c : ℝ)
    (h_eq : ∀ a : Fin d₂ → ℝ,
      ∑ j : Fin m, (A j * Real.cos (trigDotInt (k j) a) +
        B j * Real.sin (trigDotInt (k j) a)) = c) :
    ∀ j : Fin m, A j = 0 ∧ B j = 0 := by
  obtain ⟨v, n, hn_eq, hn_ne, hn_sep⟩ := exists_separating_dir k hk_ne hk_inj hk_neg
  have h1d : ∀ t : ℝ,
      ∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) + B j * Real.sin ((n j : ℝ) * t)) = c := by
    intro t
    have ha := h_eq (fun r ↦ t * v r)
    refine Eq.trans ?_ ha
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : trigDotInt (k j) (fun r ↦ t * v r) = (n j : ℝ) * t := by
      rw [trigDotInt_def, hn_eq j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdot]
  intro j₀
  have hcos_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.cos ((n j₀ : ℝ) * t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), c * Real.cos ((n j₀ : ℝ) * t) := by
    congr 1; ext t; rw [h1d t]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_int_mul (n j₀),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn_ne j₀ h)), mul_zero] at hcos_int
  have hsum_cos :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.cos ((n j₀ : ℝ) * t) =
      Real.pi * A j₀ := by
    have hrew : (fun t : ℝ ↦ (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.cos ((n j₀ : ℝ) * t)) =
        fun t ↦ ∑ j : Fin m, (A j * (Real.cos ((n j : ℝ) * t) * Real.cos ((n j₀ : ℝ) * t)) +
          B j * (Real.cos ((n j₀ : ℝ) * t) * Real.sin ((n j : ℝ) * t))) := by
      ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_sum : ∀ j : Fin m, IntervalIntegrable
        (fun t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.cos ((n j₀ : ℝ) * t)) +
          B j * (Real.cos ((n j₀ : ℝ) * t) * Real.sin ((n j : ℝ) * t)))
        volume 0 (2 * Real.pi) := fun j ↦
      ((continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id)))).add (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    rw [hrew, intervalIntegral_sum_fin
      (fun j t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.cos ((n j₀ : ℝ) * t)) +
        B j * (Real.cos ((n j₀ : ℝ) * t) * Real.sin ((n j : ℝ) * t))) 0 (2 * Real.pi) hint_sum]
    calc ∑ j : Fin m, ∫ t in (0 : ℝ)..(2 * Real.pi),
              (A j * (Real.cos ((n j : ℝ) * t) * Real.cos ((n j₀ : ℝ) * t)) +
                B j * (Real.cos ((n j₀ : ℝ) * t) * Real.sin ((n j : ℝ) * t)))
          = ∑ j : Fin m, (if j = j₀ then Real.pi * A j₀ else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hi1 : IntervalIntegrable
                (fun t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.cos ((n j₀ : ℝ) * t)))
                volume 0 (2 * Real.pi) :=
              (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
                continuous_id)).mul (Real.continuous_cos.comp (continuous_const.mul
                continuous_id)))).intervalIntegrable _ _
            have hi2 : IntervalIntegrable
                (fun t ↦ B j * (Real.cos ((n j₀ : ℝ) * t) * Real.sin ((n j : ℝ) * t)))
                volume 0 (2 * Real.pi) :=
              (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
                continuous_id)).mul (Real.continuous_sin.comp (continuous_const.mul
                continuous_id)))).intervalIntegrable _ _
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral_cos_mul_cos_int (hn_ne j) (hn_ne j₀),
              intervalIntegral_cos_mul_sin_int (n j₀) (n j), mul_zero, add_zero]
            by_cases hj : j = j₀
            · subst hj; simp [mul_comm]
            · have h1 := (hn_sep j j₀ hj).1
              have h2 := (hn_sep j j₀ hj).2
              simp [hj, h1, h2]
        _ = Real.pi * A j₀ := by simp
  have hA0 : A j₀ = 0 := by
    have hmul : Real.pi * A j₀ = 0 := hsum_cos.symm.trans hcos_int
    exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
  have hsin_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.sin ((n j₀ : ℝ) * t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), c * Real.sin ((n j₀ : ℝ) * t) := by
    congr 1; ext t; rw [h1d t]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_sin_int_mul (n j₀), mul_zero]
    at hsin_int
  have hsum_sin :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.sin ((n j₀ : ℝ) * t) =
      Real.pi * B j₀ := by
    have hrew : (fun t : ℝ ↦ (∑ j : Fin m, (A j * Real.cos ((n j : ℝ) * t) +
          B j * Real.sin ((n j : ℝ) * t))) * Real.sin ((n j₀ : ℝ) * t)) =
        fun t ↦ ∑ j : Fin m, (A j * (Real.cos ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)) +
          B j * (Real.sin ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t))) := by
      ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_sum : ∀ j : Fin m, IntervalIntegrable
        (fun t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)) +
          B j * (Real.sin ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)))
        volume 0 (2 * Real.pi) := fun j ↦
      ((continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).mul (Real.continuous_sin.comp (continuous_const.mul
        continuous_id)))).add (continuous_const.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    rw [hrew, intervalIntegral_sum_fin
      (fun j t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)) +
        B j * (Real.sin ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t))) 0 (2 * Real.pi) hint_sum]
    calc ∑ j : Fin m, ∫ t in (0 : ℝ)..(2 * Real.pi),
              (A j * (Real.cos ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)) +
                B j * (Real.sin ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)))
          = ∑ j : Fin m, (if j = j₀ then Real.pi * B j₀ else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hi1 : IntervalIntegrable
                (fun t ↦ A j * (Real.cos ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)))
                volume 0 (2 * Real.pi) :=
              (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
                continuous_id)).mul (Real.continuous_sin.comp (continuous_const.mul
                continuous_id)))).intervalIntegrable _ _
            have hi2 : IntervalIntegrable
                (fun t ↦ B j * (Real.sin ((n j : ℝ) * t) * Real.sin ((n j₀ : ℝ) * t)))
                volume 0 (2 * Real.pi) :=
              (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul
                continuous_id)).mul (Real.continuous_sin.comp (continuous_const.mul
                continuous_id)))).intervalIntegrable _ _
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral_cos_mul_sin_int (n j) (n j₀), mul_zero, zero_add,
              intervalIntegral_sin_mul_sin_int (hn_ne j) (hn_ne j₀)]
            by_cases hj : j = j₀
            · subst hj; simp [mul_comm]
            · have h1 := (hn_sep j j₀ hj).1
              have h2 := (hn_sep j j₀ hj).2
              simp [hj, h1, h2]
        _ = Real.pi * B j₀ := by simp
  have hB0 : B j₀ = 0 := by
    have hmul : Real.pi * B j₀ = 0 := hsum_sin.symm.trans hsin_int
    exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
  exact ⟨hA0, hB0⟩

/-! ### Analyticity and Null Maximizer Verification -/

section AnalyticAndMaxSet

private lemma analyticAt_sum_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (f : ι → E → ℝ) (c : E)
    (hf : ∀ i, AnalyticAt ℝ (f i) c) :
    AnalyticAt ℝ (fun x ↦ ∑ i : ι, f i x) c := by
  classical
  have hsum : ∀ s : Finset ι, AnalyticAt ℝ (fun x ↦ ∑ i ∈ s, f i x) c := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert i s hi ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [hfun]
      exact (hf i).add ih
  exact hsum Finset.univ

private lemma analyticOnNhd_trigScore {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) (θ : EuclideanSpace ℝ (Fin (m + m)))
    (s : Fin d₁ → ℝ) (M : ℝ) :
    AnalyticOnNhd ℝ (fun a : Fin d₂ → ℝ ↦ ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ - M) Set.univ := by
  intro a _
  have hL : ∀ j : Fin m, AnalyticAt ℝ
      (fun x : Fin d₂ → ℝ ↦ trigDotInt (k j) x + trigDotReal (ℓ j) s) a := fun j ↦ by
    have ha : AnalyticAt ℝ (fun x : Fin d₂ → ℝ ↦ trigDotInt (k j) x) a := by
      simp only [trigDotInt_def]
      refine analyticAt_sum_fin _ a fun r ↦ ?_
      exact analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₂ ↦ ℝ) r).analyticAt a)
    exact ha.add analyticAt_const
  have hfn : (fun x : Fin d₂ → ℝ ↦ ⟪θ, trigFeature k ℓ (s, x)⟫_ℝ - M) =
      fun x ↦ (∑ j : Fin m,
        (θ (Fin.castAdd m j) * Real.cos (trigDotInt (k j) x + trigDotReal (ℓ j) s) +
          θ (Fin.natAdd m j) * Real.sin (trigDotInt (k j) x + trigDotReal (ℓ j) s))) - M := by
    ext x
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp only [RCLike.inner_apply, conj_trivial, trigFeature_castAdd, trigFeature_natAdd]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn]
  refine (analyticAt_sum_fin _ a fun j ↦ ?_).sub analyticAt_const
  exact (analyticAt_const.mul ((Real.analyticAt_cos).comp (hL j))).add
    (analyticAt_const.mul ((Real.analyticAt_sin).comp (hL j)))

/-- Lebesgue zero-measure maximizer property on `Fin d₂ → ℝ` for `ex:trig_func_mdp`
(`L389–409`). -/
theorem volume_argmax_trigFeature_eq_zero {d₁ d₂ m : ℕ} (k : Fin m → Fin d₂ → ℤ)
    (ℓ : Fin m → Fin d₁ → ℝ) (hk_ne : ∀ j, k j ≠ 0) (hk_inj : Function.Injective k)
    (hk_neg : ∀ i j, k i ≠ -k j) (A : Set (Fin d₂ → ℝ)) (s : Fin d₁ → ℝ)
    {θ : EuclideanSpace ℝ (Fin (m + m))} (hθ : θ ≠ 0) :
    (volume : Measure (Fin d₂ → ℝ))
      {a ∈ A | ∀ a' ∈ A, ⟪θ, trigFeature k ℓ (s, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ} =
      0 := by
  by_cases hne : ∃ a₀ ∈ A, ∀ a' ∈ A,
      ⟪θ, trigFeature k ℓ (s, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s, a₀)⟫_ℝ
  · obtain ⟨a₀, _, ha₀⟩ := hne
    let M : ℝ := ⟪θ, trigFeature k ℓ (s, a₀)⟫_ℝ
    have hsub : {a ∈ A | ∀ a' ∈ A,
          ⟪θ, trigFeature k ℓ (s, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ} ⊆
        {a ∈ (Set.univ : Set (Fin d₂ → ℝ)) | ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ - M = 0} := by
      intro a ⟨haA, ha_max⟩
      refine ⟨Set.mem_univ a, sub_eq_zero.mpr (le_antisymm (ha₀ a haA) (ha_max a₀ ‹_›))⟩
    have hnot_zero : ∃ a : Fin d₂ → ℝ, a ∈ (Set.univ : Set (Fin d₂ → ℝ)) ∧
        ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ - M ≠ 0 := by
      by_contra! hzero
      have hphase := inner_trigFeature_eq_phase_shift k ℓ θ s
      have heq_const : ∀ a : Fin d₂ → ℝ,
          ∑ j : Fin m,
            ((θ (Fin.castAdd m j) * Real.cos (trigDotReal (ℓ j) s) +
                θ (Fin.natAdd m j) * Real.sin (trigDotReal (ℓ j) s)) *
              Real.cos (trigDotInt (k j) a) +
              (-θ (Fin.castAdd m j) * Real.sin (trigDotReal (ℓ j) s) +
                θ (Fin.natAdd m j) * Real.cos (trigDotReal (ℓ j) s)) *
              Real.sin (trigDotInt (k j) a)) = M := fun a ↦ by
        rw [← (hphase a).1]
        exact sub_eq_zero.mp (hzero a (Set.mem_univ a))
      have hcoeff := trigSum_eq_const_implies_zero k hk_ne hk_inj hk_neg _ _ M heq_const
      apply hθ
      ext i
      have hcoord : ∀ j : Fin m,
          θ (Fin.castAdd m j) = 0 ∧ θ (Fin.natAdd m j) = 0 := fun j ↦ by
        obtain ⟨hα, hβ⟩ := hcoeff j
        have hsq := (hphase (fun _ ↦ 0)).2 j
        dsimp only at hsq
        rw [hα, hβ] at hsq
        have hzero_sq : θ (Fin.castAdd m j) ^ 2 + θ (Fin.natAdd m j) ^ 2 = 0 := by
          linarith
        exact ⟨by nlinarith [sq_nonneg (θ (Fin.castAdd m j)), sq_nonneg (θ (Fin.natAdd m j))],
          by nlinarith [sq_nonneg (θ (Fin.castAdd m j)), sq_nonneg (θ (Fin.natAdd m j))]⟩
      refine Fin.addCases (fun j ↦ (hcoord j).1) (fun j ↦ (hcoord j).2) i
    exact measure_mono_null hsub
      ((analyticOnNhd_trigScore k ℓ θ s M).volume_setOf_eq_zero_pi
        isPreconnected_univ hnot_zero)
  · have hemp : {a ∈ A | ∀ a' ∈ A,
        ⟪θ, trigFeature k ℓ (s, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s, a)⟫_ℝ} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ha
      exact hne ⟨a, ha⟩
    rw [hemp, measure_empty]

/-- Normalized trigonometric features satisfy `AspAffineMaxSet` for any compact `A ⊂ ℝ^{d₂}`
and any measure `μ` on `A` whose pushforward is absolutely continuous with respect to
`d₂`-dimensional Lebesgue measure (`ex:trig_func_mdp`, `L389–409`). -/
theorem aspAffineMaxSet_trigFeature {d₁ d₂ m : ℕ} {S : Set (Fin d₁ → ℝ)}
    {A : Set (Fin d₂ → ℝ)} (hA : IsCompact A) (k : Fin m → Fin d₂ → ℤ) (ℓ : Fin m → Fin d₁ → ℝ)
    (hk_ne : ∀ j, k j ≠ 0) (hk_inj : Function.Injective k)
    (hk_neg : ∀ i j, k i ≠ -k j)
    (μ : Measure A) (hμ_ac : μ.map Subtype.val ≪ volume) :
    AspAffineMaxSet μ (fun sa : S × A ↦ trigFeatureNormalized k ℓ (sa.1.1, sa.2.1)) := by
  rw [aspAffineMaxSet_iff]
  refine ⟨fun s ↦ ?_, fun s u hu ↦ ?_⟩
  · exact (continuous_trigFeatureNormalized k ℓ).comp
      ((continuous_const (y := s.1)).prodMk continuous_subtype_val)
  · by_cases hm0 : m = 0
    · subst hm0
      exfalso
      have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hu0 : u = 0 := by ext i; exact Fin.elim0 i
      rw [hu0, norm_zero] at hn
      exact zero_ne_one hn
    · have hu_ne : u ≠ 0 := by
        intro h0
        have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      let c : ℝ := Real.sqrt (m : ℝ)⁻¹
      have hc_pos : 0 < c :=
        Real.sqrt_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)))
      let θ : EuclideanSpace ℝ (Fin (m + m)) := c • u
      have hθ : θ ≠ 0 := smul_ne_zero hc_pos.ne' hu_ne
      have hpre : argmaxFeatureSet
            (fun sa : S × A ↦ trigFeatureNormalized k ℓ (sa.1.1, sa.2.1)) s u ⊆
          Subtype.val ⁻¹' {a ∈ A | ∀ a' ∈ A,
            ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} := by
        intro a ha
        rw [mem_argmaxFeatureSet_iff] at ha
        refine ⟨a.2, fun a' ha' ↦ ?_⟩
        have h1 := ha ⟨a', ha'⟩
        simp only [trigFeatureNormalized_def, real_inner_smul_right] at h1
        simpa only [θ, real_inner_smul_left, mul_comm] using h1
      have hnull : volume {a ∈ A | ∀ a' ∈ A,
            ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} = 0 :=
        volume_argmax_trigFeature_eq_zero k ℓ hk_ne hk_inj hk_neg A s.1 hθ
      have hmap : (μ.map Subtype.val) {a ∈ A | ∀ a' ∈ A,
            ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} = 0 :=
        hμ_ac hnull
      have hclosed : IsClosed {a ∈ A | ∀ a' ∈ A,
            ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} := by
        rw [show {a ∈ A | ∀ a' ∈ A,
              ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} =
            A ∩ ⋂ a' ∈ A, {a : Fin d₂ → ℝ |
              ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ ≤ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ} by
          ext a; simp]
        refine hA.isClosed.inter (isClosed_biInter fun a' _ ↦ ?_)
        change IsClosed ((fun a : Fin d₂ → ℝ ↦ ⟪θ, trigFeature k ℓ (s.1, a)⟫_ℝ) ⁻¹'
          Set.Ici ⟪θ, trigFeature k ℓ (s.1, a')⟫_ℝ)
        exact isClosed_Ici.preimage ((continuous_const (y := θ)).inner (𝕜 := ℝ)
          ((continuous_trigFeature k ℓ).comp
            ((continuous_const (y := s.1)).prodMk continuous_id)))
      exact measure_mono_null hpre (by
        rwa [Measure.map_apply measurable_subtype_coe hclosed.measurableSet] at hmap)

end AnalyticAndMaxSet

end TrigonometricFeatures

end Papers.arxiv_2605_24939

end
