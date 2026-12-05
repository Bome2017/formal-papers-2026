module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Papers.arxiv_2604_20287.PiecewiseAffine

/-!
# Measurability, Uniform Bounds, `MemLp` Integrability, and Interval Covering

This module provides measurability, uniform `L^∞` bounds, and finite-`p` `MemLp` integrability on
subsets of `\Omega` for `dislocationStrainGen` and `globalDeformGen`, together with a finite
pairwise-disjoint closed-interval covering lemma for compact subsets of open sets in `\mathbb{R}`.

## Main declarations

* `measurable_dislocationStrainGen_entry`, `aestronglyMeasurable_dislocationStrainGen`,
  `norm_dislocationStrainGen_le`, `memLp_dislocationStrainGen`: entrywise measurability,
  strong measurability, uniform Frobenius norm bound, and `MemLp` integrability of `\beta`.
* `measurable_globalDeformGen`, `exists_bound_globalDeformGen_on_crystalDomain`:
  measurability and uniform norm bound of `u` on `\Omega`.
* `exists_disjoint_closed_intervals_cover`: finite pairwise-disjoint closed-interval cover of a
  compact subset of an open set in `\mathbb{R}`.

## Source correspondence

* `main.tex`, Section 1.1 (`(H1)`) and Section 2.3.
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set Filter
open scoped ENNReal Matrix Topology

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-! ### Measurability, Uniform Bounds, and `MemLp` of `dislocationStrainGen` -/

private lemma measurable_activeSquareIndex_aux (L ℓ : ℝ) : Measurable (activeSquareIndex L ℓ) := by
  have heq : activeSquareIndex L ℓ =
      fun x ↦ min (Nat.floor (-x 1 / (2 * ℓ))) (stripCount L ℓ - 1) := by
    funext x; exact activeSquareIndex_eval L ℓ x
  rw [heq]
  have harg : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1 / (2 * ℓ) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.neg).div_const _
  exact (measurable_from_top (f := fun m : ℕ ↦ min m (stripCount L ℓ - 1))).comp harg.nat_floor

private lemma measurable_strainSquare_active_entry (r c : Fin 2)
    (i : Fin 2) (L θ τ eps r₀ : ℝ) (nBar : ℕ) (b : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      strainSquare i θ τ eps r₀ nBar
        (activeSquareIndex L (dyadicRadius r₀ nBar) x) b x r c := by
  let ℓ := dyadicRadius r₀ nBar
  let k : EuclideanSpace ℝ (Fin 2) → ℕ := activeSquareIndex L ℓ
  let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - transVec i ℓ (k x)
  let n : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ dyadicShellIndex r₀ nBar (sideSign i * y x 0)
  have hk_meas : Measurable k := measurable_activeSquareIndex_aux L ℓ
  have hy_meas : Measurable y :=
    measurable_id.sub ((measurable_from_top (f := fun m : ℕ ↦ transVec i ℓ m)).comp hk_meas)
  have hy0_meas : Measurable fun x ↦ y x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hy_meas
  have hy1_meas : Measurable fun x ↦ y x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hy_meas
  have hs0_meas : Measurable fun x ↦ sideSign i * y x 0 := measurable_const.mul hy0_meas
  have hlog_meas : Measurable fun x ↦ Real.logb 2 (sideSign i * y x 0 / r₀) :=
    (Real.measurable_log.comp (hs0_meas.div_const r₀)).div_const (Real.log 2)
  have hn_meas : Measurable n := by
    have heq : n = fun x ↦
        max 1 (min (Nat.floor (Real.logb 2 (sideSign i * y x 0 / r₀)) + 1) nBar) := by
      funext x; exact dyadicShellIndex_eval r₀ nBar _
    rw [heq]
    exact (measurable_from_top (f := fun m : ℕ ↦ max 1 (min (m + 1) nBar))).comp hlog_meas.nat_floor
  have hrPrev_meas : Measurable fun x ↦ dyadicRadius r₀ (n x - 1) :=
    (measurable_from_top (f := fun m : ℕ ↦ dyadicRadius r₀ (m - 1))).comp hn_meas
  have hpair_meas : Measurable fun x ↦ (k x, n x) := hk_meas.prodMk hn_meas
  let fA : ℕ × ℕ → ℝ := fun p ↦
    gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 r c
  let fB : ℕ × ℕ → ℝ := fun p ↦
    gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 r c
  have hA_meas : Measurable fun x ↦ fA (k x, n x) :=
    (measurable_of_countable fA).comp hpair_meas
  have hB_meas : Measurable fun x ↦ fB (k x, n x) :=
    (measurable_of_countable fB).comp hpair_meas
  have hcore_set : MeasurableSet {x | -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀} :=
    (measurableSet_le measurable_const hy0_meas).inter
      ((measurableSet_le hy0_meas measurable_const).inter
        ((measurableSet_le measurable_const hy1_meas).inter
          (measurableSet_le hy1_meas measurable_const)))
  have hneg_set : MeasurableSet {x | 0 ≤ -sideSign i * y x 0} :=
    measurableSet_le measurable_const (measurable_const.mul hy0_meas)
  have htop_set : MeasurableSet {x | sideSign i * y x 0 ≤ y x 1} :=
    measurableSet_le hs0_meas hy1_meas
  have hbot_set : MeasurableSet {x | y x 1 ≤ -sideSign i * y x 0} :=
    measurableSet_le hy1_meas (measurable_const.mul hy0_meas)
  have hdiag_set :
      MeasurableSet {x | 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1} :=
    measurableSet_le ((measurable_const.mul hy0_meas).sub (measurable_const.mul hrPrev_meas))
      hy1_meas
  have heq :
      (fun x ↦ strainSquare i θ τ eps r₀ nBar (k x) b x r c) =
      fun x ↦
        if -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀ then
          (1 : Matrix (Fin 2) (Fin 2) ℝ) r c
        else if 0 ≤ -sideSign i * y x 0 then rotMat (grainAngle i θ) r c
        else if sideSign i * y x 0 ≤ y x 1 then rotMat (grainAngle i θ) r c
        else if y x 1 ≤ -sideSign i * y x 0 then rotMat (grainAngle i θ) r c
        else if 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1 then
          fA (k x, n x)
        else
          fB (k x, n x) := by
    funext x
    rw [strainSquare_eval]
    dsimp only [ℓ, k, y, n, fA, fB]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hcore_set measurable_const
    (Measurable.ite hneg_set measurable_const
      (Measurable.ite htop_set measurable_const
        (Measurable.ite hbot_set measurable_const
          (Measurable.ite hdiag_set hA_meas hB_meas))))

/-- Borel measurability of each matrix entry of `dislocationStrainGen`. -/
theorem measurable_dislocationStrainGen_entry (r c : Fin 2) (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x r c := by
  have hx0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      strainSquare 0 θ τ eps
        (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps)
        (activeSquareIndex L r₁ x) b₁ x r c := by
    simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
      measurable_strainSquare_active_entry r c 0 L θ τ eps
        (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps) b₁
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      strainSquare 1 θ τ eps
        (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps)
        (activeSquareIndex L r₂ x) b₂ x r c := by
    simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
      measurable_strainSquare_active_entry r c 1 L θ τ eps
        (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps) b₂
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x r c) =
      fun x ↦
        if x 0 < -2 * r₁ then rotMat (-θ) r c
        else if x 0 ≤ 0 then
          strainSquare 0 θ τ eps (adjCoreRadiusOf r₁ lam eps)
            (dyadicDepthOf r₁ lam eps) (activeSquareIndex L r₁ x) b₁ x r c
        else if x 0 ≤ 2 * r₂ then
          strainSquare 1 θ τ eps (adjCoreRadiusOf r₂ lam eps)
            (dyadicDepthOf r₂ lam eps) (activeSquareIndex L r₂ x) b₂ x r c
        else rotMat θ r c := by
    funext x
    rw [dislocationStrainGen_eval]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt hx0 measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hx0 measurable_const) h1
      (Measurable.ite (measurableSet_le hx0 measurable_const) h2 measurable_const))

/-- Strong measurability (`AEStronglyMeasurable`) of `dislocationStrainGen` with respect to any
measure on `ℝ²`. -/
theorem aestronglyMeasurable_dislocationStrainGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) {μ : Measure (EuclideanSpace ℝ (Fin 2))} :
    AEStronglyMeasurable (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂) μ := by
  let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r c ↦
    Matrix.of fun i j ↦ if i = r ∧ j = c then (1 : ℝ) else 0
  have heq : β = fun x ↦ ∑ r : Fin 2, ∑ c : Fin 2, (β x r c) • E r c := by
    funext x
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  change AEStronglyMeasurable β μ
  rw [heq]
  have hterm : ∀ r c : Fin 2, AEStronglyMeasurable (fun x ↦ (β x r c) • E r c) μ := by
    intro r c
    have hc : Continuous fun t : ℝ ↦ t • E r c := continuous_id.smul continuous_const
    exact hc.comp_aestronglyMeasurable
      (measurable_dislocationStrainGen_entry r c L τ lam eps θ r₁ r₂ b₁ b₂).aestronglyMeasurable
  exact Finset.aestronglyMeasurable_sum Finset.univ fun r _ ↦
    Finset.aestronglyMeasurable_sum Finset.univ fun c _ ↦ hterm r c

private lemma frobenius_norm_sq_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = frobeniusNormSq A := by
  rw [Matrix.frobenius_norm_def, frobeniusNormSq_def]
  have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]
  norm_num

private lemma norm_matrix_le_two_mul_max (A : Matrix (Fin 2) (Fin 2) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ r c : Fin 2, |A r c| ≤ M) :
    ‖A‖ ≤ 2 * M := by
  have hsq : frobeniusNormSq A ≤ (2 * M) ^ 2 := by
    rw [frobeniusNormSq_def]
    simp only [Fin.sum_univ_two]
    have h00 : (A 0 0) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hA 0 0)
    have h01 : (A 0 1) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hA 0 1)
    have h10 : (A 1 0) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hA 1 0)
    have h11 : (A 1 1) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hA 1 1)
    nlinarith
  have hnorm_sq := frobenius_norm_sq_eq A
  nlinarith [norm_nonneg A]

private lemma norm_gradDelta_le (i : Fin 2) (θ τ eps : ℝ) {rPrev rCurr : ℝ}
    (hr : 0 < rPrev) (hr_rel : rCurr = 2 * rPrev) (b t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradDeltaA i θ τ eps rPrev rCurr b t k‖ ≤ 2 * (1 + |τ * eps| * ‖b‖ / rPrev) ∧
      ‖gradDeltaB i θ τ eps rPrev rCurr b t k‖ ≤ 2 * (1 + |τ * eps| * ‖b‖ / rPrev) := by
  have hM : 0 ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by positivity
  have hb0 : |b 0| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b (0 : Fin 2)
  have hb1 : |b 1| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b (1 : Fin 2)
  have hcs : ∀ α : ℝ, |Real.cos α| ≤ 1 ∧ |Real.sin α| ≤ 1 := fun α ↦
    ⟨Real.abs_cos_le_one α, Real.abs_sin_le_one α⟩
  have hs : |sideSign i| ≤ 1 := by
    rcases sideSign_eq_one_or_neg_one i with h | h <;> simp [h]
  have hrcurr_pos : 0 < rCurr := by linarith
  refine ⟨norm_matrix_le_two_mul_max _ hM fun r c ↦ ?_,
    norm_matrix_le_two_mul_max _ hM fun r c ↦ ?_⟩
  · rw [gradDeltaA_eq i θ τ eps (ne_of_gt hr) hr_rel b t k]
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rankOne_apply,
        Fin.zero_eta, Fin.mk_one, rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero,
        rotMat_one_one, mkVec_apply_zero, mkVec_apply_one, mul_one]
    · calc |Real.cos (grainAngle i θ) + τ * eps / rCurr * b 0|
          ≤ |Real.cos (grainAngle i θ)| + |τ * eps / rCurr * b 0| := abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_div, abs_of_pos hrcurr_pos, hr_rel]
            have h1 : |τ * eps| / (2 * rPrev) * |b 0| ≤ |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * rPrev) * |b 0|
                  ≤ |τ * eps| / rPrev * ‖b‖ := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).1]
    · calc |-Real.sin (grainAngle i θ) + τ * eps / rCurr * (b 0 * -sideSign i)|
          ≤ |-Real.sin (grainAngle i θ)| + |τ * eps / rCurr * (b 0 * -sideSign i)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hrcurr_pos, hr_rel]
            have h1 : |τ * eps| / (2 * rPrev) * (|b 0| * |sideSign i|) ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * rPrev) * (|b 0| * |sideSign i|)
                  ≤ |τ * eps| / rPrev * (‖b‖ * 1) := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).2]
    · calc |Real.sin (grainAngle i θ) + τ * eps / rCurr * b 1|
          ≤ |Real.sin (grainAngle i θ)| + |τ * eps / rCurr * b 1| := abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_div, abs_of_pos hrcurr_pos, hr_rel]
            have h1 : |τ * eps| / (2 * rPrev) * |b 1| ≤ |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * rPrev) * |b 1|
                  ≤ |τ * eps| / rPrev * ‖b‖ := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).2]
    · calc |Real.cos (grainAngle i θ) + τ * eps / rCurr * (b 1 * -sideSign i)|
          ≤ |Real.cos (grainAngle i θ)| + |τ * eps / rCurr * (b 1 * -sideSign i)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hrcurr_pos, hr_rel]
            have h1 : |τ * eps| / (2 * rPrev) * (|b 1| * |sideSign i|) ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * rPrev) * (|b 1| * |sideSign i|)
                  ≤ |τ * eps| / rPrev * (‖b‖ * 1) := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).1]
  · rw [gradDeltaB_eq i θ τ eps (ne_of_gt hr) hr_rel b t k]
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rankOne_apply,
        Fin.zero_eta, Fin.mk_one, rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero,
        rotMat_one_one, mkVec_apply_zero, mkVec_apply_one]
    · calc |Real.cos (grainAngle i θ) + τ * eps / (2 * rCurr) * (b 0 * -1)|
          ≤ |Real.cos (grainAngle i θ)| + |τ * eps / (2 * rCurr) * (b 0 * -1)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_mul, abs_neg, abs_one, mul_one, abs_div,
              abs_of_pos (by positivity : 0 < 2 * rCurr), hr_rel]
            have h1 : |τ * eps| / (2 * (2 * rPrev)) * |b 0| ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * (2 * rPrev)) * |b 0|
                  ≤ |τ * eps| / rPrev * ‖b‖ := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).1]
    · calc |-Real.sin (grainAngle i θ) + τ * eps / (2 * rCurr) * (b 0 * -sideSign i)|
          ≤ |-Real.sin (grainAngle i θ)| + |τ * eps / (2 * rCurr) * (b 0 * -sideSign i)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_div,
              abs_of_pos (by positivity : 0 < 2 * rCurr), hr_rel]
            have h1 : |τ * eps| / (2 * (2 * rPrev)) * (|b 0| * |sideSign i|) ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * (2 * rPrev)) * (|b 0| * |sideSign i|)
                  ≤ |τ * eps| / rPrev * (‖b‖ * 1) := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).2]
    · calc |Real.sin (grainAngle i θ) + τ * eps / (2 * rCurr) * (b 1 * -1)|
          ≤ |Real.sin (grainAngle i θ)| + |τ * eps / (2 * rCurr) * (b 1 * -1)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_mul, abs_neg, abs_one, mul_one, abs_div,
              abs_of_pos (by positivity : 0 < 2 * rCurr), hr_rel]
            have h1 : |τ * eps| / (2 * (2 * rPrev)) * |b 1| ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * (2 * rPrev)) * |b 1|
                  ≤ |τ * eps| / rPrev * ‖b‖ := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).2]
    · calc |Real.cos (grainAngle i θ) + τ * eps / (2 * rCurr) * (b 1 * -sideSign i)|
          ≤ |Real.cos (grainAngle i θ)| + |τ * eps / (2 * rCurr) * (b 1 * -sideSign i)| :=
            abs_add_le _ _
        _ ≤ 1 + |τ * eps| * ‖b‖ / rPrev := by
            rw [abs_mul, abs_mul, abs_neg, abs_div,
              abs_of_pos (by positivity : 0 < 2 * rCurr), hr_rel]
            have h1 : |τ * eps| / (2 * (2 * rPrev)) * (|b 1| * |sideSign i|) ≤
                |τ * eps| * ‖b‖ / rPrev :=
              calc |τ * eps| / (2 * (2 * rPrev)) * (|b 1| * |sideSign i|)
                  ≤ |τ * eps| / rPrev * (‖b‖ * 1) := by gcongr; linarith
                _ = |τ * eps| * ‖b‖ / rPrev := by ring
            linarith [(hcs (grainAngle i θ)).1]

private lemma dyadicRadius_rel {r₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) := by
  have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [h, dyadicRadius_succ]

/-- Uniform Frobenius norm bound on `dislocationStrainGen`. -/
theorem norm_dislocationStrainGen_le {L τ lam eps θ r₁ r₂ : ℝ}
    (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x‖ ≤ C := by
  have ⟨hr01_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have ⟨hr02_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  let r₀m := min (adjCoreRadiusOf r₁ lam eps) (adjCoreRadiusOf r₂ lam eps)
  have hr₀m_pos : 0 < r₀m := lt_min hr01_pos hr02_pos
  let bm := max ‖b₁‖ ‖b₂‖
  let C := 2 * (1 + |τ * eps| * bm / r₀m)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun x ↦ ?_⟩
  have h2_le_C : 2 ≤ C := by
    dsimp only [C]
    have : 0 ≤ |τ * eps| * bm / r₀m := by positivity
    linarith
  have hrot : ∀ α : ℝ, ‖rotMat α‖ ≤ C := fun α ↦
    le_trans (norm_matrix_le_two_mul_max (rotMat α) zero_le_one fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one])
      (by linarith)
  have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ C :=
    le_trans (norm_matrix_le_two_mul_max 1 zero_le_one fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp)
      (by linarith)
  have hsq_le : ∀ (i : Fin 2) (r : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      2 * lam * eps ≤ r → ‖b‖ ≤ bm → r₀m ≤ adjCoreRadiusOf r lam eps →
      ‖strainSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (activeSquareIndex L r x) b x‖ ≤ C := by
    intro i r b hle hb_le hr0_ge
    have ⟨hr0_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle
    rw [strainSquare_eval]
    dsimp only
    split_ifs with h1 h2 h3 h4 h5
    · exact h1_le
    · exact hrot _
    · exact hrot _
    · exact hrot _
    · set n := dyadicShellIndex (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (sideSign i * (x - transVec i (dyadicRadius (adjCoreRadiusOf r lam eps)
          (dyadicDepthOf r lam eps)) (activeSquareIndex L r x)) 0)
      have hn1 : 1 ≤ n := le_max_left _ _
      have hrPrev_ge : r₀m ≤ dyadicRadius (adjCoreRadiusOf r lam eps) (n - 1) :=
        le_trans hr0_ge (by simpa using dyadicRadius_mono (le_of_lt hr0_pos) (Nat.zero_le (n - 1)))
      have hrel := dyadicRadius_rel (r₀ := adjCoreRadiusOf r lam eps) hn1
      have hgb := (norm_gradDelta_le i θ τ eps (dyadicRadius_pos hr0_pos (n - 1)) hrel b
        (transVec i (dyadicRadius (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps))
          (activeSquareIndex L r x))
        (activeSquareIndex L r x)).1
      refine le_trans hgb ?_
      dsimp only [C]
      gcongr
    · set n := dyadicShellIndex (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (sideSign i * (x - transVec i (dyadicRadius (adjCoreRadiusOf r lam eps)
          (dyadicDepthOf r lam eps)) (activeSquareIndex L r x)) 0)
      have hn1 : 1 ≤ n := le_max_left _ _
      have hrPrev_ge : r₀m ≤ dyadicRadius (adjCoreRadiusOf r lam eps) (n - 1) :=
        le_trans hr0_ge (by simpa using dyadicRadius_mono (le_of_lt hr0_pos) (Nat.zero_le (n - 1)))
      have hrel := dyadicRadius_rel (r₀ := adjCoreRadiusOf r lam eps) hn1
      have hgb := (norm_gradDelta_le i θ τ eps (dyadicRadius_pos hr0_pos (n - 1)) hrel b
        (transVec i (dyadicRadius (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps))
          (activeSquareIndex L r x))
        (activeSquareIndex L r x)).2
      refine le_trans hgb ?_
      dsimp only [C]
      gcongr
  rw [dislocationStrainGen_eval]
  split_ifs
  · exact hrot _
  · exact hsq_le 0 r₁ b₁ hle₁ (le_max_left _ _) (min_le_left _ _)
  · exact hsq_le 1 r₂ b₂ hle₂ (le_max_right _ _) (min_le_right _ _)
  · exact hrot _

/-- Entrywise absolute value bound for `dislocationStrainGen`. -/
theorem abs_dislocationStrainGen_entry_le {L τ lam eps θ r₁ r₂ : ℝ}
    (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (r c : Fin 2),
      |dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x r c| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := norm_dislocationStrainGen_le (L := L) (τ := τ) (θ := θ) hcore hle₁ hle₂
    b₁ b₂
  refine ⟨C, hC_nn, fun x r c ↦ ?_⟩
  simpa [Real.norm_eq_abs] using
    le_trans (Matrix.norm_apply_le_frobenius_norm
      (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x) r c) (hC x)

/-- `dislocationStrainGen` belongs to `L^p(s)` for every finite `p` and every `s ⊆ \Omega`. -/
theorem memLp_dislocationStrainGen {L τ lam eps θ r₁ r₂ : ℝ}
    (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (p : ℝ≥0∞) {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : s ⊆ crystalDomain L) :
    MemLp (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂) p (volume.restrict s) := by
  obtain ⟨C, _, hC⟩ := norm_dislocationStrainGen_le (L := L) (τ := τ) (θ := θ) hcore hle₁ hle₂
    b₁ b₂
  have hfin : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono hs) (isCompact_crystalDomain L).measure_lt_top
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hfin⟩
  exact MemLp.of_bound
    (aestronglyMeasurable_dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
    C (ae_of_all _ fun x ↦ hC x)

/-! ### Measurability and Uniform Bound of `globalDeformGen` -/

private lemma measurable_deformSquare_coord (d : Fin 2)
    (i : Fin 2) (L θ τ eps r₀ : ℝ) (nBar : ℕ) (b : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      deformSquare i θ τ eps r₀ nBar
        (activeSquareIndex L (dyadicRadius r₀ nBar) x) b x d := by
  let ℓ := dyadicRadius r₀ nBar
  let k : EuclideanSpace ℝ (Fin 2) → ℕ := activeSquareIndex L ℓ
  let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - transVec i ℓ (k x)
  let n : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ dyadicShellIndex r₀ nBar (sideSign i * y x 0)
  have hk_meas : Measurable k := measurable_activeSquareIndex_aux L ℓ
  have hy_meas : Measurable y :=
    measurable_id.sub ((measurable_from_top (f := fun m : ℕ ↦ transVec i ℓ m)).comp hk_meas)
  have hy0_meas : Measurable fun x ↦ y x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hy_meas
  have hy1_meas : Measurable fun x ↦ y x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hy_meas
  have hs0_meas : Measurable fun x ↦ sideSign i * y x 0 := measurable_const.mul hy0_meas
  have hlog_meas : Measurable fun x ↦ Real.logb 2 (sideSign i * y x 0 / r₀) :=
    (Real.measurable_log.comp (hs0_meas.div_const r₀)).div_const (Real.log 2)
  have hn_meas : Measurable n := by
    have heq : n = fun x ↦
        max 1 (min (Nat.floor (Real.logb 2 (sideSign i * y x 0 / r₀)) + 1) nBar) := by
      funext x; exact dyadicShellIndex_eval r₀ nBar _
    rw [heq]
    exact (measurable_from_top (f := fun m : ℕ ↦ max 1 (min (m + 1) nBar))).comp hlog_meas.nat_floor
  have hpair_meas : Measurable fun x ↦ (k x, n x) := hk_meas.prodMk hn_meas
  let gA0 : ℕ × ℕ → ℝ := fun p ↦
    defDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 0 d
  let gB0 : ℕ × ℕ → ℝ := fun p ↦
    defDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 0 d
  let linA : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun p x ↦
    gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 d 0 * x 0 +
    gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 d 1 * x 1
  let linB : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun p x ↦
    gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 d 0 * x 0 +
    gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1 d 1 * x 1
  have hx0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hx1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hA_meas : Measurable fun x ↦ linA (k x, n x) x + gA0 (k x, n x) := by
    have hc1 := (measurable_of_countable fun p : ℕ × ℕ ↦
      gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
        b (transVec i ℓ p.1) p.1 d 0).comp hpair_meas
    have hc2 := (measurable_of_countable fun p : ℕ × ℕ ↦
      gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
        b (transVec i ℓ p.1) p.1 d 1).comp hpair_meas
    exact ((hc1.mul hx0).add (hc2.mul hx1)).add ((measurable_of_countable gA0).comp hpair_meas)
  have hB_meas : Measurable fun x ↦ linB (k x, n x) x + gB0 (k x, n x) := by
    have hc1 := (measurable_of_countable fun p : ℕ × ℕ ↦
      gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
        b (transVec i ℓ p.1) p.1 d 0).comp hpair_meas
    have hc2 := (measurable_of_countable fun p : ℕ × ℕ ↦
      gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
        b (transVec i ℓ p.1) p.1 d 1).comp hpair_meas
    exact ((hc1.mul hx0).add (hc2.mul hx1)).add ((measurable_of_countable gB0).comp hpair_meas)
  have hrot_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      matMulVec (rotMat (grainAngle i θ)) x d := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ matMulVec (rotMat (grainAngle i θ)) x d) =
        fun x ↦ rotMat (grainAngle i θ) d 0 * x 0 + rotMat (grainAngle i θ) d 1 * x 1 := by
      funext x; fin_cases d <;> simp
    rw [heq]; exact (measurable_const.mul hx0).add (measurable_const.mul hx1)
  have htrapA_meas : Measurable fun x ↦
      matMulVec (rotMat (grainAngle i θ)) x d + (sideSign i * (k x : ℝ) * τ * eps) * b d :=
    hrot_meas.add (((measurable_from_top (f := fun m : ℕ ↦
      sideSign i * (m : ℝ) * τ * eps)).comp hk_meas).mul_const (b d))
  have htrapB_meas : Measurable fun x ↦
      matMulVec (rotMat (grainAngle i θ)) x d +
        (sideSign i * ((k x : ℝ) + 1) * τ * eps) * b d :=
    hrot_meas.add (((measurable_from_top (f := fun m : ℕ ↦
      sideSign i * ((m : ℝ) + 1) * τ * eps)).comp hk_meas).mul_const (b d))
  have hcore_set : MeasurableSet {x | -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀} :=
    (measurableSet_le measurable_const hy0_meas).inter
      ((measurableSet_le hy0_meas measurable_const).inter
        ((measurableSet_le measurable_const hy1_meas).inter
          (measurableSet_le hy1_meas measurable_const)))
  have hneg_set : MeasurableSet {x | 0 ≤ -sideSign i * y x 0} :=
    measurableSet_le measurable_const (measurable_const.mul hy0_meas)
  have htop_set : MeasurableSet {x | sideSign i * y x 0 ≤ y x 1} :=
    measurableSet_le hs0_meas hy1_meas
  have hbot_set : MeasurableSet {x | y x 1 ≤ -sideSign i * y x 0} :=
    measurableSet_le hy1_meas (measurable_const.mul hy0_meas)
  have hrPrev_meas : Measurable fun x ↦ dyadicRadius r₀ (n x - 1) :=
    (measurable_from_top (f := fun m : ℕ ↦ dyadicRadius r₀ (m - 1))).comp hn_meas
  have hdiag_set :
      MeasurableSet {x | 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1} :=
    measurableSet_le ((measurable_const.mul hy0_meas).sub (measurable_const.mul hrPrev_meas))
      hy1_meas
  have heq :
      (fun x ↦ deformSquare i θ τ eps r₀ nBar (k x) b x d) =
      fun x ↦
        if -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀ then x d
        else if 0 ≤ -sideSign i * y x 0 then matMulVec (rotMat (grainAngle i θ)) x d
        else if sideSign i * y x 0 ≤ y x 1 then
          matMulVec (rotMat (grainAngle i θ)) x d + (sideSign i * (k x : ℝ) * τ * eps) * b d
        else if y x 1 ≤ -sideSign i * y x 0 then
          matMulVec (rotMat (grainAngle i θ)) x d +
            (sideSign i * ((k x : ℝ) + 1) * τ * eps) * b d
        else if 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1 then
          linA (k x, n x) x + gA0 (k x, n x)
        else
          linB (k x, n x) x + gB0 (k x, n x) := by
    funext x
    rw [deformSquare_eval]
    dsimp only [ℓ, k, y, n, linA, linB, gA0, gB0]
    split_ifs
    · rfl
    · rfl
    · simp
    · simp
    · have hsub := defDeltaA_sub i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
        b (transVec i ℓ (k x)) (k x) x 0
      rw [sub_zero] at hsub
      have hadd : defDeltaA i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
          b (transVec i ℓ (k x)) (k x) x =
          matMulVec (gradDeltaA i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
            b (transVec i ℓ (k x)) (k x)) x +
          defDeltaA i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
            b (transVec i ℓ (k x)) (k x) 0 := by
        rw [← hsub]; abel
      rw [hadd, PiLp.add_apply]
      fin_cases d <;> simp [ℓ, k, y, n]
    · have hsub := defDeltaB_sub i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
        b (transVec i ℓ (k x)) (k x) x 0
      rw [sub_zero] at hsub
      have hadd : defDeltaB i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
          b (transVec i ℓ (k x)) (k x) x =
          matMulVec (gradDeltaB i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
            b (transVec i ℓ (k x)) (k x)) x +
          defDeltaB i θ τ eps (dyadicRadius r₀ (n x - 1)) (dyadicRadius r₀ (n x))
            b (transVec i ℓ (k x)) (k x) 0 := by
        rw [← hsub]; abel
      rw [hadd, PiLp.add_apply]
      fin_cases d <;> simp [ℓ, k, y, n]
  rw [heq]
  exact Measurable.ite hcore_set (EuclideanSpace.proj d).continuous.measurable
    (Measurable.ite hneg_set hrot_meas
      (Measurable.ite htop_set htrapA_meas
        (Measurable.ite hbot_set htrapB_meas
          (Measurable.ite hdiag_set hA_meas hB_meas))))

/-- Borel measurability of `globalDeformGen`. -/
theorem measurable_globalDeformGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂) := by
  have hcoord : ∀ d : Fin 2, Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x d := by
    intro d
    have hx0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    have hx1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hrotL : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ matMulVec (rotMat (-θ)) x d := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ matMulVec (rotMat (-θ)) x d) =
          fun x ↦ rotMat (-θ) d 0 * x 0 + rotMat (-θ) d 1 * x 1 := by
        funext x; fin_cases d <;> simp
      rw [heq]; exact (measurable_const.mul hx0).add (measurable_const.mul hx1)
    have hrotR : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ matMulVec (rotMat θ) x d := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ matMulVec (rotMat θ) x d) =
          fun x ↦ rotMat θ d 0 * x 0 + rotMat θ d 1 * x 1 := by
        funext x; fin_cases d <;> simp
      rw [heq]; exact (measurable_const.mul hx0).add (measurable_const.mul hx1)
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        deformSquare 0 θ τ eps
          (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps)
          (activeSquareIndex L r₁ x) b₁ x d := by
      simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
        measurable_deformSquare_coord d 0 L θ τ eps
          (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps) b₁
    have h2 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        deformSquare 1 θ τ eps
          (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps)
          (activeSquareIndex L r₂ x) b₂ x d := by
      simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
        measurable_deformSquare_coord d 1 L θ τ eps
          (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps) b₂
    have heq :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x d) =
        fun x ↦
          if x 0 < -2 * r₁ then matMulVec (rotMat (-θ)) x d
          else if x 0 ≤ 0 then
            deformSquare 0 θ τ eps (adjCoreRadiusOf r₁ lam eps)
              (dyadicDepthOf r₁ lam eps) (activeSquareIndex L r₁ x) b₁ x d
          else if x 0 ≤ 2 * r₂ then
            deformSquare 1 θ τ eps (adjCoreRadiusOf r₂ lam eps)
              (dyadicDepthOf r₂ lam eps) (activeSquareIndex L r₂ x) b₂ x d
          else matMulVec (rotMat θ) x d := by
      funext x; rw [globalDeformGen_eval]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt hx0 measurable_const) hrotL
      (Measurable.ite (measurableSet_le hx0 measurable_const) h1
        (Measurable.ite (measurableSet_le hx0 measurable_const) h2 hrotR))
  have heq_toLp : globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘
        fun x (d : Fin 2) ↦ globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x d := by
    funext x
    apply PiLp.ext
    intro d
    rfl
  rw [heq_toLp]
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr hcoord)

/-- Uniform bound on `globalDeformGen` over `crystalDomain L`. -/
theorem exists_bound_globalDeformGen_on_crystalDomain {L τ lam eps θ r₁ r₂ : ℝ}
    (hL : 0 < L) (hcore : 0 < lam * eps) (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ crystalDomain L, ‖globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x‖ ≤ C := by
  have ⟨hr01_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have ⟨hr02_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  let N := max (stripCount L r₁) (stripCount L r₂)
  let bm := max ‖b₁‖ ‖b₂‖
  let C := 6 * L + (N : ℝ) * |τ * eps| * bm + 4 * |τ * eps| * bm
  refine ⟨C, by positivity, fun x hxΩ ↦ ?_⟩
  have hx := mem_crystalDomain_iff.mp hxΩ
  have hx_norm : ‖x‖ ≤ 3 * L := by
    have hx0 : |x 0| ≤ L := abs_le.mpr ⟨hx.1, hx.2.1⟩
    have hx1 : |x 1| ≤ 2 * L := abs_le.mpr ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    have h0sq : (x 0) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hL] using hx0)
    have h1sq : (x 1) ^ 2 ≤ (2 * L) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_pos (by positivity : 0 < 2 * L)] using hx1)
    have hsq : ‖x‖ ^ 2 ≤ (3 * L) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  have hrot_bound : ∀ (α : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ‖matMulVec (rotMat α) z‖ ≤ 2 * ‖z‖ := fun α z ↦ by
    have hsq : ‖matMulVec (rotMat α) z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_vec, norm_sq_vec]
      simp only [matMulVec_apply_zero, matMulVec_apply_one, rotMat_zero_zero, rotMat_zero_one,
        rotMat_one_zero, rotMat_one_one]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.cos_sq_add_sin_sq α
    nlinarith [norm_nonneg (matMulVec (rotMat α) z), norm_nonneg z]
  have hrot_le_C : ∀ α : ℝ, ‖matMulVec (rotMat α) x‖ ≤ C := fun α ↦ by
    have h1 := hrot_bound α x
    dsimp only [C]
    have hnn : 0 ≤ (N : ℝ) * |τ * eps| * bm + 4 * |τ * eps| * bm := by positivity
    linarith
  have hbm : 0 ≤ bm := le_trans (norm_nonneg _) (le_max_left _ _)
  have hdef_sq : ∀ (i : Fin 2) (r : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      2 * lam * eps ≤ r → ‖b‖ ≤ bm → stripCount L r ≤ N →
      sideSign i * (x - transVec i r (activeSquareIndex L r x)) 0 ≤ r →
      ‖deformSquare i θ τ eps (adjCoreRadiusOf r lam eps) (dyadicDepthOf r lam eps)
        (activeSquareIndex L r x) b x‖ ≤ C := by
    intro i r b hle hb hN hx0_side
    have ⟨hr0_pos, _⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle
    have hr_pos : 0 < r := by linarith
    set k := activeSquareIndex L r x
    have hk_lt : k < stripCount L r := activeSquareIndex_lt hL hr_pos x
    have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast le_trans (Nat.succ_le_of_lt hk_lt) hN
    have hs_abs : |sideSign i| ≤ 1 := by
      rcases sideSign_eq_one_or_neg_one i with h | h <;> simp [h]
    rw [deformSquare_eval]
    dsimp only
    split_ifs with h1 h2 h3 h4 h5
    · dsimp only [C]
      have hnn : 0 ≤ (N : ℝ) * |τ * eps| * bm + 4 * |τ * eps| * bm := by positivity
      linarith
    · exact hrot_le_C _
    · have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      have ha1 : |sideSign i * (k : ℝ) * τ * eps| ≤ 1 * ((N : ℝ) * |τ * eps|) := by
        rw [show sideSign i * (k : ℝ) * τ * eps = sideSign i * ((k : ℝ) * (τ * eps)) by ring,
          abs_mul, abs_mul, hk_abs]
        gcongr; linarith
      calc ‖matMulVec (rotMat (grainAngle i θ)) x + (sideSign i * (k : ℝ) * τ * eps) • b‖
          ≤ ‖matMulVec (rotMat (grainAngle i θ)) x‖ +
              ‖(sideSign i * (k : ℝ) * τ * eps) • b‖ := norm_add_le _ _
        _ ≤ 2 * ‖x‖ + |sideSign i * (k : ℝ) * τ * eps| * ‖b‖ := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hrot_bound _ x
        _ ≤ 2 * (3 * L) + (1 * ((N : ℝ) * |τ * eps|)) * bm := by gcongr
        _ ≤ C := by dsimp [C]; nlinarith [abs_nonneg (τ * eps)]
    · have hk1_abs : |(k : ℝ) + 1| = (k : ℝ) + 1 :=
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)
      have ha1 : |sideSign i * ((k : ℝ) + 1) * τ * eps| ≤ 1 * ((N : ℝ) * |τ * eps|) := by
        rw [show sideSign i * ((k : ℝ) + 1) * τ * eps =
            sideSign i * (((k : ℝ) + 1) * (τ * eps)) by ring, abs_mul, abs_mul, hk1_abs]
        gcongr
      calc ‖matMulVec (rotMat (grainAngle i θ)) x +
              (sideSign i * ((k : ℝ) + 1) * τ * eps) • b‖
          ≤ ‖matMulVec (rotMat (grainAngle i θ)) x‖ +
              ‖(sideSign i * ((k : ℝ) + 1) * τ * eps) • b‖ := norm_add_le _ _
        _ ≤ 2 * ‖x‖ + |sideSign i * ((k : ℝ) + 1) * τ * eps| * ‖b‖ := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hrot_bound _ x
        _ ≤ 2 * (3 * L) + (1 * ((N : ℝ) * |τ * eps|)) * bm := by gcongr
        _ ≤ C := by dsimp [C]; nlinarith [abs_nonneg (τ * eps)]
    · set r₀ := adjCoreRadiusOf r lam eps
      set nBar := dyadicDepthOf r lam eps
      set y := x - transVec i (dyadicRadius r₀ nBar) k
      set n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
      have hn1 : 1 ≤ n := le_max_left _ _
      have hrn_pos := dyadicRadius_pos hr0_pos n
      have hrPrev_pos := dyadicRadius_pos hr0_pos (n - 1)
      have hrel := dyadicRadius_rel (r₀ := r₀) hn1
      rw [defDeltaA_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel]
      have hsy0_le : sideSign i * y 0 ≤ dyadicRadius r₀ n := by
        have hspec := dyadicShellIndex_spec hr0_pos (one_le_dyadicDepthOf hle hcore)
          (s := sideSign i * y 0)
          (by
            by_contra hlt; push Not at hlt; apply h1
            rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
              simp only [hs, one_mul, neg_one_mul, neg_neg] at h2 h3 h4 hlt <;>
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
          (by dsimp only [y, r₀, nBar]; rw [dyadicRadius_adjCoreRadiusOf_depth]; exact hx0_side)
        exact hspec.2.2.2
      have hnum : |sideSign i * y 0 - y 1| ≤ 2 * dyadicRadius r₀ n := by
        have hy0_pos : 0 < sideSign i * y 0 := by linarith
        have hy1_lt : y 1 < sideSign i * y 0 := by linarith
        have h4r : 4 * dyadicRadius r₀ (n - 1) = 2 * dyadicRadius r₀ n := by linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖matMulVec (rotMat (grainAngle i θ)) x +
              (sideSign i * (k : ℝ) * τ * eps +
                sideSign i * (τ * eps / dyadicRadius r₀ n) *
                  (sideSign i * y 0 - y 1)) • b‖
          ≤ ‖matMulVec (rotMat (grainAngle i θ)) x‖ +
              ‖(sideSign i * (k : ℝ) * τ * eps +
                sideSign i * (τ * eps / dyadicRadius r₀ n) *
                  (sideSign i * y 0 - y 1)) • b‖ := norm_add_le _ _
        _ ≤ 2 * ‖x‖ + ((N : ℝ) * |τ * eps| + 2 * |τ * eps|) * bm := by
            rw [norm_smul, Real.norm_eq_abs]
            have hsc : |sideSign i * (k : ℝ) * τ * eps +
                sideSign i * (τ * eps / dyadicRadius r₀ n) * (sideSign i * y 0 - y 1)| ≤
                (N : ℝ) * |τ * eps| + 2 * |τ * eps| := by
              calc _ ≤ |sideSign i * (k : ℝ) * τ * eps| +
                      |sideSign i * (τ * eps / dyadicRadius r₀ n) * (sideSign i * y 0 - y 1)| :=
                    abs_add_le _ _
                _ ≤ (N : ℝ) * |τ * eps| + 2 * |τ * eps| := by
                    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
                    have ha1 : |sideSign i * (k : ℝ) * τ * eps| =
                        |sideSign i| * ((k : ℝ) * |τ * eps|) := by
                      rw [show sideSign i * (k : ℝ) * τ * eps =
                          sideSign i * ((k : ℝ) * (τ * eps)) by ring, abs_mul, abs_mul, hk_abs]
                    have ha2 : |sideSign i * (τ * eps / dyadicRadius r₀ n) *
                        (sideSign i * y 0 - y 1)| =
                        |sideSign i| * (|sideSign i * y 0 - y 1| / dyadicRadius r₀ n *
                          |τ * eps|) := by
                      rw [abs_mul, abs_mul, abs_div, abs_of_pos hrn_pos]; ring
                    rw [ha1, ha2]
                    have hd1 : |sideSign i * y 0 - y 1| / dyadicRadius r₀ n ≤ 2 :=
                      (div_le_iff₀ hrn_pos).mpr hnum
                    have h1'' : |sideSign i| * ((k : ℝ) * |τ * eps|) ≤
                        1 * ((N : ℝ) * |τ * eps|) := by
                      gcongr; linarith
                    have h2'' : |sideSign i| * (|sideSign i * y 0 - y 1| / dyadicRadius r₀ n *
                        |τ * eps|) ≤ 1 * (2 * |τ * eps|) := by
                      gcongr
                    linarith
            gcongr; exact hrot_bound _ x
        _ ≤ C := by dsimp [C]; nlinarith [abs_nonneg (τ * eps)]
    · set r₀ := adjCoreRadiusOf r lam eps
      set nBar := dyadicDepthOf r lam eps
      set y := x - transVec i (dyadicRadius r₀ nBar) k
      set n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
      have hn1 : 1 ≤ n := le_max_left _ _
      have hrn_pos := dyadicRadius_pos hr0_pos n
      have h2rn_pos : 0 < 2 * dyadicRadius r₀ n := mul_pos two_pos hrn_pos
      have hrPrev_pos := dyadicRadius_pos hr0_pos (n - 1)
      have hrel := dyadicRadius_rel (r₀ := r₀) hn1
      rw [defDeltaB_eq i θ τ eps (ne_of_gt hrPrev_pos) hrel]
      have hsy0_le : sideSign i * y 0 ≤ dyadicRadius r₀ n := by
        have hspec := dyadicShellIndex_spec hr0_pos (one_le_dyadicDepthOf hle hcore)
          (s := sideSign i * y 0)
          (by
            by_contra hlt; push Not at hlt; apply h1
            rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
              simp only [hs, one_mul, neg_one_mul, neg_neg] at h2 h3 h4 hlt <;>
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
          (by dsimp only [y, r₀, nBar]; rw [dyadicRadius_adjCoreRadiusOf_depth]; exact hx0_side)
        exact hspec.2.2.2
      have hnum : |sideSign i * y 0 + y 1| ≤ 4 * dyadicRadius r₀ n := by
        have hy0_pos : 0 < sideSign i * y 0 := by linarith
        have hy1_gt : -sideSign i * y 0 < y 1 := by linarith
        have hy1_lt : y 1 < sideSign i * y 0 := by linarith
        exact abs_le.mpr ⟨by linarith [hrn_pos], by linarith [hrn_pos]⟩
      calc ‖matMulVec (rotMat (grainAngle i θ)) x +
              (sideSign i * ((k : ℝ) + 1) * τ * eps -
                sideSign i * (τ * eps / (2 * dyadicRadius r₀ n)) *
                  (sideSign i * y 0 + y 1)) • b‖
          ≤ ‖matMulVec (rotMat (grainAngle i θ)) x‖ +
              ‖(sideSign i * ((k : ℝ) + 1) * τ * eps -
                sideSign i * (τ * eps / (2 * dyadicRadius r₀ n)) *
                  (sideSign i * y 0 + y 1)) • b‖ := norm_add_le _ _
        _ ≤ 2 * ‖x‖ + ((N : ℝ) * |τ * eps| + 2 * |τ * eps|) * bm := by
            rw [norm_smul, Real.norm_eq_abs]
            have hsc : |sideSign i * ((k : ℝ) + 1) * τ * eps -
                sideSign i * (τ * eps / (2 * dyadicRadius r₀ n)) * (sideSign i * y 0 + y 1)| ≤
                (N : ℝ) * |τ * eps| + 2 * |τ * eps| := by
              calc _ ≤ |sideSign i * ((k : ℝ) + 1) * τ * eps| +
                      |sideSign i * (τ * eps / (2 * dyadicRadius r₀ n)) *
                        (sideSign i * y 0 + y 1)| := by
                    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _
                _ ≤ (N : ℝ) * |τ * eps| + 2 * |τ * eps| := by
                    have hk1_abs : |(k : ℝ) + 1| = (k : ℝ) + 1 :=
                      abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)
                    have ha1 : |sideSign i * ((k : ℝ) + 1) * τ * eps| =
                        |sideSign i| * (((k : ℝ) + 1) * |τ * eps|) := by
                      rw [show sideSign i * ((k : ℝ) + 1) * τ * eps =
                          sideSign i * (((k : ℝ) + 1) * (τ * eps)) by ring,
                        abs_mul, abs_mul, hk1_abs]
                    have ha2 : |sideSign i * (τ * eps / (2 * dyadicRadius r₀ n)) *
                        (sideSign i * y 0 + y 1)| =
                        |sideSign i| * (|sideSign i * y 0 + y 1| / (2 * dyadicRadius r₀ n) *
                          |τ * eps|) := by
                      rw [abs_mul, abs_mul, abs_div, abs_of_pos h2rn_pos]; ring
                    rw [ha1, ha2]
                    have hd1 : |sideSign i * y 0 + y 1| / (2 * dyadicRadius r₀ n) ≤ 2 :=
                      (div_le_iff₀ h2rn_pos).mpr (by linarith [hnum])
                    have h1'' : |sideSign i| * (((k : ℝ) + 1) * |τ * eps|) ≤
                        1 * ((N : ℝ) * |τ * eps|) := by gcongr
                    have h2'' : |sideSign i| * (|sideSign i * y 0 + y 1| /
                        (2 * dyadicRadius r₀ n) * |τ * eps|) ≤ 1 * (2 * |τ * eps|) := by gcongr
                    linarith
            gcongr; exact hrot_bound _ x
        _ ≤ C := by dsimp [C]; nlinarith [abs_nonneg (τ * eps)]
  rw [globalDeformGen_eval]
  split_ifs with hlt hle0 hle2
  · exact hrot_le_C _
  · exact hdef_sq 0 r₁ b₁ hle₁ (le_max_left _ _) (le_max_left _ _)
      (by simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_zero]; linarith)
  · exact hdef_sq 1 r₂ b₂ hle₂ (le_max_right _ _) (le_max_right _ _)
      (by simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_one]; linarith)
  · exact hrot_le_C _

/-! ### Finite Pairwise-Disjoint Closed-Interval Cover in `\mathbb{R}` -/

private noncomputable def mergeSortedIntervals : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: tl =>
    if p.2 < q.1 then p :: mergeSortedIntervals (q :: tl)
    else mergeSortedIntervals ((p.1, max p.2 q.2) :: tl)
termination_by l => l.length

private lemma mergeSortedIntervals_spec {U : Set ℝ} :
    ∀ (l : List (ℝ × ℝ)),
      l.Pairwise (fun p q ↦ p.1 ≤ q.1) →
      (∀ p ∈ l, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U) →
      (∀ r ∈ mergeSortedIntervals l, r.1 < r.2 ∧ Icc r.1 r.2 ⊆ U) ∧
      (∀ r ∈ mergeSortedIntervals l, ∃ p ∈ l, p.1 ≤ r.1) ∧
      (mergeSortedIntervals l).Pairwise (fun r₁ r₂ ↦ r₁.2 < r₂.1) ∧
      (⋃ p ∈ l, Ioo p.1 p.2) ⊆ ⋃ r ∈ mergeSortedIntervals l, Ioo r.1 r.2
  | [], _, _ => by
    simp [mergeSortedIntervals]
  | [p], _, hv => by
    refine ⟨?_, ?_, by simp [mergeSortedIntervals], ?_⟩
    · intro r hr; simp only [mergeSortedIntervals, List.mem_singleton] at hr
      rw [hr]; exact hv p List.mem_cons_self
    · intro r hr; simp only [mergeSortedIntervals, List.mem_singleton] at hr
      rw [hr]; exact ⟨p, List.mem_cons_self, le_rfl⟩
    · simp [mergeSortedIntervals]
  | p :: q :: tl, hs, hv => by
    rw [List.pairwise_cons] at hs
    rcases hs with ⟨hp_all, hq_pw⟩
    have hpq1 : p.1 ≤ q.1 := hp_all q List.mem_cons_self
    have hpv := hv p List.mem_cons_self
    have hqv := hv q (List.mem_cons_of_mem p List.mem_cons_self)
    rw [mergeSortedIntervals]
    split_ifs with hlt
    · have ih := mergeSortedIntervals_spec (q :: tl) hq_pw
        fun s hs' ↦ hv s (List.mem_cons_of_mem p hs')
      rcases ih with ⟨ih_v, ih_hd, ih_pw, ih_cov⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with hr_eq | hr'
        · rw [hr_eq]; exact hpv
        · exact ih_v r hr'
      · intro r hr
        rcases List.mem_cons.mp hr with hr_eq | hr'
        · exact ⟨p, List.mem_cons_self, by rw [hr_eq]⟩
        · rcases ih_hd r hr' with ⟨s, hs', hsr⟩
          exact ⟨s, List.mem_cons_of_mem p hs', hsr⟩
      · rw [List.pairwise_cons]
        refine ⟨fun r hr ↦ ?_, ih_pw⟩
        rcases ih_hd r hr with ⟨s, hs', hsr⟩
        have hqs : q.1 ≤ s.1 := by
          rcases List.mem_cons.mp hs' with hs_eq | hs''
          · rw [hs_eq]
          · exact (List.pairwise_cons.mp hq_pw).1 s hs''
        linarith
      · intro x hx
        rcases mem_iUnion₂.mp hx with ⟨s, hs', hxs⟩
        rcases List.mem_cons.mp hs' with hs_eq | hs''
        · rw [hs_eq] at hxs
          exact mem_iUnion₂.mpr ⟨p, List.mem_cons_self, hxs⟩
        · have hsub := ih_cov (mem_iUnion₂.mpr ⟨s, hs'', hxs⟩)
          rcases mem_iUnion₂.mp hsub with ⟨r, hr, hxr⟩
          exact mem_iUnion₂.mpr ⟨r, List.mem_cons_of_mem p hr, hxr⟩
    · have hle : q.1 ≤ p.2 := not_lt.mp hlt
      let m : ℝ × ℝ := (p.1, max p.2 q.2)
      have hm_lt : m.1 < m.2 := lt_of_lt_of_le hpv.1 (le_max_left _ _)
      have hm_sub : Icc m.1 m.2 ⊆ U := by
        intro x hx
        rcases le_total x p.2 with hxp | hpx
        · exact hpv.2 ⟨hx.1, hxp⟩
        · rcases le_total p.2 q.2 with hpq2 | hqp2
          · have hmax : x ≤ q.2 := by simpa [m, max_eq_right hpq2] using hx.2
            exact hqv.2 ⟨le_trans hle hpx, hmax⟩
          · have hmax : x ≤ p.2 := by simpa [m, max_eq_left hqp2] using hx.2
            exact hpv.2 ⟨hx.1, hmax⟩
      have hpw' : (m :: tl).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
        rw [List.pairwise_cons] at hq_pw ⊢
        exact ⟨fun s hs' ↦ hp_all s (List.mem_cons_of_mem q hs'), hq_pw.2⟩
      have hv' : ∀ s ∈ m :: tl, s.1 < s.2 ∧ Icc s.1 s.2 ⊆ U := by
        intro s hs'
        rcases List.mem_cons.mp hs' with hs_eq | hs''
        · rw [hs_eq]; exact ⟨hm_lt, hm_sub⟩
        · exact hv s (List.mem_cons_of_mem p (List.mem_cons_of_mem q hs''))
      have ih := mergeSortedIntervals_spec (m :: tl) hpw' hv'
      rcases ih with ⟨ih_v, ih_hd, ih_pw, ih_cov⟩
      refine ⟨ih_v, ?_, ih_pw, ?_⟩
      · intro r hr
        rcases ih_hd r hr with ⟨s, hs', hsr⟩
        rcases List.mem_cons.mp hs' with hs_eq | hs''
        · rw [hs_eq] at hsr
          exact ⟨p, List.mem_cons_self, hsr⟩
        · exact ⟨s, List.mem_cons_of_mem p (List.mem_cons_of_mem q hs''), hsr⟩
      · intro x hx
        rcases mem_iUnion₂.mp hx with ⟨s, hs', hxs⟩
        have hsub : x ∈ ⋃ u ∈ m :: tl, Ioo u.1 u.2 := by
          rcases List.mem_cons.mp hs' with hs_eq | hs''
          · rw [hs_eq] at hxs
            exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self,
              ⟨hxs.1, lt_of_lt_of_le hxs.2 (le_max_left _ _)⟩⟩
          · rcases List.mem_cons.mp hs'' with hs_eq' | hs'''
            · rw [hs_eq'] at hxs
              exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self,
                ⟨lt_of_le_of_lt hpq1 hxs.1, lt_of_lt_of_le hxs.2 (le_max_right _ _)⟩⟩
            · exact mem_iUnion₂.mpr ⟨s, List.mem_cons_of_mem m hs''', hxs⟩
        exact ih_cov hsub
termination_by l => l.length

/-- Any compact subset `K` of an open set `U ⊆ ℝ` is covered by the interiors of finitely many
pairwise-disjoint closed intervals `[a_j, b_j] ⊆ U`. -/
theorem exists_disjoint_closed_intervals_cover {K U : Set ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ j, a j < b j) ∧
      (∀ j, Icc (a j) (b j) ⊆ U) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (Icc (a j₁) (b j₁)) (Icc (a j₂) (b j₂))) ∧
      K ⊆ ⋃ j, Ioo (a j) (b j) := by
  classical
  have hball : ∀ x ∈ K, ∃ r > 0, Icc (x - r) (x + r) ⊆ U := by
    intro x hx
    rcases Metric.isOpen_iff.mp hU x (hKU hx) with ⟨δ, hδ, hsub⟩
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  choose! r hr_pos hr_sub using hball
  have hcov : K ⊆ ⋃ x ∈ K, Ioo (x - r x) (x + r x) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, ⟨by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩⟩
  rcases hK.elim_finite_subcover_image (fun x _ ↦ isOpen_Ioo) hcov with ⟨F, hFK, hFin, hFcov⟩
  let raw := hFin.toFinset.toList.map fun x ↦ (x - r x, x + r x)
  let sorted := raw.mergeSort (fun p q ↦ p.1 ≤ q.1)
  have hsorted_pw : sorted.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    let instTr : IsTrans (ℝ × ℝ) (fun p q ↦ p.1 ≤ q.1) := ⟨fun _ _ _ ↦ le_trans⟩
    let instTot : Std.Total (fun p q : ℝ × ℝ ↦ p.1 ≤ q.1) := ⟨fun p q ↦ le_total p.1 q.1⟩
    exact @List.pairwise_mergeSort' _ (fun p q : ℝ × ℝ ↦ p.1 ≤ q.1)
      (fun p q ↦ inferInstanceAs (Decidable (p.1 ≤ q.1))) instTot instTr raw
  have hsorted_v : ∀ p ∈ sorted, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U := by
    intro p hp
    rw [List.mem_mergeSort] at hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hxK := hFK (hFin.mem_toFinset.mp (Finset.mem_toList.mp hx))
    exact ⟨by linarith [hr_pos x hxK], hr_sub x hxK⟩
  rcases mergeSortedIntervals_spec sorted hsorted_pw hsorted_v with
    ⟨hout_v, _, hout_pw, hout_cov⟩
  let out := mergeSortedIntervals sorted
  refine ⟨out.length, fun j ↦ out[j].1, fun j ↦ out[j].2,
    fun j ↦ (hout_v out[j] (List.getElem_mem _)).1,
    fun j ↦ (hout_v out[j] (List.getElem_mem _)).2,
    fun j₁ j₂ hne ↦ ?_,
    fun y hy ↦ ?_⟩
  · have hsep : ∀ {i₁ i₂ : Fin out.length}, i₁ < i₂ →
        Disjoint (Icc out[i₁].1 out[i₁].2) (Icc out[i₂].1 out[i₂].2) := by
      intro i₁ i₂ hlt
      have hlt' : out[i₁].2 < out[i₂].1 := List.Pairwise.rel_get_of_lt hout_pw hlt
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      linarith [hx₁.2, hx₂.1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep hlt
    · exact (hsep hgt).symm
  · have hy1 := hFcov hy
    rcases mem_iUnion₂.mp hy1 with ⟨x, hxF, hyx⟩
    have hy2 : y ∈ ⋃ p ∈ sorted, Ioo p.1 p.2 := by
      refine mem_iUnion₂.mpr ⟨(x - r x, x + r x), ?_, hyx⟩
      rw [List.mem_mergeSort]
      exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (hFin.mem_toFinset.mpr hxF), rfl⟩
    have hy3 := hout_cov hy2
    rcases mem_iUnion₂.mp hy3 with ⟨p, hp, hyp⟩
    rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
    exact mem_iUnion.mpr ⟨⟨idx, hidx⟩, hyp⟩

end Papers.arxiv_2604_20287
