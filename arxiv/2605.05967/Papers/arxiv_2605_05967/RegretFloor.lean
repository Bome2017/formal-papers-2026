module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.RegretFloorBounds

/-!
# Asymptotic Per-Round Regret Floor and Interior-Cusp Approximation Bounds

Formalizes Appendix C.3 of `main.tex`
(`arXiv:2605.05967v1`, lines 1182–1251), verified against standard Lean axioms:

1. **Asymptotic per-round regret & polynomial approximation error**: `upperAsymptoticRegret`,
   `lowerAsymptoticRegret`, `polyApproxError` (`_def`, `_nonneg`, `_antitone`, `_const_sub`),
   `paradoxRatio`, and `paradoxLimInf`.
2. **Dzyadyk–Timan disproof for `1 - √x` on `[0, 1]`**: while `oneSubSqrtMap` is `1/2`-Hölder
   continuous (`holderWith_oneSubSqrtMap`), endpoint square-root approximation achieves
   `O(1 / m)` rate (`polyApproxError_oneSubSqrtMap_le`), yielding `paradoxLimInf oneSubSqrtMap = 0`
   (`tendsto_paradoxRatio_oneSubSqrtMap_zero`, `paradoxLimInf_oneSubSqrtMap_eq_zero`), refuting
   `\eqref{eq:paradox_condition}` for `1 - √x` in `main.tex:1219-1226`.
3. **Repaired interior-cusp witness `1 - √|2x - 1|`**: `oneSubSqrtAbsTwoSubOneMap` on `[0, 1]` is
   `1/2`-Hölder (`holderWith_oneSubSqrtAbsTwoSubOneMap`), satisfies exact `Θ(1 / √m)`
   approximation bounds (`polyApproxError_oneSubSqrtAbsTwoSubOneMap_bounds`), and satisfies
   `0 < c_f` (`paradoxLimInf_oneSubSqrtAbsTwoSubOneMap_pos`) while `polyApproxError → 0`.
4. **Persistent regret floor mechanism**: vanishing upper bound for `1 - √x`
   (`tendsto_upperAsymptoticRegret_zero_of_oneSubSqrt`) contrasted with a positive lower
   asymptotic regret floor on `1 - √|2x - 1|` (`lowerAsymptoticRegret_floor_of_cusp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Asymptotic Per-Round Regret and Polynomial Approximation Error -/

section RegretDefinitions

/-- Upper asymptotic per-round regret `limsup_{n → ∞} R(n) / n`. -/
def upperAsymptoticRegret (R : ℕ → ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ R n / (n : ℝ)) Filter.atTop

/-- Definitional equality for `upperAsymptoticRegret`. -/
lemma upperAsymptoticRegret_def (R : ℕ → ℝ) :
    upperAsymptoticRegret R = Filter.limsup (fun n : ℕ ↦ R n / (n : ℝ)) Filter.atTop := by
  unfold upperAsymptoticRegret; rfl

/-- Lower asymptotic per-round regret `liminf_{n → ∞} R(n) / n`. -/
def lowerAsymptoticRegret (R : ℕ → ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ R n / (n : ℝ)) Filter.atTop

/-- Definitional equality for `lowerAsymptoticRegret`. -/
lemma lowerAsymptoticRegret_def (R : ℕ → ℝ) :
    lowerAsymptoticRegret R = Filter.liminf (fun n : ℕ ↦ R n / (n : ℝ)) Filter.atTop := by
  unfold lowerAsymptoticRegret; rfl

/-- Best degree-`m` uniform polynomial approximation error `ε_m(f)` on `[0, 1]`. -/
def polyApproxError (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) : ℝ :=
  MvPolynomial.bestPolyErrorIcc 0 1 m f

/-- Definitional equality for `polyApproxError`. -/
lemma polyApproxError_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    polyApproxError f m = MvPolynomial.bestPolyErrorIcc 0 1 m f := by
  unfold polyApproxError; rfl

/-- The uniform polynomial approximation error `polyApproxError f m` is nonnegative. -/
theorem polyApproxError_nonneg (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    0 ≤ polyApproxError f m := MvPolynomial.bestPolyErrorIcc_nonneg 0 1 m f

/-- The uniform polynomial approximation error `polyApproxError f` is antitone in degree `m`. -/
theorem polyApproxError_antitone (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Antitone (polyApproxError f) := MvPolynomial.bestPolyErrorIcc_antitone 0 1 f

/-- Best uniform polynomial approximation error on `[a, b]` is invariant under `c - f`. -/
theorem bestPolyErrorIcc_const_sub (a b : ℝ) (c : ℝ) (f : C(Set.Icc a b, ℝ)) (m : ℕ) :
    MvPolynomial.bestPolyErrorIcc a b m (ContinuousMap.const (Set.Icc a b) c - f) =
      MvPolynomial.bestPolyErrorIcc a b m f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hPdist⟩ := MvPolynomial.exists_bestPolyApproxIcc a b m f
    have hmem : ContinuousMap.const (Set.Icc a b) c - P ∈
        MvPolynomial.polySubmoduleIcc a b m :=
      Submodule.sub_mem _ (MvPolynomial.const_mem_polySubmoduleIcc a b m c) hP
    refine (MvPolynomial.bestPolyErrorIcc_le_of_mem _ hmem).trans ?_
    have hnorm : ‖(ContinuousMap.const (Set.Icc a b) c - f) -
        (ContinuousMap.const (Set.Icc a b) c - P)‖ = ‖f - P‖ := by
      rw [show (ContinuousMap.const (Set.Icc a b) c - f) -
          (ContinuousMap.const (Set.Icc a b) c - P) = -(f - P) by ext x; simp, norm_neg]
    exact (hnorm.trans hPdist).le
  · obtain ⟨Q, hQ, hQdist⟩ :=
      MvPolynomial.exists_bestPolyApproxIcc a b m (ContinuousMap.const (Set.Icc a b) c - f)
    have hmem : ContinuousMap.const (Set.Icc a b) c - Q ∈
        MvPolynomial.polySubmoduleIcc a b m :=
      Submodule.sub_mem _ (MvPolynomial.const_mem_polySubmoduleIcc a b m c) hQ
    refine (MvPolynomial.bestPolyErrorIcc_le_of_mem f hmem).trans ?_
    have hnorm : ‖f - (ContinuousMap.const (Set.Icc a b) c - Q)‖ =
        ‖(ContinuousMap.const (Set.Icc a b) c - f) - Q‖ := by
      rw [show f - (ContinuousMap.const (Set.Icc a b) c - Q) =
          -((ContinuousMap.const (Set.Icc a b) c - f) - Q) by
            ext x
            simp only [ContinuousMap.coe_sub, ContinuousMap.neg_apply,
              ContinuousMap.const_apply, Pi.sub_apply]
            ring,
        norm_neg]
    exact (hnorm.trans hQdist).le

/-- Uniform polynomial approximation error on `[0, 1]` is invariant under `c - f`. -/
theorem polyApproxError_const_sub (c : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    polyApproxError (ContinuousMap.const (Set.Icc (0 : ℝ) 1) c - f) m = polyApproxError f m :=
  bestPolyErrorIcc_const_sub 0 1 c f m

/-- Scaled approximation ratio `√m * ε_m(f)`. -/
def paradoxRatio (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) : ℝ :=
  Real.sqrt (m : ℝ) * polyApproxError f m

/-- Definitional equality for `paradoxRatio`. -/
lemma paradoxRatio_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    paradoxRatio f m = Real.sqrt (m : ℝ) * polyApproxError f m := by
  unfold paradoxRatio; rfl

/-- Limit inferior `c_f = liminf_{m → ∞} √m * ε_m(f)` from `\eqref{eq:paradox_condition}`. -/
def paradoxLimInf (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  Filter.liminf (paradoxRatio f) Filter.atTop

/-- Definitional equality for `paradoxLimInf`. -/
lemma paradoxLimInf_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    paradoxLimInf f = Filter.liminf (paradoxRatio f) Filter.atTop := by
  unfold paradoxLimInf; rfl

end RegretDefinitions

/-! ### 2. Disproof of `\eqref{eq:paradox_condition}` for `1 - √x` on `[0, 1]` -/

section OneSubSqrtDisproof

/-- Continuous map `x ↦ 1 - √x` on `[0, 1]`. -/
def oneSubSqrtMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1 - MvPolynomial.sqrtMap

/-- Pointwise evaluation of `oneSubSqrtMap`. -/
@[simp, grind =] theorem oneSubSqrtMap_apply (x : Set.Icc (0 : ℝ) 1) :
    oneSubSqrtMap x = 1 - Real.sqrt x.1 := by
  unfold oneSubSqrtMap; simp

/-- The function `oneSubSqrtMap` is `1/2`-Hölder continuous on `[0, 1]` with constant `1`. -/
theorem holderWith_oneSubSqrtMap : HolderWith 1 (1 / 2 : ℝ≥0) oneSubSqrtMap := by
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq,
    show dist x y = |x.1 - y.1| from Real.dist_eq x.1 y.1,
    oneSubSqrtMap_apply, oneSubSqrtMap_apply,
    show (1 - Real.sqrt x.1) - (1 - Real.sqrt y.1) = -(Real.sqrt x.1 - Real.sqrt y.1) by ring,
    abs_neg, show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (abs_sqrt_sub_sqrt_le x.1 y.1)

/-- `polyApproxError oneSubSqrtMap m` equals `MvPolynomial.bestPolyErrorIcc (-1) 1 (2 * m) absMap`.
-/
theorem polyApproxError_oneSubSqrtMap_eq (m : ℕ) :
    polyApproxError oneSubSqrtMap m =
      MvPolynomial.bestPolyErrorIcc (-1) 1 (2 * m) MvPolynomial.absMap := by
  rw [polyApproxError_def, oneSubSqrtMap, bestPolyErrorIcc_const_sub,
    MvPolynomial.bestPolyErrorIcc_zero_one_sqrt_eq]

/-- **Endpoint `O(1 / m)` polynomial approximation rate for `1 - √x`**: by Dzyadyk–Timan /
Bernstein's `Θ(1/k)` estimate for `|u|` on `[-1, 1]` under `u² = x`,
`polyApproxError oneSubSqrtMap m ≤ c₂ / (2 * m)`. -/
theorem polyApproxError_oneSubSqrtMap_le :
    ∃ c₂ > 0, ∀ m : ℕ, 1 ≤ m → polyApproxError oneSubSqrtMap m ≤ c₂ / (2 * (m : ℝ)) := by
  obtain ⟨c₁, _, c₂, hc₂, hbounds⟩ := MvPolynomial.bestPolyErrorIcc_neg_one_one_abs_bounds
  refine ⟨c₂, hc₂, fun m hm ↦ ?_⟩
  rw [polyApproxError_oneSubSqrtMap_eq]
  have h2m : 1 ≤ 2 * m := by omega
  simpa [Nat.cast_mul, Nat.cast_ofNat] using (hbounds (2 * m) h2m).2

/-- **Disproof of `\eqref{eq:paradox_condition}` for `1 - √x` (convergence to zero)**:
`√m * ε_m(1 - √·) → 0` as `m → ∞`. -/
theorem tendsto_paradoxRatio_oneSubSqrtMap_zero :
    Filter.Tendsto (paradoxRatio oneSubSqrtMap) Filter.atTop (𝓝 0) := by
  obtain ⟨c₂, hc₂, hle⟩ := polyApproxError_oneSubSqrtMap_le
  have h_bound : ∀ᶠ m : ℕ in Filter.atTop,
      paradoxRatio oneSubSqrtMap m ≤ (c₂ / 2) / Real.sqrt (m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    rw [paradoxRatio_def]
    calc Real.sqrt (m : ℝ) * polyApproxError oneSubSqrtMap m
        ≤ Real.sqrt (m : ℝ) * (c₂ / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hle m hm) (Real.sqrt_nonneg _)
      _ = (c₂ / 2) / Real.sqrt (m : ℝ) := by
          have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            (Real.mul_self_sqrt hm_pos.le).symm
          conv_lhs => rhs; rw [hm_sq]
          field_simp [hsqrt_pos.ne']
  have h_zero : Filter.Tendsto (fun m : ℕ ↦ (c₂ / 2) / Real.sqrt (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
    (Filter.Eventually.of_forall fun m ↦
      mul_nonneg (Real.sqrt_nonneg _) (polyApproxError_nonneg _ _))
    h_bound

/-- **Refutation of `\eqref{eq:paradox_condition}` for `f(x) = 1 - √x`**:
`c_f = liminf_{m → ∞} √m * ε_m(f) = 0`, contradicting `c_f > 0` in `main.tex:1219-1226`. -/
theorem paradoxLimInf_oneSubSqrtMap_eq_zero : paradoxLimInf oneSubSqrtMap = 0 :=
  tendsto_paradoxRatio_oneSubSqrtMap_zero.liminf_eq

end OneSubSqrtDisproof

/-! ### 3. Repaired Interior-Cusp Witness `f_cusp(x) = 1 - √|2x - 1|` (`c_f > 0`) -/

section InteriorCuspWitness

/-- Continuous interior-cusp map `x ↦ 1 - √|2x - 1|` on `[0, 1]`. -/
def oneSubSqrtAbsTwoSubOneMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ 1 - Real.sqrt |2 * x.1 - 1|,
    continuous_const.sub (Real.continuous_sqrt.comp
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs))⟩

/-- Pointwise evaluation of `oneSubSqrtAbsTwoSubOneMap`. -/
@[simp, grind =] theorem oneSubSqrtAbsTwoSubOneMap_apply (x : Set.Icc (0 : ℝ) 1) :
    oneSubSqrtAbsTwoSubOneMap x = 1 - Real.sqrt |2 * x.1 - 1| := by
  unfold oneSubSqrtAbsTwoSubOneMap; rfl

/-- The interior-cusp map `oneSubSqrtAbsTwoSubOneMap` is `1/2`-Hölder continuous on `[0, 1]` with
constant `√2`. -/
theorem holderWith_oneSubSqrtAbsTwoSubOneMap :
    HolderWith (Real.toNNReal (Real.sqrt 2)) (1 / 2 : ℝ≥0) oneSubSqrtAbsTwoSubOneMap := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq,
    show dist x y = |x.1 - y.1| from Real.dist_eq x.1 y.1,
    oneSubSqrtAbsTwoSubOneMap_apply, oneSubSqrtAbsTwoSubOneMap_apply,
    show (1 - Real.sqrt |2 * x.1 - 1|) - (1 - Real.sqrt |2 * y.1 - 1|) =
      -(Real.sqrt |2 * x.1 - 1| - Real.sqrt |2 * y.1 - 1|) by ring,
    abs_neg, show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg 2),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |(Real.sqrt |2 * x.1 - 1| - Real.sqrt |2 * y.1 - 1|)|
      ≤ Real.sqrt |(|2 * x.1 - 1| - |2 * y.1 - 1|)| := abs_sqrt_sub_sqrt_le _ _
    _ ≤ Real.sqrt |(2 * x.1 - 1) - (2 * y.1 - 1)| :=
        Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub _ _)
    _ = Real.sqrt (2 * |x.1 - y.1|) := by
        rw [show (2 * x.1 - 1) - (2 * y.1 - 1) = 2 * (x.1 - y.1) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Affine rescaling identity:
`polyApproxError oneSubSqrtAbsTwoSubOneMap m = MvPolynomial.bestPolyErrorIcc (-1) 1 m sqrtAbsMap`.
-/
theorem polyApproxError_oneSubSqrtAbsTwoSubOneMap_eq (m : ℕ) :
    polyApproxError oneSubSqrtAbsTwoSubOneMap m =
      MvPolynomial.bestPolyErrorIcc (-1) 1 m sqrtAbsMap := by
  rw [polyApproxError_def]
  set f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ Real.sqrt |2 * x.1 - 1|,
      Real.continuous_sqrt.comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)⟩
  have heq : oneSubSqrtAbsTwoSubOneMap = ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1 - f₀ := by
    ext x; rfl
  rw [heq, bestPolyErrorIcc_const_sub]
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.bestPolyErrorIcc_def (-1) 1 m sqrtAbsMap]
    have hmem0 : (0 : C(Set.Icc (-1 : ℝ) 1, ℝ)) ∈ MvPolynomial.polySubmoduleIcc (-1) 1 m :=
      (MvPolynomial.polySubmoduleIcc (-1) 1 m).zero_mem
    refine (Metric.le_infDist ⟨0, hmem0⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]; obtain ⟨q, hq_deg, rfl⟩ := MvPolynomial.mem_polySubmoduleIcc_iff.mp hQ
    let p : Polynomial ℝ := q.comp (Polynomial.C 2 * Polynomial.X - 1)
    have hp_deg : p.natDegree ≤ m := by
      have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
      exact Polynomial.natDegree_comp.trans_le (by nlinarith)
    refine (MvPolynomial.bestPolyErrorIcc_le_of_mem f₀
      (MvPolynomial.mem_polySubmoduleIcc_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have hpt := (sqrtAbsMap - MvPolynomial.evalOnIcc (-1) 1 q).norm_coe_le_norm
      ⟨2 * x.1 - 1, by linarith [x.2.1], by linarith [x.2.2]⟩
    simpa [ContinuousMap.sub_apply, sqrtAbsMap_apply, MvPolynomial.evalOnIcc_apply,
      Real.norm_eq_abs, f₀, p, Polynomial.eval_comp] using hpt
  · rw [MvPolynomial.bestPolyErrorIcc_def 0 1 m f₀]
    have hmem0 : (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ MvPolynomial.polySubmoduleIcc 0 1 m :=
      (MvPolynomial.polySubmoduleIcc 0 1 m).zero_mem
    refine (Metric.le_infDist ⟨0, hmem0⟩).mpr fun P hP ↦ ?_
    rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := MvPolynomial.mem_polySubmoduleIcc_iff.mp hP
    let q : Polynomial ℝ := p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))
    have hq_deg : q.natDegree ≤ m := by
      have hlin : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_add_le _ _).trans (by simp))
      exact Polynomial.natDegree_comp.trans_le (by nlinarith)
    refine (MvPolynomial.bestPolyErrorIcc_le_of_mem sqrtAbsMap
      (MvPolynomial.mem_polySubmoduleIcc_iff.mpr ⟨q, hq_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro u
    have hpt := (f₀ - MvPolynomial.evalOnIcc 0 1 p).norm_coe_le_norm
      ⟨(u.1 + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩
    have harg1 : 2 * ((u.1 + 1) / 2) - 1 = u.1 := by ring
    have harg2 : (1 / 2 : ℝ) * (u.1 + 1) = (u.1 + 1) / 2 := by ring
    simp only [ContinuousMap.sub_apply, MvPolynomial.evalOnIcc_apply,
      Real.norm_eq_abs, f₀, ContinuousMap.coe_mk, harg1] at hpt
    rw [ContinuousMap.sub_apply, sqrtAbsMap_apply, MvPolynomial.evalOnIcc_apply,
      Real.norm_eq_abs]
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, harg2]
    exact hpt

/-- **Repaired interior-cusp rate for `f_cusp(x) = 1 - √|2x - 1|` on `[0, 1]`**:
`c₁ / √m ≤ polyApproxError oneSubSqrtAbsTwoSubOneMap m ≤ c₂ / √m` for all `m ≥ 1`. -/
theorem polyApproxError_oneSubSqrtAbsTwoSubOneMap_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m : ℕ, 1 ≤ m →
      c₁ / Real.sqrt (m : ℝ) ≤ polyApproxError oneSubSqrtAbsTwoSubOneMap m ∧
        polyApproxError oneSubSqrtAbsTwoSubOneMap m ≤ c₂ / Real.sqrt (m : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := bestPolyErrorIcc_neg_one_one_sqrtAbs_bounds
  refine ⟨c₁, hc₁, c₂, hc₂, fun m hm ↦ ?_⟩
  rw [polyApproxError_oneSubSqrtAbsTwoSubOneMap_eq]
  exact hbounds m hm

/-- The uniform polynomial approximation error `ε_m(f_cusp)` vanishes as `m → ∞`. -/
theorem tendsto_polyApproxError_oneSubSqrtAbsTwoSubOneMap_zero :
    Filter.Tendsto (polyApproxError oneSubSqrtAbsTwoSubOneMap) Filter.atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hbounds⟩ := polyApproxError_oneSubSqrtAbsTwoSubOneMap_bounds
  have h_top : ∀ᶠ m : ℕ in Filter.atTop,
      polyApproxError oneSubSqrtAbsTwoSubOneMap m ≤ c₂ / Real.sqrt (m : ℝ) :=
    Filter.eventually_ge_atTop 1 |>.mono fun m hm ↦ (hbounds m hm).2
  have h_zero : Filter.Tendsto (fun m : ℕ ↦ c₂ / Real.sqrt (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
    (Filter.Eventually.of_forall fun m ↦ polyApproxError_nonneg _ m) h_top

/-- **Positive paradox constant for `1 - √|2x - 1|`**:
`0 < paradoxLimInf oneSubSqrtAbsTwoSubOneMap`, satisfying `\eqref{eq:paradox_condition}`. -/
theorem paradoxLimInf_oneSubSqrtAbsTwoSubOneMap_pos :
    0 < paradoxLimInf oneSubSqrtAbsTwoSubOneMap := by
  obtain ⟨c₁, hc₁, c₂, _, hbounds⟩ := polyApproxError_oneSubSqrtAbsTwoSubOneMap_bounds
  have h_ev : ∀ᶠ m : ℕ in Filter.atTop, c₁ ≤ paradoxRatio oneSubSqrtAbsTwoSubOneMap m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    rw [paradoxRatio_def]
    calc c₁ = Real.sqrt (m : ℝ) * (c₁ / Real.sqrt (m : ℝ)) := by
          field_simp [hsqrt_pos.ne']
      _ ≤ Real.sqrt (m : ℝ) * polyApproxError oneSubSqrtAbsTwoSubOneMap m :=
          mul_le_mul_of_nonneg_left (hbounds m hm).1 hsqrt_pos.le
  have h_ub : ∀ᶠ m : ℕ in Filter.atTop, paradoxRatio oneSubSqrtAbsTwoSubOneMap m ≤ c₂ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    rw [paradoxRatio_def]
    calc Real.sqrt (m : ℝ) * polyApproxError oneSubSqrtAbsTwoSubOneMap m
        ≤ Real.sqrt (m : ℝ) * (c₂ / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbounds m hm).2 hsqrt_pos.le
      _ = c₂ := by field_simp [hsqrt_pos.ne']
  have h_le : c₁ ≤ paradoxLimInf oneSubSqrtAbsTwoSubOneMap := by
    rw [paradoxLimInf_def]
    refine Filter.le_liminf_of_le
      ⟨c₂, fun b hb ↦ let ⟨m, hbm, hm2⟩ := (hb.and h_ub).exists; hbm.trans hm2⟩ h_ev
  exact lt_of_lt_of_le hc₁ h_le

end InteriorCuspWitness

/-! ### 4. Persistent Regret Floor Mechanism (`main.tex:1196-1231`) -/

section RegretFloorMechanism

/-- **Vanishing upper regret bound for `1 - √x`**: for any algorithm family whose upper asymptotic
per-round regret satisfies `\overline R_m ≤ C * √m * ε_m(1 - √·)`, the upper bound vanishes as
`m → ∞`. -/
theorem tendsto_upperAsymptoticRegret_zero_of_oneSubSqrt
    {C : ℝ} {R : ℕ → ℕ → ℝ}
    (h_nonneg : ∀ m n : ℕ, 0 ≤ R m n)
    (h_upper : ∀ m : ℕ,
      upperAsymptoticRegret (R m) ≤ C * paradoxRatio oneSubSqrtMap m) :
    Filter.Tendsto (fun m : ℕ ↦ upperAsymptoticRegret (R m)) Filter.atTop (𝓝 0) := by
  have h_zero : Filter.Tendsto (fun m : ℕ ↦ C * paradoxRatio oneSubSqrtMap m)
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_paradoxRatio_oneSubSqrtMap_zero
  have h_nn : ∀ m : ℕ, 0 ≤ upperAsymptoticRegret (R m) := fun m ↦ by
    rw [upperAsymptoticRegret_def]
    by_cases hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ R m n / (n : ℝ))
    · exact Filter.le_limsup_of_le hbdd fun b hb ↦
        let ⟨n, hn⟩ := hb.exists
        le_trans (div_nonneg (h_nonneg m n) (Nat.cast_nonneg n)) hn
    · have hempty : {a : ℝ | ∀ᶠ n : ℕ in Filter.atTop, R m n / (n : ℝ) ≤ a} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hbdd ⟨a, ha⟩
      rw [Filter.limsup_eq, hempty, Real.sInf_empty]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
    (Filter.Eventually.of_forall h_nn) (Filter.Eventually.of_forall h_upper)

/-- On `[0, 1]`, `oneSubSqrtAbsTwoSubOneMap` achieves its unique global maximum `1` at `x = 1/2`,
with instantaneous regret `1 - f_cusp(x) = √|2x - 1|`. -/
theorem oneSubSqrtAbsTwoSubOneMap_subopt_gap (x : Set.Icc (0 : ℝ) 1) :
    oneSubSqrtAbsTwoSubOneMap ⟨1 / 2, by norm_num, by norm_num⟩ - oneSubSqrtAbsTwoSubOneMap x =
      Real.sqrt |2 * x.1 - 1| := by
  simp [oneSubSqrtAbsTwoSubOneMap_apply]

/-- Any point `x ∈ [0, 1] \ (1/4, 3/4)` has instantaneous regret at least `1 / √2` for
`oneSubSqrtAbsTwoSubOneMap`. -/
theorem oneSubSqrtAbsTwoSubOneMap_subopt_gap_outer {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ 1 / 4 ∨ 3 / 4 ≤ x.1) :
    1 / Real.sqrt 2 ≤
      oneSubSqrtAbsTwoSubOneMap ⟨1 / 2, by norm_num, by norm_num⟩ -
        oneSubSqrtAbsTwoSubOneMap x := by
  rw [oneSubSqrtAbsTwoSubOneMap_subopt_gap]
  have habs : 1 / 2 ≤ |2 * x.1 - 1| := by
    rcases hx with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hsqrt : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt |2 * x.1 - 1| := Real.sqrt_le_sqrt habs
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

/-- **Persistent asymptotic regret floor on `1 - √|2x - 1|`**:
if for each large feature dimension `m`, the confidence floor prevents elimination of the outer
region `[0, 1/4] ∪ [3/4, 1]` so that an algorithm maintains bounded per-round regret with
asymptotic exploration mass at least `p₀ > 0` outside `(1/4, 3/4)` (as in Chebyshev/G-optimal
phased elimination), then `0 < p₀ / √2 ≤ lowerAsymptoticRegret (R m)` for all large `m`, even
though `polyApproxError oneSubSqrtAbsTwoSubOneMap m → 0`. -/
theorem lowerAsymptoticRegret_floor_of_cusp {p₀ : ℝ} (hp₀ : 0 < p₀)
    {R : ℕ → ℕ → ℝ}
    (h_bdd : ∀ m : ℕ, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ R m n / (n : ℝ)))
    (h_floor : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      p₀ * (1 / Real.sqrt 2) ≤ R m n / (n : ℝ)) :
    (∃ m₀ : ℕ, ∀ m ≥ m₀,
      0 < lowerAsymptoticRegret (R m) ∧ p₀ / Real.sqrt 2 ≤ lowerAsymptoticRegret (R m)) ∧
      Filter.Tendsto (polyApproxError oneSubSqrtAbsTwoSubOneMap) Filter.atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := h_floor
  refine ⟨⟨m₀, fun m hm ↦ ?_⟩, tendsto_polyApproxError_oneSubSqrtAbsTwoSubOneMap_zero⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, p₀ / Real.sqrt 2 ≤ R m n / (n : ℝ) := by
    filter_upwards [hm₀ m hm] with n hn
    simpa [div_eq_mul_inv] using hn
  obtain ⟨B, hB⟩ := h_bdd m
  have hle : p₀ / Real.sqrt 2 ≤ lowerAsymptoticRegret (R m) := by
    rw [lowerAsymptoticRegret_def]
    exact Filter.le_liminf_of_le
      ⟨B, fun b hb ↦ let ⟨n, hbn, hnB⟩ := (hb.and hB).exists; hbn.trans hnB⟩ hev
  exact ⟨lt_of_lt_of_le (div_pos hp₀ (Real.sqrt_pos.mpr zero_lt_two)) hle, hle⟩

end RegretFloorMechanism

end Papers.arxiv_2605_05967

end
