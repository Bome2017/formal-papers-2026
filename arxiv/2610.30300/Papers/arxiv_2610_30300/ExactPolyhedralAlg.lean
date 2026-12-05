module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.LocalDynamics
public import Papers.arxiv_2610_30300.NNLSDirection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Polyhedral Algorithm for `Q = t I` and Positivity-Preserving Limiter

Formalization of Algorithm 1, Theorem 4.2
(`\label{thm:finite_tI}`: closed-form trajectory, strict normal-norm increase without `(SCC)`,
termination in `≤ 2^m - 1` steps, and KKT optimality or recession-ray unboundedness), and the
Section 6.1 positivity-preserving mass-conserving limiter from
Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon (`arXiv:2610.30300`).

## Source correspondence

Read against `sections/{1_introduction,3_main-results_II,
4_numerics}.tex` (`arXiv:2610.30300`):
- `\label{alg:quad_prog}`, `\label{eq:tI_iteration}` (`1_introduction.tex` 22–43,
  `3_main-results_II.tex` 59–66): `tIStopThreshold`, `exactTINext`, `exactTIIter`,
  `exactTIBreakpoint` (reusing `deltaTI` from `LocalDynamics.lean`).
- `\label{thm:finite_tI}` (`3_main-results_II.tex` 69–118): `thm_finite_tI_trajectory`,
  `thm_finite_tI_termination`, `thm_finite_tI_optimality`, `thm_finite_tI`.
- `\label{eq:limiter_qp}`, Section 6.1 (`4_numerics.tex` 11–37): `limiterMatrix`, `limiterRhs`,
  `IsLimiterFeasible`, `limiterObj`, `IsLimiterOptimal`, `limiterInit`, `waterFillingVec`,
  `exists_waterFilling_mass_eq`, `isQPKKT_waterFilling`, `isLimiterOptimal_iff_eq_waterFilling`,
  `limiter_alg1_converges_to_waterFilling`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl

section ExactTIIteration
variable {m n : ℕ} {t : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x x₀ : EuclideanSpace ℝ (Fin n)}

/-- Stopping threshold `1 / t` in `ℝ≥0∞` for the exact `Q = t • 1` algorithm (`⊤` for `t ≤ 0`). -/
def tIStopThreshold (t : ℝ) : ℝ≥0∞ := (1 : ℝ≥0∞) / ENNReal.ofReal t
theorem tIStopThreshold_def (t : ℝ) : tIStopThreshold t = (1 : ℝ≥0∞) / ENNReal.ofReal t := by rfl
@[simp, grind =] theorem tIStopThreshold_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    tIStopThreshold t = ⊤ := by simp [tIStopThreshold_def, ENNReal.ofReal_of_nonpos ht]
@[simp, grind =] theorem tIStopThreshold_of_pos {t : ℝ} (ht : 0 < t) :
    tIStopThreshold t = ENNReal.ofReal t⁻¹ := by
  rw [tIStopThreshold_def, one_div, ENNReal.ofReal_inv_of_pos ht]
theorem tIStopThreshold_pos (t : ℝ) : 0 < tIStopThreshold t := by
  by_cases ht : 0 < t
  · rw [tIStopThreshold_of_pos ht]; exact ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)
  · rw [tIStopThreshold_of_nonpos (not_lt.mp ht)]; exact ENNReal.zero_lt_top

theorem ennreal_ofReal_deltaTI_lt_tIStopThreshold {t τ : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (deltaTI t τ) < tIStopThreshold t := by
  rcases ht.eq_or_lt with rfl | hp
  · rw [tIStopThreshold_of_nonpos le_rfl]; exact ENNReal.ofReal_lt_top
  · rw [tIStopThreshold_of_pos hp, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp),
      deltaTI_of_ne_zero hp.ne', inv_eq_one_div, div_lt_div_iff_of_pos_right hp]
    linarith [Real.exp_pos (-t * τ)]

/-- Single step of the exact `Q = t • 1` polyhedral iteration `exactTIIter`. -/
def exactTINext (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if deltaFeas (t • 1) A b c x < tIStopThreshold t then
    x + (deltaFeas (t • 1) A b c x).toReal • slowDirection (t • 1) A b c x
  else x
theorem exactTINext_def (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    exactTINext t A b c x = if deltaFeas (t • 1) A b c x < tIStopThreshold t then
      x + (deltaFeas (t • 1) A b c x).toReal • slowDirection (t • 1) A b c x else x := by rfl
theorem exactTINext_of_lt (hlt : deltaFeas (t • 1) A b c x < tIStopThreshold t) :
    exactTINext t A b c x =
      x + (deltaFeas (t • 1) A b c x).toReal • slowDirection (t • 1) A b c x := by
  simp [exactTINext_def, hlt]
theorem exactTINext_of_le (hle : tIStopThreshold t ≤ deltaFeas (t • 1) A b c x) :
    exactTINext t A b c x = x := by simp [exactTINext_def, not_lt.mpr hle]
theorem exactTINext_mem_qpPolyhedron (hx : x ∈ qpPolyhedron A b) :
    exactTINext t A b c x ∈ qpPolyhedron A b := by
  rw [exactTINext_def]; split_ifs with hlt
  · exact (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx ENNReal.toReal_nonneg).mpr
      (ENNReal.ofReal_toReal hlt.ne_top).le
  · exact hx

/-- Sequence of iterates `x^(k)` generated by the exact `Q = t • 1` algorithm initialized at
`x₀`. -/
def exactTIIter (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => exactTINext t A b c (exactTIIter t A b c x₀ k)
@[simp] theorem exactTIIter_zero (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : exactTIIter t A b c x₀ 0 = x₀ := by rfl
@[simp] theorem exactTIIter_succ (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    exactTIIter t A b c x₀ (k + 1) = exactTINext t A b c (exactTIIter t A b c x₀ k) := by rfl
theorem exactTIIter_mem_qpPolyhedron (hx₀ : x₀ ∈ qpPolyhedron A b) :
    ∀ k : ℕ, exactTIIter t A b c x₀ k ∈ qpPolyhedron A b
  | 0 => hx₀
  | k + 1 => exactTINext_mem_qpPolyhedron (exactTIIter_mem_qpPolyhedron hx₀ k)

/-- Breakpoint schedule `τ^(k)` in `ℝ≥0∞` for the exact `Q = t • 1` trajectory (`⊤` once
stopped). -/
def exactTIBreakpoint (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => if deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k) < tIStopThreshold t then
      exactTIBreakpoint t A b c x₀ k + ENNReal.ofReal (if t = 0 then
        (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal
        else -Real.log (1 - t * (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal) / t)
    else ⊤
@[simp] theorem exactTIBreakpoint_zero (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : exactTIBreakpoint t A b c x₀ 0 = 0 := by rfl
@[simp] theorem exactTIBreakpoint_succ (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : exactTIBreakpoint t A b c x₀ (k + 1) =
      if deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k) < tIStopThreshold t then
        exactTIBreakpoint t A b c x₀ k + ENNReal.ofReal (if t = 0 then
          (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal
          else -Real.log
            (1 - t * (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal) / t)
      else ⊤ := by rfl

end ExactTIIteration

section TheoremFiniteTI
variable {m n : ℕ} {t : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x x₀ : EuclideanSpace ℝ (Fin n)}

private lemma posSemidef_smul_one {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.smul (rfl : star t = t), fun v ↦ ?_⟩
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
  exact mul_nonneg ht (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

private lemma posDef_smul_one {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_smul_one ht.le).1, fun v hv ↦ ?_⟩
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact mul_pos ht (lt_of_lt_of_le (sq_pos_of_ne_zero hi) (by
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : Fin n ↦ v j * v j)
      (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)))

private lemma quadGrad_smul_one (t : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadGrad (t • 1) c x = t • x + c := by apply WithLp.ofLp_injective 2; simp [quadGrad_def]

/-- Step 1 ray invariance along `x + Δ • d(x)` for `0 < Δ < deltaFeas` when `Q = t • 1`
(without assuming `(SCC)`). -/
theorem slowDirection_add_smul_of_lt_deltaFeas (t : ℝ) (hx : x ∈ qpPolyhedron A b)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ_lt : ENNReal.ofReal Δ < deltaFeas (t • 1) A b c x) :
    let d := slowDirection (t • 1) A b c x; let nVec := slowNormal (t • 1) A b c x
    x + Δ • d ∈ qpPolyhedron A b ∧ slowNormal (t • 1) A b c (x + Δ • d) = nVec ∧
      slowDirection (t • 1) A b c (x + Δ • d) = (1 - t * Δ) • d := by
  intro d nVec
  have hxΔ := (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx hΔ.le).mpr hΔ_lt.le
  let p := nnlsSolLI (t • 1) A b c x
  have hp_sol :=
    (isLINNLSSolution_iff.mp (isLINNLSSolution_nnlsSolLI (Q := t • 1) (c := c) hx)).1
  have hp_feas := (isNNLSSolution_iff.mp hp_sol).1
  have hp_nonneg : ∀ i, 0 ≤ p i := (isNNLSFeasible_iff.mp hp_feas).1
  have hE_sub : ∀ i ∈ equicorrelationSet A b (x + Δ • d), (A *ᵥ d.ofLp) i = 0 := fun i hi ↦ by
    have hi_x : i ∈ equicorrelationSet A b x := by
      by_contra hnot
      exact (lt_b_of_lt_deltaFeas hx hΔ.le hΔ_lt hnot).ne (mem_equicorrelationSet_iff.mp hi)
    have hAxΔ := mem_equicorrelationSet_iff.mp hi
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mem_equicorrelationSet_iff.mp hi_x] at hAxΔ
    exact (mul_eq_zero.mp (by linarith : Δ * (A *ᵥ d.ofLp) i = 0)).resolve_left hΔ.ne'
  have hn_mem : nVec ∈ Optimization.normalCone (qpPolyhedron A b) (x + Δ • d) := by
    refine (mem_normalCone_qpPolyhedron_iff hxΔ).mpr
      ⟨p, hp_nonneg, fun i hi ↦ eq_zero_of_notMem_activeSet hp_nonneg fun hact ↦ hi ?_,
        ((isNNLSSolution_iff_eq_slowNormal hx).mp hp_sol).2.symm⟩
    rw [mem_equicorrelationSet_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hp_feas hact),
      nnls_kkt_active_zero hx hp_sol hact, mul_zero, add_zero]
  have hd_mem :
      (1 - t * Δ) • d ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) (x + Δ • d) :=
    (mem_bouligandTangentCone_qpPolyhedron_iff hxΔ).mpr fun i hi ↦ by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hE_sub i hi, mul_zero]
  have hsum : -quadGrad (t • 1) c (x + Δ • d) = nVec + (1 - t * Δ) • d := by
    have h1 : quadGrad (t • 1) c (x + Δ • d) = quadGrad (t • 1) c x + (t * Δ) • d := by
      rw [quadGrad_smul_one, quadGrad_smul_one, smul_add, smul_smul]; abel
    rw [h1, neg_add, (moreau_decomp_qp (t • 1) c hx).1, sub_smul, one_smul]; abel
  have hpol := Optimization.polarCone_normalCone_eq_bouligandTangentCone
    (convex_qpPolyhedron A b) hxΔ
  have hm := (Optimization.moreau_decomp_metricProj_iff
    ⟨0, Optimization.zero_mem_normalCone hxΔ⟩ (Optimization.isClosed_normalCone _ _)
    (Optimization.convex_normalCone _ _) (fun _ hr _ hu ↦ Optimization.smul_mem_normalCone hr hu)
    (z := -quadGrad (t • 1) c (x + Δ • d)) (x := nVec) (y := (1 - t * Δ) • d)).mpr
    ⟨hn_mem, hpol ▸ hd_mem,
      by rw [inner_smul_right, (moreau_decomp_qp _ c hx).2.1, mul_zero], hsum⟩
  exact ⟨hxΔ, by rw [slowNormal_def]; exact hm.1.symm,
    by rw [slowDirection_def, ← hpol]; exact hm.2.symm⟩

private lemma mul_toReal_lt_one_of_lt_stop {t : ℝ} (ht_pos : 0 < t) {Δ : ℝ≥0∞}
    (hlt : Δ < tIStopThreshold t) : t * Δ.toReal < 1 := by
  have hlt' : Δ.toReal < t⁻¹ := by
    rwa [tIStopThreshold_of_pos ht_pos, ← ENNReal.ofReal_toReal hlt.ne_top,
      ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr ht_pos)] at hlt
  calc t * Δ.toReal < t * t⁻¹ := mul_lt_mul_of_pos_left hlt' ht_pos
    _ = 1 := mul_inv_cancel₀ ht_pos.ne'

private lemma stepTime_pos (ht : 0 ≤ t) (hx : x ∈ qpPolyhedron A b)
    (hlt : deltaFeas (t • 1) A b c x < tIStopThreshold t) :
    0 < if t = 0 then (deltaFeas (t • 1) A b c x).toReal
      else -Real.log (1 - t * (deltaFeas (t • 1) A b c x).toReal) / t := by
  have hΔ_pos := ENNReal.toReal_pos (deltaFeas_pos hx).ne' hlt.ne_top
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using hΔ_pos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.ne']
    have hmul_pos := mul_pos ht_pos hΔ_pos
    exact div_pos (neg_pos.mpr (Real.log_neg
      (sub_pos.mpr (mul_toReal_lt_one_of_lt_stop ht_pos hlt)) (by linarith))) ht_pos

private lemma deltaTI_stepTime_eq (ht : 0 ≤ t)
    (hlt : deltaFeas (t • 1) A b c x < tIStopThreshold t) :
    deltaTI t (if t = 0 then (deltaFeas (t • 1) A b c x).toReal
      else -Real.log (1 - t * (deltaFeas (t • 1) A b c x).toReal) / t) =
      (deltaFeas (t • 1) A b c x).toReal := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · simp only [ht_pos.ne', ↓reduceIte]
    exact deltaTI_neg_log_div ht_pos (mul_toReal_lt_one_of_lt_stop ht_pos hlt)

private lemma continuous_tIRay (t : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    Continuous fun s : ℝ ↦ x + deltaTI t s • d :=
  continuous_const.add
    ((continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_deltaTI t s).continuousAt).smul
      continuous_const)

private lemma ray_subdiff_step (ht : 0 ≤ t) (hx : x ∈ qpPolyhedron A b) {s : ℝ} (hs : 0 < s)
    (hΔ_enn : ENNReal.ofReal (deltaTI t s) < deltaFeas (t • 1) A b c x) :
    let d := slowDirection (t • 1) A b c x; let y := x + deltaTI t s • d
    y ∈ qpPolyhedron A b ∧
      HasDerivWithinAt (fun τ : ℝ ↦ x + deltaTI t τ • d) (Real.exp (-t * s) • d) (Ici s) s ∧
      -quadGrad (t • 1) c y - Real.exp (-t * s) • d ∈
        Optimization.normalCone (qpPolyhedron A b) y := by
  have hstep := slowDirection_add_smul_of_lt_deltaFeas t hx (deltaTI_pos ht hs) hΔ_enn
  have hd : HasDerivAt (fun τ : ℝ ↦ x + deltaTI t τ • slowDirection (t • 1) A b c x)
      (0 + Real.exp (-t * s) • slowDirection (t • 1) A b c x) s :=
    (hasDerivAt_const s x).add ((hasDerivAt_deltaTI t s).smul_const _)
  rw [zero_add] at hd
  have hm := (moreau_decomp_qp (t • 1) c hstep.1).1
  rw [hstep.2.2, one_sub_mul_deltaTI] at hm
  have hsub : -quadGrad (t • 1) c (x + deltaTI t s • slowDirection (t • 1) A b c x) -
      Real.exp (-t * s) • slowDirection (t • 1) A b c x =
      slowNormal (t • 1) A b c (x + deltaTI t s • slowDirection (t • 1) A b c x) := by
    calc _ = (slowNormal (t • 1) A b c _ + Real.exp (-t * s) • slowDirection (t • 1) A b c x) -
          Real.exp (-t * s) • slowDirection (t • 1) A b c x := by rw [hm]
      _ = _ := by abel
  exact ⟨hstep.1, hd.hasDerivWithinAt, hsub ▸ (moreau_decomp_qp (t • 1) c hstep.1).2.2.2.1⟩

private lemma slowSolution_eq_ray_of_lt (ht : 0 ≤ t) (hx : x ∈ qpPolyhedron A b)
    (hlt : deltaFeas (t • 1) A b c x < tIStopThreshold t) :
    let T := if t = 0 then (deltaFeas (t • 1) A b c x).toReal
      else -Real.log (1 - t * (deltaFeas (t • 1) A b c x).toReal) / t
    ∀ τ ∈ Icc 0 T,
      slowSolution (t • 1) A b c x τ = x + deltaTI t τ • slowDirection (t • 1) A b c x := by
  intro T τ hτ
  have hstep : ∀ s ∈ Ioo 0 T, ENNReal.ofReal (deltaTI t s) < deltaFeas (t • 1) A b c x :=
    fun s hs ↦ by
      have hΔ_lt := deltaTI_stepTime_eq ht hlt ▸ deltaTI_strictMono ht hs.2
      rw [← ENNReal.ofReal_toReal hlt.ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff ((deltaTI_pos ht hs.1).trans hΔ_lt)).mpr hΔ_lt
  exact (eq_slowSolution_of_Icc_subdiff (posSemidef_smul_one ht) c hx (stepTime_pos ht hx hlt)
    (continuous_tIRay t x _).continuousOn (by simp)
    (fun s hs ↦ (ray_subdiff_step ht hx hs.1 (hstep s hs)).1)
    (fun s hs ↦ ⟨_, (ray_subdiff_step ht hx hs.1 (hstep s hs)).2.1,
      (ray_subdiff_step ht hx hs.1 (hstep s hs)).2.2⟩) τ hτ).symm

private lemma slowSolution_eq_ray_of_le (ht : 0 ≤ t) (hx : x ∈ qpPolyhedron A b)
    (hle : tIStopThreshold t ≤ deltaFeas (t • 1) A b c x) :
    ∀ τ ≥ 0, slowSolution (t • 1) A b c x τ =
      x + deltaTI t τ • slowDirection (t • 1) A b c x := fun τ hτ ↦ by
  have hstep : ∀ s > 0, ENNReal.ofReal (deltaTI t s) < deltaFeas (t • 1) A b c x := fun s _ ↦
    lt_of_lt_of_le (ennreal_ofReal_deltaTI_lt_tIStopThreshold ht) hle
  exact (eq_slowSolution_of_Ici_subdiff (posSemidef_smul_one ht) c hx
    (continuous_tIRay t x _).continuousOn (by simp)
    (fun s hs ↦ (ray_subdiff_step ht hx hs (hstep s hs)).1)
    (fun s hs ↦ ⟨_, (ray_subdiff_step ht hx hs (hstep s hs)).2.1,
      (ray_subdiff_step ht hx hs (hstep s hs)).2.2⟩) τ hτ).symm

/-- Exact piecewise-ray closed-form formula for `slowSolution (t • 1) A b c x₀` on every piece
`[τ^(k), τ^(k+1))` up to stopping index `K`, without assuming strict complementarity `(SCC)`. -/
theorem thm_finite_tI_trajectory (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b) {K : ℕ}
    (hlt : ∀ j < K, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t)
    (hstop : tIStopThreshold t ≤ deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ K)) :
    (∀ k ≤ K, exactTIBreakpoint t A b c x₀ k ≠ ⊤) ∧
      exactTIBreakpoint t A b c x₀ (K + 1) = ⊤ ∧
      ∀ k ≤ K, ∀ τ : ℝ, (exactTIBreakpoint t A b c x₀ k).toReal ≤ τ →
        ENNReal.ofReal τ < exactTIBreakpoint t A b c x₀ (k + 1) →
        slowSolution (t • 1) A b c x₀ τ = exactTIIter t A b c x₀ k +
          deltaTI t (τ - (exactTIBreakpoint t A b c x₀ k).toReal) •
            slowDirection (t • 1) A b c (exactTIIter t A b c x₀ k) := by
  let stepT : ℕ → ℝ := fun k ↦
    if t = 0 then (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal
    else -Real.log (1 - t * (deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k)).toReal) / t
  have hbp : ∀ k ≤ K, exactTIBreakpoint t A b c x₀ k ≠ ⊤ ∧
      slowSolution (t • 1) A b c x₀ (exactTIBreakpoint t A b c x₀ k).toReal =
        exactTIIter t A b c x₀ k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_le; obtain ⟨hk_ne_top, hk_sol⟩ := ih (Nat.le_of_succ_le hk_le)
      have hlt_k := hlt k hk_le; have hxk := exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ k
      have hT_pos := stepTime_pos ht hxk hlt_k
      have hbp_succ : exactTIBreakpoint t A b c x₀ (k + 1) =
          exactTIBreakpoint t A b c x₀ k + ENNReal.ofReal (stepT k) := by
        simp [exactTIBreakpoint_succ, hlt_k, stepT]
      refine ⟨hbp_succ ▸ ENNReal.add_ne_top.mpr ⟨hk_ne_top, ENNReal.ofReal_ne_top⟩, ?_⟩
      rw [hbp_succ, ENNReal.toReal_add hk_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hT_pos.le,
        slowSolution_add (posSemidef_smul_one ht) c hx₀ ENNReal.toReal_nonneg hT_pos.le,
        hk_sol, slowSolution_eq_ray_of_lt ht hxk hlt_k (stepT k) ⟨hT_pos.le, le_rfl⟩,
        deltaTI_stepTime_eq ht hlt_k, exactTIIter_succ, exactTINext_of_lt hlt_k]
  refine ⟨fun k hk ↦ (hbp k hk).1, by simp [exactTIBreakpoint_succ, not_lt.mpr hstop],
    fun k hk τ hτ_ge hτ_lt ↦ ?_⟩
  have hxk := exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ k
  have hs_nonneg : 0 ≤ τ - (exactTIBreakpoint t A b c x₀ k).toReal := sub_nonneg.mpr hτ_ge
  conv_lhs => rw [show τ = (exactTIBreakpoint t A b c x₀ k).toReal +
    (τ - (exactTIBreakpoint t A b c x₀ k).toReal) by ring]
  rw [slowSolution_add (posSemidef_smul_one ht) c hx₀ ENNReal.toReal_nonneg hs_nonneg,
    (hbp k hk).2]
  rcases hk.eq_or_lt with rfl | hkj
  · exact slowSolution_eq_ray_of_le ht hxk hstop _ hs_nonneg
  · have hlt_k := hlt k hkj; have hT_pos := stepTime_pos ht hxk hlt_k
    have hbp_succ : exactTIBreakpoint t A b c x₀ (k + 1) =
        exactTIBreakpoint t A b c x₀ k + ENNReal.ofReal (stepT k) := by
      simp [exactTIBreakpoint_succ, hlt_k, stepT]
    rw [hbp_succ, ← ENNReal.ofReal_toReal (hbp k hk).1,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hT_pos.le,
      ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hT_pos)]
      at hτ_lt
    exact slowSolution_eq_ray_of_lt ht hxk hlt_k _ ⟨hs_nonneg, by linarith⟩

/-- Step 2 strict normal-norm increase: if `deltaFeas (t • 1) A b c x < tIStopThreshold t`, then
`‖slowNormal (t • 1) A b c x‖ < ‖slowNormal (t • 1) A b c (exactTINext t A b c x)‖`. -/
theorem norm_slowNormal_exactTINext_gt (ht : 0 ≤ t) (hx : x ∈ qpPolyhedron A b)
    (hlt : deltaFeas (t • 1) A b c x < tIStopThreshold t) :
    ‖slowNormal (t • 1) A b c x‖ < ‖slowNormal (t • 1) A b c (exactTINext t A b c x)‖ := by
  let Δ := (deltaFeas (t • 1) A b c x).toReal; let d := slowDirection (t • 1) A b c x
  let nVec := slowNormal (t • 1) A b c x; let p := nnlsSolLI (t • 1) A b c x
  let x₁ := exactTINext t A b c x
  have hx₁ : x₁ ∈ qpPolyhedron A b := exactTINext_mem_qpPolyhedron hx
  have hx₁_eq : x₁ = x + Δ • d := exactTINext_of_lt hlt
  have h1mtΔ : 0 < 1 - t * Δ := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · norm_num
    · exact sub_pos.mpr (mul_toReal_lt_one_of_lt_stop ht_pos hlt)
  have hp_sol :=
    (isLINNLSSolution_iff.mp (isLINNLSSolution_nnlsSolLI (Q := t • 1) (c := c) hx)).1
  have hp_feas := (isNNLSSolution_iff.mp hp_sol).1
  have hp_nonneg : ∀ i, 0 ≤ p i := (isNNLSFeasible_iff.mp hp_feas).1
  have hp_sn := ((isNNLSSolution_iff_eq_slowNormal hx).mp hp_sol).2
  let v : EuclideanSpace ℝ (Fin n) := (1 - t * Δ) • d
  let K : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ i ∈ activeSet p, (A *ᵥ s.ofLp) i ≤ 0}
  have hK_ne : K.Nonempty := ⟨0, fun i _ ↦ by simp⟩
  have hK_cl : IsClosed K := by
    rw [show K = ⋂ i ∈ activeSet p, {s : EuclideanSpace ℝ (Fin n) | ⟪rowVec A i, s⟫_ℝ ≤ 0} by
      ext s; simp [K]]
    exact isClosed_biInter fun i _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  have hK_cv : Convex ℝ K := fun u hu v' hv' a b' ha hb' _ i hi ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu i hi))
      (mul_nonpos_of_nonneg_of_nonpos hb' (hv' i hi))
  have hz_eq : -quadGrad (t • 1) c x₁ = nVec + v := by
    have h1 : quadGrad (t • 1) c x₁ = quadGrad (t • 1) c x + (t * Δ) • d := by
      rw [hx₁_eq, quadGrad_smul_one, quadGrad_smul_one, smul_add, smul_smul]; abel
    rw [h1, neg_add, (moreau_decomp_qp (t • 1) c hx).1]; dsimp [v]; rw [sub_smul, one_smul]; abel
  have hv_proj : v = Optimization.metricProj K (-quadGrad (t • 1) c x₁) := by
    rw [Optimization.eq_metricProj_iff hK_ne hK_cl hK_cv]
    refine ⟨fun i hi ↦ ?_, fun s hs ↦ ?_⟩
    · rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        nnls_kkt_active_zero hx hp_sol hi, mul_zero]
    · rw [show -quadGrad (t • 1) c x₁ - v = nVec by rw [hz_eq]; abel, inner_sub_right,
        inner_smul_right, (moreau_decomp_qp (t • 1) c hx).2.1, mul_zero, sub_zero,
        show nVec = Aᵀ.toEuclideanLin (WithLp.toLp 2 p) from hp_sn.symm,
        inner_transpose_toEuclideanLin]
      change ∑ i : Fin m, (A *ᵥ s.ofLp) i * p i ≤ 0
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i ∈ activeSet p
      · exact mul_nonpos_of_nonpos_of_nonneg (hs i hi) (hp_nonneg i)
      · simp [eq_zero_of_notMem_activeSet hp_nonneg hi]
  let d₁ := slowDirection (t • 1) A b c x₁; let n₁ := slowNormal (t • 1) A b c x₁
  have hd₁_mem : d₁ ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x₁ :=
    (moreau_decomp_qp (t • 1) c hx₁).2.2.1
  have hd₁_K : d₁ ∈ K := fun i hi ↦
    (mem_bouligandTangentCone_qpPolyhedron_iff hx₁).mp hd₁_mem i <| by
    rw [mem_equicorrelationSet_iff, show (A *ᵥ x₁.ofLp) i = (A *ᵥ (x + Δ • d).ofLp) i from
      congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ z.ofLp) i) hx₁_eq,
      WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul,
      mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hp_feas hi),
      nnls_kkt_active_zero hx hp_sol hi, mul_zero, add_zero]
  obtain ⟨i₀, _, hi₀_pos, hi₀_eq, _⟩ := exists_blocking_wall_of_deltaFeas_ne_top hx hlt.ne_top
  have hd₁_ne_v : d₁ ≠ v := fun hdv ↦ by
    have hi₀_E : i₀ ∈ equicorrelationSet A b x₁ := mem_equicorrelationSet_iff.mpr <| by
      rw [show (A *ᵥ x₁.ofLp) i₀ = (A *ᵥ (x + Δ • d).ofLp) i₀ from
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ z.ofLp) i₀) hx₁_eq]; exact hi₀_eq
    have hle0 := (mem_bouligandTangentCone_qpPolyhedron_iff hx₁).mp (hdv ▸ hd₁_mem) i₀ hi₀_E
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hle0
    linarith [mul_pos h1mtΔ hi₀_pos]
  have hn_eq : nVec = -quadGrad (t • 1) c x₁ - v := by rw [hz_eq]; abel
  have hinner_le : ⟪nVec, d₁ - v⟫_ℝ ≤ 0 := by
    rw [hn_eq, hv_proj]; exact Optimization.inner_sub_metricProj_le_zero hK_ne hK_cl hK_cv _ hd₁_K
  have hn₁_sub : n₁ = nVec - (d₁ - v) := by
    have hm := (moreau_decomp_qp (t • 1) c hx₁).1
    rw [hn_eq]; calc n₁ = (n₁ + d₁) - d₁ := by abel
      _ = -quadGrad (t • 1) c x₁ - d₁ := by rw [← hm]
      _ = (-quadGrad (t • 1) c x₁ - v) - (d₁ - v) := by abel
  have hsq_lt : ‖nVec‖ ^ 2 < ‖n₁‖ ^ 2 := by
    rw [hn₁_sub, norm_sub_sq_real]
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hd₁_ne_v))]
  exact abs_of_nonneg (norm_nonneg nVec) ▸ abs_of_nonneg (norm_nonneg n₁) ▸ sq_lt_sq.mp hsq_lt

/-- Step 2 active-set uniqueness of `Aᵀ p` and `‖slowNormal‖`: for any `(LI)` NNLS solution `p`
at `x ∈ qpPolyhedron A b` with `Q = t • 1`, `Aᵀ p` depends on `J = activeSet p` alone. -/
theorem transpose_mul_nnls_eq_of_tI (t : ℝ) (hx : x ∈ qpPolyhedron A b)
    {p : Fin m → ℝ} (hp : IsLINNLSSolution (t • 1) A b c x p) :
    let J := activeSet p
    Aᵀ.toEuclideanLin (WithLp.toLp 2 p) =
      WithLp.toLp 2
        (-(((submatrixRows A J)ᵀ * (submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹) *ᵥ
          (t • (fun j : J ↦ b j.1) + submatrixRows A J *ᵥ c.ofLp))) ∧
      ‖slowNormal (t • 1) A b c x‖ =
        ‖WithLp.toLp 2
          (-(((submatrixRows A J)ᵀ * (submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹) *ᵥ
            (t • (fun j : J ↦ b j.1) + submatrixRows A J *ᵥ c.ofLp)))‖ := by
  intro J
  have hp_sol := (isLINNLSSolution_iff.mp hp).1; have hp_feas := (isNNLSSolution_iff.mp hp_sol).1
  have hAx_J : submatrixRows A J *ᵥ x.ofLp = fun j : J ↦ b j.1 := by
    ext j; rw [submatrixRows_mulVec_apply]
    exact mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hp_feas j.2)
  have hgrad_J : submatrixRows A J *ᵥ (quadGrad (t • 1) c x).ofLp =
      t • (fun j : J ↦ b j.1) + submatrixRows A J *ᵥ c.ofLp := by
    rw [quadGrad_smul_one, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, hAx_J]
  have hlin : Aᵀ.toEuclideanLin (WithLp.toLp 2 p) =
      WithLp.toLp 2
        (-(((submatrixRows A J)ᵀ * (submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹) *ᵥ
          (t • (fun j : J ↦ b j.1) + submatrixRows A J *ᵥ c.ofLp))) := by
    apply WithLp.ofLp_injective 2
    rw [transpose_toEuclideanLin_eq_submatrixRows A J p
      (fun i hi ↦ eq_zero_of_notMem_activeSet (isNNLSFeasible_iff.mp hp_feas).1 hi),
      ofLp_toEuclideanLin, WithLp.ofLp_toLp,
      show (fun j : J ↦ p j.1) = lsMultiplier (t • 1) A c x J from
        funext (nnls_explicit_formula hx hp),
      lsMultiplier_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hgrad_J]
  exact ⟨hlin, by rw [← ((isNNLSSolution_iff_eq_slowNormal hx).mp hp_sol).2, hlin]⟩

private lemma norm_slowNormal_exactTIIter_lt (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {k : ℕ}
    (hlt : ∀ j < k, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) :
    ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ i)‖ <
      ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ j)‖ := by
  have hstep : ∀ s, s ≤ k → i < s → ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ i)‖ <
      ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ s)‖ := by
    intro s; induction s with
    | zero => intro _ h0; exact absurd h0 (Nat.not_lt_zero _)
    | succ s ih =>
      intro hsk his
      have hinc := norm_slowNormal_exactTINext_gt ht
        (exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ s) (hlt s hsk)
      rw [← exactTIIter_succ] at hinc
      rcases Nat.lt_succ_iff_lt_or_eq.mp his with his' | rfl
      · exact (ih (Nat.le_of_succ_le hsk) his').trans hinc
      · exact hinc
  exact hstep j hjk hij

/-- Pairwise distinctness of the active sets `activeSet (nnlsSolLI ... x^(k))` before
termination. -/
theorem activeSet_nnlsSolLI_pairwise_distinct (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {k : ℕ}
    (hlt : ∀ j < k, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t) :
    ∀ ⦃i j : ℕ⦄, i < j → j ≤ k →
      activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ i)) ≠
        activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ j)) := by
  intro i j hij hjk heq
  have hxi := exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ i
  have hxj := exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ j
  have hni := (transpose_mul_nnls_eq_of_tI (c := c) t hxi
    (isLINNLSSolution_nnlsSolLI (Q := t • 1) (c := c) hxi)).2
  have hnj := (transpose_mul_nnls_eq_of_tI (c := c) t hxj
    (isLINNLSSolution_nnlsSolLI (Q := t • 1) (c := c) hxj)).2
  rw [heq] at hni
  exact (norm_slowNormal_exactTIIter_lt ht hx₀ hlt hij hjk).ne (hni.trans hnj.symm)

/-- Finite termination of `exactTIIter` in at most `2^m - 1` iterations, with strictly
increasing normal norm and distinct active sets. -/
theorem thm_finite_tI_termination (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    ∃ K : ℕ, K ≤ 2 ^ m - 1 ∧
      tIStopThreshold t ≤ deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ K) ∧
      (∀ j < K, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t) ∧
      (∀ i j, i < j → j ≤ K →
        ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ i)‖ <
          ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ j)‖) ∧
      (∀ i j, i < j → j ≤ K →
        activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ i)) ≠
          activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ j))) := by
  classical
  have hex : ∃ k : ℕ, k < 2 ^ m ∧
      tIStopThreshold t ≤ deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ k) := by
    by_contra hnone; push Not at hnone
    let f : Fin (2 ^ m + 1) → Finset (Fin m) :=
      fun k ↦ activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ k.1))
    have hinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact absurd hij
          (activeSet_nnlsSolLI_pairwise_distinct ht hx₀ hnone hlt (Nat.le_of_lt_succ j.2))
      · exact Fin.ext heq
      · exact absurd hij.symm
          (activeSet_nnlsSolLI_pairwise_distinct ht hx₀ hnone hgt (Nat.le_of_lt_succ i.2))
    have hcard := Fintype.card_le_of_injective f hinj
    simp [Fintype.card_fin] at hcard
  let K := Nat.find hex; have hK_spec := Nat.find_spec hex
  have hK_min : ∀ j < K, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t :=
    fun j hj ↦ not_le.mp fun hle ↦ Nat.find_min hex hj ⟨hj.trans hK_spec.1, hle⟩
  exact ⟨K, Nat.le_sub_one_of_lt hK_spec.1, hK_spec.2, hK_min,
    fun _ _ hij hjk ↦ norm_slowNormal_exactTIIter_lt ht hx₀ hK_min hij hjk,
    fun _ _ hij hjk ↦ activeSet_nnlsSolLI_pairwise_distinct ht hx₀ hK_min hij hjk⟩

/-- Terminal optimality and unboundedness characterization for `Q = t • 1`: optimal primal-dual
KKT pair when `t > 0` or `t = 0, d^(K) = 0`, and feasible unbounded descent ray when
`t = 0, d^(K) ≠ 0`. -/
theorem thm_finite_tI_optimality (ht : 0 ≤ t) {xK : EuclideanSpace ℝ (Fin n)}
    (hxK : xK ∈ qpPolyhedron A b) (hstop : tIStopThreshold t ≤ deltaFeas (t • 1) A b c xK) :
    let dK := slowDirection (t • 1) A b c xK; let pK := nnlsSolLI (t • 1) A b c xK
    (0 < t → let xSol := xK + t⁻¹ • dK; IsQPOptimal (t • 1) A b c xSol ∧
        (∀ y, IsQPOptimal (t • 1) A b c y → y = xSol) ∧
        Optimization.IsQPKKT (t • 1) c.ofLp A b xSol.ofLp pK) ∧
    (t = 0 → dK = 0 → IsQPOptimal 0 A b c xK ∧ Optimization.IsQPKKT 0 c.ofLp A b xK.ofLp pK) ∧
    (t = 0 → dK ≠ 0 →
      (∀ i : Fin m, (A *ᵥ dK.ofLp) i ≤ 0) ∧ ⟪c, dK⟫_ℝ = -‖dK‖ ^ 2 ∧ ⟪c, dK⟫_ℝ < 0 ∧
        (∀ Δ : ℝ, 0 ≤ Δ → xK + Δ • dK ∈ qpPolyhedron A b) ∧
        Tendsto (fun Δ : ℝ ↦ quadFun 0 c (xK + Δ • dK)) atTop atBot) := by
  intro dK pK
  have hpK := isLINNLSSolution_nnlsSolLI (Q := t • 1) (c := c) hxK
  have hpK_sol := (isLINNLSSolution_iff.mp hpK).1
  have hpK_feas := (isNNLSSolution_iff.mp hpK_sol).1
  have hpK_nonneg : ∀ i, 0 ≤ pK i := (isNNLSFeasible_iff.mp hpK_feas).1
  have hdK_eq := slowDirection_eq_of_isNNLSSolution hxK hpK_sol
  refine ⟨fun ht_pos ↦ ?_, fun ht0 hd0 ↦ ?_, fun ht0 hd_ne ↦ ?_⟩
  · intro xSol
    have hxSol_mem : xSol ∈ qpPolyhedron A b :=
      (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hxK (inv_nonneg.mpr ht_pos.le)).mpr
        (by rwa [tIStopThreshold_of_pos ht_pos] at hstop)
    have hcomp : ∀ i : Fin m, pK i * ((A *ᵥ xSol.ofLp) i - b i) = 0 := fun i ↦ by
      by_cases hi : i ∈ activeSet pK
      · dsimp only [xSol, dK]
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, nnls_kkt_active_zero hxK hpK_sol hi,
          mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hpK_feas hi)]
      · rw [eq_zero_of_notMem_activeSet hpK_nonneg hi, zero_mul]
    have hstat : c.ofLp + (t • 1) *ᵥ xSol.ofLp + Aᵀ *ᵥ pK = 0 := by
      ext j; have hd_j := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) hdK_eq
      simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, ofLp_toEuclideanLin, ofLp_quadGrad,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hd_j
      simp only [xSol, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hd_j]; field_simp [ht_pos.ne']; ring
    have hkkt : Optimization.IsQPKKT (t • 1) c.ofLp A b xSol.ofLp pK :=
      ⟨mem_qpPolyhedron_iff_isQPFeasible.mp hxSol_mem, hpK_nonneg, hcomp, hstat⟩
    have hopt := isQPOptimal_iff_isQPPrimalOpt.mpr
      (Optimization.isQPPrimalOpt_of_isQPKKT (posSemidef_smul_one ht_pos.le) hkkt)
    refine ⟨hopt, fun y hy ↦ ?_, hkkt⟩
    obtain ⟨_, _, hu_uniq⟩ :=
      existsUnique_isQPOptimal_of_posDef (posDef_smul_one ht_pos) c ⟨xSol, hxSol_mem⟩
    exact (hu_uniq y hy).trans (hu_uniq xSol hopt).symm
  · subst ht0
    have hopt : IsQPOptimal 0 A b c xK :=
      (slowDirection_eq_zero_iff_isQPOptimal (by simpa using posSemidef_smul_one le_rfl) hxK).mp
        (by simpa [dK] using hd0)
    have hstat : c.ofLp + (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ xK.ofLp + Aᵀ *ᵥ pK = 0 := by
      ext j; have h1 := hdK_eq
      rw [show slowDirection ((0 : ℝ) • 1) A b c xK = 0 from by simpa [dK] using hd0] at h1
      have hd_j := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) h1
      simp only [WithLp.ofLp_zero, WithLp.ofLp_sub, WithLp.ofLp_neg, ofLp_toEuclideanLin,
        ofLp_quadGrad, zero_smul, Matrix.zero_mulVec, zero_add, Pi.zero_apply, Pi.sub_apply,
        Pi.neg_apply] at hd_j
      simp only [Matrix.zero_mulVec, add_zero, Pi.add_apply, Pi.zero_apply]
      rw [show pK = nnlsSolLI (0 : Matrix (Fin n) (Fin n) ℝ) A b c xK by simp [pK]]; linarith
    refine ⟨hopt, mem_qpPolyhedron_iff_isQPFeasible.mp hxK, hpK_nonneg, fun i ↦ ?_, hstat⟩
    by_cases hi : i ∈ activeSet pK
    · rw [mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet hpK_feas hi),
        sub_self, mul_zero]
    · rw [eq_zero_of_notMem_activeSet hpK_nonneg hi, zero_mul]
  · subst ht0
    have htop : deltaFeas (0 : Matrix (Fin n) (Fin n) ℝ) A b c xK = ⊤ := by
      rw [zero_smul, tIStopThreshold_of_nonpos le_rfl] at hstop; exact top_le_iff.mp hstop
    have hray : ∀ Δ : ℝ, 0 ≤ Δ → xK + Δ • dK ∈ qpPolyhedron A b := fun Δ hΔ ↦
      (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hxK hΔ).mpr
        (by rw [zero_smul, htop]; exact le_top)
    have hAd : ∀ i : Fin m, (A *ᵥ dK.ofLp) i ≤ 0 := fun i ↦ by
      by_contra hgt; push Not at hgt
      have hi_le := mem_qpPolyhedron_iff.mp (hray
        ((b i - (A *ᵥ xK.ofLp) i + 1) / (A *ᵥ dK.ofLp) i)
        (div_nonneg (by linarith [mem_qpPolyhedron_iff.mp hxK i]) hgt.le)) i
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hgt.ne'] at hi_le
      linarith
    have horth : ⟪c, dK⟫_ℝ = -‖dK‖ ^ 2 := by
      have h := nnls_kkt_orth (Q := 0) (A := A) (b := b) (c := c) hxK
      rw [show quadGrad (0 : Matrix (Fin n) (Fin n) ℝ) c xK = c by
        rw [quadGrad_def, map_zero, LinearMap.zero_apply, zero_add]] at h
      rw [show dK = slowDirection 0 A b c xK by simp [dK]]; linarith
    have htend : Tendsto (fun Δ : ℝ ↦ quadFun 0 c (xK + Δ • dK)) atTop atBot := by
      rw [show (fun Δ : ℝ ↦ quadFun 0 c (xK + Δ • dK)) = fun Δ ↦ quadFun 0 c xK - Δ * ‖dK‖ ^ 2
        from funext fun Δ ↦ by simpa [dK] using
          (quadFun_along_slowDirection (Q := (0 : Matrix (Fin n) (Fin n) ℝ)) Matrix.isSymm_zero
            hxK Δ), tendsto_atBot]
      have hnorm_pos : 0 < ‖dK‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd_ne)
      exact fun M ↦ eventually_atTop.mpr
        ⟨(quadFun 0 c xK - M) / ‖dK‖ ^ 2, fun Δ hΔ ↦ by linarith [(div_le_iff₀ hnorm_pos).mp hΔ]⟩
    exact ⟨hAd, horth, by rw [horth, neg_lt_zero]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      hd_ne), hray, htend⟩

/-- Combined finite termination, exact piecewise-ray trajectory, strict normal-norm increase
(without `(SCC)`), and KKT optimality or recession-ray unboundedness for `exactTIIter`. -/
theorem thm_finite_tI (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    ∃ K : ℕ, K ≤ 2 ^ m - 1 ∧
      tIStopThreshold t ≤ deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ K) ∧
      (∀ j < K, deltaFeas (t • 1) A b c (exactTIIter t A b c x₀ j) < tIStopThreshold t) ∧
      (∀ k ≤ K, exactTIBreakpoint t A b c x₀ k ≠ ⊤) ∧
      exactTIBreakpoint t A b c x₀ (K + 1) = ⊤ ∧
      (∀ k ≤ K, ∀ τ : ℝ, (exactTIBreakpoint t A b c x₀ k).toReal ≤ τ →
        ENNReal.ofReal τ < exactTIBreakpoint t A b c x₀ (k + 1) →
        slowSolution (t • 1) A b c x₀ τ = exactTIIter t A b c x₀ k +
          deltaTI t (τ - (exactTIBreakpoint t A b c x₀ k).toReal) •
            slowDirection (t • 1) A b c (exactTIIter t A b c x₀ k)) ∧
      (∀ i j, i < j → j ≤ K → ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ i)‖ <
        ‖slowNormal (t • 1) A b c (exactTIIter t A b c x₀ j)‖) ∧
      (∀ i j, i < j → j ≤ K →
        activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ i)) ≠
          activeSet (nnlsSolLI (t • 1) A b c (exactTIIter t A b c x₀ j))) ∧
      (let xK := exactTIIter t A b c x₀ K; let dK := slowDirection (t • 1) A b c xK
      let pK := nnlsSolLI (t • 1) A b c xK
      (0 < t → let xSol := xK + t⁻¹ • dK; IsQPOptimal (t • 1) A b c xSol ∧
        (∀ y, IsQPOptimal (t • 1) A b c y → y = xSol) ∧
        Optimization.IsQPKKT (t • 1) c.ofLp A b xSol.ofLp pK) ∧
      (t = 0 → dK = 0 → IsQPOptimal 0 A b c xK ∧ Optimization.IsQPKKT 0 c.ofLp A b xK.ofLp pK) ∧
      (t = 0 → dK ≠ 0 → (∀ i : Fin m, (A *ᵥ dK.ofLp) i ≤ 0) ∧ ⟪c, dK⟫_ℝ = -‖dK‖ ^ 2 ∧
        ⟪c, dK⟫_ℝ < 0 ∧ (∀ Δ : ℝ, 0 ≤ Δ → xK + Δ • dK ∈ qpPolyhedron A b) ∧
        Tendsto (fun Δ : ℝ ↦ quadFun 0 c (xK + Δ • dK)) atTop atBot)) := by
  obtain ⟨K, hK_le, hstop, hlt, hnorm, hdist⟩ :=
    thm_finite_tI_termination (A := A) (b := b) (c := c) ht hx₀
  obtain ⟨hbp, hK_top, htraj⟩ := thm_finite_tI_trajectory ht hx₀ hlt hstop
  exact ⟨K, hK_le, hstop, hlt, hbp, hK_top, htraj, hnorm, hdist,
    thm_finite_tI_optimality ht (exactTIIter_mem_qpPolyhedron (t := t) (c := c) hx₀ K) hstop⟩

end TheoremFiniteTI

section LimiterApplication

private lemma fin_n2_cases {n : ℕ} (i : Fin (n + 2)) :
    (∃ k : Fin n, i = k.castAdd 2) ∨ i = ⟨n, by omega⟩ ∨ i = ⟨n + 1, by omega⟩ := by
  have hi_lt : i.1 < n + 2 := i.2
  rcases lt_trichotomy i.1 n with hi | hi | hi
  · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · exact Or.inr (Or.inl (Fin.ext hi))
  · exact Or.inr (Or.inr (Fin.ext (show i.1 = n + 1 by omega)))

/-- Constraint matrix `A ∈ ℝ^{(n+2) × n}` for the limiter QP. -/
def limiterMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin n) ℝ :=
  fun i j ↦ if i.1 < n then (if j.1 = i.1 then -1 else 0) else if i.1 = n then 1 else -1
theorem limiterMatrix_def (n : ℕ) : limiterMatrix n = fun i j ↦
    if i.1 < n then (if j.1 = i.1 then -1 else 0) else if i.1 = n then 1 else -1 := by rfl
@[simp] theorem limiterMatrix_apply_castAdd (n : ℕ) (i j : Fin n) :
    limiterMatrix n (i.castAdd 2) j = if j = i then -1 else 0 := by
  simp [limiterMatrix_def, Fin.ext_iff]
@[simp] theorem limiterMatrix_apply_n (n : ℕ) (j : Fin n) :
    limiterMatrix n ⟨n, by omega⟩ j = 1 := by simp [limiterMatrix_def]
@[simp] theorem limiterMatrix_apply_succ (n : ℕ) (j : Fin n) :
    limiterMatrix n ⟨n + 1, by omega⟩ j = -1 := by simp [limiterMatrix_def]
@[simp] theorem limiterMatrix_mulVec_castAdd (n : ℕ) (k : Fin n) (v : Fin n → ℝ) :
    (limiterMatrix n *ᵥ v) (k.castAdd 2) = -v k := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k] <;>
    [simp; (intro j _ hj; simp [hj]); exact fun h ↦ absurd (Finset.mem_univ _) h]
@[simp] theorem limiterMatrix_mulVec_n (n : ℕ) (v : Fin n → ℝ) :
    (limiterMatrix n *ᵥ v) ⟨n, by omega⟩ = ∑ j : Fin n, v j := by
  rw [Matrix.mulVec, dotProduct]; simp
@[simp] theorem limiterMatrix_mulVec_succ (n : ℕ) (v : Fin n → ℝ) :
    (limiterMatrix n *ᵥ v) ⟨n + 1, by omega⟩ = -∑ j : Fin n, v j := by
  rw [Matrix.mulVec, dotProduct]; simp [Finset.sum_neg_distrib]

theorem transpose_limiterMatrix_mulVec {n : ℕ} (p : Fin (n + 2) → ℝ) (j : Fin n) :
    ((limiterMatrix n)ᵀ *ᵥ p) j = -p (j.castAdd 2) + p ⟨n, by omega⟩ - p ⟨n + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast : Fin.last (n + 1) = ⟨n + 1, by omega⟩ := Fin.ext rfl
  have hmid : (Fin.last n).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
  have hcast : ∀ k : Fin n, k.castSucc.castSucc = k.castAdd 2 := fun _ ↦ Fin.ext rfl
  simp only [Matrix.transpose_apply, hlast, hmid, hcast, limiterMatrix_apply_succ,
    limiterMatrix_apply_n, limiterMatrix_apply_castAdd, neg_mul, one_mul]
  rw [Finset.sum_eq_single j] <;> [simp; (intro k _ hk; simp [hk.symm]);
    exact fun h ↦ absurd (Finset.mem_univ _) h]
  ring

/-- Right-hand side `b ∈ ℝ^{n+2}` of the positivity-preserving mass-conserving limiter QP. -/
def limiterRhs {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) : Fin (n + 2) → ℝ := fun i ↦
  if i.1 < n then -l else if i.1 = n then ∑ j : Fin n, fBar j else -(∑ j : Fin n, fBar j)
theorem limiterRhs_def {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    limiterRhs fBar l = fun i ↦
      if i.1 < n then -l else if i.1 = n then ∑ j : Fin n, fBar j else -(∑ j : Fin n, fBar j) :=
  by rfl
@[simp] theorem limiterRhs_castAdd {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) (i : Fin n) :
    limiterRhs fBar l (i.castAdd 2) = -l := by simp [limiterRhs_def]
@[simp] theorem limiterRhs_n {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    limiterRhs fBar l ⟨n, by omega⟩ = ∑ j : Fin n, fBar j := by simp [limiterRhs_def]
@[simp] theorem limiterRhs_succ {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    limiterRhs fBar l ⟨n + 1, by omega⟩ = -(∑ j : Fin n, fBar j) := by simp [limiterRhs_def]

/-- Feasibility predicate for the limiter QP. -/
def IsLimiterFeasible {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∑ i : Fin n, x i = ∑ i : Fin n, fBar i) ∧ ∀ i : Fin n, l ≤ x i
theorem isLimiterFeasible_def {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsLimiterFeasible fBar l x =
      ((∑ i : Fin n, x i = ∑ i : Fin n, fBar i) ∧ ∀ i : Fin n, l ≤ x i) := by rfl
@[simp, grind =] theorem isLimiterFeasible_iff {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsLimiterFeasible fBar l x ↔
      (∑ i : Fin n, x i = ∑ i : Fin n, fBar i) ∧ ∀ i : Fin n, l ≤ x i := by rfl

/-- Objective `(1 / 2) * ‖x - fBar‖²` of the limiter QP. -/
def limiterObj {n : ℕ} (fBar x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ‖x - fBar‖ ^ 2
theorem limiterObj_def {n : ℕ} (fBar x : EuclideanSpace ℝ (Fin n)) :
    limiterObj fBar x = (1 / 2 : ℝ) * ‖x - fBar‖ ^ 2 := by rfl
@[simp] theorem limiterObj_self {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) :
    limiterObj fBar fBar = 0 := by simp [limiterObj_def]

/-- Optimality predicate for the limiter QP. -/
def IsLimiterOptimal {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (xSol : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLimiterFeasible fBar l xSol ∧
    ∀ y : EuclideanSpace ℝ (Fin n), IsLimiterFeasible fBar l y →
      limiterObj fBar xSol ≤ limiterObj fBar y
theorem isLimiterOptimal_def {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (xSol : EuclideanSpace ℝ (Fin n)) : IsLimiterOptimal fBar l xSol =
      (IsLimiterFeasible fBar l xSol ∧ ∀ y, IsLimiterFeasible fBar l y →
        limiterObj fBar xSol ≤ limiterObj fBar y) := by rfl
@[simp, grind =] theorem isLimiterOptimal_iff {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (xSol : EuclideanSpace ℝ (Fin n)) : IsLimiterOptimal fBar l xSol ↔
      IsLimiterFeasible fBar l xSol ∧ ∀ y, IsLimiterFeasible fBar l y →
        limiterObj fBar xSol ≤ limiterObj fBar y := by rfl

theorem mem_qpPolyhedron_limiter_iff {n : ℕ} {fBar : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ qpPolyhedron (limiterMatrix n) (limiterRhs fBar l) ↔ IsLimiterFeasible fBar l x := by
  rw [mem_qpPolyhedron_iff, isLimiterFeasible_iff]
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hmass, hlow⟩ i ↦ ?_⟩
  · have h1 := h ⟨n, by omega⟩; have h2 := h ⟨n + 1, by omega⟩; simp at h1 h2; linarith
  · have hj := h (j.castAdd 2); simp at hj; linarith
  · rcases fin_n2_cases i with ⟨k, rfl⟩ | rfl | rfl
    · simp; linarith [hlow k]
    · simp [hmass.le]
    · simp; linarith

theorem limiterObj_eq_quadFun {n : ℕ} (fBar x : EuclideanSpace ℝ (Fin n)) :
    limiterObj fBar x = quadFun ((1 : ℝ) • 1) (-fBar) x + (1 / 2 : ℝ) * ‖fBar‖ ^ 2 := by
  have h1 : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = x :=
    WithLp.ofLp_injective 2 (by simp)
  rw [limiterObj_def, quadFun_def, h1, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    inner_neg_left, real_inner_comm x fBar]; ring

theorem isLimiterOptimal_iff_isQPOptimal {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (xSol : EuclideanSpace ℝ (Fin n)) :
    IsLimiterOptimal fBar l xSol ↔
      IsQPOptimal ((1 : ℝ) • 1) (limiterMatrix n) (limiterRhs fBar l) (-fBar) xSol := by
  rw [isLimiterOptimal_iff, isQPOptimal_iff, mem_qpPolyhedron_limiter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hle := h y (mem_qpPolyhedron_limiter_iff.mp hy)
    rw [limiterObj_eq_quadFun, limiterObj_eq_quadFun] at hle; linarith
  · have hle := h y (mem_qpPolyhedron_limiter_iff.mpr hy)
    rw [limiterObj_eq_quadFun, limiterObj_eq_quadFun]; linarith

/-- Clipped feasible initialization `x^(0)` on the limiter QP, guarding
the degenerate case `∑ max(fBar, l) = n * l`. -/
def limiterInit {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let denom := (∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l
  if denom = 0 then WithLp.toLp 2 (fun _ ↦ l)
  else let s := ((∑ i : Fin n, fBar i) - (n : ℝ) * l) / denom
    WithLp.toLp 2 fun i ↦ l + s * (max (fBar i) l - l)
theorem limiterInit_def {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    limiterInit fBar l =
      let denom := (∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l
      if denom = 0 then WithLp.toLp 2 (fun _ ↦ l)
      else let s := ((∑ i : Fin n, fBar i) - (n : ℝ) * l) / denom
        WithLp.toLp 2 fun i ↦ l + s * (max (fBar i) l - l) := by rfl
@[simp] theorem limiterInit_of_denom_eq_zero {n : ℕ} {fBar : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    (h : (∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l = 0) :
    limiterInit fBar l = WithLp.toLp 2 (fun _ ↦ l) := by simp [limiterInit_def, h]

theorem limiterInit_mem_qpPolyhedron {n : ℕ} {fBar : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    (hmass : (n : ℝ) * l ≤ ∑ i : Fin n, fBar i) :
    limiterInit fBar l ∈ qpPolyhedron (limiterMatrix n) (limiterRhs fBar l) := by
  rw [mem_qpPolyhedron_limiter_iff, isLimiterFeasible_iff]
  have hsum_l : ∑ _i : Fin n, l = (n : ℝ) * l := by simp
  have hle_max : ∑ i : Fin n, fBar i ≤ ∑ i : Fin n, max (fBar i) l :=
    Finset.sum_le_sum fun i _ ↦ le_max_left _ _
  by_cases hdenom : (∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l = 0
  · rw [limiterInit_of_denom_eq_zero hdenom]
    refine ⟨?_, fun _ ↦ le_rfl⟩; change ∑ _i : Fin n, l = ∑ i : Fin n, fBar i; linarith
  · have hdenom_pos : 0 < (∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l :=
      lt_of_le_of_ne (sub_nonneg.mpr (hmass.trans hle_max)) (Ne.symm hdenom)
    let s := ((∑ i : Fin n, fBar i) - (n : ℝ) * l) /
      ((∑ i : Fin n, max (fBar i) l) - (n : ℝ) * l)
    have hinit : ∀ i : Fin n, limiterInit fBar l i = l + s * (max (fBar i) l - l) := fun i ↦ by
      simp [limiterInit_def, hdenom, s]
    simp_rw [hinit]
    refine ⟨?_, fun i ↦ le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hmass) hdenom_pos.le)
        (sub_nonneg.mpr (le_max_right _ _)))⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_l]
    dsimp [s]; rw [div_mul_cancel₀ _ hdenom]; ring

/-- Water-filling reference vector `x_ref(ν)_i = max (fBar_i + ν) l`. -/
def waterFillingVec {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l ν : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (fBar i + ν) l
theorem waterFillingVec_def {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l ν : ℝ) :
    waterFillingVec fBar l ν = WithLp.toLp 2 fun i ↦ max (fBar i + ν) l := by rfl
@[simp] theorem waterFillingVec_apply {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l ν : ℝ)
    (i : Fin n) : waterFillingVec fBar l ν i = max (fBar i + ν) l := by rfl

theorem exists_waterFilling_mass_eq {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (hmass : (n : ℝ) * l ≤ ∑ i : Fin n, fBar i) :
    ∃ νStar : ℝ, ∑ i : Fin n, waterFillingVec fBar l νStar i = ∑ i : Fin n, fBar i := by
  let φ : ℝ → ℝ := fun ν ↦ ∑ i : Fin n, max (fBar i + ν) l
  have hcont : Continuous φ := by fun_prop
  let ν₁ : ℝ := min 0 (l - ∑ i : Fin n, |fBar i|)
  have hφ_le : φ ν₁ ≤ ∑ i : Fin n, fBar i := by
    have hmax : ∀ i : Fin n, max (fBar i + ν₁) l = l := fun i ↦ max_eq_right (by
      have hle_abs : fBar i ≤ ∑ j : Fin n, |fBar j| := (le_abs_self (fBar i)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (fBar j)) (Finset.mem_univ i))
      linarith [min_le_right (0 : ℝ) (l - ∑ j : Fin n, |fBar j|)])
    calc φ ν₁ = ∑ _i : Fin n, l := Finset.sum_congr rfl fun i _ ↦ hmax i
      _ = (n : ℝ) * l := by simp
      _ ≤ ∑ i : Fin n, fBar i := hmass
  have hφ_ge : ∑ i : Fin n, fBar i ≤ φ 0 := Finset.sum_le_sum fun i _ ↦ by dsimp only [φ]; simp
  obtain ⟨νStar, _, hν⟩ := intermediate_value_Icc (min_le_left 0 (l - ∑ i : Fin n, |fBar i|))
    hcont.continuousOn ⟨hφ_le, hφ_ge⟩
  exact ⟨νStar, by simp only [waterFillingVec_apply]; exact hν⟩

theorem isQPKKT_waterFilling {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) {l νStar : ℝ}
    (hmass : ∑ i : Fin n, waterFillingVec fBar l νStar i = ∑ i : Fin n, fBar i) :
    ∃ p : Fin (n + 2) → ℝ,
      Optimization.IsQPKKT ((1 : ℝ) • 1) (-fBar).ofLp (limiterMatrix n) (limiterRhs fBar l)
        (waterFillingVec fBar l νStar).ofLp p := by
  let p : Fin (n + 2) → ℝ := fun i ↦
    if h : i.1 < n then max (l - (fBar ⟨i.1, h⟩ + νStar)) 0
    else if i.1 = n then max (-νStar) 0 else max νStar 0
  refine ⟨p, mem_qpPolyhedron_iff_isQPFeasible.mp
      (mem_qpPolyhedron_limiter_iff.mpr ⟨hmass, fun j ↦ le_max_right _ _⟩),
    fun i ↦ by dsimp [p]; split_ifs <;> exact le_max_right _ _, fun i ↦ ?_, ?_⟩
  · rcases fin_n2_cases i with ⟨k, rfl⟩ | rfl | rfl
    · simp only [limiterMatrix_mulVec_castAdd, limiterRhs_castAdd, p, Fin.val_castAdd,
        k.2, ↓reduceDIte, Fin.eta]
      by_cases hle : l ≤ fBar k + νStar
      · rw [max_eq_right (by linarith), zero_mul]
      · rw [show (waterFillingVec fBar l νStar).ofLp k = l from
          max_eq_right (le_of_not_ge hle), neg_sub_neg, sub_self, mul_zero]
    · simp only [limiterMatrix_mulVec_n, limiterRhs_n]; rw [show ∑ j, _ = ∑ j, fBar j from hmass]
      simp
    · simp only [limiterMatrix_mulVec_succ, limiterRhs_succ]
      rw [show ∑ j, _ = ∑ j, fBar j from hmass]; simp
  · ext j
    have hpj : p (j.castAdd 2) = max (l - (fBar j + νStar)) 0 := by simp [p]
    have hpn : p ⟨n, by omega⟩ = max (-νStar) 0 := by simp [p]
    have hps : p ⟨n + 1, by omega⟩ = max νStar 0 := by simp [p]
    rw [Pi.add_apply, Pi.add_apply, WithLp.ofLp_neg, Pi.neg_apply, one_smul, Matrix.one_mulVec,
      transpose_limiterMatrix_mulVec, hpj, hpn, hps,
      show (waterFillingVec fBar l νStar).ofLp j = max (fBar j + νStar) l from
        waterFillingVec_apply fBar l νStar j, Pi.zero_apply]
    simp only [max_def]; split_ifs <;> linarith

theorem isLimiterOptimal_iff_eq_waterFilling {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n))
    {l νStar : ℝ} (hmass : ∑ i : Fin n, waterFillingVec fBar l νStar i = ∑ i : Fin n, fBar i)
    (xSol : EuclideanSpace ℝ (Fin n)) :
    IsLimiterOptimal fBar l xSol ↔ xSol = waterFillingVec fBar l νStar := by
  obtain ⟨p, hp_kkt⟩ := isQPKKT_waterFilling fBar hmass
  have href_opt : IsQPOptimal ((1 : ℝ) • 1) (limiterMatrix n) (limiterRhs fBar l) (-fBar)
      (waterFillingVec fBar l νStar) :=
    isQPOptimal_iff_isQPPrimalOpt.mpr
      (Optimization.isQPPrimalOpt_of_isQPKKT (posSemidef_smul_one zero_le_one) hp_kkt)
  obtain ⟨_, _, hu_uniq⟩ :=
    existsUnique_isQPOptimal_of_posDef (posDef_smul_one (n := n) zero_lt_one) (-fBar)
      ⟨waterFillingVec fBar l νStar, (isQPOptimal_iff.mp href_opt).1⟩
  rw [isLimiterOptimal_iff_isQPOptimal]
  exact ⟨fun hx ↦ (hu_uniq xSol hx).trans (hu_uniq _ href_opt).symm, fun h ↦ h ▸ href_opt⟩

/-- Positivity-preserving mass-conserving limiter: starting from
`limiterInit fBar l`, the exact piecewise `Q = 1` algorithm terminates in at most `2 ^ (n + 2) - 1`
steps at the unique KKT optimal water-filling solution `waterFillingVec fBar l νStar`. -/
theorem limiter_alg1_converges_to_waterFilling {n : ℕ} (fBar : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (hmass : (n : ℝ) * l ≤ ∑ i : Fin n, fBar i) :
    ∃ νStar : ℝ, ∃ K : ℕ, K ≤ 2 ^ (n + 2) - 1 ∧
      let A := limiterMatrix n; let b := limiterRhs fBar l
      let xK := exactTIIter 1 A b (-fBar) (limiterInit fBar l) K
      let pK := nnlsSolLI ((1 : ℝ) • 1) A b (-fBar) xK
      let xSol := xK + (1 : ℝ)⁻¹ • slowDirection ((1 : ℝ) • 1) A b (-fBar) xK
      tIStopThreshold 1 ≤ deltaFeas ((1 : ℝ) • 1) A b (-fBar) xK ∧
      (∀ j < K, deltaFeas ((1 : ℝ) • 1) A b (-fBar)
        (exactTIIter 1 A b (-fBar) (limiterInit fBar l) j) < tIStopThreshold 1) ∧
      IsLimiterOptimal fBar l xSol ∧
      Optimization.IsQPKKT ((1 : ℝ) • 1) (-fBar).ofLp A b xSol.ofLp pK ∧
      (∑ i : Fin n, waterFillingVec fBar l νStar i = ∑ i : Fin n, fBar i) ∧
      xSol = waterFillingVec fBar l νStar := by
  obtain ⟨νStar, hν⟩ := exists_waterFilling_mass_eq fBar l hmass
  obtain ⟨K, hK_le, hstop, hlt, _, _, _, _, _, hpos, _, _⟩ :=
    thm_finite_tI (A := limiterMatrix n) (b := limiterRhs fBar l) (c := -fBar) zero_le_one
      (limiterInit_mem_qpPolyhedron hmass)
  obtain ⟨hopt, _, hkkt⟩ := hpos zero_lt_one
  exact ⟨νStar, K, hK_le, hstop, hlt,
    (isLimiterOptimal_iff_isQPOptimal fBar l _).mpr hopt, hkkt, hν,
    (isLimiterOptimal_iff_eq_waterFilling fBar hν _).mp
      ((isLimiterOptimal_iff_isQPOptimal fBar l _).mpr hopt)⟩

end LimiterApplication

end Papers.arxiv_2610_30300
