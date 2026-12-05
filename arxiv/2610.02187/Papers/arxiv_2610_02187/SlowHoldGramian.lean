module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.SlowObstruction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Slow-Plant Hold Sequence, Continuous-Time Gramian, and Euler Convergence

This module formalizes the hold input sequence, its piecewise continuous-time ODE trajectory and
continuous-time state-input Gramian `M_ct ≻ 0`, uniform Euler convergence as `h ↓ 0`, Riemann sum
convergence of `h • (Z_h^0 * (Z_h^0)ᵀ)` to `M_ct`, and the singular value lower bound
`\sigma_{\min}(Z_h^0) \ge \alpha_1 h^{-1/2}` together with uniform trajectory and propagator bounds
from Appendix H (`\label{app:duration}`, paragraph "Attainment") of Peregudin and Dinh
(`arXiv:2610.02187v1`).

## Main declarations

- `holdInput`, `holdInput_def`, `holdInput_apply`, `holdInput_colVec_norm_le_one`: the hold
  input sequence holding each standard basis vector `e_1, ..., e_m` for `N` steps.
- `ctHoldTraj`, `ctHoldTraj_def`, `ctHoldTraj_zero`, `ctHoldTraj_add_nat_cast`,
  `continuousOn_ctHoldTraj`, `hasDerivAt_ctHoldTraj_Ioo`, `contDiffOn_ctHoldTraj_Ioo`: piecewise
  continuous-time ODE trajectory `y` solving `\dot{y} = G y + B u`, `y(0) = 0`, with continuity on
  `[0, m]` and smoothness/analyticity on each open unit interval `(j, j + 1)`.
- `ctHoldGramian`, `ctHoldGramian_def`, `ctHoldGramian_isSymm`, `dotProduct_ctHoldGramian_mulVec`,
  `posDef_ctHoldGramian`: continuous-time state-input Gramian `M_ct` and proof that `M_ct.PosDef`
  when `(G, B)` is controllable.
- `l2OpNorm_pow_slowStateMatrix_le_exp`, `l2OpNorm_h_smul_prevBlock_hold_le`,
  `slowHoldTraj_sub_ctHoldTraj_norm_le`, `slowHoldGramian`, `slowHoldGramian_def`,
  `slowHoldGramian_tendsto_ctHoldGramian`, `leastSingularValue_fromRows_hold_lower`:
  propagator exponential bound, uniform `O(h)` Euler convergence, Riemann sum convergence to `M_ct`,
  and the `\alpha_1 / \sqrt{h}` least-singular-value lower bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Appendix H (`\label{app:duration}`, paragraph "Attainment", line 100): `holdInput`,
  `ctHoldTraj`, `ctHoldGramian`, `posDef_ctHoldGramian`, `slowHoldGramian_tendsto_ctHoldGramian`,
  `leastSingularValue_fromRows_hold_lower`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix Filter Topology MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

/-! ### 1. Hold Input Sequence -/

section HoldInput

/-- The hold input sequence `U ∈ ℝ^{m × (m * N)}` holding each coordinate vector `e_1, ..., e_m`
in turn for `N` consecutive steps (`main.tex` line 100). -/
def holdInput (m N : ℕ) : Matrix (Fin m) (Fin (m * N)) ℝ :=
  Matrix.of fun r t ↦ if t.1 / N = r.1 then 1 else 0

lemma holdInput_def (m N : ℕ) :
    holdInput m N = Matrix.of fun r t ↦ if t.1 / N = r.1 then 1 else 0 := by rfl

@[simp] lemma holdInput_apply (m N : ℕ) (r : Fin m) (t : Fin (m * N)) :
    holdInput m N r t = if t.1 / N = r.1 then 1 else 0 := by rfl

lemma holdInput_colVec_norm_le_one (m N : ℕ) (t : Fin (m * N)) :
    ‖colVec (holdInput m N) t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
  rw [colVec_apply, holdInput_apply]
  split_ifs <;> simp

lemma colVec_holdInput_eq_single {m N : ℕ} (hN : 0 < N) (j : Fin m) (k : ℕ)
    (hk : k < N) (ht : j.1 * N + k < m * N) :
    colVec (holdInput m N) ⟨j.1 * N + k, ht⟩ = Pi.single j 1 := by
  ext r
  rw [colVec_apply, holdInput_apply, Pi.single_apply]
  have hdiv : (j.1 * N + k) / N = j.1 := by
    rw [Nat.mul_comm j.1 N, Nat.add_comm, Nat.add_mul_div_left k j.1 hN, Nat.div_eq_of_lt hk,
      zero_add]
  dsimp only
  rw [hdiv]
  by_cases hrj : j = r
  · subst hrj; simp
  · have hne : j.1 ≠ r.1 := fun h ↦ hrj (Fin.ext h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrj)]

end HoldInput

/-! ### 2. Piecewise Continuous-Time Hold Trajectory -/

section ContinuousTrajectory

/-- Discrete-time sequence of states `y(j)` at integer grid points `j ∈ ℕ` for the piecewise
continuous-time ODE `\dot{y} = G y + B e_j` with `y(0) = 0`. -/
def ctHoldStep {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | j + 1 =>
    NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B j +
      ∫ s in (0 : ℝ)..1,
        NormedSpace.exp (s • G) *ᵥ (B *ᵥ if h : j < m then Pi.single ⟨j, h⟩ 1 else 0)

@[simp] lemma ctHoldStep_zero {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ctHoldStep G B 0 = 0 := by rfl

lemma ctHoldStep_succ {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    ctHoldStep G B (j + 1) =
      NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B j +
        ∫ s in (0 : ℝ)..1,
          NormedSpace.exp (s • G) *ᵥ (B *ᵥ if h : j < m then Pi.single ⟨j, h⟩ 1 else 0) := by
  rfl

/-- Piecewise continuous-time trajectory `y : ℝ → Fin n → ℝ` solving `\dot{y} = G y + B u`,
`y(0) = 0`, where `u(s) = e_j` on `[j, j + 1)` for `j : Fin m`. -/
def ctHoldTraj {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (s : ℝ) : Fin n → ℝ :=
  if 0 ≤ s then
    let j : ℕ := Nat.floor s
    let τ : ℝ := s - (j : ℝ)
    NormedSpace.exp (τ • G) *ᵥ ctHoldStep G B j +
      ∫ r in (0 : ℝ)..τ,
        NormedSpace.exp (r • G) *ᵥ (B *ᵥ if h : j < m then Pi.single ⟨j, h⟩ 1 else 0)
  else 0

lemma ctHoldTraj_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (s : ℝ) :
    ctHoldTraj G B s =
      if 0 ≤ s then
        let j : ℕ := Nat.floor s
        let τ : ℝ := s - (j : ℝ)
        NormedSpace.exp (τ • G) *ᵥ ctHoldStep G B j +
          ∫ r in (0 : ℝ)..τ,
            NormedSpace.exp (r • G) *ᵥ (B *ᵥ if h : j < m then Pi.single ⟨j, h⟩ 1 else 0)
      else 0 := by rfl

@[simp] lemma ctHoldTraj_zero {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ctHoldTraj G B 0 = 0 := by
  rw [ctHoldTraj_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  simp

private lemma ctHoldTraj_at_nat_cast {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    ctHoldTraj G B (j : ℝ) = ctHoldStep G B j := by
  rw [ctHoldTraj_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg j) h)]
  simp [Nat.floor_natCast]

lemma ctHoldTraj_add_nat_cast {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ctHoldTraj G B ((j : ℝ) + τ) =
      NormedSpace.exp (τ • G) *ᵥ ctHoldTraj G B j +
        ∫ r in (0 : ℝ)..τ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1) := by
  rw [ctHoldTraj_at_nat_cast, ctHoldTraj_def]
  have hs0 : 0 ≤ (j : ℝ) + τ := by positivity
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h)]
  have hfl : Nat.floor ((j : ℝ) + τ) = j.1 := by
    rw [Nat.floor_eq_iff hs0]
    exact ⟨by linarith, by linarith⟩
  simp only [hfl, add_sub_cancel_left, j.isLt, ↓reduceDIte, Fin.eta]

lemma ctHoldTraj_add_one_nat_cast {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ctHoldTraj G B ((j : ℝ) + 1) =
      NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldTraj G B j +
        ∫ r in (0 : ℝ)..1, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1) := by
  have hnat : ((j : ℝ) + 1) = ((j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hnat, ctHoldTraj_at_nat_cast, ctHoldTraj_at_nat_cast, ctHoldStep_succ]
  simp only [j.isLt, ↓reduceDIte, Fin.eta]

private lemma continuous_exp_smul_mat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • G) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_smul_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • G) *ᵥ v :=
  (continuous_exp_smul_mat G).matrix_mulVec continuous_const

private lemma intervalIntegrable_exp_smul_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • G) *ᵥ v) volume a b :=
  (continuous_exp_smul_mulVec G v).intervalIntegrable a b

private lemma hasDerivAt_exp_smul_mat' {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • G)) (G * NormedSpace.exp (t • G)) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' G t

private lemma exp_smul_mul_exp_smul_mat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    NormedSpace.exp (a • G) * NormedSpace.exp (b • G) = NormedSpace.exp ((a + b) • G) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • G) (b • G)
    (((Commute.refl G).smul_left a).smul_right b)).symm

private lemma exp_smul_mulVec_intervalIntegral {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (c a b : ℝ) {f : ℝ → Fin n → ℝ} (hf : IntervalIntegrable f volume a b) :
    NormedSpace.exp (c • G) *ᵥ (∫ s in a..b, f s) =
      ∫ s in a..b, NormedSpace.exp (c • G) *ᵥ f s := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (c • G))
      cont := continuous_const.matrix_mulVec continuous_id }
  exact (L.intervalIntegral_comp_comm hf).symm

/-- Explicit ODE-solution formula on the `j`-th segment `s ↦ y_j(s)` defined on all of `ℝ` by
the Duhamel formula `exp ((s - j) • G) y(j) + ∫_0^{s - j} exp (r • G) B e_j dr`. -/
private def ctHoldBranch {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (s : ℝ) : Fin n → ℝ :=
  NormedSpace.exp ((s - (j : ℝ)) • G) *ᵥ ctHoldStep G B j +
    ∫ r in (0 : ℝ)..(s - (j : ℝ)), NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)

private lemma ctHoldBranch_eq_sub_integral {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (s : ℝ) :
    ctHoldBranch G B j s =
      NormedSpace.exp ((s - (j : ℝ)) • G) *ᵥ ctHoldStep G B j +
        ∫ r in (0 : ℝ)..(s - (j : ℝ)),
          NormedSpace.exp ((s - (j : ℝ) - r) • G) *ᵥ (B *ᵥ Pi.single j 1) := by
  dsimp only [ctHoldBranch]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ ↦ NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)) (s - (j : ℝ))
    (a := (0 : ℝ)) (b := s - (j : ℝ))
  simpa only [sub_self, sub_zero] using hsub.symm

private lemma hasDerivAt_ctHoldBranch {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (s : ℝ) :
    HasDerivAt (ctHoldBranch G B j)
      (G *ᵥ ctHoldBranch G B j s + B *ᵥ Pi.single j 1) s := by
  let τ : ℝ := s - (j : ℝ)
  let f : ℝ → Fin n → ℝ := fun r ↦ NormedSpace.exp ((-r) • G) *ᵥ (B *ᵥ Pi.single j 1)
  have hf_cont : Continuous f :=
    (continuous_exp_smul_mulVec G (B *ᵥ Pi.single j 1)).comp continuous_neg
  let g : ℝ → Fin n → ℝ := fun r ↦ ctHoldStep G B j + ∫ u in (0 : ℝ)..r, f u
  have hg_deriv : HasDerivAt g (f τ) τ := by
    simpa only [g] using (intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 τ)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousAt).const_add (ctHoldStep G B j)
  have hbranch_eq : ∀ t : ℝ,
      ctHoldBranch G B j t = NormedSpace.exp ((t - (j : ℝ)) • G) *ᵥ g (t - (j : ℝ)) := by
    intro t
    have heq := ctHoldBranch_eq_sub_integral G B j t
    rw [heq]
    dsimp only [g]
    rw [Matrix.mulVec_add,
      exp_smul_mulVec_intervalIntegral G (t - (j : ℝ)) 0 (t - (j : ℝ))
        (hf_cont.intervalIntegrable 0 (t - (j : ℝ)))]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f]
    rw [Matrix.mulVec_mulVec (B *ᵥ Pi.single j 1),
      exp_smul_mul_exp_smul_mat, ← sub_eq_add_neg]
  have hcomp_eq : ctHoldBranch G B j =
      (fun u : ℝ ↦ NormedSpace.exp (u • G) *ᵥ g u) ∘ (fun t : ℝ ↦ t - (j : ℝ)) := by
    ext t i
    exact congrFun (hbranch_eq t) i
  rw [hcomp_eq]
  have hexp_g : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • G) *ᵥ g u)
      (G *ᵥ (NormedSpace.exp (τ • G) *ᵥ g τ) + NormedSpace.exp (τ • G) *ᵥ f τ) τ := by
    rw [hasDerivAt_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ k : Fin n, NormedSpace.exp (u • G) i k * g u k)
        (∑ k : Fin n, ((G * NormedSpace.exp (τ • G)) i k * g τ k +
          NormedSpace.exp (τ • G) i k * f τ k)) τ := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hik : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • G) i k)
          ((G * NormedSpace.exp (τ • G)) i k) τ := by
        open scoped Matrix.Norms.L2Operator in
        let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          { toLinearMap :=
              { toFun := fun M ↦ M i k
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            cont := (continuous_apply k).comp ((continuous_apply i).comp continuous_id) }
        exact e.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_exp_smul_mat' G τ)
      exact hik.mul ((hasDerivAt_pi.mp hg_deriv) k)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hfull := hexp_g.scomp s ((hasDerivAt_id s).sub_const (j : ℝ))
  refine hfull.congr_deriv ?_
  change (1 : ℝ) • (G *ᵥ (NormedSpace.exp (τ • G) *ᵥ g τ) + NormedSpace.exp (τ • G) *ᵥ f τ) = _
  rw [one_smul, Function.comp_apply, ← hbranch_eq s]
  dsimp only [f]
  rw [Matrix.mulVec_mulVec (B *ᵥ Pi.single j 1),
    exp_smul_mul_exp_smul_mat, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mulVec]

private lemma ctHoldTraj_eq_ctHoldBranch_on_Icc {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {s : ℝ}
    (hs : s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1)) :
    ctHoldTraj G B s = ctHoldBranch G B j s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have h1 := ctHoldTraj_add_one_nat_cast G B j
    rw [ctHoldTraj_at_nat_cast] at h1
    simpa [ctHoldBranch] using h1
  · have hτ0 : 0 ≤ s - (j : ℝ) := sub_nonneg.mpr hs.1
    have hτ1 : s - (j : ℝ) < 1 := sub_lt_iff_lt_add'.mpr hlt
    have h1 := ctHoldTraj_add_nat_cast G B j hτ0 hτ1
    rw [add_sub_cancel, ctHoldTraj_at_nat_cast] at h1
    exact h1

lemma continuousOn_ctHoldTraj {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ContinuousOn (ctHoldTraj G B) (Set.Icc (0 : ℝ) m) := by
  have hseg : ∀ k : ℕ, k ≤ m → ContinuousOn (ctHoldTraj G B) (Set.Icc (0 : ℝ) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_const.congr fun x hx ↦
        congrArg (ctHoldTraj G B) (Set.mem_singleton_iff.mp hx)
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
      have hsub : Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
          Set.Icc (0 : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        ext s
        simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc, Set.mem_union]
        constructor
        · intro ⟨h0, h1⟩
          rcases le_total s k with hsk | hsk
          · exact Or.inl ⟨h0, hsk⟩
          · exact Or.inr ⟨hsk, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨h0, by linarith⟩
          · exact ⟨by linarith, h1⟩
      rw [hsub]
      refine (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨ih (Nat.le_of_succ_le hk), ?_⟩
      have hbranch_cont : Continuous (ctHoldBranch G B j) :=
        Differentiable.continuous fun s ↦ (hasDerivAt_ctHoldBranch G B j s).differentiableAt
      refine hbranch_cont.continuousOn.congr fun s hs ↦ ?_
      exact ctHoldTraj_eq_ctHoldBranch_on_Icc G B j hs
  exact hseg m le_rfl

lemma hasDerivAt_ctHoldTraj_Ioo {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {s : ℝ}
    (hs : s ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1)) :
    HasDerivAt (ctHoldTraj G B) (G *ᵥ ctHoldTraj G B s + B *ᵥ Pi.single j 1) s := by
  have heq_branch : ctHoldTraj G B s = ctHoldBranch G B j s :=
    ctHoldTraj_eq_ctHoldBranch_on_Icc G B j (Set.Ioo_subset_Icc_self hs)
  rw [heq_branch]
  refine (hasDerivAt_ctHoldBranch G B j s).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  exact ctHoldTraj_eq_ctHoldBranch_on_Icc G B j (Set.Ioo_subset_Icc_self hr)

private lemma contDiff_ctHoldBranch {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ContDiff ℝ ∞ (ctHoldBranch G B j) := by
  rw [contDiff_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun s ↦ (hasDerivAt_ctHoldBranch G B j s).differentiableAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_ctHoldBranch G B j s).differentiableAt, fun h ↦ absurd h (by simp),
      ?_⟩
    have hderiv_eq : deriv (ctHoldBranch G B j) =
        fun s ↦ G *ᵥ ctHoldBranch G B j s + B *ᵥ Pi.single j 1 := by
      ext s i
      exact congrFun (hasDerivAt_ctHoldBranch G B j s).deriv i
    rw [hderiv_eq]
    have hlin : ContDiff ℝ (k : ℕ∞ω) (G.mulVecLin.toContinuousLinearMap) :=
      G.mulVecLin.toContinuousLinearMap.contDiff
    exact (hlin.comp ih).add contDiff_const

lemma contDiffOn_ctHoldTraj_Ioo {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ContDiffOn ℝ ∞ (ctHoldTraj G B) (Set.Ioo (j : ℝ) ((j : ℝ) + 1)) := by
  refine (contDiff_ctHoldBranch G B j).contDiffOn.congr fun s hs ↦ ?_
  exact ctHoldTraj_eq_ctHoldBranch_on_Icc G B j (Set.Ioo_subset_Icc_self hs)

end ContinuousTrajectory

/-! ### 3. Continuous-Time Hold Gramian and Positive Definiteness -/

section ContinuousGramian

/-- Continuous-time state-input Gramian `M_ct ∈ ℝ^{(n+m) × (n+m)}`:
`M_ct = ∑ j : Fin m, ∫ τ in 0..1, (y(j + τ) ⊕ᵥ e_j)(y(j + τ) ⊕ᵥ e_j)ᵀ`. -/
def ctHoldGramian {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  ∑ j : Fin m, ∫ τ in (0 : ℝ)..1,
    Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
      (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)

lemma ctHoldGramian_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ctHoldGramian G B =
      ∑ j : Fin m, ∫ τ in (0 : ℝ)..1,
        Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
          (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) := by
  rfl

private lemma continuousOn_ctHoldTraj_shift {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ContinuousOn (fun τ : ℝ ↦ ctHoldTraj G B ((j : ℝ) + τ)) (Set.Icc (0 : ℝ) 1) := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (j : ℝ) + τ) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) m) := by
    intro τ hτ
    have hj1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg j.1) hτ.1, by linarith [hτ.2]⟩
  exact (continuousOn_ctHoldTraj G B).comp (continuous_const.add continuous_id).continuousOn hmaps

private lemma continuousOn_ctHoldGramian_integrand {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ContinuousOn
      (fun τ : ℝ ↦
        Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
          (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1))
      (Set.Icc (0 : ℝ) 1) := by
  have hvec : ContinuousOn (fun τ : ℝ ↦ ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
      (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    rintro (i | r)
    · exact (continuous_apply i).comp_continuousOn (continuousOn_ctHoldTraj_shift G B j)
    · exact continuousOn_const
  change ContinuousOn (fun τ : ℝ ↦ fun p q : Fin n ⊕ Fin m ↦
    (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) p *
      (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) q) (Set.Icc (0 : ℝ) 1)
  rw [continuousOn_pi]
  intro p
  rw [continuousOn_pi]
  intro q
  exact ((continuous_apply p).comp_continuousOn hvec).mul
    ((continuous_apply q).comp_continuousOn hvec)

private lemma intervalIntegrable_ctHoldGramian_integrand {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    IntervalIntegrable
      (fun τ : ℝ ↦
        Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
          (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1))
      volume 0 1 :=
  (continuousOn_ctHoldGramian_integrand G B j).intervalIntegrable_of_Icc zero_le_one

lemma ctHoldGramian_isSymm {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (ctHoldGramian G B).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, ctHoldGramian_def, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let epq : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M p q
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply q).comp ((continuous_apply p).comp continuous_id) }
  let eqp : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M q p
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply p).comp ((continuous_apply q).comp continuous_id) }
  have hint := intervalIntegrable_ctHoldGramian_integrand G B j
  change eqp (∫ τ in (0 : ℝ)..1, _) = epq (∫ τ in (0 : ℝ)..1, _)
  rw [← eqp.intervalIntegral_comp_comm hint, ← epq.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
      (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) q p) =
    (Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
      (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) p q)
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_mulVec_real {κ : Type*} [Fintype κ] (u v w : κ → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

lemma dotProduct_ctHoldGramian_mulVec {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (a : Fin n → ℝ) (c : Fin m → ℝ) :
    (a ⊕ᵥ c) ⬝ᵥ (ctHoldGramian G B *ᵥ (a ⊕ᵥ c)) =
      ∑ j : Fin m, ∫ τ in (0 : ℝ)..1, (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j) ^ 2 := by
  let q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ (a ⊕ᵥ c) ⬝ᵥ (M *ᵥ (a ⊕ᵥ c))
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
      cont := Continuous.dotProduct continuous_const
        (continuous_id.matrix_mulVec continuous_const) }
  change q (ctHoldGramian G B) = _
  rw [ctHoldGramian_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint := intervalIntegrable_ctHoldGramian_integrand G B j
  rw [← q.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (a ⊕ᵥ c) ⬝ᵥ (Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
    (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) *ᵥ (a ⊕ᵥ c)) = _
  have hdot : (a ⊕ᵥ c) ⬝ᵥ (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) =
      a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  rw [vecMulVec_mulVec_real, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) (a ⊕ᵥ c), hdot, ← sq]

private lemma eq_zero_of_isControllable_dotProduct_zero_hold {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) {a : Fin n → ℝ}
    (ha : ∀ (r : Fin m) (p : ℕ), a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r 1) = 0) :
    a = 0 := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | a ⬝ᵥ w = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        change a ⬝ᵥ (_ + _) = 0
        rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c x hx ↦ by
        change a ⬝ᵥ (c • x) = 0
        rw [dotProduct_smul, hx, smul_zero] }
  have hle : Matrix.reachableSubmodule A B ≤ S := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun p ↦ ?_
    rintro _ ⟨v, rfl⟩
    change a ⬝ᵥ ((A ^ p * B) *ᵥ v) = 0
    have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : ℝ) := by ext r; simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ha r p, mul_zero]
  have haS : a ∈ S := hle (by rw [Matrix.isControllable_iff.mp hctrl]; trivial)
  have hnorm : l2VecNorm a ^ 2 = 0 := by rw [l2VecNorm_sq_eq_dotProduct]; exact haS
  exact (l2VecNorm_eq_zero_iff a).mp (sq_eq_zero_iff.mp hnorm)

private lemma dotProduct_pow_mulVec_ctHoldStep_eq_zero {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (a : Fin n → ℝ)
    {j : ℕ} (hj : j ≤ m)
    (ha : ∀ r : Fin m, r.1 < j → ∀ k : ℕ, a ⬝ᵥ ((G ^ k * B) *ᵥ Pi.single r 1) = 0) :
    ∀ k : ℕ, a ⬝ᵥ (G ^ k *ᵥ ctHoldStep G B j) = 0 := by
  induction j with
  | zero =>
    intro k
    simp [ctHoldStep_zero]
  | succ j ih =>
    intro k
    have ih' := ih (Nat.le_of_succ_le hj) fun r hr p ↦ ha r (Nat.lt_succ_of_lt hr) p
    rw [ctHoldStep_succ, Matrix.mulVec_add, dotProduct_add]
    have hlt : j < m := Nat.lt_of_succ_le hj
    simp only [hlt, ↓reduceDIte]
    have h1 : a ⬝ᵥ (G ^ k *ᵥ (NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B j)) = 0 := by
      let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun M ↦ a ⬝ᵥ (G ^ k *ᵥ (M *ᵥ ctHoldStep G B j))
              map_add' := fun M N ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
              map_smul' := fun c M ↦ by
                simp [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul] }
          cont := Continuous.dotProduct continuous_const
            (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)) }
      open scoped Matrix.Norms.L2Operator in
      have hsum : HasSum (fun p : ℕ ↦ (p.factorial⁻¹ : ℝ) • ((1 : ℝ) • G) ^ p)
          (NormedSpace.exp ((1 : ℝ) • G)) := by
        let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
        rw [NormedSpace.exp_eq_tsum ℝ]
        exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) ((1 : ℝ) • G)).congr
          fun p ↦ NormedSpace.expSeries_apply_eq ((1 : ℝ) • G) p).hasSum
      have hmap : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (L (NormedSpace.exp ((1 : ℝ) • G))) := by
        refine (hsum.map L.toAddMonoidHom L.continuous).congr_fun fun p ↦ Eq.symm ?_
        change L ((p.factorial⁻¹ : ℝ) • ((1 : ℝ) • G) ^ p) = 0
        rw [map_smul, smul_eq_mul, one_smul]
        change (p.factorial : ℝ)⁻¹ * (a ⬝ᵥ (G ^ k *ᵥ (G ^ p *ᵥ ctHoldStep G B j))) = 0
        rw [Matrix.mulVec_mulVec, ← pow_add, ih' (k + p), mul_zero]
      exact (hasSum_zero.unique hmap).symm
    have h2 : a ⬝ᵥ (G ^ k *ᵥ ∫ s in (0 : ℝ)..1,
          NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single ⟨j, hlt⟩ 1)) = 0 := by
      let L : (Fin n → ℝ) →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun v ↦ a ⬝ᵥ (G ^ k *ᵥ v)
              map_add' := fun u v ↦ by rw [Matrix.mulVec_add, dotProduct_add]
              map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
          cont := Continuous.dotProduct continuous_const
            (continuous_const.matrix_mulVec continuous_id) }
      have hint := intervalIntegrable_exp_smul_mulVec G (B *ᵥ Pi.single ⟨j, hlt⟩ 1) 0 1
      change L (∫ s in (0 : ℝ)..1, _) = 0
      rw [← L.intervalIntegral_comp_comm hint]
      have hconst0 : (fun s : ℝ ↦ L (NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single ⟨j, hlt⟩ 1))) =
          0 := by
        ext s
        change a ⬝ᵥ (G ^ k *ᵥ (NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single ⟨j, hlt⟩ 1))) = 0
        let L' : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          { toLinearMap :=
              { toFun := fun M ↦ a ⬝ᵥ (G ^ k *ᵥ (M *ᵥ (B *ᵥ Pi.single ⟨j, hlt⟩ 1)))
                map_add' := fun M N ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
                map_smul' := fun c M ↦ by
                  simp [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul] }
            cont := Continuous.dotProduct continuous_const
              (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)) }
        open scoped Matrix.Norms.L2Operator in
        have hsum : HasSum (fun p : ℕ ↦ (p.factorial⁻¹ : ℝ) • (s • G) ^ p)
            (NormedSpace.exp (s • G)) := by
          let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
          rw [NormedSpace.exp_eq_tsum ℝ]
          exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (s • G)).congr
            fun p ↦ NormedSpace.expSeries_apply_eq (s • G) p).hasSum
        have hmap : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (L' (NormedSpace.exp (s • G))) := by
          refine (hsum.map L'.toAddMonoidHom L'.continuous).congr_fun fun p ↦ Eq.symm ?_
          change L' ((p.factorial⁻¹ : ℝ) • (s • G) ^ p) = 0
          rw [map_smul, smul_eq_mul, smul_pow]
          change (p.factorial : ℝ)⁻¹ * (a ⬝ᵥ (G ^ k *ᵥ ((s ^ p • G ^ p) *ᵥ
            (B *ᵥ Pi.single ⟨j, hlt⟩ 1)))) = 0
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add,
            ha ⟨j, hlt⟩ (Nat.lt_succ_self j) (k + p), mul_zero, mul_zero]
        exact (hasSum_zero.unique hmap).symm
      rw [hconst0, Pi.zero_def, intervalIntegral.integral_zero]
    rw [h1, h2, add_zero]

private lemma deriv_dotProduct_pow_ctHoldBranch_eq_zero {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin n → ℝ) (r₀ : Fin m) (p : ℕ)
    (hp : ∀ s ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
      a ⬝ᵥ (G ^ p *ᵥ ctHoldBranch G B r₀ s) = 0) :
    ∀ t ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
      a ⬝ᵥ (G ^ (p + 1) *ᵥ ctHoldBranch G B r₀ t) +
        a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r₀ 1) = 0 := by
  intro t ht
  let g : ℝ → ℝ := fun u ↦ a ⬝ᵥ (G ^ p *ᵥ ctHoldBranch G B r₀ u)
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun w ↦ a ⬝ᵥ (G ^ p *ᵥ w)
          map_add' := fun u w ↦ by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c w ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
      cont := Continuous.dotProduct continuous_const
        (continuous_const.matrix_mulVec continuous_id) }
  have h1 : HasDerivAt g
      (a ⬝ᵥ (G ^ (p + 1) *ᵥ ctHoldBranch G B r₀ t + (G ^ p * B) *ᵥ Pi.single r₀ 1)) t := by
    refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctHoldBranch G B r₀ t)).congr_deriv ?_
    change a ⬝ᵥ (G ^ p *ᵥ (G *ᵥ ctHoldBranch G B r₀ t + B *ᵥ Pi.single r₀ 1)) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ]
  have h2 : HasDerivAt g 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hp u hu)
  simpa [dotProduct_add] using h1.unique h2

private lemma dotProduct_pow_mulVec_B_eq_zero_of_Ioo {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin n → ℝ) (r₀ : Fin m) (p : ℕ)
    (hstep : a ⬝ᵥ (G ^ (p + 1) *ᵥ ctHoldStep G B r₀.1) = 0)
    (hp : ∀ s ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
      a ⬝ᵥ (G ^ p *ᵥ ctHoldBranch G B r₀ s) = 0) :
    a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r₀ 1) = 0 := by
  have hderiv_at := deriv_dotProduct_pow_ctHoldBranch_eq_zero G B a r₀ p hp
  let φ : ℝ → ℝ := fun t ↦ a ⬝ᵥ (G ^ (p + 1) *ᵥ ctHoldBranch G B r₀ t) +
    a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r₀ 1)
  have hφ_cont : Continuous φ :=
    (Continuous.dotProduct continuous_const (continuous_const.matrix_mulVec
      (Differentiable.continuous fun t ↦
        (hasDerivAt_ctHoldBranch G B r₀ t).differentiableAt))).add continuous_const
  have hmem_clos : (r₀ : ℝ) ∈ closure (Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1)) := by
    rw [closure_Ioo (by linarith)]
    exact ⟨le_rfl, by linarith⟩
  have hφ0 : φ (r₀ : ℝ) = 0 :=
    (isClosed_singleton.preimage hφ_cont).closure_subset_iff.mpr (fun t ht ↦ hderiv_at t ht)
      hmem_clos
  have hbranch_r0 : ctHoldBranch G B r₀ (r₀ : ℝ) = ctHoldStep G B r₀.1 := by
    simp [ctHoldBranch]
  dsimp only [φ] at hφ0
  rwa [hbranch_r0, hstep, zero_add] at hφ0

/-- Positive definiteness of the continuous-time hold Gramian `M_ct` whenever `(G, B)` is
controllable (`main.tex` line 100). -/
theorem posDef_ctHoldGramian {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : G.IsControllable B) :
    (ctHoldGramian G B).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (ctHoldGramian_isSymm G B), fun v hv ↦ ?_⟩
  rw [star_trivial]
  let a : Fin n → ℝ := v ∘ Sum.inl
  let c : Fin m → ℝ := v ∘ Sum.inr
  have hv_eq : v = a ⊕ᵥ c := by ext (i | r) <;> rfl
  rw [hv_eq, dotProduct_ctHoldGramian_mulVec]
  have hterm_nn : ∀ j : Fin m, 0 ≤ ∫ τ in (0 : ℝ)..1,
      (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j) ^ 2 := fun j ↦
    intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ j : Fin m, ∫ τ in (0 : ℝ)..1,
      (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ hterm_nn j
  refine lt_of_le_of_ne hsum_nn ?_
  intro hzero
  have hzero_symm : ∑ j : Fin m, ∫ τ in (0 : ℝ)..1,
      (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j) ^ 2 = 0 := hzero.symm
  have hterm_zero : ∀ j : Fin m, ∫ τ in (0 : ℝ)..1,
      (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j) ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hterm_nn j')).mp hzero_symm j
      (Finset.mem_univ j)
  have hpointwise : ∀ (j : Fin m), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + τ) + c j = 0 := by
    intro j τ hτ
    let f : ℝ → ℝ := fun t ↦ (a ⬝ᵥ ctHoldTraj G B ((j : ℝ) + t) + c j) ^ 2
    let La : (Fin n → ℝ) →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun w ↦ a ⬝ᵥ w
            map_add' := fun u w ↦ dotProduct_add a u w
            map_smul' := fun r w ↦ dotProduct_smul r a w }
        cont := Continuous.dotProduct continuous_const continuous_id }
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
      ((La.continuous.comp_continuousOn (continuousOn_ctHoldTraj_shift G B j)).add
        continuousOn_const).pow 2
    have hfz : f τ = 0 := by
      by_contra hne
      have hpos : 0 < f τ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont τ hτ (f τ / 2) (by linarith)
      let lo := max 0 (τ - δ / 2)
      let hi := min 1 (τ + δ / 2)
      have hlohi : lo < hi := by
        dsimp [lo, hi]
        exact lt_min (max_lt zero_lt_one (by linarith [hτ.2, hδpos]))
          (max_lt (by linarith [hτ.1, hδpos]) (by linarith))
      have hsub : Set.Ioo lo hi ⊆ Function.support f ∩ Set.Ioc 0 1 := by
        intro t ht
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
        have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
        have hdist : dist t τ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (τ - δ / 2), ht.1],
                 by linarith [min_le_right (1 : ℝ) (τ + δ / 2), ht.2]⟩
        have hft := hδ t ⟨ht0.le, ht1⟩ hdist
        rw [Real.dist_eq, abs_lt] at hft
        exact ⟨Function.mem_support.mpr (by linarith : (0 : ℝ) < f t).ne', ⟨ht0, ht1⟩⟩
      have h0ae : 0 ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] f := by
        rw [Filter.EventuallyLE, Set.uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun _ _ ↦ sq_nonneg _
      have hmeas : 0 < volume (Function.support f ∩ Set.Ioc 0 1) := by
        have hvol : 0 < volume (Set.Ioo lo hi) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlohi)
        exact hvol.trans_le (measure_mono hsub)
      have hint_pos : 0 < ∫ t in (0 : ℝ)..1, f t :=
        (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae
          (hf_cont.intervalIntegrable_of_Icc zero_le_one)).mpr ⟨zero_lt_one, hmeas⟩
      exact absurd (hterm_zero j) hint_pos.ne'
    exact sq_eq_zero_iff.mp hfz
  have hind : ∀ k : ℕ, k ≤ m →
      (∀ r : Fin m, r.1 < k → c r = 0) ∧
      (∀ r : Fin m, r.1 < k → ∀ p : ℕ, a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r 1) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ hr ↦ by omega, fun _ hr ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihc, iha⟩ := ih (Nat.le_of_succ_le hk)
      let r₀ : Fin m := ⟨k, hk⟩
      have hstep0 : ∀ p : ℕ, a ⬝ᵥ (G ^ p *ᵥ ctHoldStep G B k) = 0 :=
        dotProduct_pow_mulVec_ctHoldStep_eq_zero G B a (Nat.le_of_succ_le hk) iha
      have hcr₀ : c r₀ = 0 := by
        have hp0 := hpointwise r₀ 0 ⟨le_rfl, zero_le_one⟩
        rw [add_zero, ctHoldTraj_at_nat_cast] at hp0
        have ha0 := hstep0 0
        rw [pow_zero, Matrix.one_mulVec] at ha0
        linarith
      have hjoint : ∀ p : ℕ,
          (∀ s ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
            a ⬝ᵥ (G ^ p *ᵥ ctHoldBranch G B r₀ s) = 0) ∧
          a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r₀ 1) = 0 := by
        intro p
        induction p with
        | zero =>
          have h0 : ∀ s ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
              a ⬝ᵥ (G ^ 0 *ᵥ ctHoldBranch G B r₀ s) = 0 := by
            intro s hs
            rw [pow_zero, Matrix.one_mulVec]
            have hp := hpointwise r₀ (s - (r₀ : ℝ))
              ⟨sub_nonneg.mpr hs.1.le, sub_le_iff_le_add'.mpr hs.2.le⟩
            rw [add_sub_cancel, hcr₀, add_zero] at hp
            rwa [ctHoldTraj_eq_ctHoldBranch_on_Icc G B r₀ (Set.Ioo_subset_Icc_self hs)] at hp
          exact ⟨h0, dotProduct_pow_mulVec_B_eq_zero_of_Ioo G B a r₀ 0 (hstep0 1) h0⟩
        | succ p ihp =>
          obtain ⟨ihp_Ioo, ihp_B⟩ := ihp
          have hp1_Ioo : ∀ t ∈ Set.Ioo (r₀ : ℝ) ((r₀ : ℝ) + 1),
              a ⬝ᵥ (G ^ (p + 1) *ᵥ ctHoldBranch G B r₀ t) = 0 := fun t ht ↦ by
            have h := deriv_dotProduct_pow_ctHoldBranch_eq_zero G B a r₀ p ihp_Ioo t ht
            rwa [ihp_B, add_zero] at h
          exact ⟨hp1_Ioo, dotProduct_pow_mulVec_B_eq_zero_of_Ioo G B a r₀ (p + 1)
            (hstep0 (p + 2)) hp1_Ioo⟩
      have har₀ : ∀ p : ℕ, a ⬝ᵥ ((G ^ p * B) *ᵥ Pi.single r₀ 1) = 0 := fun p ↦ (hjoint p).2
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases hlt : r.1 < k
        · exact ihc r hlt
        · rw [show r = r₀ from Fin.ext (by dsimp [r₀]; omega)]; exact hcr₀
      · by_cases hlt : r.1 < k
        · exact iha r hlt
        · rw [show r = r₀ from Fin.ext (by dsimp [r₀]; omega)]; exact har₀
  obtain ⟨hc_all, ha_all⟩ := hind m le_rfl
  have ha0 : a = 0 :=
    eq_zero_of_isControllable_dotProduct_zero_hold hctrl fun r p ↦ ha_all r r.isLt p
  have hv0 : v = 0 := by
    rw [hv_eq]
    ext (i | r)
    · exact congrFun ha0 i
    · exact hc_all r r.isLt
  exact hv hv0

end ContinuousGramian

end Papers.arxiv_2610_02187
