module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2604_21526.Schemes

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Global Convergence and Isotropic Exactness of Super-Schemes

Global convergence theorems and exact one-step isotropic convergence results for the super-schemes
`SS1`, `SS2`, and `SS3` from `arXiv:2604.21526`:

- **Convex first-order optimality (Eqs. (1)–(3))**: for a convex function
  `f : H → ℝ` with Fréchet gradient `g xStar` at `xStar`, `g xStar = 0 ↔ IsMinOn f univ xStar`.
- **SPD Linear Systems (`Theorem 1`, Eqs. (29)–(30))**: exact
  one-step squared-residual reduction, strict monotonic decrease, Kantorovich-type geometric
  contraction `‖A x_{k+1} - b‖² ≤ (1 - (μ / (‖A‖ + 1))²) ‖A x_k - b‖²`, global convergence of
  `ss1Iter` and `ss1IterWith choice` (`choice ∈ {.bb1, .bb2}`) to `xStar`, and finite-step
  termination of `Algorithm 1` (`alg1Run` / `ss1Run`) for both Eq. (6)
  and Eq. (7).
- **Strongly Monotone Well-Conditioned Nonlinear Maps (`Theorem 1`)**: explicit step-size
  bounds `μ / L² ≤ optStepBB1 g x ≤ 1 / μ`, geometric residual contraction
  `‖g (ss1Step g x)‖² ≤ (L² / μ² - 1) ‖g x‖²` for `L² < 2 μ²`, and global iterate convergence.
- **Isotropic SPD Exactness (`Corollary 1`)**: exact one-step convergence of `SS1` (both
  Eq. (6) and Eq. (7)), `SS2`, and `SS3` on isotropic systems `c • x - b = 0`
  (`c ≠ 0`).

## Source correspondence

Anchored to `UCONST20260423_last_updated.tex` (`arXiv:2604.21526`):
- Eqs. (1)–(3) (line 111): `convex_hasGradientAt_isMinOn_iff`.
- Theorem 1 (Section 2), Eqs. (29)–(30), and `Algorithm 1`:
  `norm_sq_apply_ss1Step_spd`, `norm_apply_ss1Step_spd_lt`, `norm_sq_apply_ss1Step_spd_le`,
  `norm_apply_ss1Iter_spd_le`, `tendsto_norm_apply_ss1Iter_spd`, `tendsto_ss1Iter_spd`,
  `tendsto_norm_apply_ss1IterWith_spd`, `tendsto_ss1IterWith_spd`,
  `exists_norm_apply_alg1Run_spd_lt`, `exists_norm_apply_ss1Run_spd_lt`,
  `optStepBB1_bounds_of_strongMono_lipschitz`,
  `norm_sq_apply_ss1Step_le_of_strongMono_lipschitz`,
  `tendsto_norm_apply_ss1Iter_of_strongMono_lipschitz`, `tendsto_ss1Iter_of_strongMono_lipschitz`.
- Corollary 1 (`lines 236–238`, isotropic case): `ss1StepWith_eq_of_smul_sub`,
  `ss1Step_eq_of_smul_sub`, `ss2Step_eq_of_smul_sub`, `ss3Step_eq_of_smul_sub`.
-/

public section

open scoped InnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2604_21526

section ConvexOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order necessary and sufficient optimality for convex optimization
(Eq. (1)–Eq. (3)): if `f : H → ℝ` is convex on `Set.univ` and has Fréchet
gradient `v` at `xStar`, then `v = 0` if and only if `xStar` is a global minimizer of `f`. -/
theorem convex_hasGradientAt_isMinOn_iff {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {xStar v : H} (hgrad : HasGradientAt f v xStar) :
    v = 0 ↔ IsMinOn f Set.univ xStar := by
  constructor
  · rintro rfl y _
    change f xStar ≤ f y
    have hline : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (y - xStar)))
        ⟪(0 : H), y - xStar⟫_ℝ 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
      have hgrad0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H (0 : H))
          (xStar + (0 : ℝ) • (y - xStar)) := by
        simpa using hgrad.hasFDerivAt
      exact hgrad0.comp_hasDerivAt 0 hpath
    rw [inner_zero_left] at hline
    have hderiv_nonneg : ∀ t : ℝ, 0 < t → t < 1 →
        (f (xStar + t • (y - xStar)) - f xStar) / t ≤ f y - f xStar := by
      intro t ht0 ht1
      have hcomb : xStar + t • (y - xStar) = (1 - t) • xStar + t • y := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hle := hconv.2 (Set.mem_univ xStar) (Set.mem_univ y)
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      rw [← hcomb] at hle
      simp only [smul_eq_mul] at hle
      rw [div_le_iff₀ ht0]
      nlinarith
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (f xStar - f y) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have ht : Tendsto (fun t : ℝ ↦ (f (xStar + t • (y - xStar)) - f xStar) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simp only [div_eq_inv_mul]
      simpa using hline.tendsto_slope_zero_right
    obtain ⟨t, h1_lt, ht0, ht_lt1⟩ :=
      (((tendsto_order.mp ht).1 (-δ) (neg_lt_zero.mpr hδ)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    have h1 := hderiv_nonneg t ht0 ht_lt1
    have h2 : -δ < (f (xStar + t • (y - xStar)) - f xStar) / t := h1_lt
    dsimp [δ] at h2
    linarith
  · intro hmin
    apply ext_inner_right ℝ
    intro u
    rw [inner_zero_left]
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add xStar
    have hgrad0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H v) (xStar + (0 : ℝ) • u) := by
      simpa using hgrad.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (xStar + t • u)) ⟪v, u⟫_ℝ 0 := by
      exact hgrad0.comp_hasDerivAt 0 hpath
    have hloc : IsLocalMin (fun t : ℝ ↦ f (xStar + t • u)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (xStar + t • u))
    exact hloc.hasDerivAt_eq_zero hcomp

end ConvexOptimality

section SPDLinearBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward residual difference identity for `g x = A x - b`: `g (w(x)) - g x = A (g x)`. -/
theorem sub_apply_auxPoint_spd (A : H →L[ℝ] H) (b x : H) :
    (fun y ↦ A y - b) (auxPoint (fun y ↦ A y - b) x) - (A x - b) = A (A x - b) := by
  rw [auxPoint_def]
  dsimp only
  rw [map_add]
  abel

/-- Optimal step size Eq. (6) specialized to the linear system `A x - b = 0`. -/
theorem optStepBB1_spd (A : H →L[ℝ] H) (b x : H) :
    optStepBB1 (fun y ↦ A y - b) x = ⟪A (A x - b), A x - b⟫_ℝ / ‖A (A x - b)‖ ^ 2 := by
  rw [optStepBB1_def, sub_apply_auxPoint_spd]

/-- Optimal step size Eq. (7) specialized to the linear system `A x - b = 0`. -/
theorem optStepBB2_spd (A : H →L[ℝ] H) (b x : H) :
    optStepBB2 (fun y ↦ A y - b) x = ‖A x - b‖ ^ 2 / ⟪A x - b, A (A x - b)⟫_ℝ := by
  rw [optStepBB2_def, sub_apply_auxPoint_spd]

/-- Residual recurrence after one `SS1` step on `g x = A x - b`. -/
theorem apply_ss1Step_spd (A : H →L[ℝ] H) (b x : H) :
    A (ss1Step (fun y ↦ A y - b) x) - b =
      (A x - b) - optStepBB1 (fun y ↦ A y - b) x • A (A x - b) := by
  rw [ss1Step_def, Optimization.steepestDescentStep_def, map_sub, map_smul]
  abel

/-- Exact one-step squared-residual reduction Eq. (19) for `g x = A x - b`. -/
theorem norm_sq_apply_ss1Step_spd (A : H →L[ℝ] H) (b x : H) :
    ‖A (ss1Step (fun y ↦ A y - b) x) - b‖ ^ 2 =
      ‖A x - b‖ ^ 2 - ⟪A (A x - b), A x - b⟫_ℝ ^ 2 / ‖A (A x - b)‖ ^ 2 := by
  by_cases hv : A (A x - b) = 0
  · rw [apply_ss1Step_spd, hv]
    simp
  · have hquad :
        ‖A (ss1Step (fun y ↦ A y - b) x) - b‖ ^ 2 =
          quadModelObj (fun y ↦ A y - b) x (optStepBB1 (fun y ↦ A y - b) x) := by
      rw [apply_ss1Step_spd, quadModelObj_def, sub_apply_auxPoint_spd]
    have hv' : (fun y ↦ A y - b) (auxPoint (fun y ↦ A y - b) x) - (A x - b) ≠ 0 := by
      rwa [sub_apply_auxPoint_spd]
    rw [hquad, quadModelObj_optStepBB1 hv', sub_apply_auxPoint_spd]

private lemma mu_le_norm_add_one [Nontrivial H] {A : H →L[ℝ] H} {μ : ℝ}
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    μ ≤ ‖A‖ + 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  have h1 : μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := hμ v
  have h2 : ⟪v, A v⟫_ℝ ≤ ‖v‖ * ‖A v‖ := real_inner_le_norm v (A v)
  have h3 : ‖A v‖ ≤ (‖A‖ + 1) * ‖v‖ := by
    have := A.le_opNorm v
    nlinarith [norm_nonneg v]
  have h4 : μ * ‖v‖ ^ 2 ≤ (‖A‖ + 1) * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  exact (mul_le_mul_iff_of_pos_right hv_pos).mp h4

end SPDLinearBasic

section SPDLinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strict residual norm decrease Eq. (20) for a coercive SPD operator `A` whenever
`A x - b ≠ 0`. -/
theorem norm_apply_ss1Step_spd_lt {A : H →L[ℝ] H} (_hA : Optimization.IsSPD A) {μ : ℝ}
    (hμ_pos : 0 < μ) (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b : H) {x : H}
    (hx : A x - b ≠ 0) :
    ‖A (ss1Step (fun y ↦ A y - b) x) - b‖ < ‖A x - b‖ := by
  set r := A x - b
  have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hinner_pos : 0 < ⟪A r, r⟫_ℝ := by
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hμ_pos hr_pos) (hμ r)
  have hAr_ne : A r ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  have hsq : ‖A (ss1Step (fun y ↦ A y - b) x) - b‖ ^ 2 < ‖r‖ ^ 2 := by
    rw [norm_sq_apply_ss1Step_spd]
    have hdrop : 0 < ⟪A r, r⟫_ℝ ^ 2 / ‖A r‖ ^ 2 :=
      div_pos (sq_pos_of_ne_zero hinner_pos.ne') (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hAr_ne))
    linarith
  nlinarith [norm_nonneg (A (ss1Step (fun y ↦ A y - b) x) - b), norm_nonneg r]

/-- Kantorovich-type one-step squared-residual contraction on coercive SPD linear systems with
rate `q = 1 - (μ / (‖A‖ + 1)) ^ 2 ∈ [0, 1)`. -/
theorem norm_sq_apply_ss1Step_spd_le [Nontrivial H] {A : H →L[ℝ] H}
    (_hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x : H) :
    0 ≤ 1 - (μ / (‖A‖ + 1)) ^ 2 ∧
      1 - (μ / (‖A‖ + 1)) ^ 2 < 1 ∧
      ‖A (ss1Step (fun y ↦ A y - b) x) - b‖ ^ 2 ≤
        (1 - (μ / (‖A‖ + 1)) ^ 2) * ‖A x - b‖ ^ 2 := by
  have hden_pos : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
  have hratio_pos : 0 < μ / (‖A‖ + 1) := div_pos hμ_pos hden_pos
  have hratio_le : μ / (‖A‖ + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (mu_le_norm_add_one hμ)
  refine ⟨by nlinarith, by nlinarith [sq_pos_of_pos hratio_pos], ?_⟩
  set r := A x - b
  by_cases hr : r = 0
  · simp [r, hr]
  · have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
    have hinner : μ * ‖r‖ ^ 2 ≤ ⟪A r, r⟫_ℝ := by rw [real_inner_comm]; exact hμ r
    have hAr_pos : 0 < ‖A r‖ ^ 2 := by
      have hpos : 0 < ⟪A r, r⟫_ℝ := lt_of_lt_of_le (mul_pos hμ_pos hr_pos) hinner
      have hne : A r ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    have hAr_bound : ‖A r‖ ^ 2 ≤ (‖A‖ + 1) ^ 2 * ‖r‖ ^ 2 := by
      have h1 : ‖A r‖ ≤ (‖A‖ + 1) * ‖r‖ := by
        have := A.le_opNorm r
        nlinarith [norm_nonneg r]
      nlinarith [norm_nonneg (A r)]
    have hsq_inner : μ ^ 2 * ‖r‖ ^ 4 ≤ ⟪A r, r⟫_ℝ ^ 2 := by
      have hnonneg : 0 ≤ μ * ‖r‖ ^ 2 := mul_nonneg hμ_pos.le hr_pos.le
      nlinarith
    have hdrop : (μ / (‖A‖ + 1)) ^ 2 * ‖r‖ ^ 2 ≤ ⟪A r, r⟫_ℝ ^ 2 / ‖A r‖ ^ 2 := by
      rw [le_div_iff₀ hAr_pos]
      have hden2_pos : 0 < (‖A‖ + 1) ^ 2 := sq_pos_of_pos hden_pos
      calc
        (μ / (‖A‖ + 1)) ^ 2 * ‖r‖ ^ 2 * ‖A r‖ ^ 2
            ≤ (μ / (‖A‖ + 1)) ^ 2 * ‖r‖ ^ 2 * ((‖A‖ + 1) ^ 2 * ‖r‖ ^ 2) := by gcongr
        _ = μ ^ 2 * ‖r‖ ^ 4 := by field_simp [hden2_pos.ne']
        _ ≤ ⟪A r, r⟫_ℝ ^ 2 := hsq_inner
    rw [norm_sq_apply_ss1Step_spd]
    nlinarith

/-- Geometric residual norm decay along `ss1Iter` for a coercive SPD linear system. -/
theorem norm_apply_ss1Iter_spd_le [Nontrivial H] {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) (k : ℕ) :
    ‖A (ss1Iter (fun y ↦ A y - b) x₀ k) - b‖ ≤
      Real.sqrt (1 - (μ / (‖A‖ + 1)) ^ 2) ^ k * ‖A x₀ - b‖ := by
  set q := 1 - (μ / (‖A‖ + 1)) ^ 2
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hq_nonneg, _, hstep_sq⟩ :=
      norm_sq_apply_ss1Step_spd_le hA hμ_pos hμ b (ss1Iter (fun y ↦ A y - b) x₀ k)
    rw [ss1Iter_succ]
    set rk := ‖A (ss1Iter (fun y ↦ A y - b) x₀ k) - b‖
    set rk1 := ‖A (ss1Step (fun y ↦ A y - b) (ss1Iter (fun y ↦ A y - b) x₀ k)) - b‖
    have hrk : 0 ≤ rk := norm_nonneg _
    have hrk1 : 0 ≤ rk1 := norm_nonneg _
    have hstep : rk1 ≤ Real.sqrt q * rk := by
      have hsq : rk1 ^ 2 ≤ (Real.sqrt q * rk) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_nonneg]
        exact hstep_sq
      nlinarith [mul_nonneg (Real.sqrt_nonneg q) hrk]
    calc
      rk1 ≤ Real.sqrt q * rk := hstep
      _ ≤ Real.sqrt q * (Real.sqrt q ^ k * ‖A x₀ - b‖) := by gcongr
      _ = Real.sqrt q ^ (k + 1) * ‖A x₀ - b‖ := by rw [pow_succ']; ring

/-- Global convergence of the residual norm `‖A x_k - b‖ → 0` for `SS1` on coercive SPD linear
systems (`Theorem 1`). -/
theorem tendsto_norm_apply_ss1Iter_spd {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) :
    Tendsto (fun k ↦ ‖A (ss1Iter (fun y ↦ A y - b) x₀ k) - b‖) atTop (nhds 0) := by
  by_cases hnt : Nontrivial H
  · obtain ⟨_, hq_lt, _⟩ := norm_sq_apply_ss1Step_spd_le hA hμ_pos hμ b x₀
    set r := Real.sqrt (1 - (μ / (‖A‖ + 1)) ^ 2)
    have hr_lt : r < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hq_lt
    have hpow : Tendsto (fun k ↦ r ^ k * ‖A x₀ - b‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr_lt).mul_const
        ‖A x₀ - b‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ norm_nonneg _) (norm_apply_ss1Iter_spd_le hA hμ_pos hμ b x₀)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : ∀ k, ‖A (ss1Iter (fun y ↦ A y - b) x₀ k) - b‖ = 0 := fun k ↦ by
      rw [Subsingleton.elim (A (ss1Iter (fun y ↦ A y - b) x₀ k) - b) 0, norm_zero]
    simp [hzero]

/-- Global convergence `ss1Iter (fun y ↦ A y - b) x₀ k → xStar` to the solution of `A xStar = b`
(`Theorem 1`). -/
theorem tendsto_ss1Iter_spd {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) {b xStar : H} (hstar : A xStar = b) (x₀ : H) :
    Tendsto (ss1Iter (fun y ↦ A y - b) x₀) atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ x : H, ‖x - xStar‖ ≤ μ⁻¹ * ‖A x - b‖ := by
    intro x
    by_cases hx : x = xStar
    · subst hx; simp [hstar]
    · have hdiff_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hAx : A x - b = A (x - xStar) := by rw [map_sub, hstar]
      have h1 : μ * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, A (x - xStar)⟫_ℝ := hμ (x - xStar)
      have h2 : ⟪x - xStar, A (x - xStar)⟫_ℝ ≤ ‖x - xStar‖ * ‖A x - b‖ := by
        rw [← hAx]; exact real_inner_le_norm _ _
      have h3 : μ * ‖x - xStar‖ ≤ ‖A x - b‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hμ_pos]
      exact h3
  have hlim : Tendsto (fun k ↦ μ⁻¹ * ‖A (ss1Iter (fun y ↦ A y - b) x₀ k) - b‖) atTop (nhds 0) := by
    simpa using (tendsto_norm_apply_ss1Iter_spd hA hμ_pos hμ b x₀).const_mul μ⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ norm_nonneg _) (fun k ↦ hbound (ss1Iter (fun y ↦ A y - b) x₀ k))

/-- Finite-step termination of `Algorithm 1` (`ss1Run`) on coercive SPD linear
systems for any tolerance `eps > 0`. -/
theorem exists_norm_apply_ss1Run_spd_lt {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ N : ℕ, ‖A (ss1Run (fun y ↦ A y - b) eps N x₀) - b‖ < eps := by
  have hlim := tendsto_norm_apply_ss1Iter_spd hA hμ_pos hμ b x₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 eps heps)
  exact ⟨N, norm_apply_ss1Run_lt_of_exists (fun y ↦ A y - b) x₀ N ⟨N, le_rfl, hN N le_rfl⟩⟩

private lemma quadraticEnergy_ss1StepWith_bb2_sub {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x : H) :
    Optimization.quadraticEnergy A b x -
        Optimization.quadraticEnergy A b (ss1StepWith .bb2 (fun y ↦ A y - b) x) =
      (1 / 2 : ℝ) * ‖A x - b‖ ^ 4 / ⟪A x - b, A (A x - b)⟫_ℝ ∧
      ‖A x - b‖ ^ 2 / (2 * (‖A‖ + 1)) ≤
        Optimization.quadraticEnergy A b x -
          Optimization.quadraticEnergy A b (ss1StepWith .bb2 (fun y ↦ A y - b) x) := by
  set g := fun y ↦ A y - b
  set r := A x - b
  set α := optStepBB2 g x
  have hstep : ss1StepWith .bb2 g x = x - α • r := by
    rw [ss1StepWith_def, optStep_bb2, Optimization.steepestDescentStep_def]
  have hsymm : ∀ u v : H, ⟪u, A v⟫_ℝ = ⟪A u, v⟫_ℝ := fun u v ↦
    hA.inner_symm u v
  have hquad_diff :
      Optimization.quadraticEnergy A b x -
          Optimization.quadraticEnergy A b (ss1StepWith .bb2 g x) =
        α * ‖r‖ ^ 2 - (1 / 2 : ℝ) * α ^ 2 * ⟪r, A r⟫_ℝ := by
    rw [hstep, Optimization.quadraticEnergy_def, Optimization.quadraticEnergy_def,
      map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    have hrx : ⟪A x, r⟫_ℝ - ⟪b, r⟫_ℝ = ‖r‖ ^ 2 := by
      have hr_sub : ⟪A x - b, r⟫_ℝ = ‖r‖ ^ 2 := real_inner_self_eq_norm_sq r
      rw [inner_sub_left] at hr_sub
      exact hr_sub
    have hxr : ⟪x, A r⟫_ℝ = ⟪A x, r⟫_ℝ := hsymm x r
    have hrx' : ⟪r, A x⟫_ℝ = ⟪A x, r⟫_ℝ := real_inner_comm _ _
    have hrb : ⟪r, b⟫_ℝ = ⟪b, r⟫_ℝ := real_inner_comm _ _
    rw [hxr, hrx', hrb, ← hrx]
    ring
  have hid :
      Optimization.quadraticEnergy A b x -
          Optimization.quadraticEnergy A b (ss1StepWith .bb2 g x) =
        (1 / 2 : ℝ) * ‖r‖ ^ 4 / ⟪r, A r⟫_ℝ := by
    rw [hquad_diff]
    by_cases hr : r = 0
    · simp [α, g, r, hr]
    · have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
      have hden_pos : 0 < ⟪r, A r⟫_ℝ := lt_of_lt_of_le (mul_pos hμ_pos hr_pos) (hμ r)
      have hα : α = ‖r‖ ^ 2 / ⟪r, A r⟫_ℝ := optStepBB2_spd A b x
      rw [hα]
      field_simp [hden_pos.ne']
      ring
  refine ⟨hid, ?_⟩
  rw [hid]
  by_cases hr : r = 0
  · simp [hr]
  · have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
    have hden_pos : 0 < ⟪r, A r⟫_ℝ := lt_of_lt_of_le (mul_pos hμ_pos hr_pos) (hμ r)
    have hden_le : ⟪r, A r⟫_ℝ ≤ (‖A‖ + 1) * ‖r‖ ^ 2 := by
      have hcs : ⟪r, A r⟫_ℝ ≤ ‖r‖ * ‖A r‖ := real_inner_le_norm r (A r)
      have hop : ‖A r‖ ≤ (‖A‖ + 1) * ‖r‖ := by
        have := A.le_opNorm r
        nlinarith [norm_nonneg r]
      nlinarith [norm_nonneg r]
    have hden2_pos : 0 < 2 * (‖A‖ + 1) := by linarith [norm_nonneg A]
    rw [div_le_div_iff₀ hden2_pos hden_pos]
    calc
      ‖r‖ ^ 2 * ⟪r, A r⟫_ℝ
          ≤ ‖r‖ ^ 2 * ((‖A‖ + 1) * ‖r‖ ^ 2) := by gcongr
      _ = (1 / 2 : ℝ) * ‖r‖ ^ 4 * (2 * (‖A‖ + 1)) := by ring

private lemma tendsto_norm_apply_ss1IterWith_bb2_spd {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) :
    Tendsto (fun k ↦ ‖A (ss1IterWith .bb2 (fun y ↦ A y - b) x₀ k) - b‖) atTop (nhds 0) := by
  let xSeq : ℕ → H := ss1IterWith .bb2 (fun y ↦ A y - b) x₀
  let φ : ℕ → ℝ := fun k ↦ Optimization.quadraticEnergy A b (xSeq k)
  have hanti : Antitone φ := antitone_nat_of_succ_le fun k ↦ by
    have ⟨_, hdrop⟩ := quadraticEnergy_ss1StepWith_bb2_sub hA hμ_pos hμ b (xSeq k)
    have hnonneg : 0 ≤ ‖A (xSeq k) - b‖ ^ 2 / (2 * (‖A‖ + 1)) := by
      have hpos : 0 < 2 * (‖A‖ + 1) := by linarith [norm_nonneg A]
      exact div_nonneg (sq_nonneg _) hpos.le
    change φ (k + 1) ≤ φ k
    have hsucc : φ (k + 1) =
        Optimization.quadraticEnergy A b (ss1StepWith .bb2 (fun y ↦ A y - b) (xSeq k)) := rfl
    linarith [hdrop, hnonneg, hsucc]
  have hbdd : BddBelow (Set.range φ) := by
    refine ⟨-(‖b‖ ^ 2 / (2 * μ)), ?_⟩
    rintro _ ⟨k, rfl⟩
    set v := xSeq k
    have h1 : (1 / 2 : ℝ) * (μ * ‖v‖ ^ 2) ≤ (1 / 2 : ℝ) * ⟪v, A v⟫_ℝ := by
      linarith [hμ v]
    have h2 : ⟪v, b⟫_ℝ ≤ ‖v‖ * ‖b‖ := real_inner_le_norm v b
    have hsq : 0 ≤ (μ / 2) * (‖v‖ - ‖b‖ / μ) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hquad : -(‖b‖ ^ 2 / (2 * μ)) ≤ (1 / 2 : ℝ) * (μ * ‖v‖ ^ 2) - ‖v‖ * ‖b‖ := by
      have hexp :
          (μ / 2) * (‖v‖ - ‖b‖ / μ) ^ 2 =
            (1 / 2 : ℝ) * (μ * ‖v‖ ^ 2) - ‖v‖ * ‖b‖ + ‖b‖ ^ 2 / (2 * μ) := by
        field_simp [hμ_pos.ne']
        ring
      linarith [hsq, hexp]
    change -(‖b‖ ^ 2 / (2 * μ)) ≤ (1 / 2 : ℝ) * ⟪v, A v⟫_ℝ - ⟪v, b⟫_ℝ
    linarith [h1, h2, hquad]
  have hconv : Tendsto φ atTop (nhds (⨅ k, φ k)) := tendsto_atTop_ciInf hanti hbdd
  have hconv_succ : Tendsto (fun k ↦ φ (k + 1)) atTop (nhds (⨅ k, φ k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hconv
  have hdiff_lim : Tendsto (fun k ↦ φ k - φ (k + 1)) atTop (nhds 0) := by
    simpa using hconv.sub hconv_succ
  have hsq_lim : Tendsto (fun k ↦ ‖A (xSeq k) - b‖ ^ 2 / (2 * (‖A‖ + 1))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun k ↦ div_nonneg (sq_nonneg _) (by linarith [norm_nonneg A]))
      (fun k ↦ (quadraticEnergy_ss1StepWith_bb2_sub hA hμ_pos hμ b (xSeq k)).2)
  have hnorm_sq_lim : Tendsto (fun k ↦ ‖A (xSeq k) - b‖ ^ 2) atTop (nhds 0) := by
    have h2 : 0 < 2 * (‖A‖ + 1) := by linarith [norm_nonneg A]
    simpa [div_mul_cancel₀ _ h2.ne'] using hsq_lim.mul_const (2 * (‖A‖ + 1))
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (‖A (xSeq k) - b‖ ^ 2)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt_lim

/-- Global convergence of the residual norm `‖A x_k - b‖ → 0` for `SS1` on coercive SPD linear
systems (`Theorem 1`) under either Eq. (6) (`.bb1`) or Eq. (7)
(`.bb2`). -/
theorem tendsto_norm_apply_ss1IterWith_spd (choice : StepSizeChoice) {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) :
    Tendsto (fun k ↦ ‖A (ss1IterWith choice (fun y ↦ A y - b) x₀ k) - b‖) atTop (nhds 0) := by
  cases choice with
  | bb1 =>
    simpa only [ss1IterWith_bb1] using tendsto_norm_apply_ss1Iter_spd hA hμ_pos hμ b x₀
  | bb2 =>
    exact tendsto_norm_apply_ss1IterWith_bb2_spd hA hμ_pos hμ b x₀

/-- Global convergence `ss1IterWith choice (fun y ↦ A y - b) x₀ k → xStar` to the solution of
`A xStar = b` (`Theorem 1`) under either Eq. (6) (`.bb1`) or Eq. (7)
(`.bb2`). -/
theorem tendsto_ss1IterWith_spd (choice : StepSizeChoice) {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) {b xStar : H} (hstar : A xStar = b) (x₀ : H) :
    Tendsto (ss1IterWith choice (fun y ↦ A y - b) x₀) atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ x : H, ‖x - xStar‖ ≤ μ⁻¹ * ‖A x - b‖ := by
    intro x
    by_cases hx : x = xStar
    · subst hx; simp [hstar]
    · have hdiff_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hAx : A x - b = A (x - xStar) := by rw [map_sub, hstar]
      have h1 : μ * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, A (x - xStar)⟫_ℝ := hμ (x - xStar)
      have h2 : ⟪x - xStar, A (x - xStar)⟫_ℝ ≤ ‖x - xStar‖ * ‖A x - b‖ := by
        rw [← hAx]; exact real_inner_le_norm _ _
      have h3 : μ * ‖x - xStar‖ ≤ ‖A x - b‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hμ_pos]
      exact h3
  have hlim :
      Tendsto (fun k ↦ μ⁻¹ * ‖A (ss1IterWith choice (fun y ↦ A y - b) x₀ k) - b‖)
        atTop (nhds 0) := by
    simpa using (tendsto_norm_apply_ss1IterWith_spd choice hA hμ_pos hμ b x₀).const_mul μ⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ norm_nonneg _) (fun k ↦ hbound (ss1IterWith choice (fun y ↦ A y - b) x₀ k))

/-- Finite-step termination of `Algorithm 1` (`alg1Run`) on coercive SPD linear
systems for any tolerance `eps > 0` and either step-size choice (Eq. (6) or
Eq. (7)). -/
theorem exists_norm_apply_alg1Run_spd_lt (choice : StepSizeChoice) {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (b x₀ : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ N : ℕ, ‖A (alg1Run choice (fun y ↦ A y - b) eps N x₀) - b‖ < eps := by
  have hlim := tendsto_norm_apply_ss1IterWith_spd choice hA hμ_pos hμ b x₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 eps heps)
  exact ⟨N, norm_apply_alg1Run_lt_of_exists choice (fun y ↦ A y - b) x₀ N ⟨N, le_rfl, hN N le_rfl⟩⟩

end SPDLinearConvergence

section NonlinearStronglyMonotoneConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step-size bounds `μ / L² ≤ optStepBB1 g x ≤ 1 / μ` for a `μ`-strongly monotone and
`L`-Lipschitz operator `g` (`Theorem 1`). -/
theorem optStepBB1_bounds_of_strongMono_lipschitz {g : H → H} {μ L : ℝ}
    (hμ_pos : 0 < μ) (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖) {x : H} (hx : g x ≠ 0) :
    μ / L ^ 2 ≤ optStepBB1 g x ∧ optStepBB1 g x ≤ 1 / μ := by
  set v := g (auxPoint g x) - g x
  have hdiff : auxPoint g x - x = g x := by rw [auxPoint_def, add_sub_cancel_left]
  have hx_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hm : μ * ‖g x‖ ^ 2 ≤ ⟪v, g x⟫_ℝ := by simpa only [hdiff] using hmono (auxPoint g x) x
  have hinner_pos : 0 < ⟪v, g x⟫_ℝ := lt_of_lt_of_le (mul_pos hμ_pos hx_pos) hm
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ by rw [h0, inner_zero_left] at hinner_pos; exact lt_irrefl 0 hinner_pos
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  have hlv : ‖v‖ ≤ L * ‖g x‖ := by simpa only [hdiff] using hlip (auxPoint g x) x
  have hL_pos : 0 < L :=
    pos_of_mul_pos_left (lt_of_lt_of_le (norm_pos_iff.mpr hv_ne) hlv) (norm_nonneg (g x))
  have hv_sq_le : ‖v‖ ^ 2 ≤ L ^ 2 * ‖g x‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hcs : μ * ‖g x‖ ≤ ‖v‖ := by
    have h1 : μ * ‖g x‖ ^ 2 ≤ ‖v‖ * ‖g x‖ := hm.trans (real_inner_le_norm v (g x))
    nlinarith [norm_pos_iff.mpr hx]
  rw [optStepBB1_def]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hv_pos]
    calc
      μ * ‖v‖ ^ 2 ≤ μ * (L ^ 2 * ‖g x‖ ^ 2) := by gcongr
      _ = (μ * ‖g x‖ ^ 2) * L ^ 2 := by ring
      _ ≤ ⟪v, g x⟫_ℝ * L ^ 2 := by gcongr
  · rw [div_le_div_iff₀ hv_pos hμ_pos]
    calc
      ⟪v, g x⟫_ℝ * μ ≤ (‖v‖ * ‖g x‖) * μ := by gcongr; exact real_inner_le_norm v (g x)
      _ = ‖v‖ * (μ * ‖g x‖) := by ring
      _ ≤ ‖v‖ * ‖v‖ := by gcongr
      _ = 1 * ‖v‖ ^ 2 := by ring

/-- One-step squared-residual contraction `‖g (ss1Step g x)‖² ≤ (L² / μ² - 1) ‖g x‖²` for a
`μ`-strongly monotone and `L`-Lipschitz operator `g` (`Theorem 1`). -/
theorem norm_sq_apply_ss1Step_le_of_strongMono_lipschitz {g : H → H} {μ L : ℝ}
    (hμ_pos : 0 < μ) (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖) (x : H) :
    ‖g (ss1Step g x)‖ ^ 2 ≤ (L ^ 2 / μ ^ 2 - 1) * ‖g x‖ ^ 2 := by
  by_cases hx : g x = 0
  · simp [hx]
  · obtain ⟨hlo, hhi⟩ := optStepBB1_bounds_of_strongMono_lipschitz hμ_pos hmono hlip hx
    set α := optStepBB1 g x
    set x₁ := ss1Step g x
    have hx_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    have hL_ge : μ ≤ L := by
      have hm := hmono (auxPoint g x) x
      have hl := hlip (auxPoint g x) x
      have hdiff : auxPoint g x - x = g x := by rw [auxPoint_def, add_sub_cancel_left]
      rw [hdiff] at hm hl
      have hcs : ⟪g (auxPoint g x) - g x, g x⟫_ℝ ≤ ‖g (auxPoint g x) - g x‖ * ‖g x‖ :=
        real_inner_le_norm _ _
      nlinarith [norm_nonneg (g x)]
    have hL_pos : 0 < L := lt_of_lt_of_le hμ_pos hL_ge
    have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hμ_pos (sq_pos_of_pos hL_pos)) hlo
    have hsub : x - x₁ = α • g x := by
      dsimp [x₁]
      rw [ss1Step_def, Optimization.steepestDescentStep_def]
      abel
    have hsub' : x₁ - x = -(α • g x) := by rw [← neg_sub, hsub]
    have hm1 : μ * (α ^ 2 * ‖g x‖ ^ 2) ≤ α * ⟪g x - g x₁, g x⟫_ℝ := by
      have hm := hmono x x₁
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right] at hm
      exact hm
    have hinner1 : μ * α * ‖g x‖ ^ 2 ≤ ‖g x‖ ^ 2 - ⟪g x₁, g x⟫_ℝ := by
      have hcancel : μ * α * ‖g x‖ ^ 2 ≤ ⟪g x - g x₁, g x⟫_ℝ := by nlinarith
      rwa [inner_sub_left, real_inner_self_eq_norm_sq] at hcancel
    have hl1 : ‖g x₁ - g x‖ ^ 2 ≤ L ^ 2 * α ^ 2 * ‖g x‖ ^ 2 := by
      have hl := hlip x₁ x
      rw [hsub', norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos] at hl
      nlinarith [norm_nonneg (g x₁ - g x), norm_nonneg (g x)]
    have hexp :
        ‖g x₁‖ ^ 2 = ‖g x₁ - g x‖ ^ 2 + 2 * ⟪g x₁, g x⟫_ℝ - ‖g x‖ ^ 2 := by
      have hdecomp : g x₁ = (g x₁ - g x) + g x := by abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hquad_le : ‖g x₁‖ ^ 2 ≤ (1 - 2 * μ * α + L ^ 2 * α ^ 2) * ‖g x‖ ^ 2 := by nlinarith
    have hpoly :
        (1 - 2 * μ * α + L ^ 2 * α ^ 2) - (L ^ 2 / μ ^ 2 - 1) =
          (α - 1 / μ) * (L ^ 2 * (α + 1 / μ) - 2 * μ) := by
      field_simp [hμ_pos.ne']
      ring
    have hfac1 : α - 1 / μ ≤ 0 := sub_nonpos.mpr hhi
    have hfac2 : 0 ≤ L ^ 2 * (α + 1 / μ) - 2 * μ := by
      have hL2_ne : L ^ 2 ≠ 0 := (sq_pos_of_pos hL_pos).ne'
      have hstep :
          L ^ 2 * (μ / L ^ 2 + 1 / μ) - 2 * μ = (L ^ 2 - μ ^ 2) / μ := by
        calc
          L ^ 2 * (μ / L ^ 2 + 1 / μ) - 2 * μ
              = L ^ 2 * (μ / L ^ 2) + L ^ 2 / μ - 2 * μ := by ring
          _ = μ + L ^ 2 / μ - 2 * μ := by rw [mul_div_cancel₀ μ hL2_ne]
          _ = (L ^ 2 - μ ^ 2) / μ := by field_simp [hμ_pos.ne']; ring
      have hnonneg : 0 ≤ (L ^ 2 - μ ^ 2) / μ := div_nonneg (by nlinarith) hμ_pos.le
      nlinarith [sq_pos_of_pos hL_pos]
    have hcoeff : 1 - 2 * μ * α + L ^ 2 * α ^ 2 ≤ L ^ 2 / μ ^ 2 - 1 := by nlinarith
    nlinarith

/-- Global residual norm convergence `‖g x_k‖ → 0` for `SS1` on well-conditioned (`L² < 2 μ²`)
`μ`-strongly monotone `L`-Lipschitz operators (`Theorem 1`). -/
theorem tendsto_norm_apply_ss1Iter_of_strongMono_lipschitz {g : H → H} {μ L : ℝ}
    (hμ_pos : 0 < μ) (hwell : L ^ 2 < 2 * μ ^ 2)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖) (x₀ : H) :
    Tendsto (fun k ↦ ‖g (ss1Iter g x₀ k)‖) atTop (nhds 0) := by
  by_cases hnt : Nontrivial H
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    have hL_ge : μ ≤ L := by
      have hm := hmono v 0
      have hl := hlip v 0
      simp only [sub_zero] at hm hl
      have hcs : ⟪g v - g 0, v⟫_ℝ ≤ ‖g v - g 0‖ * ‖v‖ := real_inner_le_norm _ _
      nlinarith [norm_nonneg v]
    have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
    have hq_nonneg : 0 ≤ L ^ 2 / μ ^ 2 - 1 := by rw [sub_nonneg, one_le_div hμ2_pos]; nlinarith
    have hq_lt : L ^ 2 / μ ^ 2 - 1 < 1 := by rw [sub_lt_iff_lt_add, div_lt_iff₀ hμ2_pos]; linarith
    set r := Real.sqrt (L ^ 2 / μ ^ 2 - 1)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_lt : r < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hq_lt
    have hdecay : ∀ k : ℕ, ‖g (ss1Iter g x₀ k)‖ ≤ r ^ k * ‖g x₀‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep_sq :=
          norm_sq_apply_ss1Step_le_of_strongMono_lipschitz hμ_pos hmono hlip (ss1Iter g x₀ k)
        rw [ss1Iter_succ]
        set gk := ‖g (ss1Iter g x₀ k)‖
        set gk1 := ‖g (ss1Step g (ss1Iter g x₀ k))‖
        have hgk : 0 ≤ gk := norm_nonneg _
        have hgk1 : 0 ≤ gk1 := norm_nonneg _
        have hstep : gk1 ≤ r * gk := by
          have hsq : gk1 ^ 2 ≤ (r * gk) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hq_nonneg]
            exact hstep_sq
          nlinarith [mul_nonneg hr_nonneg hgk]
        calc
          gk1 ≤ r * gk := hstep
          _ ≤ r * (r ^ k * ‖g x₀‖) := by gcongr
          _ = r ^ (k + 1) * ‖g x₀‖ := by rw [pow_succ']; ring
    have hpow : Tendsto (fun k ↦ r ^ k * ‖g x₀‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul_const ‖g x₀‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ norm_nonneg _) hdecay
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : ∀ k, ‖g (ss1Iter g x₀ k)‖ = 0 := fun k ↦ by
      rw [Subsingleton.elim (g (ss1Iter g x₀ k)) 0, norm_zero]
    simp [hzero]

/-- Global iterate convergence `ss1Iter g x₀ k → xStar` for well-conditioned (`L² < 2 μ²`)
`μ`-strongly monotone `L`-Lipschitz operators (`Theorem 1`). -/
theorem tendsto_ss1Iter_of_strongMono_lipschitz {g : H → H} {μ L : ℝ}
    (hμ_pos : 0 < μ) (hwell : L ^ 2 < 2 * μ ^ 2)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖) {xStar : H} (hstar : g xStar = 0) (x₀ : H) :
    Tendsto (ss1Iter g x₀) atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ x : H, ‖x - xStar‖ ≤ μ⁻¹ * ‖g x‖ := by
    intro x
    by_cases hx : x = xStar
    · subst hx; simp [hstar]
    · have hdiff_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hm : μ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ := by
        simpa [hstar] using hmono x xStar
      have hcs : ⟪g x, x - xStar⟫_ℝ ≤ ‖g x‖ * ‖x - xStar‖ := real_inner_le_norm _ _
      have h3 : μ * ‖x - xStar‖ ≤ ‖g x‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hμ_pos]
      exact h3
  have hlim : Tendsto (fun k ↦ μ⁻¹ * ‖g (ss1Iter g x₀ k)‖) atTop (nhds 0) := by
    simpa using
      (tendsto_norm_apply_ss1Iter_of_strongMono_lipschitz hμ_pos hwell hmono hlip x₀).const_mul μ⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ norm_nonneg _) (fun k ↦ hbound (ss1Iter g x₀ k))

end NonlinearStronglyMonotoneConvergence

section IsotropicSPD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact one-step convergence of `SS1` (`Corollary 1`) on isotropic systems `g y = c • y - b`
(`c ≠ 0`) under either Eq. (6) (`.bb1`) or Eq. (7) (`.bb2`). -/
theorem ss1StepWith_eq_of_smul_sub (choice : StepSizeChoice) {g : H → H} {c : ℝ} (hc : c ≠ 0)
    {b xStar : H} (hg : ∀ y : H, g y = c • y - b) (hstar : c • xStar = b) (x : H) :
    ss1StepWith choice g x = xStar := by
  have hg_diff : ∀ y : H, g y = c • (y - xStar) := fun y ↦ by rw [hg y, ← hstar, smul_sub]
  by_cases hx : g x = 0
  · rw [ss1StepWith_eq_self_of_eq_zero choice hx]
    rw [hg_diff x, smul_eq_zero] at hx
    rcases hx with rfl | hsub
    · exact absurd rfl hc
    · exact sub_eq_zero.mp hsub
  · have hsmul : g (auxPoint g x) - g x = c • g x := by
      nth_rw 1 [hg (auxPoint g x)]
      nth_rw 1 [hg x]
      rw [auxPoint_def, smul_add]
      abel
    obtain ⟨hopt1, hopt2⟩ := optStepBB1_eq_optStepBB2_of_smul hc hx hsmul
    have hopt : optStep choice g x = c⁻¹ := by
      cases choice
      · exact hopt1
      · exact hopt2
    rw [ss1StepWith_def, Optimization.steepestDescentStep_def, hopt, hg_diff x, inv_smul_smul₀ hc]
    abel

/-- Exact one-step convergence of `SS1` (`Corollary 1`) on isotropic systems `g y = c • y - b`
(`c ≠ 0`). -/
theorem ss1Step_eq_of_smul_sub {g : H → H} {c : ℝ} (hc : c ≠ 0) {b xStar : H}
    (hg : ∀ y : H, g y = c • y - b) (hstar : c • xStar = b) (x : H) :
    ss1Step g x = xStar :=
  ss1StepWith_eq_of_smul_sub .bb1 hc hg hstar x

/-- Exact one-step convergence of `SS2` (`Corollary 1`) on isotropic systems `g y = c • y - b`
(`c ≠ 0`). -/
theorem ss2Step_eq_of_smul_sub {g : H → H} {c : ℝ} (hc : c ≠ 0) {b xStar : H}
    (hg : ∀ y : H, g y = c • y - b) (hstar : c • xStar = b) (x : H) :
    ss2Step g x = xStar := by
  have hy : ss1Step g x = xStar := ss1Step_eq_of_smul_sub hc hg hstar x
  have hgxStar : g xStar = 0 := by rw [hg xStar, hstar, sub_self]
  rw [ss2Step_def, hy, hgxStar, Optimization.steepestDescentStep_zero_dir]

/-- Exact one-step convergence of `SS3` (`Corollary 1`) on isotropic systems `g y = c • y - b`
(`c ≠ 0`). -/
theorem ss3Step_eq_of_smul_sub {g : H → H} {c : ℝ} (hc : c ≠ 0) {b xStar : H}
    (hg : ∀ y : H, g y = c • y - b) (hstar : c • xStar = b) (x : H) :
    ss3Step g x = xStar := by
  have hz : ss2Step g x = xStar := ss2Step_eq_of_smul_sub hc hg hstar x
  have hgxStar : g xStar = 0 := by rw [hg xStar, hstar, sub_self]
  rw [ss3Step_def, hz, hgxStar, Optimization.steepestDescentStep_zero_dir]

end IsotropicSPD

end Papers.arxiv_2604_21526
