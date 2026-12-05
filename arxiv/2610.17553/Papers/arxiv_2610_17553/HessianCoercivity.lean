module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.BlockNewton
public import Papers.arxiv_2610_17553.HessianContinuity
public import Papers.arxiv_2610_17553.HessianFactorization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hessian Positive Definiteness and Local BN Convergence (Section 3.4, Theorem 3.2)

Formalization of Section 3.4 (`arXiv:2610.17553v1`, lines 860–888) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* Exact cellwise quadratic integral identity (`intervalIntegral_affine_sq_eq`) and Simpson-type
  endpoint/slope lower bound (`affine_integral_sq_ge_slope_and_endpoints`).
* Piecewise affine representation of `w(x) - v(x)` on each mesh cell `(b_k^*, b_{k+1}^*)` and
  coercivity of the reaction Hessian block `H_Σ(θ^*)` (`quadForm_hessianSigmaBlock_ge`,
  `\label{l-b}` first inequality).
* Cumulative-slope representation of the diffusion Hessian block `H_Λ(θ^*)` and Young's
  inequality lower bound (`quadForm_hessianLambdaBlock_ge`, `\label{l-b}` second inequality).
* **Theorem 3.2**: at a stationary point `θ^* = (c^*, b^*)` with `c_i^* ≠ 0`
  and `g_i^*/c_i^* + r_0^* min(h_{i-1}^*, h_i^*)/24 > a^2(b_i^*)/(2μ_0)(1/h_{i-1}^* + 1/h_i^*)`
  for all `i = 1, ..., n`, the full Hessian `H^* = ∇²_θ F(θ^*)` is symmetric positive definite
  (`hessianFull_posDef_of_diag_dominance`) and the block Newton Gauss–Seidel method converges
  locally to `θ^*` in the `H^*`-energy norm (`bnGaussSeidel_local_convergence_of_diag_dominance`).

## Source correspondence

`main.tex` (Section 3.4, lines 860–888): `\label{thmDR}`,
`\label{l-b}`.

## Formalization Notes

In `main.tex` (line 884), the hypothesis is written with `\tilde{h}_i^*` where
Section 3.2 (lines 589–593) sets `\tilde{h}_1 = h_1`; positive definiteness of `hessianFull` at
`i = 1` requires `min(h_0^*, h_1^*)` (`README.md#formalization-notes`, formal counterexample
in `Papers/arxiv_2610_17553/HessianCounterexample.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitCoerc :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma memLp_reluBasisFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    MemLp (reluBasisFull b i) ⊤ μ₀ :=
  continuous_memLp_top (by
    rw [show reluBasisFull b i = fun x ↦ FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) from
      funext (reluBasisFull_apply b i)]; fun_prop)

private lemma memLp_heavisideInt {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    MemLp (heavisideInt b i) ⊤ μ₀ := by
  have heq : heavisideInt b i = heavisideFull b i.succ :=
    funext (heavisideInt_eq_heavisideFull_succ b i)
  rw [heq]
  exact memLp_heavisideFull b i.succ

private lemma integral_eq_sum_cells_full {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x =
      ∑ k : Fin (n + 1), ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), g x := by
  let k := mkKnotVec b
  have hprefix : ∀ r : Fin (n + 2),
      ∫ x in (k 0)..(k r), g x =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < r),
          ∫ x in (k m.castSucc)..(k m.succ), g x := by
    intro r; induction r using Fin.induction with
    | zero =>
      rw [intervalIntegral.integral_same]
      have hemp : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < 0) = ∅ := by ext m; simp
      rw [hemp, Finset.sum_empty]
    | succ m ih =>
      have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.succ) =
          insert m (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.castSucc)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
      have hk0 : k 0 = 0 := hb.isIntervalSubdivision.apply_zero
      have hkm1 : k m.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
         hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hkm2 : k m.succ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
         hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (a := k 0) (b := k m.castSucc) (c := k m.succ)
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hk0 ▸ le_rfl) (hk0 ▸ zero_le_one))
          (Set.mem_uIcc_of_le hkm1.1 hkm1.2)))
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hkm1.1 hkm1.2)
          (Set.mem_uIcc_of_le hkm2.1 hkm2.2)))
      rw [← hadj, ih, hfilt, Finset.sum_insert (by simp), add_comm]
  have hlast := hprefix (Fin.last (n + 1))
  dsimp only [k] at hlast
  rw [hb.isIntervalSubdivision.apply_zero, hb.isIntervalSubdivision.apply_last] at hlast
  rw [hlast]; congr 1; ext m; simp [Fin.castSucc_lt_last]

private lemma cell_Ioo_subset_Ioo {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (k : Fin (n + 1)) :
    Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) ⊆ Set.Ioo (0 : ℝ) 1 :=
  Set.Ioo_subset_Ioo
    (hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _))
    (hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _))

/-! ### 1. Cellwise Quadratic Integral and Piecewise-Linear Decomposition -/

private lemma intervalIntegral_affine_sq_eq (p q γ s : ℝ) :
    ∫ x in p..q, (γ + s * (x - p)) ^ 2 =
      (q - p) * γ ^ 2 + (q - p) ^ 2 * γ * s + (q - p) ^ 3 * s ^ 2 / 3 := by
  let F : ℝ → ℝ := fun x ↦
    γ ^ 2 * (x - p) + γ * s * (x - p) ^ 2 + s ^ 2 * (x - p) ^ 3 / 3
  have hderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt F ((γ + s * (x - p)) ^ 2) x := by
    intro x _
    have hx : HasDerivAt (fun t ↦ t - p) 1 x := (hasDerivAt_id x).sub_const p
    have h1 : HasDerivAt (fun t ↦ γ ^ 2 * (t - p)) (γ ^ 2 * 1) x := hx.const_mul (γ ^ 2)
    have h2 : HasDerivAt (fun t ↦ γ * s * (t - p) ^ 2)
        (γ * s * (2 * (x - p) ^ 1 * 1)) x := (hx.pow 2).const_mul (γ * s)
    have h3 : HasDerivAt (fun t ↦ s ^ 2 * (t - p) ^ 3 / 3)
        (s ^ 2 * (3 * (x - p) ^ 2 * 1) / 3) x := ((hx.pow 3).const_mul (s ^ 2)).div_const 3
    convert (h1.add h2).add h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) p q)]
  dsimp only [F]
  ring

private lemma affine_integral_sq_ge_slope_and_endpoints {p q : ℝ} (hpq : p ≤ q) (γ s : ℝ) :
    let h := q - p
    let δ := γ + s * h
    h ^ 3 * s ^ 2 / 24 + h * (γ ^ 2 + δ ^ 2) / 12 ≤ ∫ x in p..q, (γ + s * (x - p)) ^ 2 := by
  intro h δ
  rw [intervalIntegral_affine_sq_eq]
  have hh : 0 ≤ h := sub_nonneg.mpr hpq
  have h1 : 0 ≤ h * (γ + h * s / 2) ^ 2 := mul_nonneg hh (sq_nonneg _)
  have h2 : 0 ≤ h * (γ + δ) ^ 2 := mul_nonneg hh (sq_nonneg _)
  dsimp only [h, δ] at h1 h2 ⊢
  nlinarith

private def cumSlope {n : ℕ} (α : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ k.val), α m

private def cumJump {n : ℕ} (y : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), y j

private def cellLeftVal {n : ℕ} (b : Fin n → ℝ) (α : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ k.val),
    α m * (mkKnotVec b k.castSucc - mkKnotVec b m.castSucc)

private lemma cellLeftVal_succ_eq {n : ℕ} (b : Fin n → ℝ) (α : Fin (n + 1) → ℝ) (i : Fin n) :
    cellLeftVal b α i.succ =
      cellLeftVal b α i.castSucc + cumSlope α i.castSucc * cellStepFull b i.castSucc := by
  have hfilt : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.succ.val) =
      insert i.succ (Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.castSucc.val)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  rw [cellStepFull_def]; dsimp only [cellLeftVal, cumSlope]
  rw [hfilt, Finset.sum_insert (by simp)]
  have hself : α i.succ * (mkKnotVec b i.succ.castSucc - mkKnotVec b i.succ.castSucc) = 0 := by
    simp
  rw [hself, zero_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hk_eq : i.castSucc.succ = i.succ.castSucc := by ext; simp
  rw [hk_eq]
  ring

private lemma cumJump_succ_sub_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    cumJump y i.succ - cumJump y i.castSucc = y i := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.castSucc.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  dsimp only [cumJump]
  rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]

private lemma cell_diff_eq_affine {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (α : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ)) :
    (∑ m : Fin (n + 1), α m * reluBasisFull b m x) -
        (∑ j : Fin n, y j * heavisideInt b j x) =
      (cellLeftVal b α k - cumJump y k) +
        cumSlope α k * (x - mkKnotVec b k.castSucc) := by
  have hw : ∑ m : Fin (n + 1), α m * reluBasisFull b m x =
      cellLeftVal b α k + cumSlope α k * (x - mkKnotVec b k.castSucc) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (n + 1) ↦ m.val ≤ k.val)]
    have h1 : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ k.val),
        α m * reluBasisFull b m x =
        cellLeftVal b α k + cumSlope α k * (x - mkKnotVec b k.castSucc) := by
      dsimp only [cellLeftVal, cumSlope]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m.castSucc ≤ k.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
        exact (Finset.mem_filter.mp hm).2
      have hbm : mkKnotVec b m.castSucc ≤ mkKnotVec b k.castSucc :=
        hb.isIntervalSubdivision.monotone hle
      rw [reluBasisFull_apply, FreeKnotSpline.relu_def,
        max_eq_right (sub_nonneg.mpr (hbm.trans hx.1.le))]
      ring
    have h2 : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ ¬ m.val ≤ k.val),
        α m * reluBasisFull b m x = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hle : k.succ ≤ m.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          have := (Finset.mem_filter.mp hm).2; omega
        have hbm : mkKnotVec b k.succ ≤ mkKnotVec b m.castSucc :=
          hb.isIntervalSubdivision.monotone hle
        rw [reluBasisFull_apply, FreeKnotSpline.relu_def,
          max_eq_left (sub_nonpos.mpr (hx.2.le.trans hbm)), mul_zero]
    rw [h1, h2, add_zero]
  have hv : ∑ j : Fin n, y j * heavisideInt b j x = cumJump y k := by
    dsimp only [cumJump]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k.val)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
        y j * heavisideInt b j x =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), y j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt : j.castSucc.succ ≤ k.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
          have := (Finset.mem_filter.mp hj).2; omega
        have hbj : b j ≤ mkKnotVec b k.castSucc := by
          simpa [mkKnotVec_interior] using hb.isIntervalSubdivision.monotone hlt
        rw [heavisideInt_apply, heaviside_of_pos (sub_pos.mpr (hbj.trans_lt hx.1)), mul_one]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k.val),
        y j * heavisideInt b j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hle : k.succ ≤ j.castSucc.succ := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
          have := (Finset.mem_filter.mp hj).2; omega
        have hbj : mkKnotVec b k.succ ≤ b j := by
          simpa [mkKnotVec_interior] using hb.isIntervalSubdivision.monotone hle
        rw [heavisideInt_apply, heaviside_of_neg (sub_neg.mpr (hx.2.trans_le hbj)), mul_zero]
    rw [h1, h2, add_zero]
  rw [hw, hv]
  ring

/-! ### 2. Reaction and Diffusion Hessian Coercivity Bounds -/

private lemma quadForm_hessianSigmaBlock_ge {n : ℕ} (r : ℝ → ℝ)
    (hr : MemLp r ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hr_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), r₀ ≤ r x)
    {b : Fin n → ℝ} (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (α : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    (r₀ / 24) * ∑ k : Fin (n + 1), (cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2 +
      (r₀ / 24) * ∑ i : Fin n,
        min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2 ≤
      (Sum.elim α y) ⬝ᵥ (hessianSigmaBlock r b) *ᵥ (Sum.elim α y) := by
  let w : ℝ → ℝ := fun x ↦ ∑ m : Fin (n + 1), α m * reluBasisFull b m x
  let v : ℝ → ℝ := fun x ↦ ∑ j : Fin n, y j * heavisideInt b j x
  have hw_mem : MemLp w ⊤ μ₀ := by
    have : w = ∑ m : Fin (n + 1), α m • reluBasisFull b m := by ext x; simp [w, smul_eq_mul]
    rw [this]
    exact Finset.sum_induction _ (fun g ↦ MemLp g ⊤ μ₀) (fun _ _ h1 h2 ↦ h1.add h2)
      (memLp_const 0) fun m _ ↦ (memLp_reluBasisFull b m).const_mul (α m)
  have hv_mem : MemLp v ⊤ μ₀ := by
    have : v = ∑ j : Fin n, y j • heavisideInt b j := by ext x; simp [v, smul_eq_mul]
    rw [this]
    exact Finset.sum_induction _ (fun g ↦ MemLp g ⊤ μ₀) (fun _ _ h1 h2 ↦ h1.add h2)
      (memLp_const 0) fun j _ ↦ (memLp_heavisideInt b j).const_mul (y j)
  have hquad_eq : (Sum.elim α y) ⬝ᵥ (hessianSigmaBlock r b) *ᵥ (Sum.elim α y) =
      ∫ x in (0 : ℝ)..1, r x * (w x - v x) ^ 2 := by
    have h_ww : ∀ m l : Fin (n + 1), Integrable
        (fun x ↦ α m * α l * (r x * reluBasisFull b m x * reluBasisFull b l x)) μ₀ :=
      fun m l ↦ ((memLp_top_mul (memLp_top_mul hr (memLp_reluBasisFull b m))
        (memLp_reluBasisFull b l)).const_mul (α m * α l)).integrable le_top
    have h_wv : ∀ (m : Fin (n + 1)) (j : Fin n), Integrable
        (fun x ↦ -(α m * y j * (r x * reluBasisFull b m x * heavisideInt b j x))) μ₀ :=
      fun m j ↦ ((memLp_top_mul (memLp_top_mul hr (memLp_reluBasisFull b m))
        (memLp_heavisideInt b j)).const_mul (α m * y j)).neg.integrable le_top
    have h_vv : ∀ i j : Fin n, Integrable
        (fun x ↦ y i * y j * (r x * heavisideInt b i x * heavisideInt b j x)) μ₀ :=
      fun i j ↦ ((memLp_top_mul (memLp_top_mul hr (memLp_heavisideInt b i))
        (memLp_heavisideInt b j)).const_mul (y i * y j)).integrable le_top
    have h1 : α ⬝ᵥ (massMatFull r b *ᵥ α) = ∫ x in (0 : ℝ)..1, r x * (w x) ^ 2 := by
      have hs : α ⬝ᵥ (massMatFull r b *ᵥ α) = ∑ m : Fin (n + 1), ∑ l : Fin (n + 1),
          ∫ x in (0 : ℝ)..1, α m * α l * (r x * reluBasisFull b m x * reluBasisFull b l x) := by
        simp only [dotProduct, Matrix.mulVec, massMatFull_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hs]
      simp_rw [iInt_eq, ← integral_finsetSum _ fun l _ ↦ h_ww _ l]
      rw [← integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun l _ ↦ h_ww m l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [w]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : α ⬝ᵥ ((-crossMassInt r b) *ᵥ y) = ∫ x in (0 : ℝ)..1, -(r x * w x * v x) := by
      have hs : α ⬝ᵥ ((-crossMassInt r b) *ᵥ y) = ∑ m : Fin (n + 1), ∑ j : Fin n,
          ∫ x in (0 : ℝ)..1,
            -(α m * y j * (r x * reluBasisFull b m x * heavisideInt b j x)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, crossMassInt_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        ring
      rw [hs]
      simp_rw [iInt_eq, ← integral_finsetSum _ fun j _ ↦ h_wv _ j]
      rw [← integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦ h_wv m j]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [w, v]
      rw [mul_comm (r x), ← neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have h3 : y ⬝ᵥ ((-(crossMassInt r b)ᵀ) *ᵥ α) = ∫ x in (0 : ℝ)..1, -(r x * w x * v x) := by
      rw [← h2]
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : y ⬝ᵥ (stiffMatInt r b *ᵥ y) = ∫ x in (0 : ℝ)..1, r x * (v x) ^ 2 := by
      have hs : y ⬝ᵥ (stiffMatInt r b *ᵥ y) = ∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (0 : ℝ)..1, y i * y j * (r x * heavisideInt b i x * heavisideInt b j x) := by
        simp only [dotProduct, Matrix.mulVec, stiffMatInt_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hs]
      simp_rw [iInt_eq, ← integral_finsetSum _ fun j _ ↦ h_vv _ j]
      rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_vv i j]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [v]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hblock : (Sum.elim α y) ⬝ᵥ (hessianSigmaBlock r b) *ᵥ (Sum.elim α y) =
        α ⬝ᵥ (massMatFull r b *ᵥ α) + α ⬝ᵥ ((-crossMassInt r b) *ᵥ y) +
          y ⬝ᵥ ((-(crossMassInt r b)ᵀ) *ᵥ α) + y ⬝ᵥ (stiffMatInt r b *ᵥ y) := by
      rw [hessianSigmaBlock_def, Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hblock, h1, h2, h3, h4]
    have i1 : Integrable (fun x ↦ r x * (w x) ^ 2) μ₀ :=
      (memLp_top_mul hr (memLp_top_pow hw_mem 2)).integrable le_top
    have i2 : Integrable (fun x ↦ -(r x * w x * v x)) μ₀ :=
      ((memLp_top_mul hr hw_mem).mul hv_mem).neg.integrable le_top
    have i4 : Integrable (fun x ↦ r x * (v x) ^ 2) μ₀ :=
      (memLp_top_mul hr (memLp_top_pow hv_mem 2)).integrable le_top
    have i12 : Integrable (fun x ↦ r x * (w x) ^ 2 + -(r x * w x * v x)) μ₀ := i1.add i2
    have i122 : Integrable (fun x ↦ r x * (w x) ^ 2 + -(r x * w x * v x) + -(r x * w x * v x)) μ₀ :=
      i12.add i2
    rw [iInt_eq, iInt_eq, iInt_eq, iInt_eq, ← integral_add i1 i2,
      ← integral_add i12 i2, ← integral_add i122 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hquad_eq]
  let γ : Fin (n + 1) → ℝ := fun k ↦ cellLeftVal b α k - cumJump y k
  let δ : Fin (n + 1) → ℝ := fun k ↦ γ k + cumSlope α k * cellStepFull b k
  have hcell_ge : ∀ k : Fin (n + 1),
      r₀ * ((cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2 / 24 +
        cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12) ≤
      ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), r x * (w x - v x) ^ 2 := by
    intro k
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo := cell_Ioo_subset_Ioo hb k
    have haff_eq : ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ),
          r₀ * (γ k + cumSlope α k * (x - mkKnotVec b k.castSucc)) ^ 2 =
        r₀ * ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ),
          (γ k + cumSlope α k * (x - mkKnotVec b k.castSucc)) ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    have haff_le := mul_le_mul_of_nonneg_left
      (affine_integral_sq_ge_slope_and_endpoints hlt.le (γ k) (cumSlope α k)) hr₀
    rw [← haff_eq] at haff_le
    refine haff_le.trans ?_
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hcont_aff : Continuous (fun x ↦
        r₀ * (γ k + cumSlope α k * (x - mkKnotVec b k.castSucc)) ^ 2) := by fun_prop
    refine integral_mono_ae
      (((continuous_memLp_top hcont_aff).integrable le_top).mono_measure
        (Measure.restrict_mono hsub_Ioo le_rfl))
      (((memLp_top_mul hr (memLp_top_pow (hw_mem.sub hv_mem) 2)).integrable le_top).mono_measure
        (Measure.restrict_mono hsub_Ioo le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr_lb,
      ae_restrict_mem measurableSet_Ioo] with x hrx hxIoo
    have hdiff_x : w x - v x = γ k + cumSlope α k * (x - mkKnotVec b k.castSucc) :=
      cell_diff_eq_affine hb α y k hxIoo
    rw [hdiff_x]
    exact mul_le_mul_of_nonneg_right hrx (sq_nonneg _)
  have hsum_cells : r₀ * ∑ k : Fin (n + 1),
        ((cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2 / 24 +
          cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12) ≤
      ∫ x in (0 : ℝ)..1, r x * (w x - v x) ^ 2 := by
    have hii : IntervalIntegrable (fun x ↦ r x * (w x - v x) ^ 2) volume 0 1 :=
      ii_val_mul hr (memLp_top_pow (hw_mem.sub hv_mem) 2)
    rw [integral_eq_sum_cells_full hb hii, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hcell_ge k
  have hbdry_ge : ∑ i : Fin n,
        min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2 / 24 ≤
      ∑ k : Fin (n + 1), cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12 := by
    have h1 : ∑ i : Fin n, cellStepFull b i.castSucc * (δ i.castSucc) ^ 2 ≤
        ∑ k : Fin (n + 1), cellStepFull b k * (δ k) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (mul_nonneg
        (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
        (sq_nonneg _))
    have h2 : ∑ i : Fin n, cellStepFull b i.succ * (γ i.succ) ^ 2 ≤
        ∑ k : Fin (n + 1), cellStepFull b k * (γ k) ^ 2 := by
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (mul_nonneg
        (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
        (sq_nonneg _))
    have h3 : ∑ i : Fin n, min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2 ≤
        2 * ∑ i : Fin n,
          (cellStepFull b i.castSucc * (δ i.castSucc) ^ 2 +
            cellStepFull b i.succ * (γ i.succ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmin_nn : 0 ≤ min (cellStepFull b i.castSucc) (cellStepFull b i.succ) :=
        le_min (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
          (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
      have hy_diff : δ i.castSucc - γ i.succ = y i := by
        dsimp only [δ, γ]
        rw [cellLeftVal_succ_eq]
        have := cumJump_succ_sub_castSucc y i
        linarith
      have hsq2 : (y i) ^ 2 ≤ 2 * ((δ i.castSucc) ^ 2 + (γ i.succ) ^ 2) := by
        rw [← hy_diff]; nlinarith [sq_nonneg (δ i.castSucc + γ i.succ)]
      calc min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2
          ≤ min (cellStepFull b i.castSucc) (cellStepFull b i.succ) *
              (2 * ((δ i.castSucc) ^ 2 + (γ i.succ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq2 hmin_nn
        _ = 2 * (min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (δ i.castSucc) ^ 2 +
              min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (γ i.succ) ^ 2) := by ring
        _ ≤ 2 * (cellStepFull b i.castSucc * (δ i.castSucc) ^ 2 +
              cellStepFull b i.succ * (γ i.succ) ^ 2) := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
    have hsplit : ∑ k : Fin (n + 1), cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12 =
        ((∑ k : Fin (n + 1), cellStepFull b k * (γ k) ^ 2) +
          (∑ k : Fin (n + 1), cellStepFull b k * (δ k) ^ 2)) / 12 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, ← Finset.sum_div]
    have hsum_comb : ∑ i : Fin n,
        (cellStepFull b i.castSucc * (δ i.castSucc) ^ 2 +
          cellStepFull b i.succ * (γ i.succ) ^ 2) =
        (∑ i : Fin n, cellStepFull b i.castSucc * (δ i.castSucc) ^ 2) +
          (∑ i : Fin n, cellStepFull b i.succ * (γ i.succ) ^ 2) := Finset.sum_add_distrib
    linarith
  have hsum_split : ∑ k : Fin (n + 1),
        ((cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2 / 24 +
          cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12) =
      (∑ k : Fin (n + 1), (cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2) / 24 +
        ∑ k : Fin (n + 1), cellStepFull b k * ((γ k) ^ 2 + (δ k) ^ 2) / 12 := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum_split] at hsum_cells
  have hfinal_alg :
      (r₀ / 24) * ∑ k : Fin (n + 1), (cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2 +
        (r₀ / 24) * ∑ i : Fin n,
          min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2 =
      r₀ * ((∑ k : Fin (n + 1), (cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2) / 24 +
        ∑ i : Fin n,
          min (cellStepFull b i.castSucc) (cellStepFull b i.succ) * (y i) ^ 2 / 24) := by
    rw [← Finset.sum_div]; ring
  rw [hfinal_alg]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_right hbdry_ge
      ((∑ k : Fin (n + 1), (cellStepFull b k) ^ 3 * (cumSlope α k) ^ 2) / 24))
    hr₀).trans hsum_cells

private lemma quadForm_hessianLambdaBlock_eq {n : ℕ} (a : ℝ → ℝ)
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {b : Fin n → ℝ} (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (α : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    (Sum.elim α y) ⬝ᵥ (hessianLambdaBlock a b) *ᵥ (Sum.elim α y) =
      (∑ k : Fin (n + 1), stiffCellIntegral a b k * (cumSlope α k) ^ 2) -
        ∑ i : Fin n, a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i := by
  let s : ℝ → ℝ := fun x ↦ ∑ m : Fin (n + 1), α m * heavisideFull b m x
  have hs_mem : MemLp s ⊤ μ₀ := by
    have : s = ∑ m : Fin (n + 1), α m • heavisideFull b m := by ext x; simp [s, smul_eq_mul]
    rw [this]
    exact Finset.sum_induction _ (fun g ↦ MemLp g ⊤ μ₀) (fun _ _ h1 h2 ↦ h1.add h2)
      (memLp_const 0) fun m _ ↦ (memLp_heavisideFull b m).const_mul (α m)
  have h1 : α ⬝ᵥ (stiffMatFull a b *ᵥ α) =
      ∑ k : Fin (n + 1), stiffCellIntegral a b k * (cumSlope α k) ^ 2 := by
    have h_aa : ∀ m l : Fin (n + 1), Integrable
        (fun x ↦ α m * α l * (a x * heavisideFull b m x * heavisideFull b l x)) μ₀ :=
      fun m l ↦ ((memLp_top_mul (memLp_top_mul ha (memLp_heavisideFull b m))
        (memLp_heavisideFull b l)).const_mul (α m * α l)).integrable le_top
    have hint_eq : α ⬝ᵥ (stiffMatFull a b *ᵥ α) = ∫ x in (0 : ℝ)..1, a x * (s x) ^ 2 := by
      have hs : α ⬝ᵥ (stiffMatFull a b *ᵥ α) = ∑ m : Fin (n + 1), ∑ l : Fin (n + 1),
          ∫ x in (0 : ℝ)..1, α m * α l * (a x * heavisideFull b m x * heavisideFull b l x) := by
        simp only [dotProduct, Matrix.mulVec, stiffMatFull_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hs]
      simp_rw [iInt_eq, ← integral_finsetSum _ fun l _ ↦ h_aa _ l]
      rw [← integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun l _ ↦ h_aa m l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [s]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hint_eq, integral_eq_sum_cells_full hb (ii_val_mul ha (memLp_top_pow hs_mem 2))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo := cell_Ioo_subset_Ioo hb k
    have hcst : stiffCellIntegral a b k * (cumSlope α k) ^ 2 =
        ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), a x * (cumSlope α k) ^ 2 := by
      rw [intervalIntegral.integral_mul_const, stiffCellIntegral_def]
    rw [hcst, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxIoo
    have hsx : s x = cumSlope α k := by
      dsimp only [s, cumSlope]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin (n + 1) ↦ m.val ≤ k.val)]
      have ha1 : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ k.val),
          α m * heavisideFull b m x =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ k.val), α m :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hle : m.castSucc ≤ k.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
            exact (Finset.mem_filter.mp hm).2
          have hbm : mkKnotVec b m.castSucc ≤ mkKnotVec b k.castSucc :=
            hb.isIntervalSubdivision.monotone hle
          rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr (hbm.trans_lt hxIoo.1)), mul_one]
      have ha2 : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ ¬ m.val ≤ k.val),
          α m * heavisideFull b m x = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hle : k.succ ≤ m.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
            have := (Finset.mem_filter.mp hm).2; omega
          have hbm : mkKnotVec b k.succ ≤ mkKnotVec b m.castSucc :=
            hb.isIntervalSubdivision.monotone hle
          rw [heavisideFull_apply, heaviside_of_neg (sub_neg.mpr (hxIoo.2.trans_le hbm)), mul_zero]
      rw [ha1, ha2, add_zero]
    rw [hsx]
  have h2 : α ⬝ᵥ ((-crossJumpMat a b) *ᵥ y) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, crossJumpMat_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit_m : ∑ m : Fin (n + 1), α m * (-(a (b i) * heavisideFull b m (b i)) * y i) =
        -(a (b i) * y i * ∑ m : Fin (n + 1), α m * heavisideFull b m (b i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit_m]
    have hsum_bi : 2 * ∑ m : Fin (n + 1), α m * heavisideFull b m (b i) =
        cumSlope α i.castSucc + cumSlope α i.succ := by
      have hfilt : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.succ.val) =
          insert i.succ (Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.castSucc.val)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin (n + 1) ↦ m.val ≤ i.succ.val)]
      have hpos : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.succ.val),
          α m * heavisideFull b m (b i) =
          cumSlope α i.castSucc + (1 / 2 : ℝ) * α i.succ := by
        rw [hfilt, Finset.sum_insert (by simp)]
        have h_at : α i.succ * heavisideFull b i.succ (b i) = (1 / 2 : ℝ) * α i.succ := by
          have hsucc_eq : i.succ.castSucc = i.castSucc.succ := by ext; simp
          rw [heavisideFull_apply, hsucc_eq, mkKnotVec_interior, sub_self, heaviside_zero]; ring
        have h_lt : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ i.castSucc.val),
            α m * heavisideFull b m (b i) = cumSlope α i.castSucc :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hlt : m.castSucc < i.succ.castSucc := by
              rw [Fin.lt_def]
              exact Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2
            have hsucc_eq : i.succ.castSucc = i.castSucc.succ := by ext; simp
            have hbm : mkKnotVec b m.castSucc < b i := by
              simpa [hsucc_eq, mkKnotVec_interior] using hb.strictMono hlt
            rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr hbm), mul_one]
        rw [h_at, h_lt]; ring
      have hneg : ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ ¬ m.val ≤ i.succ.val),
          α m * heavisideFull b m (b i) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hlt : i.succ.castSucc < m.castSucc := by
            rw [Fin.lt_def]
            have hm' := (Finset.mem_filter.mp hm).2
            change ¬ m.val ≤ i.val + 1 at hm'
            change i.val + 1 < m.val
            omega
          have hsucc_eq : i.succ.castSucc = i.castSucc.succ := by ext; simp
          have hbm : b i < mkKnotVec b m.castSucc := by
            simpa [hsucc_eq, mkKnotVec_interior] using hb.strictMono hlt
          rw [heavisideFull_apply, heaviside_of_neg (sub_neg.mpr hbm), mul_zero]
      have hcum_succ : cumSlope α i.succ = cumSlope α i.castSucc + α i.succ := by
        dsimp only [cumSlope]; rw [hfilt, Finset.sum_insert (by simp), add_comm]
      rw [hpos, hneg, add_zero, hcum_succ]; ring
    calc -(a (b i) * y i * ∑ m : Fin (n + 1), α m * heavisideFull b m (b i))
        = -(1 / 2 : ℝ) * (a (b i) * y i *
            (2 * ∑ m : Fin (n + 1), α m * heavisideFull b m (b i))) := by ring
      _ = -(1 / 2 : ℝ) * (a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i) := by
          rw [hsum_bi]; ring
  have h3 : y ⬝ᵥ ((-(crossJumpMat a b)ᵀ) *ᵥ α) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i := by
    rw [← h2]
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hblock : (Sum.elim α y) ⬝ᵥ (hessianLambdaBlock a b) *ᵥ (Sum.elim α y) =
      α ⬝ᵥ (stiffMatFull a b *ᵥ α) + α ⬝ᵥ ((-crossJumpMat a b) *ᵥ y) +
        y ⬝ᵥ ((-(crossJumpMat a b)ᵀ) *ᵥ α) := by
    rw [hessianLambdaBlock_def, Matrix.fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Matrix.zero_mulVec, add_zero, mul_add, Finset.sum_add_distrib]
  rw [hblock, h1, h2, h3]
  ring

private lemma quadForm_hessianLambdaBlock_ge {n : ℕ} (a : ℝ → ℝ)
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (ha_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x)
    {b : Fin n → ℝ} (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (α : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    μ₀ * (1 - τ) * ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2 -
      ∑ i : Fin n,
        a (b i) ^ 2 / (2 * τ * μ₀) *
          (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 ≤
      (Sum.elim α y) ⬝ᵥ (hessianLambdaBlock a b) *ᵥ (Sum.elim α y) := by
  rw [quadForm_hessianLambdaBlock_eq a ha hb α y]
  have hstiff_ge : μ₀ * ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2 ≤
      ∑ k : Fin (n + 1), stiffCellIntegral a b k * (cumSlope α k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo := cell_Ioo_subset_Ioo hb k
    have hw_ge : μ₀ * cellStepFull b k ≤ stiffCellIntegral a b k := by
      have hcst : μ₀ * cellStepFull b k =
          ∫ _ in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), μ₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, cellStepFull_def]; ring
      rw [hcst, stiffCellIntegral_def, intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae (integrableOn_const (by simp))
        ((ha.integrable le_top).mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub_Ioo ha_lb)
    calc μ₀ * (cellStepFull b k * (cumSlope α k) ^ 2)
        = (μ₀ * cellStepFull b k) * (cumSlope α k) ^ 2 := by ring
      _ ≤ stiffCellIntegral a b k * (cumSlope α k) ^ 2 :=
          mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
  have hyoung_i : ∀ i : Fin n,
      a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i ≤
        (τ * μ₀ / 2) *
          (cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 +
            cellStepFull b i.succ * (cumSlope α i.succ) ^ 2) +
        a (b i) ^ 2 / (2 * τ * μ₀) *
          (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by
    intro i
    have hL : 0 < cellStepFull b i.castSucc :=
      sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ))
    have hR : 0 < cellStepFull b i.succ :=
      sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ))
    have h1 : 0 ≤ (Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) * cumSlope α i.castSucc -
        a (b i) * y i / Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Real.sqrt (τ * μ₀ * cellStepFull b i.succ) * cumSlope α i.succ -
        a (b i) * y i / Real.sqrt (τ * μ₀ * cellStepFull b i.succ)) ^ 2 := sq_nonneg _
    have hsqL : Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) ^ 2 =
        τ * μ₀ * cellStepFull b i.castSucc := Real.sq_sqrt (by positivity)
    have hsqR : Real.sqrt (τ * μ₀ * cellStepFull b i.succ) ^ 2 =
        τ * μ₀ * cellStepFull b i.succ := Real.sq_sqrt (by positivity)
    have hneL : Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hneR : Real.sqrt (τ * μ₀ * cellStepFull b i.succ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hpL : τ * μ₀ * cellStepFull b i.castSucc ≠ 0 := by positivity
    have hpR : τ * μ₀ * cellStepFull b i.succ ≠ 0 := by positivity
    have hb1 : a (b i) * cumSlope α i.castSucc * y i ≤
        (τ * μ₀ / 2) * cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 +
          a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.castSucc) * (y i) ^ 2 := by
      have hexp : 0 ≤ τ * μ₀ * cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 -
          2 * (a (b i) * cumSlope α i.castSucc * y i) +
          (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.castSucc) := by
        calc 0 ≤ (Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) * cumSlope α i.castSucc -
              a (b i) * y i / Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc)) ^ 2 := h1
          _ = Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) ^ 2 * (cumSlope α i.castSucc) ^ 2 -
              2 * (a (b i) * cumSlope α i.castSucc * y i) +
              (a (b i) * y i) ^ 2 / Real.sqrt (τ * μ₀ * cellStepFull b i.castSucc) ^ 2 := by
            field_simp [hneL]; ring
          _ = τ * μ₀ * cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 -
              2 * (a (b i) * cumSlope α i.castSucc * y i) +
              (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.castSucc) := by
            rw [hsqL]
      have hdiv : (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.castSucc) =
          2 * (a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.castSucc) * (y i) ^ 2) := by
        field_simp [hpL]
      linarith
    have hb2 : a (b i) * cumSlope α i.succ * y i ≤
        (τ * μ₀ / 2) * cellStepFull b i.succ * (cumSlope α i.succ) ^ 2 +
          a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.succ) * (y i) ^ 2 := by
      have hexp : 0 ≤ τ * μ₀ * cellStepFull b i.succ * (cumSlope α i.succ) ^ 2 -
          2 * (a (b i) * cumSlope α i.succ * y i) +
          (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.succ) := by
        calc 0 ≤ (Real.sqrt (τ * μ₀ * cellStepFull b i.succ) * cumSlope α i.succ -
              a (b i) * y i / Real.sqrt (τ * μ₀ * cellStepFull b i.succ)) ^ 2 := h2
          _ = Real.sqrt (τ * μ₀ * cellStepFull b i.succ) ^ 2 * (cumSlope α i.succ) ^ 2 -
              2 * (a (b i) * cumSlope α i.succ * y i) +
              (a (b i) * y i) ^ 2 / Real.sqrt (τ * μ₀ * cellStepFull b i.succ) ^ 2 := by
            field_simp [hneR]; ring
          _ = τ * μ₀ * cellStepFull b i.succ * (cumSlope α i.succ) ^ 2 -
              2 * (a (b i) * cumSlope α i.succ * y i) +
              (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.succ) := by
            rw [hsqR]
      have hdiv : (a (b i) * y i) ^ 2 / (τ * μ₀ * cellStepFull b i.succ) =
          2 * (a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.succ) * (y i) ^ 2) := by
        field_simp [hpR]
      linarith
    have hinv_id : a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.castSucc) * (y i) ^ 2 +
        a (b i) ^ 2 / (2 * τ * μ₀ * cellStepFull b i.succ) * (y i) ^ 2 =
        a (b i) ^ 2 / (2 * τ * μ₀) *
          (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by
      have hτμ : 2 * τ * μ₀ ≠ 0 := by positivity
      have hL_ne : cellStepFull b i.castSucc ≠ 0 := ne_of_gt hL
      have hR_ne : cellStepFull b i.succ ≠ 0 := ne_of_gt hR
      field_simp [hτμ, hL_ne, hR_ne]
    linarith
  have hsum_cells_le : ∑ i : Fin n,
      (cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 +
        cellStepFull b i.succ * (cumSlope α i.succ) ^ 2) ≤
      2 * ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2 := by
    have h1 : ∑ i : Fin n, cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 ≤
        ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (mul_nonneg
        (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
        (sq_nonneg _))
    have h2 : ∑ i : Fin n, cellStepFull b i.succ * (cumSlope α i.succ) ^ 2 ≤
        ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2 := by
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (mul_nonneg
        (sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)))
        (sq_nonneg _))
    rw [Finset.sum_add_distrib]; linarith
  have hyoung_sum : ∑ i : Fin n, a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i ≤
      τ * μ₀ * (∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2) +
        ∑ i : Fin n,
          a (b i) ^ 2 / (2 * τ * μ₀) *
            (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by
    calc ∑ i : Fin n, a (b i) * (cumSlope α i.castSucc + cumSlope α i.succ) * y i
        ≤ ∑ i : Fin n, ((τ * μ₀ / 2) *
            (cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 +
              cellStepFull b i.succ * (cumSlope α i.succ) ^ 2) +
            a (b i) ^ 2 / (2 * τ * μ₀) *
              (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hyoung_i i
      _ = (τ * μ₀ / 2) * ∑ i : Fin n,
            (cellStepFull b i.castSucc * (cumSlope α i.castSucc) ^ 2 +
              cellStepFull b i.succ * (cumSlope α i.succ) ^ 2) +
          ∑ i : Fin n,
            a (b i) ^ 2 / (2 * τ * μ₀) *
              (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (τ * μ₀ / 2) * (2 * ∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2) +
          ∑ i : Fin n,
            a (b i) ^ 2 / (2 * τ * μ₀) *
              (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by
          gcongr
      _ = τ * μ₀ * (∑ k : Fin (n + 1), cellStepFull b k * (cumSlope α k) ^ 2) +
          ∑ i : Fin n,
            a (b i) ^ 2 / (2 * τ * μ₀) *
              (1 / cellStepFull b i.castSucc + 1 / cellStepFull b i.succ) * (y i) ^ 2 := by ring
  linarith

private lemma cumSlope_eq_zero_imp_eq_zero {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hs : ∀ k : Fin (n + 1), cumSlope α k = 0) : α = 0 := by
  ext m
  induction m using Fin.induction with
  | zero =>
    have h0 := hs 0
    have hfilt :
        Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ (0 : Fin (n + 1)).val) = {0} := by
      ext i
      constructor
      · intro hi
        have hv : i.val ≤ 0 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_singleton.mpr (Fin.ext (Nat.eq_zero_of_le_zero hv))
      · intro hi
        rw [Finset.mem_singleton.mp hi]
        simp
    rw [cumSlope, hfilt, Finset.sum_singleton] at h0
    exact h0
  | succ k ih =>
    have hk1 := hs k.succ
    have hk0 := hs k.castSucc
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ k.succ.val) =
        insert k.succ (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ k.castSucc.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    dsimp only [cumSlope] at hk1 hk0
    rw [hfilt, Finset.sum_insert (by simp)] at hk1
    rw [Pi.zero_apply]
    linarith

/-! ### 3. Theorem 3.2: Diagonal-Dominance Hessian SPD and Local BN Convergence -/

/-- **Theorem 3.2 (`\label{thmDR}`, part 1)**:
Let `θ^* = (c^*, b^*)` be a stationary point of `F` (`∇_b F(θ^*) = 0`) with strict interior
breakpoints `0 < b_1^* < ⋯ < b_n^* < 1`, non-degenerate output weights `c_i^* ≠ 0`
(`i = 1, ..., n`),
coercive diffusion `a(x) ≥ μ₀ > 0` a.e. on `(0, 1)`, and nonnegative lower bound `r_0^* ≥ 0` on
`r(x; θ^*) = 3 r₁(x) u_n(x; θ^*)² + r₂(x)`. If for all `i = 1, ..., n`,
`g_i^* / c_i^* + r_0^* min(h_{i-1}^*, h_i^*) / 24 >`
`a^2(b_i^*) / (2 μ₀) * (1 / h_{i-1}^* + 1 / h_i^*)`,
then the full `(2n + 1) × (2n + 1)` Hessian `H^* = ∇²_θ F(θ^*)` (`hessianFull`) is symmetric
positive definite (`H^*.PosDef`). -/
theorem hessianFull_posDef_of_diag_dominance {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ)
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {μ₀ r₀ : ℝ} (hμ₀ : 0 < μ₀) (hr₀ : 0 ≤ r₀)
    (ha_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x)
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hr_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      r₀ ≤ hessianWeight r₁ r₂ α cStar bStar x)
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1)
    (hgradB0 : gradB a r₁ r₂ f α β cStar bStar = 0)
    (hc : ∀ i : Fin n, cStar i.succ ≠ 0)
    (hcond : ∀ i : Fin n,
      a (bStar i) ^ 2 / (2 * μ₀) *
          (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
        diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
          r₀ * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24) :
    (hessianFull a a' r₁ r₂ f α β cStar bStar).PosDef := by
  let HStar := hessianFull a a' r₁ r₂ f α β cStar bStar
  have hH_symm : HStar.IsSymm := by
    have h11_symm : (hessian11 a r₁ r₂ α cStar bStar).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, hessian11_def, Matrix.add_apply, stiffMatFull_apply,
        massMatFull_apply]
      congr 1
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
    have h22_symm : (hessian22 a' r₁ r₂ f α cStar bStar).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, hessian22_def, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.add_apply, stiffMatInt_apply]
      have hst : ∫ x in (0 : ℝ)..1,
          hessianWeight r₁ r₂ α cStar bStar x * heavisideInt bStar j x * heavisideInt bStar i x =
          ∫ x in (0 : ℝ)..1,
            hessianWeight r₁ r₂ α cStar bStar x * heavisideInt bStar i x * heavisideInt bStar j x :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp),
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp),
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp),
        Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp only [↓reduceIte, hst]
      by_cases hij : i = j
      · subst hij; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]; ring
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have := congrFun (congrFun h11_symm i) j
        simpa [HStar, hessianFull_def, Matrix.fromBlocks] using this
      | inr j =>
        simp [HStar, hessianFull_def, hessian21_def, Matrix.fromBlocks]
    | inr i =>
      cases y with
      | inl j =>
        simp [HStar, hessianFull_def, hessian21_def, Matrix.fromBlocks]
      | inr j =>
        have := congrFun (congrFun h22_symm i) j
        simpa [HStar, hessianFull_def, Matrix.fromBlocks] using this
  refine ⟨hH_symm, fun v hv ↦ ?_⟩
  let ξ : Fin (n + 1) ⊕ Fin n → ℝ := v
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun x ↦ congrFun h0 x)
  have hquad_eq : (Finsupp.sum v fun x vx ↦ Finsupp.sum v fun y vy ↦ star vx * HStar x y * vy) =
      ξ ⬝ᵥ (HStar *ᵥ ξ) := by
    change (v.support.sum fun x ↦ v.support.sum fun y ↦ star (v x) * HStar x y * v y) =
      ξ ⬝ᵥ (HStar *ᵥ ξ)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_subset (Finset.subset_univ v.support)
      (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_subset (Finset.subset_univ v.support)
      (fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [ξ]; ring
  dsimp only [HStar] at hquad_eq
  rw [hquad_eq]
  let αv : Fin (n + 1) → ℝ := fun k ↦ ξ (Sum.inl k)
  let βv : Fin n → ℝ := fun i ↦ ξ (Sum.inr i)
  have hξ_elim : ξ = Sum.elim αv βv := by ext x; cases x <;> rfl
  let y : Fin n → ℝ := fun i ↦ cStar i.succ * βv i
  have hcrit := hessianFull_eq_critical_of_gradB_eq_zero a a' r₁ r₂ f α β hgradB0 hc
  have hquad_decomp : ξ ⬝ᵥ (HStar *ᵥ ξ) =
      (Sum.elim αv y) ⬝ᵥ (hessianSigmaBlock (hessianWeight r₁ r₂ α cStar bStar) bStar) *ᵥ
        (Sum.elim αv y) +
      (Sum.elim αv y) ⬝ᵥ (hessianLambdaBlock a bStar) *ᵥ (Sum.elim αv y) +
      ∑ i : Fin n, (diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ) * (y i) ^ 2 := by
    have hscale_mul : hessianScaleBlock cStar *ᵥ (Sum.elim αv βv) = Sum.elim αv y := by
      rw [hessianScaleBlock_def, Matrix.fromBlocks_mulVec]
      ext x; cases x with
      | inl k => simp
      | inr i => simp [y, Matrix.mulVec_diagonal]
    have hscale_symm : (hessianScaleBlock cStar)ᵀ = hessianScaleBlock cStar := by
      rw [hessianScaleBlock_def, Matrix.fromBlocks_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.diagonal_transpose]
      simp only [Matrix.transpose_zero]
    have hD_vec : ∀ (M : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ),
        (Sum.elim αv βv) ⬝ᵥ ((hessianScaleBlock cStar * M * hessianScaleBlock cStar) *ᵥ
          (Sum.elim αv βv)) =
        (Sum.elim αv y) ⬝ᵥ (M *ᵥ (Sum.elim αv y)) := by
      intro M
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hscale_mul,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hscale_symm, hscale_mul]
    have hD0_vec : (Sum.elim αv βv) ⬝ᵥ (hessianDiag0Block a' r₁ r₂ f α cStar bStar *ᵥ
          (Sum.elim αv βv)) =
        ∑ i : Fin n, (diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ) * (y i) ^ 2 := by
      rw [hessianDiag0Block_def, Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Pi.zero_apply,
        add_zero, zero_add, mul_zero, Finset.sum_const_zero,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : cStar i.succ ≠ 0 := hc i
      dsimp only [y]
      field_simp [hci]
    dsimp only [HStar]
    rw [hcrit, hξ_elim, Matrix.add_mulVec, dotProduct_add, hD_vec, hD0_vec,
      Matrix.add_mulVec, dotProduct_add]
  let δ : Fin n → ℝ := fun i ↦
    diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
      r₀ * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24 -
      a (bStar i) ^ 2 / (2 * μ₀) *
        (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ)
  have hδ_pos : ∀ i : Fin n, 0 < δ i := fun i ↦ sub_pos.mpr (hcond i)
  let M : Fin n → ℝ := fun i ↦
    a (bStar i) ^ 2 / (2 * μ₀) *
      (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ)
  have hM_nn : ∀ i : Fin n, 0 ≤ M i := fun i ↦ by
    have hL : 0 < cellStepFull bStar i.castSucc :=
      sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ))
    have hR : 0 < cellStepFull bStar i.succ :=
      sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ))
    dsimp only [M]; positivity
  let τ : ℝ := if hn : n = 0 then 1 / 2 else
    max (1 / 2)
      (Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩)
        (fun i : Fin n ↦ M i / (M i + δ i / 2)))
  have hτ_pos : 0 < τ := by
    dsimp only [τ]
    split_ifs with hn
    · norm_num
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hτ_lt : τ < 1 := by
    dsimp only [τ]
    split_ifs with hn
    · norm_num
    · refine max_lt (by norm_num) ((Finset.sup'_lt_iff _).mpr fun i _ ↦ ?_)
      exact (div_lt_one (by linarith [hM_nn i, hδ_pos i])).mpr (by linarith [hδ_pos i])
  have hτ_margin : ∀ i : Fin n,
      δ i / 2 ≤
        diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
          r₀ * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24 -
          a (bStar i) ^ 2 / (2 * τ * μ₀) *
            (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) := by
    intro i
    have hn : n ≠ 0 := (Fin.pos i).ne'
    have hle_sup : M i / (M i + δ i / 2) ≤ τ := by
      dsimp only [τ]
      simp only [hn, ↓reduceDIte]
      exact (Finset.le_sup' (fun j : Fin n ↦ M j / (M j + δ j / 2)) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    have hden_pos : 0 < M i + δ i / 2 := by linarith [hM_nn i, hδ_pos i]
    have hmul1 : M i ≤ τ * (M i + δ i / 2) := (div_le_iff₀ hden_pos).mp hle_sup
    have hdiv_le : M i / τ ≤ M i + δ i / 2 := (div_le_iff₀ hτ_pos).mpr (by linarith)
    have hdiv_eq : a (bStar i) ^ 2 / (2 * τ * μ₀) *
        (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) = M i / τ := by
      dsimp only [M]
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ₀
      field_simp [hτ_ne, hμ_ne]
    rw [hdiv_eq]
    dsimp only [δ, M] at hdiv_le ⊢
    linarith
  have hr_top : MemLp (hessianWeight r₁ r₂ α cStar bStar) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hu_cont :
        Continuous (FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar)) := by
      fun_prop
    have heq : hessianWeight r₁ r₂ α cStar bStar =
        fun x ↦ (3 : ℝ) * r₁ x *
          (FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar) x) ^ 2 + r₂ x :=
      rfl
    rw [heq]
    exact (memLp_top_mul (memLp_top_mul (memLp_const 3) hr₁)
      (memLp_top_pow (continuous_memLp_top hu_cont) 2)).add hr₂
  have hSigma := quadForm_hessianSigmaBlock_ge (hessianWeight r₁ r₂ α cStar bStar)
    hr_top hr₀ hr_lb hb αv y
  have hLambda := quadForm_hessianLambdaBlock_ge a ha hμ₀ ha_lb hb hτ_pos αv y
  have hlower :
      μ₀ * (1 - τ) * ∑ k : Fin (n + 1), cellStepFull bStar k * (cumSlope αv k) ^ 2 +
        ∑ i : Fin n, (δ i / 2) * (y i) ^ 2 ≤
      ξ ⬝ᵥ (HStar *ᵥ ξ) := by
    rw [hquad_decomp]
    have hreact_nn : 0 ≤ (r₀ / 24) *
        ∑ k : Fin (n + 1), (cellStepFull bStar k) ^ 3 * (cumSlope αv k) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
      have hk_nn : 0 ≤ cellStepFull bStar k :=
        sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ k))
      positivity
    have hy_sum : ∑ i : Fin n, (δ i / 2) * (y i) ^ 2 ≤
        (r₀ / 24) * ∑ i : Fin n,
          min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) * (y i) ^ 2 -
        ∑ i : Fin n,
          a (bStar i) ^ 2 / (2 * τ * μ₀) *
            (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) * (y i) ^ 2 +
        ∑ i : Fin n, (diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ) * (y i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm := mul_le_mul_of_nonneg_right (hτ_margin i) (sq_nonneg (y i))
      linarith
    linarith
  have hpos_lower : 0 <
      μ₀ * (1 - τ) * ∑ k : Fin (n + 1), cellStepFull bStar k * (cumSlope αv k) ^ 2 +
        ∑ i : Fin n, (δ i / 2) * (y i) ^ 2 := by
    by_cases hy0 : y = 0
    · have hβ0 : βv = 0 := by
        ext i
        have hyi : cStar i.succ * βv i = 0 := congrFun hy0 i
        exact (mul_eq_zero.mp hyi).resolve_left (hc i)
      have hα_ne : αv ≠ 0 := by
        intro hα0; apply hξ_ne; ext x; cases x with
        | inl k => exact congrFun hα0 k
        | inr i => exact congrFun hβ0 i
      have hs_ne : ¬ ∀ k : Fin (n + 1), cumSlope αv k = 0 :=
        fun hs ↦ hα_ne (cumSlope_eq_zero_imp_eq_zero hs)
      push Not at hs_ne
      obtain ⟨k₀, hk₀⟩ := hs_ne
      have hsum_s_pos : 0 < ∑ k : Fin (n + 1), cellStepFull bStar k * (cumSlope αv k) ^ 2 := by
        refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
        · have hk_nn : 0 ≤ cellStepFull bStar k :=
            sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ k))
          positivity
        · have hk_pos : 0 < cellStepFull bStar k₀ :=
            sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ))
          have hsq_pos : 0 < (cumSlope αv k₀) ^ 2 := sq_pos_iff.mpr hk₀
          exact mul_pos hk_pos hsq_pos
      have hy_sum0 : ∑ i : Fin n, (δ i / 2) * (y i) ^ 2 = 0 := by simp [hy0]
      rw [hy_sum0, add_zero]
      exact mul_pos (mul_pos hμ₀ (sub_pos.mpr hτ_lt)) hsum_s_pos
    · have hy_ex : ∃ i₀ : Fin n, y i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hy0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hy_ex
      have hsum_y_pos : 0 < ∑ i : Fin n, (δ i / 2) * (y i) ^ 2 := by
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (by linarith [hδ_pos i]) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (by linarith [hδ_pos i₀]) (sq_pos_iff.mpr hi₀)⟩
      have hsum_s_nn : 0 ≤ μ₀ * (1 - τ) *
          ∑ k : Fin (n + 1), cellStepFull bStar k * (cumSlope αv k) ^ 2 := by
        refine mul_nonneg (mul_nonneg hμ₀.le (sub_nonneg.mpr hτ_lt.le))
          (Finset.sum_nonneg fun k _ ↦ ?_)
        have hk_nn : 0 ≤ cellStepFull bStar k :=
          sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ k))
        positivity
      linarith
  exact lt_of_lt_of_le hpos_lower hlower

/-- **Theorem 3.2 (`\label{thmDR}`, full statement)**:
Suppose `a ∈ C¹([0, 1])`, `r₁, r₂, f ∈ C([0, 1])`, and `θ^* = (c^*, b^*)` is an interior-knot
stationary point (`0 < b_1^* < ⋯ < b_n^* < 1`, `∇_c F(θ^*) = 0`, `∇_b F(θ^*) = 0`) satisfying the
diagonal-dominance condition
`g_i^* / c_i^* + r_0^* min(h_{i-1}^*, h_i^*) / 24 >`
`a^2(b_i^*) / (2 μ₀) * (1 / h_{i-1}^* + 1 / h_i^*)`
for all `i = 1, ..., n`. Then the full Hessian `H^* = ∇²_θ F(θ^*)` is symmetric positive definite
(`H^*.PosDef`), and the block Newton Gauss–Seidel method (`bnGaussSeidelSeq`)
converges locally to `θ^*` in the `H^*`-energy norm. -/
theorem bnGaussSeidel_local_convergence_of_diag_dominance {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1)) (ha' : ContinuousOn a' (Set.Icc (0 : ℝ) 1))
    (hda : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x)
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {μ₀ r₀ : ℝ} (hμ₀ : 0 < μ₀) (hr₀ : 0 ≤ r₀)
    (ha_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x)
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hr_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      r₀ ≤ hessianWeight r₁ r₂ α cStar bStar x)
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1)
    (hgradC0 : gradC a r₁ r₂ f α β cStar bStar = 0)
    (hgradB0 : gradB a r₁ r₂ f α β cStar bStar = 0)
    (hc : ∀ i : Fin n, cStar i.succ ≠ 0)
    (hcond : ∀ i : Fin n,
      a (bStar i) ^ 2 / (2 * μ₀) *
          (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
        diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
          r₀ * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24) :
    (hessianFull a a' r₁ r₂ f α β cStar bStar).PosDef ∧
      ∃ δ q : ℝ, 0 < δ ∧ 0 < q ∧ q < 1 ∧
        ∀ (c₀ : Fin (n + 1) → ℝ) (b₀ : Fin n → ℝ),
          hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
            (packParams (c₀ - cStar, b₀ - bStar)) < δ →
          (∀ k : ℕ,
            let θk := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ k
            let θk1 := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ (k + 1)
            isBnGaussSeidelStep a a' r₁ r₂ f α β θk.1 θk1.1 θk.2 θk1.2) ∧
          (∀ k : ℕ,
            let θk := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ k
            hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
              (packParams (θk.1 - cStar, θk.2 - bStar)) ≤
              q ^ k * hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
                (packParams (c₀ - cStar, b₀ - bStar))) := by
  have hmem : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (0 : ℝ) 1) →
      MemLp g ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun hg ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
    exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) C <|
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
        hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩
  have hH := hessianFull_posDef_of_diag_dominance a a' r₁ r₂ f (hmem ha) (hmem hr₁) (hmem hr₂)
    hμ₀ hr₀ ha_lb α β hr_lb hb hgradB0 hc hcond
  exact ⟨hH, bnGaussSeidel_local_convergence a a' r₁ r₂ f ha ha' hda hr₁ hr₂ hf α β
    hb hgradC0 hgradB0 hH⟩

end Papers.arxiv_2610_17553
