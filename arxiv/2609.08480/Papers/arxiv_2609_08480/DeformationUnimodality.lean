module

public import Papers.arxiv_2609_08480.DeformedJacobi
public import Papers.arxiv_2609_08480.SymmetricProducts

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Unimodality and Endpoint Inequality for the Deformed Laguerre Jacobi Matrix (`arXiv:2609.08480`)

Formalizes Theorem 1.2 from K. Castillo, *Symmetric products of Laguerre zeros*
(`arXiv:2609.08480`, CC0 1.0 public domain, `ProductLaguerre.tex`):
1. Velocity differential equations for the extreme zero branches
   `u(s)` and `v(s)` on `(0, 1)`:
   `x_s = x(x - a) / ((1 - s)(x - a)^2 + a s + b^2 s^2)`.
2. Logarithmic product-velocity identity:
   `G'(s) / G(s) = (U(s) - V(s)) Φ(s) / (D_U(s) D_V(s))`.
3. Perron–Frobenius strict asymmetry `V(s) < U(s)` for all `0 ≤ s` (`-1 < α`, `5 ≤ n`).
4. Endpoint signs `Φ(0) > 0 > Φ(1)` and strict downward crossing `Φ'(s_0) < 0` at every interior
   zero, yielding a unique zero `s_* ∈ (0, 1)` of `Φ`.
5. Strict unimodality of `G(s)` on `[0, s_*]` and `[s_*, 1]` and of `g_{n,α}(t)` on `[0, t_*]`
   and `[t_*, 1]` with `t_* = √s_* ∈ (0, 1)`, together with the unconditional inequality
   `g_{n,α}(t) > g_{n,α}(0)` for all `0 < t ≤ 1` deduced
   from Theorem 1.1 (`y_{n+1}(α) > y_n(α)`).

## Main declarations

* `hasDerivAt_deformedLaguerreSmallestZeroS`, `hasDerivAt_deformedLaguerreLargestZeroS`:
  zero-velocity ODEs on `(0, 1)`.
* `hasDerivAt_deformedLaguerreExtremeProdS`, `deriv_deformedLaguerreExtremeProdS_div`:
  product-velocity ODE on `(0, 1)`.
* `deformedLaguerreV_lt_deformedLaguerreU`: Perron–Frobenius asymmetry `V(s) < U(s)`.
* `deformedLaguerrePhi_zero_pos`, `deformedLaguerrePhi_one_neg`,
  `hasDerivAt_deformedLaguerrePhi_of_eq_zero`, `existsUnique_deformedLaguerrePhi_eq_zero`:
  unique interior downcrossing `s_* ∈ (0, 1)` of `Φ`.
* `strictMonoOn_deformedLaguerreExtremeProdS`, `strictAntiOn_deformedLaguerreExtremeProdS`,
  `deformedLaguerreExtremeProdS_strict_gt_zero_of_endpoint_lt`,
  `strictMonoOn_deformedLaguerreExtremeProd`, `strictAntiOn_deformedLaguerreExtremeProd`,
  `existsUnique_deformedLaguerreExtremeProd_turning_point`,
  `deformedLaguerreExtremeProd_strict_gt_zero_of_endpoint_lt`,
  `deformedLaguerreExtremeProd_zero_lt`: Theorem 1.2 and the
  unconditional inequality `g_{n,α}(0) < g_{n,α}(t)` for `0 < t ≤ 1`.

## Source correspondence

`ProductLaguerre.tex`:

* Section 1:
  `existsUnique_deformedLaguerreExtremeProd_turning_point`,
  `deformedLaguerreExtremeProd_zero_lt`.
* Section 2: `hasDerivAt_deformedLaguerreSmallestZeroS`,
  `hasDerivAt_deformedLaguerreLargestZeroS`, `hasDerivAt_deformedLaguerreExtremeProdS`,
  `deriv_deformedLaguerreExtremeProdS_div`, `deformedLaguerreV_lt_deformedLaguerreU`,
  `hasDerivAt_deformedLaguerrePhi_of_eq_zero`, `existsUnique_deformedLaguerrePhi_eq_zero`,
  `strictMonoOn_deformedLaguerreExtremeProd`, `strictAntiOn_deformedLaguerreExtremeProd`.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Finset Filter Matrix Polynomial Topology
open scoped Matrix

/-! ### 1. Zero-Velocity and Product-Velocity ODEs -/

private lemma deformedLaguerreDenom_pos {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ) :
    0 < (1 - s) * w ^ 2 + (2 * (n : ℝ) + α + 1) * s + (n : ℝ) * ((n : ℝ) + α) * s ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_nonneg (sub_pos.mpr hs.2).le (sq_nonneg w),
    mul_pos (by linarith : 0 < 2 * (n : ℝ) + α + 1) hs.1,
    mul_pos (mul_pos (by positivity : (0 : ℝ) < n) (by linarith : 0 < (n : ℝ) + α))
      (sq_pos_of_ne_zero hs.1.ne')]

private lemma X_mul_derivative_deformedLaguerrePolyS (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    X * (deformedLaguerrePolyS α n s).derivative =
      (X + C (n : ℝ) * (X - C a) + C (b2 * s)) * monicGenLaguerre α n +
        C b2 * ((X - C a) - C s * (X - C ((n : ℝ) + α))) * monicGenLaguerre α (n - 1) := by
  intro a b2
  have hder : (deformedLaguerrePolyS α n s).derivative =
      monicGenLaguerre α n + (X - C a) * (monicGenLaguerre α n).derivative -
        C (b2 * s) * (monicGenLaguerre α (n - 1)).derivative := by
    rw [deformedLaguerrePolyS_def]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      zero_mul]
    ring
  rw [hder, mul_sub, mul_add, mul_left_comm X (X - C a), mul_left_comm X (C (b2 * s)),
    X_mul_derivative_monicGenLaguerre α n, X_mul_derivative_monicGenLaguerre_pred α hn]
  dsimp only [a, b2]; simp only [map_add, map_mul]; ring

private lemma eval_derivative_deformedLaguerrePolyS_of_eval_eq_zero {α : ℝ} (hα : -1 < α)
    {n : ℕ} (hn : 1 ≤ n) {s x : ℝ} (hs : 0 < s)
    (hx_root : (deformedLaguerrePolyS α n s).eval x = 0) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    x * s * (deformedLaguerrePolyS α n s).derivative.eval x =
        ((1 - s) * (x - a) ^ 2 + a * s + b2 * s ^ 2) * (monicGenLaguerre α n).eval x ∧
      (monicGenLaguerre α n).eval x ≠ 0 := by
  intro a b2
  have hrel : b2 * s * (monicGenLaguerre α (n - 1)).eval x =
      (x - a) * (monicGenLaguerre α n).eval x := by
    have h0 := hx_root
    rw [deformedLaguerrePolyS_def, eval_sub, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
      eval_C] at h0; linarith
  have hpn_ne : (monicGenLaguerre α n).eval x ≠ 0 := fun hpn0 ↦ by
    rw [hpn0, mul_zero] at hrel
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact monicGenLaguerre_pred_ne_zero_of_eval_eq_zero hα hn hpn0
      ((mul_eq_zero.mp hrel).resolve_left (mul_pos (mul_pos (by positivity) (by linarith)) hs).ne')
  have hident := congrArg (eval x) (X_mul_derivative_deformedLaguerrePolyS α hn s)
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C] at hident
  have hmul : x * s * (deformedLaguerrePolyS α n s).derivative.eval x =
      s * ((x + (n : ℝ) * (x - a) + b2 * s) * (monicGenLaguerre α n).eval x) +
        ((x - a) - s * (x - ((n : ℝ) + α))) * (b2 * s * (monicGenLaguerre α (n - 1)).eval x) := by
    calc x * s * (deformedLaguerrePolyS α n s).derivative.eval x
        = s * (x * (deformedLaguerrePolyS α n s).derivative.eval x) := by ring
      _ = _ := by rw [hident]; ring
  rw [hmul, hrel]
  exact ⟨by have ha : a = 2 * (n : ℝ) + α + 1 := rfl; rw [ha]; ring, hpn_ne⟩

private lemma hasDerivAt_root_branch {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (hf_cont : ContinuousAt f s₀)
    (hf_root : ∀ s ∈ Set.Icc (0 : ℝ) 1, (deformedLaguerrePolyS α n s).eval (f s) = 0)
    (hf_ne_a : f s₀ ≠ 2 * (n : ℝ) + α + 1) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    HasDerivAt f
      (f s₀ * (f s₀ - a) / ((1 - s₀) * (f s₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2)) s₀ := by
  intro a b2
  set x₀ := f s₀
  set F₀ := deformedLaguerrePolyS α n s₀
  set Q : ℝ → ℝ := fun y ↦ b2 * (monicGenLaguerre α (n - 1)).eval y
  have hx₀_root : F₀.eval x₀ = 0 := hf_root s₀ ⟨hs₀.1.le, hs₀.2.le⟩
  obtain ⟨hderiv_eq, hpn_ne⟩ := eval_derivative_deformedLaguerrePolyS_of_eval_eq_zero
    hα hn hs₀.1 hx₀_root
  have hD_pos := deformedLaguerreDenom_pos hα hn hs₀ (x₀ - a)
  have hFx₀_ne : F₀.derivative.eval x₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hderiv_eq; exact (mul_ne_zero hD_pos.ne' hpn_ne) hderiv_eq.symm
  have hrel : s₀ * Q x₀ = (x₀ - a) * (monicGenLaguerre α n).eval x₀ := by
    have h0 := hx₀_root
    simp only [F₀, deformedLaguerrePolyS_def, eval_sub, eval_mul, eval_C, eval_X] at h0
    dsimp only [Q]; linarith
  have hQ₀_ne : Q x₀ ≠ 0 := fun hq0 ↦ by
    rw [hq0, mul_zero] at hrel; exact mul_ne_zero (sub_ne_zero.mpr hf_ne_a) hpn_ne hrel.symm
  have hval_eq : Q x₀ / F₀.derivative.eval x₀ =
      x₀ * (x₀ - a) / ((1 - s₀) * (x₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2) := by
    refine (div_eq_div_iff hFx₀_ne hD_pos.ne').mpr (mul_left_cancel₀ hs₀.1.ne' ?_)
    calc s₀ * (Q x₀ * ((1 - s₀) * (x₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2))
        = (s₀ * Q x₀) * ((1 - s₀) * (x₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2) := by ring
      _ = (x₀ - a) * (((1 - s₀) * (x₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2) *
            (monicGenLaguerre α n).eval x₀) := by rw [hrel]; ring
      _ = s₀ * (x₀ * (x₀ - a) * F₀.derivative.eval x₀) := by rw [← hderiv_eq]; ring
  rw [← hval_eq, hasDerivAt_iff_tendsto_slope]
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 s₀ := Ioo_mem_nhds hs₀.1 hs₀.2
  have hf_ne_ev : ∀ᶠ s in 𝓝[≠] s₀, f s ≠ x₀ := by
    filter_upwards [nhdsWithin_le_nhds hIoo_mem, self_mem_nhdsWithin] with s hs_Ioo hs_ne hfx
    have h0 := hf_root s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩; rw [hfx] at h0
    have hdiff_s : (s - s₀) * Q x₀ = 0 := by
      have h1 := hx₀_root
      simp only [F₀, deformedLaguerrePolyS_def, eval_sub, eval_mul, eval_C, eval_X] at h0 h1
      dsimp only [Q]; linarith
    exact (mul_ne_zero (sub_ne_zero.mpr hs_ne) hQ₀_ne) hdiff_s
  have hcomp_slope := (hasDerivAt_iff_tendsto_slope.mp (F₀.hasDerivAt x₀)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hf_cont.tendsto.mono_left nhdsWithin_le_nhds) hf_ne_ev)
  have hQ_tend : Tendsto (fun s ↦ Q (f s)) (𝓝[≠] s₀) (𝓝 (Q x₀)) :=
    ((continuous_const.mul (monicGenLaguerre α (n - 1)).continuous).continuousAt.comp
      hf_cont).tendsto.mono_left nhdsWithin_le_nhds
  refine (hQ_tend.div hcomp_slope hFx₀_ne).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hIoo_mem, self_mem_nhdsWithin, hf_ne_ev,
    hQ_tend.eventually_ne hQ₀_ne] with s hs_Ioo hs_ne hfx_ne hQs_ne
  have hfs_root := hf_root s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
  have hg_fs : F₀.eval (f s) - F₀.eval x₀ = (s - s₀) * Q (f s) := by
    rw [hx₀_root, sub_zero]
    simp only [F₀, deformedLaguerrePolyS_def, eval_sub, eval_mul, eval_C, eval_X] at hfs_root ⊢
    dsimp only [Q]; linarith
  have hsub_x : f s - x₀ ≠ 0 := sub_ne_zero.mpr hfx_ne
  have hsub_s : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
  dsimp only [Pi.div_apply, Function.comp_def]; simp only [slope_def_field]; rw [hg_fs]
  field_simp; rfl

/-- Velocity identity for `u(s)` on `(0, 1)`. -/
theorem hasDerivAt_deformedLaguerreSmallestZeroS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    let u := deformedLaguerreSmallestZeroS α n s
    HasDerivAt (deformedLaguerreSmallestZeroS α n)
      (u * (u - a) / ((1 - s) * (u - a) ^ 2 + a * s + b2 * s ^ 2)) s :=
  hasDerivAt_root_branch hα (by omega) hs
    ((continuousOn_deformedLaguerreSmallestZeroS hα n).continuousAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ hr ↦ eval_deformedLaguerreSmallestZeroS hα n hr.1)
    (deformedLaguerreSmallestZeroS_lt hα hn hs.1.le).ne

/-- Velocity identity for `v(s)` on `(0, 1)`. -/
theorem hasDerivAt_deformedLaguerreLargestZeroS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    let v := deformedLaguerreLargestZeroS α n s
    HasDerivAt (deformedLaguerreLargestZeroS α n)
      (v * (v - a) / ((1 - s) * (v - a) ^ 2 + a * s + b2 * s ^ 2)) s :=
  hasDerivAt_root_branch hα (by omega) hs
    ((continuousOn_deformedLaguerreLargestZeroS hα n).continuousAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ hr ↦ eval_deformedLaguerreLargestZeroS hα n hr.1)
    (lt_deformedLaguerreLargestZeroS hα hn hs.1.le).ne'

/-- Product-velocity derivative for `G(s) = u(s) * v(s)` on
`(0, 1)`. -/
theorem hasDerivAt_deformedLaguerreExtremeProdS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    let U := deformedLaguerreU α n s
    let V := deformedLaguerreV α n s
    let DU := (1 - s) * U ^ 2 + a * s + b2 * s ^ 2
    let DV := (1 - s) * V ^ 2 + a * s + b2 * s ^ 2
    HasDerivAt (deformedLaguerreExtremeProdS α n)
      (deformedLaguerreExtremeProdS α n s *
        ((U - V) * deformedLaguerrePhi α n s / (DU * DV))) s := by
  intro a b2 U V DU DV
  have hmul := ((hasDerivAt_deformedLaguerreSmallestZeroS hα hn hs).mul
    (hasDerivAt_deformedLaguerreLargestZeroS hα hn hs)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (deformedLaguerreExtremeProdS_def α n r).symm)
  refine hmul.congr_deriv ?_
  have hDU_pos := deformedLaguerreDenom_pos hα (by omega : 1 ≤ n) hs
    (deformedLaguerreSmallestZeroS α n s - a)
  have hDV_pos := deformedLaguerreDenom_pos hα (by omega : 1 ≤ n) hs
    (deformedLaguerreLargestZeroS α n s - a)
  dsimp only [U, V, DU, DV, a, b2] at hDU_pos hDV_pos ⊢
  rw [deformedLaguerreExtremeProdS_def, deformedLaguerrePhi_def, deformedLaguerreU_def,
    deformedLaguerreV_def, show (2 * (n : ℝ) + α + 1 - deformedLaguerreSmallestZeroS α n s) ^ 2 =
      (deformedLaguerreSmallestZeroS α n s - (2 * (n : ℝ) + α + 1)) ^ 2 by ring]
  generalize deformedLaguerreSmallestZeroS α n s = u₀ at hDU_pos ⊢
  generalize deformedLaguerreLargestZeroS α n s = v₀ at hDV_pos ⊢
  generalize (2 * (n : ℝ) + α + 1) = a₀ at hDU_pos hDV_pos ⊢
  generalize (n : ℝ) * ((n : ℝ) + α) = b₀ at hDU_pos hDV_pos ⊢
  rw [div_mul_eq_mul_div, mul_div_assoc', div_add_div _ _ hDU_pos.ne' hDV_pos.ne', mul_div_assoc']
  congr 1; ring

/-- Logarithmic product-velocity identity on `(0, 1)`. -/
theorem deriv_deformedLaguerreExtremeProdS_div {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a : ℝ := 2 * (n : ℝ) + α + 1
    let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
    let U := deformedLaguerreU α n s
    let V := deformedLaguerreV α n s
    let DU := (1 - s) * U ^ 2 + a * s + b2 * s ^ 2
    let DV := (1 - s) * V ^ 2 + a * s + b2 * s ^ 2
    deriv (deformedLaguerreExtremeProdS α n) s / deformedLaguerreExtremeProdS α n s =
      (U - V) * deformedLaguerrePhi α n s / (DU * DV) := by
  rw [(hasDerivAt_deformedLaguerreExtremeProdS hα hn hs).deriv]
  have hG : deformedLaguerreExtremeProdS α n s ≠ 0 :=
    (deformedLaguerreExtremeProdS_pos hα n hs.1.le hs.2.le).ne'
  field_simp [hG]

/-! ### 2. Perron–Frobenius Strict Asymmetry `V(s) < U(s)` -/

private lemma checkerboard_perron_gap {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (d : Fin k → ℝ)
    (b : Fin (k - 1) → ℝ) (hd_nn : ∀ i, 0 ≤ a - d i) (hd_pos : ∃ i, 0 < a - d i)
    (hb_pos : ∀ i, 0 < b i) :
    (isHermitian_symTridiag k d b).eigenvaluesInc
        ⟨Fintype.card (Fin k) - 1, by simp [Fintype.card_fin]; omega⟩ - a <
      a - (isHermitian_symTridiag k d b).eigenvaluesInc
        ⟨0, by simp [Fintype.card_fin]; omega⟩ := by
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let hJ := isHermitian_symTridiag k d b
  let E := checkerboardDiag k
  let P := symTridiag k (fun i ↦ a - d i) b
  have hP_herm : P.IsHermitian := isHermitian_symTridiag k (fun i ↦ a - d i) b
  have hP_prim : P.IsPrimitive :=
    isPrimitive_symTridiag (fun i ↦ a - d i) b hd_nn hb_pos hd_pos
  have hA_eq : a • (1 : Matrix (Fin k) (Fin k) ℝ) - symTridiag k d b =
      symTridiag k (fun i ↦ a - d i) (-b) := by
    ext i j; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h1 : i.1 + 1 = j.1
      · have hs1 := symTridiag_succ d b ⟨i.1, by omega⟩
        have hs2 := symTridiag_succ (fun r ↦ a - d r) (-b) ⟨i.1, by omega⟩
        rw [show (⟨i.1, by omega⟩ : Fin k) = i from rfl,
          show (⟨i.1 + 1, by omega⟩ : Fin k) = j from Fin.ext h1] at hs1 hs2
        simp [hij, hs1, hs2]
      · by_cases h2 : j.1 + 1 = i.1
        · have hp1 := symTridiag_pred d b ⟨j.1, by omega⟩
          have hp2 := symTridiag_pred (fun r ↦ a - d r) (-b) ⟨j.1, by omega⟩
          rw [show (⟨j.1 + 1, by omega⟩ : Fin k) = i from Fin.ext h2,
            show (⟨j.1, by omega⟩ : Fin k) = j from rfl] at hp1 hp2
          simp [hij, hp1, hp2]
        · simp [hij, symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]
  have hP_eq : P = E * (a • (1 : Matrix (Fin k) (Fin k) ℝ) - symTridiag k d b) * E := by
    rw [hA_eq, checkerboardDiag_mul_symTridiag_mul (fun i ↦ a - d i) (-b), neg_neg]
  have hCA : (a • (1 : Matrix (Fin k) (Fin k) ℝ) - symTridiag k d b).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one, star_trivial, hJ.eq]
  have hU : Eᴴ * E = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, checkerboardDiag_transpose]
    exact checkerboardDiag_mul_self k
  have hconj_eq : Eᴴ * (a • (1 : Matrix (Fin k) (Fin k) ℝ) - symTridiag k d b) * E = P := by
    rw [conjTranspose_eq_transpose_of_trivial, checkerboardDiag_transpose]
    exact hP_eq.symm
  have hP_inc : ∀ i, hP_herm.eigenvaluesInc i = a - hJ.eigenvaluesInc i.rev := fun i ↦ by
    rw [← IsHermitian.eigenvaluesInc_congr hconj_eq
        (isHermitian_conjTranspose_mul_mul E hCA) hP_herm,
      hCA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU i,
      eigenvaluesInc_smul_one_sub hJ a hCA]
  have hperron : perronRoot P =
      a - hJ.eigenvaluesInc ⟨0, by simp [Fintype.card_fin]; omega⟩ := by
    rw [← hP_herm.eigenvalues₀_zero_eq_perronRoot hP_prim.nonneg,
      ← IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, hP_inc, Fin.rev_rev]
  have hlast_val : hP_herm.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, by simp [Fintype.card_fin]; omega⟩ =
      a - hJ.eigenvaluesInc
        ⟨Fintype.card (Fin k) - 1, by simp [Fintype.card_fin]; omega⟩ := by
    rw [← IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, hP_inc, Fin.rev_rev]
  have hgap := hP_herm.abs_eigenvalues₀_lt_perronRoot_of_isPrimitive hP_prim
    (k := ⟨Fintype.card (Fin k) - 1, by simp [Fintype.card_fin]; omega⟩)
    (by simp [Fintype.card_fin]; omega)
  rw [hlast_val, hperron, abs_sub_comm] at hgap
  exact (le_abs_self _).trans_lt hgap

/-- Perron–Frobenius strict asymmetry: `V(s) < U(s)` for all `0 ≤ s` (`-1 < α`, `5 ≤ n`). -/
theorem deformedLaguerreV_lt_deformedLaguerreU {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) :
    deformedLaguerreV α n s < deformedLaguerreU α n s := by
  rw [deformedLaguerreV_def, deformedLaguerreU_def]
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hgap := checkerboard_perron_gap (by omega : 2 ≤ n) (2 * (n : ℝ) + α + 1)
      (laguerreJacobiDiag α n) (laguerreJacobiOffDiag α n)
      (fun i ↦ by
        rw [laguerreJacobiDiag_apply]
        have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
        linarith)
      ⟨⟨0, by omega⟩, by rw [laguerreJacobiDiag_apply]; simp; linarith⟩
      (laguerreJacobiOffDiag_pos hα)
    have hcongr := IsHermitian.eigenvaluesInc_congr (laguerreJacobi_def α n)
      (isHermitian_laguerreJacobi α n)
      (isHermitian_symTridiag n (laguerreJacobiDiag α n)
        (laguerreJacobiOffDiag α n))
    rw [← hcongr, eigenvaluesInc_laguerreJacobi hα n, eigenvaluesInc_laguerreJacobi hα n,
      show Fin.cast (Fintype.card_fin n) ⟨0, by simp [Fintype.card_fin]; omega⟩ =
        ⟨0, by omega⟩ from rfl,
      show Fin.cast (Fintype.card_fin n) ⟨Fintype.card (Fin n) - 1,
        by simp [Fintype.card_fin]; omega⟩ = ⟨n - 1, by omega⟩ from by ext; simp [Fintype.card_fin],
      ← deformedLaguerreSmallestZeroS_zero hα hn, ← deformedLaguerreLargestZeroS_zero hα hn] at hgap
    exact hgap
  · let t := Real.sqrt s
    have hgap := checkerboard_perron_gap (by omega : 2 ≤ n + 1) (2 * (n : ℝ) + α + 1)
      (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t)
      (fun i ↦ by
        rw [laguerreJacobiDiag_apply]
        have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.2
        linarith)
      ⟨0, by rw [laguerreJacobiDiag_apply]; simp; linarith⟩
      (deformedLaguerreJacobiOffDiag_pos hα n (Real.sqrt_pos.mpr hs_pos))
    have hcongr := IsHermitian.eigenvaluesInc_congr (deformedLaguerreJacobi_def α n t)
      (isHermitian_deformedLaguerreJacobi α n t)
      (isHermitian_symTridiag (n + 1) (laguerreJacobiDiag α (n + 1))
        (deformedLaguerreJacobiOffDiag α n t))
    rw [← hcongr, show (⟨Fintype.card (Fin (n + 1)) - 1, by simp [Fintype.card_fin]⟩ :
        Fin (Fintype.card (Fin (n + 1)))) =
        Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n) from by ext; simp [Fintype.card_fin],
      show (⟨0, by simp [Fintype.card_fin]⟩ : Fin (Fintype.card (Fin (n + 1)))) =
        ⟨0, Fintype.card_pos⟩ from rfl,
      ← deformedLaguerreLargestZeroS_eq_eigenvaluesInc hα n hs0,
      ← deformedLaguerreSmallestZeroS_eq_eigenvaluesInc hα n hs0] at hgap
    exact hgap

/-! ### 3. Unique Downcrossing of `Φ`, Unimodality, and Theorem 1.2 -/

/-- At `s = 0`, `Φ(0) > 0` for `-1 < α` and `5 ≤ n`. -/
theorem deformedLaguerrePhi_zero_pos {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    0 < deformedLaguerrePhi α n 0 := by
  rw [deformedLaguerrePhi_def, deformedLaguerreU_def, deformedLaguerreV_def,
    deformedLaguerreSmallestZeroS_zero hα hn, deformedLaguerreLargestZeroS_zero hα hn]
  simpa using mul_pos (sub_pos.mpr (genLaguerreZero_zero_lt hα (by omega)))
    (sub_pos.mpr (lt_genLaguerreZero_last hα hn))

/-- At `s = 1`, `Φ(1) < 0` for `-1 < α` and `5 ≤ n`. -/
theorem deformedLaguerrePhi_one_neg {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    deformedLaguerrePhi α n 1 < 0 := by
  rw [deformedLaguerrePhi_def]
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < 2 * (n : ℝ) + α + 1 := by linarith
  have hb2 : 0 < (n : ℝ) * ((n : ℝ) + α) := mul_pos (by positivity) (by linarith)
  linarith

/-- Derivative of `Φ` at any interior zero `s₀ ∈ (0, 1)`. -/
theorem hasDerivAt_deformedLaguerrePhi_of_eq_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (hphi : deformedLaguerrePhi α n s₀ = 0) :
    HasDerivAt (deformedLaguerrePhi α n)
      (-deformedLaguerreU α n s₀ * deformedLaguerreV α n s₀ -
        2 * ((n : ℝ) * ((n : ℝ) + α)) * s₀) s₀ := by
  let a : ℝ := 2 * (n : ℝ) + α + 1
  let b2 : ℝ := (n : ℝ) * ((n : ℝ) + α)
  let U := deformedLaguerreU α n s₀
  let V := deformedLaguerreV α n s₀
  have hU_deriv := (((hasDerivAt_const s₀ a).sub
    (hasDerivAt_deformedLaguerreSmallestZeroS hα hn hs₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (deformedLaguerreU_def α n r).symm)).congr_deriv
    (zero_sub _)
  have hV_deriv := (((hasDerivAt_deformedLaguerreLargestZeroS hα hn hs₀).sub
    (hasDerivAt_const s₀ a)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (deformedLaguerreV_def α n r).symm)).congr_deriv
    (sub_zero _)
  have hd_prod := (((hasDerivAt_const s₀ (1 : ℝ)).sub (hasDerivAt_id s₀)).mul hU_deriv).mul
    hV_deriv
  have hd_lin : HasDerivAt (fun s : ℝ ↦ a * s) a s₀ := by
    simpa using (hasDerivAt_id s₀).const_mul a
  have hd_sq : HasDerivAt (fun s : ℝ ↦ b2 * s ^ 2) (2 * b2 * s₀) s₀ :=
    ((hasDerivAt_pow 2 s₀).const_mul b2).congr_deriv (by ring)
  refine (((hd_prod.sub hd_lin).sub hd_sq).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (deformedLaguerrePhi_def α n r).symm)).congr_deriv ?_
  have hU_pos : 0 < U := sub_pos.mpr (deformedLaguerreSmallestZeroS_lt hα hn hs₀.1.le)
  have hV_pos : 0 < V := sub_pos.mpr (lt_deformedLaguerreLargestZeroS hα hn hs₀.1.le)
  have hs1 : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
  have hUV_pos : 0 < U + V := add_pos hU_pos hV_pos
  have hphi_rel : a * s₀ + b2 * s₀ ^ 2 = (1 - s₀) * U * V := by
    have h0 := hphi; rw [deformedLaguerrePhi_def] at h0; dsimp only [a, b2, U, V] at h0 ⊢; linarith
  have hU_sub : deformedLaguerreSmallestZeroS α n s₀ - a = -U := by
    dsimp only [U]; rw [deformedLaguerreU_def]; ring
  have hV_sub : deformedLaguerreLargestZeroS α n s₀ - a = V := by
    dsimp only [V]; rw [deformedLaguerreV_def]
  have hDU_eq : (1 - s₀) * (deformedLaguerreSmallestZeroS α n s₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2 =
      (1 - s₀) * U * (U + V) := by rw [add_assoc, hphi_rel, hU_sub]; ring
  have hDV_eq : (1 - s₀) * (deformedLaguerreLargestZeroS α n s₀ - a) ^ 2 + a * s₀ + b2 * s₀ ^ 2 =
      (1 - s₀) * V * (U + V) := by rw [add_assoc, hphi_rel, hV_sub]; ring
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [hDU_eq, hDV_eq, hU_sub, hV_sub, show deformedLaguerreSmallestZeroS α n s₀ = a - U by linarith,
    show deformedLaguerreLargestZeroS α n s₀ = a + V by linarith]
  dsimp only [U, V, a, b2] at hs1 hU_pos hV_pos hUV_pos ⊢
  generalize deformedLaguerreU α n s₀ = u₁ at hs1 hU_pos hV_pos hUV_pos ⊢
  generalize deformedLaguerreV α n s₀ = v₁ at hs1 hU_pos hV_pos hUV_pos ⊢
  generalize (2 * (n : ℝ) + α + 1) = a₁
  generalize (n : ℝ) * ((n : ℝ) + α) = b₁
  field_simp [hs1.ne', hU_pos.ne', hV_pos.ne', hUV_pos.ne']; ring

private lemma phi_deriv_neg_at_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    -deformedLaguerreU α n s * deformedLaguerreV α n s - 2 * ((n : ℝ) * ((n : ℝ) + α)) * s < 0 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hUV : 0 < deformedLaguerreU α n s * deformedLaguerreV α n s := mul_pos
    (sub_pos.mpr (deformedLaguerreSmallestZeroS_lt hα hn hs.1.le))
    (sub_pos.mpr (lt_deformedLaguerreLargestZeroS hα hn hs.1.le))
  have hb2 : 0 < (n : ℝ) * ((n : ℝ) + α) := mul_pos (by positivity) (by linarith)
  linarith [mul_pos (mul_pos zero_lt_two hb2) hs.1]

private lemma no_two_zeros_phi {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hz₁ : deformedLaguerrePhi α n s₁ = 0)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (hz₂ : deformedLaguerrePhi α n s₂ = 0) (hlt : s₁ < s₂) :
    False := by
  have hcont := continuousOn_deformedLaguerrePhi hα n
  have hslope₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_deformedLaguerrePhi_of_eq_zero hα hn hs₁ hz₁)).2
  have hev_neg : ∀ᶠ s in 𝓝[>] s₁, s < s₂ ∧ deformedLaguerrePhi α n s < 0 := by
    filter_upwards [(eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds,
      hslope₁.eventually (gt_mem_nhds (phi_deriv_neg_at_zero hα hn hs₁)), self_mem_nhdsWithin]
      with s hss2 hsl hsgt
    rw [slope_def_field, hz₁, sub_zero, div_lt_iff₀ (sub_pos.mpr hsgt), zero_mul] at hsl
    exact ⟨hss2, hsl⟩
  obtain ⟨c₁, ⟨hc₁_lt, hc₁_neg⟩, hc₁_gt⟩ := (hev_neg.and self_mem_nhdsWithin).exists
  let S : Set ℝ := {s ∈ Set.Icc c₁ s₂ | deformedLaguerrePhi α n s = 0}
  have hS_bdd : BddBelow S := ⟨c₁, fun _ hx ↦ hx.1.1⟩
  have hS_closed : IsClosed S :=
    (hcont.mono (Set.Icc_subset_Icc (hs₁.1.le.trans hc₁_gt.le)
      hs₂.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let sStar := sInf S
  have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem ⟨s₂, ⟨hc₁_lt.le, le_rfl⟩, hz₂⟩ hS_bdd
  have hc1_lt_star : c₁ < sStar :=
    lt_of_le_of_ne hsStar_mem.1.1 (fun h ↦ hc₁_neg.ne (h.symm ▸ hsStar_mem.2))
  have hsStar_Ioo : sStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hs₁.1.trans (hc₁_gt.trans hc1_lt_star), hsStar_mem.1.2.trans_lt hs₂.2⟩
  have hslopeStar := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_deformedLaguerrePhi_of_eq_zero hα hn hsStar_Ioo hsStar_mem.2)).1
  have hev_pos : ∀ᶠ s in 𝓝[<] sStar, c₁ < s ∧ 0 < deformedLaguerrePhi α n s := by
    filter_upwards [(eventually_gt_nhds hc1_lt_star).filter_mono nhdsWithin_le_nhds,
      hslopeStar.eventually (gt_mem_nhds (phi_deriv_neg_at_zero hα hn hsStar_Ioo)),
      self_mem_nhdsWithin] with s hcs hsl hslt
    rw [slope_def_field, hsStar_mem.2, sub_zero, div_lt_iff_of_neg (sub_neg.mpr hslt),
      zero_mul] at hsl
    exact ⟨hcs, hsl⟩
  obtain ⟨t, ⟨ht_gt, ht_pos⟩, ht_lt⟩ := (hev_pos.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr_Icc, hr_zero⟩ := intermediate_value_Icc ht_gt.le (hcont.mono (Set.Icc_subset_Icc
    (hs₁.1.le.trans hc₁_gt.le) (ht_lt.le.trans (hsStar_mem.1.2.trans hs₂.2.le))))
    ⟨hc₁_neg.le, ht_pos.le⟩
  have hr_ge : sStar ≤ r :=
    csInf_le hS_bdd ⟨⟨hr_Icc.1, hr_Icc.2.trans (ht_lt.le.trans hsStar_mem.1.2)⟩, hr_zero⟩
  linarith [hr_Icc.2]

/-- `Φ` has a unique zero `s_* ∈ (0, 1)` for `-1 < α` and `5 ≤ n`. -/
theorem existsUnique_deformedLaguerrePhi_eq_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    ∃! s ∈ Set.Ioo (0 : ℝ) 1, deformedLaguerrePhi α n s = 0 := by
  have h0 := deformedLaguerrePhi_zero_pos hα hn
  have h1 := deformedLaguerrePhi_one_neg hα hn
  obtain ⟨s₀, hs₀_Icc, hs₀_zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuousOn_deformedLaguerrePhi hα n) ⟨h1.le, h0.le⟩
  have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀_Icc.1 (fun h ↦ h0.ne' (by rw [← h] at hs₀_zero; exact hs₀_zero)),
      lt_of_le_of_ne hs₀_Icc.2 (fun h ↦ h1.ne (by rw [h] at hs₀_zero; exact hs₀_zero))⟩
  refine ⟨s₀, ⟨hs₀_Ioo, hs₀_zero⟩, fun s₂ ⟨hs₂_Ioo, hs₂_zero⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_two_zeros_phi hα hn hs₂_Ioo hs₂_zero hs₀_Ioo hs₀_zero hlt
  · exact no_two_zeros_phi hα hn hs₀_Ioo hs₀_zero hs₂_Ioo hs₂_zero hgt

private lemma phi_pos_of_lt_unique_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deformedLaguerrePhi α n y = 0 → y = sStar)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < sStar) : 0 < deformedLaguerrePhi α n s := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hneg
  · exact hs_lt.ne (huniq s ⟨lt_of_le_of_ne hs0 (fun (h : 0 = s) ↦
      (deformedLaguerrePhi_zero_pos hα hn).ne' (by rw [← h] at heq; exact heq)),
      hs_lt.trans hsStar.2⟩ heq)
  · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' hs0 ((continuousOn_deformedLaguerrePhi hα n).mono
      (Set.Icc_subset_Icc le_rfl (hs_lt.le.trans hsStar.2.le)))
      ⟨hneg.le, (deformedLaguerrePhi_zero_pos hα hn).le⟩
    have heq := huniq r ⟨lt_of_le_of_ne hr.1 (fun (h : 0 = r) ↦
      (deformedLaguerrePhi_zero_pos hα hn).ne' (by rw [← h] at hrz; exact hrz)),
      hr.2.trans_lt (hs_lt.trans hsStar.2)⟩ hrz
    linarith [hr.2]

private lemma phi_neg_of_unique_zero_lt {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (huniq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deformedLaguerrePhi α n y = 0 → y = sStar)
    {s : ℝ} (hs_gt : sStar < s) (hs1 : s ≤ 1) : deformedLaguerrePhi α n s < 0 := by
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpos
  · exact hs_gt.ne' (huniq s ⟨hsStar.1.trans hs_gt, lt_of_le_of_ne hs1 (fun (h : s = 1) ↦
      (deformedLaguerrePhi_one_neg hα hn).ne (by rw [h] at heq; exact heq.symm))⟩ heq.symm)
  · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' hs1 ((continuousOn_deformedLaguerrePhi hα n).mono
      (Set.Icc_subset_Icc (hsStar.1.le.trans hs_gt.le) le_rfl))
      ⟨(deformedLaguerrePhi_one_neg hα hn).le, hpos.le⟩
    have heq := huniq r ⟨hsStar.1.trans (hs_gt.trans_le hr.1), lt_of_le_of_ne hr.2
      (fun (h : r = 1) ↦ (deformedLaguerrePhi_one_neg hα hn).ne (by rw [h] at hrz; exact hrz))⟩
      hrz
    linarith [hr.1]

private lemma phi_uniq_zero_of_mem {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1) (hphiStar : deformedLaguerrePhi α n sStar = 0)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hpy : deformedLaguerrePhi α n y = 0) : y = sStar := by
  obtain ⟨_, _, hw_uniq⟩ := existsUnique_deformedLaguerrePhi_eq_zero hα hn
  exact (hw_uniq y ⟨hy, hpy⟩).trans (hw_uniq sStar ⟨hsStar, hphiStar⟩).symm

/-- For the unique interior zero `s_* ∈ (0, 1)` of `Φ`, `G` is strictly increasing on `[0, s_*]`. -/
theorem strictMonoOn_deformedLaguerreExtremeProdS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hphiStar : deformedLaguerrePhi α n sStar = 0) :
    StrictMonoOn (deformedLaguerreExtremeProdS α n) (Set.Icc 0 sStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 sStar)
    ((continuousOn_deformedLaguerreExtremeProdS hα n).mono (Set.Icc_subset_Icc le_rfl hsStar.2.le))
    fun s hs_int ↦ ?_
  rw [interior_Icc] at hs_int
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_int.1, hs_int.2.trans hsStar.2⟩
  rw [(hasDerivAt_deformedLaguerreExtremeProdS hα hn hs).deriv]
  exact mul_pos (deformedLaguerreExtremeProdS_pos hα n hs.1.le hs.2.le)
    (div_pos (mul_pos (sub_pos.mpr (deformedLaguerreV_lt_deformedLaguerreU hα hn hs.1.le))
      (phi_pos_of_lt_unique_zero hα hn hsStar
        (fun _ ↦ phi_uniq_zero_of_mem hα hn hsStar hphiStar) hs_int.1.le hs_int.2))
      (mul_pos (deformedLaguerreDenom_pos hα (by omega) hs _)
        (deformedLaguerreDenom_pos hα (by omega) hs _)))

/-- For the unique interior zero `s_* ∈ (0, 1)` of `Φ`, `G` is strictly decreasing on `[s_*, 1]`. -/
theorem strictAntiOn_deformedLaguerreExtremeProdS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hphiStar : deformedLaguerrePhi α n sStar = 0) :
    StrictAntiOn (deformedLaguerreExtremeProdS α n) (Set.Icc sStar 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc sStar 1)
    ((continuousOn_deformedLaguerreExtremeProdS hα n).mono (Set.Icc_subset_Icc hsStar.1.le le_rfl))
    fun s hs_int ↦ ?_
  rw [interior_Icc] at hs_int
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsStar.1.trans hs_int.1, hs_int.2⟩
  rw [(hasDerivAt_deformedLaguerreExtremeProdS hα hn hs).deriv]
  exact mul_neg_of_pos_of_neg (deformedLaguerreExtremeProdS_pos hα n hs.1.le hs.2.le)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr
        (deformedLaguerreV_lt_deformedLaguerreU hα hn hs.1.le))
      (phi_neg_of_unique_zero_lt hα hn hsStar
        (fun _ ↦ phi_uniq_zero_of_mem hα hn hsStar hphiStar) hs_int.1 hs_int.2.le))
      (mul_pos (deformedLaguerreDenom_pos hα (by omega) hs _)
        (deformedLaguerreDenom_pos hα (by omega) hs _)))

/-- Endpoint reduction for `G`: if `G(0) < G(1)`, then `G(0) < G(s)` for every `s ∈ (0, 1]`. -/
theorem deformedLaguerreExtremeProdS_strict_gt_zero_of_endpoint_lt {α : ℝ} (hα : -1 < α)
    {n : ℕ} (hn : 5 ≤ n)
    (hend : deformedLaguerreExtremeProdS α n 0 < deformedLaguerreExtremeProdS α n 1) :
    ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      deformedLaguerreExtremeProdS α n 0 < deformedLaguerreExtremeProdS α n s := by
  obtain ⟨sStar, ⟨hsStar, hphiStar⟩, -⟩ := existsUnique_deformedLaguerrePhi_eq_zero hα hn
  have hmono := strictMonoOn_deformedLaguerreExtremeProdS hα hn hsStar hphiStar
  have hanti := strictAntiOn_deformedLaguerreExtremeProdS hα hn hsStar hphiStar
  intro s hs
  rcases le_or_gt s sStar with hle | hgt
  · exact hmono ⟨le_rfl, hsStar.1.le⟩ ⟨hs.1.le, hle⟩ hs.1
  · exact hend.trans_le (hanti.antitoneOn ⟨hgt.le, hs.2⟩ ⟨hsStar.2.le, le_rfl⟩ hs.2)

/-- For the unique interior zero `s_* ∈ (0, 1)` of `Φ`, `g_{n,α}` is strictly increasing on
`[0, √s_*]`. -/
theorem strictMonoOn_deformedLaguerreExtremeProd {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hphiStar : deformedLaguerrePhi α n sStar = 0) :
    StrictMonoOn (deformedLaguerreExtremeProd α n) (Set.Icc 0 (Real.sqrt sStar)) :=
  fun t₁ ht₁ t₂ ht₂ ht ↦ (strictMonoOn_deformedLaguerreExtremeProdS hα hn hsStar hphiStar)
    ⟨sq_nonneg t₁, (pow_le_pow_left₀ ht₁.1 ht₁.2 2).trans_eq (Real.sq_sqrt hsStar.1.le)⟩
    ⟨sq_nonneg t₂, (pow_le_pow_left₀ ht₂.1 ht₂.2 2).trans_eq (Real.sq_sqrt hsStar.1.le)⟩
    (pow_lt_pow_left₀ ht ht₁.1 two_ne_zero)

/-- For the unique interior zero `s_* ∈ (0, 1)` of `Φ`, `g_{n,α}` is strictly decreasing on
`[√s_*, 1]`. -/
theorem strictAntiOn_deformedLaguerreExtremeProd {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hphiStar : deformedLaguerrePhi α n sStar = 0) :
    StrictAntiOn (deformedLaguerreExtremeProd α n) (Set.Icc (Real.sqrt sStar) 1) :=
  fun t₁ ht₁ t₂ ht₂ ht ↦ (strictAntiOn_deformedLaguerreExtremeProdS hα hn hsStar hphiStar)
    ⟨(Real.sq_sqrt hsStar.1.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht₁.1 2),
      by nlinarith [ht₁.2, (Real.sqrt_nonneg sStar).trans ht₁.1]⟩
    ⟨(Real.sq_sqrt hsStar.1.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht₂.1 2),
      by nlinarith [ht₂.2, (Real.sqrt_nonneg sStar).trans ht₂.1]⟩
    (pow_lt_pow_left₀ ht ((Real.sqrt_nonneg sStar).trans ht₁.1) two_ne_zero)

/-- Unimodality of the deformed extreme Laguerre zero product: for `-1 < α` and `5 ≤ n`, there
exists a unique turning point `t_* ∈ (0, 1)` such that `g_{n,α}` is strictly increasing on
`[0, t_*]` and strictly decreasing on `[t_*, 1]`. -/
theorem existsUnique_deformedLaguerreExtremeProd_turning_point {α : ℝ} (hα : -1 < α)
    {n : ℕ} (hn : 5 ≤ n) :
    ∃! tStar ∈ Set.Ioo (0 : ℝ) 1,
      StrictMonoOn (deformedLaguerreExtremeProd α n) (Set.Icc 0 tStar) ∧
        StrictAntiOn (deformedLaguerreExtremeProd α n) (Set.Icc tStar 1) := by
  obtain ⟨sStar, ⟨hsStar, hphiStar⟩, -⟩ := existsUnique_deformedLaguerrePhi_eq_zero hα hn
  have htStar_Ioo : Real.sqrt sStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hsStar.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hsStar.2)⟩
  have hm₁ := strictMonoOn_deformedLaguerreExtremeProd hα hn hsStar hphiStar
  have ha₁ := strictAntiOn_deformedLaguerreExtremeProd hα hn hsStar hphiStar
  refine ⟨Real.sqrt sStar, ⟨htStar_Ioo, hm₁, ha₁⟩, fun t₂ ⟨ht₂_Ioo, hm₂, ha₂⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_asymm (hm₁ ⟨ht₂_Ioo.1.le, hlt.le⟩ ⟨htStar_Ioo.1.le, le_rfl⟩ hlt)
      (ha₂ ⟨le_rfl, ht₂_Ioo.2.le⟩ ⟨hlt.le, htStar_Ioo.2.le⟩ hlt)
  · exact lt_asymm (hm₂ ⟨htStar_Ioo.1.le, hgt.le⟩ ⟨ht₂_Ioo.1.le, le_rfl⟩ hgt)
      (ha₁ ⟨le_rfl, htStar_Ioo.2.le⟩ ⟨hgt.le, ht₂_Ioo.2.le⟩ hgt)

/-- Endpoint reduction for `g_{n,α}`: if `g_{n,α}(0) < g_{n,α}(1)`, then
`g_{n,α}(0) < g_{n,α}(t)` for every `t ∈ (0, 1]`. -/
theorem deformedLaguerreExtremeProd_strict_gt_zero_of_endpoint_lt {α : ℝ} (hα : -1 < α)
    {n : ℕ} (hn : 5 ≤ n)
    (hend : deformedLaguerreExtremeProd α n 0 < deformedLaguerreExtremeProd α n 1) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      deformedLaguerreExtremeProd α n 0 < deformedLaguerreExtremeProd α n t := fun t ht ↦ by
  rw [deformedLaguerreExtremeProd_def, deformedLaguerreExtremeProd_def, zero_pow two_ne_zero]
  exact deformedLaguerreExtremeProdS_strict_gt_zero_of_endpoint_lt hα hn
    (by simpa [deformedLaguerreExtremeProd_def] using hend) (t ^ 2)
    ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩

/-- Strict endpoint lower bound for the deformed extreme Laguerre zero product: for every
`-1 < α`, `5 ≤ n`, and `0 < t ≤ 1`, `g_{n,α}(0) < g_{n,α}(t)`. -/
theorem deformedLaguerreExtremeProd_zero_lt {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    deformedLaguerreExtremeProd α n 0 < deformedLaguerreExtremeProd α n t := by
  refine deformedLaguerreExtremeProd_strict_gt_zero_of_endpoint_lt hα hn ?_ t ht
  rw [deformedLaguerreExtremeProd_zero hα hn, deformedLaguerreExtremeProd_one hα n]
  simpa only [Nat.add_sub_cancel] using
    laguerreExtremeZeroProduct_lt_succ hα (m := n + 1) (by omega)

end Papers.arxiv_2609_08480
