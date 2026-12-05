module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.ModelBSetup
public import Papers.arxiv_2604_21770.ModelBBoundary

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Model B Center-Manifold `B₁` (`α = β`) and Boundary Equilibria (`B₂`, `B₃`, `B₅`)

Non-hyperbolic threshold Lyapunov stability of `B₁ = (0, 1)` at `α = β`, together with the
analysis of `B₂`, `B₃`, `B₅`, and the `B₃` collapse erratum for Model B (`vfB w α β`) in
Section 3.1.2 and Table 1 of Halder et al. (`arXiv:2604.21770v2`).

## Main declarations

* `isLyapunovStableIn_vfB_ptB1_of_eq`
* `ptB2_mem_physicalDomain`, `vfB_ptB2`, `decelerationParam_ptB2`, `eval_charpoly_jacB_ptB2`,
  `not_isLyapunovStableIn_vfB_ptB2`, `not_isLyapunovStable_vfB_ptB2`
* `ptB3_mem_physicalDomain`, `vfB_ptB3`, `eval_charpoly_jacB_ptB3`,
  `not_isLyapunovStableIn_vfB_ptB3`, `not_isLyapunovStable_vfB_ptB3`,
  `tendsto_decelerationParam_ptB3`, `ptB3_collapse_erratum_of_eq`
* `ptB5_mem_physicalDomain`, `vfB_ptB5`, `decelerationParam_ptB5`, `eval_charpoly_jacB_ptB5`,
  `not_isLyapunovStableIn_vfB_ptB5`, `not_isLyapunovStable_vfB_ptB5`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.1.2 (lines 545–655) and Table 1 (lines 1297–1320).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### Center-Manifold `B₁` (`α = β`) and Critical Points `B₂`, `B₃`, `B₅` -/

/-- For `α = β > 0` and `0 ≤ w`, `B₁ = (0, 1)` remains Lyapunov stable in `physicalDomain`
(resolving the zero eigenvalue via `V(x, z) = x + (6 (2 + w) / α) (1 - z)`). -/
theorem isLyapunovStableIn_vfB_ptB1_of_eq {w α β : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hαβ : α = β) :
    ODE.IsLyapunovStableIn (vfB w α β) physicalDomain ptB1 := by
  subst hαβ
  let k : ℝ := 6 * (2 + w) / α
  let ε₀ : ℝ := 1 / (w + 3)
  let r₀ : ℝ := 1 / ((w + 3) * (w + 2) * (1 + 2 * w))
  have hk : 0 < k := div_pos (by linarith) hα
  have hε₀_pos : 0 < ε₀ := div_pos one_pos (by linarith)
  have hr₀ : 0 < r₀ := div_pos one_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hr₀_le_ε₀ : r₀ ≤ ε₀ := by
    have hden : w + 3 ≤ (w + 3) * (w + 2) * (1 + 2 * w) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) (by nlinarith)
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) hden
  let V : ℝ × ℝ → ℝ := fun q ↦ q.1 + k * (1 - q.2)
  let V' : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + (-k) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine isLyapunovStableIn_of_lyapunov_on (V := V) (V' := fun _ ↦ V') hr₀ (vfB_ptB1 w α α)
    ptB1_mem_physicalDomain
    (fun T _ x hx hxS t ht ↦ vfB_mem_physicalDomain_of_local hα.le hxS (hx.apply_zero ▸ hx) t ht)
    (by simp [V, ptB1_apply]) (Continuous.continuousAt (by fun_prop))
    (fun ε hε ↦ ⟨min 1 k * ε, mul_pos (lt_min one_pos hk) hε.1, fun y hy hnorm ↦ ?_⟩)
    (fun y hy ↦ ?_)
  · have hy_in := mem_physicalDomain_iff.mp hy
    have hu : 0 ≤ y.1 := hy_in.1.1
    have hv : 0 ≤ 1 - y.2 := sub_nonneg.mpr hy_in.2.2
    have hmax : max y.1 (1 - y.2) = ε := by
      rw [← hnorm, ptB1_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        Real.norm_eq_abs, sub_zero, abs_of_nonneg hu, abs_sub_comm, abs_of_nonneg hv]
    have hm1 : min 1 k ≤ 1 := min_le_left _ _
    have hmk : min 1 k ≤ k := min_le_right _ _
    have hmin_nn : 0 ≤ min 1 k := (lt_min one_pos hk).le
    have hle : min 1 k * ε ≤ y.1 + k * (1 - y.2) := by
      rw [← hmax]
      rcases max_cases y.1 (1 - y.2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · nlinarith
      · nlinarith
    exact hle
  · have hV_deriv : HasFDerivAt V V' y := by
      have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)
      have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)
      have h1z := ((hasFDerivAt_const (1 : ℝ) y).sub hz).const_mul k
      refine (hx.add h1z).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ ?_)
      simp [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
    refine ⟨hV_deriv, ?_⟩
    have hy_in := mem_physicalDomain_iff.mp hy.2
    have hball : max |y.1 - 0| |y.2 - 1| < r₀ := by
      simpa [ptB1_apply, Prod.norm_def] using mem_ball_iff_norm.mp hy.1
    let u : ℝ := y.1
    let v : ℝ := 1 - y.2
    have hu_nn : 0 ≤ u := hy_in.1.1
    have hv_nn : 0 ≤ v := sub_nonneg.mpr hy_in.2.2
    have hu_lt : u < r₀ := by
      have : |y.1 - 0| < r₀ := (le_max_left _ _).trans_lt hball
      simpa [u, abs_of_nonneg hu_nn] using this
    have hv_lt : v < r₀ := by
      have : |y.2 - 1| < r₀ := (le_max_right _ _).trans_lt hball
      rwa [abs_sub_comm, abs_of_nonneg hv_nn] at this
    have h1v_nn : 0 ≤ 1 - v := by dsimp [v]; linarith [hy_in.2.1]
    have h1v_le : 1 - v ≤ 1 := by linarith
    have hid : V' (vfB w α α y) =
        -((α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2) / α +
          (α - 3 * w) * u ^ 2 * v - 3 * (2 + w) * (2 - v) * u * v ^ 2 +
          (9 * (2 + w) / α) * v ^ 2 * ((1 + w) * v + w * u * (1 - v)) := by
      simp only [V', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, vfB_apply]
      dsimp [u, v, k]
      field_simp [hα.ne']
      ring
    have hquad_id : (1 - ε₀) * (((α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2) -
        ε₀ * (α ^ 2 * u ^ 2 + 9 * (w + 1) * v ^ 2)) =
        ((1 - ε₀) * α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * ε₀ ^ 2 * v ^ 2 := by
      dsimp [ε₀]
      field_simp [show w + 3 ≠ 0 by linarith]
      ring
    have h1ε_pos : 0 < 1 - ε₀ := by
      have : ε₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hquad_ge : ε₀ * (α ^ 2 * u ^ 2 + 9 * (w + 1) * v ^ 2) ≤
        (α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2 := by
      have hpos_rhs : 0 ≤ ((1 - ε₀) * α * u - 3 * (w + 1) * v) ^ 2 +
          9 * (w + 1) * ε₀ ^ 2 * v ^ 2 := by positivity
      nlinarith [hquad_id]
    have hmain_le : -((α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2) / α ≤
        -(ε₀ * α) * u ^ 2 - (9 * ε₀ * (w + 1) / α) * v ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hquad_ge hα.le
      have hsimp : ε₀ * (α ^ 2 * u ^ 2 + 9 * (w + 1) * v ^ 2) / α =
          (ε₀ * α) * u ^ 2 + (9 * ε₀ * (w + 1) / α) * v ^ 2 := by
        field_simp [hα.ne']
      calc -((α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2) / α
          = -(((α * u - 3 * (w + 1) * v) ^ 2 + 9 * (w + 1) * v ^ 2) / α) := neg_div _ _
        _ ≤ -((ε₀ * α) * u ^ 2 + (9 * ε₀ * (w + 1) / α) * v ^ 2) :=
            neg_le_neg (hsimp ▸ hdiv)
        _ = -(ε₀ * α) * u ^ 2 - (9 * ε₀ * (w + 1) / α) * v ^ 2 := by ring
    have hu2v : (α - 3 * w) * u ^ 2 * v ≤ (ε₀ * α) * u ^ 2 := by
      have hαw : α - 3 * w ≤ α := by linarith
      have h1 : (α - 3 * w) * u ^ 2 * v ≤ α * u ^ 2 * r₀ := by
        calc (α - 3 * w) * u ^ 2 * v
            ≤ α * u ^ 2 * v := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hαw (sq_nonneg u)) hv_nn
          _ ≤ α * u ^ 2 * r₀ := mul_le_mul_of_nonneg_left hv_lt.le
              (mul_nonneg hα.le (sq_nonneg u))
      have h2 : α * u ^ 2 * r₀ ≤ (ε₀ * α) * u ^ 2 := by
        rw [show α * u ^ 2 * r₀ = (α * u ^ 2) * r₀ by ring,
          show (ε₀ * α) * u ^ 2 = (α * u ^ 2) * ε₀ by ring]
        exact mul_le_mul_of_nonneg_left hr₀_le_ε₀ (mul_nonneg hα.le (sq_nonneg u))
      exact h1.trans h2
    have hpos_uv2 : 0 ≤ 3 * (2 + w) * (2 - v) * u * v ^ 2 := by
      have hv_le1 : v ≤ 1 := sub_le_self 1 hy_in.2.1
      have h2v : 0 ≤ 2 - v := by linarith
      positivity
    have hv3_bd : (9 * (2 + w) / α) * v ^ 2 * ((1 + w) * v + w * u * (1 - v)) ≤
        (9 * ε₀ * (w + 1) / α) * v ^ 2 := by
      have hwu : w * u * (1 - v) ≤ w * r₀ := by
        calc w * u * (1 - v)
            ≤ w * u * 1 := mul_le_mul_of_nonneg_left h1v_le (mul_nonneg hw hu_nn)
          _ ≤ w * r₀ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hu_lt.le hw
      have h1w : (1 + w) * v ≤ (1 + w) * r₀ :=
        mul_le_mul_of_nonneg_left hv_lt.le (by linarith)
      have hlin : (1 + w) * v + w * u * (1 - v) ≤ (1 + 2 * w) * r₀ := by linarith
      have hcoef : 0 ≤ (9 * (2 + w) / α) * v ^ 2 := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hlin hcoef
      have hmul_eq : (9 * (2 + w) / α) * v ^ 2 * ((1 + 2 * w) * r₀) = (9 * ε₀ / α) * v ^ 2 := by
        dsimp [r₀, ε₀]
        field_simp [hα.ne', show w + 3 ≠ 0 by linarith, show w + 2 ≠ 0 by linarith,
          show 1 + 2 * w ≠ 0 by linarith]
        ring
      have hw1 : (9 * ε₀ / α) * v ^ 2 ≤ (9 * ε₀ * (w + 1) / α) * v ^ 2 := by
        have h9 : 0 ≤ (9 * ε₀ / α) * v ^ 2 := by positivity
        calc (9 * ε₀ / α) * v ^ 2
            = ((9 * ε₀ / α) * v ^ 2) * 1 := (mul_one _).symm
          _ ≤ ((9 * ε₀ / α) * v ^ 2) * (w + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) h9
          _ = (9 * ε₀ * (w + 1) / α) * v ^ 2 := by ring
      linarith
    rw [hid]; linarith

/-- `B₂ = (1, 0)` belongs to `physicalDomain` and is an equilibrium of `vfB w α β`. -/
theorem ptB2_mem_physicalDomain : ptB2 ∈ physicalDomain := by
  simp [ptB2_apply, mem_physicalDomain_iff]

/-- `B₂ = (1, 0)` is an equilibrium of `vfB w α β`. -/
theorem vfB_ptB2 (w α β : ℝ) : vfB w α β ptB2 = 0 := by
  simp [vfB_apply, ptB2_apply]

/-- Deceleration parameter at `B₂`: `q = 1 / 2`. -/
theorem decelerationParam_ptB2 (w α : ℝ) :
    decelerationParam w α ptB2.1 ptB2.2 = 1 / 2 := by
  simp [ptB2_apply]

/-- Eigenvalues of `jacB` at `B₂` are `-3 w` and `3 / 2`. -/
theorem eval_charpoly_jacB_ptB2 (w α β : ℝ) (μ : ℂ) :
    ((jacB w α β ptB2).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  have hM : jacB w α β ptB2 = mat2 (-3 * w) (-β) 0 (3 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB2_apply]; ring
  rw [hM]
  exact eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by simp [mat2_trace]) (by simp [mat2_det]) μ

/-- `B₂` is unstable in `physicalDomain` (and unconstrainedly unstable) for all parameters. -/
theorem not_isLyapunovStableIn_vfB_ptB2 {w α β : ℝ} :
    ¬ ODE.IsLyapunovStableIn (vfB w α β) physicalDomain ptB2 := by
  rw [ptB2_apply]
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfB w α β) (vfB_snd w α β)
    ⟨zero_le_one, le_rfl⟩ (by rw [sub_self, mul_zero, add_zero]; exact zero_lt_one)

/-- Unconstrained instability at `B₂` for all parameters. -/
theorem not_isLyapunovStable_vfB_ptB2 {w α β : ℝ} :
    ¬ ODE.IsLyapunovStable (vfB w α β) ptB2 :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn ptB2_mem_physicalDomain
    not_isLyapunovStableIn_vfB_ptB2

/-- `B₃ = (1 - β / α, 1)` belongs to `physicalDomain` whenever `0 < α`, `0 ≤ β`, and `β ≤ α`. -/
theorem ptB3_mem_physicalDomain {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) :
    ptB3 α β ∈ physicalDomain := by
  rw [ptB3_apply, mem_physicalDomain_iff]
  have h1 : 0 ≤ β / α := div_nonneg hβ hα.le
  have h2 : β / α ≤ 1 := (div_le_one hα).mpr hβα
  exact ⟨⟨by linarith, by linarith⟩, zero_le_one, le_rfl⟩

/-- `B₃` is an equilibrium of `vfB w α β` whenever `α ≠ 0`. -/
theorem vfB_ptB3 (w : ℝ) {α β : ℝ} (hα : α ≠ 0) : vfB w α β (ptB3 α β) = 0 := by
  ext
  · simp only [vfB_apply, ptB3_apply, Prod.fst_zero]; field_simp [hα]; ring
  · simp only [vfB_apply, ptB3_apply, Prod.snd_zero]; ring

/-- Eigenvalues of `jacB` at `B₃` are `β - α` and `(α - β) / 2`. -/
theorem eval_charpoly_jacB_ptB3 (w : ℝ) {α β : ℝ} (hα : α ≠ 0) (μ : ℂ) :
    ((jacB w α β (ptB3 α β)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((β - α : ℝ) : ℂ) ∨ μ = (((α - β) / 2 : ℝ) : ℂ) := by
  have hM : jacB w α β (ptB3 α β) =
      mat2 (β - α) (-β * (1 - β / α) + (1 - β / α) * (β / α) * (α - 3 * w)) 0
        ((α - β) / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB3_apply] <;>
      field_simp [hα] <;> ring
  rw [hM]
  exact eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by simp [mat2_trace]) (by simp [mat2_det]) μ

/-- For `0 ≤ β < α`, `B₃` is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfB_ptB3 {w α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ¬ ODE.IsLyapunovStableIn (vfB w α β) physicalDomain (ptB3 α β) := by
  have hα : 0 < α := by linarith
  have hmem : 1 - β / α ∈ Icc 0 1 := by
    have h := (mem_physicalDomain_iff.mp (ptB3_mem_physicalDomain hα hβ hβα.le)).1
    rw [ptB3_apply] at h
    exact mem_Icc.mpr h
  have hpos : 0 < α * (1 - β / α) := by
    rw [show α * (1 - β / α) = α - β by field_simp [hα.ne']]; linarith
  rw [ptB3_apply]
  exact not_isLyapunovStableIn_of_one_sub_z_pos (contDiff_vfB w α β)
    (vfB_snd w α β) hmem hpos

/-- For `β < α` (`α ≠ 0`), `B₃` is an unconstrained saddle (`det < 0`), hence not Lyapunov
stable. -/
theorem not_isLyapunovStable_vfB_ptB3 {w α β : ℝ} (hα : α ≠ 0) (hβα : β < α) :
    ¬ ODE.IsLyapunovStable (vfB w α β) (ptB3 α β) := by
  have hM : (jacB w α β (ptB3 α β)).det = -(α - β) ^ 2 / 2 := by
    rw [Matrix.det_fin_two]
    simp only [jacB_apply, ptB3_apply, mat2_00, mat2_01, mat2_10, mat2_11]
    field_simp [hα]; ring
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfB_ptB3 w hα)
    (contDiff_vfB w α β).contDiffAt (hasFDerivAt_vfB w α β (ptB3 α β))
    (by rw [hM]; nlinarith [sq_pos_of_pos (sub_pos.mpr hβα)])

/-- For `0 < β < α`, `q → -∞` at `B₃` along `{p | p.2 < 1}`. -/
theorem tendsto_decelerationParam_ptB3 {w α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (ptB3 α β)) atBot := by
  have hα : 0 < α := by linarith
  have hx : 0 < 1 - β / α := sub_pos.mpr ((div_lt_one hα).mpr hβα)
  rw [ptB3_apply]
  exact tendsto_decelerationParam_at_one_pos hα hx

private lemma not_tendsto_atBot_decelerationParam_at_zero_one {w α : ℝ} :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) atBot := by
  intro hbot
  have h1 : Tendsto (fun t : ℝ ↦ (t ^ 2, 1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t ^ 2, 1 - t)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine ⟨⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩, ?_⟩
      dsimp only; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlim1 : Tendsto (fun t : ℝ ↦ decelerationParam w α (t ^ 2) (1 - t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 + 3 * w) / 2)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 3 * w * (1 - t ^ 2) - α * t * (1 - t)) / 2) 0 :=
      Continuous.continuousAt (by fun_prop)
    have ht0 : Tendsto (fun t : ℝ ↦ (1 + 3 * w * (1 - t ^ 2) - α * t * (1 - t)) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 3 * w) / 2)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [decelerationParam_apply]
    have h1t : 1 - (1 - t) = t := by ring
    rw [h1t]; field_simp [ht.1.ne']
  have hcomp : Tendsto (fun t : ℝ ↦ decelerationParam w α (t ^ 2) (1 - t)) (𝓝[>] (0 : ℝ)) atBot :=
    hbot.comp h1
  have hle := tendsto_atBot.mp hcomp ((1 + 3 * w) / 2 - 1)
  have hgt := hlim1.eventually
    (Ioi_mem_nhds (by linarith : (1 + 3 * w) / 2 - 1 / 2 < (1 + 3 * w) / 2))
  obtain ⟨t, ht1, ht2⟩ := (hle.and hgt).exists
  linarith

/-- **Table 1 erratum (`B₃` at `α = β`)**: when `α = β > 0`, `ptB3 α α` collapses to
`ptB1 = (0, 1)`, so `Ω_dm = 0`, `decelerationParam` has no finite limit and does not tend to `-∞`
along the interior (refuting Table 1's `q → -∞` at `α = β`), while `B₃ = B₁` is Lyapunov stable
in `physicalDomain`. -/
theorem ptB3_collapse_erratum_of_eq {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    ptB3 α α = ptB1 ∧ (ptB3 α α).1 = 0 ∧
      (∀ L : ℝ, ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
        (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (ptB3 α α)) (𝓝 L)) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
        (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (ptB3 α α)) atBot ∧
      ODE.IsLyapunovStableIn (vfB w α α) physicalDomain (ptB3 α α) := by
  have heq : ptB3 α α = ptB1 := by simp [ptB3_apply, ptB1_apply, div_self hα.ne']
  refine ⟨heq, by rw [heq, ptB1_apply], ?_, ?_, ?_⟩
  · intro L; rw [heq]; exact not_tendsto_decelerationParam_ptB1 hα L
  · rw [heq, ptB1_apply]; exact not_tendsto_atBot_decelerationParam_at_zero_one
  · rw [heq]; exact isLyapunovStableIn_vfB_ptB1_of_eq hα hw rfl

/-- `B₅(x_c) = (x_c, 0)` belongs to `physicalDomain` for `x_c ∈ [0, 1]` and is an equilibrium
when `w = 0`. -/
theorem ptB5_mem_physicalDomain {xc : ℝ} (hxc : xc ∈ Icc 0 1) : ptB5 xc ∈ physicalDomain := by
  simp only [ptB5_apply, mem_physicalDomain_iff]
  exact ⟨hxc, le_rfl, zero_le_one⟩

/-- `B₅(x_c) = (x_c, 0)` is an equilibrium of `vfB 0 α β`. -/
theorem vfB_ptB5 (α β xc : ℝ) : vfB 0 α β (ptB5 xc) = 0 := by
  simp [vfB_apply, ptB5_apply]

/-- Deceleration parameter at `B₅(x_c)` (`w = 0`): `q = 1 / 2`. -/
theorem decelerationParam_ptB5 (α xc : ℝ) :
    decelerationParam 0 α (ptB5 xc).1 (ptB5 xc).2 = 1 / 2 := by
  simp [ptB5_apply]

/-- Eigenvalues of `jacB` at `B₅(x_c)` (`w = 0`) are `3 / 2` and `0`. -/
theorem eval_charpoly_jacB_ptB5 (α β xc : ℝ) (μ : ℂ) :
    ((jacB 0 α β (ptB5 xc)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 / 2 : ℝ) : ℂ) ∨ μ = 0 := by
  have hM : jacB 0 α β (ptB5 xc) = mat2 0 (-β * xc + xc * (1 - xc) * α) 0 (3 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacB_apply, ptB5_apply]
  rw [hM]
  exact eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by simp [mat2_trace]) (by simp [mat2_det]) μ

/-- `B₅(x_c)` is unstable in `physicalDomain` (and unconstrainedly) for every `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStableIn_vfB_ptB5 {α β xc : ℝ} (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (vfB 0 α β) physicalDomain (ptB5 xc) := by
  rw [ptB5_apply]
  exact not_isLyapunovStableIn_of_z_pos (contDiff_vfB 0 α β) (vfB_snd 0 α β)
    hxc (by norm_num)

/-- Unconstrained instability at `B₅(x_c)` for every `x_c ∈ [0, 1]`. -/
theorem not_isLyapunovStable_vfB_ptB5 {α β xc : ℝ} (hxc : xc ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStable (vfB 0 α β) (ptB5 xc) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (ptB5_mem_physicalDomain hxc)
    (not_isLyapunovStableIn_vfB_ptB5 hxc)

end Papers.arxiv_2604_21770
