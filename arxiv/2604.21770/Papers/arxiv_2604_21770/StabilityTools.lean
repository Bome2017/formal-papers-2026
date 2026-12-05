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

public import Papers.arxiv_2604_21770.Defs
public import PaperLib.Analysis.ODE.Chetaev
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shared Planar ODE Smoothness, Invariance, and Stability Helpers

Reusable analytical infrastructure shared across Models A–F of `arXiv:2604.21770v2`:

* `mat2` `2 × 2` Jacobian constructor, `hasFDerivAt_prod_of_clm`, `hasFDerivAt_regZ`,
  and `ContDiff ℝ 1` / `LocallyLipschitzOn` lemmas for `regZ` and planar vector fields.
* Boundary invariance via `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc` (universal
  `z ∈ [0, 1]` invariance for `regZ`), Gronwall barrier `le_bound_of_hasDerivWithinAt_le_mul_sub`,
  collar rectangle trap `nonneg_trap_rectangle`, and
  `isGlobalForwardODESol_of_physicalDomain_trap`.
* Local asymptotic / Lyapunov stability and instability lemmas (`not_isLyapunovStableIn_of_z_pos`,
  `not_isLyapunovStableIn_of_one_sub_z_pos`, `not_isLyapunovStableIn_of_x_pos`,
  `not_isLyapunovStableIn_of_one_sub_x_neg`, `not_isLyapunovStableIn_of_logistic_z_one`,
  `not_isLyapunovStableIn_of_quadratic_wedge`, `isLyapunovStableIn_of_lyapunov_on`), local exit
  `local_exit_from_physicalDomain_of_drift`, and quadratic characteristic root bridge
  `eval_charpoly_finTwo_eq_iff_of_sum_prod`.

## Main declarations

* `mat2`, `hasFDerivAt_prod_of_clm`, `hasFDerivAt_regZ`, `locallyLipschitzOn_of_contDiff`
* `z_mem_Icc_of_regZ`, `le_bound_of_hasDerivWithinAt_le_mul_sub`, `nonneg_trap_rectangle`
* `isLyapunovStableIn_of_lyapunov_on`, `not_isLyapunovStableIn_of_z_pos`,
  `not_isLyapunovStableIn_of_one_sub_z_pos`, `not_isLyapunovStableIn_of_logistic_z_one`,
  `not_isLyapunovStableIn_of_quadratic_wedge`, `local_exit_from_physicalDomain_of_drift`

## Source correspondence

- Analytical ODE machinery supporting Sec. 3 and Appendix Tables
  1–3 of `Matter_Creation+interaction.tex`.

## Formalization notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2604_21770

/-! ### 1. Matrix Constructor and Fréchet Derivatives -/

/-- Explicit `2 × 2` real matrix `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

theorem mat2_def (a b c d : ℝ) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by rfl

@[simp] theorem mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := by simp [mat2_def]
@[simp] theorem mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := by simp [mat2_def]
@[simp] theorem mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := by simp [mat2_def]
@[simp] theorem mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := by simp [mat2_def]

theorem mat2_trace (a b c d : ℝ) : (mat2 a b c d).trace = a + d := by
  simp [Matrix.trace_fin_two]

theorem mat2_det (a b c d : ℝ) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Builds `HasFDerivAt (fun q ↦ (f₁ q, f₂ q)) (ODE.prodMatrixCLM (mat2 a b c d)) p` from
component Fréchet derivatives in the `fst` and `snd` coordinates. -/
theorem hasFDerivAt_prod_of_clm {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b c d : ℝ}
    (hf₁ : HasFDerivAt f₁
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hf₂ : HasFDerivAt f₂
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    HasFDerivAt (fun q ↦ (f₁ q, f₂ q)) (ODE.prodMatrixCLM (mat2 a b c d)) p := by
  convert hf₁.prodMk hf₂ using 1
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp [ODE.prodMatrixCLM_apply]

/-- Exact Fréchet derivative of `regZ w α` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_regZ (w α : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (regZ w α)
      (((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (3 / 2) * q.2 * (1 - q.2))
      (((3 / 2) * (1 - 2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hz.const_mul (3 / 2)).mul ((hasFDerivAt_const (1 : ℝ) p).sub hz) using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3)
      ((-w * (1 - p.2) - α * p.2 / 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(1 + w * (1 - p.1)) - α * p.1 / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := ((hasFDerivAt_const (1 : ℝ) p).add
      (((hasFDerivAt_const (1 : ℝ) p).sub hx).const_mul w)).mul
      ((hasFDerivAt_const (1 : ℝ) p).sub hz)
    have hb := ((hx.const_mul α).mul hz).const_mul (1 / 3 : ℝ)
    have h2fun :
        (fun q : ℝ × ℝ ↦ (1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3) =
          fun q ↦ (1 + w * (1 - q.1)) * (1 - q.2) - (1 / 3 : ℝ) * (α * q.1 * q.2) := by
      ext q; ring
    rw [h2fun]
    convert ha.sub hb using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hreg : regZ w α =
      fun q : ℝ × ℝ ↦ ((3 / 2) * q.2 * (1 - q.2)) *
        ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3) := by
    ext q; simp [regZ_apply]
  rw [hreg]
  convert h1.mul h2 using 1
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp; ring

/-- `regZ w α` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_regZ (w α : ℝ) : ContDiff ℝ 1 (regZ w α) := by
  have hreg : regZ w α =
      fun q : ℝ × ℝ ↦ (3 / 2) * q.2 * (1 - q.2) *
        ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3) := by
    ext q; simp [regZ_apply]
  rw [hreg]; fun_prop

/-- Every `C¹` planar vector field is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_of_contDiff {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitzOn univ f :=
  hf.locallyLipschitz.locallyLipschitzOn

/-- Complex characteristic roots of any `2 × 2` real matrix from sum and product. -/
theorem eval_charpoly_finTwo_eq_iff_of_sum_prod {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r₁ r₂ : ℂ} (hsum : r₁ + r₂ = (M.trace : ℂ)) (hprod : r₁ * r₂ = (M.det : ℂ)) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = r₁ ∨ μ = r₂ := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - r₁) * (μ - r₂) by
      rw [← hsum, ← hprod]; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### 2. Boundary Invariance and Rectangle Traps -/

/-- Any scalar `u` obeying `u' = g * u` on `[0, T]` with continuous `g` preserves `0 ≤ u 0`. -/
theorem nonneg_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : 0 ≤ u 0) : ∀ t ∈ Icc 0 T, 0 ≤ u t := fun t ht ↦ by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hu_contT : ContinuousOn u (Icc 0 T) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) := hu_contT.mono (Icc_subset_Icc_right ht.2)
  let S₀ : Set ℝ := {s ∈ Icc 0 t | 0 ≤ u s}
  have hS₀_closed : IsClosed S₀ :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₀ : ℝ := sSup S₀
  have ht₀_mem : t₀ ∈ S₀ :=
    hS₀_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hu0⟩ ⟨t, fun _ h ↦ h.1.2⟩
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h0 ↦ by
    have : 0 ≤ u t := h0 ▸ ht₀_mem.2; linarith
  have hle0 : ∀ s ∈ Ico t₀ t, u s ≤ 0 := fun s hs ↦ by
    by_cases hst : s = t₀
    · have hcont : ContinuousWithinAt u (Ioc t₀ t) t₀ :=
        (hu_cont t₀ ht₀_mem.1).mono fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩
      have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
      exact hst ▸ le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ by
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hr.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
          ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, hgt.le⟩))
    · by_contra hgt; push Not at hgt
      exact not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst))
        (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩, hgt.le⟩)
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun r ↦ -u r) (V' := fun r ↦ -(g r * u r)) (lam := -C)
    (hu_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1)).neg
    (fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨ht₀_mem.1.1.trans hs.1, hs.2.le.trans ht.2⟩
      have hsub : Icc s T ∈ 𝓝[Ici s] s := mem_of_superset
        (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds (hs.2.trans_le ht.2)))
        fun _ hr ↦ ⟨hr.1, hr.2.le⟩
      exact (((hu s hsT).mono (Icc_subset_Icc_left hsT.1)).mono_of_mem_nhdsWithin hsub).neg)
    (fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨ht₀_mem.1.1.trans hs.1, hs.2.le.trans ht.2⟩
      have hg_le : g s ≤ C := (le_abs_self (g s)).trans (hC s hsT)
      have hnu : 0 ≤ -u s := neg_nonneg.mpr (hle0 s hs)
      nlinarith [mul_le_mul_of_nonneg_right hg_le hnu])
    ⟨ht₀_lt.le, le_rfl⟩
  have hmul : -u t₀ * Real.exp (-(-C * (t - t₀))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₀_mem.2) (Real.exp_pos _).le
  linarith

/-- For any vector field with second component `regZ w α`, any local forward solution starting
with `z 0 ∈ [0, 1]` maintains `z t ∈ [0, 1]` on `[0, T]`. -/
theorem z_mem_Icc_of_regZ {f : ℝ × ℝ → ℝ × ℝ} {w α : ℝ}
    (hf2 : ∀ q, (f q).2 = regZ w α q) {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol f univ p₀ T x) (hz₀ : (x 0).2 ∈ Icc 0 1) :
    ∀ t ∈ Icc 0 T, (x t).2 ∈ Icc 0 1 := by
  have hx_cont := hx.continuousOn
  have hz_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx_cont
  have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx_cont
  have hz_deriv :
      ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ (x r).2) (regZ w α (x s)) (Icc 0 T) s :=
    fun s hs ↦ by
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt hs)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', hf2 (x s)] using hd
  have hge0 : ∀ t ∈ Icc 0 T, 0 ≤ (x t).2 := nonneg_of_hasDerivWithinAt_mul_factor
    (g := fun s ↦ (3 / 2) * (1 - (x s).2) *
      ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3))
    (by fun_prop)
    (fun s hs ↦ (hz_deriv s hs).congr_deriv (by simp [regZ_apply]; ring)) hz₀.1
  have hle1 : ∀ t ∈ Icc 0 T, (x t).2 ≤ 1 := fun t ht ↦ by
    have h1z := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).2)
      (g := fun s ↦ -((3 / 2) * (x s).2 *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3)))
      (by fun_prop)
      (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub (hz_deriv s hs)).congr_deriv
        (by simp [regZ_apply]; ring))
      (sub_nonneg.mpr hz₀.2) t ht
    linarith
  exact fun t ht ↦ ⟨hge0 t ht, hle1 t ht⟩

/-- Gronwall barrier lemma: if `u 0 ≤ B` and `u' ≤ K * (u - B)` whenever `u ∈ [B, M]`
(`B < M`), then `u t ≤ B` for all `t ∈ [0, T]`. -/
theorem le_bound_of_hasDerivWithinAt_le_mul_sub {u u' : ℝ → ℝ} {T B K M : ℝ}
    (hBM : B < M) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici s) s)
    (hu0 : u 0 ≤ B)
    (hdrift : ∀ s ∈ Ico 0 T, u s ∈ Icc B M → u' s ≤ K * (u s - B)) :
    ∀ t ∈ Icc 0 T, u t ≤ B := fun t ht ↦ by
  by_contra hgt
  push Not at hgt
  let B₁ : ℝ := min M (u t)
  have hB₁_gt : B < B₁ := lt_min hBM hgt
  have hB₁_leM : B₁ ≤ M := min_le_left _ _
  let S₁ : Set ℝ := {s ∈ Icc 0 t | B₁ ≤ u s}
  have hS₁_closed : IsClosed S₁ :=
    (hu_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  let t₁ : ℝ := sInf S₁
  have ht₁_mem : t₁ ∈ S₁ :=
    hS₁_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, min_le_right _ _⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have ht₁_leM : ∀ s ∈ Icc 0 t₁, u s ≤ M := fun s hs ↦ by
    by_cases hlt : s < t₁
    · have hnot : s ∉ S₁ := fun hmem ↦ (not_le_of_gt hlt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem)
      have hu_lt : u s < B₁ := not_le.mp fun hle ↦ hnot ⟨⟨hs.1, hs.2.trans ht₁_mem.1.2⟩, hle⟩
      exact hu_lt.le.trans hB₁_leM
    · have heq : s = t₁ := le_antisymm hs.2 (not_lt.mp hlt)
      have hpos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
        have : B₁ ≤ u 0 := h0 ▸ ht₁_mem.2; linarith
      have hsub : ContinuousWithinAt u (Iio t₁ ∩ Icc 0 t) t₁ :=
        (hu_cont.mono (Icc_subset_Icc_right ht.2) t₁ ht₁_mem.1).mono fun _ hr ↦ hr.2
      have hne : (𝓝[Iio t₁ ∩ Icc 0 t] t₁).NeBot := by
        rw [show Iio t₁ ∩ Icc 0 t = Ico 0 t₁ by
          ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht₁_mem.1.2⟩⟩,
          nhdsWithin_Ico_eq_nhdsLT hpos]
        infer_instance
      have hle_B₁ : u t₁ ≤ B₁ := le_of_tendsto hsub (eventually_nhdsWithin_of_forall fun r hr ↦ by
        have hnot : r ∉ S₁ := fun hmem ↦
          (not_le_of_gt hr.1) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem)
        exact (not_le.mp fun hge ↦ hnot ⟨hr.2, hge⟩).le)
      exact heq ▸ hle_B₁.trans hB₁_leM
  let S₀ : Set ℝ := {s ∈ Icc 0 t₁ | u s ≤ B}
  have hS₀_closed : IsClosed S₀ :=
    (hu_cont.mono (Icc_subset_Icc_right (ht₁_mem.1.2.trans ht.2))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let t₀ : ℝ := sSup S₀
  have ht₀_mem : t₀ ∈ S₀ :=
    hS₀_closed.csSup_mem ⟨0, ⟨le_rfl, ht₁_mem.1.1⟩, hu0⟩ ⟨t₁, fun _ h ↦ h.1.2⟩
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h01 ↦ by
    have : u t₁ ≤ B := h01 ▸ ht₀_mem.2; linarith [ht₁_mem.2]
  have hgeB : ∀ s ∈ Ico t₀ t₁, B ≤ u s := fun s hs ↦ by
    by_cases hst : s = t₀
    · have hcont : ContinuousWithinAt u (Ioc t₀ t₁) t₀ :=
        (hu_cont.mono (Icc_subset_Icc_right (ht₁_mem.1.2.trans ht.2)) t₀ ht₀_mem.1).mono
          fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩
      have hne : (𝓝[Ioc t₀ t₁] t₀).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
      exact hst ▸ ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ by
        by_contra hle; push Not at hle
        exact not_le_of_gt hr.1
          (le_csSup ⟨t₁, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, hle.le⟩))
    · by_contra hle; push Not at hle
      exact not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst))
        (le_csSup ⟨t₁, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩, hle.le⟩)
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ u s - B)
    (V' := fun s ↦ u' s) (lam := -K)
    ((hu_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (ht₁_mem.1.2.trans ht.2))).sub continuousOn_const)
    (fun s hs ↦ (hu_deriv s ⟨ht₀_mem.1.1.trans hs.1,
      hs.2.trans_le (ht₁_mem.1.2.trans ht.2)⟩).sub_const B)
    (fun s hs ↦ by
      have hle_K := hdrift s ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le (ht₁_mem.1.2.trans ht.2)⟩
        ⟨hgeB s hs, ht₁_leM s ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩⟩
      simpa only [neg_neg] using hle_K)
    ⟨ht₀_lt.le, le_rfl⟩
  have hmul : (u t₀ - B) * Real.exp (-(-K * (t₁ - t₀))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht₀_mem.2) (Real.exp_pos _).le
  linarith [ht₁_mem.2, hB₁_gt]

/-- Joint non-negative collar rectangle trap: if `0 ≤ x s` and `0 ≤ y s` on `[0, T]`,
`x 0 ≤ X`, `y 0 ≤ Y`, and the drift points weakly inward on outer collars
`[X, X + η] × [0, Y + η]` and `[0, X + η] × [Y, Y + η]`, then `x t ≤ X ∧ y t ≤ Y` on `[0, T]`. -/
theorem nonneg_trap_rectangle {x y x' y' : ℝ → ℝ} {T X Y η : ℝ} (hη : 0 < η)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (x' s) (Ici s) s)
    (hy_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hx0_nn : ∀ s ∈ Icc 0 T, 0 ≤ x s) (hy0_nn : ∀ s ∈ Icc 0 T, 0 ≤ y s)
    (hx0 : x 0 ≤ X) (hy0 : y 0 ≤ Y)
    (hx_collar : ∀ s ∈ Ico 0 T, X ≤ x s → x s ≤ X + η → 0 ≤ y s → y s ≤ Y + η → x' s ≤ 0)
    (hy_collar : ∀ s ∈ Ico 0 T, Y ≤ y s → y s ≤ Y + η → 0 ≤ x s → x s ≤ X + η → y' s ≤ 0) :
    ∀ t ∈ Icc 0 T, x t ≤ X ∧ y t ≤ Y := by
  suffices h : ∀ t ∈ Icc 0 T, max (x t - X) (y t - Y) ≤ 0 from
    fun t ht ↦ ⟨by linarith [le_max_left (x t - X) (y t - Y), h t ht],
      by linarith [le_max_right (x t - X) (y t - Y), h t ht]⟩
  intro t ht
  by_contra hgt
  push Not at hgt
  let ε : ℝ := min (η / 2) (max (x t - X) (y t - Y))
  have hε_pos : 0 < ε := lt_min (half_pos hη) hgt
  have hε_lt : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let S : Set ℝ := {s ∈ Icc 0 t | ε ≤ max (x s - X) (y s - Y)}
  have hm_cont : ContinuousOn (fun s ↦ max (x s - X) (y s - Y)) (Icc 0 t) := by
    simpa only [Pi.sub_apply] using
      ((hx_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).sup
        ((hy_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)
  have hS_closed : IsClosed S := hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, min_le_right _ _⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have h0_lt : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
    have : ε ≤ max (x 0 - X) (y 0 - Y) := h0 ▸ htstar_mem.2
    linarith [max_le (sub_nonpos.mpr hx0) (sub_nonpos.mpr hy0)]
  have hm_eq : max (x tstar - X) (y tstar - Y) = ε := by
    refine le_antisymm ?_ htstar_mem.2
    have hcont : ContinuousWithinAt (fun s ↦ max (x s - X) (y s - Y)) (Ico 0 tstar) tstar :=
      (hm_cont tstar htstar_mem.1).mono fun r hr ↦ ⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT h0_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hr.2
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩, hnot.le⟩))
  have hbox : ∀ s ∈ Icc 0 tstar, x s ≤ X + η ∧ y s ≤ Y + η := fun s hs ↦ by
    by_cases hlt : s < tstar
    · have hnot : s ∉ S := fun hmem ↦ (not_le_of_gt hlt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem)
      have hm_lt : max (x s - X) (y s - Y) < ε :=
        not_le.mp fun hle ↦ hnot ⟨⟨hs.1, hs.2.trans htstar_mem.1.2⟩, hle⟩
      exact ⟨by linarith [le_max_left (x s - X) (y s - Y)],
        by linarith [le_max_right (x s - X) (y s - Y)]⟩
    · have heq : s = tstar := le_antisymm hs.2 (not_lt.mp hlt)
      rw [heq]
      exact ⟨by linarith [le_max_left (x tstar - X) (y tstar - Y)],
        by linarith [le_max_right (x tstar - X) (y tstar - Y)]⟩
  rcases le_max_iff.mp hm_eq.symm.le with hx_ge | hy_ge
  · have hx_eq : x tstar = X + ε :=
      le_antisymm (by linarith [le_max_left (x tstar - X) (y tstar - Y)]) (by linarith)
    let Sx : Set ℝ := {s ∈ Icc 0 tstar | x s ≤ X}
    have hSx_closed : IsClosed Sx :=
      (hx_cont.mono
        (Icc_subset_Icc_right (htstar_mem.1.2.trans ht.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sSup Sx
    have ht₀_mem : t₀ ∈ Sx :=
      hSx_closed.csSup_mem ⟨0, ⟨le_rfl, htstar_mem.1.1⟩, hx0⟩ ⟨tstar, fun _ h ↦ h.1.2⟩
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
      have : x tstar ≤ X := h ▸ ht₀_mem.2; linarith
    have hgeX : ∀ s ∈ Ico t₀ tstar, X ≤ x s := fun s hs ↦ by
      by_cases hst : s = t₀
      · have hcont : ContinuousWithinAt x (Ioc t₀ tstar) t₀ :=
          (hx_cont.mono (Icc_subset_Icc_right (htstar_mem.1.2.trans ht.2)) t₀ ht₀_mem.1).mono
            fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩
        have hne : (𝓝[Ioc t₀ tstar] t₀).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
        exact hst ▸ ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ by
          by_contra hle; push Not at hle
          exact not_le_of_gt hr.1
            (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, hle.le⟩))
      · by_contra hle; push Not at hle
        exact not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst))
          (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩, hle.le⟩)
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := x) (V' := x')
      (lam := 0) (hx_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (htstar_mem.1.2.trans ht.2)))
      (fun s hs ↦ hx_deriv s ⟨ht₀_mem.1.1.trans hs.1,
        hs.2.trans_le (htstar_mem.1.2.trans ht.2)⟩)
      (fun s hs ↦ by
        have hs0T : s ∈ Ico 0 T := ⟨ht₀_mem.1.1.trans hs.1,
          hs.2.trans_le (htstar_mem.1.2.trans ht.2)⟩
        have hb := hbox s ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩
        simpa using hx_collar s hs0T (hgeX s hs) hb.1
          (hy0_nn s (Ico_subset_Icc_self hs0T)) hb.2)
      ⟨ht₀_lt.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron; linarith [ht₀_mem.2]
  · have hy_eq : y tstar = Y + ε :=
      le_antisymm (by linarith [le_max_right (x tstar - X) (y tstar - Y)]) (by linarith)
    let Sy : Set ℝ := {s ∈ Icc 0 tstar | y s ≤ Y}
    have hSy_closed : IsClosed Sy :=
      (hy_cont.mono
        (Icc_subset_Icc_right (htstar_mem.1.2.trans ht.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sSup Sy
    have ht₀_mem : t₀ ∈ Sy :=
      hSy_closed.csSup_mem ⟨0, ⟨le_rfl, htstar_mem.1.1⟩, hy0⟩ ⟨tstar, fun _ h ↦ h.1.2⟩
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
      have : y tstar ≤ Y := h ▸ ht₀_mem.2; linarith
    have hgeY : ∀ s ∈ Ico t₀ tstar, Y ≤ y s := fun s hs ↦ by
      by_cases hst : s = t₀
      · have hcont : ContinuousWithinAt y (Ioc t₀ tstar) t₀ :=
          (hy_cont.mono (Icc_subset_Icc_right (htstar_mem.1.2.trans ht.2)) t₀ ht₀_mem.1).mono
            fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩
        have hne : (𝓝[Ioc t₀ tstar] t₀).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
        exact hst ▸ ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ by
          by_contra hle; push Not at hle
          exact not_le_of_gt hr.1
            (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, hle.le⟩))
      · by_contra hle; push Not at hle
        exact not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst))
          (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩, hle.le⟩)
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := y) (V' := y')
      (lam := 0) (hy_cont.mono (Icc_subset_Icc ht₀_mem.1.1 (htstar_mem.1.2.trans ht.2)))
      (fun s hs ↦ hy_deriv s ⟨ht₀_mem.1.1.trans hs.1,
        hs.2.trans_le (htstar_mem.1.2.trans ht.2)⟩)
      (fun s hs ↦ by
        have hs0T : s ∈ Ico 0 T := ⟨ht₀_mem.1.1.trans hs.1,
          hs.2.trans_le (htstar_mem.1.2.trans ht.2)⟩
        have hb := hbox s ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩
        simpa using hy_collar s hs0T (hgeY s hs) hb.2
          (hx0_nn s (Ico_subset_Icc_self hs0T)) hb.1)
      ⟨ht₀_lt.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron; linarith [ht₀_mem.2]

/-- If every local forward solution starting in `physicalDomain` remains in `physicalDomain`,
then `physicalDomain` is positively invariant and every initial state in `physicalDomain` has a
forward global solution in `physicalDomain`, unique on `[0, ∞)`. -/
theorem isGlobalForwardODESol_of_physicalDomain_trap {f : ℝ × ℝ → ℝ × ℝ}
    (hf : LocallyLipschitzOn univ f)
    (htrap : ∀ T ≥ 0, ∀ p₀ ∈ physicalDomain, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol f univ p₀ T x → ∀ t ∈ Icc 0 T, x t ∈ physicalDomain) :
    ODE.IsPositivelyInvariant f physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol f physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f physicalDomain p₀ y → EqOn y x (Ici 0) := by
  refine ⟨fun x hx hx₀ t ht ↦ htrap t ht (x 0) hx₀ x (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩, ?_⟩
  intro p₀ hp₀
  have hK : IsCompact physicalDomain := by
    rw [physicalDomain_def]; exact isCompact_Icc.prod isCompact_Icc
  have hsub : physicalDomain ⊆ ball (0 : ℝ × ℝ) 2 := fun p hp ↦ by
    rw [mem_ball_zero_iff]
    have h1 := mem_physicalDomain_iff.mp hp
    change max |p.1| |p.2| < 2
    rw [abs_of_nonneg h1.1.1, abs_of_nonneg h1.2.1]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨x, hx_sol, hx_phys, hx_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    (Ω := ball 0 2) isOpen_ball (hf.mono (subset_univ _)) hK hsub hp₀
    fun T hT y hy t ht ↦ htrap T hT p₀ hp₀ y (hy.mono_domain (subset_univ _)) t ht
  exact ⟨x, ODE.isGlobalForwardODESol_iff.mpr
    ⟨hx_sol.apply_zero, hx_phys, fun t ht ↦ hx_sol.hasDerivWithinAt ht⟩,
    fun y hy ↦ hx_uniq y (hy.mono_domain hsub)⟩

/-! ### 3. Stability, Instability, and Exit Lemmas -/

/-- Local asymptotic stability implies subspace-constrained Lyapunov stability in any set
containing the equilibrium. -/
theorem isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem {f : ℝ × ℝ → ℝ × ℝ}
    {S : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} (h : ODE.IsLocallyAsymptoticallyStable f p₀)
    (hp₀ : p₀ ∈ S) : ODE.IsLyapunovStableIn f S p₀ :=
  (ODE.isLyapunovStableIn_univ_iff.mpr h.isLyapunovStable).mono_set (subset_univ S) hp₀

/-- At an interior point of `physicalDomain`, constrained Lyapunov stability in `physicalDomain`
is equivalent to unconstrained Lyapunov stability. -/
theorem isLyapunovStableIn_physicalDomain_iff_of_interior {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hx : p₀.1 ∈ Ioo 0 1) (hz : p₀.2 ∈ Ioo 0 1) :
    ODE.IsLyapunovStableIn f physicalDomain p₀ ↔ ODE.IsLyapunovStable f p₀ := by
  have hp₀ : p₀ ∈ physicalDomain :=
    mem_physicalDomain_iff.mpr ⟨⟨hx.1.le, hx.2.le⟩, ⟨hz.1.le, hz.2.le⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ (ODE.isLyapunovStableIn_univ_iff.mpr h).mono_set (subset_univ _) hp₀⟩
  let r : ℝ := min (min p₀.1 (1 - p₀.1)) (min p₀.2 (1 - p₀.2))
  have hr : 0 < r := lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (lt_min hz.1 (sub_pos.mpr hz.2))
  refine ⟨h.apply_eq_zero, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
  refine ⟨min δ r, lt_min hδ hr, fun T hT x hx_sol hinit t ht ↦ ?_⟩
  have hnorm_lt : ‖x 0 - p₀‖ < r := hinit.trans_le (min_le_right _ _)
  have hcomp : max |(x 0).1 - p₀.1| |(x 0).2 - p₀.2| < r := by simpa [Prod.norm_def] using hnorm_lt
  have hx0_mem : x 0 ∈ physicalDomain := by
    have h1 : |(x 0).1 - p₀.1| < min p₀.1 (1 - p₀.1) :=
      ((le_max_left _ _).trans_lt hcomp).trans_le (min_le_left _ _)
    have h2 : |(x 0).2 - p₀.2| < min p₀.2 (1 - p₀.2) :=
      ((le_max_right _ _).trans_lt hcomp).trans_le (min_le_right _ _)
    rw [abs_lt] at h1 h2
    exact mem_physicalDomain_iff.mpr
      ⟨⟨by linarith [min_le_left p₀.1 (1 - p₀.1)], by linarith [min_le_right p₀.1 (1 - p₀.1)]⟩,
       ⟨by linarith [min_le_left p₀.2 (1 - p₀.2)], by linarith [min_le_right p₀.2 (1 - p₀.2)]⟩⟩
  exact hstab T hT x hx_sol hx0_mem (hinit.trans_le (min_le_left _ _)) t ht

/-- Domain-restricted Direct Lyapunov Stability Theorem for forward-invariant sets `S`. -/
theorem isLyapunovStableIn_of_lyapunov_on {f : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    {r₀ : ℝ} {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hf₀ : f p₀ = 0) (hp₀ : p₀ ∈ S)
    (hS_inv : ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ∀ t ∈ Icc 0 T, x t ∈ S)
    (hV₀ : V p₀ = 0) (hV_cont : ContinuousAt V p₀)
    (hV_sphere : ∀ ε ∈ Ioo 0 r₀, ∃ m > 0, ∀ y ∈ S, ‖y - p₀‖ = ε → m ≤ V y)
    (hdiss : ∀ y ∈ ball p₀ r₀ ∩ S, HasFDerivAt V (V' y) y ∧ V' y (f y) ≤ 0) :
    ODE.IsLyapunovStableIn f S p₀ := by
  refine ⟨hf₀, hp₀, fun ε hε ↦ ?_⟩
  let ε₁ : ℝ := min ε (r₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (half_pos hr₀)
  have hε₁_lt : ε₁ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨m, hm, hV_sp⟩ := hV_sphere ε₁ ⟨hε₁_pos, hε₁_lt⟩
  obtain ⟨δ₀, hδ₀, hV_small⟩ := Metric.continuousAt_iff.mp hV_cont m hm
  refine ⟨min δ₀ ε₁, lt_min hδ₀ hε₁_pos, fun T hT x hx hxS hinit t ht ↦ ?_⟩
  suffices hlt : ‖x t - p₀‖ < ε₁ from hlt.trans_le (min_le_left _ _)
  by_contra hnot
  push Not at hnot
  let C : Set ℝ := {s ∈ Icc 0 t | ε₁ ≤ ‖x s - p₀‖}
  have hg_cont : ContinuousOn (fun s ↦ ‖x s - p₀‖) (Icc 0 t) :=
    ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
  have hC_closed : IsClosed C := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf C
  have htstar_mem : tstar ∈ C := hC_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have h0_lt : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
    have : ε₁ ≤ ‖x 0 - p₀‖ := h0 ▸ htstar_mem.2
    linarith [hinit.trans_le (min_le_right _ _)]
  have hnorm_lt : ∀ s ∈ Ico 0 tstar, ‖x s - p₀‖ < ε₁ := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
  have hnorm_eq : ‖x tstar - p₀‖ = ε₁ := by
    refine le_antisymm ?_ htstar_mem.2
    have hcont : ContinuousWithinAt (fun s ↦ ‖x s - p₀‖) (Ico 0 tstar) tstar :=
      (hg_cont tstar htstar_mem.1).mono fun r hr ↦ ⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT h0_lt]; infer_instance
    exact le_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hnorm_lt r hr).le)
  have hx_in : ∀ s ∈ Icc 0 tstar, x s ∈ ball p₀ r₀ ∩ S := fun s hs ↦ by
    refine ⟨mem_ball_iff_norm.mpr ?_,
      hS_inv T hT x hx hxS s ⟨hs.1, hs.2.trans (htstar_mem.1.2.trans ht.2)⟩⟩
    exact hs.2.lt_or_eq.elim (fun hslt ↦ (hnorm_lt s ⟨hs.1, hslt⟩).trans hε₁_lt)
      fun hseq ↦ (hseq ▸ hnorm_eq).trans_lt hε₁_lt
  have hx_ts : ODE.IsLocalForwardODESol f univ (x 0) tstar x :=
    hx.restrict_Icc htstar_mem.1.1 (htstar_mem.1.2.trans ht.2)
  have hVx_cont : ContinuousOn (V ∘ x) (Icc 0 tstar) := fun s hs ↦
    (hdiss (x s) (hx_in s hs)).1.continuousAt.comp_continuousWithinAt (hx_ts.continuousOn s hs)
  have hVx_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
    (V' := fun s ↦ V' (x s) (f (x s))) (lam := 0) hVx_cont
    (fun s hs ↦ (hdiss (x s) (hx_in s (Ico_subset_Icc_self hs))).1.comp_hasDerivWithinAt s
      (hx_ts.hasDerivWithinAt_Ici hs))
    (fun s hs ↦ by simpa using (hdiss (x s) (hx_in s (Ico_subset_Icc_self hs))).2)
    ⟨htstar_mem.1.1, le_rfl⟩
  simp only [Function.comp_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] at hVx_le
  have hVdist := hV_small (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hV₀, sub_zero] at hVdist
  linarith [(le_abs_self (V (x 0))).trans_lt hVdist,
    hV_sp (x tstar) (hS_inv T hT x hx hxS tstar ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht.2⟩)
      hnorm_eq]

private lemma not_isLyapunovStableIn_of_chetaev_linear {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (V₀ : (ℝ × ℝ) →L[ℝ] ℝ) (b : ℝ) (g : ℝ × ℝ → ℝ)
    (hg_cont : ContinuousAt g p₀) (hg_pos : 0 < g p₀)
    (hV : ∀ q, V₀ (f q) = (V₀ q + b) * g q)
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball p₀ δ ∩ physicalDomain, 0 < V₀ y₀ + b) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain p₀ := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.mp hg_cont (g p₀ / 2) (half_pos hg_pos)
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  refine ODE.not_isLyapunovStableIn_of_chetaev isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_of_contDiff hf)
    (V₀.continuous.add continuous_const).continuousOn continuousOn_const
    (fun q hq hVpos ↦ ⟨V₀.hasFDerivAt.add_const b, ?_⟩) haccum
  have hdist : dist q p₀ < r₁ := (mem_closedBall.mp hq).trans_lt (half_lt_self hr₁)
  have hgq : 0 < g q := by
    have hd := Real.dist_eq (g q) (g p₀) ▸ hball hdist
    linarith [(abs_lt.mp hd).1]
  have hVpos' : 0 < V₀ q + b := hVpos
  rw [hV q]
  exact mul_pos hVpos' hgq

/-- Chetaev instability in `physicalDomain` at `(x₀, 0)` when `1 + w (1 - x₀) > 0`
and the second component is `regZ w α`. -/
theorem not_isLyapunovStableIn_of_z_pos {f : ℝ × ℝ → ℝ × ℝ} {w α x₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf2 : ∀ q, (f q).2 = regZ w α q)
    (hx₀ : x₀ ∈ Icc 0 1) (hw : 0 < 1 + w * (1 - x₀)) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain (x₀, 0) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    (3 / 2) * (1 - q.2) * ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3)
  refine not_isLyapunovStableIn_of_chetaev_linear hf (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 g
    (Continuous.continuousAt (by fun_prop)) ?_ (fun q ↦ ?_) (fun δ hδ ↦ ?_)
  · dsimp [g]; linarith
  · change (f q).2 = (q.2 + 0) * g q; rw [hf2 q, regZ_apply]; dsimp [g]; ring
  · let y : ℝ := min (δ / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by norm_num)
    have hy_lt : y < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hy_le : y ≤ 1 / 2 := min_le_right _ _
    refine ⟨(x₀, y), ⟨?_, mem_physicalDomain_iff.mpr ⟨hx₀, hy_pos.le, by linarith⟩⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |x₀ - x₀| |y - 0| < δ
      simpa only [sub_self, abs_zero, sub_zero, abs_of_pos hy_pos, max_eq_right hy_pos.le]
    · change 0 < y + 0; linarith

/-- Chetaev instability in `physicalDomain` at `(x₀, 1)` when `α * x₀ > 0`
and the second component is `regZ w α`. -/
theorem not_isLyapunovStableIn_of_one_sub_z_pos {f : ℝ × ℝ → ℝ × ℝ} {w α x₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf2 : ∀ q, (f q).2 = regZ w α q)
    (hx₀ : x₀ ∈ Icc 0 1) (hαx : 0 < α * x₀) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain (x₀, 1) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    (3 / 2) * q.2 * (α * q.1 * q.2 / 3 - (1 + w * (1 - q.1)) * (1 - q.2))
  refine not_isLyapunovStableIn_of_chetaev_linear hf (-ContinuousLinearMap.snd ℝ ℝ ℝ) 1 g
    (Continuous.continuousAt (by fun_prop)) ?_ (fun q ↦ ?_) (fun δ hδ ↦ ?_)
  · dsimp [g]; linarith
  · change -(f q).2 = (-q.2 + 1) * g q; rw [hf2 q, regZ_apply]; dsimp [g]; ring
  · let y : ℝ := min (δ / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by norm_num)
    have hy_lt : y < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hy_le : y ≤ 1 / 2 := min_le_right _ _
    refine ⟨(x₀, 1 - y), ⟨?_, mem_physicalDomain_iff.mpr ⟨hx₀, by linarith, by linarith⟩⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |x₀ - x₀| |(1 - y) - 1| < δ
      simpa only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hy_pos,
        max_eq_right hy_pos.le]
    · change 0 < -(1 - y) + 1; linarith

/-- Chetaev instability in `physicalDomain` at `(0, z₀)` when `(f q).1 = q.1 * g q`
with `g` continuous at `(0, z₀)` and `0 < g (0, z₀)`. -/
theorem not_isLyapunovStableIn_of_x_pos {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ} {z₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : ∀ q, (f q).1 = q.1 * g q)
    (hg_cont : ContinuousAt g (0, z₀)) (hz₀ : z₀ ∈ Icc 0 1) (hg_pos : 0 < g (0, z₀)) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain (0, z₀) := by
  refine not_isLyapunovStableIn_of_chetaev_linear hf (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 g
    hg_cont hg_pos (fun q ↦ ?_) (fun δ hδ ↦ ?_)
  · change (f q).1 = (q.1 + 0) * g q; rw [hf1 q]; ring
  · let x : ℝ := min (δ / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx_lt : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_le : x ≤ 1 / 2 := min_le_right _ _
    refine ⟨(x, z₀), ⟨?_, mem_physicalDomain_iff.mpr ⟨⟨hx_pos.le, by linarith⟩, hz₀⟩⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |x - 0| |z₀ - z₀| < δ
      simpa only [sub_zero, sub_self, abs_zero, abs_of_pos hx_pos, max_eq_left hx_pos.le]
    · change 0 < x + 0; linarith

/-- Chetaev instability in `physicalDomain` at `(1, z₀)` when `(f q).1 = (1 - q.1) * h q`
with `h` continuous at `(1, z₀)` and `h (1, z₀) < 0`. -/
theorem not_isLyapunovStableIn_of_one_sub_x_neg {f : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ} {z₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : ∀ q, (f q).1 = (1 - q.1) * h q)
    (hh_cont : ContinuousAt h (1, z₀)) (hz₀ : z₀ ∈ Icc 0 1) (hh_neg : h (1, z₀) < 0) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain (1, z₀) := by
  refine not_isLyapunovStableIn_of_chetaev_linear hf (-ContinuousLinearMap.fst ℝ ℝ ℝ) 1
    (fun q ↦ -h q) hh_cont.neg (neg_pos.mpr hh_neg) (fun q ↦ ?_) (fun δ hδ ↦ ?_)
  · change -(f q).1 = (-q.1 + 1) * (-h q); rw [hf1 q]; ring
  · let x : ℝ := min (δ / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx_lt : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_le : x ≤ 1 / 2 := min_le_right _ _
    refine ⟨(1 - x, z₀), ⟨?_, mem_physicalDomain_iff.mpr ⟨⟨by linarith, by linarith⟩, hz₀⟩⟩, ?_⟩
    · rw [mem_ball_iff_norm]; change max |(1 - x) - 1| |z₀ - z₀| < δ
      simpa only [sub_sub_cancel_left, abs_neg, sub_self, abs_zero, abs_of_pos hx_pos,
        max_eq_left hx_pos.le]
    · change 0 < -(1 - x) + 1; linarith

/-- Logistic instability at `(0, 1)` along the invariant manifold `z = 1` whenever
`f (x, 1) = (α * x * (1 - x), 0)` with `α > 0`. -/
theorem not_isLyapunovStableIn_of_logistic_z_one {f : ℝ × ℝ → ℝ × ℝ} {α : ℝ} (hα : 0 < α)
    (hf1 : ∀ x : ℝ, f (x, 1) = (α * x * (1 - x), 0)) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain (0, 1) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 (1 / 2) (by norm_num)
  let x₀ : ℝ := min (δ / 2) (1 / 4)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (by norm_num)
  have hx₀_le : x₀ ≤ 1 / 4 := min_le_right _ _
  have hx₀_lt_δ : x₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hratio_gt : 1 < (1 - x₀) / x₀ := (one_lt_div hx₀_pos).mpr (by linarith)
  let T : ℝ := Real.log ((1 - x₀) / x₀) / α
  have hT_pos : 0 < T := div_pos (Real.log_pos hratio_gt) hα
  let D : ℝ → ℝ := fun t ↦ x₀ + (1 - x₀) * Real.exp (-α * t)
  have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦
    add_pos hx₀_pos (mul_pos (by linarith) (Real.exp_pos _))
  let L : ℝ → ℝ := fun t ↦ x₀ / D t
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (α * L t * (1 - L t)) t := fun t ↦ by
    have hD_deriv : HasDerivAt D ((1 - x₀) * (Real.exp (-α * t) * (-α))) t := by
      have he : HasDerivAt (fun s ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-α)).exp
      simpa [D] using (he.const_mul (1 - x₀)).const_add x₀
    have hdiv := (hasDerivAt_const t x₀).div hD_deriv (hD_pos t).ne'
    refine hdiv.congr_deriv ?_
    have hDt : D t ≠ 0 := (hD_pos t).ne'
    dsimp [L]
    field_simp [hDt]
    dsimp [D]
    simp only [neg_mul]
    ring
  have hL0 : L 0 = x₀ := by simp [L, D]
  have hsol : ODE.IsLocalForwardODESol f univ (L 0, 1) T (fun t ↦ (L t, 1)) := by
    rw [ODE.isLocalForwardODESol_iff]
    refine ⟨hT_pos.le, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have hp := ((hL_deriv s).prodMk (hasDerivAt_const s (1 : ℝ))).hasDerivWithinAt (s := Icc 0 T)
    simpa only [hf1 (L s)] using hp
  have hx₀_mem : (L 0, (1 : ℝ)) ∈ physicalDomain := by
    rw [hL0]
    exact mem_physicalDomain_iff.mpr ⟨⟨hx₀_pos.le, by linarith⟩, zero_le_one, le_rfl⟩
  have hinit : ‖(L 0, (1 : ℝ)) - (0, 1)‖ < δ := by
    rw [hL0]
    change max |x₀ - 0| |(1 : ℝ) - 1| < δ
    rw [sub_zero, sub_self, abs_zero, abs_of_pos hx₀_pos, max_lt_iff]
    exact ⟨hx₀_lt_δ, hδ⟩
  have hT_lt := hδ_stab T hT_pos.le (fun t ↦ (L t, 1)) hsol hx₀_mem hinit T ⟨hT_pos.le, le_rfl⟩
  have hLT : L T = 1 / 2 := by
    have hexp : Real.exp (-α * T) = x₀ / (1 - x₀) := by
      have haT : -α * T = -Real.log ((1 - x₀) / x₀) := by
        dsimp [T]; field_simp [hα.ne']
      rw [haT, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    dsimp [L, D]
    rw [hexp, mul_div_cancel₀ _ (by linarith : (1 - x₀) ≠ 0)]
    field_simp [hx₀_pos.ne']
    ring
  have hnorm : ‖(L T, (1 : ℝ)) - (0, 1)‖ = 1 / 2 := by
    change max |L T - 0| |(1 : ℝ) - 1| = 1 / 2
    rw [hLT]; norm_num
  linarith

/-- Quadratic-wedge instability theorem on `physicalDomain` in rotated coordinates
`u q = s₁ * (q.1 - p₀.1)` and `v q = s₂ * (q.2 - p₀.2)` with `s₁, s₂ ∈ {-1, 1}`:
if the wedge `{0 < u, m * u ≤ v}` is locally forward invariant up to `r₀` and `u' ≥ c * u^2`
inside the wedge, then `p₀` is not Lyapunov stable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_of_quadratic_wedge {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {s₁ s₂ r₀ m c : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hr₀ : 0 < r₀) (hm : 0 < m) (hc : 0 < c) (hf : ContDiff ℝ 1 f)
    (hdrift : ∀ q : ℝ × ℝ,
      let u := s₁ * (q.1 - p₀.1)
      let v := s₂ * (q.2 - p₀.2)
      u ∈ Icc 0 r₀ → v ∈ Icc (m * u) r₀ → c * u ^ 2 ≤ s₁ * (f q).1)
    (hwedge : ∀ q : ℝ × ℝ,
      let u := s₁ * (q.1 - p₀.1)
      let v := s₂ * (q.2 - p₀.2)
      u ∈ Icc 0 r₀ → v ∈ Icc (m * u / 2) r₀ → v ≤ m * u →
        0 ≤ s₁ * (f q).1 ∧ m * (s₁ * (f q).1) ≤ s₂ * (f q).2)
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball p₀ δ ∩ physicalDomain,
      0 < s₁ * (y₀.1 - p₀.1) ∧ s₁ * (y₀.1 - p₀.1) ≤ r₀ / 2 ∧
      m * (s₁ * (y₀.1 - p₀.1)) ≤ s₂ * (y₀.2 - p₀.2) ∧ s₂ * (y₀.2 - p₀.2) ≤ r₀ / 2) :
    ¬ ODE.IsLyapunovStableIn f physicalDomain p₀ := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, ⟨hy₀_ball, hy₀_phys⟩, hu₀_pos, _, hvu₀, _⟩ := haccum δ hδ
  have hy₀_norm : ‖y₀ - p₀‖ < δ := by rwa [← mem_ball_iff_norm]
  have hx_glob : ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f univ y₀ x := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
        (locallyLipschitzOn_of_contDiff hf) (mem_univ y₀) with
      ⟨x, hx, _⟩ | ⟨T_max, _, x, _, hx, _, hexit⟩
    · exact ⟨x, hx⟩
    · obtain ⟨t₀, ht₀, hout⟩ :=
        hexit (closedBall p₀ r₀) (isCompact_closedBall p₀ r₀) (subset_univ _)
      have hx_t₀ : ODE.IsLocalForwardODESol f univ (x 0) t₀ x := by
        rw [hx.apply_zero]; exact hx.restrict_Icc ht₀.1 ht₀.2
      have hx0_phys : x 0 ∈ physicalDomain := by rwa [hx.apply_zero]
      have hx0_norm : ‖x 0 - p₀‖ < δ := by rwa [hx.apply_zero]
      have hlt := hδ_stab t₀ ht₀.1 x hx_t₀ hx0_phys hx0_norm t₀ ⟨ht₀.1, le_rfl⟩
      exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_iff_norm.mpr hlt.le))
  obtain ⟨x, hx⟩ := hx_glob
  have hball : ∀ t ≥ 0, ‖x t - p₀‖ < r₀ := fun t ht ↦ by
    have hx_t : ODE.IsLocalForwardODESol f univ (x 0) t x := by
      rw [hx.apply_zero]; exact hx.restrict_Icc ht
    have hx0_phys : x 0 ∈ physicalDomain := by rwa [hx.apply_zero]
    have hx0_norm : ‖x 0 - p₀‖ < δ := by rwa [hx.apply_zero]
    exact hδ_stab t ht x hx_t hx0_phys hx0_norm t ⟨ht, le_rfl⟩
  let u : ℝ → ℝ := fun t ↦ s₁ * ((x t).1 - p₀.1)
  let v : ℝ → ℝ := fun t ↦ s₂ * ((x t).2 - p₀.2)
  let u₀ : ℝ := u 0
  have hu₀_eq : u₀ = s₁ * (y₀.1 - p₀.1) := by simp [u₀, u, hx.apply_zero]
  have hu₀ : 0 < u₀ := hu₀_eq ▸ hu₀_pos
  have hv₀_ge : m * u₀ ≤ v 0 := by simpa [u₀, u, v, hx.apply_zero] using hvu₀
  have hs₁_abs : |s₁| = 1 := hs₁.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hs₂_abs : |s₂| = 1 := hs₂.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have huv_bd : ∀ t ≥ 0, |u t| < r₀ ∧ |v t| < r₀ := fun t ht ↦ by
    have hn : max |(x t).1 - p₀.1| |(x t).2 - p₀.2| < r₀ := hball t ht
    refine ⟨?_, ?_⟩
    · change |s₁ * ((x t).1 - p₀.1)| < r₀
      rw [abs_mul, hs₁_abs, one_mul]; exact (le_max_left _ _).trans_lt hn
    · change |s₂ * ((x t).2 - p₀.2)| < r₀
      rw [abs_mul, hs₂_abs, one_mul]; exact (le_max_right _ _).trans_lt hn
  have hu_cont : ContinuousOn u (Ici 0) :=
    continuousOn_const.mul
      ((continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const)
  have hv_cont : ContinuousOn v (Ici 0) :=
    continuousOn_const.mul
      ((continuous_snd.comp_continuousOn hx.continuousOn).sub continuousOn_const)
  have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (s₁ * (f (x t)).1) (Ici t) t := fun t ht ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)
    simpa only [u, Function.comp_def, ContinuousLinearMap.coe_fst'] using
      ((hd.sub_const p₀.1).const_mul s₁)
  have hv_deriv : ∀ t ≥ 0, HasDerivWithinAt v (s₂ * (f (x t)).2) (Ici t) t := fun t ht ↦ by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)
    simpa only [v, Function.comp_def, ContinuousLinearMap.coe_snd'] using
      ((hd.sub_const p₀.2).const_mul s₂)
  let g : ℝ → ℝ := fun t ↦ max ((u₀ - u t) / u₀) ((m * u t - v t) / (m * u₀))
  have hg_cont : ContinuousOn g (Ici 0) := by
    simpa only [Pi.sub_apply, Pi.mul_apply] using
      ((continuousOn_const.sub hu_cont).div_const u₀).sup
        (((continuousOn_const.mul hu_cont).sub hv_cont).div_const (m * u₀))
  have hinv : ∀ t ≥ 0, u₀ ≤ u t ∧ m * u t ≤ v t := fun t ht ↦ by
    suffices hle : g t ≤ 0 from
      ⟨by have h1 := (le_max_left _ _).trans hle
          exact (div_nonpos_iff.mp h1).elim (fun ⟨hn, _⟩ ↦ by linarith)
            (fun ⟨_, hl⟩ ↦ by linarith),
       by have h2 := (le_max_right _ _).trans hle
          have hmu : 0 < m * u₀ := mul_pos hm hu₀
          exact (div_nonpos_iff.mp h2).elim (fun ⟨hn, _⟩ ↦ by linarith)
            (fun ⟨_, hl⟩ ↦ by linarith)⟩
    by_contra hgt
    push Not at hgt
    let ε : ℝ := min (1 / 4) (g t)
    have hε_pos : 0 < ε := lt_min (by norm_num) hgt
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    let S : Set ℝ := {s ∈ Icc 0 t | ε ≤ g s}
    have hS_closed : IsClosed S :=
      (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hg0 : g 0 ≤ 0 := max_le (by simp [u₀])
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, min_le_right _ _⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have h0_lt : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      have : ε ≤ g 0 := h0 ▸ htstar_mem.2; linarith
    have hg_lt : ∀ s ∈ Ico 0 tstar, g s < ε := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
    have hg_eq : g tstar = ε := by
      refine le_antisymm ?_ htstar_mem.2
      have hc : ContinuousWithinAt g (Ico 0 tstar) tstar :=
        (hg_cont tstar htstar_mem.1.1).mono fun r hr ↦ hr.1
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT h0_lt]; infer_instance
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun r hr ↦ (hg_lt r hr).le)
    have hbox : ∀ s ∈ Icc 0 tstar,
        u s ∈ Icc ((3 / 4) * u₀) r₀ ∧ v s ∈ Icc (m * u s / 2) r₀ := fun s hs ↦ by
      have hgs : g s ≤ ε := hs.2.lt_or_eq.elim
        (fun hlt ↦ (hg_lt s ⟨hs.1, hlt⟩).le) (fun heq ↦ heq ▸ hg_eq.le)
      have h1 : (u₀ - u s) / u₀ ≤ 1 / 4 := (le_max_left _ _).trans (hgs.trans hε_le)
      have h2 : (m * u s - v s) / (m * u₀) ≤ 1 / 4 :=
        (le_max_right _ _).trans (hgs.trans hε_le)
      have hu_ge : (3 / 4) * u₀ ≤ u s := by
        have := (div_le_iff₀ hu₀).mp h1; linarith
      have hv_ge : m * u s / 2 ≤ v s := by
        have := (div_le_iff₀ (mul_pos hm hu₀)).mp h2
        nlinarith
      have hbd := huv_bd s hs.1
      exact ⟨⟨hu_ge, (le_abs_self (u s)).trans hbd.1.le⟩,
        ⟨hv_ge, (le_abs_self (v s)).trans hbd.2.le⟩⟩
    have hpos_on : ∀ s ∈ Icc 0 tstar,
        u s ∈ Icc 0 r₀ ∧ v s ∈ Icc (m * u s / 2) r₀ := fun s hs ↦
      ⟨⟨by linarith [(hbox s hs).1.1], (hbox s hs).1.2⟩, (hbox s hs).2⟩
    rcases le_max_iff.mp hg_eq.symm.le with hu_case | hv_case
    · let Sx : Set ℝ := {s ∈ Icc 0 tstar | u₀ ≤ u s}
      have hSx_closed : IsClosed Sx :=
        (hu_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let t₀ : ℝ := sSup Sx
      have ht₀_mem : t₀ ∈ Sx :=
        hSx_closed.csSup_mem ⟨0, ⟨le_rfl, htstar_mem.1.1⟩, le_rfl⟩ ⟨tstar, fun _ h ↦ h.1.2⟩
      have hu_ts_lt : u tstar < u₀ := by
        have : ε ≤ (u₀ - u tstar) / u₀ := hu_case
        have : ε * u₀ ≤ u₀ - u tstar := (le_div_iff₀ hu₀).mp this
        linarith [mul_pos hε_pos hu₀]
      have ht₀_lt : t₀ < tstar := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
        have := h ▸ ht₀_mem.2; linarith
      have hsub_t0 : Icc t₀ tstar ⊆ Ici (0 : ℝ) :=
        fun (s : ℝ) (hs : s ∈ Icc t₀ tstar) ↦ ht₀_mem.1.1.trans hs.1
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        (V := fun s ↦ u₀ - u s) (V' := fun s ↦ -(s₁ * (f (x s)).1)) (lam := 0)
        (continuousOn_const.sub (hu_cont.mono hsub_t0))
        (fun s hs ↦ (hu_deriv s (ht₀_mem.1.1.trans hs.1)).const_sub u₀)
        (fun s hs ↦ by
          have hs_ts : s ∈ Icc 0 tstar := ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩
          have hb := hpos_on s hs_ts
          have hu'_ge : 0 ≤ s₁ * (f (x s)).1 := by
            by_cases hvm : v s ≤ m * u s
            · exact (hwedge (x s) hb.1 hb.2 hvm).1
            · exact (mul_nonneg hc.le (sq_nonneg _)).trans
                (hdrift (x s) hb.1 ⟨(not_le.mp hvm).le, hb.2.2⟩)
          simpa using hu'_ge) ⟨ht₀_lt.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron; linarith [ht₀_mem.2]
    · let Sv : Set ℝ := {s ∈ Icc 0 tstar | 0 ≤ v s - m * u s}
      have hSv_closed : IsClosed Sv :=
        ((hv_cont.mono Icc_subset_Ici_self).sub
          (continuousOn_const.mul (hu_cont.mono Icc_subset_Ici_self))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let t₀ : ℝ := sSup Sv
      have ht₀_mem : t₀ ∈ Sv :=
        hSv_closed.csSup_mem ⟨0, ⟨le_rfl, htstar_mem.1.1⟩, sub_nonneg.mpr hv₀_ge⟩
          ⟨tstar, fun _ h ↦ h.1.2⟩
      have hmv_gt : 0 < m * u tstar - v tstar := by
        have := (le_div_iff₀ (mul_pos hm hu₀)).mp hv_case
        linarith [mul_pos hε_pos (mul_pos hm hu₀)]
      have ht₀_lt : t₀ < tstar := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
        have : 0 ≤ v tstar - m * u tstar := h ▸ ht₀_mem.2; linarith
      have hv_le_on : ∀ s ∈ Ico t₀ tstar, v s ≤ m * u s := fun s hs ↦ by
        by_cases hst : s = t₀
        · have hdiff_cont : ContinuousWithinAt (fun r ↦ m * u r - v r) (Ioc t₀ tstar) t₀ :=
            (((continuousOn_const.mul hu_cont).sub hv_cont) t₀ ht₀_mem.1.1).mono
              fun r hr ↦ ht₀_mem.1.1.trans hr.1.le
          have hne : (𝓝[Ioc t₀ tstar] t₀).NeBot := by
            rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
          have hnn : 0 ≤ m * u t₀ - v t₀ := ge_of_tendsto hdiff_cont
            (eventually_nhdsWithin_of_forall fun r hr ↦ by
              by_contra hlt_r; push Not at hlt_r
              exact not_le_of_gt hr.1 (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩
                ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, sub_nonneg.mpr (by linarith)⟩))
          rw [hst]; linarith
        · by_contra hgt_v; push Not at hgt_v
          exact not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst))
            (le_csSup ⟨tstar, fun _ h ↦ h.1.2⟩
              ⟨⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩, sub_nonneg.mpr hgt_v.le⟩)
      have hsub_t0 : Icc t₀ tstar ⊆ Ici (0 : ℝ) :=
        fun (s : ℝ) (hs : s ∈ Icc t₀ tstar) ↦ ht₀_mem.1.1.trans hs.1
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        (V := fun s ↦ m * u s - v s)
        (V' := fun s ↦ m * (s₁ * (f (x s)).1) - s₂ * (f (x s)).2) (lam := 0)
        ((continuousOn_const.mul (hu_cont.mono hsub_t0)).sub (hv_cont.mono hsub_t0))
        (fun s hs ↦ ((hu_deriv s (ht₀_mem.1.1.trans hs.1)).const_mul m).sub
          (hv_deriv s (ht₀_mem.1.1.trans hs.1)))
        (fun s hs ↦ by
          have hs_ts : s ∈ Icc 0 tstar := ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩
          have hb := hpos_on s hs_ts
          simpa using (hwedge (x s) hb.1 hb.2 (hv_le_on s hs)).2)
        ⟨ht₀_lt.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron
      linarith [sub_nonneg.mp ht₀_mem.2]
  let T : ℝ := r₀ / (c * u₀ ^ 2) + 1
  have hT_pos : 0 < T := by positivity
  have hgrow := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -(u s - c * u₀ ^ 2 * s))
    (V' := fun s ↦ -(s₁ * (f (x s)).1 - c * u₀ ^ 2)) (lam := 0)
    ((hu_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.mul continuousOn_id)).neg
    (fun s hs ↦ ((hu_deriv s hs.1).sub
      (((hasDerivWithinAt_id s (Ici s)).const_mul (c * u₀ ^ 2)).congr_deriv (by ring))).neg)
    (fun s hs ↦ by
      have hi := hinv s hs.1
      have hbd := huv_bd s hs.1
      have hu_in : u s ∈ Icc 0 r₀ := ⟨hu₀.le.trans hi.1, (le_abs_self _).trans hbd.1.le⟩
      have hv_in : v s ∈ Icc (m * u s) r₀ := ⟨hi.2, (le_abs_self _).trans hbd.2.le⟩
      have hd_ge := hdrift (x s) hu_in hv_in
      change c * u s ^ 2 ≤ s₁ * (f (x s)).1 at hd_ge
      have hsq : c * u₀ ^ 2 ≤ c * u s ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hi.1) hc.le
      simp only [zero_mul, neg_zero]; linarith)
    ⟨hT_pos.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, mul_zero, sub_zero] at hgrow
  have hT_bd : u T ≤ r₀ := (le_abs_self _).trans (huv_bd T hT_pos.le).1.le
  have hT_val : c * u₀ ^ 2 * T = r₀ + c * u₀ ^ 2 := by
    dsimp [T]; field_simp [hc.ne', hu₀.ne']
  nlinarith [sq_pos_of_pos hu₀]

/-- Local boundary exit from `physicalDomain` at `x = 0` (`s = -1`, `(f p₀).1 < 0`)
or `x = 1` (`s = 1`, `0 < (f p₀).1`) via local Picard–Lindelöf existence and the Mean Value
Theorem. -/
theorem local_exit_from_physicalDomain_of_drift {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hf : ContDiff ℝ 1 f)
    (hbdy : (s = -1 → p₀.1 = 0) ∧ (s = 1 → p₀.1 = 1)) (hdrift : 0 < s * (f p₀).1) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol f univ p₀ T x ∧ x T ∉ physicalDomain := by
  obtain ⟨δ, hδ, x, hx⟩ := ODE.exists_localForwardODESol isOpen_univ
    (locallyLipschitzOn_of_contDiff hf) (mem_univ p₀)
  let g : ℝ → ℝ := fun t ↦ s * (f (x t)).1
  have hg_cont : ContinuousWithinAt g (Icc 0 δ) 0 := by
    have hfx : ContinuousWithinAt (fun t ↦ (f (x t)).1) (Icc 0 δ) 0 :=
      (continuous_fst.comp hf.continuous).continuousAt.comp_continuousWithinAt
        (hx.continuousOn 0 ⟨le_rfl, hδ.le⟩)
    exact continuousAt_const.continuousWithinAt.mul hfx
  have hg0 : 0 < g 0 := by simpa [g, hx.apply_zero] using hdrift
  obtain ⟨r, hr, hpos_on⟩ := Metric.continuousWithinAt_iff.mp hg_cont (g 0) hg0
  let T : ℝ := min (δ / 2) (r / 2)
  have hT_pos : 0 < T := lt_min (half_pos hδ) (half_pos hr)
  have hT_le : T ≤ δ := (min_le_left _ _).trans (half_lt_self hδ).le
  have hxT : ODE.IsLocalForwardODESol f univ p₀ T x := hx.restrict_Icc hT_pos.le hT_le
  have hslope : ∀ t ∈ Icc 0 T, 0 < s * (f (x t)).1 := fun t ht ↦ by
    have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.trans hT_le⟩
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
    have hd := hpos_on htδ hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hmvt := exists_hasDerivAt_eq_slope (fun t ↦ s * (x t).1)
    (fun t ↦ s * (f (x t)).1) hT_pos
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hxT.continuousOn))
    (fun t ht ↦ by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hxT.hasDerivAt ht)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using hd.const_mul s)
  obtain ⟨c, hc_mem, hceq⟩ := hmvt
  have hc_pos : 0 < s * (f (x c)).1 := hslope c (Ioo_subset_Icc_self hc_mem)
  have hinc : s * p₀.1 < s * (x T).1 := by
    rw [hxT.apply_zero, sub_zero] at hceq
    have hdiff := (eq_div_iff hT_pos.ne').mp hceq
    nlinarith
  refine ⟨T, hT_pos, x, hxT, fun hmem ↦ ?_⟩
  have hx_in := (mem_physicalDomain_iff.mp hmem).1
  rcases hs with rfl | rfl
  · rw [hbdy.2 rfl] at hinc; linarith [hx_in.2]
  · rw [hbdy.1 rfl] at hinc; linarith [hx_in.1]

/-- Specialization of `local_exit_from_physicalDomain_of_drift` to the left boundary `x = 0`. -/
theorem local_exit_of_fst_zero_neg {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hx₀ : p₀.1 = 0) (hf1 : (f p₀).1 < 0) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol f univ p₀ T x ∧ x T ∉ physicalDomain :=
  local_exit_from_physicalDomain_of_drift (Or.inr rfl) hf
    ⟨fun _ ↦ hx₀, fun h ↦ by norm_num at h⟩ (by linarith)

/-- Specialization of `local_exit_from_physicalDomain_of_drift` to the right boundary `x = 1`. -/
theorem local_exit_of_fst_one_pos {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hx₀ : p₀.1 = 1) (hf1 : 0 < (f p₀).1) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol f univ p₀ T x ∧ x T ∉ physicalDomain :=
  local_exit_from_physicalDomain_of_drift (Or.inl rfl) hf
    ⟨fun h ↦ by norm_num at h, fun _ ↦ hx₀⟩ (by linarith)

end Papers.arxiv_2604_21770
