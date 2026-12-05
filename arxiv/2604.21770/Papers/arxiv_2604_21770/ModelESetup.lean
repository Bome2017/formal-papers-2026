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

public import Papers.arxiv_2604_21770.FieldEquations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Model E Setup, Invariant Manifolds, Global Existence, and Equilibrium Classification

Foundational setup for Model E (`Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`) from Section 3.3.1,
Section 4, and Appendix Table 3 of Halder et al. (`arXiv:2604.21770v2`) for the regularized
planar vector field `vfE w α δ`:

* **Critical points and Jacobian**: `ptE0`–`ptE6`, Table 3 caption expressions `psiE_O`,
  `psiE_M`, `psiE_N`, exact Jacobian `jacE`, and `hasFDerivAt_vfE`.
* **Invariant manifolds and global existence**: positive invariance of all four boundary lines
  `x = 0`, `x = 1`, `z = 0`, and `z = 1`, local trapping `vfE_mem_physicalDomain_of_local`, and
  unconditional unique global forward ODE existence on `physicalDomain`
  (`isGlobalForwardODESol_vfE`) for all `w, α, δ : ℝ`.
* **Equilibrium classification**: complete characterization `vfE_eq_zero_iff_mem_physicalDomain`
  (`0 < α`, `0 ≤ w`) and non-existence of interior scaling equilibria for `δ ≤ 3 * (1 + w)`
  (`no_scaling_equilibrium_vfE_of_le`, in particular for `δ ≤ 0`).

## Main declarations

* `ptE0`, `ptE1`, `ptE2`, `ptE3`, `ptE4`, `ptE5`, `ptE6`, `psiE_O`, `psiE_M`, `psiE_N`, `jacE`
* `hasFDerivAt_vfE`, `vfE_snd`, `isPositivelyInvariant_vfE_boundaries`,
  `vfE_mem_physicalDomain_of_local`, `isGlobalForwardODESol_vfE`
* `vfE_ptE0_eq_zero` .. `vfE_ptE6_eq_zero`, `vfE_eq_zero_iff_mem_physicalDomain`,
  `no_scaling_equilibrium_vfE_of_le`, `no_scaling_equilibrium_vfE_of_nonpos`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.3.1 (lines 781–870), Sec. 4 (lines 1017–1027), and Appendix Table 3
  (`\label{tab:model3-positive-w}`, lines 1416–1453 and caption lines 1507–1509).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical Points, Caption Auxiliary Expressions, and Jacobian -/

/-- Critical point `E₀ = (0, 0)`. -/
def ptE0 : ℝ × ℝ := (0, 0)

/-- Definitional equation for `ptE0`. -/
theorem ptE0_def : ptE0 = (0, 0) := by rfl

/-- Evaluation lemma for `ptE0`. -/
@[simp, grind =] theorem ptE0_apply : ptE0 = (0, 0) := by rfl

/-- Critical point `E₁ = (1, 0)`. -/
def ptE1 : ℝ × ℝ := (1, 0)

/-- Definitional equation for `ptE1`. -/
theorem ptE1_def : ptE1 = (1, 0) := by rfl

/-- Evaluation lemma for `ptE1`. -/
@[simp, grind =] theorem ptE1_apply : ptE1 = (1, 0) := by rfl

/-- Critical point `E₂ = (0, 1)`. -/
def ptE2 : ℝ × ℝ := (0, 1)

/-- Definitional equation for `ptE2`. -/
theorem ptE2_def : ptE2 = (0, 1) := by rfl

/-- Evaluation lemma for `ptE2`. -/
@[simp, grind =] theorem ptE2_apply : ptE2 = (0, 1) := by rfl

/-- Critical point `E₃ = (1, 1)`. -/
def ptE3 : ℝ × ℝ := (1, 1)

/-- Definitional equation for `ptE3`. -/
theorem ptE3_def : ptE3 = (1, 1) := by rfl

/-- Evaluation lemma for `ptE3`. -/
@[simp, grind =] theorem ptE3_apply : ptE3 = (1, 1) := by rfl

/-- Dark-matter-dominated de Sitter equilibrium `E₄ = (1, 3 / (3 + α))`. -/
noncomputable def ptE4 (α : ℝ) : ℝ × ℝ := (1, 3 / (3 + α))

/-- Definitional equation for `ptE4`. -/
theorem ptE4_def (α : ℝ) : ptE4 α = (1, 3 / (3 + α)) := by rfl

/-- Evaluation lemma for `ptE4`. -/
@[simp, grind =] theorem ptE4_apply (α : ℝ) : ptE4 α = (1, 3 / (3 + α)) := by rfl

/-- Accelerating scaling equilibrium `E₅ = (3 (1 + w) / δ, (δ - 3 w) / (δ - 3 w + α))`. -/
noncomputable def ptE5 (w α δ : ℝ) : ℝ × ℝ :=
  (3 * (1 + w) / δ, (δ - 3 * w) / (δ - 3 * w + α))

/-- Definitional equation for `ptE5`. -/
theorem ptE5_def (w α δ : ℝ) :
    ptE5 w α δ = (3 * (1 + w) / δ, (δ - 3 * w) / (δ - 3 * w + α)) := by rfl

/-- Evaluation lemma for `ptE5`. -/
@[simp, grind =] theorem ptE5_apply (w α δ : ℝ) :
    ptE5 w α δ = (3 * (1 + w) / δ, (δ - 3 * w) / (δ - 3 * w + α)) := by rfl

/-- Boundary continuum of critical points `E₆(x_c) = (x_c, 0)` when `δ = 3 * w`. -/
def ptE6 (xc : ℝ) : ℝ × ℝ := (xc, 0)

/-- Definitional equation for `ptE6`. -/
theorem ptE6_def (xc : ℝ) : ptE6 xc = (xc, 0) := by rfl

/-- Evaluation lemma for `ptE6`. -/
@[simp, grind =] theorem ptE6_apply (xc : ℝ) : ptE6 xc = (xc, 0) := by rfl

/-- Table 3 caption denominator `O = 4 δ (3 w - α - δ)` for `E₅` eigenvalues. -/
def psiE_O (w α δ : ℝ) : ℝ := 4 * δ * (3 * w - α - δ)

/-- Definitional equation for `psiE_O`. -/
theorem psiE_O_def (w α δ : ℝ) : psiE_O w α δ = 4 * δ * (3 * w - α - δ) := by rfl

/-- Evaluation lemma for `psiE_O`. -/
@[simp, grind =] theorem psiE_O_apply (w α δ : ℝ) :
    psiE_O w α δ = 4 * δ * (3 * w - α - δ) := by rfl

/-- Table 3 caption numerator `M = -3 α (1 + w) (3 w - δ)` for `E₅` eigenvalues. -/
def psiE_M (w α δ : ℝ) : ℝ := -3 * α * (1 + w) * (3 * w - δ)

/-- Definitional equation for `psiE_M`. -/
theorem psiE_M_def (w α δ : ℝ) : psiE_M w α δ = -3 * α * (1 + w) * (3 * w - δ) := by rfl

/-- Evaluation lemma for `psiE_M`. -/
@[simp, grind =] theorem psiE_M_apply (w α δ : ℝ) :
    psiE_M w α δ = -3 * α * (1 + w) * (3 * w - δ) := by rfl

/-- Table 3 caption discriminant `N` for `E₅` eigenvalues `(M ± √N) / O`. -/
def psiE_N (w α δ : ℝ) : ℝ :=
  3 * α ^ 2 * (1 + w) * (3 * w - δ) *
    (9 * w + 9 * w ^ 2 - 27 * δ - 27 * w * δ + 8 * δ ^ 2)

/-- Definitional equation for `psiE_N`. -/
theorem psiE_N_def (w α δ : ℝ) :
    psiE_N w α δ =
      3 * α ^ 2 * (1 + w) * (3 * w - δ) *
        (9 * w + 9 * w ^ 2 - 27 * δ - 27 * w * δ + 8 * δ ^ 2) := by rfl

/-- Evaluation lemma for `psiE_N`. -/
@[simp, grind =] theorem psiE_N_apply (w α δ : ℝ) :
    psiE_N w α δ =
      3 * α ^ 2 * (1 + w) * (3 * w - δ) *
        (9 * w + 9 * w ^ 2 - 27 * δ - 27 * w * δ + 8 * δ ^ 2) := by rfl

/-- Exact `2 × 2` Jacobian matrix of `vfE w α δ` at `p = (x, z)`. -/
noncomputable def jacE (w α δ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    ((1 - 2 * p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2))
    (p.1 * (1 - p.1) * (δ - 3 * w + α))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

/-- Definitional equation for `jacE`. -/
theorem jacE_def (w α δ : ℝ) (p : ℝ × ℝ) :
    jacE w α δ p =
      mat2
        ((1 - 2 * p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2))
        (p.1 * (1 - p.1) * (δ - 3 * w + α))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Evaluation lemma for `jacE`. -/
@[simp, grind =] theorem jacE_apply (w α δ : ℝ) (p : ℝ × ℝ) :
    jacE w α δ p =
      mat2
        ((1 - 2 * p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2))
        (p.1 * (1 - p.1) * (δ - 3 * w + α))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Exact Fréchet derivative of `vfE w α δ` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_vfE (w α δ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfE w α δ) (ODE.prodMatrixCLM (jacE w α δ p)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfE w α δ q).1)
      (((1 - 2 * p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * (1 - p.1) * (δ - 3 * w + α)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := hx.mul ((hasFDerivAt_const (1 : ℝ) p).sub hx)
    have hb := ((((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (-δ)).add
      (((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (3 * w))).add (hz.const_mul α)
    have hfun : (fun q : ℝ × ℝ ↦ (vfE w α δ q).1) =
        fun q ↦ q.1 * (1 - q.1) * (-δ * (1 - q.2) + 3 * w * (1 - q.2) + α * q.2) := by
      ext q; simp [vfE_apply]
    rw [hfun]
    convert ha.mul hb using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hvf : vfE w α δ = fun q ↦ ((vfE w α δ q).1, regZ w α q) := by
    ext q <;> simp [vfE_apply, regZ_apply]
  rw [hvf, jacE_apply]
  exact hasFDerivAt_prod_of_clm hf1 (hasFDerivAt_regZ w α p)

/-! ### 2. Boundary Invariance and Unconditional Global Existence -/

/-- The first component of `vfE w α δ` vanishes along `x = 0`. -/
theorem vfE_fst_zero (w α δ z : ℝ) : (vfE w α δ (0, z)).1 = 0 := by simp [vfE_apply]

/-- The first component of `vfE w α δ` vanishes along `x = 1`. -/
theorem vfE_fst_one (w α δ z : ℝ) : (vfE w α δ (1, z)).1 = 0 := by simp [vfE_apply]

/-- The second component of `vfE w α δ` vanishes along `z = 0`. -/
theorem vfE_snd_zero (w α δ x : ℝ) : (vfE w α δ (x, 0)).2 = 0 := by simp [vfE_apply]

/-- The second component of `vfE w α δ` vanishes along `z = 1`. -/
theorem vfE_snd_one (w α δ x : ℝ) : (vfE w α δ (x, 1)).2 = 0 := by simp [vfE_apply]

/-- The second component of `vfE w α δ` coincides with the shared component `regZ w α`. -/
theorem vfE_snd (w α δ : ℝ) (p : ℝ × ℝ) : (vfE w α δ p).2 = regZ w α p := by
  rw [vfE_def]

private lemma hasDerivWithinAt_fst_vfE {w α δ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfE w α δ) univ p₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (x r).1) ((vfE w α δ (x s)).1) (Icc 0 T) s := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt hs)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using hd

private lemma hasDerivWithinAt_snd_vfE {w α δ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfE w α δ) univ p₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (x r).2) (regZ w α (x s)) (Icc 0 T) s := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt hs)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', vfE_snd] using hd

private lemma zero_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : u 0 = 0) : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
  have hge := nonneg_of_hasDerivWithinAt_mul_factor hg hu (le_of_eq hu0.symm) t ht
  have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -u s) hg
    (fun s hs ↦ ((hu s hs).neg).congr_deriv (by ring)) (by linarith) t ht
  linarith

/-- All four boundary lines `x = 0`, `x = 1`, `z = 0`, and `z = 1` are positively invariant
manifolds under `vfE w α δ` for all parameters `(w, α, δ)`. -/
theorem isPositivelyInvariant_vfE_boundaries (w α δ : ℝ) :
    ODE.IsPositivelyInvariant (vfE w α δ) {p : ℝ × ℝ | p.1 = 0} ∧
    ODE.IsPositivelyInvariant (vfE w α δ) {p : ℝ × ℝ | p.1 = 1} ∧
    ODE.IsPositivelyInvariant (vfE w α δ) {p : ℝ × ℝ | p.2 = 0} ∧
    ODE.IsPositivelyInvariant (vfE w α δ) {p : ℝ × ℝ | p.2 = 1} := by
  refine ⟨fun x hx hx₀ t ht ↦ ?_, fun x hx hx₀ t ht ↦ ?_,
    fun x hx hx₀ t ht ↦ ?_, fun x hx hx₀ t ht ↦ ?_⟩
  · have hloc := hx.restrict_Icc ht
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    exact zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ (x s).1)
      (g := fun s ↦ (1 - (x s).1) * (-δ * (1 - (x s).2) + 3 * w * (1 - (x s).2) + α * (x s).2))
      (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_fst_vfE hloc hs).congr_deriv (by simp [vfE_apply]; ring))
      hx₀ t ⟨ht, le_rfl⟩
  · have hloc := hx.restrict_Icc ht
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    have h1x := zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).1)
      (g := fun s ↦ -(x s).1 * (-δ * (1 - (x s).2) + 3 * w * (1 - (x s).2) + α * (x s).2))
      (by fun_prop)
      (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub
        (hasDerivWithinAt_fst_vfE hloc hs)).congr_deriv (by simp [vfE_apply]; ring))
      (by simp [show (x 0).1 = 1 from hx₀]) t ⟨ht, le_rfl⟩
    change (x t).1 = 1; linarith
  · have hloc := hx.restrict_Icc ht
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    exact zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ (x s).2)
      (g := fun s ↦ (3 / 2) * (1 - (x s).2) *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3))
      (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_snd_vfE hloc hs).congr_deriv (by simp [regZ_apply]; ring))
      hx₀ t ⟨ht, le_rfl⟩
  · have hloc := hx.restrict_Icc ht
    have hx_cont := hloc.continuousOn
    have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 t) :=
      continuous_fst.comp_continuousOn hx_cont
    have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
      continuous_snd.comp_continuousOn hx_cont
    have h1z := zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).2)
      (g := fun s ↦ -((3 / 2) * (x s).2 *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3)))
      (by fun_prop)
      (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub
        (hasDerivWithinAt_snd_vfE hloc hs)).congr_deriv (by simp [regZ_apply]; ring))
      (by simp [show (x 0).2 = 1 from hx₀]) t ⟨ht, le_rfl⟩
    change (x t).2 = 1; linarith

/-- Any local forward solution of `vfE w α δ` starting in `physicalDomain` remains in
`physicalDomain` on `[0, T]`. -/
theorem vfE_mem_physicalDomain_of_local {w α δ : ℝ} {T : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ physicalDomain) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfE w α δ) univ p₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ physicalDomain := by
  have hx_cont := hx.continuousOn
  have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx_cont
  have hx2_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx_cont
  have hp₀' : x 0 ∈ physicalDomain := by rwa [hx.apply_zero]
  have hp₀_mem := mem_physicalDomain_iff.mp hp₀'
  have hz := z_mem_Icc_of_regZ (f := vfE w α δ) (vfE_snd w α δ) hx hp₀_mem.2
  have hx_nn : ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 := nonneg_of_hasDerivWithinAt_mul_factor
    (g := fun s ↦ (1 - (x s).1) * (-δ * (1 - (x s).2) + 3 * w * (1 - (x s).2) + α * (x s).2))
    (by fun_prop)
    (fun s hs ↦ (hasDerivWithinAt_fst_vfE hx hs).congr_deriv (by simp [vfE_apply]; ring))
    hp₀_mem.1.1
  have hx_le1 : ∀ t ∈ Icc 0 T, (x t).1 ≤ 1 := fun t ht ↦ by
    have h1x := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).1)
      (g := fun s ↦ -(x s).1 * (-δ * (1 - (x s).2) + 3 * w * (1 - (x s).2) + α * (x s).2))
      (by fun_prop)
      (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub
        (hasDerivWithinAt_fst_vfE hx hs)).congr_deriv (by simp [vfE_apply]; ring))
      (sub_nonneg.mpr hp₀_mem.1.2) t ht
    linarith
  exact fun t ht ↦ mem_physicalDomain_iff.mpr ⟨⟨hx_nn t ht, hx_le1 t ht⟩, hz t ht⟩

/-- **Unconditional positive invariance and global existence for Model E**: for all `w, α, δ : ℝ`
(regardless of the sign of `δ`), `physicalDomain` is positively invariant under `vfE w α δ` and
every initial state in `physicalDomain` admits a unique global forward solution in
`physicalDomain`. -/
theorem isGlobalForwardODESol_vfE (w α δ : ℝ) :
    ODE.IsPositivelyInvariant (vfE w α δ) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfE w α δ) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfE w α δ) physicalDomain p₀ y →
          EqOn y x (Ici 0) :=
  isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfE w α δ)
    fun _ _ _ hp₀ _ hx ↦ vfE_mem_physicalDomain_of_local hp₀ hx

/-! ### 3. Complete Equilibrium Classification -/

/-- `E₀ = (0, 0)` is an equilibrium of `vfE w α δ`. -/
theorem vfE_ptE0_eq_zero (w α δ : ℝ) : vfE w α δ ptE0 = 0 := by ext <;> simp [vfE_apply, ptE0_apply]

/-- `E₁ = (1, 0)` is an equilibrium of `vfE w α δ`. -/
theorem vfE_ptE1_eq_zero (w α δ : ℝ) : vfE w α δ ptE1 = 0 := by ext <;> simp [vfE_apply, ptE1_apply]

/-- `E₂ = (0, 1)` is an equilibrium of `vfE w α δ`. -/
theorem vfE_ptE2_eq_zero (w α δ : ℝ) : vfE w α δ ptE2 = 0 := by ext <;> simp [vfE_apply, ptE2_apply]

/-- `E₃ = (1, 1)` is an equilibrium of `vfE w α δ`. -/
theorem vfE_ptE3_eq_zero (w α δ : ℝ) : vfE w α δ ptE3 = 0 := by ext <;> simp [vfE_apply, ptE3_apply]

/-- `E₄ = (1, 3 / (3 + α))` is an equilibrium of `vfE w α δ` whenever `3 + α ≠ 0`. -/
theorem vfE_ptE4_eq_zero (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (δ : ℝ) : vfE w α δ (ptE4 α) = 0 := by
  ext
  · simp [vfE_apply, ptE4_apply]
  · simp only [vfE_apply, ptE4_apply, sub_self, mul_zero, add_zero, one_mul, Prod.snd_zero]
    rw [mul_eq_zero]; right; field_simp [h3α]; ring

/-- `E₅` is an equilibrium of `vfE w α δ` whenever `δ ≠ 0` and `δ - 3 * w + α ≠ 0`. -/
theorem vfE_ptE5_eq_zero {w α δ : ℝ} (hδ : δ ≠ 0) (hD : δ - 3 * w + α ≠ 0) :
    vfE w α δ (ptE5 w α δ) = 0 := by
  ext <;> simp only [vfE_apply, ptE5_apply, Prod.fst_zero, Prod.snd_zero] <;>
    field_simp [hδ, hD] <;> ring

/-- Every point `E₆(x_c) = (x_c, 0)` is an equilibrium of `vfE w α (3 * w)`. -/
theorem vfE_ptE6_eq_zero (w α xc : ℝ) : vfE w α (3 * w) (ptE6 xc) = 0 := by
  ext <;> simp [vfE_apply, ptE6_apply]

/-- Complete equilibrium classification of `vfE w α δ` in `physicalDomain` (`0 < α`, `0 ≤ w`):
every equilibrium in `[0, 1] × [0, 1]` is `E₀`, `E₁`, `E₂`, `E₃`, `E₄`, `E₅` (when
`3 * (1 + w) < δ`), or on the `z = 0` continuum `E₆` (when `δ = 3 * w`). -/
theorem vfE_eq_zero_iff_mem_physicalDomain {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfE w α δ p = 0 ↔
      p = ptE0 ∨ p = ptE1 ∨ p = ptE2 ∨ p = ptE3 ∨ p = ptE4 α ∨
        (3 * (1 + w) < δ ∧ p = ptE5 w α δ) ∨ (δ = 3 * w ∧ p.2 = 0) := by
  have hp_in := mem_physicalDomain_iff.mp hp
  constructor
  · intro hzero
    have hf1 : (vfE w α δ p).1 = 0 := congrArg Prod.fst hzero
    have hf2 : (vfE w α δ p).2 = 0 := congrArg Prod.snd hzero
    simp only [vfE_apply] at hf1 hf2
    by_cases hz0 : p.2 = 0
    · rw [hz0] at hf1
      have hfac : p.1 * (1 - p.1) * (3 * w - δ) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hxx | hδw
      · rcases mul_eq_zero.mp hxx with hx0 | h1x
        · exact Or.inl (Prod.ext hx0 hz0)
        · exact Or.inr (Or.inl (Prod.ext (by rw [ptE1_apply]; linarith) hz0))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, hz0⟩)))))
    · by_cases hz1 : p.2 = 1
      · rw [hz1] at hf1
        have hfac : p.1 * (1 - p.1) * α = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hxx | hα0
        · rcases mul_eq_zero.mp hxx with hx0 | h1x
          · exact Or.inr (Or.inr (Or.inl (Prod.ext hx0 hz1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (by rw [ptE3_apply]; linarith) hz1))))
        · exact False.elim (hα.ne' hα0)
      · have hz_pos : 0 < p.2 := lt_of_le_of_ne hp_in.2.1 (Ne.symm hz0)
        have hz_lt1 : p.2 < 1 := lt_of_le_of_ne hp_in.2.2 hz1
        have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
        have hpre : (3 / 2 : ℝ) * p.2 * (1 - p.2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hz0) h1z
        have hreg : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by
          have := (mul_eq_zero.mp hf2).resolve_left hpre; linarith
        have h1wx : 0 < 1 + w * (1 - p.1) := by nlinarith [hp_in.1.2]
        have hx_pos : 0 < p.1 := by
          by_contra hx_le; push Not at hx_le
          have hle0 : α * p.1 * p.2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα.le hx_le) hz_pos.le
          have hpos : 0 < 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by positivity
          linarith
        by_cases hx1 : p.1 = 1
        · rw [hx1] at hreg
          have hz_eq : p.2 = 3 / (3 + α) := by
            field_simp [show (3 : ℝ) + α ≠ 0 by linarith]; linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hx1 hz_eq)))))
        · have hx_lt1 : p.1 < 1 := lt_of_le_of_ne hp_in.1.2 hx1
          have hxx : p.1 * (1 - p.1) ≠ 0 :=
            mul_ne_zero hx_pos.ne' (sub_ne_zero.mpr (Ne.symm hx1))
          have hlin1 : α * p.2 = (δ - 3 * w) * (1 - p.2) := by
            have := (mul_eq_zero.mp hf1).resolve_left hxx; linarith
          have hmul : (3 * (1 + w) - δ * p.1) * (1 - p.2) = 0 := by
            linear_combination p.1 * hlin1 - hreg
          have hδx : δ * p.1 = 3 * (1 + w) := by
            have := (mul_eq_zero.mp hmul).resolve_right h1z; linarith
          have hδ_gt : 3 * (1 + w) < δ := by
            have h3w : 0 < 3 * (1 + w) := by linarith
            nlinarith
          have hδ_pos : 0 < δ := by linarith
          have hD_pos : 0 < δ - 3 * w + α := by linarith
          have hx_eq : p.1 = 3 * (1 + w) / δ := eq_div_of_mul_eq hδ_pos.ne' (by linarith)
          have hz_eq : p.2 = (δ - 3 * w) / (δ - 3 * w + α) := by
            field_simp [hD_pos.ne']; linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hδ_gt, Prod.ext hx_eq hz_eq⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hδ, rfl⟩ | ⟨rfl, hp2⟩)
    · exact vfE_ptE0_eq_zero w α δ
    · exact vfE_ptE1_eq_zero w α δ
    · exact vfE_ptE2_eq_zero w α δ
    · exact vfE_ptE3_eq_zero w α δ
    · exact vfE_ptE4_eq_zero w (by linarith : 3 + α ≠ 0) δ
    · exact vfE_ptE5_eq_zero (by linarith) (by linarith)
    · ext <;> simp [vfE_apply, hp2]

/-- Whenever `0 < α`, `0 ≤ w`, and `δ ≤ 3 * (1 + w)` (in particular whenever `δ ≤ 0` or `δ < 0`),
`vfE w α δ` has no equilibrium in the strict interior `Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem no_scaling_equilibrium_vfE_of_le {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hδ : δ ≤ 3 * (1 + w)) :
    ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, vfE w α δ p ≠ 0 := by
  intro p hp hzero
  have hp_phys : p ∈ physicalDomain :=
    mem_physicalDomain_iff.mpr ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  rcases (vfE_eq_zero_iff_mem_physicalDomain hα hw hp_phys).mp hzero with
    rfl | rfl | rfl | rfl | rfl | ⟨hgt, _⟩ | ⟨_, hp2⟩
  · exact hp.1.1.ne' rfl
  · exact hp.1.2.ne rfl
  · exact hp.2.2.ne rfl
  · exact hp.1.2.ne rfl
  · exact hp.1.2.ne rfl
  · linarith
  · exact hp.2.1.ne' hp2

/-- Whenever `0 < α`, `0 ≤ w`, and `δ ≤ 0`, `vfE w α δ` has no equilibrium in the strict
interior `Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem no_scaling_equilibrium_vfE_of_nonpos {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hδ : δ ≤ 0) :
    ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, vfE w α δ p ≠ 0 :=
  no_scaling_equilibrium_vfE_of_le hα hw (by linarith)

end Papers.arxiv_2604_21770
