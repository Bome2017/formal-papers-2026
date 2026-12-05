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
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamical Analysis of Model A (`Q = μ H ρ_dm`)

Formalizes Section 3.1.1 and Appendix Table 1 (`A₀`–`A₄` and caption eigenvalue formulas
`λ₁,₂`) of Halder et al. (`arXiv:2604.21770v2`) for the regularized Model A planar vector field
`vfA w α μ`:

* Critical points `ptA3`, `ptA4` and caption eigenvalue polynomials `lambdaA_A`, `lambdaA_B`,
  `lambdaA_C`, plus exact Jacobian `jacA` and `hasFDerivAt_vfA`.
* Invariance of `x = 0`, `z = 0`, `z = 1` and global forward existence / positive invariance
  on `physicalDomain` for `μ ≥ 0` (`isGlobalForwardODESol_vfA`).
* Local exit and failure of positive invariance of `physicalDomain` when `μ < 0`
  (`local_exit_vfA_of_neg`, `not_isPositivelyInvariant_vfA_of_neg`), together with absence of
  interior scaling equilibria for `μ ≤ 0` (`no_scaling_equilibrium_vfA_of_nonpos`).
* Complete equilibrium classification in `physicalDomain` for `0 < α`, `0 ≤ w`, `0 < μ`
  (`vfA_eq_zero_iff_mem_physicalDomain`).
* Point-by-point eigenvalue, deceleration/EoS, and stability/instability analysis of `A₀(0, 0)`,
  `A₁(0, 1)`, `A₂(1, 1)`, `A₃(1 - μ / (3 w), 0)`, and the accelerating scaling attractor `A₄`,
  including the Hurwitz focus/node/degenerate-node trichotomy and local asymptotic stability.

## Main declarations

* `ptA3`, `ptA4`, `lambdaA_A`, `lambdaA_B`, `lambdaA_C`, `jacA`, `hasFDerivAt_vfA`
* `isGlobalForwardODESol_vfA`, `local_exit_vfA_of_neg`, `not_isPositivelyInvariant_vfA_of_neg`
* `vfA_eq_zero_iff_mem_physicalDomain`, `no_scaling_equilibrium_vfA_of_nonpos`
* `not_isLyapunovStableIn_vfA_ptA0`, `not_isLyapunovStable_vfA_ptA0_saddle`,
  `jacA_ptA0_degenerate_at_threshold`
* `not_isLyapunovStableIn_vfA_ptA1`, `not_tendsto_decelerationParam_ptA1`
* `not_isLyapunovStableIn_vfA_ptA2`, `not_isLyapunovStable_vfA_ptA2`,
  `tendsto_decelerationParam_ptA2`
* `ptA3_mem_physicalDomain`, `not_isLyapunovStableIn_vfA_ptA3`,
  `not_isLyapunovStable_vfA_ptA3_saddle`
* `ptA4_mem_interior`, `decelerationParam_ptA4`, `effectiveEosDm_ptA4`, `effectiveEosF_ptA4`,
  `jacA_ptA4_trace_eq`, `jacA_ptA4_det_eq`, `jacA_ptA4_hurwitz_trichotomy`,
  `isLocallyAsymptoticallyStable_vfA_ptA4`, `isLyapunovStableIn_vfA_ptA4`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.1.1 (lines 435–541), Table 1 (lines 1271–1296), and Table 1 caption (lines 1337–1340).

## Formalization notes

- Table 1 (`L1277–1278`) labels `A₀(0, 0)` a saddle for `μ ≥ 3 w`, whereas at the threshold
  `μ = 3 w` one eigenvalue vanishes (`jacA_ptA0_degenerate_at_threshold`, non-hyperbolic; `A₃`
  collapses onto `A₀`), though `A₀` remains unstable in `physicalDomain`.

On Model A's admissible parameter region `α > 0, μ > 0` (`L451–455`) with `w ≥ 0`, the Table 1
(`L1288`) condition `μ ≤ 3 w, w ≠ 0` gives `0 < μ ≤ 3 w`, so `A₃` lies in `physicalDomain`
(`ptA3_mem_physicalDomain`). The lemma `ptA3_not_mem_physicalDomain_of_neg` covers the `μ < 0`
regime outside this admissible region.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical-Point, Eigenvalue, and Jacobian Definitions -/

/-- Coexistence boundary equilibrium `A₃(1 - μ / (3 w), 0)` of Model A (`w ≠ 0`). -/
noncomputable def ptA3 (w μ : ℝ) : ℝ × ℝ := (1 - μ / (3 * w), 0)

theorem ptA3_def (w μ : ℝ) : ptA3 w μ = (1 - μ / (3 * w), 0) := by rfl

@[simp, grind =] theorem ptA3_apply (w μ : ℝ) : ptA3 w μ = (1 - μ / (3 * w), 0) := by rfl

/-- Accelerating scaling equilibrium `A₄` of Model A. -/
noncomputable def ptA4 (w α μ : ℝ) : ℝ × ℝ :=
  (3 * (1 + w) / (3 * (1 + w) + μ), (3 + μ) / (3 + μ + α))

theorem ptA4_def (w α μ : ℝ) :
    ptA4 w α μ = (3 * (1 + w) / (3 * (1 + w) + μ), (3 + μ) / (3 + μ + α)) := by rfl

@[simp, grind =] theorem ptA4_apply (w α μ : ℝ) :
    ptA4 w α μ = (3 * (1 + w) / (3 * (1 + w) + μ), (3 + μ) / (3 + μ + α)) := by rfl

/-- Numerator coefficient `A` in the Table 1 caption eigenvalue formula `λ₁,₂ = (A ± √B) / C`
for `A₄`. -/
def lambdaA_A (w α μ : ℝ) : ℝ :=
  -9 * α * (1 + w) * (6 * w ^ 2 + 5 * w * (3 + μ) + (3 + μ) ^ 2)

theorem lambdaA_A_def (w α μ : ℝ) :
    lambdaA_A w α μ = -9 * α * (1 + w) * (6 * w ^ 2 + 5 * w * (3 + μ) + (3 + μ) ^ 2) := by rfl

@[simp, grind =] theorem lambdaA_A_apply (w α μ : ℝ) :
    lambdaA_A w α μ = -9 * α * (1 + w) * (6 * w ^ 2 + 5 * w * (3 + μ) + (3 + μ) ^ 2) := by rfl

/-- Discriminant factor `B` in the Table 1 caption eigenvalue formula `λ₁,₂ = (A ± √B) / C`
for `A₄`. -/
def lambdaA_B (w α μ : ℝ) : ℝ :=
  3 * α ^ 2 * (1 + w) * (3 + 3 * w + μ) ^ 2 *
    (108 * w ^ 3 + 36 * w ^ 2 * (6 + μ) - (3 + μ) ^ 2 * (8 * μ - 3) -
      3 * w * (7 * μ ^ 2 + 6 * μ - 45))

theorem lambdaA_B_def (w α μ : ℝ) :
    lambdaA_B w α μ =
      3 * α ^ 2 * (1 + w) * (3 + 3 * w + μ) ^ 2 *
        (108 * w ^ 3 + 36 * w ^ 2 * (6 + μ) - (3 + μ) ^ 2 * (8 * μ - 3) -
          3 * w * (7 * μ ^ 2 + 6 * μ - 45)) := by rfl

@[simp, grind =] theorem lambdaA_B_apply (w α μ : ℝ) :
    lambdaA_B w α μ =
      3 * α ^ 2 * (1 + w) * (3 + 3 * w + μ) ^ 2 *
        (108 * w ^ 3 + 36 * w ^ 2 * (6 + μ) - (3 + μ) ^ 2 * (8 * μ - 3) -
          3 * w * (7 * μ ^ 2 + 6 * μ - 45)) := by rfl

/-- Denominator `C` in the Table 1 caption eigenvalue formula `λ₁,₂ = (A ± √B) / C` for `A₄`. -/
def lambdaA_C (w α μ : ℝ) : ℝ := 4 * (3 + 3 * w + μ) ^ 2 * (3 + α + μ)

theorem lambdaA_C_def (w α μ : ℝ) :
    lambdaA_C w α μ = 4 * (3 + 3 * w + μ) ^ 2 * (3 + α + μ) := by rfl

@[simp, grind =] theorem lambdaA_C_apply (w α μ : ℝ) :
    lambdaA_C w α μ = 4 * (3 + 3 * w + μ) ^ 2 * (3 + α + μ) := by rfl

/-- Exact `2 × 2` Jacobian matrix of `vfA w α μ` at `p = (x, z)`. -/
noncomputable def jacA (w α μ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    (-μ * (1 - p.2) + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
    (μ * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

theorem jacA_def (w α μ : ℝ) (p : ℝ × ℝ) :
    jacA w α μ p =
      mat2
        (-μ * (1 - p.2) + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        (μ * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

@[simp, grind =] theorem jacA_apply (w α μ : ℝ) (p : ℝ × ℝ) :
    jacA w α μ p =
      mat2
        (-μ * (1 - p.2) + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        (μ * p.1 + p.1 * (1 - p.1) * (α - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Exact Fréchet derivative of `vfA w α μ` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_vfA (w α μ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfA w α μ) (ODE.prodMatrixCLM (jacA w α μ p)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfA w α μ q).1)
      ((-μ * (1 - p.2) + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (μ * p.1 + p.1 * (1 - p.1) * (α - 3 * w)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (hx.const_mul (-μ)).mul ((hasFDerivAt_const (1 : ℝ) p).sub hz)
    have hb := (hx.mul ((hasFDerivAt_const (1 : ℝ) p).sub hx)).mul
      ((((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (3 * w)).add (hz.const_mul α))
    have hfun : (fun q : ℝ × ℝ ↦ (vfA w α μ q).1) =
        fun q ↦ (-μ * q.1) * (1 - q.2) +
          q.1 * (1 - q.1) * (3 * w * (1 - q.2) + α * q.2) := by
      ext q; simp [vfA_apply]
    rw [hfun]
    convert ha.add hb using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hvf : vfA w α μ = fun q ↦ ((vfA w α μ q).1, regZ w α q) := by
    ext q <;> simp [vfA_apply, regZ_apply]
  rw [hvf, jacA_apply]
  exact hasFDerivAt_prod_of_clm h1 (hasFDerivAt_regZ w α p)

/-! ### 2. Invariant Surfaces, Positive Invariance (`μ ≥ 0`), and Exit (`μ < 0`) -/

theorem vfA_fst_zero (w α μ z : ℝ) : (vfA w α μ (0, z)).1 = 0 := by simp [vfA_apply]

theorem vfA_snd_zero (w α μ x : ℝ) : (vfA w α μ (x, 0)).2 = 0 := by simp [vfA_apply]

theorem vfA_snd_one (w α μ x : ℝ) : (vfA w α μ (x, 1)).2 = 0 := by simp [vfA_apply]

theorem vfA_fst_one (w α μ z : ℝ) : (vfA w α μ (1, z)).1 = -μ * (1 - z) := by
  simp [vfA_apply]

theorem vfA_fst_one_nonpos {w α μ z : ℝ} (hμ : 0 ≤ μ) (hz : z ≤ 1) :
    (vfA w α μ (1, z)).1 ≤ 0 := by
  rw [vfA_fst_one]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr hz)

private lemma eq_zero_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : u 0 = 0) : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
  have hge := nonneg_of_hasDerivWithinAt_mul_factor hg hu (by linarith) t ht
  have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -u s) hg
    (fun s hs ↦ ((hu s hs).neg).congr_deriv (by ring)) (by linarith) t ht
  linarith

private lemma hasDerivWithinAt_fst_comp {f : ℝ × ℝ → ℝ × ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    {p₀ : ℝ × ℝ} (hx : ODE.IsLocalForwardODESol f univ p₀ T x) :
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ (x r).1) (f (x s)).1 (Icc 0 T) s := fun s hs ↦ by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)

private lemma hasDerivWithinAt_snd_comp {f : ℝ × ℝ → ℝ × ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    {p₀ : ℝ × ℝ} (hx : ODE.IsLocalForwardODESol f univ p₀ T x) :
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ (x r).2) (f (x s)).2 (Icc 0 T) s := fun s hs ↦ by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)

/-- The surfaces `x = 0`, `z = 0`, and `z = 1` are invariant manifolds for `vfA w α μ`. -/
theorem vfA_invariant_manifolds {w α μ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfA w α μ) univ p₀ T x) :
    ((x 0).1 = 0 → ∀ t ∈ Icc 0 T, (x t).1 = 0) ∧
    ((x 0).2 = 0 → ∀ t ∈ Icc 0 T, (x t).2 = 0) ∧
    ((x 0).2 = 1 → ∀ t ∈ Icc 0 T, (x t).2 = 1) := by
  have hx_cont := hx.continuousOn
  refine ⟨fun h0 ↦ eq_zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ (x s).1)
      (g := fun s ↦ -μ * (1 - (x s).2) +
        (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2)) (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_fst_comp hx s hs).congr_deriv (by simp [vfA_apply]; ring)) h0,
    fun h0 ↦ eq_zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ (x s).2)
      (g := fun s ↦ (3 / 2) * (1 - (x s).2) *
        ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3)) (by fun_prop)
      (fun s hs ↦ (hasDerivWithinAt_snd_comp hx s hs).congr_deriv (by simp [vfA_apply]; ring)) h0,
    fun h1 t ht ↦ ?_⟩
  have h1z := eq_zero_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).2)
    (g := fun s ↦ -((3 / 2) * (x s).2 *
      ((1 + w * (1 - (x s).1)) * (1 - (x s).2) - α * (x s).1 * (x s).2 / 3))) (by fun_prop)
    (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub
      (hasDerivWithinAt_snd_comp hx s hs)).congr_deriv (by simp [vfA_apply]; ring))
    (by linarith) t ht
  linarith

/-- Whenever `0 ≤ μ`, `physicalDomain` is positively invariant under `vfA w α μ` and every
initial state in `physicalDomain` admits a unique global forward ODE solution remaining in
`physicalDomain`. -/
theorem isGlobalForwardODESol_vfA {w α μ : ℝ} (hμ : 0 ≤ μ) :
    ODE.IsPositivelyInvariant (vfA w α μ) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfA w α μ) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfA w α μ) physicalDomain p₀ y →
          EqOn y x (Ici 0) := by
  refine isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfA w α μ) ?_
  intro T hT p₀ hp₀ x hx t ht
  have hx_cont := hx.continuousOn
  have hp₀' : x 0 ∈ physicalDomain := by rwa [hx.apply_zero]
  have hp₀_mem := mem_physicalDomain_iff.mp hp₀'
  have hz_mem : ∀ s ∈ Icc 0 T, (x s).2 ∈ Icc 0 1 :=
    z_mem_Icc_of_regZ (fun q ↦ by rw [vfA_def]) hx hp₀_mem.2
  have hx_ge0 : ∀ s ∈ Icc 0 T, 0 ≤ (x s).1 := nonneg_of_hasDerivWithinAt_mul_factor
    (g := fun s ↦ -μ * (1 - (x s).2) +
      (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2)) (by fun_prop)
    (fun s hs ↦ (hasDerivWithinAt_fst_comp hx s hs).congr_deriv (by simp [vfA_apply]; ring))
    hp₀_mem.1.1
  have hx_le1 : ∀ s ∈ Icc 0 T, (x s).1 ≤ 1 := le_bound_of_hasDerivWithinAt_le_mul_sub
    (u := fun s ↦ (x s).1) (u' := fun s ↦ (vfA w α μ (x s)).1)
    (B := 1) (K := 2 * (3 * |w| + |α|)) (M := 2) (by norm_num)
    (continuous_fst.comp_continuousOn hx_cont)
    (fun s hs ↦ ((hasDerivWithinAt_fst_comp hx s (Ico_subset_Icc_self hs)).mono
      (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin <|
      mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        fun _ hr ↦ ⟨hr.1, hr.2.le⟩)
    hp₀_mem.1.2 (fun s hs hxs ↦ by
      have hzs := hz_mem s (Ico_subset_Icc_self hs)
      have hx_nn : 0 ≤ (x s).1 := by linarith [hxs.1]
      have hx1_nn : 0 ≤ (x s).1 - 1 := sub_nonneg.mpr hxs.1
      have h1z_nn : 0 ≤ 1 - (x s).2 := sub_nonneg.mpr hzs.2
      have hterm1 : -μ * (x s).1 * (1 - (x s).2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hx_nn)
          h1z_nn
      have hlin_bd : -(3 * w * (1 - (x s).2) + α * (x s).2) ≤ 3 * |w| + |α| := by
        have h1 : -(w * (1 - (x s).2)) ≤ |w| := by
          have : |w * (1 - (x s).2)| ≤ |w| * 1 := by
            rw [abs_mul, abs_of_nonneg h1z_nn]
            exact mul_le_mul_of_nonneg_left (by linarith [hzs.1]) (abs_nonneg w)
          linarith [neg_le_abs (w * (1 - (x s).2))]
        have h2 : -(α * (x s).2) ≤ |α| := by
          have : |α * (x s).2| ≤ |α| * 1 := by
            rw [abs_mul, abs_of_nonneg hzs.1]
            exact mul_le_mul_of_nonneg_left hzs.2 (abs_nonneg α)
          linarith [neg_le_abs (α * (x s).2)]
        linarith
      have hprod_le : -((x s).1 * (3 * w * (1 - (x s).2) + α * (x s).2)) ≤
          2 * (3 * |w| + |α|) := by
        have h1 : (x s).1 * (-(3 * w * (1 - (x s).2) + α * (x s).2)) ≤
            (x s).1 * (3 * |w| + |α|) := mul_le_mul_of_nonneg_left hlin_bd hx_nn
        have h2 : (x s).1 * (3 * |w| + |α|) ≤ 2 * (3 * |w| + |α|) :=
          mul_le_mul_of_nonneg_right hxs.2 (by positivity)
        linarith
      have hid : (vfA w α μ (x s)).1 = -μ * (x s).1 * (1 - (x s).2) +
          (-((x s).1 * (3 * w * (1 - (x s).2) + α * (x s).2))) * ((x s).1 - 1) := by
        simp [vfA_apply]; ring
      rw [hid]
      nlinarith [mul_le_mul_of_nonneg_right hprod_le hx1_nn])
  exact mem_physicalDomain_iff.mpr ⟨⟨hx_ge0 t ht, hx_le1 t ht⟩, hz_mem t ht⟩

/-- Local boundary exit from `physicalDomain` at `(1, z₀)` (`z₀ < 1`) when `μ < 0`. -/
theorem local_exit_vfA_of_neg {w α μ z₀ : ℝ} (hμ : μ < 0) (hz₀ : z₀ < 1) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (vfA w α μ) univ (1, z₀) T x ∧ x T ∉ physicalDomain :=
  local_exit_of_fst_one_pos (contDiff_vfA w α μ) rfl (by
    rw [vfA_fst_one]; exact mul_pos (neg_pos.mpr hμ) (sub_pos.mpr hz₀))

/-- For `0 ≤ w` and `μ < 0`, `physicalDomain` is not positively invariant under `vfA w α μ`:
the explicit trajectory starting at `(1, 0)` on the invariant manifold `z = 0` exits across
`x = 1` at `t = 1`. -/
theorem not_isPositivelyInvariant_vfA_of_neg {w α μ : ℝ} (hw : 0 ≤ w) (hμ : μ < 0) :
    ¬ ODE.IsPositivelyInvariant (vfA w α μ) physicalDomain := by
  intro hinv
  have hex : ∃ x : ℝ → ℝ, x 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt x (-μ * x t + 3 * w * x t * (1 - x t)) t) ∧ 1 < x 1 := by
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · refine ⟨fun t ↦ Real.exp (-μ * t), by simp, fun t ↦ ?_, by simpa using neg_pos.mpr hμ⟩
      have hd : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (Real.exp (-μ * t) * (-μ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-μ)).exp
      exact hd.congr_deriv (by ring)
    · let r : ℝ := 3 * w - μ
      let K : ℝ := 1 - μ / (3 * w)
      have hr : 0 < r := by dsimp [r]; linarith
      have hK1_eq : K - 1 = -μ / (3 * w) := by dsimp [K]; ring
      have hK1 : 0 < K - 1 := by rw [hK1_eq]; exact div_pos (neg_pos.mpr hμ) (by linarith)
      have hK : 1 < K := by linarith
      let D : ℝ → ℝ := fun t ↦ 1 + (K - 1) * Real.exp (-r * t)
      have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦
        add_pos zero_lt_one (mul_pos hK1 (Real.exp_pos _))
      refine ⟨fun t ↦ K / D t, ?_, fun t ↦ ?_, ?_⟩
      · simp only [D, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
        exact div_self (by linarith)
      · have hD_deriv : HasDerivAt D ((K - 1) * (Real.exp (-r * t) * (-r))) t := by
          have he : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
            simpa using ((hasDerivAt_id t).const_mul (-r)).exp
          simpa [D] using (he.const_mul (K - 1)).const_add 1
        refine ((hasDerivAt_const t K).div hD_deriv (hD_pos t).ne').congr_deriv ?_
        have hDt : D t ≠ 0 := (hD_pos t).ne'
        have h3w : 3 * w ≠ 0 := by linarith
        dsimp [D] at hDt ⊢
        field_simp [hDt]
        dsimp [K, r]
        field_simp [h3w]
        ring
      · have hexp_lt : Real.exp (-r * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hD1_lt : D 1 < K := by
          dsimp [D]; nlinarith [mul_lt_mul_of_pos_left hexp_lt hK1]
        exact (one_lt_div (hD_pos 1)).mpr hD1_lt
  obtain ⟨x, hx0, hx_deriv, hx1⟩ := hex
  have hsol : ODE.IsGlobalForwardODESol (vfA w α μ) univ (x 0, (0 : ℝ)) (fun t ↦ (x t, 0)) := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hp := ((hx_deriv t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt (s := Ici 0)
    refine hp.congr_deriv ?_
    ext <;> simp [vfA_apply]; ring
  have hmem := hinv (fun t ↦ (x t, (0 : ℝ))) hsol
    (by simp [hx0, mem_physicalDomain_iff]) 1 zero_le_one
  have hle : x 1 ≤ 1 := (mem_physicalDomain_iff.mp hmem).1.2
  linarith

/-! ### 3. Complete Equilibrium Classification -/

private lemma vfA_fst_add_regZ_inner (w α μ x z : ℝ) :
    (vfA w α μ (x, z)).1 +
        3 * (1 - x) * ((1 + w * (1 - x)) * (1 - z) - α * x * z / 3) =
      (1 - z) * (3 * (1 + w) * (1 - x) - μ * x) := by
  simp [vfA_apply]; ring

private lemma regZ_eq_zero_of_ne {w α x z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hreg : regZ w α (x, z) = 0) :
    (1 + w * (1 - x)) * (1 - z) - α * x * z / 3 = 0 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hpre : (3 / 2) * z * (1 - z) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz0) h1z
  rw [regZ_apply, mul_eq_zero, or_iff_right hpre] at hreg
  exact hreg

/-- For `0 ≤ w` and `μ ≤ 0`, `vfA w α μ` has no interior scaling equilibrium in
`Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem no_scaling_equilibrium_vfA_of_nonpos {w α μ : ℝ} (hw : 0 ≤ w)
    (hμ : μ ≤ 0) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    vfA w α μ p ≠ 0 := by
  intro hzero
  have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2
  have hz0 : p.2 ≠ 0 := hp2.1.ne'
  have hz1 : p.2 ≠ 1 := hp2.2.ne
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1 : (vfA w α μ p).1 = 0 := congrArg Prod.fst hzero
  have hreg : regZ w α p = 0 := by simpa [vfA_apply] using congrArg Prod.snd hzero
  have hinner := regZ_eq_zero_of_ne hz0 hz1 hreg
  have hid := vfA_fst_add_regZ_inner w α μ p.1 p.2
  rw [h1, hinner, mul_zero, add_zero] at hid
  have hfac : 3 * (1 + w) * (1 - p.1) - μ * p.1 = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left h1z
  have hpos : 0 < 3 * (1 + w) * (1 - p.1) := by nlinarith [hp1.2]
  have hnonpos : μ * p.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ hp1.1.le
  linarith

private lemma vfA_ptA3_eq_zero_aux {w : ℝ} (α μ : ℝ) (hw : w ≠ 0) :
    vfA w α μ (ptA3 w μ) = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [vfA_apply, ptA3_apply, Prod.fst_zero]; field_simp [hw]; ring
  · simp [vfA_apply, ptA3_apply]

private lemma vfA_ptA4_eq_zero_aux {w α μ : ℝ} (hD1 : 3 * (1 + w) + μ ≠ 0)
    (hD2 : 3 + μ + α ≠ 0) : vfA w α μ (ptA4 w α μ) = 0 := by
  have h1 : (1 + w) * 3 + μ ≠ 0 := fun h ↦ hD1 (by linear_combination h)
  have h2 : 3 + α + μ ≠ 0 := fun h ↦ hD2 (by linear_combination h)
  refine Prod.ext ?_ ?_ <;>
    simp only [vfA_apply, ptA4_apply, Prod.fst_zero, Prod.snd_zero] <;>
    (field_simp; ring)

/-- Complete equilibrium classification in `physicalDomain` for Model A
(`0 < α`, `0 ≤ w`, `0 < μ`): every equilibrium in `[0, 1] × [0, 1]` is one of
`A₀`, `A₁`, `A₂`, `A₃` (when `μ ≤ 3 w` and `w ≠ 0`), or `A₄`. -/
theorem vfA_eq_zero_iff_mem_physicalDomain {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfA w α μ p = 0 ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨
        (μ ≤ 3 * w ∧ w ≠ 0 ∧ p = ptA3 w μ) ∨ p = ptA4 w α μ := by
  have hD1 : 3 * (1 + w) + μ ≠ 0 := by linarith
  have hD2 : 3 + μ + α ≠ 0 := by linarith
  constructor
  · intro hzero
    have h1 : (vfA w α μ p).1 = 0 := congrArg Prod.fst hzero
    have hreg : regZ w α p = 0 := by simpa [vfA_apply] using congrArg Prod.snd hzero
    by_cases hz0 : p.2 = 0
    · rw [vfA_apply, hz0] at h1
      have hx_fac : p.1 * (3 * w * (1 - p.1) - μ) = 0 := by linarith
      rcases mul_eq_zero.mp hx_fac with hx0 | hlin
      · left; exact Prod.ext hx0 hz0
      · have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hlin; linarith
        have hw_pos : 0 < w := lt_of_le_of_ne hw hw0.symm
        have hx_eq : p.1 = 1 - μ / (3 * w) := by
          have : 3 * w * (1 - p.1) = μ := by linarith
          have h1x : 1 - p.1 = μ / (3 * w) := eq_div_of_mul_eq (by positivity) (by linarith)
          linarith
        have hx_ge : 0 ≤ p.1 := (mem_physicalDomain_iff.mp hp).1.1
        have hμ_le : μ ≤ 3 * w := by
          rw [hx_eq, sub_nonneg, div_le_one (by positivity)] at hx_ge; exact hx_ge
        right; right; right; left
        exact ⟨hμ_le, hw0, Prod.ext hx_eq hz0⟩
    · by_cases hz1 : p.2 = 1
      · rw [vfA_apply, hz1] at h1
        have hprod : p.1 * (1 - p.1) * α = 0 := by linarith
        rcases mul_eq_zero.mp hprod with hxx | hα0
        · rcases mul_eq_zero.mp hxx with hx0 | h1x
          · right; left; exact Prod.ext hx0 hz1
          · right; right; left; exact Prod.ext (by linarith) hz1
        · exact False.elim (hα.ne' hα0)
      · have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
        have hinner := regZ_eq_zero_of_ne hz0 hz1 hreg
        have hid := vfA_fst_add_regZ_inner w α μ p.1 p.2
        rw [h1, hinner, mul_zero, add_zero] at hid
        have hx_lin : 3 * (1 + w) * (1 - p.1) - μ * p.1 = 0 :=
          (mul_eq_zero.mp hid.symm).resolve_left h1z
        have hx_eq : p.1 = 3 * (1 + w) / (3 * (1 + w) + μ) :=
          eq_div_of_mul_eq hD1 (by linarith)
        have h1wx : 3 * (1 + w * (1 - p.1)) = (3 + μ) * p.1 := by
          rw [hx_eq]; field_simp [hD1]; ring
        have h3 : 3 * (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 = 0 := by
          linarith [hinner]
        rw [h1wx] at h3
        have hzx : p.1 * ((3 + μ) - (3 + μ + α) * p.2) = 0 := by linear_combination h3
        have hx_pos : 0 < p.1 := by rw [hx_eq]; positivity
        have hz_lin : (3 + μ) - (3 + μ + α) * p.2 = 0 :=
          (mul_eq_zero.mp hzx).resolve_left hx_pos.ne'
        have hz_eq : p.2 = (3 + μ) / (3 + μ + α) := eq_div_of_mul_eq hD2 (by linarith)
        right; right; right; right
        exact Prod.ext hx_eq hz_eq
  · rintro (rfl | rfl | rfl | ⟨_, hw0, rfl⟩ | rfl)
    · ext <;> simp [vfA_apply]
    · ext <;> simp [vfA_apply]
    · ext <;> simp [vfA_apply]
    · exact vfA_ptA3_eq_zero_aux α μ hw0
    · exact vfA_ptA4_eq_zero_aux hD1 hD2

/-! ### 4. Point-by-Point Critical-Point Analysis (`A₀`–`A₄`) -/

/-! #### Critical Point `A₀(0, 0)` -/

theorem vfA_ptA0_eq_zero (w α μ : ℝ) : vfA w α μ (0, 0) = 0 := by
  ext <;> simp [vfA_apply]

theorem jacA_ptA0 (w α μ : ℝ) :
    jacA w α μ (0, 0) = mat2 (3 * w - μ) 0 0 ((3 / 2) * (1 + w)) := by
  rw [jacA_apply]; congr 1 <;> ring

theorem jacA_ptA0_charpoly (w α μ : ℝ) (ν : ℂ) :
    ((jacA w α μ (0, 0)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = ((3 * w - μ : ℝ) : ℂ) ∨ ν = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  rw [jacA_ptA0]
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · exact_mod_cast (by simp [mat2_trace] :
      (3 * w - μ) + (3 / 2) * (1 + w) = (mat2 (3 * w - μ) 0 0 ((3 / 2) * (1 + w))).trace)
  · exact_mod_cast (by simp [mat2_det] :
      (3 * w - μ) * ((3 / 2) * (1 + w)) = (mat2 (3 * w - μ) 0 0 ((3 / 2) * (1 + w))).det)

theorem decelerationParam_ptA0 (w α : ℝ) :
    decelerationParam w α 0 0 = (1 + 3 * w) / 2 := by
  simp [decelerationParam_apply]

theorem decelerationParam_ptA0_pos {w α : ℝ} (hw : 0 ≤ w) :
    0 < decelerationParam w α 0 0 := by
  rw [decelerationParam_ptA0]; linarith

/-- `A₀(0, 0)` is never Lyapunov stable in `physicalDomain` when `w ≥ 0`. -/
theorem not_isLyapunovStableIn_vfA_ptA0 {w α μ : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStableIn (vfA w α μ) physicalDomain (0, 0) :=
  not_isLyapunovStableIn_of_z_pos (contDiff_vfA w α μ) (fun q ↦ by rw [vfA_def])
    ⟨le_rfl, zero_le_one⟩ (by linarith)

/-- For `μ > 3 w` (`w ≥ 0`), `A₀(0, 0)` is a hyperbolic saddle (`det < 0`) and is not Lyapunov
stable. -/
theorem not_isLyapunovStable_vfA_ptA0_saddle {w α μ : ℝ} (hw : 0 ≤ w) (hμ : 3 * w < μ) :
    (jacA w α μ (0, 0)).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfA w α μ) (0, 0) := by
  have hdet : (jacA w α μ (0, 0)).det < 0 := by
    rw [jacA_ptA0, mat2_det]
    have h1 : 3 * w - μ < 0 := sub_neg.mpr hμ
    have h2 : 0 < (3 / 2 : ℝ) * (1 + w) := by linarith
    nlinarith
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfA_ptA0_eq_zero w α μ)
    (contDiff_vfA w α μ).contDiffAt (hasFDerivAt_vfA w α μ (0, 0)) hdet⟩

/-- At the Table 1 threshold `μ = 3 w`, `A₀(0, 0)` has a zero eigenvalue (non-hyperbolic) and
zero Jacobian determinant, while remaining unstable in `physicalDomain` for `w ≥ 0`. -/
theorem jacA_ptA0_degenerate_at_threshold (w α : ℝ) :
    ((jacA w α (3 * w) (0, 0)).map Complex.ofReal).charpoly.eval 0 = 0 ∧
      (jacA w α (3 * w) (0, 0)).det = 0 := by
  refine ⟨(jacA_ptA0_charpoly w α (3 * w) 0).mpr (Or.inl (by simp)), ?_⟩
  rw [jacA_ptA0, mat2_det]; ring

/-! #### Critical Point `A₁(0, 1)` -/

theorem vfA_ptA1_eq_zero (w α μ : ℝ) : vfA w α μ (0, 1) = 0 := by
  ext <;> simp [vfA_apply]

theorem jacA_ptA1 (w α μ : ℝ) :
    jacA w α μ (0, 1) = mat2 α 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacA_apply]

theorem jacA_ptA1_charpoly (w α μ : ℝ) (ν : ℂ) :
    ((jacA w α μ (0, 1)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = (α : ℂ) ∨ ν = 0 := by
  rw [jacA_ptA1]
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · exact_mod_cast (by simp [mat2_trace] : α + 0 = (mat2 α 0 0 0).trace)
  · exact_mod_cast (by simp [mat2_det] : α * 0 = (mat2 α 0 0 0).det)

/-- `A₁(0, 1)` is a non-hyperbolic saddle and is not Lyapunov stable in `physicalDomain` when
`α > 0`. -/
theorem not_isLyapunovStableIn_vfA_ptA1 {w α μ : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfA w α μ) physicalDomain (0, 1) :=
  not_isLyapunovStableIn_of_logistic_z_one hα fun x ↦ by ext <;> simp only [vfA_apply] <;> ring

/-- At `A₁(0, 1)`, the deceleration parameter `q` has no finite limit along the interior
`Ioo 0 1 ×ˢ Ioo 0 1` when `α > 0`. -/
theorem not_tendsto_decelerationParam_ptA1 {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) (𝓝 L) :=
  not_tendsto_decelerationParam_at_zero_one hα L

/-! #### Critical Point `A₂(1, 1)` -/

theorem vfA_ptA2_eq_zero (w α μ : ℝ) : vfA w α μ (1, 1) = 0 := by
  ext <;> simp [vfA_apply]

theorem jacA_ptA2 (w α μ : ℝ) :
    jacA w α μ (1, 1) = mat2 (-α) μ 0 (α / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacA_apply] <;> ring

theorem jacA_ptA2_charpoly (w α μ : ℝ) (ν : ℂ) :
    ((jacA w α μ (1, 1)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = ((-α : ℝ) : ℂ) ∨ ν = ((α / 2 : ℝ) : ℂ) := by
  rw [jacA_ptA2]
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · exact_mod_cast (by simp [mat2_trace] : -α + α / 2 = (mat2 (-α) μ 0 (α / 2)).trace)
  · exact_mod_cast (by simp [mat2_det] : -α * (α / 2) = (mat2 (-α) μ 0 (α / 2)).det)

/-- `A₂(1, 1)` is not Lyapunov stable in `physicalDomain` when `α > 0`. -/
theorem not_isLyapunovStableIn_vfA_ptA2 {w α μ : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfA w α μ) physicalDomain (1, 1) :=
  not_isLyapunovStableIn_of_one_sub_z_pos (contDiff_vfA w α μ) (fun q ↦ by rw [vfA_def])
    ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- `A₂(1, 1)` is a hyperbolic saddle (`det < 0`) and is not Lyapunov stable when `α > 0`. -/
theorem not_isLyapunovStable_vfA_ptA2 {w α μ : ℝ} (hα : 0 < α) :
    (jacA w α μ (1, 1)).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfA w α μ) (1, 1) := by
  have hdet : (jacA w α μ (1, 1)).det < 0 := by
    rw [jacA_ptA2, mat2_det]; nlinarith [sq_pos_of_pos hα]
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfA_ptA2_eq_zero w α μ)
    (contDiff_vfA w α μ).contDiffAt (hasFDerivAt_vfA w α μ (1, 1)) hdet⟩

/-- At `A₂(1, 1)`, `q → -∞` along `{p | p.2 < 1}` when `α > 0`. -/
theorem tendsto_decelerationParam_ptA2 {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (1, 1)) atBot :=
  tendsto_decelerationParam_at_one_pos hα one_pos

/-! #### Critical Point `A₃(1 - μ / (3 w), 0)` -/

theorem ptA3_mem_physicalDomain {w μ : ℝ} (hw : 0 < w) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 3 * w) :
    ptA3 w μ ∈ physicalDomain := by
  rw [ptA3_apply, mem_physicalDomain_iff]
  have hdiv_nn : 0 ≤ μ / (3 * w) := div_nonneg hμ0 (by linarith)
  have hdiv_le : μ / (3 * w) ≤ 1 := (div_le_one (by linarith)).mpr hμ
  exact ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩

/-- For `w > 0` and `μ < 0`, `ptA3 w μ` lies strictly to the right of `physicalDomain`. -/
theorem ptA3_not_mem_physicalDomain_of_neg {w μ : ℝ} (hw : 0 < w) (hμ : μ < 0) :
    1 < (ptA3 w μ).1 ∧ ptA3 w μ ∉ physicalDomain := by
  have hgt : 1 < (ptA3 w μ).1 := by
    have : μ / (3 * w) < 0 := div_neg_of_neg_of_pos hμ (by linarith)
    simp only [ptA3_apply]; linarith
  exact ⟨hgt, fun hmem ↦ by linarith [(mem_physicalDomain_iff.mp hmem).1.2]⟩

/-- At `μ = 3 w`, `A₃` collapses onto `A₀(0, 0)`. -/
theorem ptA3_eq_ptA0 {w : ℝ} (hw : w ≠ 0) : ptA3 w (3 * w) = (0, 0) := by
  rw [ptA3_apply, div_self (mul_ne_zero (by norm_num) hw), sub_self]

theorem vfA_ptA3_eq_zero {w : ℝ} (α μ : ℝ) (hw : w ≠ 0) : vfA w α μ (ptA3 w μ) = 0 :=
  vfA_ptA3_eq_zero_aux α μ hw

theorem jacA_ptA3_entries {w : ℝ} (α μ : ℝ) (hw : w ≠ 0) :
    jacA w α μ (ptA3 w μ) 0 0 = μ - 3 * w ∧
      jacA w α μ (ptA3 w μ) 1 0 = 0 ∧
      jacA w α μ (ptA3 w μ) 1 1 = (μ + 3) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [jacA_apply, ptA3_apply] <;> field_simp [hw] <;> ring

theorem jacA_ptA3_charpoly {w : ℝ} (α μ : ℝ) (hw : w ≠ 0) (ν : ℂ) :
    ((jacA w α μ (ptA3 w μ)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = ((μ - 3 * w : ℝ) : ℂ) ∨ ν = (((μ + 3) / 2 : ℝ) : ℂ) := by
  obtain ⟨h00, h10, h11⟩ := jacA_ptA3_entries α μ hw
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · exact_mod_cast (by rw [Matrix.trace_fin_two, h00, h11] :
      (μ - 3 * w) + (μ + 3) / 2 = (jacA w α μ (ptA3 w μ)).trace)
  · exact_mod_cast (by rw [Matrix.det_fin_two, h00, h10, h11]; ring :
      (μ - 3 * w) * ((μ + 3) / 2) = (jacA w α μ (ptA3 w μ)).det)

theorem decelerationParam_ptA3 {w : ℝ} (α μ : ℝ) (hw : w ≠ 0) :
    decelerationParam w α (ptA3 w μ).1 (ptA3 w μ).2 = (1 + μ) / 2 := by
  simp only [ptA3_apply, decelerationParam_z_zero]
  field_simp [hw]; ring

theorem decelerationParam_ptA3_pos {w μ : ℝ} (α : ℝ) (hw : w ≠ 0) (hμ : 0 ≤ μ) :
    0 < decelerationParam w α (ptA3 w μ).1 (ptA3 w μ).2 := by
  rw [decelerationParam_ptA3 α μ hw]; linarith

/-- `A₃` is not Lyapunov stable in `physicalDomain` (`w > 0`, `0 ≤ μ ≤ 3 w`). -/
theorem not_isLyapunovStableIn_vfA_ptA3 {w α μ : ℝ} (hw : 0 < w) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 3 * w) :
    ¬ ODE.IsLyapunovStableIn (vfA w α μ) physicalDomain (ptA3 w μ) := by
  refine not_isLyapunovStableIn_of_z_pos (contDiff_vfA w α μ) (fun q ↦ by rw [vfA_def])
    (mem_physicalDomain_iff.mp (ptA3_mem_physicalDomain hw hμ0 hμ)).1 ?_
  have hw_eq : 1 + w * (1 - (1 - μ / (3 * w))) = 1 + μ / 3 := by
    field_simp [hw.ne']; ring
  rw [hw_eq]; linarith

/-- For `w ≠ 0` and `0 ≤ μ < 3 w`, `A₃` is a hyperbolic saddle (`det < 0`) and is not Lyapunov
stable. -/
theorem not_isLyapunovStable_vfA_ptA3_saddle {w α μ : ℝ} (hw : w ≠ 0) (hμ0 : 0 ≤ μ)
    (hμ : μ < 3 * w) :
    (jacA w α μ (ptA3 w μ)).det < 0 ∧ ¬ ODE.IsLyapunovStable (vfA w α μ) (ptA3 w μ) := by
  obtain ⟨h00, h10, h11⟩ := jacA_ptA3_entries α μ hw
  have hdet : (jacA w α μ (ptA3 w μ)).det < 0 := by
    rw [Matrix.det_fin_two, h00, h10, h11]
    nlinarith [sub_neg.mpr hμ]
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg (vfA_ptA3_eq_zero α μ hw)
    (contDiff_vfA w α μ).contDiffAt (hasFDerivAt_vfA w α μ (ptA3 w μ)) hdet⟩

/-! #### Critical Point `A₄` -/

theorem ptA4_mem_interior {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    ptA4 w α μ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [ptA4_apply, mem_prod, mem_Ioo, mem_Ioo]
  have hnum1 : 0 < 3 * (1 + w) := by linarith
  have hden1 : 0 < 3 * (1 + w) + μ := by linarith
  have hnum2 : 0 < 3 + μ := by linarith
  have hden2 : 0 < 3 + μ + α := by linarith
  exact ⟨⟨div_pos hnum1 hden1, (div_lt_one hden1).mpr (by linarith)⟩,
    ⟨div_pos hnum2 hden2, (div_lt_one hden2).mpr (by linarith)⟩⟩

theorem ptA4_mem_physicalDomain {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    ptA4 w α μ ∈ physicalDomain := by
  have h := ptA4_mem_interior hα hw hμ
  exact mem_physicalDomain_iff.mpr ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩

theorem vfA_ptA4_eq_zero {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    vfA w α μ (ptA4 w α μ) = 0 :=
  vfA_ptA4_eq_zero_aux (by linarith) (by linarith)

theorem regZ_ptA4_eq_zero {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    regZ w α (ptA4 w α μ) = 0 := by
  simpa [vfA_apply] using congrArg Prod.snd (vfA_ptA4_eq_zero hα hw hμ)

/-- `A₄` represents exact de Sitter acceleration `q = -1`. -/
theorem decelerationParam_ptA4 {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    decelerationParam w α (ptA4 w α μ).1 (ptA4 w α μ).2 = -1 := by
  have hz := (ptA4_mem_interior hα hw hμ).2
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (regZ_ptA4_eq_zero hα hw hμ)

/-- Effective dark-matter equation-of-state parameter `w_dm^{eff} = -1` at `A₄` in `(x, z)`
coordinates (`(κ² Q / (3 H³)) / (3 x) - α z / (3 (1 - z))` with `Q = μ H ρ_dm`). -/
theorem effectiveEosDm_ptA4 {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    (μ * (ptA4 w α μ).1) / (3 * (ptA4 w α μ).1) -
      α * (ptA4 w α μ).2 / (3 * (1 - (ptA4 w α μ).2)) = -1 := by
  have hD1 : 3 * (1 + w) + μ ≠ 0 := by linarith
  have hD2 : 3 + μ + α ≠ 0 := by linarith
  have hw1 : 1 + w ≠ 0 := by linarith
  simp only [ptA4_apply]
  field_simp [hD1, hD2, hw1, hα.ne']
  ring

/-- Effective second-fluid equation-of-state parameter `w_f^{eff} = -1` at `A₄` in `(x, z)`
coordinates (`w - (κ² Q / (3 H³)) / (3 (1 - x))` with `Q = μ H ρ_dm`). -/
theorem effectiveEosF_ptA4 {w α μ : ℝ} (hw : 0 ≤ w) (hμ : 0 < μ) :
    w - (μ * (ptA4 w α μ).1) / (3 * (1 - (ptA4 w α μ).1)) = -1 := by
  have hD1 : 3 * (1 + w) + μ ≠ 0 := by linarith
  simp only [ptA4_apply]
  field_simp [hD1, hμ.ne']
  ring

/-- FLRW evaluation of `effectiveEosDm` and `effectiveEosF` at `A₄` via `FieldEquations`. -/
theorem effectiveEos_interactionA_ptA4 {w α μ κ H₀ H ρdm ρf : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ)
    (hH₀ : H₀ ≠ 0) (hH : H ≠ 0) (hκ : κ ≠ 0)
    (hxz : ptA4 w α μ = (κ ^ 2 * ρdm / (3 * H ^ 2), H₀ / (H₀ + H)))
    (hΩ : 1 - (ptA4 w α μ).1 = κ ^ 2 * ρf / (3 * H ^ 2)) :
    effectiveEosDm (interactionA μ H ρdm) (α * H₀) H ρdm = -1 ∧
      effectiveEosF w (interactionA μ H ρdm) H ρf = -1 := by
  have hint := ptA4_mem_interior hα hw hμ
  have hx1 : (ptA4 w α μ).1 = κ ^ 2 * ρdm / (3 * H ^ 2) := congrArg Prod.fst hxz
  have hz1 : (ptA4 w α μ).2 = H₀ / (H₀ + H) := congrArg Prod.snd hxz
  refine ⟨?_, ?_⟩
  · rw [effectiveEosDm_in_vars hH₀ hH hint.1.1.ne' hint.2.1.ne' hint.2.2.ne hx1 hz1,
      qNorm_interactionA hx1 hH]
    exact effectiveEosDm_ptA4 hα hw hμ
  · rw [effectiveEosF_in_vars hH hint.1.2.ne hκ hΩ, qNorm_interactionA hx1 hH]
    exact effectiveEosF_ptA4 hw hμ

private lemma lambdaA_C_ne_zero {w α μ : ℝ} (hD1 : 3 + 3 * w + μ ≠ 0)
    (hD2 : 3 + α + μ ≠ 0) : lambdaA_C w α μ ≠ 0 := by
  rw [lambdaA_C_apply]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD1)) hD2

private lemma jacA_ptA4_entries {w α μ : ℝ} (hD1 : 3 + 3 * w + μ ≠ 0) (hD2 : 3 + α + μ ≠ 0) :
    jacA w α μ (ptA4 w α μ) 0 0 = -3 * α * (1 + w) / (3 + α + μ) ∧
      jacA w α μ (ptA4 w α μ) 0 1 = 3 * μ * (1 + w) * (3 + α + μ) / (3 + 3 * w + μ) ^ 2 ∧
      jacA w α μ (ptA4 w α μ) 1 0 = -(α ^ 2 * (3 + μ) * (3 + 3 * w + μ)) / (2 * (3 + α + μ) ^ 3) ∧
      jacA w α μ (ptA4 w α μ) 1 1 =
        -(3 * α * (1 + w) * (3 + μ)) / (2 * (3 + 3 * w + μ) * (3 + α + μ)) := by
  have h1 : 3 * (1 + w) + μ = 3 + 3 * w + μ := by ring
  have h2 : 3 + μ + α = 3 + α + μ := by ring
  have hD1' : (1 + w) * 3 + μ ≠ 0 := fun h ↦ hD1 (by linear_combination h)
  have hD1'' : 3 * (1 + w) + μ ≠ 0 := fun h ↦ hD1 (by linear_combination h)
  simp only [jacA_apply, mat2_00, mat2_01, mat2_10, mat2_11, ptA4_apply, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Exact match between the Table 1 caption coefficients `2 * A / C` and
`(jacA ... (ptA4 ...)).trace`. -/
theorem jacA_ptA4_trace_eq {w α μ : ℝ} (hD1 : 3 + 3 * w + μ ≠ 0) (hD2 : 3 + α + μ ≠ 0) :
    2 * lambdaA_A w α μ / lambdaA_C w α μ = (jacA w α μ (ptA4 w α μ)).trace := by
  obtain ⟨h00, _, _, h11⟩ := jacA_ptA4_entries hD1 hD2
  have hD1' : (1 + w) * 3 + μ ≠ 0 := fun h ↦ hD1 (by linear_combination h)
  rw [Matrix.trace_fin_two, h00, h11, lambdaA_A_apply, lambdaA_C_apply]
  field_simp; ring

/-- Exact match between the Table 1 caption coefficients `(A² - B) / C²` and
`(jacA ... (ptA4 ...)).det`. -/
theorem jacA_ptA4_det_eq {w α μ : ℝ} (hD1 : 3 + 3 * w + μ ≠ 0) (hD2 : 3 + α + μ ≠ 0) :
    (lambdaA_A w α μ ^ 2 - lambdaA_B w α μ) / lambdaA_C w α μ ^ 2 =
      (jacA w α μ (ptA4 w α μ)).det := by
  obtain ⟨h00, h01, h10, h11⟩ := jacA_ptA4_entries hD1 hD2
  have hD1' : (1 + w) * 3 + μ ≠ 0 := fun h ↦ hD1 (by linear_combination h)
  rw [Matrix.det_fin_two, h00, h01, h10, h11, lambdaA_A_apply, lambdaA_B_apply, lambdaA_C_apply]
  field_simp; ring

theorem jacA_ptA4_trace_neg {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    (jacA w α μ (ptA4 w α μ)).trace < 0 := by
  have hD1 : 3 + 3 * w + μ ≠ 0 := by linarith
  have hD2 : 3 + α + μ ≠ 0 := by linarith
  rw [← jacA_ptA4_trace_eq hD1 hD2, lambdaA_A_apply, lambdaA_C_apply]
  have hpos : 0 < 9 * α * (1 + w) * (6 * w ^ 2 + 5 * w * (3 + μ) + (3 + μ) ^ 2) := by
    have h1w : 0 < 1 + w := by linarith
    have h3μ : 0 < 3 + μ := by linarith
    positivity
  have hnum : 2 * (-9 * α * (1 + w) * (6 * w ^ 2 + 5 * w * (3 + μ) + (3 + μ) ^ 2)) < 0 := by
    linarith
  have hden : 0 < 4 * (3 + 3 * w + μ) ^ 2 * (3 + α + μ) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

theorem jacA_ptA4_det_pos {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    0 < (jacA w α μ (ptA4 w α μ)).det := by
  have hD1 : 3 + 3 * w + μ ≠ 0 := by linarith
  have hD2 : 3 + α + μ ≠ 0 := by linarith
  rw [← jacA_ptA4_det_eq hD1 hD2]
  have hid : lambdaA_A w α μ ^ 2 - lambdaA_B w α μ =
      24 * α ^ 2 * (1 + w) * (3 + μ) * (3 + 3 * w + μ) ^ 4 := by
    simp only [lambdaA_A_apply, lambdaA_B_apply]; ring
  rw [hid]
  have hnum : 0 < 24 * α ^ 2 * (1 + w) * (3 + μ) * (3 + 3 * w + μ) ^ 4 := by
    have h1w : 0 < 1 + w := by linarith
    have hD1p : 0 < 3 + 3 * w + μ := by linarith
    have h3μ : 0 < 3 + μ := by linarith
    positivity
  have hden : 0 < lambdaA_C w α μ ^ 2 := by rw [lambdaA_C_apply]; positivity
  exact div_pos hnum hden

/-- Exact characteristic discriminant identity relating `trace² - 4 * det` to `lambdaA_B`. -/
theorem jacA_ptA4_disc_eq {w α μ : ℝ} (hD1 : 3 + 3 * w + μ ≠ 0) (hD2 : 3 + α + μ ≠ 0) :
    (jacA w α μ (ptA4 w α μ)).trace ^ 2 - 4 * (jacA w α μ (ptA4 w α μ)).det =
      4 * lambdaA_B w α μ / lambdaA_C w α μ ^ 2 := by
  have hC : lambdaA_C w α μ ≠ 0 := lambdaA_C_ne_zero hD1 hD2
  rw [← jacA_ptA4_trace_eq hD1 hD2, ← jacA_ptA4_det_eq hD1 hD2]
  field_simp [hC]
  ring

/-- When `0 ≤ lambdaA_B w α μ`, the characteristic roots of `jacA w α μ (ptA4 w α μ)` are
`(A ± √B) / C`. -/
theorem jacA_ptA4_charpoly_nonneg {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ)
    (hB : 0 ≤ lambdaA_B w α μ) (ν : ℂ) :
    ((jacA w α μ (ptA4 w α μ)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = (((lambdaA_A w α μ + Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ : ℝ) : ℂ) ∨
        ν = (((lambdaA_A w α μ - Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ : ℝ) : ℂ) := by
  have hD1 : 3 + 3 * w + μ ≠ 0 := by linarith
  have hD2 : 3 + α + μ ≠ 0 := by linarith
  have hC : lambdaA_C w α μ ≠ 0 := lambdaA_C_ne_zero hD1 hD2
  have hsq : Real.sqrt (lambdaA_B w α μ) ^ 2 = lambdaA_B w α μ := Real.sq_sqrt hB
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · exact_mod_cast (by
      rw [← jacA_ptA4_trace_eq hD1 hD2]; field_simp [hC]; ring :
      (lambdaA_A w α μ + Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ +
          (lambdaA_A w α μ - Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ =
        (jacA w α μ (ptA4 w α μ)).trace)
  · exact_mod_cast (by
      rw [← jacA_ptA4_det_eq hD1 hD2]
      calc ((lambdaA_A w α μ + Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ) *
              ((lambdaA_A w α μ - Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ)
          = (lambdaA_A w α μ ^ 2 - Real.sqrt (lambdaA_B w α μ) ^ 2) / lambdaA_C w α μ ^ 2 := by
              field_simp [hC]; ring
        _ = (lambdaA_A w α μ ^ 2 - lambdaA_B w α μ) / lambdaA_C w α μ ^ 2 := by rw [hsq] :
      ((lambdaA_A w α μ + Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ) *
          ((lambdaA_A w α μ - Real.sqrt (lambdaA_B w α μ)) / lambdaA_C w α μ) =
        (jacA w α μ (ptA4 w α μ)).det)

/-- When `lambdaA_B w α μ < 0`, the characteristic roots of `jacA w α μ (ptA4 w α μ)` are
the complex conjugate pair `A / C ± i * √(-B) / C`. -/
theorem jacA_ptA4_charpoly_neg {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ)
    (hB : lambdaA_B w α μ < 0) (ν : ℂ) :
    ((jacA w α μ (ptA4 w α μ)).map Complex.ofReal).charpoly.eval ν = 0 ↔
      ν = ⟨lambdaA_A w α μ / lambdaA_C w α μ,
            Real.sqrt (-lambdaA_B w α μ) / lambdaA_C w α μ⟩ ∨
        ν = ⟨lambdaA_A w α μ / lambdaA_C w α μ,
            -(Real.sqrt (-lambdaA_B w α μ) / lambdaA_C w α μ)⟩ := by
  have hD1 : 3 + 3 * w + μ ≠ 0 := by linarith
  have hD2 : 3 + α + μ ≠ 0 := by linarith
  have hC : lambdaA_C w α μ ≠ 0 := lambdaA_C_ne_zero hD1 hD2
  have hsq : Real.sqrt (-lambdaA_B w α μ) ^ 2 = -lambdaA_B w α μ :=
    Real.sq_sqrt (neg_pos.mpr hB).le
  refine eval_charpoly_finTwo_eq_iff_of_sum_prod ?_ ?_ ν
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, ← jacA_ptA4_trace_eq hD1 hD2]
      ring
    · simp
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, ← jacA_ptA4_det_eq hD1 hD2]
      have hω2 : (Real.sqrt (-lambdaA_B w α μ) / lambdaA_C w α μ) ^ 2 =
          -lambdaA_B w α μ / lambdaA_C w α μ ^ 2 := by rw [div_pow, hsq]
      have hid : (lambdaA_A w α μ ^ 2 - lambdaA_B w α μ) / lambdaA_C w α μ ^ 2 =
          (lambdaA_A w α μ / lambdaA_C w α μ) ^ 2 + (-lambdaA_B w α μ / lambdaA_C w α μ ^ 2) := by
        field_simp [hC]; ring
      nlinarith [sq_nonneg (lambdaA_A w α μ / lambdaA_C w α μ),
        sq_nonneg (Real.sqrt (-lambdaA_B w α μ) / lambdaA_C w α μ)]
    · simp only [Complex.mul_im, Complex.ofReal_im]; ring

/-- Hurwitz classification of `A₄` into stable focus (`lambdaA_B < 0`), stable node
(`0 < lambdaA_B`), and degenerate stable node (`lambdaA_B = 0`) for `0 < α, 0 < μ, 0 ≤ w`. -/
theorem jacA_ptA4_hurwitz_trichotomy {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    let M := jacA w α μ (ptA4 w α μ)
    (M.trace ^ 2 < 4 * M.det ∧
      ∃ ω > 0, ∀ ν : ℂ, (M.map Complex.ofReal).charpoly.eval ν = 0 ↔
        ν = ⟨M.trace / 2, ω⟩ ∨ ν = ⟨M.trace / 2, -ω⟩) ∨
    (4 * M.det < M.trace ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ ν : ℂ, (M.map Complex.ofReal).charpoly.eval ν = 0 ↔ ν = (r₁ : ℂ) ∨ ν = (r₂ : ℂ)) ∨
    (M.trace ^ 2 = 4 * M.det ∧
      ∀ ν : ℂ, (M.map Complex.ofReal).charpoly.eval ν = 0 ↔ ν = ((M.trace / 2 : ℝ) : ℂ)) :=
  ODE.charpoly_finTwo_hurwitz_trichotomy (jacA_ptA4_trace_neg hα hw hμ)
    (jacA_ptA4_det_pos hα hw hμ)

/-- `A₄` is locally asymptotically stable for all `0 < α`, `0 ≤ w`, `0 < μ`. -/
theorem isLocallyAsymptoticallyStable_vfA_ptA4 {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hμ : 0 < μ) :
    ODE.IsLocallyAsymptoticallyStable (vfA w α μ) (ptA4 w α μ) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfA_ptA4_eq_zero hα hw hμ) (hasFDerivAt_vfA w α μ (ptA4 w α μ))
    (jacA_ptA4_trace_neg hα hw hμ) (jacA_ptA4_det_pos hα hw hμ)

/-- `A₄` is Lyapunov stable in `physicalDomain` for all `0 < α`, `0 ≤ w`, `0 < μ`. -/
theorem isLyapunovStableIn_vfA_ptA4 {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hμ : 0 < μ) :
    ODE.IsLyapunovStableIn (vfA w α μ) physicalDomain (ptA4 w α μ) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfA_ptA4 hα hw hμ) (ptA4_mem_physicalDomain hα hw hμ)

/-- Non-vacuity of all three Hurwitz stability regimes at `A₄`: stable focus (`w = 0, α = 3,
μ = 2`, Fig. 1 upper panel), stable node (`w = 1 / 2, α = 3, μ = 1`, Fig. 1 lower panel), and
degenerate stable node (`w = 0, α = 3, μ = 3 / 8`). -/
theorem ptA4_hurwitz_regimes_witness :
    (let M := jacA 0 3 2 (ptA4 0 3 2); M.trace ^ 2 < 4 * M.det) ∧
    (let M := jacA (1 / 2) 3 1 (ptA4 (1 / 2) 3 1); 4 * M.det < M.trace ^ 2) ∧
    (let M := jacA 0 3 (3 / 8) (ptA4 0 3 (3 / 8)); M.trace ^ 2 = 4 * M.det) := by
  refine ⟨?_, ?_, ?_⟩
  · have hdisc := jacA_ptA4_disc_eq (w := 0) (α := 3) (μ := 2) (by norm_num) (by norm_num)
    have hB : lambdaA_B 0 3 2 < 0 := by norm_num [lambdaA_B_apply]
    have hC : 0 < lambdaA_C 0 3 2 ^ 2 := by norm_num [lambdaA_C_apply]
    linarith [div_neg_of_neg_of_pos (by linarith : 4 * lambdaA_B 0 3 2 < 0) hC]
  · have hdisc := jacA_ptA4_disc_eq (w := 1 / 2) (α := 3) (μ := 1) (by norm_num) (by norm_num)
    have hB : 0 < lambdaA_B (1 / 2) 3 1 := by norm_num [lambdaA_B_apply]
    have hC : 0 < lambdaA_C (1 / 2) 3 1 ^ 2 := by norm_num [lambdaA_C_apply]
    linarith [div_pos (by linarith : 0 < 4 * lambdaA_B (1 / 2) 3 1) hC]
  · have hdisc := jacA_ptA4_disc_eq (w := 0) (α := 3) (μ := 3 / 8) (by norm_num) (by norm_num)
    have hB : lambdaA_B 0 3 (3 / 8) = 0 := by norm_num [lambdaA_B_apply]
    rw [hB, mul_zero, zero_div] at hdisc
    linarith

end Papers.arxiv_2604_21770
