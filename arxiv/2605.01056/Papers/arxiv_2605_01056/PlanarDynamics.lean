module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Planar ODE Linearization Stability, Saddle Instability, and Focus Spectra

Provides the planar ODE stability, local `[0, T]` equilibrium Lyapunov stability
(`IsLyapunovStable`), global basin attraction predicate (`IsGloballyAsymptoticallyStableIn`),
saddle instability, scalar exponential ODE identity, and `2 × 2` stable-focus spectral
characterization on top of
`PaperLib.Analysis.ODE.{CompactExit,ControlBarrier,PlanarStability,LyapunovComparison}` for
`arXiv:2605.01056v2`.

Note on upstream imports: `PaperLib.Analysis.ODE.PlanarEquilibrium` and
`PaperLib.Analysis.ODE.RouthArray` are not imported here because their upstream dependencies
currently fail to build under Lean `v4.36.0` (`PaperLib/Analysis/ODE/PiecewiseSmooth.lean:757`,
`PaperLib/LinearAlgebra/KalmanObservability/Decomposition.lean:473`,
`PaperLib/LinearAlgebra/Projective/DualBasis.lean:839`, and
`PaperLib/Analysis/ODE/QuasiFejer.lean:227`). Accordingly, `IsLyapunovStable`,
`IsGloballyAsymptoticallyStableIn`, `prodMatrixCLM`, and the planar Hurwitz/Chetaev stability
theorems are provided locally inside `namespace Papers.«arxiv-2605.01056»`.

## Main declarations

- `prodMatrixCLM`, `prodMatrixCLM_def`, `prodMatrixCLM_apply`, `prodMatrixCLM_zero`,
  `prodMatrixCLM_one`: continuous linear map on `ℝ × ℝ` induced by a `2 × 2` real matrix.
- `IsLyapunovStable`, `isLyapunovStable_def`, `isLyapunovStable_iff`,
  `IsLyapunovStable.apply_eq_zero`, `IsLyapunovStable.isLyapunovStableOn`: canonical equilibrium
  Lyapunov stability (`f x₀ = 0` and local `[0, T]` solution bounds) and upgrade to
  `ODE.IsLyapunovStableOn`.
- `IsGloballyAsymptoticallyStableIn`, `isGloballyAsymptoticallyStableIn_def`,
  `isGloballyAsymptoticallyStableIn_iff`, `.mem`, `.isLyapunovStable`, `.isLyapunovStableOn`,
  `.tendsto`, `.isAsympStableOn`, `.isAsympStableOn_univ`: `IsLyapunovStable` plus domain-wide
  attraction.
- `isLyapunovStable_of_isLyapunovStableOn_of_lipschitzWith`: upgrades `ODE.IsLyapunovStableOn` to
  `IsLyapunovStable` for globally Lipschitz vector fields admitting global forward solutions.
- `eq_mul_exp_of_hasDerivWithinAt_mul`: uniqueness formula for linear scalar ODEs on `[0, ∞)`.
- `isExpStableOn_of_hasFDerivAt_hurwitz`, `isAsympStableOn_of_hasFDerivAt_hurwitz`,
  `isLyapunovStable_of_hasFDerivAt_hurwitz`: quadratic Lyapunov exponential, asymptotic, and
  local `[0, T]` Lyapunov stability from a Hurwitz `2 × 2` linearization.
- `not_isLyapunovStableOn_of_hasFDerivAt_det_neg`: Chetaev saddle instability for `det M < 0`.
- `charpoly_finTwo_stableFocus`: explicit complex conjugate eigenvalues for `tr M < 0` and
  `tr(M)^2 < 4 det(M)`.

## Source correspondence

- `paper2.tex`:
  - `eq:oscillator`, `ex:positive_autoregulation`, `cor:autoreg_stability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### 1. Matrix Continuous Linear Map on `ℝ × ℝ` -/

/-- Continuous linear map on `ℝ × ℝ` represented by a `2 × 2` real matrix `M`. -/
@[expose]
def prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem prodMatrixCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM M =
      (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp]
theorem prodMatrixCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    prodMatrixCLM M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := rfl

@[simp]
theorem prodMatrixCLM_zero : prodMatrixCLM (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext <;> simp

@[simp]
theorem prodMatrixCLM_one :
    prodMatrixCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp

/-! ### 2. Equilibrium Lyapunov Stability, Basin Stability, and Linear Scalar ODEs -/

/-- An equilibrium `x₀ : E` (`f x₀ = 0`) of `f : E → E` is **Lyapunov stable** if for every
`ε > 0` there exists `δ > 0` such that every local forward ODE solution on `[0, T]` (`T ≥ 0`)
starting within `δ` of `x₀` stays within `ε` of `x₀` on `[0, T]`. -/
@[expose]
def IsLyapunovStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    ODE.IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
    ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ < ε

theorem isLyapunovStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) :
    IsLyapunovStable f x₀ =
      (f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
        ODE.IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
        ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ < ε) := rfl

@[grind =]
theorem isLyapunovStable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} :
    IsLyapunovStable f x₀ ↔
      f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
        ODE.IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
        ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ < ε := Iff.rfl

theorem IsLyapunovStable.apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} (h : IsLyapunovStable f x₀) : f x₀ = 0 := h.1

theorem IsLyapunovStable.isLyapunovStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} (h : IsLyapunovStable f x₀) : ODE.IsLyapunovStableOn f Set.univ x₀ := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h.2 ε hε
  refine ⟨δ, hδ, fun y _ hy x hx t ht ↦ ?_⟩
  have hx0 : ‖x 0 - x₀‖ < δ := by rwa [← dist_eq_norm, hx.apply_zero]
  have hx_loc : ODE.IsLocalForwardODESol f Set.univ (x 0) t x := by
    simpa only [hx.apply_zero] using hx.restrict_Icc ht
  rw [dist_eq_norm]
  exact hb t ht x hx_loc hx0 t ⟨ht, le_rfl⟩

/-- For a globally Lipschitz vector field `f` admitting global forward solutions from every
initial state, `ODE.IsLyapunovStableOn f Set.univ x₀` together with `f x₀ = 0` yields
`IsLyapunovStable f x₀`. -/
theorem isLyapunovStable_of_isLyapunovStableOn_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f) (hf0 : f x₀ = 0)
    (hstab : ODE.IsLyapunovStableOn f Set.univ x₀)
    (hex : ∀ y : E, ∃ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ y x) :
    IsLyapunovStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := hstab ε hε
  refine ⟨δ, hδ, fun T hT x hx hx0 t ht ↦ ?_⟩
  obtain ⟨xg, hxg⟩ := hex (x 0)
  have heq : EqOn x xg (Set.Icc 0 T) :=
    ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_univ.mpr hf_lip.locallyLipschitz)
      hx (hxg.restrict_Icc hT)
  rw [heq ht, ← dist_eq_norm]
  exact hb (x 0) (Set.mem_univ (x 0)) (by rwa [dist_eq_norm]) xg hxg t ht.1

/-- `x₀` is **globally asymptotically stable in `Ω`** for `x' = f x` if `x₀ ∈ Ω`, `x₀` is
Lyapunov stable (`IsLyapunovStable f x₀`), and every global forward solution starting in `Ω` tends
to `x₀`. -/
@[expose]
def IsGloballyAsymptoticallyStableIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (x₀ : E) : Prop :=
  x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧
    ∀ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ (x 0) x → x 0 ∈ Ω →
      Filter.Tendsto x Filter.atTop (nhds x₀)

theorem isGloballyAsymptoticallyStableIn_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (Ω : Set E) (x₀ : E) :
    IsGloballyAsymptoticallyStableIn f Ω x₀ =
      (x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧
        ∀ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ (x 0) x → x 0 ∈ Ω →
          Filter.Tendsto x Filter.atTop (nhds x₀)) := rfl

@[simp, grind =]
theorem isGloballyAsymptoticallyStableIn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E} :
    IsGloballyAsymptoticallyStableIn f Ω x₀ ↔
      x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧
        ∀ x : ℝ → E, ODE.IsGlobalForwardODESol f Set.univ (x 0) x → x 0 ∈ Ω →
          Filter.Tendsto x Filter.atTop (nhds x₀) := Iff.rfl

theorem IsGloballyAsymptoticallyStableIn.mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : x₀ ∈ Ω := h.1

theorem IsGloballyAsymptoticallyStableIn.isLyapunovStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : IsLyapunovStable f x₀ := h.2.1

theorem IsGloballyAsymptoticallyStableIn.isLyapunovStableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : ODE.IsLyapunovStableOn f Set.univ x₀ :=
  h.2.1.isLyapunovStableOn

theorem IsGloballyAsymptoticallyStableIn.tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol f Set.univ (x 0) x) (hx0 : x 0 ∈ Ω) :
    Filter.Tendsto x Filter.atTop (nhds x₀) := h.2.2 x hx hx0

theorem IsGloballyAsymptoticallyStableIn.isAsympStableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : ODE.IsAsympStableOn f Ω x₀ := by
  refine ⟨fun ε hε ↦ ?_, 1, one_pos, fun y hy _ x hx ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h.isLyapunovStableOn ε hε
    exact ⟨δ, hδ, fun y _ hyd x hx t ht ↦
      hb y (mem_univ y) hyd x (hx.mono_domain (subset_univ Ω)) t ht⟩
  · have hx' : ODE.IsGlobalForwardODESol f Set.univ (x 0) x := by
      simpa only [hx.apply_zero] using hx.mono_domain (subset_univ Ω)
    exact h.2.2 x hx' (hx.apply_zero.symm ▸ hy)

theorem IsGloballyAsymptoticallyStableIn.isAsympStableOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) (hΩ : Ω ∈ nhds x₀) :
    ODE.IsAsympStableOn f Set.univ x₀ := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  refine ⟨h.isLyapunovStableOn, δ₀, hδ₀, fun y _ hyd x hx ↦ ?_⟩
  have hx' : ODE.IsGlobalForwardODESol f Set.univ (x 0) x := by
    simpa only [hx.apply_zero] using hx
  exact h.2.2 x hx' (hball (by simpa only [hx.apply_zero, Metric.mem_ball] using hyd))

/-- Uniqueness for the scalar linear ODE `y' = c * y` on `[0, ∞)`. -/
theorem eq_mul_exp_of_hasDerivWithinAt_mul {c : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (c * y t) (Set.Ici 0) t) :
    ∀ t ≥ 0, y t = y 0 * Real.exp (c * t) := fun t ht ↦ by
  have hc : ContinuousOn y (Ici 0) := fun s hs ↦ (hy s hs).continuousWithinAt
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (c * y s) (Ici s) s :=
    fun s hs ↦ (hy s hs).mono (Ici_subset_Ici.mpr hs)
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -c) hc hd
    (fun _ _ ↦ by linarith) ht
  have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -c) hc.neg
    (fun s hs ↦ (hd s hs).neg) (fun _ _ ↦ by simp only [Pi.neg_apply]; linarith) ht
  simp only [Pi.neg_apply, neg_neg, sub_zero] at h1 h2
  linarith

/-! ### 3. Planar Norm and Linearization Remainder Helpers -/

private lemma prod_norm_sq_le (u : ℝ × ℝ) : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
  have hn : ‖u‖ = max |u.1| |u.2| := by simp [Prod.norm_def, Real.norm_eq_abs]
  rcases le_total |u.1| |u.2| with h | h
  · rw [hn, max_eq_right h, sq_abs]; linarith [sq_nonneg u.1]
  · rw [hn, max_eq_left h, sq_abs]; linarith [sq_nonneg u.2]

private lemma prod_sq_add_sq_le (u : ℝ × ℝ) : u.1 ^ 2 + u.2 ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
  have h1 : |u.1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_fst_le u
  have h2 : |u.2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_snd_le u
  have h1sq : u.1 ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg u.1, sq_abs u.1]
  have h2sq : u.2 ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg u.2, sq_abs u.2]
  linarith

private lemma abs_prod_dot_le (p u : ℝ × ℝ) :
    |p.1 * u.1 + p.2 * u.2| ≤ (|p.1| + |p.2|) * ‖u‖ := by
  have h1 : |u.1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_fst_le u
  have h2 : |u.2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_snd_le u
  calc |p.1 * u.1 + p.2 * u.2| ≤ |p.1 * u.1| + |p.2 * u.2| := abs_add_le _ _
    _ = |p.1| * |u.1| + |p.2| * |u.2| := by rw [abs_mul, abs_mul]
    _ ≤ |p.1| * ‖u‖ + |p.2| * ‖u‖ := by gcongr
    _ = (|p.1| + |p.2|) * ‖u‖ := by ring

private lemma abs_two_mul_dot_mul_dot_le (p u w : ℝ × ℝ) :
    |2 * (p.1 * u.1 + p.2 * u.2) * (p.1 * w.1 + p.2 * w.2)| ≤
      2 * (|p.1| + |p.2|) ^ 2 * ‖u‖ * ‖w‖ := by
  have hu := abs_prod_dot_le p u
  have hw := abs_prod_dot_le p w
  calc |2 * (p.1 * u.1 + p.2 * u.2) * (p.1 * w.1 + p.2 * w.2)|
      = 2 * |p.1 * u.1 + p.2 * u.2| * |p.1 * w.1 + p.2 * w.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * ((|p.1| + |p.2|) * ‖u‖) * ((|p.1| + |p.2|) * ‖w‖) := by gcongr
    _ = 2 * (|p.1| + |p.2|) ^ 2 * ‖u‖ * ‖w‖ := by ring

private lemma exists_ball_hasFDerivAt_sub_le {f : ℝ × ℝ → ℝ × ℝ} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r₀ > (0 : ℝ), ∀ z, dist z x₀ < r₀ → ‖f z - A (z - x₀)‖ ≤ ε₀ * ‖z - x₀‖ := by
  have hev : ∀ᶠ z in 𝓝 x₀, ‖z - x₀‖⁻¹ * ‖f z - f x₀ - A (z - x₀)‖ < ε₀ :=
    (hasFDerivAt_iff_tendsto.mp hf').eventually (gt_mem_nhds hε₀)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r₀, hr₀, fun z hz ↦ ?_⟩
  by_cases hzx : z = x₀
  · subst hzx; simp [hf0]
  · have hpos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    have hlt := hball hz
    rw [hf0, sub_zero] at hlt
    have hm := mul_le_mul_of_nonneg_left hlt.le hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hm
    exact hm.trans_eq (mul_comm _ _)

/-! ### 4. Planar Hurwitz Indirect Lyapunov Stability (`tr < 0`, `det > 0`) -/

private lemma exists_hurwitz_quadratic_lyapunov {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (htr : M.trace < 0) (hdet : 0 < M.det) :
    ∃ (V : ℝ × ℝ → ℝ) (DV : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ) (r₀ c₁ c₂ c₃ : ℝ),
      0 < r₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ z : ℝ × ℝ, HasFDerivAt V (DV z) z) ∧
      (∀ z : ℝ × ℝ, c₁ * dist z x₀ ^ 2 ≤ V z ∧ V z ≤ c₂ * dist z x₀ ^ 2) ∧
      (∀ z : ℝ × ℝ, dist z x₀ < r₀ → DV z (f z) ≤ -c₃ * dist z x₀ ^ 2) := by
  set a : ℝ := M 0 0; set b : ℝ := M 0 1; set c : ℝ := M 1 0; set d : ℝ := M 1 1
  set detM : ℝ := M.det; set trM : ℝ := M.trace
  have hdet_eq : detM = a * d - b * c := Matrix.det_fin_two M
  have htr_eq : trM = a + d := Matrix.trace_fin_two M
  let V₀ : ℝ × ℝ → ℝ := fun u ↦
    detM * (u.1 ^ 2 + u.2 ^ 2) + (d * u.1 - b * u.2) ^ 2 + (-c * u.1 + a * u.2) ^ 2
  let V : ℝ × ℝ → ℝ := fun z ↦ V₀ (z - x₀)
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Ldb := d • L₁ - b • L₂
  let Lca := (-c) • L₁ + a • L₂
  let DV₀ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun u ↦
    (2 * detM * u.1) • L₁ + (2 * detM * u.2) • L₂ + (2 * Ldb u) • Ldb + (2 * Lca u) • Lca
  have hDV₀_eval : ∀ u w : ℝ × ℝ, DV₀ u w =
      2 * detM * (u.1 * w.1 + u.2 * w.2) +
      2 * (d * u.1 - b * u.2) * (d * w.1 - b * w.2) +
      2 * (-c * u.1 + a * u.2) * (-c * w.1 + a * w.2) := fun u w ↦ by
    simp only [DV₀, Ldb, Lca, L₁, L₂, add_apply, sub_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring
  have hV₀_eq : V₀ = fun u ↦ detM * (L₁ u ^ 2 + L₂ u ^ 2) + Ldb u ^ 2 + Lca u ^ 2 := by
    ext u
    simp only [V₀, Ldb, Lca, L₁, L₂, sub_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hV_fd : ∀ z : ℝ × ℝ, HasFDerivAt V (DV₀ (z - x₀)) z := fun z ↦ by
    have hV₀_fd : ∀ u : ℝ × ℝ, HasFDerivAt V₀ (DV₀ u) u := fun u ↦ by
      rw [hV₀_eq]
      have h1 := (((L₁.hasFDerivAt (x := u)).pow 2).add
        ((L₂.hasFDerivAt (x := u)).pow 2)).const_mul detM
      refine ((h1.add ((Ldb.hasFDerivAt (x := u)).pow 2)).add
        ((Lca.hasFDerivAt (x := u)).pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      rw [hDV₀_eval]
      simp only [Ldb, Lca, L₁, L₂, add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Nat.cast_ofNat]
      ring
    exact ((hV₀_fd (z - x₀)).comp z ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hDV₀_lin : ∀ u : ℝ × ℝ,
      DV₀ u (prodMatrixCLM M u) = 2 * detM * trM * (u.1 ^ 2 + u.2 ^ 2) := fun u ↦ by
    rw [hDV₀_eval, prodMatrixCLM_apply]
    rw [hdet_eq, htr_eq]; ring
  set K_D : ℝ := 2 * (2 * |detM| + (|d| + |b|) ^ 2 + (|c| + |a|) ^ 2) + 1
  have hK_D : 0 < K_D := by positivity
  have hDV₀_bd : ∀ u w : ℝ × ℝ, |DV₀ u w| ≤ K_D * ‖u‖ * ‖w‖ := fun u w ↦ by
    have h1u : |u.1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_fst_le u
    have h2u : |u.2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_snd_le u
    have h1w : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
    have h2w : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
    have hsum : |u.1 * w.1 + u.2 * w.2| ≤ 2 * ‖u‖ * ‖w‖ := by
      calc |u.1 * w.1 + u.2 * w.2|
          ≤ |u.1 * w.1| + |u.2 * w.2| := abs_add_le _ _
        _ = |u.1| * |w.1| + |u.2| * |w.2| := by rw [abs_mul, abs_mul]
        _ ≤ ‖u‖ * ‖w‖ + ‖u‖ * ‖w‖ := by gcongr
        _ = 2 * ‖u‖ * ‖w‖ := by ring
    have hdb := abs_two_mul_dot_mul_dot_le (d, -b) u w
    have hca := abs_two_mul_dot_mul_dot_le (-c, a) u w
    simp only [abs_neg] at hdb hca
    have ht1 : |2 * detM * (u.1 * w.1 + u.2 * w.2)| ≤ 4 * |detM| * ‖u‖ * ‖w‖ := by
      calc |2 * detM * (u.1 * w.1 + u.2 * w.2)|
          = 2 * |detM| * |u.1 * w.1 + u.2 * w.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |detM| * (2 * ‖u‖ * ‖w‖) := by gcongr
        _ = 4 * |detM| * ‖u‖ * ‖w‖ := by ring
    have hdb' : |2 * (d * u.1 - b * u.2) * (d * w.1 - b * w.2)| ≤
        2 * (|d| + |b|) ^ 2 * ‖u‖ * ‖w‖ := by
      simpa only [sub_eq_add_neg, neg_mul] using hdb
    have hca' : |2 * (-c * u.1 + a * u.2) * (-c * w.1 + a * w.2)| ≤
        2 * (|c| + |a|) ^ 2 * ‖u‖ * ‖w‖ := hca
    have hsum3 : |DV₀ u w| ≤
        |2 * detM * (u.1 * w.1 + u.2 * w.2)| +
        |2 * (d * u.1 - b * u.2) * (d * w.1 - b * w.2)| +
        |2 * (-c * u.1 + a * u.2) * (-c * w.1 + a * w.2)| := by
      rw [hDV₀_eval]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hnuw : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg u) (norm_nonneg w)
    calc |DV₀ u w| ≤ 4 * |detM| * ‖u‖ * ‖w‖ + 2 * (|d| + |b|) ^ 2 * ‖u‖ * ‖w‖ +
            2 * (|c| + |a|) ^ 2 * ‖u‖ * ‖w‖ := by linarith
      _ ≤ K_D * ‖u‖ * ‖w‖ := by dsimp only [K_D]; nlinarith
  set ε₀ : ℝ := -(detM * trM) / K_D
  have hε₀ : 0 < ε₀ := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hdet htr)) hK_D
  obtain ⟨r₀, hr₀, hrem⟩ := exists_ball_hasFDerivAt_sub_le hf0 hf' hε₀
  set c₁ : ℝ := detM
  set c₂ : ℝ := 2 * (detM + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
  set c₃ : ℝ := -(detM * trM)
  refine ⟨V, fun z ↦ DV₀ (z - x₀), r₀, c₁, c₂, c₃, hr₀, hdet, by positivity,
    neg_pos.mpr (mul_neg_of_pos_of_neg hdet htr), hV_fd, fun z ↦ ?_, fun z hdist ↦ ?_⟩
  · set u : ℝ × ℝ := z - x₀
    have hlo : detM * (u.1 ^ 2 + u.2 ^ 2) ≤ V₀ u := by
      dsimp only [V₀]; nlinarith [sq_nonneg (d * u.1 - b * u.2), sq_nonneg (-c * u.1 + a * u.2)]
    have hhi : V₀ u ≤ (detM + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
      dsimp only [V₀]; nlinarith [sq_nonneg (b * u.1 + d * u.2), sq_nonneg (a * u.1 + c * u.2)]
    rw [dist_eq_norm]
    exact ⟨(mul_le_mul_of_nonneg_left (prod_norm_sq_le u) hdet.le).trans hlo,
      hhi.trans (by
        have := mul_le_mul_of_nonneg_left (prod_sq_add_sq_le u)
          (by positivity : 0 ≤ detM + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
        dsimp only [c₂]; linarith)⟩
  · set u : ℝ × ℝ := z - x₀
    have hdecomp : DV₀ u (f z) =
        DV₀ u (prodMatrixCLM M u) + DV₀ u (f z - prodMatrixCLM M u) := by
      rw [← map_add, add_sub_cancel]
    have h1 : DV₀ u (prodMatrixCLM M u) ≤ 2 * detM * trM * ‖u‖ ^ 2 := by
      rw [hDV₀_lin u]
      exact mul_le_mul_of_nonpos_left (prod_norm_sq_le u)
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hdet.le) htr.le)
    have h2 : DV₀ u (f z - prodMatrixCLM M u) ≤ c₃ * ‖u‖ ^ 2 := by
      have hbd := (le_abs_self _).trans (hDV₀_bd u (f z - prodMatrixCLM M u))
      have hmul := mul_le_mul_of_nonneg_left (hrem z hdist) (mul_nonneg hK_D.le (norm_nonneg u))
      have heq : K_D * ‖u‖ * (ε₀ * ‖u‖) = c₃ * ‖u‖ ^ 2 := by
        dsimp only [ε₀, c₃]; field_simp [hK_D.ne']
      linarith
    rw [hdecomp, dist_eq_norm]
    dsimp only [c₃] at h2 ⊢; linarith

/-- **Planar Hurwitz indirect exponential stability**: if `f x₀ = 0`, `Df(x₀) = M` with
`M.trace < 0` and `0 < M.det`, then `x₀` is exponentially stable for `x' = f x` on `Set.univ`. -/
theorem isExpStableOn_of_hasFDerivAt_hurwitz {f : ℝ × ℝ → ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) : ODE.IsExpStableOn f Set.univ x₀ := by
  obtain ⟨V, DV, r₀, c₁, c₂, c₃, hr₀, hc₁, hc₂, hc₃, hV_fd, hbounds, hderiv⟩ :=
    exists_hurwitz_quadratic_lyapunov hf0 hf' htr hdet
  have hV_cont : ContinuousOn V univ :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hV_fd z).continuousAt).continuousOn
  exact ODE.isExpStableOn_of_quadratic_lyapunov hr₀ hc₁ hc₂ hc₃ hV_cont
    (fun z _ _ ↦ hbounds z)
    (fun _ _ p hp t ht hdist ↦ ⟨DV (p t) (f (p t)),
      (hV_fd (p t)).comp_hasDerivWithinAt t (hp.hasDerivWithinAt_Ici ht), hderiv (p t) hdist⟩)

/-- **Planar Hurwitz indirect asymptotic stability**: if `f x₀ = 0` and `Df(x₀) = M` with
`M.trace < 0` and `0 < M.det`, then `x₀` is asymptotically stable for `x' = f x` on `Set.univ`. -/
theorem isAsympStableOn_of_hasFDerivAt_hurwitz {f : ℝ × ℝ → ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) : ODE.IsAsympStableOn f Set.univ x₀ :=
  (isExpStableOn_of_hasFDerivAt_hurwitz hf0 hf' htr hdet).isAsympStableOn

/-- **Planar Hurwitz indirect Lyapunov stability**: if `f x₀ = 0`, `Df(x₀) = M` with
`M.trace < 0` and `0 < M.det`, then `x₀` is Lyapunov stable (`IsLyapunovStable f x₀`) for
`x' = f x`. -/
theorem isLyapunovStable_of_hasFDerivAt_hurwitz {f : ℝ × ℝ → ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) : IsLyapunovStable f x₀ := by
  obtain ⟨V, DV, r₀, c₁, c₂, c₃, hr₀, hc₁, hc₂, hc₃, hV_fd, hbounds, hderiv⟩ :=
    exists_hurwitz_quadratic_lyapunov hf0 hf' htr hdet
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  set ε' : ℝ := min ε (r₀ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hr₀)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt_r₀ : ε' < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  set δ : ℝ := min (ε' / 2) (Real.sqrt (c₁ * ε' ^ 2 / (2 * c₂)))
  have hδ_pos : 0 < δ := lt_min (half_pos hε'_pos) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδ_pos, fun T _ x hx hx0 t ht ↦ ?_⟩
  suffices hlt : ∀ s ∈ Set.Icc 0 T, ‖x s - x₀‖ < ε' from (hlt t ht).trans_le hε'_le
  by_contra hnot
  push Not at hnot
  let A : Set ℝ := {s ∈ Set.Icc 0 T | ε' ≤ ‖x s - x₀‖}
  have hA_ne : A.Nonempty := hnot
  have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - x₀‖) (Set.Icc 0 T) :=
    (hx.continuousOn.sub continuousOn_const).norm
  have hA_closed : IsClosed A :=
    hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set tStar : ℝ := sInf A
  have htStar : tStar ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have hbefore : ∀ s ∈ Set.Ico 0 tStar, dist (x s) x₀ < r₀ := fun s hs ↦ by
    have hs_not : s ∉ A := fun hmem ↦ not_le_of_gt hs.2 (csInf_le hA_bdd hmem)
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans htStar.1.2⟩
    have hs_lt : ‖x s - x₀‖ < ε' := by
      by_contra hge
      exact hs_not ⟨hs_icc, not_lt.mp hge⟩
    rw [dist_eq_norm]
    exact hs_lt.trans hε'_lt_r₀
  have hVx_cont : ContinuousOn (V ∘ x) (Set.Icc 0 tStar) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hV_fd z).continuousAt).comp_continuousOn
      (hx.continuousOn.mono (Set.Icc_subset_Icc_right htStar.1.2))
  have hVx_deriv : ∀ s ∈ Set.Ico 0 tStar,
      HasDerivWithinAt (V ∘ x) (DV (x s) (f (x s))) (Set.Ici s) s := fun s hs ↦
    (hV_fd (x s)).comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le htStar.1.2⟩)
  have hVx_nonpos : ∀ s ∈ Set.Ico 0 tStar, DV (x s) (f (x s)) ≤ -0 * (V ∘ x) s := fun s hs ↦ by
    have h1 := hderiv (x s) (hbefore s hs)
    have h2 : -c₃ * dist (x s) x₀ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (dist (x s) x₀)]
    linarith
  have hV_le : V (x tStar) ≤ V (x 0) := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_def] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hVx_cont hVx_deriv hVx_nonpos
        ⟨htStar.1.1, le_rfl⟩
  have hV0_lt : V (x 0) < c₁ * ε' ^ 2 := by
    have h0_sq : ‖x 0 - x₀‖ ^ 2 < c₁ * ε' ^ 2 / (2 * c₂) := by
      have hlt_rt : ‖x 0 - x₀‖ < Real.sqrt (c₁ * ε' ^ 2 / (2 * c₂)) :=
        hx0.trans_le (min_le_right _ _)
      have hsq := pow_lt_pow_left₀ hlt_rt (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hup : V (x 0) ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := by
      simpa only [dist_eq_norm] using (hbounds (x 0)).2
    have hc2_lt : c₂ * ‖x 0 - x₀‖ ^ 2 < c₁ * ε' ^ 2 / 2 := by
      calc c₂ * ‖x 0 - x₀‖ ^ 2 < c₂ * (c₁ * ε' ^ 2 / (2 * c₂)) :=
            mul_lt_mul_of_pos_left h0_sq hc₂
        _ = c₁ * ε' ^ 2 / 2 := by field_simp [hc₂.ne']
    linarith [show 0 < c₁ * ε' ^ 2 by positivity]
  have hVt_ge : c₁ * ε' ^ 2 ≤ V (x tStar) := by
    have hsq : ε' ^ 2 ≤ dist (x tStar) x₀ ^ 2 := by
      rw [dist_eq_norm]
      exact pow_le_pow_left₀ hε'_pos.le htStar.2 2
    exact (mul_le_mul_of_nonneg_left hsq hc₁.le).trans (hbounds (x tStar)).1
  linarith

/-! ### 5. Planar Saddle Instability (`det < 0`) -/

private lemma exists_left_eig_of_planarCharRoot {a b c d μ : ℝ}
    (hdet : a * d - b * c < 0) (hμ : (a - μ) * (d - μ) = b * c) :
    ∃ w : ℝ × ℝ, w ≠ 0 ∧ w.1 * a + w.2 * c = μ * w.1 ∧
      w.1 * b + w.2 * d = μ * w.2 := by
  by_cases h1 : (c, μ - a) ≠ (0, 0)
  · refine ⟨(c, μ - a), h1, by ring, ?_⟩
    calc c * b + (μ - a) * d = μ * (μ - a) + (b * c - (a - μ) * (d - μ)) := by ring
      _ = μ * (μ - a) := by rw [hμ]; ring
  · have h2 : (μ - d, b) ≠ (0, 0) := fun heq ↦ by
      have hc0 : c = 0 := congrArg Prod.fst (not_ne_iff.mp h1)
      have haμ : μ = a := sub_eq_zero.mp (congrArg Prod.snd (not_ne_iff.mp h1))
      have hdμ : μ = d := sub_eq_zero.mp (congrArg Prod.fst heq)
      have hb0 : b = 0 := congrArg Prod.snd heq
      rw [← haμ, ← hdμ, hb0, hc0] at hdet; nlinarith [sq_nonneg μ]
    refine ⟨(μ - d, b), h2, ?_, by ring⟩
    calc (μ - d) * a + b * c = μ * (μ - d) + (b * c - (a - μ) * (d - μ)) := by ring
      _ = μ * (μ - d) := by rw [hμ]; ring

private lemma exists_right_eig_of_planarCharRoot {a b c d μ : ℝ}
    (hdet : a * d - b * c < 0) (hμ : (a - μ) * (d - μ) = b * c) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ a * v.1 + b * v.2 = μ * v.1 ∧
      c * v.1 + d * v.2 = μ * v.2 := by
  by_cases h1 : (b, μ - a) ≠ (0, 0)
  · refine ⟨(b, μ - a), h1, by ring, ?_⟩
    calc c * b + d * (μ - a) = μ * (μ - a) + (b * c - (a - μ) * (d - μ)) := by ring
      _ = μ * (μ - a) := by rw [hμ]; ring
  · have h2 : (μ - d, c) ≠ (0, 0) := fun heq ↦ by
      have hb0 : b = 0 := congrArg Prod.fst (not_ne_iff.mp h1)
      have haμ : μ = a := sub_eq_zero.mp (congrArg Prod.snd (not_ne_iff.mp h1))
      have hdμ : μ = d := sub_eq_zero.mp (congrArg Prod.fst heq)
      have hc0 : c = 0 := congrArg Prod.snd heq
      rw [← haμ, ← hdμ, hb0, hc0] at hdet; nlinarith [sq_nonneg μ]
    refine ⟨(μ - d, c), h2, ?_, by ring⟩
    calc a * (μ - d) + b * c = μ * (μ - d) + (b * c - (a - μ) * (d - μ)) := by ring
      _ = μ * (μ - d) := by rw [hμ]; ring

private lemma exists_saddle_chetaev_data {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    ∃ (μ₁ μ₂ : ℝ) (wPos wNeg vPos : ℝ × ℝ) (c₀ : ℝ),
      μ₁ < 0 ∧ 0 < μ₂ ∧ 0 < c₀ ∧
      (∀ u : ℝ × ℝ, wPos.1 * (prodMatrixCLM M u).1 + wPos.2 * (prodMatrixCLM M u).2 =
        μ₂ * (wPos.1 * u.1 + wPos.2 * u.2)) ∧
      (∀ u : ℝ × ℝ, wNeg.1 * (prodMatrixCLM M u).1 + wNeg.2 * (prodMatrixCLM M u).2 =
        μ₁ * (wNeg.1 * u.1 + wNeg.2 * u.2)) ∧
      wNeg.1 * vPos.1 + wNeg.2 * vPos.2 = 0 ∧
      wPos.1 * vPos.1 + wPos.2 * vPos.2 ≠ 0 ∧
      ∀ u : ℝ × ℝ, c₀ * (u.1 ^ 2 + u.2 ^ 2) ≤
        (wPos.1 * u.1 + wPos.2 * u.2) ^ 2 + (wNeg.1 * u.1 + wNeg.2 * u.2) ^ 2 := by
  set a : ℝ := M 0 0; set b : ℝ := M 0 1; set c : ℝ := M 1 0; set d : ℝ := M 1 1
  have hdet_entries : a * d - b * c < 0 := by simpa only [Matrix.det_fin_two] using hdet
  obtain ⟨μ₂, hμ₂_pos, hroot₂⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries
  have hpoly₂ : μ₂ ^ 2 - (a + d) * μ₂ + (a * d - b * c) = 0 := by
    rw [ODE.isPlanarCharRoot_iff] at hroot₂
    exact_mod_cast hroot₂
  have hchar₂ : (a - μ₂) * (d - μ₂) = b * c := by linear_combination hpoly₂
  set μ₁ : ℝ := a + d - μ₂
  have hμ₁_mul : μ₁ * μ₂ = a * d - b * c := by linear_combination -hpoly₂
  have hμ₁_neg : μ₁ < 0 := by nlinarith
  have hchar₁ : (a - μ₁) * (d - μ₁) = b * c := by
    have : μ₁ ^ 2 - (a + d) * μ₁ + (a * d - b * c) = 0 := by
      dsimp only [μ₁] at hμ₁_mul ⊢; linarith
    linear_combination this
  obtain ⟨wPos, hwPos_ne, hwPos1, hwPos2⟩ :=
    exists_left_eig_of_planarCharRoot hdet_entries hchar₂
  obtain ⟨wNeg, hwNeg_ne, hwNeg1, hwNeg2⟩ :=
    exists_left_eig_of_planarCharRoot hdet_entries hchar₁
  obtain ⟨vPos, hvPos_ne, hvPos1, hvPos2⟩ :=
    exists_right_eig_of_planarCharRoot hdet_entries hchar₂
  have hwNeg_dot : wNeg.1 * vPos.1 + wNeg.2 * vPos.2 = 0 := by
    have hmul_eq : μ₁ * (wNeg.1 * vPos.1 + wNeg.2 * vPos.2) =
        μ₂ * (wNeg.1 * vPos.1 + wNeg.2 * vPos.2) := by
      calc μ₁ * (wNeg.1 * vPos.1 + wNeg.2 * vPos.2)
          = (μ₁ * wNeg.1) * vPos.1 + (μ₁ * wNeg.2) * vPos.2 := by ring
        _ = (wNeg.1 * a + wNeg.2 * c) * vPos.1 + (wNeg.1 * b + wNeg.2 * d) * vPos.2 := by
            rw [← hwNeg1, ← hwNeg2]
        _ = wNeg.1 * (a * vPos.1 + b * vPos.2) + wNeg.2 * (c * vPos.1 + d * vPos.2) := by ring
        _ = wNeg.1 * (μ₂ * vPos.1) + wNeg.2 * (μ₂ * vPos.2) := by rw [hvPos1, hvPos2]
        _ = μ₂ * (wNeg.1 * vPos.1 + wNeg.2 * vPos.2) := by ring
    have hdiff : (μ₁ - μ₂) * (wNeg.1 * vPos.1 + wNeg.2 * vPos.2) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
  set D : ℝ := wPos.1 * wNeg.2 - wPos.2 * wNeg.1
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hcross : wPos.1 * wNeg.2 = wPos.2 * wNeg.1 := sub_eq_zero.mp hD0
    have h11 : wPos.1 * wNeg.1 = 0 := by
      have h : (μ₂ - μ₁) * (wPos.1 * wNeg.1) = 0 := by
        calc (μ₂ - μ₁) * (wPos.1 * wNeg.1)
            = (μ₂ * wPos.1) * wNeg.1 - wPos.1 * (μ₁ * wNeg.1) := by ring
          _ = (wPos.1 * a + wPos.2 * c) * wNeg.1 - wPos.1 * (wNeg.1 * a + wNeg.2 * c) := by
              rw [hwPos1, hwNeg1]
          _ = c * (wPos.2 * wNeg.1 - wPos.1 * wNeg.2) := by ring
          _ = 0 := by rw [hcross]; ring
      exact (mul_eq_zero.mp h).resolve_left (by linarith)
    have h21 : wPos.2 * wNeg.1 = 0 := by
      have h : (μ₂ - μ₁) * (wPos.2 * wNeg.1) = 0 := by
        calc (μ₂ - μ₁) * (wPos.2 * wNeg.1)
            = (μ₂ * wPos.1) * wNeg.2 - wPos.2 * (μ₁ * wNeg.1) +
                μ₂ * (wPos.2 * wNeg.1 - wPos.1 * wNeg.2) := by ring
          _ = (wPos.1 * a + wPos.2 * c) * wNeg.2 - wPos.2 * (wNeg.1 * a + wNeg.2 * c) := by
              rw [hwPos1, hwNeg1, hcross]; ring
          _ = a * (wPos.1 * wNeg.2 - wPos.2 * wNeg.1) := by ring
          _ = 0 := by rw [hcross]; ring
      exact (mul_eq_zero.mp h).resolve_left (by linarith)
    have h12 : wPos.1 * wNeg.2 = 0 := hcross.trans h21
    have h22 : wPos.2 * wNeg.2 = 0 := by
      have h : (μ₂ - μ₁) * (wPos.2 * wNeg.2) = 0 := by
        calc (μ₂ - μ₁) * (wPos.2 * wNeg.2)
            = (μ₂ * wPos.2) * wNeg.2 - wPos.2 * (μ₁ * wNeg.2) := by ring
          _ = (wPos.1 * b + wPos.2 * d) * wNeg.2 - wPos.2 * (wNeg.1 * b + wNeg.2 * d) := by
              rw [hwPos2, hwNeg2]
          _ = b * (wPos.1 * wNeg.2 - wPos.2 * wNeg.1) := by ring
          _ = 0 := by rw [hcross]; ring
      exact (mul_eq_zero.mp h).resolve_left (by linarith)
    have hprod : (wPos.1 ^ 2 + wPos.2 ^ 2) * (wNeg.1 ^ 2 + wNeg.2 ^ 2) = 0 := by
      linear_combination (wPos.1 * wNeg.1) * h11 + (wPos.1 * wNeg.2) * h12 +
        (wPos.2 * wNeg.1) * h21 + (wPos.2 * wNeg.2) * h22
    rcases mul_eq_zero.mp hprod with hwp | hwn
    · exact hwPos_ne (Prod.ext
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg wPos.1, sq_nonneg wPos.2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg wPos.1, sq_nonneg wPos.2])))
    · exact hwNeg_ne (Prod.ext
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg wNeg.1, sq_nonneg wNeg.2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg wNeg.1, sq_nonneg wNeg.2])))
  have hwPos_dot : wPos.1 * vPos.1 + wPos.2 * vPos.2 ≠ 0 := by
    have hD_ne' : wPos.1 * wNeg.2 - wPos.2 * wNeg.1 ≠ 0 := hD_ne
    intro h0
    have hv1 : (wPos.1 * wNeg.2 - wPos.2 * wNeg.1) * vPos.1 = 0 := by
      linear_combination wNeg.2 * h0 - wPos.2 * hwNeg_dot
    have hv2 : (wPos.1 * wNeg.2 - wPos.2 * wNeg.1) * vPos.2 = 0 := by
      linear_combination -wNeg.1 * h0 + wPos.1 * hwNeg_dot
    exact hvPos_ne (Prod.ext
      ((mul_eq_zero.mp hv1).resolve_left hD_ne')
      ((mul_eq_zero.mp hv2).resolve_left hD_ne'))
  set S : ℝ := wPos.1 ^ 2 + wPos.2 ^ 2 + wNeg.1 ^ 2 + wNeg.2 ^ 2
  have hS_pos : 0 < S := by
    have : wPos.1 ^ 2 + wPos.2 ^ 2 ≠ 0 := fun h ↦ hwPos_ne (Prod.ext
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg wPos.1, sq_nonneg wPos.2]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg wPos.1, sq_nonneg wPos.2])))
    have hwp_pos : 0 < wPos.1 ^ 2 + wPos.2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm this)
    dsimp only [S]; linarith [sq_nonneg wNeg.1, sq_nonneg wNeg.2]
  refine ⟨μ₁, μ₂, wPos, wNeg, vPos, D ^ 2 / S, hμ₁_neg, hμ₂_pos,
    div_pos (sq_pos_of_ne_zero hD_ne) hS_pos, ?_, ?_, hwNeg_dot, hwPos_dot, ?_⟩
  · intro u; simp only [prodMatrixCLM_apply]; linear_combination u.1 * hwPos1 + u.2 * hwPos2
  · intro u; simp only [prodMatrixCLM_apply]; linear_combination u.1 * hwNeg1 + u.2 * hwNeg2
  · intro u
    set p₁ := wPos.1 * u.1 + wPos.2 * u.2; set p₂ := wNeg.1 * u.1 + wNeg.2 * u.2
    have hDu1 : D * u.1 = wNeg.2 * p₁ - wPos.2 * p₂ := by dsimp only [D, p₁, p₂]; ring
    have hDu2 : D * u.2 = -wNeg.1 * p₁ + wPos.1 * p₂ := by dsimp only [D, p₁, p₂]; ring
    have hs1 : (wNeg.2 * p₁ - wPos.2 * p₂) ^ 2 ≤ (wNeg.2 ^ 2 + wPos.2 ^ 2) * (p₁ ^ 2 + p₂ ^ 2) := by
      nlinarith [sq_nonneg (wPos.2 * p₁ + wNeg.2 * p₂)]
    have hs2 : (-wNeg.1 * p₁ + wPos.1 * p₂) ^ 2 ≤
        (wNeg.1 ^ 2 + wPos.1 ^ 2) * (p₁ ^ 2 + p₂ ^ 2) := by
      nlinarith [sq_nonneg (wPos.1 * p₁ + wNeg.1 * p₂)]
    have hsum : D ^ 2 * (u.1 ^ 2 + u.2 ^ 2) =
        (wNeg.2 * p₁ - wPos.2 * p₂) ^ 2 + (-wNeg.1 * p₁ + wPos.1 * p₂) ^ 2 := by
      calc D ^ 2 * (u.1 ^ 2 + u.2 ^ 2) = (D * u.1) ^ 2 + (D * u.2) ^ 2 := by ring
        _ = (wNeg.2 * p₁ - wPos.2 * p₂) ^ 2 + (-wNeg.1 * p₁ + wPos.1 * p₂) ^ 2 := by rw [hDu1, hDu2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hS_pos]
    dsimp only [S]; linarith

/-- **Planar saddle instability**: if `f x₀ = 0`, `Df(x₀) = M` with `M.det < 0`, and global forward
solutions exist in some neighborhood of `x₀`, then `x₀` is not Lyapunov stable on `Set.univ`. -/
theorem not_isLyapunovStableOn_of_hasFDerivAt_det_neg {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (hdet : M.det < 0)
    (hex : ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball x₀ r,
      ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f Set.univ y x) :
    ¬ ODE.IsLyapunovStableOn f Set.univ x₀ := by
  intro hstab
  obtain ⟨μ₁, μ₂, wPos, wNeg, vPos, c₀, hμ₁_neg, hμ₂_pos, hc₀, hwPos_M, hwNeg_M,
    hwNeg_dot, hwPos_dot, hlower⟩ := exists_saddle_chetaev_data hdet
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let LPos : (ℝ × ℝ) →L[ℝ] ℝ := wPos.1 • L₁ + wPos.2 • L₂
  let LNeg : (ℝ × ℝ) →L[ℝ] ℝ := wNeg.1 • L₁ + wNeg.2 • L₂
  let V₀ : ℝ × ℝ → ℝ := fun u ↦ (LPos u) ^ 2 - (LNeg u) ^ 2
  let V : ℝ × ℝ → ℝ := fun z ↦ V₀ (z - x₀)
  let DV₀ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun u ↦ (2 * LPos u) • LPos - (2 * LNeg u) • LNeg
  have hV_fd : ∀ z : ℝ × ℝ, HasFDerivAt V (DV₀ (z - x₀)) z := fun z ↦ by
    have h0 : ∀ u : ℝ × ℝ, HasFDerivAt V₀ (DV₀ u) u := fun u ↦
      ((LPos.hasFDerivAt.pow 2).sub (LNeg.hasFDerivAt.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [DV₀, sub_apply, smul_apply, smul_eq_mul]; ring)
    exact ((h0 (z - x₀)).comp z ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hDV₀_lin : ∀ u : ℝ × ℝ,
      DV₀ u (prodMatrixCLM M u) = 2 * μ₂ * (LPos u) ^ 2 - 2 * μ₁ * (LNeg u) ^ 2 := fun u ↦ by
    simp only [DV₀, sub_apply, smul_apply, smul_eq_mul, LPos, LNeg, L₁, L₂, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hwPos_M u, hwNeg_M u]
    ring
  set K_D : ℝ := 2 * (|wPos.1| + |wPos.2|) ^ 2 + 2 * (|wNeg.1| + |wNeg.2|) ^ 2 + 1
  have hK_D : 0 < K_D := by positivity
  have hDV₀_bd : ∀ u w : ℝ × ℝ, |DV₀ u w| ≤ K_D * ‖u‖ * ‖w‖ := fun u w ↦ by
    have h1 := abs_two_mul_dot_mul_dot_le wPos u w
    have h2 := abs_two_mul_dot_mul_dot_le wNeg u w
    have hnuw : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg u) (norm_nonneg w)
    calc |DV₀ u w|
        = |2 * (wPos.1 * u.1 + wPos.2 * u.2) * (wPos.1 * w.1 + wPos.2 * w.2) -
            2 * (wNeg.1 * u.1 + wNeg.2 * u.2) * (wNeg.1 * w.1 + wNeg.2 * w.2)| := by
          simp only [DV₀, LPos, LNeg, L₁, L₂, sub_apply, add_apply, smul_apply, smul_eq_mul,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      _ ≤ |2 * (wPos.1 * u.1 + wPos.2 * u.2) * (wPos.1 * w.1 + wPos.2 * w.2)| +
          |2 * (wNeg.1 * u.1 + wNeg.2 * u.2) * (wNeg.1 * w.1 + wNeg.2 * w.2)| := abs_sub _ _
      _ ≤ K_D * ‖u‖ * ‖w‖ := by dsimp only [K_D]; nlinarith
  set μMin : ℝ := min μ₂ (-μ₁)
  have hμMin : 0 < μMin := lt_min hμ₂_pos (neg_pos.mpr hμ₁_neg)
  set κ : ℝ := μMin * c₀
  have hκ : 0 < κ := mul_pos hμMin hc₀
  set ε₀ : ℝ := κ / K_D
  obtain ⟨r₀, hr₀, hrem⟩ := exists_ball_hasFDerivAt_sub_le hf0 hf' (div_pos hκ hK_D)
  set K_V : ℝ := (|wPos.1| + |wPos.2|) ^ 2 + 1
  have hK_V : 0 < K_V := by positivity
  have hV_upper : ∀ u : ℝ × ℝ, V₀ u ≤ K_V * ‖u‖ ^ 2 := fun u ↦ by
    have hLp : |LPos u| ≤ (|wPos.1| + |wPos.2|) * ‖u‖ := by
      simpa only [LPos, L₁, L₂, add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using abs_prod_dot_le wPos u
    have hsq : (LPos u) ^ 2 ≤ (|wPos.1| + |wPos.2|) ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs (LPos u)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hLp 2).trans_eq (by ring)
    have hnsq : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
    dsimp only [V₀, K_V]; nlinarith [sq_nonneg (LNeg u)]
  obtain ⟨r, hr, hex_sol⟩ := hex
  obtain ⟨δ, hδ, hstay⟩ := hstab r₀ hr₀
  set s : ℝ := min (r / 2) (δ / 2) / (‖vPos‖ + 1)
  have hs_pos : 0 < s := div_pos (lt_min (half_pos hr) (half_pos hδ)) (by positivity)
  set y : ℝ × ℝ := x₀ + s • vPos
  have hy_norm : ‖y - x₀‖ < min (r / 2) (δ / 2) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    calc s * ‖vPos‖ < s * (‖vPos‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hs_pos
      _ = min (r / 2) (δ / 2) := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p, hp⟩ := hex_sol y (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hy_norm.trans_le ((min_le_left _ _).trans (by linarith)))
  have hp_stay : ∀ t, 0 ≤ t → dist (p t) x₀ < r₀ := fun t ht ↦
    hstay y (mem_univ y) (by
      rw [dist_eq_norm]; exact hy_norm.trans_le ((min_le_right _ _).trans (by linarith))) p hp t ht
  set α : ℝ := κ / K_V
  have hα : 0 < α := div_pos hκ hK_V
  have hW_exp : ∀ t ≥ (0 : ℝ), V (p 0) * Real.exp (α * t) ≤ V (p t) := fun t ht ↦ by
    have hV_cont : ContinuousOn (fun τ ↦ -V (p τ)) (Ici 0) :=
      ((continuous_iff_continuousAt.mpr fun z ↦ (hV_fd z).continuousAt).comp_continuousOn
        hp.continuousOn).neg
    have hV_deriv : ∀ τ ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ -V (p τ)) (-DV₀ (p τ - x₀) (f (p τ))) (Ici τ) τ :=
      fun τ hτ ↦ ((hV_fd (p τ)).comp_hasDerivWithinAt τ (hp.hasDerivWithinAt_Ici hτ)).neg
    have hV_le : ∀ τ ∈ Ici (0 : ℝ),
        -DV₀ (p τ - x₀) (f (p τ)) ≤ -(-α) * (-V (p τ)) := fun τ hτ ↦ by
      set u : ℝ × ℝ := p τ - x₀
      have hdecomp : DV₀ u (f (p τ)) =
          DV₀ u (prodMatrixCLM M u) + DV₀ u (f (p τ) - prodMatrixCLM M u) := by
        rw [← map_add, add_sub_cancel]
      have h1 : 2 * κ * ‖u‖ ^ 2 ≤ DV₀ u (prodMatrixCLM M u) := by
        rw [hDV₀_lin u]
        have hm1 : μMin ≤ μ₂ := min_le_left _ _
        have hm2 : μMin ≤ -μ₁ := min_le_right _ _
        have hlin : 2 * μMin * ((LPos u) ^ 2 + (LNeg u) ^ 2) ≤
            2 * μ₂ * (LPos u) ^ 2 - 2 * μ₁ * (LNeg u) ^ 2 := by
          nlinarith [sq_nonneg (LPos u), sq_nonneg (LNeg u)]
        have hlow : 2 * μMin * (c₀ * (u.1 ^ 2 + u.2 ^ 2)) ≤
            2 * μMin * ((LPos u) ^ 2 + (LNeg u) ^ 2) := by
          have := hlower u
          simp only [LPos, LNeg, L₁, L₂, add_apply, smul_apply, smul_eq_mul,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          nlinarith [hμMin]
        have hnorm : 2 * κ * ‖u‖ ^ 2 ≤ 2 * μMin * (c₀ * (u.1 ^ 2 + u.2 ^ 2)) := by
          have := mul_le_mul_of_nonneg_left (prod_norm_sq_le u) (by positivity : 0 ≤ 2 * κ)
          dsimp only [κ] at this ⊢; linarith
        exact hnorm.trans (hlow.trans hlin)
      have h2 : -κ * ‖u‖ ^ 2 ≤ DV₀ u (f (p τ) - prodMatrixCLM M u) := by
        have hbd := neg_le_of_abs_le (hDV₀_bd u (f (p τ) - prodMatrixCLM M u))
        have hmul := mul_le_mul_of_nonneg_left (hrem (p τ) (hp_stay τ hτ))
          (mul_nonneg hK_D.le (norm_nonneg u))
        have heq : K_D * ‖u‖ * (ε₀ * ‖u‖) = κ * ‖u‖ ^ 2 := by
          dsimp only [ε₀]; field_simp [hK_D.ne']
        linarith
      have h3 : α * V (p τ) ≤ κ * ‖u‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hV_upper u) hα.le
        calc α * V (p τ) ≤ (κ / K_V) * (K_V * ‖u‖ ^ 2) := this
          _ = κ * ‖u‖ ^ 2 := by field_simp [hK_V.ne']
      linarith
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
    simp only [neg_neg, sub_zero] at hcomp; linarith
  have hV0_pos : 0 < V (p 0) := by
    have hp0 : p 0 - x₀ = s • vPos := by rw [hp.apply_zero, add_sub_cancel_left]
    have hLn : LNeg (p 0 - x₀) = 0 := by
      rw [hp0]
      simp only [LNeg, L₁, L₂, add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd]
      linear_combination s * hwNeg_dot
    have hLp : LPos (p 0 - x₀) ≠ 0 := by
      rw [hp0]
      simp only [LPos, L₁, L₂, add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd]
      rw [show wPos.1 * (s * vPos.1) + wPos.2 * (s * vPos.2) =
        s * (wPos.1 * vPos.1 + wPos.2 * vPos.2) by ring]
      exact mul_ne_zero hs_pos.ne' hwPos_dot
    change 0 < (LPos (p 0 - x₀)) ^ 2 - (LNeg (p 0 - x₀)) ^ 2
    rw [hLn, zero_pow (by norm_num), sub_zero]; exact sq_pos_of_ne_zero hLp
  have htend : Tendsto (fun t : ℝ ↦ V (p 0) * Real.exp (α * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)).const_mul_atTop hV0_pos
  obtain ⟨t, ht0, htgt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually_gt_atTop (K_V * r₀ ^ 2))).exists
  have hstay_t : ‖p t - x₀‖ < r₀ := by simpa only [dist_eq_norm] using hp_stay t ht0
  have hV_ub : V (p t) ≤ K_V * r₀ ^ 2 := (hV_upper (p t - x₀)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstay_t.le 2) hK_V.le)
  linarith [hW_exp t ht0]

/-! ### 6. Planar Stable-Focus Spectral Formula -/

/-- **Stable-focus characteristic roots**: for `M : Matrix (Fin 2) (Fin 2) ℝ` with `M.trace < 0`
and `M.trace ^ 2 < 4 * M.det`, the characteristic roots form a complex conjugate pair
`M.trace / 2 ± i * √(M.det - M.trace ^ 2 / 4)` with strictly negative real part and nonzero
imaginary part. -/
theorem charpoly_finTwo_stableFocus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdisc : M.trace ^ 2 < 4 * M.det) :
    let freq : ℝ := Real.sqrt (M.det - M.trace ^ 2 / 4)
    let μ₁ : ℂ := ⟨M.trace / 2, freq⟩
    let μ₂ : ℂ := ⟨M.trace / 2, -freq⟩
    0 < freq ∧ μ₁.re < 0 ∧ μ₂.re < 0 ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0 ∧
      μ₂ = starRingEnd ℂ μ₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  intro freq μ₁ μ₂
  have hfreq_pos : 0 < freq := Real.sqrt_pos.mpr (by linarith)
  have hfreq_sq : freq ^ 2 = M.det - M.trace ^ 2 / 4 := Real.sq_sqrt (by linarith)
  refine ⟨hfreq_pos, div_neg_of_neg_of_pos htr two_pos, div_neg_of_neg_of_pos htr two_pos,
    hfreq_pos.ne', neg_ne_zero.mpr hfreq_pos.ne', Complex.ext rfl rfl, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have hsum : μ₁ + μ₂ = (M.trace : ℂ) := by apply Complex.ext <;> simp [μ₁, μ₂]
  have hprod : μ₁ * μ₂ = (M.det : ℂ) := by
    apply Complex.ext
    · simp only [μ₁, μ₂, Complex.mul_re, Complex.ofReal_re]; linarith [hfreq_sq]
    · simp only [μ₁, μ₂, Complex.mul_im, Complex.ofReal_im]; ring
  have hfact : μ ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * μ +
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) = (μ - μ₁) * (μ - μ₂) := by
    rw [← Matrix.trace_fin_two M, ← Matrix.det_fin_two M, ← hsum, ← hprod]; ring
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Papers.arxiv_2605_01056
