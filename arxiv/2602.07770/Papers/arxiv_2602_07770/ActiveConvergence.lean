module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.LocalActiveError
public import Papers.arxiv_2602_07770.ViscosityHJB

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2602_07770.GradientConvergence

/-!
# Local Active-Set Gradient Convergence (`Remarks 4.3–4.4`)

Formalization in Lean with standard Lean axioms of Remarks 4.3 (`rem:errorboundsLoc:GradConvMoreau`)
and 4.4 (`rem:errorboundsLoc:Uconv`) from Section 4 of *Structure Preserving Approximation of
Semiconcave Functions* (`arXiv:2602.07770v2`), together with explicit counterexamples and
repairs for the parameter threshold, fixed-`ε` value bias, and active-set continuity gaps at
lines 1351, 1356, and 1364–1376:

1. **Remark 4.3 (`rem:errorboundsLoc:GradConvMoreau`)**:
   - Simultaneous `C(closure Ω)` value convergence `v_{n,m,ε_m} → v_n` and `L^∞(Ω_δ)` gradient
     convergence `∇ v_{n,m,ε_m} → ∇ v_n` as `ε_m → 0⁺`, `φ_{i,m} → φ_i` in `C¹(closure Ω)`, and
     `‖g''_{ε_m}‖_{L^∞(ℝ)} max_i ‖φ_{i,m} - φ_i‖_{C(closure Ω)} → 0`
     (`tendsto_eLpNorm_top_gradient_paramApprox_sub_minEnvelope`).
   - **Counterexamples (lines 1351 & 1356)**: fixing `ε ∈ (0, 1 / (2 δ (n - 1)))` for the Moreau
     regularization `g_{ε,M}` does not guarantee `g'_{ε,M}(δ / 2) = 1` or `L^∞(Ω_δ)` gradient
     convergence (`not_w1inf_conv_moreau_for_large_eps`: `d = 1`, `Ω = (-1, 1)`, `n = 3`,
     `δ = 1 / 2`, `ε = 3 / 8 ∈ (0, 1 / (2 δ (n - 1)))`); moreover, even when `(n - 1) ε ≤ δ / 2`,
     fixed-`ε` convergence holds only in the `L^∞(Ω_δ)` gradient norm while `L^∞(Ω_δ)` value
     convergence fails due to the `O(ε)` Moreau smoothing offset (`not_linf_conv_moreau_fixed_eps`).
   - **Repaired Moreau bound `(4.35)` (`eq:errorbound:gM`) & gradient convergence**: for `0 < ε` and
     `(n - 1) ε ≤ δ / 2`, `‖∇ v_n - ∇ v_{n,m,ε}‖_{L^∞(Ω_δ)} ≤ 2 n (n - 1) (L / ε) E₀ + E₁ → 0`
     (`eLpNorm_top_gradient_moreau_paramApprox_sub_le`,
     `tendsto_eLpNorm_top_gradient_moreau_of_eps_le`).
2. **Remark 4.4 (`rem:errorboundsLoc:Uconv`)**:
   - **Counterexample & boundary locus (lines 1364–1376)**: on `B(x, δ / (2 L)) ∩ Ω` with
     `x ∈ Ω_δ`, `I_n(y) ⊆ I_n(x)` holds (`activeIndices_subset_of_mem_ball_inter_closure`), whereas
     `I_n(y) = I_n(x)` fails when `y ∉ Ω_δ` (`not_activeIndices_eq_ball_not_in_marginActiveSet`).
     Moreover, `Ω_δ` can contain isolated points not in `closure (interior Ω_δ)`
     (`zero_mem_marginActiveSet_diff_closure_interior`), blocking a pure `L^∞(Ω_δ)`-to-`C(Ω_δ)`
     deduction via `(4.23)`.
   - **Repaired active-branch gradient continuity & `(4.36)`**: `I_n(y) = I_n(x)` holds for all
     `x, y ∈ Ω_δ` with `dist x y < δ / (2 L)`
     (`activeIndices_eq_of_mem_ball_inter_marginActiveSet`),
     so `G(x) = gradWithin Ω (φ (î_n(x))) x` is continuous on `Ω_δ`
     (`continuousOn_activeMaxGradWithin`), equals `∇ v_n` a.e. in `Ω`
     (`ae_eq_activeMaxGradWithin_gradient`), and satisfies `(4.36)` (with `g'_ε(δ / 2)^{n - 1}`)
     pointwise everywhere on `Ω_δ` (`sup_norm_activeMaxGradWithin_sub_gradient_le`).

## Main declarations

* `Papers.«arxiv-2602.07770».tendsto_eLpNorm_top_gradient_paramApprox_sub_minEnvelope`
* `Papers.«arxiv-2602.07770».not_w1inf_conv_moreau_for_large_eps`
* `Papers.«arxiv-2602.07770».not_linf_conv_moreau_fixed_eps`
* `Papers.«arxiv-2602.07770».eLpNorm_top_gradient_moreau_paramApprox_sub_le`
* `Papers.«arxiv-2602.07770».tendsto_eLpNorm_top_gradient_moreau_of_eps_le`
* `Papers.«arxiv-2602.07770».activeIndices_subset_of_mem_ball_inter_closure`
* `Papers.«arxiv-2602.07770».activeIndices_eq_of_mem_ball_inter_marginActiveSet`
* `Papers.«arxiv-2602.07770».not_activeIndices_eq_ball_not_in_marginActiveSet`
* `Papers.«arxiv-2602.07770».activeMaxGradWithin`
* `Papers.«arxiv-2602.07770».continuousOn_activeMaxGradWithin`
* `Papers.«arxiv-2602.07770».ae_eq_activeMaxGradWithin_gradient`
* `Papers.«arxiv-2602.07770».zero_mem_marginActiveSet_diff_closure_interior`
* `Papers.«arxiv-2602.07770».sup_norm_activeMaxGradWithin_sub_gradient_le`

## Source correspondence

Corresponds to Remarks 4.3 (`rem:errorboundsLoc:GradConvMoreau`, lines 1341–1357) and 4.4
(`rem:errorboundsLoc:Uconv`, lines 1361–1377) of `main.tex`
(`arXiv:2602.07770v2`).

## Formalization notes

* Line 1356 (`rem:errorboundsLoc:GradConvMoreau`) fixes `ε ∈ (0, 1 / (2 δ (n - 1)))` for `g_{ε,M}`
  instead of `(n - 1) ε ≤ δ / 2` (and line 1351 writes `g'_ε(δ) = 1` instead of `g'_ε(δ / 2) = 1`):
  for `d = 1`, `Ω = (-1, 1)`, `n = 3`, `δ = 1 / 2`, and `ε = 3 / 8 ∈ (0, 1 / 2)`,
  `‖∇ v_3 - ∇ v_{3,m,ε}‖_{L^∞(Ω_δ)} ≥ 1 / 24 > 0` for all `m`
  (`not_w1inf_conv_moreau_for_large_eps`). Furthermore, for fixed `ε > 0` satisfying
  `(n - 1) ε ≤ δ / 2`, `v_{n,m,ε}` converges to `v_{n,ε}` in `C(closure Ω)` while `∇ v_{n,m,ε}`
  converges to `∇ v_n` in `L^∞(Ω_δ)`, so literal `W^{1,∞}(Ω_δ)` convergence fails in the
  `L^∞(Ω_δ)` value norm (`not_linf_conv_moreau_fixed_eps` on `φ = (0, 1)` gives error `ε / 2 > 0`).
* Lines 1368–1376 (`rem:errorboundsLoc:Uconv`) claim `I_n(y) = I_n(x)` for all
  `y ∈ B(x, δ / (2 L)) ∩ Ω` (line 1372), use `g'_ε(δ)^{n - 1}` in `(4.36)` (lines 1366–1371),
  and infer `(4.36)` on `Ω_δ` from `L^∞(Ω_δ)` convergence `(4.23)`: for `φ = (0, x)` on `(-1, 1)`,
  `0 ∈ Ω_1` has `I_2(0) = {0, 1}` while `I_2(1 / 4) = {0}`
  (`not_activeIndices_eq_ball_not_in_marginActiveSet`), and
  `0 ∈ Ω_{1/4} \ closure (interior Ω_{1/4})` (`zero_mem_marginActiveSet_diff_closure_interior`);
  a direct pointwise proof from `(4.25)` restores `(4.36)` on all of `Ω_δ` with
  `g'_ε(δ / 2)^{n - 1}` (`sup_norm_activeMaxGradWithin_sub_gradient_le`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Remark 4.3: Local `W^{1,∞}(Ω_δ)` gradient convergence and Moreau threshold -/

section Remark43

private lemma exists_uniform_fderivWithin_bound {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose M hM using fun i : Fin n ↦ show ∃ M : ℝ, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M from by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl).norm
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans (hM x hx)⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty M, ?_, fun i x hx ↦
    (hM i x hx).trans (Finset.le_sup' M (Finset.mem_univ i))⟩
  exact (norm_nonneg _).trans
    ((hM ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem).trans
      (Finset.le_sup' M (Finset.mem_univ ⟨0, hn⟩)))

/-- **Asymptotic local `L^∞(Ω_δ)` gradient convergence (`rem:errorboundsLoc:GradConvMoreau`,
`main.tex` lines 1341–1348, `arXiv:2602.07770v2`)**: if `ε_m → 0⁺`, `φ_{i,m} → φ_i` in
`C¹(closure Ω)`, and `‖g''_{ε_m}‖_{L^∞(ℝ)} max_i ‖φ_{i,m} - φ_i‖_{C(closure Ω)} → 0`, then
`smoothMinEnvelope (g (ε_m)) (φ_m) → minEnvelope φ` uniformly on `closure Ω` and
`‖∇ v_n - ∇ v_{n,m,ε_m}‖_{L^∞(Ω_δ)} → 0` in `ℝ≥0∞` for every `δ > 0`. -/
theorem tendsto_eLpNorm_top_gradient_paramApprox_sub_minEnvelope {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ_seq : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_seq : ∀ m i, ContDiffOn ℝ 1 (φ_seq m i) (closure Ω))
    {g : ℝ → ℝ → ℝ}
    (hg_reg : ∀ ε > 0, IsPositivePartReg ε (g ε))
    (hg_approx : IsPositivePartApprox g)
    (hg_upper : ∀ ε > 0, IsPositivePartUpperBound (g ε))
    (hg_zero : HasLeftZeroGradLimit g)
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0))
    {E₀ E₁ : ℕ → ℝ}
    (hE₀ : ∀ m i, ∀ x ∈ closure Ω, |φ i x - φ_seq m i x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_seq m i) (closure Ω) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    (hhess_E₀_lim : Tendsto (fun m ↦ hessianBound (g (ε_seq m)) * E₀ m) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun m x ↦ smoothMinEnvelope (g (ε_seq m)) (φ_seq m) x)
      (minEnvelope φ) atTop (closure Ω) ∧
    Tendsto (fun m ↦
      eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (g (ε_seq m)) (φ_seq m)) x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ)))
      atTop (𝓝 0) := by
  have hε_nhds : Tendsto ε_seq atTop (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp hε_tendsto
  have hval_unif : TendstoUniformlyOn
      (fun m x ↦ smoothMinEnvelope (g (ε_seq m)) (φ_seq m) x)
      (minEnvelope φ) atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hmul_ε : Tendsto (fun m ↦ ((n : ℝ) - 1) * ε_seq m) atTop (𝓝 0) := by
      simpa using hε_nhds.const_mul ((n : ℝ) - 1)
    have hev1 : ∀ᶠ m in atTop, ((n : ℝ) - 1) * ε_seq m < η / 2 :=
      (tendsto_order.1 hmul_ε).2 (η / 2) (half_pos hη)
    have hev2 : ∀ᶠ m in atTop, E₀ m < η / 2 :=
      (tendsto_order.1 hE₀_lim).2 (η / 2) (half_pos hη)
    filter_upwards [hev1, hev2] with m hm1 hm2 x hx
    rw [Real.dist_eq, abs_sub_comm]
    have hE₀_nn : 0 ≤ E₀ m := (abs_nonneg _).trans (hE₀ m ⟨0, hn⟩ x hx)
    have h1 := abs_smoothMinEnvelope_sub_minEnvelope_le hn (φ_seq m)
      (hg_reg (ε_seq m) (hε_pos m)) x hx
    have h2 := abs_exactMin_sub_le_of_forall
      (a := WithLp.toLp 2 fun i ↦ φ_seq m i x)
      (b := WithLp.toLp 2 fun i ↦ φ i x) hE₀_nn fun i ↦ by
        rw [abs_sub_comm]; exact hE₀ m i x hx
    rw [← minEnvelope_def, ← minEnvelope_def] at h2
    calc |smoothMinEnvelope (g (ε_seq m)) (φ_seq m) x - minEnvelope φ x|
        ≤ |smoothMinEnvelope (g (ε_seq m)) (φ_seq m) x - minEnvelope (φ_seq m) x| +
            |minEnvelope (φ_seq m) x - minEnvelope φ x| := abs_sub_le _ _ _
      _ ≤ ((n : ℝ) - 1) * ε_seq m + E₀ m := add_le_add h1 h2
      _ < η := by linarith
  refine ⟨hval_unif, ?_⟩
  obtain ⟨L, _, hL⟩ := exists_uniform_fderivWithin_bound hΩ hn hφ
  set B : ℕ → ℝ := fun m ↦
    2 * L * (deriv (g (ε_seq m)) 0 + (1 - (deriv (g (ε_seq m)) (δ / 2)) ^ (n - 1))) +
      2 * (n : ℝ) * ((n : ℝ) - 1) * L * (hessianBound (g (ε_seq m)) * E₀ m) + E₁ m
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    obtain ⟨s₀, hs₀, hF0⟩ := hg_zero
    have h0 : Tendsto (fun m ↦ deriv (g (ε_seq m)) 0) atTop (𝓝 0) :=
      (hF0.tendsto_at ⟨by linarith, le_rfl⟩).comp hε_tendsto
    have h1_eps : Tendsto (fun ε ↦ deriv (g ε) (δ / 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Set.indicator_of_mem (Set.mem_Ici.2 (half_pos hδ).le)] using
        (hg_approx.tendstoUniformlyOn_deriv isCompact_singleton
          (fun y hy ↦ by
            simp only [Set.mem_singleton_iff] at hy
            rw [hy]
            exact Set.mem_compl_singleton_iff.2 (half_pos hδ).ne')).tendsto_at
          (Set.mem_singleton (δ / 2))
    have h1 : Tendsto (fun m ↦ deriv (g (ε_seq m)) (δ / 2)) atTop (𝓝 1) :=
      h1_eps.comp hε_tendsto
    have h1_pow : Tendsto (fun m ↦ 1 - (deriv (g (ε_seq m)) (δ / 2)) ^ (n - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow (n - 1))
    have hterm1 : Tendsto
        (fun m ↦ 2 * L * (deriv (g (ε_seq m)) 0 + (1 - (deriv (g (ε_seq m)) (δ / 2)) ^ (n - 1))))
        atTop (𝓝 0) := by
      simpa using (h0.add h1_pow).const_mul (2 * L)
    have hterm2 : Tendsto
        (fun m ↦ 2 * (n : ℝ) * ((n : ℝ) - 1) * L * (hessianBound (g (ε_seq m)) * E₀ m))
        atTop (𝓝 0) := by
      simpa using hhess_E₀_lim.const_mul (2 * (n : ℝ) * ((n : ℝ) - 1) * L)
    simpa [B] using (hterm1.add hterm2).add hE₁_lim
  have hev_cond : ∀ᶠ m in atTop, ((n : ℝ) - 1) * ε_seq m ≤ δ / 2 := by
    have hmul : Tendsto (fun m ↦ ((n : ℝ) - 1) * ε_seq m) atTop (𝓝 0) := by
      simpa using hε_nhds.const_mul ((n : ℝ) - 1)
    exact (tendsto_order.1 hmul).2 (δ / 2) (half_pos hδ) |>.mono fun _ hm ↦ hm.le
  have hofReal_lim : Tendsto (fun m ↦ ENNReal.ofReal (B m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hofReal_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hev_cond] with m hm
  have hle := eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le hΩ hn hφ (hφ_seq m)
    hL (hE₀ m) (hE₁ m) (hg_reg (ε_seq m) (hε_pos m)) (hg_upper (ε_seq m) (hε_pos m))
    (hε_pos m) hm
  convert hle using 2
  dsimp only [B]; ring

/-- **Repaired Moreau bound `(4.35)` (`eq:errorbound:gM`, `main.tex` lines 1350–1355,
`arXiv:2602.07770v2`)**: for `g = moreauPosPart ε` with `0 < ε` and `((n : ℝ) - 1) * ε ≤ δ / 2`,
`deriv g 0 = 0`, `deriv g (δ / 2) = 1`, and `hessianBound g = 1 / ε`, simplifying `(4.23)` to
`2 * n * (n - 1) * (L / ε) * E₀ + E₁`. -/
theorem eLpNorm_top_gradient_moreau_paramApprox_sub_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 2 ≤ n)
    {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_m : ∀ i, ContDiffOn ℝ 1 (φ_m i) (closure Ω))
    {L E₀ E₁ : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hE₀ : ∀ i, ∀ x ∈ closure Ω, |φ i x - φ_m i x| ≤ E₀)
    (hE₁ : ∀ i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ E₁)
    {ε δ : ℝ} (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2) :
    eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ_m) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) ≤
      ENNReal.ofReal (2 * (n : ℝ) * ((n : ℝ) - 1) * (L / ε) * E₀ + E₁) := by
  have hn1 : 1 ≤ n := by omega
  have hle := eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le hΩ hn1 hφ hφ_m hL hE₀ hE₁
    (isPositivePartReg_moreauPosPart hε) (isPositivePartUpperBound_moreauPosPart hε) hε hε_le
  have hd0 : deriv (moreauPosPart ε) 0 = 0 := by simp [deriv_moreauPosPart hε]
  have hε_le_half : ε ≤ δ / 2 := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hd_half : deriv (moreauPosPart ε) (δ / 2) = 1 := by
    simp only [deriv_moreauPosPart hε]
    have hdiv : 1 ≤ (δ / 2) / ε := (one_le_div hε).2 hε_le_half
    rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
  have hhess : hessianBound (moreauPosPart ε) = 1 / ε := hessianBound_moreauPosPart hε
  convert hle using 2
  rw [hd0, hd_half, hhess, one_pow, sub_self, add_zero, mul_zero, zero_add]
  ring

/-- **Repaired fixed-`ε` gradient convergence (`rem:errorboundsLoc:GradConvMoreau`, `main.tex`
lines 1353–1356, `arXiv:2602.07770v2`)**: for any fixed `ε > 0` satisfying
`((n : ℝ) - 1) * ε ≤ δ / 2`,
`‖∇ v_n - ∇ (smoothMinEnvelope (moreauPosPart ε) φ_m)‖_{L^∞(Ω_δ)} → 0`
in `ℝ≥0∞` as `φ_m → φ` in `C¹(closure Ω)` (while `L^∞(Ω_δ)` value convergence fails for fixed
`ε > 0`; see `not_linf_conv_moreau_fixed_eps`). -/
theorem tendsto_eLpNorm_top_gradient_moreau_of_eps_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 2 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ_seq : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_seq : ∀ m i, ContDiffOn ℝ 1 (φ_seq m i) (closure Ω))
    {E₀ E₁ : ℕ → ℝ}
    (hE₀ : ∀ m i, ∀ x ∈ closure Ω, |φ i x - φ_seq m i x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_seq m i) (closure Ω) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2) :
    Tendsto (fun m ↦
      eLpNorm (fun x ↦ ∇ (minEnvelope φ) x -
        ∇ (smoothMinEnvelope (moreauPosPart ε) (φ_seq m)) x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ)))
      atTop (𝓝 0) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨L, _, hL⟩ := exists_uniform_fderivWithin_bound hΩ hn1 hφ
  set B : ℕ → ℝ := fun m ↦ 2 * (n : ℝ) * ((n : ℝ) - 1) * (L / ε) * E₀ m + E₁ m
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (hE₀_lim.const_mul (2 * (n : ℝ) * ((n : ℝ) - 1) * (L / ε))).add hE₁_lim
  have hofReal_lim : Tendsto (fun m ↦ ENNReal.ofReal (B m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hofReal_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  refine Eventually.of_forall fun m ↦ ?_
  exact eLpNorm_top_gradient_moreau_paramApprox_sub_le hΩ hn hφ (hφ_seq m)
    hL (hE₀ m) (hE₁ m) hε hε_le

/-- **Counterexample for `main.tex` line 1356 (`rem:errorboundsLoc:GradConvMoreau`,
`arXiv:2602.07770v2`)**: fixing `ε ∈ (0, 1 / (2 δ (n - 1)))` for `g_{ε,M}` does not guarantee
`L^∞(Ω_δ)` gradient convergence: for `d = 1`, `Ω = (-1, 1)`, `n = 3`, `δ = 1 / 2`,
`ε = 3 / 8 ∈ (0, 1 / 2)`, and `φ_m = φ = (0, 1 / 2, 1 / 2 + x / 2)`,
`‖∇ v_3 - ∇ v_{3,m,ε}‖_{L^∞(Ω_δ)} ≥ 1 / 24 > 0` for all `m`. -/
theorem not_w1inf_conv_moreau_for_large_eps :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo (-1 : ℝ) 1}
    let δ : ℝ := 1 / 2
    let ε : ℝ := 3 / 8
    let φ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 2 : ℝ), fun x ↦ 1 / 2 + x.ofLp 0 / 2]
    0 < ε ∧ ε < 1 / (2 * δ * ((3 : ℝ) - 1)) ∧
      ∃ c > 0, ∀ m : ℕ, c ≤
        (eLpNorm (fun x ↦ ∇ (minEnvelope φ) x -
          ∇ (smoothMinEnvelope (moreauPosPart ε) ((fun _ : ℕ ↦ φ) m)) x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ))).toReal := by
  intro Ω δ ε φ
  refine ⟨by dsimp [ε]; norm_num, by dsimp [ε, δ]; norm_num, 1 / 24, by norm_num, fun _ ↦ ?_⟩
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hφ_c2 : ∀ i : Fin 3, ContDiffOn ℝ 2 (φ i) (closure Ω) := by
    intro i
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact contDiffOn_const
    · exact contDiffOn_const
    · have heq : φ ⟨2, hi⟩ = fun x ↦ (1 / 2 : ℝ) + p0 x * (1 / 2 : ℝ) := by
        ext x; simp [φ, p0]; ring
      rw [heq]
      exact contDiffOn_const.add (p0.contDiff.contDiffOn.mul contDiffOn_const)
    · omega
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo (0 : ℝ) (1 / 16)}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ (1 / 32 : ℝ), by simp [U]; norm_num⟩
  have hU_sub_Ω : U ⊆ Ω := fun x hx ↦ by
    change x.ofLp 0 ∈ Ioo (0 : ℝ) (1 / 16) at hx
    change x.ofLp 0 ∈ Ioo (-1 : ℝ) 1
    constructor <;> linarith [hx.1, hx.2]
  have hv_zero : ∀ x ∈ U, minEnvelope φ x = 0 := fun x hx ↦ by
    change x.ofLp 0 ∈ Ioo (0 : ℝ) (1 / 16) at hx
    refine le_antisymm ((minEnvelope_le φ x 0).trans_eq (by simp [φ])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact le_rfl
    · change 0 ≤ (1 / 2 : ℝ); norm_num
    · change 0 ≤ 1 / 2 + x.ofLp 0 / 2; linarith [hx.1]
    · omega
  have hU_sub_margin : U ⊆ marginActiveSet Ω φ δ := fun x hx ↦ by
    have hxI : x.ofLp 0 ∈ Ioo (0 : ℝ) (1 / 16) := hx
    rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure (hU_sub_Ω hx), fun j hne ↦ ?_⟩
    rw [hv_zero x hx]
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact absurd (hv_zero x hx) hne
    · change 0 ≤ (1 / 2 : ℝ) - δ; dsimp [δ]; norm_num
    · change 0 ≤ (1 / 2 + x.ofLp 0 / 2) - δ; dsimp [δ]; linarith [hxI.1]
    · omega
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hdiff_ge : ∀ x ∈ U, 1 / 24 ≤
      ‖∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x‖ := by
    intro x hx
    have hxI : x.ofLp 0 ∈ Ioo (0 : ℝ) (1 / 16) := hx
    have hgv : ∇ (minEnvelope φ) x = 0 := by
      have heq : minEnvelope φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx) hv_zero
      rw [gradient, heq.fderiv_eq, fderiv_const_apply]; simp
    have hg0 : ∇ (φ 0) x = 0 := by
      have : φ 0 = fun _ ↦ (0 : ℝ) := rfl
      rw [this, gradient, fderiv_const_apply]; simp
    have hg1 : ∇ (φ 1) x = 0 := by
      have : φ 1 = fun _ ↦ (1 / 2 : ℝ) := rfl
      rw [this, gradient, fderiv_const_apply]; simp
    have hg2 : ∇ (φ 2) x = (1 / 2 : ℝ) • e := by
      have hfd : HasFDerivAt (φ 2) ((1 / 2 : ℝ) • innerSL ℝ e) x := by
        have heq : φ 2 = fun y : EuclideanSpace ℝ (Fin 1) ↦
            (1 / 2 : ℝ) + (1 / 2 : ℝ) * ⟪e, y⟫_ℝ := by
          ext y; simp [φ, e, EuclideanSpace.inner_single_left]; ring
        rw [heq]
        exact ((innerSL ℝ e).hasFDerivAt.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
      rw [gradient, hfd.fderiv, map_smul]
      have hdual : innerSL ℝ e = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e :=
        ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual, LinearIsometryEquiv.symm_apply_apply]
    have hsm := gradient_smoothMinEnvelope_eq hΩ
      hφ_c2 (isPositivePartReg_moreauPosPart hε) (hU_sub_Ω hx)
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i : Fin 3 ↦ φ i x
    have ha0 : a.ofLp ⟨0, by norm_num⟩ = 0 := rfl
    have ha1 : a.ofLp ⟨1, by norm_num⟩ = 1 / 2 := rfl
    have ha2 : a.ofLp 2 = 1 / 2 + x.ofLp 0 / 2 := rfl
    have hsm1 : smoothMin (moreauPosPart ε) 1 (prefixVec 1 (by norm_num : 1 ≤ 3) a) = 0 := by
      rw [smoothMin_prefixVec_one, ha0]
    have hsm2 : smoothMin (moreauPosPart ε) 2 (prefixVec 2 (by norm_num : 2 ≤ 3) a) = 3 / 16 := by
      rw [smoothMin_prefixVec_succ _ le_rfl (by norm_num : 2 ≤ 3), hsm1, ha1, sub_zero,
        moreauPosPart_of_le (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num)]
      dsimp [ε]; norm_num
    have hd2_le : deriv (moreauPosPart ε)
        (a.ofLp 2 - smoothMin (moreauPosPart ε) 2 (prefixVec 2 (by norm_num) a)) ≤
        11 / 12 := by
      rw [hsm2, ha2, deriv_moreauPosPart hε]
      have harg : (1 / 2 + x.ofLp 0 / 2 - 3 / 16) / ε ≤ 11 / 12 := by
        dsimp [ε]; linarith [hxI.1, hxI.2]
      exact (min_le_right _ _).trans (max_le (by norm_num) harg)
    have hw2 : 1 / 12 ≤ probWeight (moreauPosPart ε) 3 2 a := by
      rw [probWeight_eq_prod (isPositivePartReg_moreauPosPart hε).contDiff
        (by norm_num : 0 < 3) (2 : Fin 3) a]
      have hemp : Finset.univ.filter (fun k : Fin 3 ↦ (2 : Fin 3).1 < k.1) = ∅ := by
        ext ⟨k, hk⟩; simp; omega
      rw [hemp, Finset.prod_empty, one_mul]
      simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte]
      linarith
    rw [hgv, zero_sub, norm_neg, hsm, Fin.sum_univ_three]
    change ‖probWeight (moreauPosPart ε) 3 0 a • ∇ (φ 0) x +
      probWeight (moreauPosPart ε) 3 1 a • ∇ (φ 1) x +
      probWeight (moreauPosPart ε) 3 2 a • ∇ (φ 2) x‖ ≥ 1 / 24
    rw [hg0, hg1, hg2, smul_zero, smul_zero, zero_add, zero_add, smul_smul, norm_smul, he_norm,
      mul_one, Real.norm_of_nonneg (mul_nonneg
        (probWeight_nonneg (isPositivePartReg_moreauPosPart hε)
        (by norm_num : 1 ≤ 3) 2 a) (by norm_num))]
    nlinarith
  have hS_closed : IsClosed (marginActiveSet Ω φ δ) :=
    isClosed_marginActiveSet (fun j ↦ (hφ_c2 j).continuousOn) δ
  have hmeas_res : volume.restrict (marginActiveSet Ω φ δ) U ≠ 0 := by
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.2 hU_sub_margin]
    exact hU_open.measure_ne_zero volume hU_ne
  have hge : ENNReal.ofReal (1 / 24) ≤
      eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ)) := by
    rw [eLpNorm_exponent_top
      (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x)
      ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
    by_contra hlt; push Not at hlt
    have hae_not : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)), x ∉ U := by
      filter_upwards [ae_le_eLpNormEssSup
        (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x)
        (μ := volume.restrict (marginActiveSet Ω φ δ))] with x hx hxU
      have h1 : ENNReal.ofReal (1 / 24) ≤
          ‖∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hdiff_ge x hxU)
      exact not_le_of_gt hlt (h1.trans hx)
    exact hmeas_res (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.1 hae_not)
  have hlt_top :
      eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) < ⊤ := by
    rw [eLpNorm_exponent_top
      (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x)
      ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
    have hfront : volume.restrict (marginActiveSet Ω φ δ) (frontier Ω) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans
        (le_of_eq (hΩ.convex.addHaar_frontier (μ := volume)))) bot_le
    have hae_Ω : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)), x ∈ Ω := by
      have hae_nf : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)), x ∉ frontier Ω :=
        ae_iff.2 (by simpa using hfront)
      filter_upwards [ae_restrict_mem hS_closed.measurableSet, hae_nf] with x hxS hxnf
      by_contra hx_not
      exact hxnf ⟨hxS.1, by rwa [hΩ.isOpen.interior_eq]⟩
    have hL_bd : ∀ i : Fin 3, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ 1 := by
      intro i x hx
      let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · have h0 : φ ⟨0, hi⟩ = fun _ ↦ (0 : ℝ) := rfl
        rw [h0, fderivWithin_const_apply, norm_zero]; exact zero_le_one
      · have h1 : φ ⟨0 + 1, hi⟩ = fun _ ↦ (1 / 2 : ℝ) := rfl
        rw [h1, fderivWithin_const_apply, norm_zero]; exact zero_le_one
      · have hfd : HasFDerivWithinAt (φ ⟨2, hi⟩) ((1 / 2 : ℝ) • p0) (closure Ω) x := by
          have heq : φ ⟨2, hi⟩ = fun y ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * p0 y := by
            ext y; simp [φ, p0]; ring
          rw [heq]
          exact ((p0.hasFDerivAt.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)).hasFDerivWithinAt
        rw [hfd.fderivWithin (hΩ.uniqueDiffOn_closure x hx), norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa [p0] using PiLp.norm_apply_le w (0 : Fin 1)
        linarith
      · omega
    have hae_bd : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)),
        ‖∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x‖ ≤ 2 := by
      filter_upwards [hae_Ω] with x hxΩ
      have h1 : ‖∇ (minEnvelope φ) x‖ ≤ 1 := by
        have hlip_eq : LipschitzOnWith 1 (minEnvelope φ) (closure Ω) := by
          refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq]
          let ay : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ φ k y
          let az : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ φ k z
          have hofLp : dist ay.ofLp az.ofLp ≤ dist ay az :=
            (dist_pi_le_iff dist_nonneg).2 fun i ↦ by
              rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (ay - az) i
          refine (((lipschitzWith_exactMin_ofLp 3).dist_le_mul ay.ofLp az.ofLp).trans
            (mul_le_mul_of_nonneg_left hofLp (NNReal.coe_nonneg 1))).trans ?_
          rw [NNReal.coe_one, one_mul]
          refine (PiLp.dist_eq_of_L2 ay az).trans_le ?_
          have hsq : ∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
              ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2 ≤ 1 * dist y z ^ 2 := by
            have hsum : ∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
                ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2 ≤
                ∑ _i : Fin 3, ((1 / 2 : ℝ) * ‖y - z‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
                have hli : |φ i y - φ i z| ≤ (1 / 2 : ℝ) * ‖y - z‖ := by
                  rcases i with ⟨_ | _ | _ | i, hi⟩
                  · simp [φ]
                  · simp [φ]
                  · have hd : φ ⟨2, hi⟩ y - φ ⟨2, hi⟩ z = (1 / 2 : ℝ) * (y.ofLp 0 - z.ofLp 0) := by
                      change (1 / 2 + y.ofLp 0 / 2) - (1 / 2 + z.ofLp 0 / 2) = _; ring
                    rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                    have hc : |y.ofLp 0 - z.ofLp 0| ≤ ‖y - z‖ := by
                      simpa using PiLp.norm_apply_le (y - z) (0 : Fin 1)
                    gcongr
                  · omega
                exact pow_le_pow_left₀ (abs_nonneg _) hli 2
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            rw [dist_eq_norm]
            linarith [sq_nonneg ‖y - z‖]
          calc √(∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
                  ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2)
              ≤ √(1 * dist y z ^ 2) := Real.sqrt_le_sqrt hsq
            _ = dist y z := by rw [one_mul, Real.sqrt_sq dist_nonneg]
        simpa using norm_gradient_le_of_lipschitzOnWith hΩ.isOpen
          (hlip_eq.mono subset_closure) x hxΩ
      have h2 := norm_gradient_smoothMinEnvelope_le hΩ (by norm_num : 1 ≤ 3) hφ_c2 hL_bd
        (isPositivePartReg_moreauPosPart hε) hxΩ
      exact (norm_sub_le _ _).trans (by linarith)
    exact (eLpNormEssSup_le_of_ae_bound hae_bd).trans_lt ENNReal.ofReal_lt_top
  have hreal_ge := ENNReal.toReal_mono hlt_top.ne hge
  rw [ENNReal.toReal_ofReal (by norm_num)] at hreal_ge
  exact hreal_ge

/-- **Counterexample for fixed-`ε` value convergence (`rem:errorboundsLoc:GradConvMoreau`,
`main.tex` line 1356, `arXiv:2602.07770v2`)**: even when `((n : ℝ) - 1) * ε ≤ δ / 2`, the
`L^∞(Ω_δ)` (and hence `W^{1,∞}(Ω_δ)`) value norm `‖v_{n,m,ε} - v_n‖_{L^∞(Ω_δ)}` need not converge
to `0` as `m → ∞`. For `d = 1`, `Ω = (-1, 1)`, `n = 2`, `δ = 1`, `φ = (0, 1)`, `φ_m = φ`, and any
`ε ∈ (0, 1 / 2]`, `‖v_{2,m,ε} - v_2‖_{L^∞(Ω_1)} = ε / 2 > 0` for all `m`. -/
theorem not_linf_conv_moreau_fixed_eps {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo (-1 : ℝ) 1}
    let δ : ℝ := 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)]
    IsPaperDomain Ω ∧ (∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) ∧
      ((2 : ℝ) - 1) * ε ≤ δ / 2 ∧
      (∀ x, smoothMinEnvelope (moreauPosPart ε) φ x - minEnvelope φ x = ε / 2) ∧
      (∀ m : ℕ, eLpNorm (fun x ↦
        smoothMinEnvelope (moreauPosPart ε) ((fun _ : ℕ ↦ φ) m) x - minEnvelope φ x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ)) = ENNReal.ofReal (ε / 2)) ∧
      ¬ Tendsto (fun m : ℕ ↦
        eLpNorm (fun x ↦
          smoothMinEnvelope (moreauPosPart ε) ((fun _ : ℕ ↦ φ) m) x - minEnvelope φ x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ))) atTop (𝓝 0) := by
  intro Ω δ φ
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hφ_c2 : ∀ i : Fin 2, ContDiffOn ℝ 2 (φ i) (closure Ω) := fun i ↦ by
    fin_cases i <;> exact contDiffOn_const
  have hv_zero : ∀ x, minEnvelope φ x = 0 := fun x ↦ by
    rw [minEnvelope_eq_inf' (by norm_num : 1 ≤ 2)]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> simp [φ]
  have hsm_val : ∀ x, smoothMinEnvelope (moreauPosPart ε) φ x = ε / 2 := fun x ↦ by
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k ↦ φ k x
    change smoothMin (moreauPosPart ε) 2 a = ε / 2
    have heq : prefixVec 2 (by norm_num : 2 ≤ 2) a = a := by
      exact prefixVec_self a
    rw [← heq, smoothMin_prefixVec_succ (moreauPosPart ε) (by norm_num : 1 ≤ 1)
        (by norm_num : 2 ≤ 2),
      smoothMin_prefixVec_one]
    change (1 : ℝ) - moreauPosPart ε (1 - 0) = ε / 2
    rw [sub_zero, moreauPosPart_of_le hε.le (by linarith : ε ≤ 1)]
    ring
  have hdiff_eq : ∀ x, smoothMinEnvelope (moreauPosPart ε) φ x - minEnvelope φ x = ε / 2 :=
    fun x ↦ by rw [hsm_val x, hv_zero x, sub_zero]
  have hΩ_sub : Ω ⊆ marginActiveSet Ω φ δ := fun x hx ↦ by
    rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure hx, fun j hne ↦ ?_⟩
    rw [hv_zero x] at hne ⊢
    fin_cases j
    · simp [φ] at hne
    · simp [φ, δ]
  have hμ_ne : volume.restrict (marginActiveSet Ω φ δ) ≠ 0 := by
    intro h0
    have hΩ0 : volume Ω = 0 := le_antisymm (by
      calc volume Ω ≤ volume (marginActiveSet Ω φ δ) := measure_mono hΩ_sub
        _ = volume.restrict (marginActiveSet Ω φ δ) Set.univ :=
            (Measure.restrict_apply_univ _).symm
        _ = 0 := by simp [h0]) bot_le
    exact (hΩ.isOpen.measure_ne_zero volume hΩ.nonempty) hΩ0
  have heLp_eq : ∀ m : ℕ, eLpNorm (fun x ↦
      smoothMinEnvelope (moreauPosPart ε) ((fun _ : ℕ ↦ φ) m) x - minEnvelope φ x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) = ENNReal.ofReal (ε / 2) := fun _ ↦ by
    have hfun : (fun x ↦ smoothMinEnvelope (moreauPosPart ε) φ x - minEnvelope φ x) =
        fun _ ↦ ε / 2 := funext hdiff_eq
    change eLpNorm (fun x ↦ smoothMinEnvelope (moreauPosPart ε) φ x - minEnvelope φ x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) = ENNReal.ofReal (ε / 2)
    rw [hfun, eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const (ε / 2) hμ_ne, ← ofReal_norm,
      Real.norm_of_nonneg (half_pos hε).le]
  refine ⟨hΩ, hφ_c2, by linarith, hdiff_eq, heLp_eq, fun htend ↦ ?_⟩
  have heq : (fun m : ℕ ↦ eLpNorm (fun x ↦
      smoothMinEnvelope (moreauPosPart ε) ((fun _ : ℕ ↦ φ) m) x - minEnvelope φ x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ))) = fun _ ↦ ENNReal.ofReal (ε / 2) :=
    funext heLp_eq
  rw [heq, tendsto_const_nhds_iff] at htend
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  exact hpos.ne' htend

end Remark43

/-! ### Remark 4.4: Local active-set constancy, continuity of `G`, and `(4.36)` -/

section Remark44

/-- **Local active-set inclusion (`rem:errorboundsLoc:Uconv`, `main.tex` lines 1372–1376,
`arXiv:2602.07770v2`)**: if `0 < L`, each `φ_i` is `L`-Lipschitz on `closure Ω`,
`x ∈ marginActiveSet Ω φ δ`, and `y ∈ closure Ω` satisfies `dist x y < δ / (2 * L)`, then
`I_n(y) ⊆ I_n(x)`. -/
theorem activeIndices_subset_of_mem_ball_inter_closure {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hn : 0 < n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ} (hL : 0 < L)
    (hLip : ∀ i, ∀ u ∈ closure Ω, ∀ v ∈ closure Ω, |φ i u - φ i v| ≤ L * dist u v)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ marginActiveSet Ω φ δ) (hy : y ∈ closure Ω)
    (hdist : dist x y < δ / (2 * L)) :
    activeIndices (WithLp.toLp 2 fun k ↦ φ k y) ⊆
      activeIndices (WithLp.toLp 2 fun k ↦ φ k x) := by
  intro i hi
  by_contra hi_not
  rw [mem_marginActiveSet_iff] at hx
  obtain ⟨hx_cl, hgap⟩ := hx
  have hi_gap : minEnvelope φ x + δ ≤ φ i x := by
    have hne : minEnvelope φ x ≠ φ i x := by
      simpa [mem_activeIndices_iff, ← minEnvelope_def] using hi_not
    linarith [hgap i hne]
  obtain ⟨i₀, hi₀_mem⟩ := activeIndices_nonempty hn (WithLp.toLp 2 fun k ↦ φ k x)
  rw [mem_activeIndices_iff, ← minEnvelope_def] at hi hi₀_mem
  change minEnvelope φ y = φ i y at hi
  change minEnvelope φ x = φ i₀ x at hi₀_mem
  have hd_i : |φ i x - φ i y| < δ / 2 := by
    calc |φ i x - φ i y| ≤ L * dist x y := hLip i x hx_cl y hy
      _ < L * (δ / (2 * L)) := mul_lt_mul_of_pos_left hdist hL
      _ = δ / 2 := by field_simp [hL.ne']
  have hd_i₀ : |φ i₀ x - φ i₀ y| < δ / 2 := by
    calc |φ i₀ x - φ i₀ y| ≤ L * dist x y := hLip i₀ x hx_cl y hy
      _ < L * (δ / (2 * L)) := mul_lt_mul_of_pos_left hdist hL
      _ = δ / 2 := by field_simp [hL.ne']
  have hφi_lt : φ i₀ y < φ i y := by
    linarith [(abs_lt.1 hd_i).2, (abs_lt.1 hd_i₀).1, hi₀_mem, hi_gap, hi]
  have hv_le : minEnvelope φ y ≤ φ i₀ y := minEnvelope_le φ y i₀
  linarith

/-- **Symmetric local constancy on `Ω_δ` (`rem:errorboundsLoc:Uconv`, `main.tex` line 1372,
`arXiv:2602.07770v2`)**: when both `x, y ∈ marginActiveSet Ω φ δ` satisfy `dist x y < δ / (2 * L)`,
`I_n(y) = I_n(x)` (and hence `maxActiveIndex` is locally constant on
`marginActiveSet Ω φ δ`). -/
theorem activeIndices_eq_of_mem_ball_inter_marginActiveSet {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hn : 0 < n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ} (hL : 0 < L)
    (hLip : ∀ i, ∀ u ∈ closure Ω, ∀ v ∈ closure Ω, |φ i u - φ i v| ≤ L * dist u v)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ marginActiveSet Ω φ δ) (hy : y ∈ marginActiveSet Ω φ δ)
    (hdist : dist x y < δ / (2 * L)) :
    activeIndices (WithLp.toLp 2 fun k ↦ φ k y) =
      activeIndices (WithLp.toLp 2 fun k ↦ φ k x) :=
  Finset.coe_inj.1 (Subset.antisymm
    (activeIndices_subset_of_mem_ball_inter_closure hn hL hLip hx hy.1 hdist)
    (activeIndices_subset_of_mem_ball_inter_closure hn hL hLip hy hx.1 (by rwa [dist_comm])))

/-- **Counterexample for `main.tex` line 1372 (`rem:errorboundsLoc:Uconv`,
`arXiv:2602.07770v2`)**: `I_n(y) = I_n(x)` does not hold for all `y ∈ B(x, δ / (2 L)) ∩ Ω` when
`y ∉ Ω_δ`: for `d = 1`, `Ω = (-1, 1)`, `n = 2`, `δ = 1`, `L = 1`, and `φ = (0, x)`, `0 ∈ Ω_1`
has `I_2(0) = {0, 1}`, whereas `y = 1 / 4 ∈ B(0, 1 / 2) ∩ Ω` has `I_2(1 / 4) = {0}`. -/
theorem not_activeIndices_eq_ball_not_in_marginActiveSet :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ ↦ (0 : ℝ), fun x ↦ x.ofLp 0]
    let δ : ℝ := 1
    let L : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)
    x₀ ∈ marginActiveSet Ω φ δ ∧
      y₀ ∈ ball x₀ (δ / (2 * L)) ∩ Ω ∧
      activeIndices (WithLp.toLp 2 fun k ↦ φ k y₀) ≠
        activeIndices (WithLp.toLp 2 fun k ↦ φ k x₀) := by
  intro Ω φ δ L x₀ y₀
  have hv_x₀ : minEnvelope φ x₀ = 0 := by
    refine le_antisymm ((minEnvelope_le φ x₀ 0).trans_eq (by simp [φ])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · exact le_rfl
    · simp [φ, x₀]
    · omega
  have hv_y₀ : minEnvelope φ y₀ = 0 := by
    refine le_antisymm ((minEnvelope_le φ y₀ 0).trans_eq (by simp [φ])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · exact le_rfl
    · change 0 ≤ (1 / 4 : ℝ); norm_num
    · omega
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure (by simp [Ω, x₀]), fun j hne ↦ ?_⟩
    rw [hv_x₀] at hne ⊢
    rcases j with ⟨_ | _ | j, hj⟩
    · simp [φ] at hne
    · simp [φ, x₀] at hne
    · omega
  · refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
      simp [x₀, y₀, δ, L]
      norm_num
    · change y₀.ofLp 0 ∈ Ioo (-1 : ℝ) 1
      simp [y₀]; constructor <;> norm_num
  · intro heq
    have h1_x₀ : (1 : Fin 2) ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ k x₀) := by
      rw [mem_activeIndices_iff, ← minEnvelope_def, hv_x₀]; simp [φ, x₀]
    have h1_y₀ : (1 : Fin 2) ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ k y₀) := heq ▸ h1_x₀
    rw [mem_activeIndices_iff, ← minEnvelope_def, hv_y₀, PiLp.toLp_apply] at h1_y₀
    change (0 : ℝ) = 1 / 4 at h1_y₀
    norm_num at h1_y₀

/-- Active-branch gradient field `G(x) = gradWithin Ω (φ (î_n(x))) x`
(`rem:errorboundsLoc:Uconv`, `main.tex` line 1363, `arXiv:2602.07770v2`). -/
def activeMaxGradWithin {d n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradWithin Ω (φ (maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x))) x

/-- Definitional unfolding of `activeMaxGradWithin`. -/
theorem activeMaxGradWithin_def {d n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    activeMaxGradWithin hn Ω φ x =
      gradWithin Ω (φ (maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x))) x := rfl

/-- **Continuity of `G` on `Ω_δ` (`rem:errorboundsLoc:Uconv`, `main.tex` lines 1364 & 1372,
`arXiv:2602.07770v2`)**: if `0 < δ`, `0 < L`, each `φ_i` is `C¹(closure Ω)` and `L`-Lipschitz on
`closure Ω`, then `activeMaxGradWithin` is continuous on `marginActiveSet Ω φ δ`. -/
theorem continuousOn_activeMaxGradWithin {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 0 < n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hLip : ∀ i, ∀ u ∈ closure Ω, ∀ v ∈ closure Ω, |φ i u - φ i v| ≤ L * dist u v) :
    ContinuousOn (activeMaxGradWithin hn Ω φ) (marginActiveSet Ω φ δ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hr : 0 < δ / (2 * L) := by positivity
  let i₀ := maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x.1)
  have hcont_i₀ : ContinuousAt
      (fun y : ↥(marginActiveSet Ω φ δ) ↦ gradWithin Ω (φ i₀) y.1) x :=
    (((continuousOn_gradWithin hΩ (hφ i₀)).continuousWithinAt x.2.1).comp
      continuous_subtype_val.continuousWithinAt (fun y _ ↦ y.2.1)).continuousAt Filter.univ_mem
  refine hcont_i₀.congr ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hI_eq : activeIndices (WithLp.toLp 2 fun k ↦ φ k y.1) =
      activeIndices (WithLp.toLp 2 fun k ↦ φ k x.1) :=
    activeIndices_eq_of_mem_ball_inter_marginActiveSet hn hL hLip x.2 y.2
      (by simpa [Subtype.dist_eq, dist_comm] using hy)
  have hidx_eq : maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k y.1) = i₀ := by
    dsimp only [i₀]; simp only [maxActiveIndex_def, hI_eq]
  simp [activeMaxGradWithin, hidx_eq]

/-- **Almost-everywhere equality of `G` and `∇ v_n` in `Ω` (`rem:errorboundsLoc:Uconv`,
`main.tex` lines 1363–1364, `arXiv:2602.07770v2`)**: at every point `x ∈ Ω` where
`minEnvelope φ` is differentiable, `activeMaxGradWithin hn Ω φ x = ∇ (minEnvelope φ) x`. -/
theorem ae_eq_activeMaxGradWithin_gradient {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), activeMaxGradWithin (by omega) Ω φ x = ∇ (minEnvelope φ) x := by
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := exists_uniform_fderivWithin_bound hΩ hn hφ
  have hcomp_lip : ∀ i : Fin n, LipschitzOnWith L₀.toNNReal (φ i) (closure Ω) := fun i ↦ by
    refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le ((hφ i).differentiableOn one_ne_zero)
      (fun x hx ↦ ?_) hΩ.convex_closure
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL₀_nn]
    exact hL₀ i x hx
  have hv_lip :
      LipschitzOnWith ((Real.sqrt n).toNNReal * L₀.toNNReal) (minEnvelope φ) (closure Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [minEnvelope_def, minEnvelope_def]
    let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
    let ay : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k y
    have hofLp : dist ax.ofLp ay.ofLp ≤ dist ax ay :=
      (dist_pi_le_iff dist_nonneg).2 fun i ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (ax - ay) i
    refine (((lipschitzWith_exactMin_ofLp n).dist_le_mul ax.ofLp ay.ofLp).trans
      (mul_le_mul_of_nonneg_left hofLp (NNReal.coe_nonneg 1))).trans ?_
    rw [NNReal.coe_one, one_mul]
    refine (PiLp.dist_eq_of_L2 ax ay).trans_le ?_
    have hsq : ∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
        ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2 ≤
        (n : ℝ) * (L₀ * dist x y) ^ 2 := by
      have hsum : ∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
          ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2 ≤
          ∑ _i : Fin n, (L₀ * dist x y) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hli := (hcomp_lip i).dist_le_mul x hx y hy
          rw [Real.coe_toNNReal _ hL₀_nn] at hli
          exact pow_le_pow_left₀ dist_nonneg hli 2
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    calc √(∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
            ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2)
        ≤ √((n : ℝ) * (L₀ * dist x y) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt n * (L₀ * dist x y) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (mul_nonneg hL₀_nn dist_nonneg)]
      _ = ↑((Real.sqrt n).toNNReal * L₀.toNNReal) * dist x y := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
            Real.coe_toNNReal _ hL₀_nn, mul_assoc]
  obtain ⟨g, hg_lip, hg_eq⟩ := hv_lip.extend_real
  have hae_diff : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ g x :=
    ae_iff.2 (le_antisymm ((Measure.restrict_apply_le _ _).trans
      (le_of_eq (ae_iff.1 (hg_lip.ae_differentiableAt (μ := volume))))) bot_le)
  filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hae_diff] with x hxΩ hxg
  have hev_eq : g =ᶠ[𝓝 x] minEnvelope φ :=
    Filter.eventually_of_mem (mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure)
      fun _ hy ↦ (hg_eq hy).symm
  have hv_diff : DifferentiableAt ℝ (minEnvelope φ) x := hxg.congr_of_eventuallyEq hev_eq.symm
  let i₀ := maxActiveIndex (by omega) (WithLp.toLp 2 fun k ↦ φ k x)
  have hi₀_mem : i₀ ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ k x) :=
    maxActiveIndex_mem (by omega) _
  rw [mem_activeIndices_iff, ← minEnvelope_def] at hi₀_mem
  have hφ_diff : DifferentiableAt ℝ (φ i₀) x :=
    ((hφ i₀).differentiableOn one_ne_zero x (subset_closure hxΩ)).differentiableAt
      (mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure)
  have hmin : IsLocalMin (fun y ↦ φ i₀ y - minEnvelope φ y) x :=
    Filter.Eventually.of_forall fun y ↦ by
      simp only [hi₀_mem, sub_self]
      exact sub_nonneg.2 (minEnvelope_le φ y i₀)
  have h0 : fderiv ℝ (fun y ↦ φ i₀ y - minEnvelope φ y) x = 0 := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub hφ_diff hv_diff, sub_eq_zero] at h0
  rw [activeMaxGradWithin, gradWithin_eq_gradient hΩ.isOpen _ hxΩ, gradient, gradient, h0]

/-- **Boundary-locus witness (`rem:errorboundsLoc:Uconv`, `main.tex` lines 1363–1371,
`arXiv:2602.07770v2`)**: for `Ω = (-1, 1)` and `φ = (0, x)`, the tie point `0` belongs to
`marginActiveSet Ω φ (1 / 4)` as an isolated point, hence does not belong to
`closure (interior (marginActiveSet Ω φ (1 / 4)))`. -/
theorem zero_mem_marginActiveSet_diff_closure_interior :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ ↦ (0 : ℝ), fun x ↦ x.ofLp 0]
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    x₀ ∈ marginActiveSet Ω φ (1 / 4) ∧
      x₀ ∉ closure (interior (marginActiveSet Ω φ (1 / 4))) := by
  intro Ω φ x₀
  have hv_x₀ : minEnvelope φ x₀ = 0 := by
    refine le_antisymm ((minEnvelope_le φ x₀ 0).trans_eq (by simp [φ])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · exact le_rfl
    · simp [φ, x₀]
    · omega
  refine ⟨?_, ?_⟩
  · rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure (by simp [Ω, x₀]), fun j hne ↦ ?_⟩
    rw [hv_x₀] at hne ⊢
    rcases j with ⟨_ | _ | j, hj⟩
    · simp [φ] at hne
    · simp [φ, x₀] at hne
    · omega
  · rw [Metric.mem_closure_iff]
    push Not
    refine ⟨1 / 8, by norm_num, fun y hy ↦ by_contra fun hnot ↦ ?_⟩
    have hdist : dist x₀ y < 1 / 8 := lt_of_not_ge hnot
    have hy_sub := interior_subset hy
    rw [mem_marginActiveSet_iff] at hy_sub
    have hy_abs : |y.ofLp 0| < 1 / 8 := by
      simpa [x₀, dist_eq_norm] using (PiLp.norm_apply_le (x₀ - y) (0 : Fin 1)).trans_lt hdist
    have hy_eq0 : y.ofLp 0 = 0 := by
      by_contra hne0
      rcases lt_trichotomy (y.ofLp 0) 0 with hneg | heq0 | hpos
      · have hv_y : minEnvelope φ y = y.ofLp 0 := by
          refine le_antisymm ((minEnvelope_le φ y 1).trans_eq (by simp [φ])) ?_
          refine le_minEnvelope (by norm_num) fun i ↦ ?_
          rcases i with ⟨_ | _ | i, hi⟩
          · simp [φ]; linarith
          · simp [φ]
          · omega
        have hne_j : minEnvelope φ y ≠ φ 0 y := by simp [hv_y, φ]; linarith
        have hgap := hy_sub.2 0 hne_j
        simp [hv_y, φ] at hgap
        linarith [(abs_lt.1 hy_abs).1]
      · exact hne0 heq0
      · have hv_y : minEnvelope φ y = 0 := by
          refine le_antisymm ((minEnvelope_le φ y 0).trans_eq (by simp [φ])) ?_
          refine le_minEnvelope (by norm_num) fun i ↦ ?_
          rcases i with ⟨_ | _ | i, hi⟩
          · simp [φ]
          · simp [φ]; linarith
          · omega
        have hne_j : minEnvelope φ y ≠ φ 1 y := by simp [hv_y, φ]; linarith
        have hgap := hy_sub.2 1 hne_j
        simp [hv_y, φ] at hgap
        linarith [(abs_lt.1 hy_abs).2]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ min (r / 2) (1 / 16)
    have hz_ball : z ∈ ball y r := by
      rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hz0 : z.ofLp 0 = min (r / 2) (1 / 16) := rfl
      simp only [PiLp.sub_apply, hz0, hy_eq0, sub_zero, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq (lt_min (half_pos hr) (by norm_num)).le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hz_mem := interior_subset (hball hz_ball)
    rw [mem_marginActiveSet_iff] at hz_mem
    have hz0_pos : 0 < z.ofLp 0 := lt_min (half_pos hr) (by norm_num)
    have hz0_lt : z.ofLp 0 < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hv_z : minEnvelope φ z = 0 := by
      refine le_antisymm ((minEnvelope_le φ z 0).trans_eq (by simp [φ])) ?_
      refine le_minEnvelope (by norm_num) fun i ↦ ?_
      rcases i with ⟨_ | _ | i, hi⟩
      · simp [φ]
      · simp [φ]; linarith
      · omega
    have hgap_z := hz_mem.2 1 (by simp [hv_z, φ]; linarith)
    simp [hv_z, φ] at hgap_z
    linarith

/-- Within-closure gradient formula for `smoothMinEnvelope` at any `x ∈ closure Ω`. -/
theorem gradWithin_smoothMinEnvelope_eq {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    gradWithin Ω (smoothMinEnvelope g φ) x =
      ∑ i : Fin n, probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) • gradWithin Ω (φ i) x := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ φ k z
  have hΦ_eq : Φ = ∑ k : Fin n, fun z ↦ φ k z • EuclideanSpace.single k (1 : ℝ) := by
    ext z i; simp [Φ, Finset.sum_apply, Pi.single_apply]
  have hφ_diff : ∀ i : Fin n, DifferentiableWithinAt ℝ (φ i) (closure Ω) x := fun i ↦
    (hφ i).differentiableOn one_ne_zero x hx
  have hΦ_deriv : HasFDerivWithinAt Φ
      (∑ k : Fin n, (fderivWithin ℝ (φ k) (closure Ω) x).smulRight
        (EuclideanSpace.single k (1 : ℝ))) (closure Ω) x := by
    rw [hΦ_eq]; exact HasFDerivWithinAt.sum fun k _ ↦ (hφ_diff k).hasFDerivWithinAt.smul_const _
  have hcomp : HasFDerivWithinAt (smoothMinEnvelope g φ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (smoothMin g n) (Φ x))).comp
        (∑ k : Fin n, (fderivWithin ℝ (φ k) (closure Ω) x).smulRight
          (EuclideanSpace.single k (1 : ℝ)))) (closure Ω) x :=
    (differentiable_smoothMin hg.contDiff n (Φ x)).hasGradientAt.hasFDerivAt.hasFDerivWithinAt.comp
      x hΦ_deriv (fun _ _ ↦ Set.mem_univ _)
  rw [gradWithin_def, hcomp.fderivWithin (hΩ.uniqueDiffOn_closure x hx)]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, map_smul, gradWithin_def,
    LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_eq_mul]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, gradient_smoothMin_ofLp]
  ring

/-- **Repaired `(4.36)` (`rem:errorboundsLoc:Uconv`, `main.tex` lines 1366–1371,
`arXiv:2602.07770v2`)**: at every point `x ∈ marginActiveSet Ω φ δ` (including
boundary/isolated points outside `closure (interior Ω_δ)`), the active-branch gradient
`G(x) = gradWithin Ω (φ (î_n(x))) x` satisfies `(4.36)` with `deriv g (δ / 2) ^ (n - 1)`. -/
theorem sup_norm_activeMaxGradWithin_sub_gradient_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_m : ∀ i, ContDiffOn ℝ 1 (φ_m i) (closure Ω))
    {L E₀ E₁ : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hE₀ : ∀ i, ∀ x ∈ closure Ω, |φ i x - φ_m i x| ≤ E₀)
    (hE₁ : ∀ i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ E₁)
    {ε δ : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) (hupper : IsPositivePartUpperBound g)
    (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ marginActiveSet Ω φ δ) :
    ‖activeMaxGradWithin (by omega) Ω φ x -
        gradWithin Ω (smoothMinEnvelope g φ_m) x‖ ≤
      2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) +
        2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁ := by
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem)
  have hE₀_nn : 0 ≤ E₀ := (abs_nonneg _).trans (hE₀ ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem)
  have hM_nn : 0 ≤ 2 * ((n : ℝ) - 1) * hessianBound g :=
    mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast hn)))
      (hessianBound_nonneg g)
  set ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  set ay : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ_m k x
  set iHat : Fin n := maxActiveIndex hnpos ax
  set wx : Fin n → ℝ := fun i ↦ probWeight g n i ax
  set wy : Fin n → ℝ := fun i ↦ probWeight g n i ay
  have hpart1 : ‖activeMaxGradWithin hnpos Ω φ x - gradWithin Ω (smoothMinEnvelope g φ) x‖ ≤
      2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) := by
    change ‖gradWithin Ω (φ iHat) x - gradWithin Ω (smoothMinEnvelope g φ) x‖ ≤ _
    rw [gradWithin_smoothMinEnvelope_eq hΩ hφ hg hx.1]
    have hsum_w := sum_probWeight_eq_one hg hn ax
    have hsplit : gradWithin Ω (φ iHat) x - ∑ j : Fin n, wx j • gradWithin Ω (φ j) x =
        (1 - wx iHat) • gradWithin Ω (φ iHat) x -
          ∑ j ∈ Finset.univ.erase iHat, wx j • gradWithin Ω (φ j) x := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wx j • gradWithin Ω (φ j) x)
        (Finset.mem_univ iHat), sub_smul, one_smul]
      abel
    have hgrad_bd : ∀ j : Fin n, ‖gradWithin Ω (φ j) x‖ ≤ L := fun j ↦ by
      rw [norm_gradWithin]
      exact hL j x hx.1
    have h1 : ‖(1 - wx iHat) • gradWithin Ω (φ iHat) x‖ ≤ (1 - wx iHat) * L := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (probWeight_le_one hg hn iHat ax))]
      exact mul_le_mul_of_nonneg_left (hgrad_bd iHat)
        (sub_nonneg.2 (probWeight_le_one hg hn iHat ax))
    have h2 : ‖∑ j ∈ Finset.univ.erase iHat, wx j • gradWithin Ω (φ j) x‖ ≤
        (1 - wx iHat) * L := by
      calc ‖∑ j ∈ Finset.univ.erase iHat, wx j • gradWithin Ω (φ j) x‖
          ≤ ∑ j ∈ Finset.univ.erase iHat, ‖wx j • gradWithin Ω (φ j) x‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase iHat, wx j * L :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn j ax)]
              exact mul_le_mul_of_nonneg_left (hgrad_bd j) (probWeight_nonneg hg hn j ax)
        _ = (∑ j ∈ Finset.univ.erase iHat, wx j) * L := (Finset.sum_mul _ _ _).symm
        _ = (1 - wx iHat) * L := by
            rw [← Finset.add_sum_erase Finset.univ wx (Finset.mem_univ iHat)] at hsum_w
            congr 1; linarith
    have hw_abs := abs_one_sub_probWeight_maxActiveIndex_le hn hg hupper hε hε_le hx
    dsimp only at hw_abs
    rw [abs_of_nonneg (sub_nonneg.2 (probWeight_le_one hg hn iHat ax))] at hw_abs
    rw [hsplit]
    calc ‖(1 - wx iHat) • gradWithin Ω (φ iHat) x -
            ∑ j ∈ Finset.univ.erase iHat, wx j • gradWithin Ω (φ j) x‖
        ≤ ‖(1 - wx iHat) • gradWithin Ω (φ iHat) x‖ +
            ‖∑ j ∈ Finset.univ.erase iHat, wx j • gradWithin Ω (φ j) x‖ := norm_sub_le _ _
      _ ≤ (1 - wx iHat) * L + (1 - wx iHat) * L := add_le_add h1 h2
      _ = 2 * L * (1 - wx iHat) := by ring
      _ ≤ 2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left hw_abs (by positivity)
  have hpart2 : ‖gradWithin Ω (smoothMinEnvelope g φ) x -
      gradWithin Ω (smoothMinEnvelope g φ_m) x‖ ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁ := by
    rw [gradWithin_smoothMinEnvelope_eq hΩ hφ hg hx.1,
      gradWithin_smoothMinEnvelope_eq hΩ hφ_m hg hx.1]
    have hsplit : (∑ i : Fin n, wx i • gradWithin Ω (φ i) x) -
        (∑ i : Fin n, wy i • gradWithin Ω (φ_m i) x) =
        (∑ i : Fin n, (wx i - wy i) • gradWithin Ω (φ i) x) +
          ∑ i : Fin n, wy i • (gradWithin Ω (φ i) x - gradWithin Ω (φ_m i) x) := by
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]; abel
    have hΦ_diff : ‖ax - ay‖ ^ 2 ≤ (n : ℝ) * E₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin n, ‖(ax - ay).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, E₀ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [ax, ay, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hE₀ i x hx.1) 2
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
    have hsum_w : (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
        (n : ℝ) * ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |wx i - wy i|)
      have hnorm_sq : ∑ i : Fin n, |wx i - wy i| ^ 2 =
          ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gradient_smoothMin_ofLp, wx, wy]
      simp only [one_mul, one_pow] at hcs
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hnorm_sq] at hcs
      exact hcs
    have hgrad_sm_lip := (lipschitzWith_gradient_smoothMin hg hn).dist_le_mul ax ay
    rw [Real.coe_toNNReal _ hM_nn, dist_eq_norm, dist_eq_norm] at hgrad_sm_lip
    have hterm1_sq : (L * ∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
        (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀) ^ 2 := by
      set M := 2 * ((n : ℝ) - 1) * hessianBound g
      have h1 := hsum_w.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hgrad_sm_lip 2) (Nat.cast_nonneg n))
      have h2 : L ^ 2 * (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
          L ^ 2 * ((n : ℝ) * (M * ‖ax - ay‖) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h3 : L ^ 2 * (n : ℝ) * M ^ 2 * ‖ax - ay‖ ^ 2 ≤
          L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * E₀ ^ 2) := by gcongr
      have heq : (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀) ^ 2 =
          L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * E₀ ^ 2) := by simp only [M]; ring
      rw [mul_pow]; linarith
    have hterm1 : ‖∑ i : Fin n, (wx i - wy i) • gradWithin Ω (φ i) x‖ ≤
        2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ := by
      have hle1 : ‖∑ i : Fin n, (wx i - wy i) • gradWithin Ω (φ i) x‖ ≤
          L * ∑ i : Fin n, |wx i - wy i| := by
        have h1 : ‖∑ i : Fin n, (wx i - wy i) • gradWithin Ω (φ i) x‖ ≤
            ∑ i : Fin n, |wx i - wy i| * ‖gradWithin Ω (φ i) x‖ :=
          (norm_sum_le (Finset.univ : Finset (Fin n))
            fun i ↦ (wx i - wy i) • gradWithin Ω (φ i) x).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
        have h2 : ∑ i : Fin n, |wx i - wy i| * ‖gradWithin Ω (φ i) x‖ ≤
            ∑ i : Fin n, |wx i - wy i| * L :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by rw [norm_gradWithin]; exact hL i x hx.1) (abs_nonneg _)
        rw [← Finset.sum_mul, mul_comm] at h2; exact h1.trans h2
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
      have hbd_nn : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ := by
        have := hessianBound_nonneg g; positivity
      exact hle1.trans (abs_le_of_sq_le_sq' hterm1_sq hbd_nn |>.2)
    have hterm2 : ‖∑ i : Fin n, wy i • (gradWithin Ω (φ i) x - gradWithin Ω (φ_m i) x)‖ ≤ E₁ := by
      have h1 : ‖∑ i : Fin n, wy i • (gradWithin Ω (φ i) x - gradWithin Ω (φ_m i) x)‖ ≤
          ∑ i : Fin n, wy i * ‖gradWithin Ω (φ i) x - gradWithin Ω (φ_m i) x‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn i ay)])
      have h2 : ∑ i : Fin n, wy i * ‖gradWithin Ω (φ i) x - gradWithin Ω (φ_m i) x‖ ≤
          ∑ i : Fin n, wy i * E₁ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          rw [gradWithin_def, gradWithin_def, ← map_sub, LinearIsometryEquiv.norm_map]
          exact hE₁ i x hx.1) (probWeight_nonneg hg hn i ay)
      rw [← Finset.sum_mul, sum_probWeight_eq_one hg hn ay, one_mul] at h2
      exact h1.trans h2
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have htri : activeMaxGradWithin hnpos Ω φ x - gradWithin Ω (smoothMinEnvelope g φ_m) x =
      (activeMaxGradWithin hnpos Ω φ x - gradWithin Ω (smoothMinEnvelope g φ) x) +
        (gradWithin Ω (smoothMinEnvelope g φ) x - gradWithin Ω (smoothMinEnvelope g φ_m) x) := by
    abel
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith [add_le_add hpart1 hpart2])

end Remark44

end Papers.arxiv_2602_07770
