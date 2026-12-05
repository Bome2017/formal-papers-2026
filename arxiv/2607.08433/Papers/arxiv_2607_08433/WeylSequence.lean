/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.Operators
public import Papers.arxiv_2607_08433.WeylProfile
public import TauCeti.Analysis.Sobolev.W1p.Extension

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Weyl Singular Sequence Construction and Uniform `H^1_0` Semi-Norm Lower Bound

This module formalizes the construction of the shrinking-support Weyl sequence
`u_n \in H^1_0(\Omega)` and Step 1 of the proof in Section 3 (`sec:proof` and `sec:appendix`)
of `arXiv:2607.08433`:

* Shrinking rectangles
  `\Sigma_n = (x_0 - n^{-1/2}, x_0 + n^{-1/2}) \times (y_0 - c^{-1}n^{-1/2}, y_0 + c^{-1}n^{-1/2})`,
  eventually contained in any open neighborhood `S \subseteq \Omega` of `(x_0, y_0)`;
* Smooth interior product modes
  `v_n(x, y) = n^{-1/2} \widetilde{f}_n(x - x_0)\widetilde{f}_n(c(y - y_0))` vanishing on
  `\partial\Sigma_n`, lifted to `W^{1,2}_0(\Sigma_n)` and extended by zero via
  `TauCeti.W1p0.extendByZeroL` to `u_n \in W^{1,2}_0(\Omega)`;
* Exact factorization
  `|u_n|_{H^1(\Omega)}^2 = (c^{-1} + c)\,n^{-1}`
  `(\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |f_n(t)|^2\,dt)`
  `(\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |\widetilde{f}_n'(t)|^2\,dt)`,
  yielding `\lim_{n\to\infty} |u_n|_{H^1(\Omega)}^2 = \frac{64}{225}(c^{-1} + c) > 0` and hence a
  uniform positive lower bound `|u_n|_{H^1(\Omega)} \ge \beta > 0` for all sufficiently large `n`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Subsection `sec:proof` (lines 340--400) and Subsection `sec:appendix` (`\eqref{eq:midterm}`,
  lines 519--711).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real Topology

/-- The shrinking open rectangle
`\Sigma_n = (x_0 - 1/\sqrt{n}, x_0 + 1/\sqrt{n}) \times`
`(y_0 - 1/(c\sqrt{n}), y_0 + 1/(c\sqrt{n}))`. -/
def weylRect (x₀ y₀ c : ℝ) (n : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 ∈ Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ∧
    p 1 ∈ Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))}
  is_open' := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

@[simp]
theorem mem_weylRect_iff {x₀ y₀ c : ℝ} {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ weylRect x₀ y₀ c n ↔
      p 0 ∈ Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ∧
      p 1 ∈ Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)) :=
  Iff.rfl

/-- `weylRect x₀ y₀ c n` is a bounded subset of `\mathbb{R}^2`. -/
theorem isBounded_weylRect (x₀ y₀ c : ℝ) (n : ℕ) :
    IsBounded (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall 0
        (|x₀| + |1 / Real.sqrt n| + |y₀| + |1 / (c * Real.sqrt n)| + 1) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp0 : |p 0| ≤ |x₀| + |1 / Real.sqrt n| := by
      rcases hp.1 with ⟨h1, h2⟩
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le x₀, le_abs_self x₀,
          neg_abs_le (1 / Real.sqrt n), le_abs_self (1 / Real.sqrt n)]
    have hp1 : |p 1| ≤ |y₀| + |1 / (c * Real.sqrt n)| := by
      rcases hp.2 with ⟨h1, h2⟩
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le y₀, le_abs_self y₀,
          neg_abs_le (1 / (c * Real.sqrt n)), le_abs_self (1 / (c * Real.sqrt n))]
    have hnorm : ‖p‖ ≤ |p 0| + |p 1| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have hsq : |p 0| ^ 2 + |p 1| ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
      calc Real.sqrt (|p 0| ^ 2 + |p 1| ^ 2)
          ≤ Real.sqrt ((|p 0| + |p 1|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |p 0| + |p 1| := Real.sqrt_sq (by positivity)
    linarith
  exact Metric.isBounded_closedBall.subset hsub

/-- The closure of `weylRect x₀ y₀ c n` lies inside the closed rectangle
`[x_0 - 1/\sqrt{n}, x_0 + 1/\sqrt{n}] \times [y_0 - 1/(c\sqrt{n}), y_0 + 1/(c\sqrt{n})]`. -/
theorem closure_weylRect_subset (x₀ y₀ c : ℝ) (n : ℕ) :
    closure (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p | p 0 ∈ Icc (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ∧
        p 1 ∈ Icc (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ∧
      p 1 ∈ Icc (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))} := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  refine hclosed.closure_subset_iff.mpr fun p hp ↦ ?_
  exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- Every point on the frontier of `weylRect x₀ y₀ c n` lies on one of its four edges. -/
theorem frontier_weylRect_subset (x₀ y₀ c : ℝ) (n : ℕ) :
    frontier (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p | p 0 = x₀ - 1 / Real.sqrt n ∨ p 0 = x₀ + 1 / Real.sqrt n ∨
        p 1 = y₀ - 1 / (c * Real.sqrt n) ∨ p 1 = y₀ + 1 / (c * Real.sqrt n)} := by
  intro p hp
  have hcl := closure_weylRect_subset x₀ y₀ c n hp.1
  have hnot : ¬ (p 0 ∈ Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ∧
      p 1 ∈ Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))) := by
    simpa [(weylRect x₀ y₀ c n).isOpen.interior_eq] using hp.2
  rcases hcl with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  by_cases hx_left : p 0 = x₀ - 1 / Real.sqrt n
  · exact Or.inl hx_left
  · by_cases hx_right : p 0 = x₀ + 1 / Real.sqrt n
    · exact Or.inr (Or.inl hx_right)
    · by_cases hy_bot : p 1 = y₀ - 1 / (c * Real.sqrt n)
      · exact Or.inr (Or.inr (Or.inl hy_bot))
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_contra hy_top
        exact hnot ⟨⟨lt_of_le_of_ne hx1 (Ne.symm hx_left), lt_of_le_of_ne hx2 hx_right⟩,
          ⟨lt_of_le_of_ne hy1 (Ne.symm hy_bot), lt_of_le_of_ne hy2 hy_top⟩⟩

/-- For any open set `S` containing `(x_0, y_0)` and any `c > 0`, the shrinking rectangles
`\Sigma_n` are eventually contained in `S`. -/
theorem eventually_weylRect_le_of_mem {S : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ᶠ n : ℕ in atTop, weylRect x₀ y₀ c n ≤ S := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[x₀, y₀]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp S.isOpen p₀ hp₀
  have hlim_x : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim_y : Tendsto (fun n : ℕ ↦ 1 / (c * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 1,
    hlim_x.eventually (gt_mem_nhds (by linarith : 0 < δ / 2)),
    hlim_y.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))] with n hn hxδ hyδ
  intro p hp
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff0 : |(p - p₀) 0| ≤ 1 / Real.sqrt n := by
    simp only [PiLp.sub_apply, p₀, Matrix.cons_val_zero]
    rw [abs_le]
    rcases hp.1 with ⟨h1, h2⟩
    constructor <;> linarith
  have hdiff1 : |(p - p₀) 1| ≤ 1 / (c * Real.sqrt n) := by
    simp only [PiLp.sub_apply, p₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [abs_le]
    rcases hp.2 with ⟨h1, h2⟩
    constructor <;> linarith
  have hnorm : ‖p - p₀‖ ≤ |(p - p₀) 0| + |(p - p₀) 1| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have hsq : |(p - p₀) 0| ^ 2 + |(p - p₀) 1| ^ 2 ≤ (|(p - p₀) 0| + |(p - p₀) 1|) ^ 2 := by
      nlinarith [abs_nonneg ((p - p₀) 0), abs_nonneg ((p - p₀) 1)]
    calc Real.sqrt (|(p - p₀) 0| ^ 2 + |(p - p₀) 1| ^ 2)
        ≤ Real.sqrt ((|(p - p₀) 0| + |(p - p₀) 1|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |(p - p₀) 0| + |(p - p₀) 1| := Real.sqrt_sq (by positivity)
  linarith

/-- Smooth 2D interior product mode
`v_n(x, y) = n^{-1/2} \widetilde{f}_n(x - x_0)\widetilde{f}_n(c(y - y_0))`. -/
def weylSmooth2D (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) * weylSmooth1D n (c * (p 1 - y₀))

theorem weylSmooth2D_def (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    weylSmooth2D x₀ y₀ c n p =
      (1 / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) * weylSmooth1D n (c * (p 1 - y₀)) := rfl

/-- Explicit `x`-partial derivative of `weylSmooth2D`. -/
def weylSmooth2DDx (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / Real.sqrt n) * weylSmooth1DDeriv n (p 0 - x₀) * weylSmooth1D n (c * (p 1 - y₀))

theorem weylSmooth2DDx_def (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    weylSmooth2DDx x₀ y₀ c n p =
      (1 / Real.sqrt n) * weylSmooth1DDeriv n (p 0 - x₀) * weylSmooth1D n (c * (p 1 - y₀)) := rfl

/-- Explicit `y`-partial derivative of `weylSmooth2D`. -/
def weylSmooth2DDy (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (c / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) * weylSmooth1DDeriv n (c * (p 1 - y₀))

theorem weylSmooth2DDy_def (x₀ y₀ c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    weylSmooth2DDy x₀ y₀ c n p =
      (c / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) * weylSmooth1DDeriv n (c * (p 1 - y₀)) := rfl

/-- `weylSmooth2D` is smooth (`C^\infty`) on `\mathbb{R}^2`. -/
theorem contDiff_weylSmooth2D (x₀ y₀ c : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (weylSmooth2D x₀ y₀ c n) := by
  unfold weylSmooth2D
  have h0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).contDiff
  have hf := contDiff_weylSmooth1D n
  fun_prop

/-- `weylSmooth2D` vanishes identically on `\partial\Sigma_n` for `n \ge 1` and `c \ne 0`. -/
theorem weylSmooth2D_eq_zero_of_mem_frontier (x₀ y₀ : ℝ) {c : ℝ} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :
    weylSmooth2D x₀ y₀ c n p = 0 := by
  rcases frontier_weylRect_subset x₀ y₀ c n hp with h | h | h | h
  · have hsub : p 0 - x₀ = -(1 / Real.sqrt n) := by linarith
    unfold weylSmooth2D
    rw [hsub, weylSmooth1D_at_neg_inv_sqrt hn, mul_zero, zero_mul]
  · have hsub : p 0 - x₀ = 1 / Real.sqrt n := by linarith
    unfold weylSmooth2D
    rw [hsub, weylSmooth1D_at_inv_sqrt hn, mul_zero, zero_mul]
  · have hsub : c * (p 1 - y₀) = -(1 / Real.sqrt n) := by
      have : p 1 - y₀ = -(1 / (c * Real.sqrt n)) := by linarith
      rw [this]
      field_simp
    unfold weylSmooth2D
    rw [hsub, weylSmooth1D_at_neg_inv_sqrt hn, mul_zero]
  · have hsub : c * (p 1 - y₀) = 1 / Real.sqrt n := by
      have : p 1 - y₀ = 1 / (c * Real.sqrt n) := by linarith
      rw [this]
      field_simp
    unfold weylSmooth2D
    rw [hsub, weylSmooth1D_at_inv_sqrt hn, mul_zero]

/-- On `\Sigma_n`, `weylSmooth2D` defines an element of `W^{1,2}_0(\Sigma_n)` whose weak value
and weak gradient components match `weylSmooth2D`, `weylSmooth2DDx`, `weylSmooth2DDy` a.e. -/
theorem exists_weylSeqLocalH10 (x₀ y₀ : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w : TauCeti.W1p0 volume (weylRect x₀ y₀ c n) 2,
      TauCeti.W1p.value (w : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2)
          =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
        weylSmooth2D x₀ y₀ c n ∧
      (∀ᵐ p ∂volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.gradient (w : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2) p 0 =
          weylSmooth2DDx x₀ y₀ c n p ∧
        TauCeti.W1p.gradient (w : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2) p 1 =
          weylSmooth2DDy x₀ y₀ c n p) := by
  have hcompact : IsCompact (closure (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isBounded_weylRect x₀ y₀ c n).isCompact_closure
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := weylRect x₀ y₀ c n) (p := 2) isOpen_univ
      ((contDiff_weylSmooth2D x₀ y₀ c n).of_le le_top).contDiffOn
      hcompact subset_closure (subset_univ _)
  have hmem0 : U ∈ TauCeti.w1p0Submodule volume (weylRect x₀ y₀ c n) 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
      (isBounded_weylRect x₀ y₀ c n)
      (contDiff_weylSmooth2D x₀ y₀ c n).continuous.continuousOn
      (fun p hp ↦ weylSmooth2D_eq_zero_of_mem_frontier x₀ y₀ hc.ne' hn hp)
      hU_val
  refine ⟨⟨U, hmem0⟩, hU_val, ?_⟩
  filter_upwards [hU_grad] with p hp
  have hgrad_pt : gradient (weylSmooth2D x₀ y₀ c n) p =
      !₂[weylSmooth2DDx x₀ y₀ c n p, weylSmooth2DDy x₀ y₀ c n p] := by
    have h0 : HasDerivAt (fun t : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[t, p 1])
        (weylSmooth2DDx x₀ y₀ c n p) (p 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ weylSmooth1D n (t - x₀))
          (weylSmooth1DDeriv n (p 0 - x₀)) (p 0) := by
        simpa [Function.comp_def] using (hasDerivAt_weylSmooth1D n (p 0 - x₀)).comp (p 0)
          ((hasDerivAt_id (p 0)).sub_const x₀)
      have hfun : (fun t : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[t, p 1]) =
          fun t ↦ (1 / Real.sqrt n) * weylSmooth1D n (t - x₀) *
            weylSmooth1D n (c * (p 1 - y₀)) := by
        funext t; simp [weylSmooth2D]
      rw [hfun]
      convert (hd.const_mul (1 / Real.sqrt n)).mul_const (weylSmooth1D n (c * (p 1 - y₀))) using 1
      rfl
    have h1 : HasDerivAt (fun s : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[p 0, s])
        (weylSmooth2DDy x₀ y₀ c n p) (p 1) := by
      have harg : HasDerivAt (fun s : ℝ ↦ c * (s - y₀)) c (p 1) := by
        simpa using ((hasDerivAt_id (p 1)).sub_const y₀).const_mul c
      have hd : HasDerivAt (fun s : ℝ ↦ weylSmooth1D n (c * (s - y₀)))
          (weylSmooth1DDeriv n (c * (p 1 - y₀)) * c) (p 1) := by
        simpa [Function.comp_def] using
          (hasDerivAt_weylSmooth1D n (c * (p 1 - y₀))).comp (p 1) harg
      have hfun : (fun s : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[p 0, s]) =
          fun s ↦ (1 / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) *
            weylSmooth1D n (c * (s - y₀)) := by
        funext s; simp [weylSmooth2D]
      rw [hfun]
      convert hd.const_mul ((1 / Real.sqrt n) * weylSmooth1D n (p 0 - x₀)) using 1
      unfold weylSmooth2DDy
      ring
    obtain ⟨L, hL⟩ :=
      (contDiff_weylSmooth2D x₀ y₀ c n).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0) p
    have hL0 : L (EuclideanSpace.single 0 1) = weylSmooth2DDx x₀ y₀ c n p := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ weylSmooth2D x₀ y₀ c n (p + (t - p 0) •
          EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 0 1)) (p 0) := by
        have hline : HasDerivAt (fun t : ℝ ↦ p + (t - p 0) • EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single 0 1) (p 0) := by
          simpa using (((hasDerivAt_id (p 0)).sub_const (p 0)).smul_const
            (EuclideanSpace.single (0 : Fin 2) 1)).const_add p
        have hL_pt : HasFDerivAt (weylSmooth2D x₀ y₀ c n) L
            (p + (p 0 - p 0) • EuclideanSpace.single (0 : Fin 2) 1) := by
          simpa using hL
        exact hL_pt.comp_hasDerivAt (p 0) hline
      have hfun : (fun t : ℝ ↦ weylSmooth2D x₀ y₀ c n
          (p + (t - p 0) • EuclideanSpace.single (0 : Fin 2) 1)) =
          (fun t : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[t, p 1]) := by
        funext t; congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hfun] at hcomp
      exact hcomp.unique h0
    have hL1 : L (EuclideanSpace.single 1 1) = weylSmooth2DDy x₀ y₀ c n p := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ weylSmooth2D x₀ y₀ c n (p + (s - p 1) •
          EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 1 1)) (p 1) := by
        have hline : HasDerivAt (fun s : ℝ ↦ p + (s - p 1) • EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single 1 1) (p 1) := by
          simpa using (((hasDerivAt_id (p 1)).sub_const (p 1)).smul_const
            (EuclideanSpace.single (1 : Fin 2) 1)).const_add p
        have hL_pt : HasFDerivAt (weylSmooth2D x₀ y₀ c n) L
            (p + (p 1 - p 1) • EuclideanSpace.single (1 : Fin 2) 1) := by
          simpa using hL
        exact hL_pt.comp_hasDerivAt (p 1) hline
      have hfun : (fun s : ℝ ↦ weylSmooth2D x₀ y₀ c n
          (p + (s - p 1) • EuclideanSpace.single (1 : Fin 2) 1)) =
          (fun s : ℝ ↦ weylSmooth2D x₀ y₀ c n !₂[p 0, s]) := by
        funext s; congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hfun] at hcomp
      exact hcomp.unique h1
    have hLeq : L = weylSmooth2DDx x₀ y₀ c n p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        weylSmooth2DDy x₀ y₀ c n p • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
          v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, hL0, hL1, mul_comm]
    have hfderiv : HasFDerivAt (weylSmooth2D x₀ y₀ c n)
        (weylSmooth2DDx x₀ y₀ c n p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          weylSmooth2DDy x₀ y₀ c n p • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
      rwa [hLeq] at hL
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext v
    have hg : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient (weylSmooth2D x₀ y₀ c n) p) =
        fderiv ℝ (weylSmooth2D x₀ y₀ c n) p :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [hg, hfderiv.fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [hp, hgrad_pt]
  simp

/-- Chosen local Weyl mode in `W^{1,2}_0(\Sigma_n)`. -/
def weylSeqLocalH10 (x₀ y₀ c : ℝ) (n : ℕ) : TauCeti.W1p0 volume (weylRect x₀ y₀ c n) 2 :=
  if h : 0 < c ∧ 1 ≤ n then (exists_weylSeqLocalH10 x₀ y₀ h.1 h.2).choose else 0

theorem weylSeqLocalH10_value_ae (x₀ y₀ : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.W1p.value (weylSeqLocalH10 x₀ y₀ c n : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2)
        =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
      weylSmooth2D x₀ y₀ c n := by
  have h : 0 < c ∧ 1 ≤ n := ⟨hc, hn⟩
  simpa [weylSeqLocalH10, dite_eq_left h] using
    (exists_weylSeqLocalH10 x₀ y₀ hc hn).choose_spec.1

theorem weylSeqLocalH10_gradient_ae (x₀ y₀ : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ p ∂volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient
          (weylSeqLocalH10 x₀ y₀ c n : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2) p 0 =
        weylSmooth2DDx x₀ y₀ c n p ∧
      TauCeti.W1p.gradient
          (weylSeqLocalH10 x₀ y₀ c n : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2) p 1 =
        weylSmooth2DDy x₀ y₀ c n p := by
  have h : 0 < c ∧ 1 ≤ n := ⟨hc, hn⟩
  simpa [weylSeqLocalH10, dite_eq_left h] using
    (exists_weylSeqLocalH10 x₀ y₀ hc hn).choose_spec.2

/-- The global Weyl sequence `u_n \in W^{1,2}_0(\Omega)` obtained by extending `weylSeqLocalH10`
by zero from `\Sigma_n` to `\Omega` whenever `\Sigma_n \le \Omega` (and `0` otherwise). -/
def weylSeqH10 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (x₀ y₀ c : ℝ) (n : ℕ) :
    TauCeti.W1p0 volume Ω 2 :=
  @dite _ (weylRect x₀ y₀ c n ≤ Ω) (Classical.propDecidable _)
    (fun h ↦ TauCeti.W1p0.extendByZeroL h (weylSeqLocalH10 x₀ y₀ c n))
    (fun _ ↦ 0)

/-- When `\Sigma_n \le \Omega`, `weylSeqH10` equals
`TauCeti.W1p0.extendByZeroL h (weylSeqLocalH10 ...)`. -/
theorem weylSeqH10_eq_extendByZeroL {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} {n : ℕ} (h : weylRect x₀ y₀ c n ≤ Ω) :
    weylSeqH10 Ω x₀ y₀ c n = TauCeti.W1p0.extendByZeroL h (weylSeqLocalH10 x₀ y₀ c n) := by
  dsimp only [weylSeqH10]
  rw [dite_eq_left h]

/-- On `\Omega`, the weak gradient of `weylSeqH10` equals the indicator of
`(weylSmooth2DDx, weylSmooth2DDy)` on `\Sigma_n` almost everywhere. -/
theorem gradient_weylSeqH10_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (h : weylRect x₀ y₀ c n ≤ Ω) :
    ∀ᵐ p ∂volume.restrict Ω,
      TauCeti.W1p.gradient (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2) p =
        (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun q ↦ !₂[weylSmooth2DDx x₀ y₀ c n q, weylSmooth2DDy x₀ y₀ c n q]) p := by
  rw [weylSeqH10_eq_extendByZeroL h, TauCeti.W1p0.gradient_extendByZeroL]
  have hext :=
    TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (weylRect x₀ y₀ c n).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h)
    (TauCeti.W1p.gradient
      (weylSeqLocalH10 x₀ y₀ c n : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2))
  have hloc := (ae_restrict_iff' (weylRect x₀ y₀ c n).isOpen.measurableSet).mp
    (weylSeqLocalH10_gradient_ae x₀ y₀ hc hn)
  filter_upwards [hext, ae_restrict_of_ae hloc] with p hp1 hp2
  rw [hp1]
  by_cases hp : p ∈ (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    ext i
    fin_cases i
    · exact (hp2 hp).1
    · exact (hp2 hp).2
  · simp [indicator_of_notMem hp]

private lemma intervalIntegral_weylSmooth1D_sq_eq_weylProfile1D_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1D n t ^ 2 =
      ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2 := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hle : -(1 / Real.sqrt n) ≤ 1 / Real.sqrt n := by
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    linarith
  rw [uIcc_of_le hle] at ht
  rw [weylProfile1D_eq_weylSmooth1D_of_abs_le hn (abs_le.mpr ht)]

/-- **Step 1 exact factorization (`\eqref{eq:midterm}`)**: for `c > 0`, `n \ge 1`, and
`\Sigma_n \le \Omega`,
`|u_n|_{H^1(\Omega)}^2 = (c^{-1} + c)\,n^{-1}`
`(\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |f_n(t)|^2\,dt)`
`(\int_{-1/\sqrt{n}}^{1/\sqrt{n}} |\widetilde{f}_n'(t)|^2\,dt)`. -/
theorem h1SemiNorm_sq_weylSeqH10 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (h : weylRect x₀ y₀ c n ≤ Ω) :
    h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 =
      (1 / c + c) * (1 / (n : ℝ)) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_le : x₀ - 1 / Real.sqrt n ≤ x₀ + 1 / Real.sqrt n := by
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    linarith
  have hb_le : y₀ - 1 / (c * Real.sqrt n) ≤ y₀ + 1 / (c * Real.sqrt n) := by
    have : 0 ≤ 1 / (c * Real.sqrt n) := by positivity
    linarith
  rw [h1SemiNorm_def, weylSeqH10_eq_extendByZeroL h, TauCeti.W1p0.norm_gradient_extendByZeroL,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ‖TauCeti.W1p.gradient
        (weylSeqLocalH10 x₀ y₀ c n : TauCeti.W1p volume (weylRect x₀ y₀ c n) 2) p‖ ^ 2)
      =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ weylSmooth2DDx x₀ y₀ c n p ^ 2 + weylSmooth2DDy x₀ y₀ c n p ^ 2 := by
    filter_upwards [weylSeqLocalH10_gradient_ae x₀ y₀ hc hn] with p ⟨hg0, hg1⟩
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hg0, hg1, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  rw [integral_congr_ae hae]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hemp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hset : (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm '' (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))) := by
    ext p
    simp only [SetLike.mem_coe, mem_weylRect_iff, mem_image, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨e p, ⟨h0, h1⟩, e.symm_apply_apply p⟩
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩; exact ⟨h0, h1⟩
  rw [hset, ← hemp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding]
  have hpre : e.symm ⁻¹' (e.symm '' (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
      Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)))) =
      Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)) :=
    preimage_image_eq _ e.symm.injective
  have he_eq : ∀ q : ℝ × ℝ, e.symm q = !₂[q.1, q.2] := by
    intro q; ext i; fin_cases i <;> rfl
  have hcont_f : Continuous fun q : ℝ × ℝ ↦
      weylSmooth2DDx x₀ y₀ c n !₂[q.1, q.2] ^ 2 + weylSmooth2DDy x₀ y₀ c n !₂[q.1, q.2] ^ 2 := by
    unfold weylSmooth2DDx weylSmooth2DDy
    have hf := contDiff_weylSmooth1D n
    have hfd := contDiff_weylSmooth1DDeriv n
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop
  rw [hpre, Measure.volume_eq_prod, setIntegral_prod _ (by
      have hceq : (fun q : ℝ × ℝ ↦
          weylSmooth2DDx x₀ y₀ c n (e.symm q) ^ 2 +
            weylSmooth2DDy x₀ y₀ c n (e.symm q) ^ 2) =
          fun q : ℝ × ℝ ↦
          weylSmooth2DDx x₀ y₀ c n !₂[q.1, q.2] ^ 2 +
            weylSmooth2DDy x₀ y₀ c n !₂[q.1, q.2] ^ 2 := by
        funext q; rw [he_eq]
      rw [hceq]
      exact (hcont_f.integrableOn_Icc
        (a := (x₀ - 1 / Real.sqrt n, y₀ - 1 / (c * Real.sqrt n)))
        (b := (x₀ + 1 / Real.sqrt n, y₀ + 1 / (c * Real.sqrt n)))).mono_set
        (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1.le, h2.1.le⟩, ⟨h1.2.le, h2.2.le⟩⟩))]
  have hinner : ∀ x : ℝ,
      ∫ y in Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)),
        (weylSmooth2DDx x₀ y₀ c n (e.symm (x, y)) ^ 2 +
          weylSmooth2DDy x₀ y₀ c n (e.symm (x, y)) ^ 2) =
      (1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2 *
        (∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
          weylSmooth1D n (c * (y - y₀)) ^ 2) +
      (c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2 *
        (∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
          weylSmooth1DDeriv n (c * (y - y₀)) ^ 2) := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb_le]
    have hrew : (fun y : ℝ ↦
        weylSmooth2DDx x₀ y₀ c n (e.symm (x, y)) ^ 2 +
          weylSmooth2DDy x₀ y₀ c n (e.symm (x, y)) ^ 2) =
        fun y : ℝ ↦
          ((1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2) *
            weylSmooth1D n (c * (y - y₀)) ^ 2 +
          ((c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2) *
            weylSmooth1DDeriv n (c * (y - y₀)) ^ 2 := by
      funext y
      rw [he_eq]
      unfold weylSmooth2DDx weylSmooth2DDy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
        rw [one_div_pow, Real.sq_sqrt hn_pos.le]
      have hsqc : (c / Real.sqrt n) ^ 2 = c ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      calc ((1 / Real.sqrt n) * weylSmooth1DDeriv n (x - x₀) * weylSmooth1D n (c * (y - y₀))) ^ 2 +
            ((c / Real.sqrt n) * weylSmooth1D n (x - x₀) * weylSmooth1DDeriv n (c * (y - y₀))) ^ 2
          = (1 / Real.sqrt n) ^ 2 * weylSmooth1DDeriv n (x - x₀) ^ 2 *
              weylSmooth1D n (c * (y - y₀)) ^ 2 +
            (c / Real.sqrt n) ^ 2 * weylSmooth1D n (x - x₀) ^ 2 *
              weylSmooth1DDeriv n (c * (y - y₀)) ^ 2 := by ring
        _ = ((1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2) *
              weylSmooth1D n (c * (y - y₀)) ^ 2 +
            ((c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2) *
              weylSmooth1DDeriv n (c * (y - y₀)) ^ 2 := by rw [hsq, hsqc]
    have hf := contDiff_weylSmooth1D n
    have hfd := contDiff_weylSmooth1DDeriv n
    rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ ↦
        ((1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2) *
          weylSmooth1D n (c * (y - y₀)) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ ↦
        ((c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2) *
          weylSmooth1DDeriv n (c * (y - y₀)) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_le]
  have hf := contDiff_weylSmooth1D n
  have hfd := contDiff_weylSmooth1DDeriv n
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2 *
        ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
          weylSmooth1D n (c * (y - y₀)) ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ ↦
      (c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2 *
        ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
          weylSmooth1DDeriv n (c * (y - y₀)) ^ 2).intervalIntegrable _ _)]
  have hx_sub : ∀ g : ℝ → ℝ,
      ∫ x in (x₀ - 1 / Real.sqrt n)..(x₀ + 1 / Real.sqrt n), g (x - x₀) =
        ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), g t := by
    intro g
    have h := intervalIntegral.integral_comp_sub_right g x₀
      (a := x₀ - 1 / Real.sqrt n) (b := x₀ + 1 / Real.sqrt n)
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using h
  have hy_sub : ∀ g : ℝ → ℝ,
      ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)), g (c * (y - y₀)) =
        (1 / c) * ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), g s := by
    intro g
    have h1 := intervalIntegral.integral_comp_sub_right (fun z ↦ g (c * z)) y₀
      (a := y₀ - 1 / (c * Real.sqrt n)) (b := y₀ + 1 / (c * Real.sqrt n))
    have h2 := intervalIntegral.integral_comp_mul_left g hc.ne'
      (a := -(1 / (c * Real.sqrt n))) (b := 1 / (c * Real.sqrt n))
    have ha : c * -(1 / (c * Real.sqrt n)) = -(1 / Real.sqrt n) := by field_simp
    have hb : c * (1 / (c * Real.sqrt n)) = 1 / Real.sqrt n := by field_simp
    rw [ha, hb, smul_eq_mul] at h2
    have hsub1 : (y₀ - 1 / (c * Real.sqrt n)) - y₀ = -(1 / (c * Real.sqrt n)) := by ring
    have hsub2 : (y₀ + 1 / (c * Real.sqrt n)) - y₀ = 1 / (c * Real.sqrt n) := by ring
    rw [hsub1, hsub2] at h1
    rw [h1, h2, one_div c]
  have h1_int :
      ∫ x in (x₀ - 1 / Real.sqrt n)..(x₀ + 1 / Real.sqrt n),
        (1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2 *
          ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
            weylSmooth1D n (c * (y - y₀)) ^ 2 =
      (1 / c) * (1 / (n : ℝ)) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by
    have hrew : (fun x : ℝ ↦
        (1 / (n : ℝ)) * weylSmooth1DDeriv n (x - x₀) ^ 2 *
          ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
            weylSmooth1D n (c * (y - y₀)) ^ 2) =
        fun x : ℝ ↦
          ((1 / (n : ℝ)) *
            ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
              weylSmooth1D n (c * (y - y₀)) ^ 2) * weylSmooth1DDeriv n (x - x₀) ^ 2 := by
      funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, hx_sub (fun t ↦ weylSmooth1DDeriv n t ^ 2),
      hy_sub (fun s ↦ weylSmooth1D n s ^ 2),
      intervalIntegral_weylSmooth1D_sq_eq_weylProfile1D_sq hn]
    ring
  have h2_int :
      ∫ x in (x₀ - 1 / Real.sqrt n)..(x₀ + 1 / Real.sqrt n),
        (c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2 *
          ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
            weylSmooth1DDeriv n (c * (y - y₀)) ^ 2 =
      c * (1 / (n : ℝ)) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
        (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by
    have hrew : (fun x : ℝ ↦
        (c ^ 2 / (n : ℝ)) * weylSmooth1D n (x - x₀) ^ 2 *
          ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
            weylSmooth1DDeriv n (c * (y - y₀)) ^ 2) =
        fun x : ℝ ↦
          ((c ^ 2 / (n : ℝ)) *
            ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
              weylSmooth1DDeriv n (c * (y - y₀)) ^ 2) * weylSmooth1D n (x - x₀) ^ 2 := by
      funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, hx_sub (fun t ↦ weylSmooth1D n t ^ 2),
      hy_sub (fun s ↦ weylSmooth1DDeriv n s ^ 2),
      intervalIntegral_weylSmooth1D_sq_eq_weylProfile1D_sq hn]
    have hc2 : (c ^ 2 / (n : ℝ)) * (1 / c) = c * (1 / (n : ℝ)) := by field_simp
    calc (c ^ 2 / (n : ℝ)) *
          ((1 / c) * ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n s ^ 2) *
          ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2
        = ((c ^ 2 / (n : ℝ)) * (1 / c)) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
            (∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
              weylSmooth1DDeriv n s ^ 2) := by ring
      _ = c * (1 / (n : ℝ)) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
            (∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
              weylSmooth1DDeriv n s ^ 2) := by rw [hc2]
  rw [h1_int, h2_int]
  ring

/-- Convergence of the squared `H^1_0(\Omega)` semi-norm:
`\lim_{n \to \infty} |u_n|_{H^1(\Omega)}^2 = \frac{64}{225}(c^{-1} + c) > 0`. -/
theorem tendsto_h1SemiNorm_sq_weylSeqH10 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Tendsto (fun n : ℕ ↦ h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2)
      atTop (𝓝 ((1 / c + c) * (64 / 225))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 =
        (1 / c + c) *
          (Real.sqrt n *
            ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
          (((n : ℝ) * Real.sqrt n)⁻¹ *
            ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by
    filter_upwards [eventually_ge_atTop 1, eventually_weylRect_le_of_mem hc hp₀] with n hn hsub
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [h1SemiNorm_sq_weylSeqH10 hc hn hsub]
    have hpref : (1 / c + c) * (1 / (n : ℝ)) =
        (1 / c + c) * Real.sqrt n * ((n : ℝ) * Real.sqrt n)⁻¹ := by
      field_simp
    calc (1 / c + c) * (1 / (n : ℝ)) *
          (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
          (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2)
        = ((1 / c + c) * (1 / (n : ℝ))) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by ring
      _ = ((1 / c + c) * Real.sqrt n * ((n : ℝ) * Real.sqrt n)⁻¹) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
            (∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by
            rw [hpref]
      _ = (1 / c + c) *
            (Real.sqrt n *
              ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylProfile1D n t ^ 2) *
            (((n : ℝ) * Real.sqrt n)⁻¹ *
              ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), weylSmooth1DDeriv n t ^ 2) := by ring
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hprod := (tendsto_sqrt_mul_integral_weylProfile1D_sq.const_mul (1 / c + c)).mul
    tendsto_inv_n_pow_integral_weylSmooth1DDeriv_sq
  have hval : (1 / c + c) * (8 / 15) * (8 / 15) = (1 / c + c) * (64 / 225) := by ring
  rwa [hval] at hprod

/-- **Property a) of the Weyl sequence**: there exists `\beta > 0` such that
`|u_n|_{H^1(\Omega)} \ge \beta` for all sufficiently large `n`. -/
theorem eventually_h1SemiNorm_ge_weylSeqH10 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, β ≤ h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) := by
  let L := (1 / c + c) * (64 / 225)
  have hL_pos : 0 < L := by positivity
  refine ⟨Real.sqrt (L / 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
  have hlim := tendsto_h1SemiNorm_sq_weylSeqH10 hc hp₀
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : L / 2 < L))] with n hn
  have hnonneg : 0 ≤ h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) := norm_nonneg _
  calc Real.sqrt (L / 2)
      ≤ Real.sqrt (h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2) := Real.sqrt_le_sqrt hn.le
    _ = h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) := Real.sqrt_sq hnonneg

end Papers.arxiv_2607_08433
