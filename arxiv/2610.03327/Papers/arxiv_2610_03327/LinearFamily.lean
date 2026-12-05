module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.BifurcationNull
public import Papers.arxiv_2610_03327.SymbolicDimension

import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.MeasureTheory.Covering.OneDim

/-!
# Piecewise-Linear Expansive Decreasing Lorenz Family and Reflection Symmetry

This module verifies, in Lean with standard axioms, the pullback-null condition `(P)` for the
two-parameter piecewise-linear expansive decreasing Lorenz family $f_{\beta_1, \beta_2}$
($1 < \beta_1, \beta_2 \le 2$, critical point $c = 1 / 2$) via Lebesgue density points, and
establishes the interval reflection symmetry $R(x) = 1 - x$, $\widehat{f} = R \circ f \circ R$
relating fixed-right-endpoint and fixed-left-endpoint open dynamical systems:

1. **Piecewise-linear EDLM family (`piecewiseLinearEDLM`)**: for $1 < \beta_1, \beta_2 \le 2$,
   $f_{\beta_1, \beta_2}$ has critical limits $f(1 / 2-) = 1 - \beta_1 / 2$ and
   $f(1 / 2+) = \beta_2 / 2$ with upward jump $(\beta_1 + \beta_2 - 2) / 2 > 0$, is a topologically
   expansive decreasing Lorenz map, has Lebesgue-null survivor sets $S_f(a, b)$ for all
   $0 < a < 1 / 2 < b < 1$, satisfies
   $\Phi_f^{-1}(E_{-2}(m)) \subseteq \{1 / 2\} \cup
   \bigcup_{N \ge 0} S_f(a, 1 / 2 + 1 / (2(N + 2)))$,
   and hence satisfies `PullbackNullCondition` with Lebesgue-null $E_f(a)$ and $B_f(a)$ for every
   $0 < a < 1 / 2$.
2. **Reflection symmetry (`unitReflect`, `reflectedDLM`)**: for any decreasing (resp. expansive
   decreasing) Lorenz map $f$ with critical point $c$, $\widehat{f}(x) = 1 - f(1 - x)$ is a
   decreasing (resp. expansive decreasing) Lorenz map with critical point $1 - c$ exchanging left
   and right critical completions so that $R(S_f(a, b)) = S_{\widehat{f}}(1 - b, 1 - a)$, preserving
   both topological entropy and Hausdorff dimension; moreover $\widehat{T}_{-2} = T_{-2}$, yielding
   $R(S_{-2}(a, b)) = S_{-2}(1 - b, 1 - a)$ and $\eta(1 - b, 1 - a) = \eta(a, b)$.

## Main declarations

* `Papers.arxiv_2610_03327.piecewiseLinearEDLM`,
  `limLeft_piecewiseLinearEDLM`, `limRight_piecewiseLinearEDLM`,
  `isDecreasingLorenzMap_piecewiseLinearEDLM`,
  `isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM`: two-slope piecewise-linear expansive
  decreasing Lorenz family $f_{\beta_1, \beta_2}$ on $[0, 1]$.
* `Papers.arxiv_2610_03327.volume_survivorSet_piecewiseLinearEDLM_eq_zero`,
  `preimage_paramTransfer_piecewiseLinearEDLM_subset`,
  `pullbackNullCondition_piecewiseLinearEDLM`,
  `volume_geomBifurcationSet_piecewiseLinearEDLM_eq_zero`,
  `volume_geomEntropyBifurcationSet_piecewiseLinearEDLM_eq_zero`: Lebesgue density proof of
  survivor-set nullity, parameter-pullback inclusion, verification of `(P)`, and nullity of
  $E_f(a)$ and $B_f(a)$.
* `Papers.arxiv_2610_03327.unitReflect`, `reflectedDLM`,
  `IsDecreasingLorenzMap.reflected`, `IsExpansiveDecreasingLorenzMap.reflected`,
  `IsDecreasingLorenzMap.image_unitReflect_survivorSet`,
  `IsDecreasingLorenzMap.survivorEntropy_reflectedDLM`,
  `IsDecreasingLorenzMap.dimH_survivorSet_reflectedDLM`: reflection conjugation of open decreasing
  Lorenz systems, preserving topological entropy and Hausdorff dimension.
* `Papers.arxiv_2610_03327.reflectedDLM_negDoublingMap`,
  `survivorSet_negDoublingMap_reflect`, `survivorEntropy_negDoublingMap_reflect`,
  `survivorDim_reflect`: reflection invariance of $T_{-2}$ and symmetry of $\eta(a, b)$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 5 (`\label{ex:edlm-linear-pullback}` and `\eqref{eq:beta-bifurcation-transfer}`):
    `piecewiseLinearEDLM`, `isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM`,
    `volume_survivorSet_piecewiseLinearEDLM_eq_zero`,
    `preimage_paramTransfer_piecewiseLinearEDLM_subset`,
    `pullbackNullCondition_piecewiseLinearEDLM`.
  - Section 5 (closing reflection symmetry paragraph for fixed right endpoints): `unitReflect`,
    `reflectedDLM`, `IsDecreasingLorenzMap.reflected`, `IsExpansiveDecreasingLorenzMap.reflected`,
    `IsDecreasingLorenzMap.image_unitReflect_survivorSet`,
    `IsDecreasingLorenzMap.survivorEntropy_reflectedDLM`,
    `IsDecreasingLorenzMap.dimH_survivorSet_reflectedDLM`,
    `survivorSet_negDoublingMap_reflect`, `survivorDim_reflect`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

/-! ### 1. Two-parameter piecewise-linear EDLM family $f_{\beta_1, \beta_2}$ -/

/-- Two-parameter piecewise-linear decreasing Lorenz family $f_{\beta_1, \beta_2}$ with critical
point $1 / 2$: $1 - \beta_1 x$ on $(-\infty, 1 / 2)$, $0$ at $1 / 2$, and $\beta_2 (1 - x)$ on
$(1 / 2, \infty)$. -/
noncomputable def piecewiseLinearEDLM (β₁ β₂ x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 - β₁ * x else if x = 1 / 2 then 0 else β₂ * (1 - x)

theorem piecewiseLinearEDLM_def (β₁ β₂ x : ℝ) :
    piecewiseLinearEDLM β₁ β₂ x =
      if x < 1 / 2 then 1 - β₁ * x else if x = 1 / 2 then 0 else β₂ * (1 - x) := rfl

/-- Left-branch formula $f_{\beta_1, \beta_2}(x) = 1 - \beta_1 x$ for $x < 1 / 2$. -/
theorem piecewiseLinearEDLM_of_lt {β₁ β₂ x : ℝ} (hx : x < 1 / 2) :
    piecewiseLinearEDLM β₁ β₂ x = 1 - β₁ * x :=
  ite_eq_left hx

/-- Value at the critical point $x = 1 / 2$. -/
theorem piecewiseLinearEDLM_half (β₁ β₂ : ℝ) :
    piecewiseLinearEDLM β₁ β₂ (1 / 2) = 0 := by
  rw [piecewiseLinearEDLM_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- Right-branch formula $f_{\beta_1, \beta_2}(x) = \beta_2 (1 - x)$ for $1 / 2 < x$. -/
theorem piecewiseLinearEDLM_of_gt {β₁ β₂ x : ℝ} (hx : 1 / 2 < x) :
    piecewiseLinearEDLM β₁ β₂ x = β₂ * (1 - x) := by
  rw [piecewiseLinearEDLM_def, ite_eq_right (not_lt_of_gt hx), ite_eq_right hx.ne']

/-- Left endpoint evaluation $f_{\beta_1, \beta_2}(0) = 1$. -/
@[simp] theorem piecewiseLinearEDLM_zero (β₁ β₂ : ℝ) :
    piecewiseLinearEDLM β₁ β₂ 0 = 1 := by
  rw [piecewiseLinearEDLM_of_lt (by norm_num)]; ring

/-- Right endpoint evaluation $f_{\beta_1, \beta_2}(1) = 0$. -/
@[simp] theorem piecewiseLinearEDLM_one (β₁ β₂ : ℝ) :
    piecewiseLinearEDLM β₁ β₂ 1 = 0 := by
  rw [piecewiseLinearEDLM_of_gt (by norm_num)]; ring

/-- Left critical limit $f_{\beta_1, \beta_2}(1 / 2-) = 1 - \beta_1 / 2$ when $0 < \beta_1$. -/
theorem limLeft_piecewiseLinearEDLM {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) :
    limLeft (piecewiseLinearEDLM β₁ β₂) (1 / 2) = 1 - β₁ / 2 := by
  refine le_antisymm ?_
    (le_csInf ⟨1, 0, ⟨le_rfl, by norm_num⟩, piecewiseLinearEDLM_zero β₁ β₂⟩ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (ε / (2 * β₁)) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
    have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / (2 * β₁) := min_le_left _ _
    let x : ℝ := 1 / 2 - δ
    have hx : x ∈ Ico (0 : ℝ) (1 / 2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hbdd : BddBelow (piecewiseLinearEDLM β₁ β₂ '' Ico 0 (1 / 2)) := ⟨1 - β₁ / 2, by
      rintro _ ⟨y, hy, rfl⟩; rw [piecewiseLinearEDLM_of_lt hy.2]; nlinarith [hy.2]⟩
    have hle := csInf_le hbdd (mem_image_of_mem (piecewiseLinearEDLM β₁ β₂) hx)
    have hfx : piecewiseLinearEDLM β₁ β₂ x = 1 - β₁ / 2 + β₁ * δ := by
      rw [piecewiseLinearEDLM_of_lt hx.2]; dsimp [x]; ring
    have hmul : β₁ * δ ≤ ε / 2 := by
      have := (le_div_iff₀ (by linarith : 0 < 2 * β₁)).mp hδ_le_eps; nlinarith
    rw [limLeft_def]; linarith
  · rintro _ ⟨y, hy, rfl⟩
    rw [piecewiseLinearEDLM_of_lt hy.2]; nlinarith [hy.2]

/-- Right critical limit $f_{\beta_1, \beta_2}(1 / 2+) = \beta_2 / 2$ when $0 < \beta_2$. -/
theorem limRight_piecewiseLinearEDLM {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) :
    limRight (piecewiseLinearEDLM β₁ β₂) (1 / 2) = β₂ / 2 := by
  refine le_antisymm
    (csSup_le ⟨0, 1, ⟨by norm_num, le_rfl⟩, piecewiseLinearEDLM_one β₁ β₂⟩ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [piecewiseLinearEDLM_of_gt hy.1]; nlinarith [hy.1]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (ε / (2 * β₂)) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
    have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / (2 * β₂) := min_le_left _ _
    let x : ℝ := 1 / 2 + δ
    have hx : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hbdd : BddAbove (piecewiseLinearEDLM β₁ β₂ '' Ioc (1 / 2) 1) := ⟨β₂ / 2, by
      rintro _ ⟨y, hy, rfl⟩; rw [piecewiseLinearEDLM_of_gt hy.1]; nlinarith [hy.1]⟩
    have hle := le_csSup hbdd (mem_image_of_mem (piecewiseLinearEDLM β₁ β₂) hx)
    have hfx : piecewiseLinearEDLM β₁ β₂ x = β₂ / 2 - β₂ * δ := by
      rw [piecewiseLinearEDLM_of_gt hx.1]; dsimp [x]; ring
    have hmul : β₂ * δ ≤ ε / 2 := by
      have := (le_div_iff₀ (by linarith : 0 < 2 * β₂)).mp hδ_le_eps; nlinarith
    rw [limRight_def]; linarith

/-- Upward jump size $f(1 / 2+) - f(1 / 2-) = (\beta_1 + \beta_2 - 2) / 2$ for
$\beta_1, \beta_2 > 0$. -/
theorem limRight_sub_limLeft_piecewiseLinearEDLM {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    limRight (piecewiseLinearEDLM β₁ β₂) (1 / 2) -
      limLeft (piecewiseLinearEDLM β₁ β₂) (1 / 2) = (β₁ + β₂ - 2) / 2 := by
  rw [limLeft_piecewiseLinearEDLM hβ₁, limRight_piecewiseLinearEDLM hβ₂]; ring

/-- For $1 < \beta_1 \le 2$ and $1 < \beta_2 \le 2$, `piecewiseLinearEDLM β₁ β₂` is a decreasing
Lorenz map with critical point $1 / 2$. -/
theorem isDecreasingLorenzMap_piecewiseLinearEDLM {β₁ β₂ : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2) :
    IsDecreasingLorenzMap (piecewiseLinearEDLM β₁ β₂) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_,
    piecewiseLinearEDLM_zero β₁ β₂, piecewiseLinearEDLM_one β₁ β₂, ?_⟩
  · intro x hx
    rcases lt_trichotomy x (1 / 2) with h | rfl | h
    · rw [piecewiseLinearEDLM_of_lt h]; exact ⟨by nlinarith, by nlinarith [hx.1]⟩
    · rw [piecewiseLinearEDLM_half]; norm_num
    · rw [piecewiseLinearEDLM_of_gt h]; exact ⟨by nlinarith [hx.2], by nlinarith⟩
  · have hEq : EqOn (piecewiseLinearEDLM β₁ β₂) (fun x : ℝ ↦ 1 - β₁ * x) (Ico 0 (1 / 2)) :=
      fun _ hx ↦ piecewiseLinearEDLM_of_lt hx.2
    exact ContinuousOn.congr (by fun_prop) hEq
  · intro x hx y hy hxy
    rw [piecewiseLinearEDLM_of_lt hx.2, piecewiseLinearEDLM_of_lt hy.2]; nlinarith
  · have hEq : EqOn (piecewiseLinearEDLM β₁ β₂) (fun x : ℝ ↦ β₂ * (1 - x)) (Ioc (1 / 2) 1) :=
      fun _ hx ↦ piecewiseLinearEDLM_of_gt hx.1
    exact ContinuousOn.congr (by fun_prop) hEq
  · intro x hx y hy hxy
    rw [piecewiseLinearEDLM_of_gt hx.1, piecewiseLinearEDLM_of_gt hy.1]; nlinarith
  · rw [limLeft_piecewiseLinearEDLM (by linarith), limRight_piecewiseLinearEDLM (by linarith)]
    linarith

private theorem affine_image_Ioo_neg_slope {m c p q : ℝ} (hm : m < 0) :
    (fun z : ℝ ↦ m * z + c) '' Ioo p q = Ioo (m * q + c) (m * p + c) := by
  ext w; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨z, ⟨hpz, hzq⟩, hzw⟩ ↦ ?_, fun ⟨hw1, hw2⟩ ↦ ?_⟩
  · subst hzw; exact ⟨by nlinarith, by nlinarith⟩
  · refine ⟨(w - c) / m, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff_of_neg hm]; linarith
    · rw [div_lt_iff_of_neg hm]; linarith
    · field_simp [hm.ne]; ring

private theorem piecewiseLinearEDLM_affine_iterate_of_avoid_half {β₁ β₂ u v : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    ∀ n : ℕ, (∀ j < n, ∀ y ∈ Ioo u v, (piecewiseLinearEDLM β₁ β₂)^[j] y ≠ 1 / 2) →
      ∃ α γ p q : ℝ,
        (min β₁ β₂) ^ n ≤ |α| ∧ 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ q - p = |α| * (v - u) ∧
          (∀ y ∈ Ioo u v, (piecewiseLinearEDLM β₁ β₂)^[n] y = α * y + γ) ∧
          (piecewiseLinearEDLM β₁ β₂)^[n] '' Ioo u v = Ioo p q
  | 0, _ =>
    ⟨1, 0, u, v, by simp, hu0, huv, hv1, by simp, fun y _ ↦ by simp, by simp⟩
  | n + 1, hno => by
    let f := piecewiseLinearEDLM β₁ β₂
    obtain ⟨α, γ, p, q, hα_ge, hp0, hpq, hq1, hlen, hform, himg⟩ :=
      piecewiseLinearEDLM_affine_iterate_of_avoid_half hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le hu0 huv hv1 n
        (fun j hj y hy ↦ hno j (Nat.lt_succ_of_lt hj) y hy)
    have hno_half : (1 / 2 : ℝ) ∉ Ioo p q := by
      intro hc
      rw [← himg] at hc
      obtain ⟨y, hy, hfy⟩ := hc
      exact hno n (Nat.lt_succ_self n) y hy hfy
    have hmin_gt : 1 < min β₁ β₂ := lt_min hβ₁_gt hβ₂_gt
    have hmin_pos : 0 ≤ min β₁ β₂ := by linarith
    rcases le_or_gt q (1 / 2) with hq_half | hq_gt
    · let α' := -β₁ * α
      let γ' := 1 - β₁ * γ
      let p' := 1 - β₁ * q
      let q' := 1 - β₁ * p
      have habs_α' : |α'| = β₁ * |α| := by
        dsimp [α']; rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
      have hα'_ge : (min β₁ β₂) ^ (n + 1) ≤ |α'| := by
        rw [pow_succ', habs_α']
        exact mul_le_mul (min_le_left _ _) hα_ge (pow_nonneg hmin_pos n) (by linarith)
      have hf_eq : EqOn f (fun z : ℝ ↦ -β₁ * z + 1) (Ioo p q) := fun z hz ↦ by
        dsimp [f]; rw [piecewiseLinearEDLM_of_lt (hz.2.trans_le hq_half)]; ring
      refine ⟨α', γ', p', q', hα'_ge, by dsimp [p']; nlinarith, by dsimp [p', q']; nlinarith,
        by dsimp [q']; nlinarith, by dsimp [p', q']; rw [habs_α', mul_assoc, ← hlen]; ring,
        fun y hy ↦ ?_, ?_⟩
      · have hfn_y : f^[n] y ∈ Ioo p q := himg ▸ mem_image_of_mem (f^[n]) hy
        rw [Function.iterate_succ_apply', piecewiseLinearEDLM_of_lt (hfn_y.2.trans_le hq_half),
          hform y hy]
        dsimp [α', γ']; ring
      · rw [Function.iterate_succ', image_comp, himg, image_congr hf_eq,
          affine_image_Ioo_neg_slope (by linarith)]
        dsimp [p', q']; congr 1 <;> ring
    · have hp_half : 1 / 2 ≤ p := not_lt.mp fun hlt ↦ hno_half ⟨hlt, hq_gt⟩
      let α' := -β₂ * α
      let γ' := β₂ * (1 - γ)
      let p' := β₂ * (1 - q)
      let q' := β₂ * (1 - p)
      have habs_α' : |α'| = β₂ * |α| := by
        dsimp [α']; rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
      have hα'_ge : (min β₁ β₂) ^ (n + 1) ≤ |α'| := by
        rw [pow_succ', habs_α']
        exact mul_le_mul (min_le_right _ _) hα_ge (pow_nonneg hmin_pos n) (by linarith)
      have hf_eq : EqOn f (fun z : ℝ ↦ -β₂ * z + β₂) (Ioo p q) := fun z hz ↦ by
        dsimp [f]; rw [piecewiseLinearEDLM_of_gt (hp_half.trans_lt hz.1)]; ring
      refine ⟨α', γ', p', q', hα'_ge, by dsimp [p']; nlinarith, by dsimp [p', q']; nlinarith,
        by dsimp [q']; nlinarith, by dsimp [p', q']; rw [habs_α', mul_assoc, ← hlen]; ring,
        fun y hy ↦ ?_, ?_⟩
      · have hfn_y : f^[n] y ∈ Ioo p q := himg ▸ mem_image_of_mem (f^[n]) hy
        rw [Function.iterate_succ_apply', piecewiseLinearEDLM_of_gt (hp_half.trans_lt hfn_y.1),
          hform y hy]
        dsimp [α', γ']; ring
      · rw [Function.iterate_succ', image_comp, himg, image_congr hf_eq,
          affine_image_Ioo_neg_slope (by linarith)]
        dsimp [p', q']; congr 1 <;> ring

/-- For $1 < \beta_1 \le 2$ and $1 < \beta_2 \le 2$, `piecewiseLinearEDLM β₁ β₂` is a topologically
expansive decreasing Lorenz map with critical point $1 / 2$. -/
theorem isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM {β₁ β₂ : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2) :
    IsExpansiveDecreasingLorenzMap (piecewiseLinearEDLM β₁ β₂) (1 / 2) := by
  let f := piecewiseLinearEDLM β₁ β₂
  refine isExpansiveDecreasingLorenzMap_iff_inter_Ioo.mpr
    ⟨isDecreasingLorenzMap_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le,
      fun u v hu0 huv hv1 ↦ ?_⟩
  by_contra hnone
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hnone
  have hno_all : ∀ n : ℕ, ∀ y ∈ Ioo u v, f^[n] y ≠ 1 / 2 := by
    intro n y hy heq
    classical
    have hex : ∃ m ≤ n, f^[m] y = 1 / 2 := ⟨n, le_rfl, heq⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    exact hnone y ⟨hy, mem_precriticalSet_iff.mpr
      ⟨m, ⟨hu0.trans hy.1.le, hy.2.le.trans hv1⟩,
        fun j hj hfj ↦ Nat.find_min hex hj ⟨hj.le.trans hm.1, hfj⟩, hm.2⟩⟩
  have hmin_gt : 1 < min β₁ β₂ := lt_min hβ₁_gt hβ₂_gt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (v - u)) hmin_gt
  obtain ⟨α, _, p, q, hα_ge, hp0, _, hq1, hlen, _, _⟩ :=
    piecewiseLinearEDLM_affine_iterate_of_avoid_half hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le hu0 huv hv1 N
      (fun j _ y hy ↦ hno_all j y hy)
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hgt2 : 2 < (min β₁ β₂) ^ N * (v - u) := (div_lt_iff₀ hvu_pos).mp hN
  have hle_len : (min β₁ β₂) ^ N * (v - u) ≤ q - p := by
    rw [hlen]; exact mul_le_mul_of_nonneg_right hα_ge hvu_pos.le
  linarith

/-- For $1 < \beta_1, \beta_2 \le 2$ and every hole $(a, b)$ strictly containing $1 / 2$
($a < 1 / 2 < b$), the survivor set $S_{f_{\beta_1, \beta_2}}(a, b)$ has Lebesgue measure zero. -/
theorem volume_survivorSet_piecewiseLinearEDLM_eq_zero {β₁ β₂ a b : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (hac : a < 1 / 2) (hcb : 1 / 2 < b) :
    MeasureTheory.volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b) = 0 := by
  have hf : IsExpansiveDecreasingLorenzMap (piecewiseLinearEDLM β₁ β₂) (1 / 2) :=
    isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le
  have hD : IsDecreasingLorenzMap (piecewiseLinearEDLM β₁ β₂) (1 / 2) := hf.isDecreasingLorenzMap
  have hab : a < b := hac.trans hcb
  have hcomp_eq : completedMap (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b =
      piecewiseLinearEDLM β₁ β₂ := by
    rw [completedMap_def, ite_eq_right (fun h ↦ hac.ne h.1), ite_eq_right (fun h ↦ hcb.ne h.2)]
  let δ := min (min (1 / 2 - a) (b - 1 / 2)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb)) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  by_contra hvol_ne
  have hS_closed : IsClosed (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b) :=
    hD.isClosed_survivorSet hac.le hcb.le
  have hS₀_ne :
      volume (Ioo (0 : ℝ) 1 ∩ survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b) ≠ 0 :=
    fun h0 ↦ hvol_ne <| by
      have hsub : survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ⊆
          (Ioo (0 : ℝ) 1 ∩ survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b) ∪
            ({0, 1} : Set ℝ) := by
        intro x hxS
        have hxIcc : x ∈ Icc 0 1 := by rw [survivorSet_def, ite_eq_left hab] at hxS; exact hxS.1
        rcases hxIcc.1.eq_or_lt with rfl | hx_pos
        · exact Or.inr (Or.inl rfl)
        · rcases hxIcc.2.eq_or_lt with rfl | hx_lt1
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨⟨hx_pos, hx_lt1⟩, hxS⟩
      exact measure_mono_null hsub
        (measure_union_null h0 (((countable_singleton (1 : ℝ)).insert 0).measure_zero volume))
  have hae_dens : ∀ᵐ x ∂volume.restrict (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b),
      ∀ {l : Filter ℝ} (w δf : ℝ → ℝ), Tendsto δf l (𝓝[>] 0) →
        (∀ᶠ j in l, x ∈ Metric.closedBall (w j) (0 * δf j)) →
        Tendsto (fun j ↦
          volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩
              Metric.closedBall (w j) (δf j)) /
            volume (Metric.closedBall (w j) (δf j))) l (𝓝 1) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ)
      (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b) 0] with x hx
    exact fun w δf h1 h2 ↦ hx w δf h1 h2
  have hae_mem : ∀ᵐ x ∂volume.restrict (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b),
      x ∈ survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b :=
    ae_restrict_mem hS_closed.measurableSet
  have hex_pt : ∃ x ∈ Ioo (0 : ℝ) 1 ∩ survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b,
      Tendsto (fun r : ℝ ↦
        volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) /
          volume (Metric.closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    by_contra hnone
    push Not at hnone
    have hae_comb := hae_mem.and hae_dens
    rw [ae_iff] at hae_comb
    have h0 : (volume.restrict (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b))
        (Ioo (0 : ℝ) 1) = 0 := by
      refine measure_mono_null ?_ hae_comb
      rintro x hxIoo ⟨hxS, hP⟩
      exact hnone x ⟨hxIoo, hxS⟩
        (hP (fun _ ↦ x) id tendsto_id (Eventually.of_forall fun _ ↦ by simp))
    rw [Measure.restrict_apply measurableSet_Ioo] at h0
    exact hS₀_ne h0
  obtain ⟨x, ⟨hxIoo, hxS⟩, htend⟩ := hex_pt
  let r₀ := min x (1 - x)
  have hr₀_pos : 0 < r₀ := lt_min hxIoo.1 (sub_pos.mpr hxIoo.2)
  have hbound_r : ∀ r ∈ Ioo (0 : ℝ) r₀,
      volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r) ≤ ENNReal.ofReal (1 - δ) := by
    intro r ⟨hr_pos, hr_lt⟩
    have hxr0 : 0 ≤ x - r := by have := min_le_left x (1 - x); linarith
    have hxr1 : x + r ≤ 1 := by have := min_le_right x (1 - x); linarith
    have hxr_lt : x - r < x + r := by linarith
    obtain ⟨z₀, hz₀J, hz₀C⟩ := hf.nonempty_Ioo_inter_precriticalSet hxr0 hxr_lt hxr1
    obtain ⟨k₀, hk₀⟩ := mem_precriticalSet_iff.mp hz₀C
    obtain ⟨n, ⟨y₀, hy₀J, hy₀_eq⟩, hno_before⟩ :
        ∃ n : ℕ, (∃ y ∈ Ioo (x - r) (x + r), (piecewiseLinearEDLM β₁ β₂)^[n] y = 1 / 2) ∧
          ∀ j < n, ∀ y ∈ Ioo (x - r) (x + r), (piecewiseLinearEDLM β₁ β₂)^[j] y ≠ 1 / 2 := by
      classical
      have hex_hit : ∃ n : ℕ, ∃ y ∈ Ioo (x - r) (x + r),
          (piecewiseLinearEDLM β₁ β₂)^[n] y = 1 / 2 := ⟨k₀, z₀, hz₀J, hk₀.2.2⟩
      exact ⟨Nat.find hex_hit, Nat.find_spec hex_hit,
        fun j hj y hy heq ↦ Nat.find_min hex_hit hj ⟨y, hy, heq⟩⟩
    obtain ⟨α, γ, p, q, hα_ge, hp0, _hpq, hq1, hlen, hform, himg⟩ :=
      piecewiseLinearEDLM_affine_iterate_of_avoid_half hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le
        hxr0 hxr_lt hxr1 n hno_before
    have hmin_gt : 1 < min β₁ β₂ := lt_min hβ₁_gt hβ₂_gt
    have hα_pos : 0 < |α| := (pow_pos (by linarith) n).trans_le hα_ge
    have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
    have hhalf_in_I : (1 / 2 : ℝ) ∈ Ioo p q := by
      rw [← himg]; exact ⟨y₀, hy₀J, hy₀_eq⟩
    have hx_in_J : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have hfnx_in_I : (piecewiseLinearEDLM β₁ β₂)^[n] x ∈ Ioo p q :=
      himg ▸ mem_image_of_mem _ hx_in_J
    have hfnx_not_H : (piecewiseLinearEDLM β₁ β₂)^[n] x ∉ Ioo a b := by
      have hxS' := hxS
      rw [survivorSet_def, ite_eq_left hab, hcomp_eq] at hxS'; exact hxS'.2 n
    obtain ⟨uH, vH, huH_p, huvH, hvH_q, hH_sub, hH_len⟩ :
        ∃ uH vH : ℝ, p ≤ uH ∧ uH < vH ∧ vH ≤ q ∧ Ioo uH vH ⊆ Ioo a b ∧ δ ≤ vH - uH := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hfnx_not_H
      rcases hfnx_not_H with hle_a | hge_b
      · refine ⟨a, 1 / 2, hfnx_in_I.1.le.trans hle_a, hac, hhalf_in_I.2.le,
          Ioo_subset_Ioo_right hcb.le, (min_le_left _ _).trans (min_le_left _ _)⟩
      · refine ⟨1 / 2, b, hhalf_in_I.1.le, hcb, hge_b.trans hfnx_in_I.2.le,
          Ioo_subset_Ioo_left hac.le, (min_le_left _ _).trans (min_le_right _ _)⟩
    have h2r_eq : x + r - (x - r) = 2 * r := by ring
    rw [h2r_eq] at hlen
    have hlen_le1 : |α| * (2 * r) ≤ 1 := by linarith
    let J' : Set ℝ := (fun w : ℝ ↦ (w - γ) / α) '' Ioo uH vH
    have hJ'_meas_vol : MeasurableSet J' ∧ volume J' = ENNReal.ofReal ((vH - uH) / |α|) := by
      rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos'
      · have hJ'_eq : J' = Ioo ((vH - γ) / α) ((uH - γ) / α) := by
          have heq_fn : (fun w : ℝ ↦ (w - γ) / α) = fun w ↦ α⁻¹ * w + (-γ / α) := by
            ext w; ring
          dsimp only [J']
          rw [heq_fn, affine_image_Ioo_neg_slope (inv_lt_zero.mpr hα_neg)]
          congr 1 <;> ring
        rw [hJ'_eq, Real.volume_Ioo, abs_of_neg hα_neg]
        refine ⟨measurableSet_Ioo, congrArg ENNReal.ofReal ?_⟩
        field_simp [hα_neg.ne]; ring
      · have hJ'_eq : J' = Ioo ((uH - γ) / α) ((vH - γ) / α) := by
          ext y; simp only [J', mem_image, mem_Ioo]
          refine ⟨fun ⟨w, ⟨hw1, hw2⟩, hwy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
          · subst hwy
            exact ⟨div_lt_div_of_pos_right (by linarith) hα_pos',
              div_lt_div_of_pos_right (by linarith) hα_pos'⟩
          · exact ⟨α * y + γ,
              ⟨by linarith [(div_lt_iff₀' hα_pos').mp hy1],
                by linarith [(lt_div_iff₀' hα_pos').mp hy2]⟩,
              by field_simp [hα_pos'.ne']; ring⟩
        rw [hJ'_eq, Real.volume_Ioo, abs_of_pos hα_pos']
        exact ⟨measurableSet_Ioo, congrArg ENNReal.ofReal (by ring)⟩
    have hJ'_sub : J' ⊆ Metric.closedBall x r \
        survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b := by
      rintro y ⟨w, hw, rfl⟩
      have hw_pq : w ∈ Ioo p q := ⟨huH_p.trans_lt hw.1, hw.2.trans_le hvH_q⟩
      rw [← himg] at hw_pq
      obtain ⟨y₁, hy₁_J, hy₁_eq⟩ := hw_pq
      have hy_eq : (w - γ) / α = y₁ := by
        rw [← hy₁_eq, hform y₁ hy₁_J]; field_simp [hα_ne]; ring
      dsimp only
      rw [hy_eq]
      refine ⟨?_, fun hy₁S ↦ ?_⟩
      · rw [Real.closedBall_eq_Icc]; exact ⟨hy₁_J.1.le, hy₁_J.2.le⟩
      · rw [survivorSet_def, ite_eq_left hab, hcomp_eq] at hy₁S
        exact hy₁S.2 n (hy₁_eq ▸ hH_sub hw)
    have hlenJ_ge : δ * (2 * r) ≤ (vH - uH) / |α| := by
      rw [le_div_iff₀ hα_pos]
      calc δ * (2 * r) * |α| = δ * (|α| * (2 * r)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hlen_le1 hδ_pos.le
        _ = δ := mul_one δ
        _ ≤ vH - uH := hH_len
    have hdisj : Disjoint
        (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) J' :=
      disjoint_left.mpr fun _ hy hyJ' ↦ (hJ'_sub hyJ').2 hy.1
    have hunion_sub :
        (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) ∪ J' ⊆
          Metric.closedBall x r :=
      union_subset inter_subset_right fun _ hyJ' ↦ (hJ'_sub hyJ').1
    have hadd_le :
        volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) +
          ENNReal.ofReal (δ * (2 * r)) ≤
          ENNReal.ofReal ((1 - δ) * (2 * r)) + ENNReal.ofReal (δ * (2 * r)) := by
      calc volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) +
              ENNReal.ofReal (δ * (2 * r))
          ≤ volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) +
              volume J' := by
            gcongr; rw [hJ'_meas_vol.2]; exact ENNReal.ofReal_le_ofReal hlenJ_ge
        _ = volume ((survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩
              Metric.closedBall x r) ∪ J') := (measure_union hdisj hJ'_meas_vol.1).symm
        _ ≤ volume (Metric.closedBall x r) := measure_mono hunion_sub
        _ = ENNReal.ofReal (2 * r) := Real.volume_closedBall x r
        _ = ENNReal.ofReal ((1 - δ) * (2 * r)) + ENNReal.ofReal (δ * (2 * r)) := by
            rw [← ENNReal.ofReal_add (by nlinarith) (by positivity)]
            congr 1; ring
    have hvol_num :
        volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) ≤
          ENNReal.ofReal ((1 - δ) * (2 * r)) :=
      (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd_le
    have hden_eq : volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) :=
      Real.volume_closedBall x r
    have hden_ne0 : ENNReal.ofReal (2 * r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [hden_eq]
    calc volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) /
            ENNReal.ofReal (2 * r)
        ≤ ENNReal.ofReal ((1 - δ) * (2 * r)) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right hvol_num _
      _ = (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (2 * r)) / ENNReal.ofReal (2 * r) := by
          rw [ENNReal.ofReal_mul (by linarith)]
      _ = ENNReal.ofReal (1 - δ) := ENNReal.mul_div_cancel_right hden_ne0 ENNReal.ofReal_ne_top
  have h1_gt : ENNReal.ofReal (1 - δ) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev_gt := htend.eventually (Ioi_mem_nhds h1_gt)
  have hev_le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r) ≤ ENNReal.ofReal (1 - δ) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr using hbound_r r hr
  obtain ⟨r, hr_gt, hr_le⟩ := (hev_gt.and hev_le).exists
  exact not_lt_of_ge hr_le hr_gt

/-- General strict-left-endpoint parameter-pullback inclusion for any expansive decreasing Lorenz
map: when $0 < a < c$, every $b \in [c, 1)$ with $\Phi_f(b) \in E_{-2}(\pi_{-2}(\tau_f(a-)))$
either equals $c$ or belongs to $S_f(a, c + (1 - c) / (N + 2))$ for some $N \in \mathbb{N}$. -/
theorem IsExpansiveDecreasingLorenzMap.preimage_paramTransfer_bifurcation_subset
    {f : ℝ → ℝ} {c a : ℝ} (hf : IsExpansiveDecreasingLorenzMap f c)
    (ha0 : 0 < a) (hac : a < c) :
    {b ∈ Ico c 1 |
      paramTransfer f c b ∈ negDoublingBifurcationSet (piNegTwo (lowerItinerary f c a))} ⊆
      {c} ∪ ⋃ N : ℕ, survivorSet f c a (c + (1 - c) / ((N : ℝ) + 2)) := by
  let hD := hf.isDecreasingLorenzMap
  have ha : a ∈ Ioc 0 c := ⟨ha0, hac.le⟩
  rintro b ⟨hb, hε_bif⟩
  rcases hb.1.eq_or_lt with hcb_eq | hcb
  · exact Or.inl hcb_eq.symm
  · right
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let m := piNegTwo ba
    let ε := paramTransfer f c b
    obtain ⟨hba0, hbb0, _, _, _, _, _, _, _, hm_pos, hm_half, _, hε_lt1, hac_imp, hcb_imp, _⟩ :=
      hf.twoHoles_bounds ha hb
    have hm_lt_half : m < 1 / 2 := (hac_imp hac).2
    have hε_gt_half : 1 / 2 < ε := (hcb_imp hcb).2
    have hm_lt_ε : m < ε := hm_lt_half.trans hε_gt_half
    rw [negDoublingBifurcationSet_eq_self_survivorSet hm_half] at hε_bif
    have hε_surv : ε ∈ survivorSet negDoublingMap (1 / 2) m ε := hε_bif.2
    have hε_notC : ε ∉ precriticalSet negDoublingMap (1 / 2) := fun hC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hC
      have hiter_eq := iterate_completedMap_eq_of_forall_ne m ε ε hk.2.1
      rw [survivorSet_def, ite_eq_left hm_lt_ε] at hε_surv
      exact hε_surv.2 k (hiter_eq ▸ hk.2.2 ▸ ⟨hm_lt_half, hε_gt_half⟩)
    obtain ⟨_, hit_ε, _⟩ :=
      forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet (u := bb) hε_notC
    have hcomp_it_ε : completedItinerary negDoublingMap (1 / 2) m ε ε = bb :=
      (isDecreasingLorenzMap_negDoublingMap.completedItinerary_eq_itinerary_of_notMem_precriticalSet
        m ε ⟨piNegTwo_mem_Icc bb, hε_notC⟩).trans hit_ε
    have hbb_sub2 : bb ∈ completedSubshift negDoublingMap (1 / 2) m ε :=
      ⟨ε, hε_surv, hcomp_it_ε⟩
    have hbb_om : bb ∈ omegaSpace ba bb := by
      change bb ∈ completedSubshift negDoublingMap (1 / 2) (piNegTwo ba) (piNegTwo bb) at hbb_sub2
      rwa [(negDoubling_completedSubshift_and_entropy_of_lt hba0 hbb0 hm_lt_ε).2.2
        ⟨hm_lt_half, hε_gt_half⟩] at hbb_sub2
    have hbb_subf : bb ∈ completedSubshift f c a b := by
      rwa [hf.completedSubshift_eq_omegaSpace ha0 hac hcb hb.2]
    obtain ⟨x, hxS, hx_it⟩ := hbb_subf
    have hab : a < b := hac.trans hcb
    have hxIcc : x ∈ Icc 0 1 := by rw [survivorSet_def, ite_eq_left hab] at hxS; exact hxS.1
    have hx_notC : x ∉ precriticalSet f c := fun hxC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hxC
      have hiter_eq := iterate_completedMap_eq_of_forall_ne a b x hk.2.1
      rw [survivorSet_def, ite_eq_left hab] at hxS
      exact hxS.2 k (hiter_eq ▸ hk.2.2 ▸ ⟨hac, hcb⟩)
    have hxc : x ∈ Icc 0 1 \ precriticalSet f c := ⟨hxIcc, hx_notC⟩
    have hit_x : itinerary f c x = bb :=
      (hD.completedItinerary_eq_itinerary_of_notMem_precriticalSet a b hxc).symm.trans hx_it
    have hbIcc : b ∈ Icc 0 1 := ⟨hD.c_pos.le.trans hb.1, hb.2.le⟩
    have hxb : x = b := by
      rcases lt_trichotomy x b with hlt | rfl | hgt
      · exfalso
        have hlt_it := altLt_of_altLt_of_altLe (hf.altLt_upper_lower_of_lt hxIcc hbIcc hlt)
          (hD.altLe_lower_upper hbIcc)
        rw [hD.upperItinerary_eq_itinerary hxc, hit_x] at hlt_it
        exact altLt_irrefl bb hlt_it
      · rfl
      · exfalso
        have hgt_it := hf.altLt_upper_lower_of_lt hbIcc hxIcc hgt
        rw [hD.lowerItinerary_eq_itinerary hxc, hit_x] at hgt_it
        exact altLt_irrefl bb hgt_it
    subst x
    have hgap : 0 < b - c := sub_pos.mpr hcb
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - c) / (b - c))
    let dN := c + (1 - c) / ((N : ℝ) + 2)
    have hdN_gt : c < dN := by
      dsimp [dN]; linarith [div_pos (sub_pos.mpr hD.c_lt_one) (by positivity : (0 : ℝ) < N + 2)]
    have hdN_lt_b : dN < b := by
      have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h1 : (1 - c) / ((N : ℝ) + 2) < b - c := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 - c < (N : ℝ) * (b - c) := (div_lt_iff₀ hgap).mp hN
        nlinarith
      dsimp [dN]; linarith
    exact mem_iUnion.mpr ⟨N, survivorSet_anti_right f hdN_gt.le hdN_lt_b.le hxS⟩

/-- Parameter-pullback inclusion for the piecewise-linear EDLM family $f_{\beta_1, \beta_2}$ when
$1 < \beta_1, \beta_2 \le 2$ and $0 < a < 1 / 2$:
$\Phi_f^{-1}(E_{-2}(m)) \subseteq \{1 / 2\} \cup \bigcup_{N \in \mathbb{N}}
S_f(a, 1 / 2 + 1 / (2(N + 2)))$. -/
theorem preimage_paramTransfer_piecewiseLinearEDLM_subset {β₁ β₂ a : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (ha0 : 0 < a) (hac : a < 1 / 2) :
    {b ∈ Ico (1 / 2) 1 |
      paramTransfer (piecewiseLinearEDLM β₁ β₂) (1 / 2) b ∈
        negDoublingBifurcationSet
          (piNegTwo (lowerItinerary (piecewiseLinearEDLM β₁ β₂) (1 / 2) a))} ⊆
      {1 / 2} ∪
        ⋃ N : ℕ, survivorSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a
          (1 / 2 + 1 / (2 * ((N : ℝ) + 2))) := by
  have hsub := (isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM
    hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le).preimage_paramTransfer_bifurcation_subset ha0 hac
  refine hsub.trans (union_subset_union_right _ (iUnion_mono fun N ↦ ?_))
  have hpos : ((N : ℝ) + 2) ≠ 0 := by positivity
  have heq : (1 / 2 : ℝ) + (1 - 1 / 2) / ((N : ℝ) + 2) = 1 / 2 + 1 / (2 * ((N : ℝ) + 2)) := by
    field_simp [hpos]; ring
  rw [heq]

/-- Verification of `PullbackNullCondition` `(P)` for `piecewiseLinearEDLM β₁ β₂` at every left
endpoint $0 < a < 1 / 2$ when $1 < \beta_1, \beta_2 \le 2$. -/
theorem pullbackNullCondition_piecewiseLinearEDLM {β₁ β₂ a : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (ha0 : 0 < a) (hac : a < 1 / 2) :
    PullbackNullCondition (piecewiseLinearEDLM β₁ β₂) (1 / 2) a := by
  rw [pullbackNullCondition_iff]
  refine measure_mono_null
    (preimage_paramTransfer_piecewiseLinearEDLM_subset hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le ha0 hac) ?_
  refine measure_union_null Real.volume_singleton (measure_iUnion_null fun N ↦ ?_)
  have hd_gt : (1 / 2 : ℝ) < 1 / 2 + 1 / (2 * ((N : ℝ) + 2)) := by
    linarith [show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 2)) by positivity]
  exact volume_survivorSet_piecewiseLinearEDLM_eq_zero hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le hac hd_gt

/-- For $1 < \beta_1, \beta_2 \le 2$ and $0 < a < 1 / 2$, the geometric bifurcation set
$E_{f_{\beta_1, \beta_2}}(a)$ has Lebesgue measure zero. -/
theorem volume_geomBifurcationSet_piecewiseLinearEDLM_eq_zero {β₁ β₂ a : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (ha0 : 0 < a) (hac : a < 1 / 2) :
    MeasureTheory.volume
      (geomBifurcationSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a) = 0 :=
  (isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM
    hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le).volume_geomBifurcationSet_eq_zero_of_pullbackNull
    ⟨ha0, hac.le⟩
    (pullbackNullCondition_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le ha0 hac)

/-- For $1 < \beta_1, \beta_2 \le 2$ and $0 < a < 1 / 2$, the geometric entropy bifurcation set
$B_{f_{\beta_1, \beta_2}}(a)$ has Lebesgue measure zero. -/
theorem volume_geomEntropyBifurcationSet_piecewiseLinearEDLM_eq_zero {β₁ β₂ a : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (ha0 : 0 < a) (hac : a < 1 / 2) :
    MeasureTheory.volume
      (geomEntropyBifurcationSet (piecewiseLinearEDLM β₁ β₂) (1 / 2) a) = 0 :=
  (isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM
    hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le).volume_geomEntropyBifurcationSet_eq_zero_of_pullbackNull
    ⟨ha0, hac.le⟩
    (pullbackNullCondition_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le ha0 hac)

/-! ### 2. Unit-interval reflection symmetry $\widehat{f} = R \circ f \circ R$ -/

/-- Unit-interval orientation-reversing reflection $R(x) = 1 - x$. -/
def unitReflect (x : ℝ) : ℝ := 1 - x

theorem unitReflect_def (x : ℝ) : unitReflect x = 1 - x := rfl

@[simp, grind =] theorem unitReflect_apply (x : ℝ) : unitReflect x = 1 - x := rfl

/-- `unitReflect` is an involution: $R(R(x)) = x$. -/
theorem unitReflect_unitReflect (x : ℝ) : unitReflect (unitReflect x) = x := by
  simp [unitReflect]

/-- `Function.Involutive` witness for `unitReflect`. -/
theorem involutive_unitReflect : Function.Involutive unitReflect := unitReflect_unitReflect

/-- `unitReflect` is an isometry of $\mathbb{R}$. -/
theorem isometry_unitReflect : Isometry unitReflect := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, unitReflect_apply, unitReflect_apply,
    show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]

/-- `unitReflect` is uniformly continuous on $\mathbb{R}$. -/
theorem uniformContinuous_unitReflect : UniformContinuous unitReflect :=
  isometry_unitReflect.uniformContinuous

/-- `unitReflect` is continuous on $\mathbb{R}$. -/
theorem continuous_unitReflect : Continuous unitReflect :=
  isometry_unitReflect.continuous

/-- Reflected interval map $\widehat{f}(x) = 1 - f(1 - x) = (R \circ f \circ R)(x)$. -/
def reflectedDLM (f : ℝ → ℝ) (x : ℝ) : ℝ := 1 - f (1 - x)

theorem reflectedDLM_def (f : ℝ → ℝ) (x : ℝ) : reflectedDLM f x = 1 - f (1 - x) := rfl

@[simp, grind =] theorem reflectedDLM_apply (f : ℝ → ℝ) (x : ℝ) :
    reflectedDLM f x = 1 - f (1 - x) := rfl

/-- Composition form `reflectedDLM f = unitReflect ∘ f ∘ unitReflect`. -/
theorem reflectedDLM_eq_comp (f : ℝ → ℝ) :
    reflectedDLM f = unitReflect ∘ f ∘ unitReflect := rfl

/-- `reflectedDLM` is involutive: $\widehat{\widehat{f}} = f$. -/
@[simp] theorem reflectedDLM_reflectedDLM (f : ℝ → ℝ) :
    reflectedDLM (reflectedDLM f) = f := by
  ext x; simp [reflectedDLM]

/-- `unitReflect` conjugates $f$ to `reflectedDLM f`. -/
theorem semiconj_unitReflect_reflectedDLM (f : ℝ → ℝ) :
    Semiconj unitReflect f (reflectedDLM f) := by
  intro x; simp [unitReflect, reflectedDLM]

/-- Iterates of `reflectedDLM f` satisfy $\widehat{f}^n(1 - x) = 1 - f^n(x)$. -/
theorem iterate_reflectedDLM_unitReflect (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (reflectedDLM f)^[n] (1 - x) = 1 - f^[n] x :=
  ((semiconj_unitReflect_reflectedDLM f).iterate_right n x).symm

private def symFlip : Sym → Sym
  | .one => .two
  | .two => .one

private theorem symFlip_symFlip (s : Sym) : symFlip (symFlip s) = s := by
  cases s <;> rfl

private def seqFlip (u : ℕ → Sym) (n : ℕ) : Sym := symFlip (u n)

private theorem seqFlip_seqFlip (u : ℕ → Sym) : seqFlip (seqFlip u) = u := by
  ext n; exact symFlip_symFlip (u n)

private theorem semiconj_seqFlip_shift : Semiconj seqFlip (shift 1) (shift 1) := by
  intro u; ext n; rfl

private theorem uniformContinuous_seqFlip : UniformContinuous seqFlip :=
  CompactSpace.uniformContinuous_of_continuous
    (continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n))

private theorem image_unitReflect_Ico_right (c : ℝ) :
    unitReflect '' Ioc c 1 = Ico 0 (1 - c) := by
  ext x; simp only [mem_image, mem_Ioc, mem_Ico, unitReflect_apply]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩

private theorem image_unitReflect_Ioc_left (c : ℝ) :
    unitReflect '' Ico 0 c = Ioc (1 - c) 1 := by
  ext x; simp only [mem_image, mem_Ico, mem_Ioc, unitReflect_apply]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Left critical limit of $\widehat{f}$ at $1 - c$ equals $1 - f(c+)$. -/
theorem limLeft_reflectedDLM (hf : IsDecreasingLorenzMap f c) :
    limLeft (reflectedDLM f) (1 - c) = 1 - limRight f c := by
  have himg : reflectedDLM f '' Ico 0 (1 - c) = unitReflect '' (f '' Ioc c 1) := by
    rw [← image_unitReflect_Ico_right, ← image_comp, ← image_comp]
    congr 1; ext x; simp [reflectedDLM, unitReflect]
  have hne : (f '' Ioc c 1).Nonempty := ⟨f 1, mem_image_of_mem f ⟨hf.c_lt_one, le_rfl⟩⟩
  have hbddA : BddAbove (f '' Ioc c 1) := ⟨1, by
    rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hf.c_pos.le.trans hx.1.le, hx.2⟩).2⟩
  have hbddB : BddBelow (unitReflect '' (f '' Ioc c 1)) := ⟨0, by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have := (hf.mapsTo ⟨hf.c_pos.le.trans hx.1.le, hx.2⟩).2
    simp only [unitReflect_apply]; linarith⟩
  rw [limLeft_def, limRight_def, himg]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hy_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup (f '' Ioc c 1)) hε)
    have hle := csInf_le hbddB (mem_image_of_mem unitReflect hy)
    simp only [unitReflect_apply] at hle; linarith
  · refine le_csInf (hne.image unitReflect) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle := le_csSup hbddA hy
    simp only [unitReflect_apply]; linarith

/-- Right critical limit of $\widehat{f}$ at $1 - c$ equals $1 - f(c-)$. -/
theorem limRight_reflectedDLM (hf : IsDecreasingLorenzMap f c) :
    limRight (reflectedDLM f) (1 - c) = 1 - limLeft f c := by
  have himg : reflectedDLM f '' Ioc (1 - c) 1 = unitReflect '' (f '' Ico 0 c) := by
    rw [← image_unitReflect_Ioc_left, ← image_comp, ← image_comp]
    congr 1; ext x; simp [reflectedDLM, unitReflect]
  have hne : (f '' Ico 0 c).Nonempty := ⟨f 0, mem_image_of_mem f ⟨le_rfl, hf.c_pos⟩⟩
  have hbddB : BddBelow (f '' Ico 0 c) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hx.1, hx.2.le.trans hf.c_lt_one.le⟩).1⟩
  have hbddA : BddAbove (unitReflect '' (f '' Ico 0 c)) := ⟨1, by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have := (hf.mapsTo ⟨hx.1, hx.2.le.trans hf.c_lt_one.le⟩).1
    simp only [unitReflect_apply]; linarith⟩
  rw [limRight_def, limLeft_def, himg]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image unitReflect) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle := csInf_le hbddB hy
    simp only [unitReflect_apply]; linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    have hle := le_csSup hbddA (mem_image_of_mem unitReflect hy)
    simp only [unitReflect_apply] at hle; linarith

/-- If $f$ is a decreasing Lorenz map with critical point $c$, then
$\widehat{f} = R \circ f \circ R$ is a decreasing Lorenz map with critical point $1 - c$. -/
theorem reflected (hf : IsDecreasingLorenzMap f c) :
    IsDecreasingLorenzMap (reflectedDLM f) (1 - c) := by
  refine ⟨⟨sub_pos.mpr hf.c_lt_one, sub_lt_self 1 hf.c_pos⟩, ?_, ?_, ?_, ?_, ?_,
    by simp [reflectedDLM, hf.map_one], by simp [reflectedDLM, hf.map_zero], ?_⟩
  · intro x hx
    have h1x : 1 - x ∈ Icc 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hfx := hf.mapsTo h1x
    exact ⟨by simp only [reflectedDLM_apply]; linarith [hfx.2],
      by simp only [reflectedDLM_apply]; linarith [hfx.1]⟩
  · rw [reflectedDLM_eq_comp]
    refine continuous_unitReflect.comp_continuousOn (hf.continuousOn_right.comp
      continuous_unitReflect.continuousOn fun x hx ↦ ?_)
    exact ⟨by simp only [unitReflect_apply]; linarith [hx.2],
      by simp only [unitReflect_apply]; linarith [hx.1]⟩
  · intro x hx y hy hxy
    have h1y : 1 - y ∈ Ioc c 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1x : 1 - x ∈ Ioc c 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hlt := hf.strictAntiOn_right h1y h1x (by linarith)
    simp only [reflectedDLM_apply]; linarith
  · rw [reflectedDLM_eq_comp]
    refine continuous_unitReflect.comp_continuousOn (hf.continuousOn_left.comp
      continuous_unitReflect.continuousOn fun x hx ↦ ?_)
    exact ⟨by simp only [unitReflect_apply]; linarith [hx.2],
      by simp only [unitReflect_apply]; linarith [hx.1]⟩
  · intro x hx y hy hxy
    have h1y : 1 - y ∈ Ico 0 c := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1x : 1 - x ∈ Ico 0 c := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hlt := hf.strictAntiOn_left h1y h1x (by linarith)
    simp only [reflectedDLM_apply]; linarith
  · rw [hf.limLeft_reflectedDLM, hf.limRight_reflectedDLM]
    linarith [hf.limLeft_lt_limRight]

end IsDecreasingLorenzMap

/-- Precritical levels reflect via $C_k(\widehat{f}) = R(C_k(f))$. -/
theorem precriticalLevel_reflectedDLM (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    precriticalLevel (reflectedDLM f) (1 - c) k = unitReflect '' precriticalLevel f c k := by
  ext y; simp only [mem_precriticalLevel_iff, mem_image, unitReflect_apply]
  refine ⟨fun ⟨hy01, hne, heq⟩ ↦ ⟨1 - y, ⟨⟨by linarith [hy01.2], by linarith [hy01.1]⟩,
    fun j hj hfj ↦ hne j hj ?_, ?_⟩, by ring⟩,
    fun ⟨x, ⟨hx01, hne, heq⟩, hxy⟩ ↦ ?_⟩
  · have h := iterate_reflectedDLM_unitReflect f j (1 - y)
    rw [show 1 - (1 - y) = y by ring, hfj] at h; exact h
  · have h := iterate_reflectedDLM_unitReflect f k (1 - y)
    rw [show 1 - (1 - y) = y by ring, heq] at h; linarith
  · subst hxy
    refine ⟨⟨by linarith [hx01.2], by linarith [hx01.1]⟩, fun j hj hfj ↦ hne j hj ?_, ?_⟩
    · have h := iterate_reflectedDLM_unitReflect f j x
      linarith
    · rw [iterate_reflectedDLM_unitReflect, heq]

/-- Precritical sets reflect via $C(\widehat{f}) = R(C(f))$. -/
theorem precriticalSet_reflectedDLM (f : ℝ → ℝ) (c : ℝ) :
    precriticalSet (reflectedDLM f) (1 - c) = unitReflect '' precriticalSet f c := by
  rw [precriticalSet_def, precriticalSet_def, image_iUnion]
  exact iUnion_congr fun k ↦ precriticalLevel_reflectedDLM f c k

/-- If $f$ is a topologically expansive decreasing Lorenz map with critical point $c$, then
$\widehat{f} = R \circ f \circ R$ is a topologically expansive decreasing Lorenz map with critical
point $1 - c$. -/
theorem IsExpansiveDecreasingLorenzMap.reflected {f : ℝ → ℝ} {c : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c) :
    IsExpansiveDecreasingLorenzMap (reflectedDLM f) (1 - c) := by
  refine ⟨hf.isDecreasingLorenzMap.reflected, fun y hy ↦ ?_⟩
  rw [precriticalSet_reflectedDLM, Metric.mem_closure_iff]
  intro ε hε
  have h1y : 1 - y ∈ Icc 0 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨z, hzC, hdist⟩ :=
    Metric.mem_closure_iff.mp (hf.Icc_subset_closure_precriticalSet h1y) ε hε
  refine ⟨1 - z, mem_image_of_mem unitReflect hzC, ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rwa [show y - (1 - z) = -(1 - y - z) by ring, abs_neg]

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private theorem itinerary_reflectedDLM_of_notMem_precriticalSet (hf : IsDecreasingLorenzMap f c)
    {x : ℝ} (hx : x ∈ Icc 0 1 \ precriticalSet f c) :
    itinerary (reflectedDLM f) (1 - c) (1 - x) = seqFlip (itinerary f c x) := by
  ext n
  obtain ⟨_, _, hne⟩ := hf.iterate_completedMap_eq_of_notMem_precriticalSet c c hx n
  rw [itinerary_apply, seqFlip, itinerary_apply, iterate_reflectedDLM_unitReflect]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right (by linarith)]; rfl
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left (by linarith)]; rfl

private theorem lower_upper_itinerary_reflectedDLM (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    lowerItinerary (reflectedDLM f) (1 - c) (1 - x) = seqFlip (upperItinerary f c x) ∧
      upperItinerary (reflectedDLM f) (1 - c) (1 - x) = seqFlip (lowerItinerary f c x) := by
  have hseq_cont : Continuous seqFlip := uniformContinuous_seqFlip.continuous
  refine ⟨?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hx_lt1
    · rw [sub_self, hf.reflected.lowerItinerary_zero, hf.upperItinerary_one]
      ext i
      rcases Nat.even_or_odd i with he | ho
      · rw [eZero_of_even he, seqFlip, eOne_of_even he]; rfl
      · rw [eZero_of_odd ho, seqFlip, eOne_of_odd ho]; rfl
    · have hpos : 0 < 1 - x := sub_pos.mpr hx_lt1
      ext i
      have htendL := ((continuous_apply i).tendsto _).comp
        (hf.reflected.tendsto_itinerary_nhdsLT ⟨hpos, by linarith [hx.1]⟩)
      have htendR := ((continuous_apply i).tendsto _).comp
        (hseq_cont.continuousAt.tendsto.comp (hf.tendsto_itinerary_nhdsGT ⟨hx.1, hx_lt1⟩))
      obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hpos).mp
        (htendL ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      obtain ⟨u₂, hu₂, hsub₂⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt1).mp
        (htendR ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      rw [mem_Iio] at hu₁; rw [mem_Ioi] at hu₂
      let v := min (min (1 - u₁) u₂) 1
      have hxv : x < v := lt_min (lt_min (by linarith) hu₂) hx_lt1
      obtain ⟨z, hzIoo, hz_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hxv
      have hz_le1 : z ≤ 1 := hzIoo.2.le.trans (min_le_right _ _)
      have hz_in : z ∈ Icc 0 1 \ precriticalSet f c := ⟨⟨hx.1.trans hzIoo.1.le, hz_le1⟩, hz_not⟩
      have h1z_in : 1 - z ∈ Ioo u₁ (1 - x) := by
        have h1 : z < 1 - u₁ :=
          hzIoo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        exact ⟨by linarith, by linarith [hzIoo.1]⟩
      have hz_in₂ : z ∈ Ioo x u₂ :=
        ⟨hzIoo.1, hzIoo.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hvalL := hsub₁ h1z_in
      have hvalR := hsub₂ hz_in₂
      simp only [Function.comp_apply, mem_preimage, mem_singleton_iff] at hvalL hvalR
      rw [hf.itinerary_reflectedDLM_of_notMem_precriticalSet hz_in] at hvalL
      exact hvalL.symm.trans hvalR
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [sub_zero, hf.reflected.upperItinerary_one, hf.lowerItinerary_zero]
      ext i
      rcases Nat.even_or_odd i with he | ho
      · rw [eOne_of_even he, seqFlip, eZero_of_even he]; rfl
      · rw [eOne_of_odd ho, seqFlip, eZero_of_odd ho]; rfl
    · have hlt1 : 1 - x < 1 := sub_lt_self 1 hx_pos
      ext i
      have htendL := ((continuous_apply i).tendsto _).comp
        (hf.reflected.tendsto_itinerary_nhdsGT ⟨by linarith [hx.2], hlt1⟩)
      have htendR := ((continuous_apply i).tendsto _).comp
        (hseq_cont.continuousAt.tendsto.comp (hf.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.2⟩))
      obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt1).mp
        (htendL ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      obtain ⟨u₂, hu₂, hsub₂⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp
        (htendR ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      rw [mem_Ioi] at hu₁; rw [mem_Iio] at hu₂
      let u := max (max (1 - u₁) u₂) 0
      have hux : u < x := max_lt (max_lt (by linarith) hu₂) hx_pos
      obtain ⟨z, hzIoo, hz_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hux
      have hz0 : 0 ≤ z := (le_max_right _ _).trans hzIoo.1.le
      have hz_in : z ∈ Icc 0 1 \ precriticalSet f c := ⟨⟨hz0, hzIoo.2.le.trans hx.2⟩, hz_not⟩
      have h1z_in : 1 - z ∈ Ioo (1 - x) u₁ := by
        have h1 : 1 - u₁ < z :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hzIoo.1
        exact ⟨by linarith [hzIoo.2], by linarith⟩
      have hz_in₂ : z ∈ Ioo u₂ x :=
        ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt hzIoo.1, hzIoo.2⟩
      have hvalL := hsub₁ h1z_in
      have hvalR := hsub₂ hz_in₂
      simp only [Function.comp_apply, mem_preimage, mem_singleton_iff] at hvalL hvalR
      rw [hf.itinerary_reflectedDLM_of_notMem_precriticalSet hz_in] at hvalL
      exact hvalL.symm.trans hvalR

/-- Full topological entropy is preserved under reflection:
$h_{\mathrm{top}}(\widehat{f}) = h_{\mathrm{top}}(f)$. -/
theorem dlmEntropy_reflectedDLM (hf : IsDecreasingLorenzMap f c) :
    dlmEntropy (reflectedDLM f) (1 - c) = dlmEntropy f c := by
  have hsp : kneadingSpace (reflectedDLM f) (1 - c) = seqFlip '' kneadingSpace f c := by
    ext ω; simp only [mem_kneadingSpace_iff, mem_image]
    refine ⟨fun ⟨y, hy01, hω⟩ ↦ ?_, fun ⟨u, ⟨x, hx01, hu⟩, hω⟩ ↦ ?_⟩
    · have h1y : 1 - y ∈ Icc 0 1 := ⟨by linarith [hy01.2], by linarith [hy01.1]⟩
      obtain ⟨hL, hU⟩ := hf.lower_upper_itinerary_reflectedDLM h1y
      rw [show 1 - (1 - y) = y by ring] at hL hU
      exact hω.elim (fun h ↦ ⟨upperItinerary f c (1 - y), ⟨1 - y, h1y, Or.inr rfl⟩,
          (h.trans hL).symm⟩)
        (fun h ↦ ⟨lowerItinerary f c (1 - y), ⟨1 - y, h1y, Or.inl rfl⟩, (h.trans hU).symm⟩)
    · subst hω
      obtain ⟨hL, hU⟩ := hf.lower_upper_itinerary_reflectedDLM hx01
      refine ⟨1 - x, ⟨by linarith [hx01.2], by linarith [hx01.1]⟩, ?_⟩
      exact hu.elim (fun h ↦ Or.inr (h ▸ hU.symm)) (fun h ↦ Or.inl (h ▸ hL.symm))
  rw [dlmEntropy_def, dlmEntropy_def, hsp]
  congr 1
  refine le_antisymm
    (Dynamics.coverEntropy_image_le_of_uniformContinuous semiconj_seqFlip_shift
      uniformContinuous_seqFlip _) ?_
  have himg2 : seqFlip '' (seqFlip '' kneadingSpace f c) = kneadingSpace f c := by
    rw [← image_comp, show seqFlip ∘ seqFlip = id from funext seqFlip_seqFlip, image_id]
  have hle2 := Dynamics.coverEntropy_image_le_of_uniformContinuous semiconj_seqFlip_shift
    uniformContinuous_seqFlip (seqFlip '' kneadingSpace f c)
  rwa [himg2] at hle2

/-- `unitReflect` conjugates `completedMap f c a b` to
`completedMap (reflectedDLM f) (1 - c) (1 - b) (1 - a)`, exchanging left and right critical
completions. -/
theorem semiconj_unitReflect_completedMap (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    Semiconj unitReflect (completedMap f c a b)
      (completedMap (reflectedDLM f) (1 - c) (1 - b) (1 - a)) := by
  intro x
  by_cases hxc : x = c
  · subst hxc
    rw [completedMap_def, completedMap_def]
    by_cases h1 : a = x ∧ x < b
    · have h1' : ¬ (1 - b = 1 - x ∧ 1 - x < 1 - a) := fun h ↦ h1.2.ne (by linarith [h.1])
      have h2' : 1 - b < 1 - x ∧ 1 - x = 1 - a := ⟨by linarith [h1.2], by linarith [h1.1]⟩
      rw [ite_eq_left h1, ite_eq_right h1', ite_eq_left h2', leftCompletedMap_self,
        unitReflect_apply, unitReflect_apply, rightCompletedMap_self, hf.limRight_reflectedDLM]
    · by_cases h2 : a < x ∧ x = b
      · have h1' : 1 - b = 1 - x ∧ 1 - x < 1 - a := ⟨by linarith [h2.2], by linarith [h2.1]⟩
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h1', rightCompletedMap_self,
          unitReflect_apply, unitReflect_apply, leftCompletedMap_self, hf.limLeft_reflectedDLM]
      · have h1' : ¬ (1 - b = 1 - x ∧ 1 - x < 1 - a) := fun h ↦
          h2 ⟨by linarith [h.2], by linarith [h.1]⟩
        have h2' : ¬ (1 - b < 1 - x ∧ 1 - x = 1 - a) := fun h ↦
          h1 ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']
        simp [unitReflect, reflectedDLM]
  · have h1x : 1 - x ≠ 1 - c := fun h ↦ hxc (by linarith)
    rw [completedMap_of_ne f hxc, unitReflect_apply, unitReflect_apply,
      completedMap_of_ne (reflectedDLM f) h1x, reflectedDLM_apply, show 1 - (1 - x) = x by ring]

/-- Reflection identity for survivor sets: for every decreasing Lorenz map $f$ with critical point
$c$ and all hole endpoints $a, b \in \mathbb{R}$,
$R(S_f(a, b)) = S_{\widehat{f}}(1 - b, 1 - a)$. -/
theorem image_unitReflect_survivorSet (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    unitReflect '' survivorSet f c a b =
      survivorSet (reflectedDLM f) (1 - c) (1 - b) (1 - a) := by
  have hiff_lt : a < b ↔ 1 - b < 1 - a := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsemi := hf.semiconj_unitReflect_completedMap a b
  by_cases hab : a < b
  · have hab' : 1 - b < 1 - a := hiff_lt.mp hab
    rw [survivorSet_def, ite_eq_left hab, survivorSet_def, ite_eq_left hab']
    ext y; simp only [mem_image, mem_ofPred_eq, unitReflect_apply]
    refine ⟨fun ⟨x, ⟨hx01, hx_surv⟩, hxy⟩ ↦ ?_, fun ⟨hy01, hy_surv⟩ ↦ ?_⟩
    · subst hxy
      refine ⟨⟨by linarith [hx01.2], by linarith [hx01.1]⟩, fun n h_in ↦ ?_⟩
      have hiter : (completedMap (reflectedDLM f) (1 - c) (1 - b) (1 - a))^[n] (1 - x) =
          1 - (completedMap f c a b)^[n] x := (hsemi.iterate_right n x).symm
      rw [hiter] at h_in
      exact hx_surv n ⟨by linarith [h_in.2], by linarith [h_in.1]⟩
    · refine ⟨1 - y, ⟨⟨by linarith [hy01.2], by linarith [hy01.1]⟩, fun n h_in ↦ ?_⟩, by ring⟩
      have hiter : (completedMap (reflectedDLM f) (1 - c) (1 - b) (1 - a))^[n] (1 - (1 - y)) =
          1 - (completedMap f c a b)^[n] (1 - y) := (hsemi.iterate_right n (1 - y)).symm
      rw [show 1 - (1 - y) = y by ring] at hiter
      refine hy_surv n ?_
      rw [hiter]; exact ⟨by linarith [h_in.2], by linarith [h_in.1]⟩
  · have hab' : ¬ (1 - b < 1 - a) := hab ∘ hiff_lt.mpr
    rw [survivorSet_def, ite_eq_right hab, survivorSet_def, ite_eq_right hab']
    ext y; simp only [mem_image, mem_Icc, unitReflect_apply]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- Reflection preserves survivor topological entropy for all hole endpoints $a, b \in \mathbb{R}$:
$h_{\mathrm{top}}(S_{\widehat{f}}(1 - b, 1 - a)) = h_{\mathrm{top}}(S_f(a, b))$. -/
theorem survivorEntropy_reflectedDLM (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    survivorEntropy (reflectedDLM f) (1 - c) (1 - b) (1 - a) = survivorEntropy f c a b := by
  have hiff_lt : a < b ↔ 1 - b < 1 - a := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  by_cases hab : a < b
  · have hab' : 1 - b < 1 - a := hiff_lt.mp hab
    rw [survivorEntropy_def, ite_eq_left hab', survivorEntropy_def, ite_eq_left hab,
      ← hf.image_unitReflect_survivorSet a b]
    congr 1
    have hsemi1 := hf.semiconj_unitReflect_completedMap a b
    have hsemi2 : Semiconj unitReflect
        (completedMap (reflectedDLM f) (1 - c) (1 - b) (1 - a)) (completedMap f c a b) := by
      intro y
      have h := hsemi1 (1 - y)
      simp only [unitReflect_apply] at h ⊢
      rw [show 1 - (1 - y) = y by ring] at h
      linarith
    have himg2 : unitReflect '' (unitReflect '' survivorSet f c a b) = survivorSet f c a b := by
      rw [← image_comp, show unitReflect ∘ unitReflect = id from funext unitReflect_unitReflect,
        image_id]
    have hle2 := Dynamics.coverEntropy_image_le_of_uniformContinuous hsemi2
      uniformContinuous_unitReflect (unitReflect '' survivorSet f c a b)
    rw [himg2] at hle2
    exact le_antisymm
      (Dynamics.coverEntropy_image_le_of_uniformContinuous hsemi1
        uniformContinuous_unitReflect _) hle2
  · have hab' : ¬ (1 - b < 1 - a) := hab ∘ hiff_lt.mpr
    rw [survivorEntropy_def, ite_eq_right hab', survivorEntropy_def, ite_eq_right hab]
    exact hf.dlmEntropy_reflectedDLM

/-- Reflection preserves the Hausdorff dimension of survivor sets:
$\dim_{\mathrm{H}}(S_{\widehat{f}}(1 - b, 1 - a)) = \dim_{\mathrm{H}}(S_f(a, b))$. -/
theorem dimH_survivorSet_reflectedDLM (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    dimH (survivorSet (reflectedDLM f) (1 - c) (1 - b) (1 - a)) =
      dimH (survivorSet f c a b) := by
  rw [← hf.image_unitReflect_survivorSet a b, isometry_unitReflect.dimH_image]

end IsDecreasingLorenzMap

/-- The negative doubling map $T_{-2}$ is invariant under interval reflection:
$\widehat{T}_{-2} = T_{-2}$. -/
@[simp] theorem reflectedDLM_negDoublingMap :
    reflectedDLM negDoublingMap = negDoublingMap := by
  ext x
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [reflectedDLM_apply, negDoublingMap_of_gt (by linarith), negDoublingMap_of_lt hlt]; ring
  · rw [reflectedDLM_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, negDoublingMap_half]; norm_num
  · rw [reflectedDLM_apply, negDoublingMap_of_lt (by linarith), negDoublingMap_of_gt hgt]; ring

/-- Reflection symmetry of negative-doubling survivor sets:
$R(S_{-2}(a, b)) = S_{-2}(1 - b, 1 - a)$. -/
theorem survivorSet_negDoublingMap_reflect (a b : ℝ) :
    unitReflect '' survivorSet negDoublingMap (1 / 2) a b =
      survivorSet negDoublingMap (1 / 2) (1 - b) (1 - a) := by
  have h := isDecreasingLorenzMap_negDoublingMap.image_unitReflect_survivorSet a b
  rwa [reflectedDLM_negDoublingMap, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Reflection symmetry of negative-doubling survivor topological entropies:
$h_{\mathrm{top}}(S_{-2}(1 - b, 1 - a)) = h_{\mathrm{top}}(S_{-2}(a, b))$. -/
theorem survivorEntropy_negDoublingMap_reflect (a b : ℝ) :
    survivorEntropy negDoublingMap (1 / 2) (1 - b) (1 - a) =
      survivorEntropy negDoublingMap (1 / 2) a b := by
  have h := isDecreasingLorenzMap_negDoublingMap.survivorEntropy_reflectedDLM a b
  rwa [reflectedDLM_negDoublingMap, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Reflection symmetry of the `ℝ≥0∞`-valued Hausdorff dimension of $S_{-2}(a, b)$. -/
theorem dimH_survivorSet_negDoublingMap_reflect (a b : ℝ) :
    dimH (survivorSet negDoublingMap (1 / 2) (1 - b) (1 - a)) =
      dimH (survivorSet negDoublingMap (1 / 2) a b) := by
  have h := isDecreasingLorenzMap_negDoublingMap.dimH_survivorSet_reflectedDLM a b
  rwa [reflectedDLM_negDoublingMap, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Reflection symmetry of the real-valued negative-doubling survivor Hausdorff dimension function:
$\eta(1 - b, 1 - a) = \eta(a, b)$ for all $a, b \in \mathbb{R}$. -/
theorem survivorDim_reflect (a b : ℝ) :
    survivorDim (1 - b) (1 - a) = survivorDim a b := by
  rw [survivorDim_def, survivorDim_def, dimH_survivorSet_negDoublingMap_reflect]

end Papers.arxiv_2610_03327
