module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict Convexity of the Dirichlet Variational Potential and Solution Uniqueness

Formalizes Section 1.2 (`Lemma 1.1` `\label{lem1}`, `Remark 1.1` `\label{rem1}`,
`Proposition 1.2` `\label{th2}`, and `Theorem 1.2` `\label{th3}`) of `EPanov1.tex`
(`arXiv:2608.10732`).

## Main declarations

- `Papers.arxiv_2608_10732.decreasingPotential`: reduced log-difference potential `\bar E_n(\xi)`
  on `decreasingCone n`.
- `Papers.arxiv_2608_10732.strictConvexOn_negLogDiffErf`: strict convexity of
  `(x, y) ↦ -log (F(x) - F(y))` on `{q : ℝ × ℝ | q.2 < q.1}` (`Lemma 1.1`).
- `Papers.arxiv_2608_10732.strictConvexOn_negLogErf`,
  `Papers.arxiv_2608_10732.strictConvexOn_negLogOneSubErf`: strict convexity of `x ↦ -log F(x)`
  on `(0, +∞)` and `x ↦ -log (1 - F(x))` on `ℝ` (`Remark 1.1`).
- `Papers.arxiv_2608_10732.strictConvexOn_decreasingPotential`,
  `Papers.arxiv_2608_10732.strictConvexOn_dirichletPotential`: strict convexity of `\bar E_n` on
  `decreasingCone n` and `E_n` on `stefanCone n` (`Proposition 1.2`).
- `Papers.arxiv_2608_10732.dirichletPotential_strictMin_of_jumpEqs_zero`,
  `Papers.arxiv_2608_10732.existsUnique_dirichletJumpEqs_zero`,
  `Papers.arxiv_2608_10732.existsUnique_selfSimilarDirichletSol`,
  `Papers.arxiv_2608_10732.dirichletMinimizer`: existence and uniqueness of the free-boundary
  minimizer and self-similar Dirichlet solution (`Theorem 1.2`).

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1.2, `Lemma 1.1`: `strictConvexOn_negLogDiffErf`.
- Section 1.2, `Remark 1.1`: `strictConvexOn_negLogErf`,
  `strictConvexOn_negLogOneSubErf`.
- Section 1.2, `Proposition 1.2`: `strictConvexOn_decreasingPotential`,
  `strictConvexOn_dirichletPotential`.
- Section 1.2, `Theorem 1.2`: `existsUnique_dirichletJumpEqs_zero`,
  `existsUnique_selfSimilarDirichletSol`, `dirichletMinimizer`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Reduced log-difference potential `\bar E_n` -/

/-- Reduced log-difference potential `\bar E_n(\xi)` on `decreasingCone n` (`EPanov1.tex` §1.2). -/
def decreasingPotential (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) : ℝ :=
  - ∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
    Real.log (upperF p ξ i - lowerF p ξ i)

/-- Definitional unfolding of `decreasingPotential`. -/
theorem decreasingPotential_def (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) :
    decreasingPotential p n ξ =
      - ∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
        Real.log (upperF p ξ i - lowerF p ξ i) := rfl

/-! ### Lemma 1.1 & Remark 1.1: Strict convexity of log-error-function building blocks -/

private lemma hasDerivAt_stefanF' (x : ℝ) : HasDerivAt stefanF (deriv stefanF x) x :=
  (hasDerivAt_stefanF x).differentiableAt.hasDerivAt

private lemma hasDerivAt_negLogDiffErf_line (x₀ y₀ u v t : ℝ) (hxy : y₀ + t * v < x₀ + t * u) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (stefanF (x₀ + s * u) - stefanF (y₀ + s * v)))
      (-(u * deriv stefanF (x₀ + t * u) - v * deriv stefanF (y₀ + t * v)) /
        (stefanF (x₀ + t * u) - stefanF (y₀ + t * v))) t := by
  have hx : HasDerivAt (fun s : ℝ ↦ x₀ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add x₀
  have hy : HasDerivAt (fun s : ℝ ↦ y₀ + s * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add y₀
  have hFx : HasDerivAt (fun s : ℝ ↦ stefanF (x₀ + s * u)) (deriv stefanF (x₀ + t * u) * u) t :=
    (hasDerivAt_stefanF' _).comp t hx
  have hFy : HasDerivAt (fun s : ℝ ↦ stefanF (y₀ + s * v)) (deriv stefanF (y₀ + t * v) * v) t :=
    (hasDerivAt_stefanF' _).comp t hy
  have hpos : 0 < stefanF (x₀ + t * u) - stefanF (y₀ + t * v) :=
    sub_pos.mpr (strictMono_stefanF hxy)
  refine ((hFx.sub hFy).log hpos.ne').neg.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

private lemma deriv2_negLogDiffErf_line_pos (x₀ y₀ u v : ℝ) (huv : (u, v) ≠ (0, 0)) :
    let I : Set ℝ := {t : ℝ | y₀ + t * v < x₀ + t * u}
    ∀ t ∈ I,
      0 < (deriv^[2] (fun s : ℝ ↦ -Real.log (stefanF (x₀ + s * u) - stefanF (y₀ + s * v)))) t := by
  intro I t ht
  change y₀ + t * v < x₀ + t * u at ht
  have hIopen : IsOpen I :=
    isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.add (continuous_id.mul continuous_const))
  let g : ℝ → ℝ := fun s ↦ -Real.log (stefanF (x₀ + s * u) - stefanF (y₀ + s * v))
  let g' : ℝ → ℝ := fun s ↦
    -(u * deriv stefanF (x₀ + s * u) - v * deriv stefanF (y₀ + s * v)) /
      (stefanF (x₀ + s * u) - stefanF (y₀ + s * v))
  have hg'_eq : ∀ᶠ s in 𝓝 t, deriv g s = g' s := by
    filter_upwards [hIopen.mem_nhds ht] with s hs
    exact (hasDerivAt_negLogDiffErf_line x₀ y₀ u v s hs).deriv
  have hx : HasDerivAt (fun s : ℝ ↦ x₀ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add x₀
  have hy : HasDerivAt (fun s : ℝ ↦ y₀ + s * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add y₀
  have hFx : HasDerivAt (fun s : ℝ ↦ stefanF (x₀ + s * u)) (deriv stefanF (x₀ + t * u) * u) t :=
    (hasDerivAt_stefanF' _).comp t hx
  have hFy : HasDerivAt (fun s : ℝ ↦ stefanF (y₀ + s * v)) (deriv stefanF (y₀ + t * v) * v) t :=
    (hasDerivAt_stefanF' _).comp t hy
  have hF'x : HasDerivAt (fun s : ℝ ↦ deriv stefanF (x₀ + s * u))
      (-((x₀ + t * u) / 2) * deriv stefanF (x₀ + t * u) * u) t :=
    (hasDerivAt_deriv_stefanF _).comp t hx
  have hF'y : HasDerivAt (fun s : ℝ ↦ deriv stefanF (y₀ + s * v))
      (-((y₀ + t * v) / 2) * deriv stefanF (y₀ + t * v) * v) t :=
    (hasDerivAt_deriv_stefanF _).comp t hy
  have hΔ : 0 < stefanF (x₀ + t * u) - stefanF (y₀ + t * v) :=
    sub_pos.mpr (strictMono_stefanF ht)
  have hnum : HasDerivAt (fun s : ℝ ↦
      -(u * deriv stefanF (x₀ + s * u) - v * deriv stefanF (y₀ + s * v)))
      (-(u * (-((x₀ + t * u) / 2) * deriv stefanF (x₀ + t * u) * u) -
        v * (-((y₀ + t * v) / 2) * deriv stefanF (y₀ + t * v) * v))) t :=
    ((hF'x.const_mul u).sub (hF'y.const_mul v)).neg
  have hg' : HasDerivAt g'
      ((-(u * (-((x₀ + t * u) / 2) * deriv stefanF (x₀ + t * u) * u) -
          v * (-((y₀ + t * v) / 2) * deriv stefanF (y₀ + t * v) * v)) *
        (stefanF (x₀ + t * u) - stefanF (y₀ + t * v)) -
        -(u * deriv stefanF (x₀ + t * u) - v * deriv stefanF (y₀ + t * v)) *
        (deriv stefanF (x₀ + t * u) * u - deriv stefanF (y₀ + t * v) * v)) /
        (stefanF (x₀ + t * u) - stefanF (y₀ + t * v)) ^ 2) t :=
    hnum.div (hFx.sub hFy) hΔ.ne'
  have hg'' : (deriv^[2] g) t = (deriv g') t := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
    exact Filter.EventuallyEq.deriv_eq hg'_eq
  rw [hg'', hg'.deriv]
  obtain ⟨z, hz, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (deriv stefanF)
    (fun s ↦ -((s / 2) * deriv stefanF s)) ht
    (fun s _ ↦ (hasDerivAt_deriv_stefanF s).differentiableAt.continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_deriv_stefanF s).congr_deriv (by ring))
    stefanF (deriv stefanF)
    (fun s _ ↦ continuous_stefanF.continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_stefanF' s)
  have hFz_pos : 0 < deriv stefanF z := deriv_stefanF_pos z
  have hrel : deriv stefanF (x₀ + t * u) - deriv stefanF (y₀ + t * v) =
      -(z / 2) * (stefanF (x₀ + t * u) - stefanF (y₀ + t * v)) := by
    have hmul : (deriv stefanF (x₀ + t * u) - deriv stefanF (y₀ + t * v)) * deriv stefanF z =
        (-(z / 2) * (stefanF (x₀ + t * u) - stefanF (y₀ + t * v))) * deriv stefanF z := by
      linarith [hcmv]
    exact mul_right_cancel₀ hFz_pos.ne' hmul
  set x := x₀ + t * u
  set y := y₀ + t * v
  set A := deriv stefanF x
  set B := deriv stefanF y
  set Δ := stefanF x - stefanF y
  have hA : 0 < A := deriv_stefanF_pos x
  have hB : 0 < B := deriv_stefanF_pos y
  have hident :
      -(u * (-(x / 2) * A * u) - v * (-(y / 2) * B * v)) * Δ -
        -(u * A - v * B) * (A * u - B * v) =
      1 / 2 * u ^ 2 * A * Δ * (x - z) + 1 / 2 * v ^ 2 * B * Δ * (z - y) + A * B * (u - v) ^ 2 := by
    have hB_eq : B = A + (z / 2) * Δ := by linarith [hrel]
    calc
      -(u * (-(x / 2) * A * u) - v * (-(y / 2) * B * v)) * Δ -
          -(u * A - v * B) * (A * u - B * v)
        = u ^ 2 * A * ((x / 2) * Δ + A) + v ^ 2 * B * (-(y / 2) * Δ + B) - 2 * u * v * A * B := by
          ring
      _ = u ^ 2 * A * ((x / 2) * Δ + (B - (z / 2) * Δ)) +
          v ^ 2 * B * (-(y / 2) * Δ + (A + (z / 2) * Δ)) - 2 * u * v * A * B := by
          rw [hB_eq]; ring
      _ = 1 / 2 * u ^ 2 * A * Δ * (x - z) + 1 / 2 * v ^ 2 * B * Δ * (z - y) +
          A * B * (u - v) ^ 2 := by
          ring
  refine div_pos ?_ (sq_pos_of_pos hΔ)
  rw [hident]
  have h1 : 0 ≤ 1 / 2 * u ^ 2 * A * Δ * (x - z) := by
    have : 0 < x - z := sub_pos.mpr hz.2
    positivity
  have h2 : 0 ≤ 1 / 2 * v ^ 2 * B * Δ * (z - y) := by
    have : 0 < z - y := sub_pos.mpr hz.1
    positivity
  have h3 : 0 ≤ A * B * (u - v) ^ 2 := by positivity
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv ↦ huv (Prod.ext hu hv)
    have h2' : 0 < 1 / 2 * v ^ 2 * B * Δ * (z - y) := by
      have : 0 < z - y := sub_pos.mpr hz.1
      positivity
    linarith
  · have h1' : 0 < 1 / 2 * u ^ 2 * A * Δ * (x - z) := by
      have : 0 < x - z := sub_pos.mpr hz.2
      positivity
    linarith

/-- `Lemma 1.1`: `(x, y) ↦ -log (F(x) - F(y))` is strictly convex on the open
half-plane `{(x, y) ∈ ℝ² | y < x}`. -/
theorem strictConvexOn_negLogDiffErf :
    StrictConvexOn ℝ {q : ℝ × ℝ | q.2 < q.1} (fun q ↦ -Real.log (stefanF q.1 - stefanF q.2)) := by
  have hconv : Convex ℝ {q : ℝ × ℝ | q.2 < q.1} := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    change y₁ < x₁ at h₁
    change y₂ < x₂ at h₂
    change a * y₁ + b * y₂ < a * x₁ + b * x₂
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using h₂
    rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using h₁
    exact add_lt_add (mul_lt_mul_of_pos_left h₁ ha_pos) (mul_lt_mul_of_pos_left h₂ hb_pos)
  refine ⟨hconv, ?_⟩
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hne a b ha hb hab
  let u := x₂ - x₁
  let v := y₂ - y₁
  have huv : (u, v) ≠ (0, 0) := by
    intro h0
    apply hne
    ext
    · have : x₂ - x₁ = 0 := congrArg Prod.fst h0
      linarith
    · have : y₂ - y₁ = 0 := congrArg Prod.snd h0
      linarith
  let I : Set ℝ := {t : ℝ | y₁ + t * v < x₁ + t * u}
  have hIopen : IsOpen I :=
    isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.add (continuous_id.mul continuous_const))
  have hIconv : Convex ℝ I := by
    rintro s hs t ht c d hc hd hcd
    change y₁ + s * v < x₁ + s * u at hs
    change y₁ + t * v < x₁ + t * u at ht
    change y₁ + (c * s + d * t) * v < x₁ + (c * s + d * t) * u
    have hlin : ∀ r : ℝ, y₁ + r * v = (c + d) * y₁ + r * v := by intro r; rw [hcd, one_mul]
    have hlin' : ∀ r : ℝ, x₁ + r * u = (c + d) * x₁ + r * u := by intro r; rw [hcd, one_mul]
    rcases hc.eq_or_lt with rfl | hc_pos
    · rw [zero_add] at hcd; subst hcd; simpa using ht
    rcases hd.eq_or_lt with rfl | hd_pos
    · rw [add_zero] at hcd; subst hcd; simpa using hs
    have hlt := add_lt_add (mul_lt_mul_of_pos_left hs hc_pos) (mul_lt_mul_of_pos_left ht hd_pos)
    linarith [hlin (c * s + d * t), hlin' (c * s + d * t)]
  let g : ℝ → ℝ := fun t ↦ -Real.log (stefanF (x₁ + t * u) - stefanF (y₁ + t * v))
  have hg_cont : ContinuousOn g I := by
    intro t ht
    have hpos : 0 < stefanF (x₁ + t * u) - stefanF (y₁ + t * v) :=
      sub_pos.mpr (strictMono_stefanF ht)
    have hsub : Continuous fun s : ℝ ↦ stefanF (x₁ + s * u) - stefanF (y₁ + s * v) := by
      fun_prop
    exact (hsub.continuousAt.log hpos.ne').neg.continuousWithinAt
  have hg_sc : StrictConvexOn ℝ I g := by
    refine strictConvexOn_of_deriv2_pos hIconv hg_cont fun t ht ↦ ?_
    rw [hIopen.interior_eq] at ht
    exact deriv2_negLogDiffErf_line_pos x₁ y₁ u v huv t ht
  have h0I : (0 : ℝ) ∈ I := by simpa [I] using h₁
  have h1I : (1 : ℝ) ∈ I := by simpa [I, u, v] using h₂
  have hstep := hg_sc.2 h0I h1I zero_ne_one ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have harg : a • (x₁, y₁) + b • (x₂, y₂) =
      (x₁ + (a * 0 + b * 1) * u, y₁ + (a * 0 + b * 1) * v) := by
    ext <;> simp [u, v, ha_eq] <;> ring
  have h0_eq : g 0 = -Real.log (stefanF x₁ - stefanF y₁) := by simp [g]
  have h1_eq : g 1 = -Real.log (stefanF x₂ - stefanF y₂) := by simp [g, u, v]
  rw [harg]
  simpa only [g, h0_eq, h1_eq, smul_eq_mul] using hstep

/-- `Remark 1.1` (`\label{rem1}`, first part): `x ↦ -log F(x)` is strictly convex on `(0, +∞)`. -/
theorem strictConvexOn_negLogErf :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x ↦ -Real.log (stefanF x)) := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (stefanF x)
  let g' : ℝ → ℝ := fun x ↦ -deriv stefanF x / stefanF x
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    intro x hx
    exact (continuous_stefanF.continuousAt.log (stefanF_pos hx).ne').neg.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) hg_cont fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  change 0 < x at hx
  have hg'_eq : ∀ᶠ s in 𝓝 x, deriv g s = g' s := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
    have h1 := ((hasDerivAt_stefanF' s).log (stefanF_pos hs).ne').neg
    exact h1.deriv.trans (by ring)
  have hg' : HasDerivAt g'
      ((-(-(x / 2) * deriv stefanF x) * stefanF x - -deriv stefanF x * deriv stefanF x) /
        stefanF x ^ 2) x :=
    (hasDerivAt_deriv_stefanF x).neg.div (hasDerivAt_stefanF' x) (stefanF_pos hx).ne'
  have hg'' : (deriv^[2] g) x = (deriv g') x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
    exact Filter.EventuallyEq.deriv_eq hg'_eq
  rw [hg'', hg'.deriv]
  have hFx : 0 < stefanF x := stefanF_pos hx
  have hF'x : 0 < deriv stefanF x := deriv_stefanF_pos x
  have hnum :
      0 < -(-(x / 2) * deriv stefanF x) * stefanF x - -deriv stefanF x * deriv stefanF x := by
    have : 0 < x / 2 * deriv stefanF x * stefanF x := by positivity
    linarith [sq_pos_of_pos hF'x]
  exact div_pos hnum (sq_pos_of_pos hFx)

/-- `Remark 1.1` (`\label{rem1}`, second part): `x ↦ -log (1 - F(x))` is strictly convex on `ℝ`. -/
theorem strictConvexOn_negLogOneSubErf :
    StrictConvexOn ℝ Set.univ (fun x ↦ -Real.log (1 - stefanF x)) := by
  let ψ : ℝ → ℝ := fun x ↦ deriv stefanF x - (x / 2) * (1 - stefanF x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (-(1 - stefanF x) / 2) x := by
    intro x
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h1mF : HasDerivAt (fun s : ℝ ↦ 1 - stefanF s) (-deriv stefanF x) x :=
      (hasDerivAt_stefanF' x).const_sub 1
    refine ((hasDerivAt_deriv_stefanF x).sub (hlin.mul h1mF)).congr_deriv ?_
    ring
  have hψ_anti : StrictAnti ψ :=
    strictAnti_of_deriv_neg fun x ↦ by
      rw [(hψ_deriv x).deriv]
      have : 0 < 1 - stefanF x := sub_pos.mpr (stefanF_lt_one x)
      linarith
  have hψ_pos : ∀ x : ℝ, 0 < ψ x := by
    intro x
    by_cases hx : x ≤ 0
    · dsimp only [ψ]
      have h1 : 0 < deriv stefanF x := deriv_stefanF_pos x
      have h2 : 0 ≤ -(x / 2) * (1 - stefanF x) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (stefanF_lt_one x).le)
      linarith
    · push Not at hx
      have hge : 0 ≤ ψ (x + 1) := by
        have hx1 : 0 < x + 1 := by linarith
        have hlim : Tendsto (fun y : ℝ ↦ ((x + 1) / 2) * (stefanF y - stefanF (x + 1)))
            atTop (𝓝 (((x + 1) / 2) * (1 - stefanF (x + 1)))) :=
          (tendsto_const_nhds.mul (tendsto_stefanF_atTop.sub tendsto_const_nhds))
        have hev : ∀ᶠ y in atTop,
            ((x + 1) / 2) * (stefanF y - stefanF (x + 1)) ≤ deriv stefanF (x + 1) := by
          filter_upwards [eventually_gt_atTop (x + 1)] with y hy
          obtain ⟨z, hz, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (deriv stefanF)
            (fun s ↦ -((s / 2) * deriv stefanF s)) hy
            (fun s _ ↦
              (hasDerivAt_deriv_stefanF s).differentiableAt.continuousAt.continuousWithinAt)
            (fun s _ ↦ (hasDerivAt_deriv_stefanF s).congr_deriv (by ring))
            stefanF (deriv stefanF)
            (fun s _ ↦ continuous_stefanF.continuousAt.continuousWithinAt)
            (fun s _ ↦ hasDerivAt_stefanF' s)
          have hrel : deriv stefanF y - deriv stefanF (x + 1) =
              -(z / 2) * (stefanF y - stefanF (x + 1)) := by
            have hmul : (deriv stefanF y - deriv stefanF (x + 1)) * deriv stefanF z =
                (-(z / 2) * (stefanF y - stefanF (x + 1))) * deriv stefanF z := by linarith [hcmv]
            exact mul_right_cancel₀ (deriv_stefanF_pos z).ne' hmul
          have hdiff_pos : 0 < stefanF y - stefanF (x + 1) :=
            sub_pos.mpr (strictMono_stefanF hy)
          have hle1 : ((x + 1) / 2) * (stefanF y - stefanF (x + 1)) ≤
              (z / 2) * (stefanF y - stefanF (x + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith [hz.1]) hdiff_pos.le
          have hFy_pos : 0 < deriv stefanF y := deriv_stefanF_pos y
          linarith
        have hbound : ((x + 1) / 2) * (1 - stefanF (x + 1)) ≤ deriv stefanF (x + 1) :=
          le_of_tendsto hlim hev
        dsimp only [ψ]
        linarith
      exact hge.trans_lt (hψ_anti (lt_add_one x))
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - stefanF x)
  let g' : ℝ → ℝ := fun x ↦ deriv stefanF x / (1 - stefanF x)
  have hg_cont : ContinuousOn g Set.univ := by
    intro x _
    have hpos : 0 < 1 - stefanF x := sub_pos.mpr (stefanF_lt_one x)
    have hsub : Continuous fun s : ℝ ↦ 1 - stefanF s := by fun_prop
    exact (hsub.continuousAt.log hpos.ne').neg.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos convex_univ hg_cont fun x _ ↦ ?_
  have hg'_eq : deriv g = g' := by
    ext s
    have hpos : 0 < 1 - stefanF s := sub_pos.mpr (stefanF_lt_one s)
    have h1 := (((hasDerivAt_stefanF' s).const_sub 1).log hpos.ne').neg
    exact h1.deriv.trans (by ring)
  have hpos : 0 < 1 - stefanF x := sub_pos.mpr (stefanF_lt_one x)
  have hg' : HasDerivAt g'
      ((-(x / 2) * deriv stefanF x * (1 - stefanF x) - deriv stefanF x * -deriv stefanF x) /
        (1 - stefanF x) ^ 2) x :=
    (hasDerivAt_deriv_stefanF x).div ((hasDerivAt_stefanF' x).const_sub 1) hpos.ne'
  have hg'' : (deriv^[2] g) x = (deriv g') x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      hg'_eq]
  rw [hg'', hg'.deriv]
  have hnum : -(x / 2) * deriv stefanF x * (1 - stefanF x) - deriv stefanF x * -deriv stefanF x =
      deriv stefanF x * ψ x := by
    dsimp only [ψ]; ring
  rw [hnum]
  exact div_pos (mul_pos (deriv_stefanF_pos x) (hψ_pos x)) (sq_pos_of_pos hpos)

/-! ### Proposition 1.2: Strict convexity of `\bar E_n` and `E_n` -/

private lemma convexOn_decreasingTerm (p : StefanParams) (n : ℕ) (i : Fin n) :
    ConvexOn ℝ (decreasingCone n) (fun ξ ↦
      p.k i.val * (p.u (i.val + 1) - p.u i.val) * (-Real.log (upperF p ξ i - lowerF p ξ i))) := by
  have hc : 0 ≤ p.k i.val * (p.u (i.val + 1) - p.u i.val) :=
    mul_nonneg (p.k_pos i.val).le (p.u_sub_pos i.val).le
  refine ConvexOn.smul hc ?_
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    have heq : (fun ξ : Fin n → ℝ ↦ -Real.log (upperF p ξ ⟨0, hiv⟩ - lowerF p ξ ⟨0, hiv⟩)) =
        (fun x : ℝ ↦ -Real.log (1 - stefanF x)) ∘
          (fun ξ : Fin n → ℝ ↦ (p.a 0)⁻¹ * ξ ⟨0, hiv⟩) := by
      ext ξ
      simp [upperF_zero, lowerF_eq, div_eq_inv_mul]
    rw [heq]
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (p.a 0)⁻¹ • LinearMap.proj ⟨0, hiv⟩
    exact (strictConvexOn_negLogOneSubErf.convexOn.comp_linearMap L).subset
      (Set.subset_univ _) (convex_decreasingCone n)
  | succ m =>
    have heq : (fun ξ : Fin n → ℝ ↦ -Real.log (upperF p ξ ⟨m + 1, hiv⟩ - lowerF p ξ ⟨m + 1, hiv⟩)) =
        (fun q : ℝ × ℝ ↦ -Real.log (stefanF q.1 - stefanF q.2)) ∘
          (fun ξ : Fin n → ℝ ↦
            ((p.a (m + 1))⁻¹ * ξ ⟨m, Nat.lt_of_succ_lt hiv⟩,
             (p.a (m + 1))⁻¹ * ξ ⟨m + 1, hiv⟩)) := by
      ext ξ
      simp [upperF_succ, lowerF_eq, div_eq_inv_mul]
    rw [heq]
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      ((p.a (m + 1))⁻¹ • LinearMap.proj ⟨m, Nat.lt_of_succ_lt hiv⟩).prod
        ((p.a (m + 1))⁻¹ • LinearMap.proj ⟨m + 1, hiv⟩)
    refine (strictConvexOn_negLogDiffErf.convexOn.comp_linearMap L).subset ?_
      (convex_decreasingCone n)
    intro ξ hξ
    change (p.a (m + 1))⁻¹ * ξ ⟨m + 1, hiv⟩ < (p.a (m + 1))⁻¹ * ξ ⟨m, Nat.lt_of_succ_lt hiv⟩
    exact mul_lt_mul_of_pos_left (hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
      (inv_pos.mpr (p.a_pos (m + 1)))

private lemma strict_decreasingTerm_at_coord (p : StefanParams) (n : ℕ) {ξ η : Fin n → ℝ}
    (hξ : ξ ∈ decreasingCone n) (hη : η ∈ decreasingCone n) (j : Fin n) (hj : ξ j ≠ η j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    p.k j.val * (p.u (j.val + 1) - p.u j.val) *
        (-Real.log (upperF p (a • ξ + b • η) j - lowerF p (a • ξ + b • η) j)) <
      a * (p.k j.val * (p.u (j.val + 1) - p.u j.val) *
          (-Real.log (upperF p ξ j - lowerF p ξ j))) +
        b * (p.k j.val * (p.u (j.val + 1) - p.u j.val) *
          (-Real.log (upperF p η j - lowerF p η j))) := by
  have hc : 0 < p.k j.val * (p.u (j.val + 1) - p.u j.val) :=
    mul_pos (p.k_pos j.val) (p.u_sub_pos j.val)
  suffices h : -Real.log (upperF p (a • ξ + b • η) j - lowerF p (a • ξ + b • η) j) <
      a * (-Real.log (upperF p ξ j - lowerF p ξ j)) +
        b * (-Real.log (upperF p η j - lowerF p η j)) by
    nlinarith
  rcases j with ⟨jv, hjv⟩
  cases jv with
  | zero =>
    have hne' : ξ ⟨0, hjv⟩ / p.a 0 ≠ η ⟨0, hjv⟩ / p.a 0 :=
      fun h ↦ hj ((div_left_inj₀ (p.a_pos 0).ne').mp h)
    have hstep := strictConvexOn_negLogOneSubErf.2 (Set.mem_univ _) (Set.mem_univ _)
      hne' ha hb hab
    have hlin : a * (ξ ⟨0, hjv⟩ / p.a 0) + b * (η ⟨0, hjv⟩ / p.a 0) =
        (a • ξ + b • η) ⟨0, hjv⟩ / p.a 0 := by
      simp [smul_eq_mul]; ring
    simp only [upperF_zero, lowerF_eq, smul_eq_mul] at hstep ⊢
    rwa [hlin] at hstep
  | succ m =>
    let p₁ : ℝ × ℝ := (ξ ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1), ξ ⟨m + 1, hjv⟩ / p.a (m + 1))
    let p₂ : ℝ × ℝ := (η ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1), η ⟨m + 1, hjv⟩ / p.a (m + 1))
    have hp₁ : p₁ ∈ {q : ℝ × ℝ | q.2 < q.1} :=
      div_lt_div_of_pos_right (hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))) (p.a_pos (m + 1))
    have hp₂ : p₂ ∈ {q : ℝ × ℝ | q.2 < q.1} :=
      div_lt_div_of_pos_right (hη (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))) (p.a_pos (m + 1))
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      apply hj
      exact (div_left_inj₀ (p.a_pos (m + 1)).ne').mp (congrArg Prod.snd heq)
    have hstep := strictConvexOn_negLogDiffErf.2 hp₁ hp₂ hp_ne ha hb hab
    have hlin1 : a * (ξ ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1)) +
        b * (η ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1)) =
        (a • ξ + b • η) ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1) := by
      simp [smul_eq_mul]; ring
    have hlin2 : a * (ξ ⟨m + 1, hjv⟩ / p.a (m + 1)) +
        b * (η ⟨m + 1, hjv⟩ / p.a (m + 1)) =
        (a • ξ + b • η) ⟨m + 1, hjv⟩ / p.a (m + 1) := by
      simp [smul_eq_mul]; ring
    simp only [upperF_succ, lowerF_eq, p₁, p₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      at hstep ⊢
    rwa [hlin1, hlin2] at hstep

/-- Strict convexity of the reduced potential `\bar E_n` on `decreasingCone n`
(`EPanov1.tex` §1.2). -/
theorem strictConvexOn_decreasingPotential (p : StefanParams) (n : ℕ) :
    StrictConvexOn ℝ (decreasingCone n) (decreasingPotential p n) := by
  refine ⟨convex_decreasingCone n, ?_⟩
  intro ξ hξ η hη hne a b ha hb hab
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hsum_eq : ∀ ζ : Fin n → ℝ, decreasingPotential p n ζ =
      ∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
        (-Real.log (upperF p ζ i - lowerF p ζ i)) := by
    intro ζ
    simp [decreasingPotential, Finset.sum_neg_distrib]
  rw [hsum_eq, hsum_eq, hsum_eq]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · exact (convexOn_decreasingTerm p n i).2 hξ hη ha.le hb.le hab
  · exact strict_decreasingTerm_at_coord p n hξ hη j hj ha hb hab

/-- `Proposition 1.2`: for `uD > p.u n`, the Dirichlet variational potential
`dirichletPotential p n uD` is strictly convex on `stefanCone n`. -/
theorem strictConvexOn_dirichletPotential (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) :
    StrictConvexOn ℝ (stefanCone n) (dirichletPotential p n uD) := by
  have h1 : StrictConvexOn ℝ (stefanCone n) (decreasingPotential p n) :=
    (strictConvexOn_decreasingPotential p n).subset (fun _ h ↦ h.1) (convex_stefanCone n)
  let termQ : (Fin n → ℝ) → ℝ := fun ξ ↦ (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4
  have h3 : ConvexOn ℝ (stefanCone n) termQ := by
    have hsum : ConvexOn ℝ (stefanCone n) (∑ i : Fin n, fun ξ : Fin n → ℝ ↦
        (p.d (i.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ))) := by
      refine Finset.sum_induction _ (ConvexOn ℝ (stefanCone n)) (fun _ _ ha hb ↦ ha.add hb)
        (convexOn_const 0 (convex_stefanCone n)) fun i _ ↦ ?_
      refine ConvexOn.smul (div_nonneg (p.d_nonneg (i.val + 1) (by omega)) (by norm_num)) ?_
      exact ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).subset
        (Set.subset_univ _) (convex_stefanCone n)
    have heq : termQ = ∑ i : Fin n, fun ξ : Fin n → ℝ ↦
        (p.d (i.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ)) := by
      ext ξ
      dsimp only [termQ]
      rw [Finset.sum_div]
      simp only [Finset.sum_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact hsum
  cases n with
  | zero =>
    have htot : dirichletPotential p 0 uD = decreasingPotential p 0 + termQ := by
      ext ξ
      simp [dirichletPotential_def, decreasingPotential, termQ]
    rw [htot]
    exact h1.add_convexOn h3
  | succ m =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let termB : (Fin (m + 1) → ℝ) → ℝ := fun ξ ↦
      -(p.k (m + 1) * (uD - p.u (m + 1)) * Real.log (stefanF (ξ last / p.a (m + 1))))
    have h2 : ConvexOn ℝ (stefanCone (m + 1)) termB := by
      have hc : 0 ≤ p.k (m + 1) * (uD - p.u (m + 1)) :=
        mul_nonneg (p.k_pos (m + 1)).le (sub_pos.mpr huD).le
      let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
        (p.a (m + 1))⁻¹ • (LinearMap.proj last : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ)
      have heq : termB = fun ξ : Fin (m + 1) → ℝ ↦
          (p.k (m + 1) * (uD - p.u (m + 1))) • ((fun x : ℝ ↦ -Real.log (stefanF x)) (L ξ)) := by
        ext ξ
        simp [termB, L, div_eq_inv_mul, smul_eq_mul]
      rw [heq]
      refine ConvexOn.smul hc ((strictConvexOn_negLogErf.convexOn.comp_linearMap L).subset ?_
        (convex_stefanCone (m + 1)))
      intro ξ hξ
      change 0 < (p.a (m + 1))⁻¹ * ξ last
      exact mul_pos (inv_pos.mpr (p.a_pos (m + 1))) (hξ.2 last)
    have htot : dirichletPotential p (m + 1) uD =
        decreasingPotential p (m + 1) + termB + termQ := by
      ext ξ
      rw [dirichletPotential_def]
      dsimp only [decreasingPotential, termB, termQ, last, Pi.add_apply]
      ring
    rw [htot]
    exact (h1.add_convexOn h2).add_convexOn h3

/-! ### Strict global minimum and Theorem 1.2 uniqueness -/

/-- Every critical point `ξ ∈ stefanCone n` of `dirichletPotential p n uD` (i.e. solution to the
Stefan jump system `dirichletJumpEqs p n uD ξ = 0`) is a strict global minimizer on
`stefanCone n`. -/
theorem dirichletPotential_strictMin_of_jumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) {ξ η : Fin n → ℝ} (hξ : ξ ∈ stefanCone n)
    (hjump : ∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0)
    (hη : η ∈ stefanCone n) (hne : η ≠ ξ) :
    dirichletPotential p n uD ξ < dirichletPotential p n uD η := by
  let φ : ℝ → ℝ := fun t ↦ dirichletPotential p n uD (ξ + t • (η - ξ))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ + t • (η - ξ) ∈ stefanCone n := by
    rintro t ⟨ht0, ht1⟩
    have hcomb : ξ + t • (η - ξ) = (1 - t) • ξ + t • η := by
      ext i; simp [smul_eq_mul]; ring
    rw [hcomb]
    exact convex_stefanCone n hξ hη (sub_nonneg.mpr ht1) ht0 (by ring)
  have hsc : StrictConvexOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, ?_⟩
    rintro t₁ ht₁ t₂ ht₂ ht_ne a b ha hb hab
    have hpt_ne : ξ + t₁ • (η - ξ) ≠ ξ + t₂ • (η - ξ) := by
      intro heq
      have hsmul : (t₁ - t₂) • (η - ξ) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp hsmul with ht0 | hdiff0
      · exact ht_ne (sub_eq_zero.mp ht0)
      · exact hne (sub_eq_zero.mp hdiff0)
    have harg : ξ + (a • t₁ + b • t₂) • (η - ξ) =
        a • (ξ + t₁ • (η - ξ)) + b • (ξ + t₂ • (η - ξ)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc ξ i + (a * t₁ + b * t₂) * (η i - ξ i)
          = (a + b) * ξ i + (a * t₁ + b * t₂) * (η i - ξ i) := by rw [hab, one_mul]
        _ = a * (ξ i + t₁ * (η i - ξ i)) + b * (ξ i + t₂ * (η i - ξ i)) := by ring
    dsimp only [φ]
    rw [harg]
    exact (strictConvexOn_dirichletPotential p n huD).2 (hseg t₁ ht₁) (hseg t₂ ht₂)
      hpt_ne ha hb hab
  have hd0 : HasDerivAt φ 0 0 := by
    have h := hasDerivAt_dirichletPotential_line p n uD hξ (η - ξ)
    have hzero : (∑ j : Fin n, dirichletJumpEqs p n uD ξ j * (η - ξ) j) = 0 := by
      simp [hjump]
    rwa [hzero] at h
  by_contra hle
  push Not at hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_lt : φ (1 / 2) < φ 0 := by
    have hstep := hsc.2 h0_mem h1_mem zero_ne_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [harg] at hstep
    have h0_eq : φ 0 = dirichletPotential p n uD ξ := by simp [φ]
    have h1_eq : φ 1 = dirichletPotential p n uD η := by simp [φ]
    simp only [smul_eq_mul, h0_eq, h1_eq] at hstep ⊢
    linarith
  set δ := φ 0 - φ (1 / 2)
  have hδ : 0 < δ := sub_pos.mpr hhalf_lt
  have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (φ (0 + s) - φ 0) ≤ -2 * δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hconv := hsc.convexOn.2 h0_mem hhalf_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 2 * s)
      (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) (by ring)
    have harg : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by
      simp [smul_eq_mul]; ring
    rw [harg] at hconv
    simp only [zero_add, smul_eq_mul] at hconv ⊢
    have hdiff : φ s - φ 0 ≤ s * (-2 * δ) := by
      dsimp only [δ]; linarith
    calc s⁻¹ * (φ s - φ 0) ≤ s⁻¹ * (s * (-2 * δ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.1.le)
      _ = -2 * δ := by field_simp [hs.1.ne']
  have hlim := hd0.tendsto_slope_zero_right
  have hcontra : 0 ≤ -2 * δ := le_of_tendsto hlim hslope_le
  linarith

/-- Uniqueness of the free-boundary vector `ξ ∈ stefanCone n` solving the algebraic Stefan jump
system `dirichletJumpEqs p n uD ξ = 0` when `p.u n < uD`. -/
theorem unique_dirichlet_jumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) {ξ₁ ξ₂ : Fin n → ℝ} (hξ₁ : ξ₁ ∈ stefanCone n)
    (hjump₁ : ∀ j : Fin n, dirichletJumpEqs p n uD ξ₁ j = 0)
    (hξ₂ : ξ₂ ∈ stefanCone n)
    (hjump₂ : ∀ j : Fin n, dirichletJumpEqs p n uD ξ₂ j = 0) :
    ξ₁ = ξ₂ := by
  by_contra hne
  have h12 := dirichletPotential_strictMin_of_jumpEqs_zero p n huD hξ₁ hjump₁ hξ₂ (Ne.symm hne)
  have h21 := dirichletPotential_strictMin_of_jumpEqs_zero p n huD hξ₂ hjump₂ hξ₁ hne
  linarith

/-- `Theorem 1.2` (`\label{th3}`, uniqueness): for Dirichlet boundary temperature `uD > p.u 0`,
there is at most one self-similar solution `U : ℝ → ℝ` (`IsSelfSimilarDirichletSol p uD U`). -/
theorem unique_selfSimilarDirichletSol (p : StefanParams) {uD : ℝ} (_huD : p.u 0 < uD)
    {U₁ U₂ : ℝ → ℝ} (hU₁ : IsSelfSimilarDirichletSol p uD U₁)
    (hU₂ : IsSelfSimilarDirichletSol p uD U₂) :
    U₁ = U₂ := by
  rcases hU₁ with ⟨n₁, ξ₁, hlo₁, hhi₁, hcone₁, hjump₁, rfl⟩
  rcases hU₂ with ⟨n₂, ξ₂, hlo₂, hhi₂, hcone₂, hjump₂, rfl⟩
  have hn₁ : p.dirichletType uD = n₁ := p.dirichletType_eq_of_mem hlo₁ hhi₁
  have hn₂ : p.dirichletType uD = n₂ := p.dirichletType_eq_of_mem hlo₂ hhi₂
  have hn : n₁ = n₂ := hn₁.symm.trans hn₂
  subst hn
  have hξ : ξ₁ = ξ₂ := unique_dirichlet_jumpEqs_zero p n₁ hlo₁ hcone₁ hjump₁ hcone₂ hjump₂
  rw [hξ]

/-- `Theorem 1.2` (`\label{th3}`, algebraic system): for `p.u n < uD`, there exists a unique
free-boundary vector `ξ ∈ stefanCone n` solving `dirichletJumpEqs p n uD ξ = 0`. -/
theorem existsUnique_dirichletJumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) :
    ∃! ξ : Fin n → ℝ, ξ ∈ stefanCone n ∧ ∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0 := by
  obtain ⟨ξ, hξ, hjump⟩ := exists_dirichletJumpEqs_zero p n huD
  exact ⟨ξ, ⟨hξ, hjump⟩, fun η ⟨hη, hηjump⟩ ↦
    unique_dirichlet_jumpEqs_zero p n huD hη hηjump hξ hjump⟩

/-- `Theorem 1.2`: for any Dirichlet boundary temperature `u_D > u_0`, there
exists a unique self-similar solution `\eqref{3}` of problem `\eqref{1}`, `\eqref{St}`, `\eqref{2}`,
and its free boundaries minimize the strictly convex coercive potential `E_n`. -/
theorem existsUnique_selfSimilarDirichletSol (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) :
    ∃! U : ℝ → ℝ, IsSelfSimilarDirichletSol p uD U := by
  obtain ⟨U, hU⟩ := exists_selfSimilarDirichletSol p huD
  exact ⟨U, hU, fun V hV ↦ unique_selfSimilarDirichletSol p huD hV hU⟩

/-- Canonical free-boundary vector `ξ(u_D) ∈ stefanCone n` minimizing `dirichletPotential p n uD`
when `p.u n < uD` (defaulting to a canonical element of `stefanCone n` otherwise). -/
def dirichletMinimizer (p : StefanParams) (n : ℕ) (uD : ℝ) : Fin n → ℝ :=
  if huD : p.u n < uD then
    Classical.choose (exists_dirichletJumpEqs_zero p n huD)
  else
    Classical.choose (stefanCone_nonempty n)

theorem dirichletMinimizer_mem_stefanCone (p : StefanParams) (n : ℕ) (uD : ℝ) :
    dirichletMinimizer p n uD ∈ stefanCone n := by
  unfold dirichletMinimizer
  split_ifs with huD
  · exact (Classical.choose_spec (exists_dirichletJumpEqs_zero p n huD)).1
  · exact Classical.choose_spec (stefanCone_nonempty n)

theorem dirichletMinimizer_jumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) (j : Fin n) :
    dirichletJumpEqs p n uD (dirichletMinimizer p n uD) j = 0 := by
  unfold dirichletMinimizer
  rw [dite_eq_left huD]
  exact (Classical.choose_spec (exists_dirichletJumpEqs_zero p n huD)).2 j

theorem dirichletMinimizer_eq_of_jumpEqs_zero (p : StefanParams) (n : ℕ) {uD : ℝ}
    (huD : p.u n < uD) {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n)
    (hjump : ∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0) :
    dirichletMinimizer p n uD = ξ :=
  unique_dirichlet_jumpEqs_zero p n huD
    (dirichletMinimizer_mem_stefanCone p n uD)
    (dirichletMinimizer_jumpEqs_zero p n huD)
    hξ hjump

theorem dirichletMinimizer_isMinOn (p : StefanParams) (n : ℕ) {uD : ℝ} (huD : p.u n < uD) :
    IsMinOn (dirichletPotential p n uD) (stefanCone n) (dirichletMinimizer p n uD) := by
  intro η hη
  by_cases heq : η = dirichletMinimizer p n uD
  · rw [heq]; exact le_rfl
  · exact (dirichletPotential_strictMin_of_jumpEqs_zero p n huD
      (dirichletMinimizer_mem_stefanCone p n uD)
      (dirichletMinimizer_jumpEqs_zero p n huD) hη heq).le

/-- Canonical self-similar Dirichlet solution `u(ξ; u_D)` for `u_D > p.u 0`. -/
def dirichletSolution (p : StefanParams) (uD : ℝ) (x : ℝ) : ℝ :=
  let n := p.dirichletType uD
  selfSimilarTemp p n (dirichletMinimizer p n uD) uD x

theorem dirichletSolution_def (p : StefanParams) (uD x : ℝ) :
    dirichletSolution p uD x =
      selfSimilarTemp p (p.dirichletType uD)
        (dirichletMinimizer p (p.dirichletType uD) uD) uD x := rfl

theorem dirichletSolution_isSol (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) :
    IsSelfSimilarDirichletSol p uD (dirichletSolution p uD) := by
  let n := p.dirichletType uD
  have hlo : p.u n < uD := p.u_dirichletType_lt huD
  have hhi : uD ≤ p.u (n + 1) := p.le_u_dirichletType_succ uD
  exact ⟨n, dirichletMinimizer p n uD, hlo, hhi,
    dirichletMinimizer_mem_stefanCone p n uD,
    dirichletMinimizer_jumpEqs_zero p n hlo, rfl⟩

end Papers.arxiv_2608_10732

end
