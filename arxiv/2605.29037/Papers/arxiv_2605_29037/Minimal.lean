module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space", arXiv:2605.29037,
   https://arxiv.org/abs/2605.29037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29037.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimal Timelike Meridian Surfaces of Hyperbolic Type (Section 6)

Formalizes Section 6 of Victoria Bencheva and Velichka Milousheva, "Timelike meridian surfaces of
hyperbolic type in the Minkowski 4-space" (`arXiv:2605.29037v1`):
1. Reusable meridian minimal ODE equivalences (`firstKind_meridian_minimal_ode_iff`,
   `secondKind_meridian_minimal_ode_iff`) and unconditional curvature-term equivalences
   (`firstKind_curvature_term_eq_zero_iff_ode`, `secondKind_curvature_term_eq_zero_iff_ode`).
2. Repaired classification theorems for minimal first kind (`firstKind_isMinimal_iff`,
   `\ref{Th:meridSurfMin-1}`) and second kind (`secondKind_isMinimal_iff`,
   `\ref{Th:meridSurfMin-2}`) surfaces, accounting for `f > 0` and the planar zero-discriminant
   boundary `b - a² = 0` / `a² - b = 0` (`g(u) = c`).
3. Explicit zero-discriminant counterexamples (`firstKind_minimal_zero_disc_counterexample`,
   `secondKind_minimal_zero_disc_counterexample`), non-flat minimal witnesses with `b - a² > 0` and
   `a² - b > 0`, and Corollary 6.3 (`firstKind_minimal_liesInHyperplane`,
   `secondKind_minimal_liesInHyperplane`).

## Source correspondence

- `Timelike_hyperbolic_meridian_surfaces_ArXiv.tex`: Section 6
  (`\ref{Th:meridSurfMin-1}`, `\ref{Th:meridSurfMin-2}`, Corollary 6.3).

## Formalization Notes

The paper omits the zero-discriminant planar boundary `b - a² = 0` (resp. `a² - b = 0`) with
`g(u) = c` and writes `f(u) = ±√(u² + 2 a u + b)` despite standing positivity `f > 0`; both
discrepancies are repaired here and verified against `firstKindMinimalZeroDiscWitness` and
`secondKindMinimalZeroDiscWitness`.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Private Meridian ODE & Calculus Helpers -/

section ODEHelpers

private lemma sign_const_on_convex {I : Set ℝ} (hIc : Convex ℝ I) {h : ℝ → ℝ}
    (hh : ContinuousOn h I) {d : ℝ} (hd : 0 < d) (hsq : ∀ u ∈ I, h u ^ 2 = d) :
    (∀ u ∈ I, h u = Real.sqrt d) ∨ (∀ u ∈ I, h u = -Real.sqrt d) := by
  let s := Real.sqrt d
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd
  have h_pm : ∀ u ∈ I, h u = s ∨ h u = -s := fun u hu ↦ by
    have h1 : h u ^ 2 = s ^ 2 := (hsq u hu).trans (Real.sq_sqrt hd.le).symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨u₁, hu₁, hne₁⟩, ⟨u₂, hu₂, hne₂⟩⟩
  have h1 : h u₁ = -s := (h_pm u₁ hu₁).resolve_left hne₁
  have h2 : h u₂ = s := (h_pm u₂ hu₂).resolve_right hne₂
  have hord := convex_iff_ordConnected.mp hIc
  have h0_mem : 0 ∈ h '' I := by
    rcases le_total u₁ u₂ with hle | hle
    · have hsub : Icc u₁ u₂ ⊆ I := hord.out hu₁ hu₂
      have hiv : (0 : ℝ) ∈ h '' Icc u₁ u₂ :=
        intermediate_value_Icc hle (hh.mono hsub)
          ⟨by linarith [h1, hs_pos], by linarith [h2, hs_pos]⟩
      rcases hiv with ⟨u₀, hu₀, h0⟩
      exact ⟨u₀, hsub hu₀, h0⟩
    · have hsub : Icc u₂ u₁ ⊆ I := hord.out hu₂ hu₁
      have hiv : (0 : ℝ) ∈ h '' Icc u₂ u₁ :=
        intermediate_value_Icc' hle (hh.mono hsub)
          ⟨by linarith [h1, hs_pos], by linarith [h2, hs_pos]⟩
      rcases hiv with ⟨u₀, hu₀, h0⟩
      exact ⟨u₀, hsub hu₀, h0⟩
  rcases h0_mem with ⟨u₀, hu₀, h0⟩
  have hsq0 := hsq u₀ hu₀
  rw [h0, zero_pow (by norm_num)] at hsq0
  linarith

private lemma hasDerivAt_quad (a b u : ℝ) :
    HasDerivAt (fun s ↦ s ^ 2 + 2 * a * s + b) (2 * (u + a)) u := by
  have h := (((hasDerivAt_pow 2 u).fun_add ((hasDerivAt_id u).const_mul (2 * a))).add_const b)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sqrt_quad {a b u : ℝ} (hQ : 0 < u ^ 2 + 2 * a * u + b) :
    HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + 2 * a * s + b))
      ((u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b)) u := by
  have h := (hasDerivAt_quad a b u).sqrt hQ.ne'
  refine h.congr_deriv ?_
  have hs0 : Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  field_simp [hs0]

private lemma hasDerivAt_log_abs_shift_sqrt_quad {a b u : ℝ}
    (hQ : 0 < u ^ 2 + 2 * a * u + b)
    (hφ : u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0) :
    HasDerivAt (fun s ↦ Real.log |s + a + Real.sqrt (s ^ 2 + 2 * a * s + b)|)
      (1 / Real.sqrt (u ^ 2 + 2 * a * u + b)) u := by
  have hfun : (fun s ↦ Real.log |s + a + Real.sqrt (s ^ 2 + 2 * a * s + b)|) =
      fun s ↦ Real.log (s + a + Real.sqrt (s ^ 2 + 2 * a * s + b)) := by
    ext s; exact Real.log_abs _
  rw [hfun]
  have hlin : HasDerivAt (fun s ↦ s + a) 1 u := by
    simpa using (hasDerivAt_id u).add_const a
  have hφd : HasDerivAt (fun s ↦ s + a + Real.sqrt (s ^ 2 + 2 * a * s + b))
      (1 + (u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b)) u :=
    hlin.fun_add (hasDerivAt_sqrt_quad hQ)
  refine (hφd.log hφ).congr_deriv ?_
  have hs0 : Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have h1 : 1 + (u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b) =
      (u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)) / Real.sqrt (u ^ 2 + 2 * a * u + b) := by
    rw [one_add_div hs0]; ring
  rw [h1, div_div, mul_comm (Real.sqrt _), ← div_div, div_self hφ]

private lemma shift_sqrt_quad_ne_zero {a b u : ℝ} (hQ : 0 ≤ u ^ 2 + 2 * a * u + b)
    (hne : a ^ 2 ≠ b) : u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := by
  intro h0
  have h1 : u + a = -Real.sqrt (u ^ 2 + 2 * a * u + b) := by linarith
  have h2 : (u + a) ^ 2 = (-Real.sqrt (u ^ 2 + 2 * a * u + b)) ^ 2 := congrArg (· ^ 2) h1
  rw [neg_sq, Real.sq_sqrt hQ] at h2
  exact hne (by linarith)

private lemma sqrt_quad_ode_on_open {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧ f u = Real.sqrt (u ^ 2 + 2 * a * u + b))
    {u : ℝ} (hu : u ∈ I) :
    deriv f u = (u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
      deriv (deriv f) u =
        (b - a ^ 2) / ((u ^ 2 + 2 * a * u + b) * Real.sqrt (u ^ 2 + 2 * a * u + b)) ∧
      f u * deriv (deriv f) u + deriv f u ^ 2 - 1 = 0 := by
  have hdf_on : ∀ s ∈ I, deriv f s = (s + a) / Real.sqrt (s ^ 2 + 2 * a * s + b) := by
    intro s hs
    have heq : f =ᶠ[nhds s] fun t ↦ Real.sqrt (t ^ 2 + 2 * a * t + b) :=
      Filter.eventuallyEq_of_mem (hIo.mem_nhds hs) fun t ht ↦ (hf t ht).2
    rw [heq.deriv_eq]
    exact (hasDerivAt_sqrt_quad (hf s hs).1).deriv
  have hdf_u := hdf_on u hu
  have hQ := (hf u hu).1
  have hf_u := (hf u hu).2
  have hs0 : Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsq : Real.sqrt (u ^ 2 + 2 * a * u + b) ^ 2 = u ^ 2 + 2 * a * u + b := Real.sq_sqrt hQ.le
  have hd2_u : deriv (deriv f) u =
      (b - a ^ 2) / ((u ^ 2 + 2 * a * u + b) * Real.sqrt (u ^ 2 + 2 * a * u + b)) := by
    have heq2 : deriv f =ᶠ[nhds u] fun s ↦ (s + a) / Real.sqrt (s ^ 2 + 2 * a * s + b) :=
      Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) hdf_on
    rw [heq2.deriv_eq]
    have hnum : HasDerivAt (fun s ↦ s + a) 1 u := by
      simpa using (hasDerivAt_id u).add_const a
    have hquot := (hnum.fun_div (hasDerivAt_sqrt_quad hQ) hs0).deriv
    rw [hquot]
    have hnum_eq :
        1 * Real.sqrt (u ^ 2 + 2 * a * u + b) -
          (u + a) * ((u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b)) =
          (b - a ^ 2) / Real.sqrt (u ^ 2 + 2 * a * u + b) := by
      rw [eq_div_iff hs0, sub_mul, mul_assoc (u + a), div_mul_cancel₀ _ hs0, one_mul, ← sq, hsq]
      ring
    rw [hnum_eq, div_div, hsq, mul_comm (u ^ 2 + 2 * a * u + b)]
  refine ⟨hdf_u, hd2_u, ?_⟩
  rw [hf_u, hdf_u, hd2_u, div_pow, hsq]
  have hterm1 : Real.sqrt (u ^ 2 + 2 * a * u + b) *
      ((b - a ^ 2) / ((u ^ 2 + 2 * a * u + b) * Real.sqrt (u ^ 2 + 2 * a * u + b))) =
      (b - a ^ 2) / (u ^ 2 + 2 * a * u + b) := by
    rw [← mul_div_assoc, mul_comm (Real.sqrt _), mul_div_mul_right _ _ hs0]
  rw [hterm1, ← add_div, sub_eq_zero, div_eq_one_iff_eq hQ.ne']
  ring

private lemma integrate_meridian_f {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {f : ℝ → ℝ} (hf_diff : ∀ u ∈ I, DifferentiableAt ℝ f u)
    (hdf_diff : ∀ u ∈ I, DifferentiableAt ℝ (deriv f) u)
    (hf_pos : ∀ u ∈ I, 0 < f u)
    (hode : ∀ u ∈ I, f u * deriv (deriv f) u + deriv f u ^ 2 - 1 = 0) :
    ∃ a b : ℝ, ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧
      f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
      deriv f u = (u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b) := by
  let F₁ : ℝ → ℝ := fun u ↦ f u * deriv f u - u
  have hF₁_hd : ∀ u ∈ I, HasDerivAt F₁ 0 u := fun u hu ↦ by
    have hd := ((hf_diff u hu).hasDerivAt.fun_mul (hdf_diff u hu).hasDerivAt).fun_sub
      (hasDerivAt_id u)
    exact hd.congr_deriv (by linear_combination hode u hu)
  have hF₁_diff : DifferentiableOn ℝ F₁ I :=
    fun u hu ↦ (hF₁_hd u hu).differentiableAt.differentiableWithinAt
  have hF₁_deriv : ∀ u ∈ I, deriv F₁ u = 0 := fun u hu ↦ (hF₁_hd u hu).deriv
  obtain ⟨a, ha⟩ := hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected hF₁_diff hF₁_deriv
  let F₂ : ℝ → ℝ := fun u ↦ f u ^ 2 - (u ^ 2 + 2 * a * u)
  have hF₂_hd : ∀ u ∈ I, HasDerivAt F₂ 0 u := fun u hu ↦ by
    have hd := ((hf_diff u hu).hasDerivAt.pow 2).fun_sub
      ((hasDerivAt_pow 2 u).fun_add ((hasDerivAt_id u).const_mul (2 * a)))
    refine hd.congr_deriv ?_
    have ha_u : f u * deriv f u - u = a := ha u hu
    linear_combination 2 * ha_u
  have hF₂_diff : DifferentiableOn ℝ F₂ I :=
    fun u hu ↦ (hF₂_hd u hu).differentiableAt.differentiableWithinAt
  have hF₂_deriv : ∀ u ∈ I, deriv F₂ u = 0 := fun u hu ↦ (hF₂_hd u hu).deriv
  obtain ⟨b, hb⟩ := hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected hF₂_diff hF₂_deriv
  refine ⟨a, b, fun u hu ↦ ?_⟩
  have hsq : f u ^ 2 = u ^ 2 + 2 * a * u + b := by
    have hbu : f u ^ 2 - (u ^ 2 + 2 * a * u) = b := hb u hu
    linarith
  have hQ : 0 < u ^ 2 + 2 * a * u + b := by rw [← hsq]; exact sq_pos_of_pos (hf_pos u hu)
  have hfu : f u = Real.sqrt (u ^ 2 + 2 * a * u + b) := by
    rw [← hsq, Real.sqrt_sq (hf_pos u hu).le]
  have hdfu : deriv f u = (u + a) / Real.sqrt (u ^ 2 + 2 * a * u + b) := by
    have hau : f u * deriv f u - u = a := ha u hu
    have hf0 : f u ≠ 0 := (hf_pos u hu).ne'
    rw [← hfu, eq_div_iff hf0]
    linarith
  exact ⟨hQ, hfu, hdfu⟩

private lemma integrate_meridian_g {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {f g : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hg_diff : ∀ u ∈ I, DifferentiableAt ℝ g u) (hdg_cont : ContinuousOn (deriv g) I)
    {a b D : ℝ}
    (hf_eq : ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧ f u = Real.sqrt (u ^ 2 + 2 * a * u + b))
    (hdg_sq : ∀ u ∈ I, deriv g u ^ 2 = D / (u ^ 2 + 2 * a * u + b))
    (hD_ne : D ≠ 0 → a ^ 2 ≠ b) :
    0 ≤ D ∧ ∃ c sg : ℝ, (sg = 1 ∨ sg = -1) ∧
      ∀ u ∈ I,
        if D = 0 then g u = c
        else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
          g u = sg * Real.sqrt D *
            Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c := by
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨u₀, hu₀⟩ := hIn
    have hQ0 := (hf_eq u₀ hu₀).1
    have hsq0 := hdg_sq u₀ hu₀
    have h0 : 0 ≤ D / (u₀ ^ 2 + 2 * a * u₀ + b) := by rw [← hsq0]; exact sq_nonneg _
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  refine ⟨hD_nonneg, ?_⟩
  by_cases hD0 : D = 0
  · have hdg0 : ∀ u ∈ I, deriv g u = 0 := fun u hu ↦ by
      have hsq := hdg_sq u hu
      rw [hD0, zero_div] at hsq
      exact sq_eq_zero_iff.mp hsq
    have hg_diffOn : DifferentiableOn ℝ g I := fun u hu ↦ (hg_diff u hu).differentiableWithinAt
    obtain ⟨c, hc⟩ := hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected hg_diffOn hdg0
    refine ⟨c, 1, Or.inl rfl, fun u hu ↦ ?_⟩
    simp only [hD0, ↓reduceIte]
    exact hc u hu
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
    have hne : a ^ 2 ≠ b := hD_ne hD0
    have hφ_ne : ∀ u ∈ I, u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 :=
      fun u hu ↦ shift_sqrt_quad_ne_zero (hf_eq u hu).1.le hne
    have hsq_prod : ∀ u ∈ I, (f u * deriv g u) ^ 2 = D := fun u hu ↦ by
      have hQ := (hf_eq u hu).1
      rw [mul_pow, (hf_eq u hu).2, Real.sq_sqrt hQ.le, hdg_sq u hu, mul_div_cancel₀ _ hQ.ne']
    have hcont_prod : ContinuousOn (fun u ↦ f u * deriv g u) I := hf_cont.mul hdg_cont
    obtain ⟨sg, hsg, hprod⟩ : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ I, f u * deriv g u = sg * Real.sqrt D := by
      rcases sign_const_on_convex hIc hcont_prod hD_pos hsq_prod with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun u hu ↦ by rw [one_mul]; exact hpos u hu⟩
      · exact ⟨-1, Or.inr rfl, fun u hu ↦ by rw [neg_one_mul]; exact hneg u hu⟩
    let G : ℝ → ℝ :=
      fun u ↦ g u - sg * Real.sqrt D * Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)|
    have hG_hd : ∀ u ∈ I, HasDerivAt G 0 u := fun u hu ↦ by
      have hQ := (hf_eq u hu).1
      have hlog := hasDerivAt_log_abs_shift_sqrt_quad hQ (hφ_ne u hu)
      have hd := (hg_diff u hu).hasDerivAt.fun_sub (hlog.const_mul (sg * Real.sqrt D))
      refine hd.congr_deriv ?_
      have hpu : f u * deriv g u = sg * Real.sqrt D := hprod u hu
      rw [(hf_eq u hu).2] at hpu
      have hs0 : Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hdg_u : deriv g u = sg * Real.sqrt D / Real.sqrt (u ^ 2 + 2 * a * u + b) :=
        eq_div_of_mul_eq hs0 (by rw [mul_comm]; exact hpu)
      rw [hdg_u]
      ring
    have hG_diff : DifferentiableOn ℝ G I :=
      fun u hu ↦ (hG_hd u hu).differentiableAt.differentiableWithinAt
    have hG_deriv : ∀ u ∈ I, deriv G u = 0 := fun u hu ↦ (hG_hd u hu).deriv
    obtain ⟨c, hc⟩ := hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected hG_diff hG_deriv
    refine ⟨c, sg, hsg, fun u hu ↦ ?_⟩
    simp only [hD0, ↓reduceIte]
    exact ⟨hφ_ne u hu, by have hcu : G u = c := hc u hu; dsimp [G] at hcu; linarith⟩

private lemma meridian_g_deriv_zero_or_ne {I : Set ℝ} (hIo : IsOpen I) {g : ℝ → ℝ}
    {a b c sg D : ℝ} (hD : 0 ≤ D) (hsg : sg = 1 ∨ sg = -1)
    (hg : ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧
      (if D = 0 then g u = c
       else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
         g u = sg * Real.sqrt D *
           Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c))
    {u : ℝ} (hu : u ∈ I) :
    (D = 0 ∧ deriv g u = 0 ∧ deriv (deriv g) u = 0) ∨ deriv g u ≠ 0 := by
  by_cases hD0 : D = 0
  · have hg_eq : ∀ s ∈ I, g s = c := fun s hs ↦ by
      have hs' := (hg s hs).2
      simpa only [hD0, ↓reduceIte] using hs'
    have hdg_on : ∀ s ∈ I, deriv g s = 0 := fun s hs ↦ by
      have hs_eq : g =ᶠ[nhds s] fun _ ↦ c :=
        Filter.eventuallyEq_of_mem (hIo.mem_nhds hs) hg_eq
      rw [hs_eq.deriv_eq, deriv_const]
    have heq_dg : deriv g =ᶠ[nhds u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) hdg_on
    exact Or.inl ⟨hD0, hdg_on u hu, by rw [heq_dg.deriv_eq, deriv_const]⟩
  · have hD_pos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    have heq_g : g =ᶠ[nhds u] fun s ↦ sg * Real.sqrt D *
        Real.log |s + a + Real.sqrt (s ^ 2 + 2 * a * s + b)| + c :=
      Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) fun s hs ↦ by
        have hs' := (hg s hs).2
        simp only [hD0, ↓reduceIte] at hs'
        exact hs'.2
    have hu' := (hg u hu).2
    simp only [hD0, ↓reduceIte] at hu'
    have hlog := hasDerivAt_log_abs_shift_sqrt_quad (hg u hu).1 hu'.1
    have hdg_u : deriv g u =
        sg * Real.sqrt D * (1 / Real.sqrt (u ^ 2 + 2 * a * u + b)) := by
      rw [heq_g.deriv_eq]
      exact ((hlog.const_mul (sg * Real.sqrt D)).add_const c).deriv
    right
    rw [hdg_u]
    have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
    have h1 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have h2 : Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 := (Real.sqrt_pos.mpr (hg u hu).1).ne'
    exact mul_ne_zero (mul_ne_zero hsg0 h1) (one_div_ne_zero h2)

private lemma zero_disc_sq_id {f : ℝ → ℝ} {I : Set ℝ} (hI : I = Ioi 0)
    (hf : ∀ u, f u = u) {a b : ℝ}
    (hprof : ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧
      (f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∨
        f u = -Real.sqrt (u ^ 2 + 2 * a * u + b))) :
    a = 0 ∧ b = 0 := by
  have h1 := hprof 1 (by rw [hI]; exact mem_Ioi.mpr one_pos)
  have h2 := hprof 2 (by rw [hI]; exact mem_Ioi.mpr (by norm_num))
  have hf1 : (1 : ℝ) ^ 2 = 1 ^ 2 + 2 * a * 1 + b := by
    rcases h1.2 with h | h <;> have hsq := congrArg (· ^ 2) h <;> rw [hf] at hsq
    · rwa [Real.sq_sqrt h1.1.le] at hsq
    · rwa [neg_sq, Real.sq_sqrt h1.1.le] at hsq
  have hf2 : (2 : ℝ) ^ 2 = 2 ^ 2 + 2 * a * 2 + b := by
    rcases h2.2 with h | h <;> have hsq := congrArg (· ^ 2) h <;> rw [hf] at hsq
    · rwa [Real.sq_sqrt h2.1.le] at hsq
    · rwa [neg_sq, Real.sq_sqrt h2.1.le] at hsq
  exact ⟨by linarith, by linarith⟩

end ODEHelpers

/-! ### 2. Reusable Meridian Minimal ODE & Curvature-Term Equivalences -/

section MeridianMinimalODE

/-- First kind minimal meridian ODE equivalence: `f f'' + f'^2 - 1 = 0` on `S.I` holds iff
`(f, g)` has the explicit hyperbolic/logarithmic or planar (`b - a² = 0`) profile. -/
theorem firstKind_meridian_minimal_ode_iff (S : FirstKindMeridianSurface) :
    (∀ u ∈ S.I, S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1 = 0) ↔
      ∃ a b c sg : ℝ, 0 ≤ b - a ^ 2 ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧
          S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
          (if b - a ^ 2 = 0 then S.g u = c
           else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
             S.g u = sg * Real.sqrt (b - a ^ 2) *
               Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c) := by
  constructor
  · intro hode
    obtain ⟨a, b, hab⟩ := integrate_meridian_f S.isOpen_I S.convex_I
      (fun _ hu ↦ S.differentiableAt_f hu) (fun _ hu ↦ S.differentiableAt_deriv_f hu)
      S.pos_f hode
    have hdg_sq : ∀ u ∈ S.I, deriv S.g u ^ 2 = (b - a ^ 2) / (u ^ 2 + 2 * a * u + b) := by
      intro u hu
      obtain ⟨hQ, _, hdf⟩ := hab u hu
      have hspd := S.unitSpeed_meridian u hu
      rw [hdf, div_pow, Real.sq_sqrt hQ.le] at hspd
      have hmul := congrArg (· * (u ^ 2 + 2 * a * u + b)) hspd
      rw [add_mul, div_mul_cancel₀ _ hQ.ne', one_mul] at hmul
      rw [eq_div_iff hQ.ne']
      linarith
    obtain ⟨hD, c, sg, hsg, hformula⟩ := integrate_meridian_g S.isOpen_I S.convex_I S.nonempty_I
      S.continuousOn_f (fun _ hu ↦ S.differentiableAt_g hu) S.continuousOn_deriv_g
      (fun u hu ↦ ⟨(hab u hu).1, (hab u hu).2.1⟩) hdg_sq (fun hD0 h ↦ hD0 (by linarith))
    exact ⟨a, b, c, sg, hD, hsg, fun u hu ↦
      ⟨(hab u hu).1, (hab u hu).2.1, hformula u hu⟩⟩
  · rintro ⟨a, b, _, _, _, _, hprof⟩ u hu
    exact (sqrt_quad_ode_on_open S.isOpen_I
      (fun s hs ↦ ⟨(hprof s hs).1, (hprof s hs).2.1⟩) hu).2.2

/-- Second kind minimal meridian ODE equivalence: `f f'' + f'^2 - 1 = 0` on `S.I` holds iff
`(f, g)` has the explicit hyperbolic/logarithmic or planar (`a² - b = 0`) profile. -/
theorem secondKind_meridian_minimal_ode_iff (S : SecondKindMeridianSurface) :
    (∀ u ∈ S.I, S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1 = 0) ↔
      ∃ a b c sg : ℝ, 0 ≤ a ^ 2 - b ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧
          S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
          (if a ^ 2 - b = 0 then S.g u = c
           else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
             S.g u = sg * Real.sqrt (a ^ 2 - b) *
               Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c) := by
  constructor
  · intro hode
    obtain ⟨a, b, hab⟩ := integrate_meridian_f S.isOpen_I S.convex_I
      (fun _ hu ↦ S.differentiableAt_f hu) (fun _ hu ↦ S.differentiableAt_deriv_f hu)
      S.pos_f hode
    have hdg_sq : ∀ u ∈ S.I, deriv S.g u ^ 2 = (a ^ 2 - b) / (u ^ 2 + 2 * a * u + b) := by
      intro u hu
      obtain ⟨hQ, _, hdf⟩ := hab u hu
      have hspd := S.unitSpeed_meridian u hu
      rw [hdf, div_pow, Real.sq_sqrt hQ.le] at hspd
      have hmul := congrArg (· * (u ^ 2 + 2 * a * u + b)) hspd
      rw [sub_mul, div_mul_cancel₀ _ hQ.ne', one_mul] at hmul
      rw [eq_div_iff hQ.ne']
      linarith
    obtain ⟨hD, c, sg, hsg, hformula⟩ := integrate_meridian_g S.isOpen_I S.convex_I S.nonempty_I
      S.continuousOn_f (fun _ hu ↦ S.differentiableAt_g hu) S.continuousOn_deriv_g
      (fun u hu ↦ ⟨(hab u hu).1, (hab u hu).2.1⟩) hdg_sq (fun hD0 h ↦ hD0 (by linarith))
    exact ⟨a, b, c, sg, hD, hsg, fun u hu ↦
      ⟨(hab u hu).1, (hab u hu).2.1, hformula u hu⟩⟩
  · rintro ⟨a, b, _, _, _, _, hprof⟩ u hu
    exact (sqrt_quad_ode_on_open S.isOpen_I
      (fun s hs ↦ ⟨(hprof s hs).1, (hprof s hs).2.1⟩) hu).2.2

/-- First kind equivalence between vanishing meridian curvature term `f κ_m + g' = 0` and the
second-order ODE `f f'' + f'^2 - 1 = 0`, handling the `g' = 0` (`b - a² = 0`) boundary case. -/
theorem firstKind_curvature_term_eq_zero_iff_ode (S : FirstKindMeridianSurface) :
    (∀ u ∈ S.I, S.f u * S.kappaM u + deriv S.g u = 0) ↔
      ∀ u ∈ S.I, S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1 = 0 := by
  constructor
  · intro hterm u hu
    have hmul := S.deriv_g_mul_curvature_term hu
    rw [hterm u hu, mul_zero] at hmul
    linarith
  · intro hode
    obtain ⟨a, b, c, sg, hD, hsg, hfg⟩ := (firstKind_meridian_minimal_ode_iff S).mp hode
    intro u hu
    rcases meridian_g_deriv_zero_or_ne S.isOpen_I hD hsg
        (fun s hs ↦ ⟨(hfg s hs).1, (hfg s hs).2.2⟩) hu with
      ⟨_, hdg0, hd2g0⟩ | hdg_ne
    · have hkm : S.kappaM u = 0 := by
        rw [FirstKindMeridianSurface.kappaM_def, hdg0, hd2g0, mul_zero, zero_mul, sub_zero]
      rw [hkm, hdg0, mul_zero, add_zero]
    · have hmul := S.deriv_g_mul_curvature_term hu
      rw [hode u hu, neg_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hdg_ne

/-- Second kind equivalence between vanishing meridian curvature term `f κ_m + g' = 0` and the
second-order ODE `f f'' + f'^2 - 1 = 0`, handling the `g' = 0` (`a² - b = 0`) boundary case. -/
theorem secondKind_curvature_term_eq_zero_iff_ode (S : SecondKindMeridianSurface) :
    (∀ u ∈ S.I, S.f u * S.kappaM u + deriv S.g u = 0) ↔
      ∀ u ∈ S.I, S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1 = 0 := by
  constructor
  · intro hterm u hu
    have hmul := S.deriv_g_mul_curvature_term hu
    rw [hterm u hu, mul_zero] at hmul
    exact hmul.symm
  · intro hode
    obtain ⟨a, b, c, sg, hD, hsg, hfg⟩ := (secondKind_meridian_minimal_ode_iff S).mp hode
    intro u hu
    rcases meridian_g_deriv_zero_or_ne S.isOpen_I hD hsg
        (fun s hs ↦ ⟨(hfg s hs).1, (hfg s hs).2.2⟩) hu with
      ⟨_, hdg0, hd2g0⟩ | hdg_ne
    · have hkm : S.kappaM u = 0 := by
        rw [SecondKindMeridianSurface.kappaM_def, hdg0, hd2g0, mul_zero, zero_mul, sub_zero]
      rw [hkm, hdg0, mul_zero, add_zero]
    · have hmul := S.deriv_g_mul_curvature_term hu
      rw [hode u hu] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hdg_ne

end MeridianMinimalODE

/-! ### 3. Repaired Theorems 6.1, 6.2 & Corollary 6.3 -/

section ClassificationAndCorollaries

/-- **Theorem 6.1** (`\ref{Th:meridSurfMin-1}`, repaired): a timelike first kind meridian surface
`M^I_m` is minimal iff `κ ≡ 0` on `J` and `(f, g)` has `f(u) = √(u² + 2 a u + b) > 0` with
`b - a² ≥ 0`, giving `g(u) = c` on the zero-discriminant planar boundary `b - a² = 0` and
`g(u) = ±√(b - a²) log |u + a + √(u² + 2 a u + b)| + c` when `b - a² > 0`. -/
theorem firstKind_isMinimal_iff (S : FirstKindMeridianSurface) :
    S.IsMinimal ↔
      (∀ v ∈ S.J, S.kappa v = 0) ∧
        ∃ a b c sg : ℝ, 0 ≤ b - a ^ 2 ∧ (sg = 1 ∨ sg = -1) ∧
          ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧
            S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
            (if b - a ^ 2 = 0 then S.g u = c
             else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
               S.g u = sg * Real.sqrt (b - a ^ 2) *
                 Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c) := by
  rw [← firstKind_meridian_minimal_ode_iff, ← firstKind_curvature_term_eq_zero_iff_ode,
    FirstKindMeridianSurface.isMinimal_iff]
  constructor
  · intro hmin
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    exact ⟨fun v hv ↦ ((S.meanCurvVec_eq_zero_iff hu₀ hv).mp (hmin u₀ hu₀ v hv)).1,
      fun u hu ↦ ((S.meanCurvVec_eq_zero_iff hu hv₀).mp (hmin u hu v₀ hv₀)).2⟩
  · rintro ⟨hk, hterm⟩ u hu v hv
    exact (S.meanCurvVec_eq_zero_iff hu hv).mpr ⟨hk v hv, hterm u hu⟩

/-- **Theorem 6.2** (`\ref{Th:meridSurfMin-2}`, repaired): a timelike second kind meridian surface
`M^{II}_m` is minimal iff `κ ≡ 0` on `J` and `(f, g)` has `f(u) = √(u² + 2 a u + b) > 0` with
`a² - b ≥ 0`, giving `g(u) = c` on the zero-discriminant planar boundary `a² - b = 0` and
`g(u) = ±√(a² - b) log |u + a + √(u² + 2 a u + b)| + c` when `a² - b > 0`. -/
theorem secondKind_isMinimal_iff (S : SecondKindMeridianSurface) :
    S.IsMinimal ↔
      (∀ v ∈ S.J, S.kappa v = 0) ∧
        ∃ a b c sg : ℝ, 0 ≤ a ^ 2 - b ∧ (sg = 1 ∨ sg = -1) ∧
          ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧
            S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
            (if a ^ 2 - b = 0 then S.g u = c
             else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
               S.g u = sg * Real.sqrt (a ^ 2 - b) *
                 Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c) := by
  rw [← secondKind_meridian_minimal_ode_iff, ← secondKind_curvature_term_eq_zero_iff_ode,
    SecondKindMeridianSurface.isMinimal_iff]
  constructor
  · intro hmin
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    exact ⟨fun v hv ↦ ((S.meanCurvVec_eq_zero_iff hu₀ hv).mp (hmin u₀ hu₀ v hv)).1,
      fun u hu ↦ ((S.meanCurvVec_eq_zero_iff hu hv₀).mp (hmin u hu v₀ hv₀)).2⟩
  · rintro ⟨hk, hterm⟩ u hu v hv
    exact (S.meanCurvVec_eq_zero_iff hu hv).mpr ⟨hk v hv, hterm u hu⟩

/-- **Corollary 6.3** (first kind): every minimal timelike first kind meridian surface `M^I_m`
lies in an affine hyperplane of `R^4_1`. -/
theorem firstKind_minimal_liesInHyperplane {S : FirstKindMeridianSurface} (hmin : S.IsMinimal) :
    S.LiesInHyperplane :=
  S.liesInHyperplane_of_kappa_eq_zero ((firstKind_isMinimal_iff S).mp hmin).1

/-- **Corollary 6.3** (second kind): every minimal timelike second kind meridian surface `M^{II}_m`
lies in an affine hyperplane of `R^4_1`. -/
theorem secondKind_minimal_liesInHyperplane {S : SecondKindMeridianSurface} (hmin : S.IsMinimal) :
    S.LiesInHyperplane :=
  S.liesInHyperplane_of_kappa_eq_zero ((secondKind_isMinimal_iff S).mp hmin).1

end ClassificationAndCorollaries

/-! ### 4. Counterexamples and Non-Flat Minimal Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample to the strict discriminant `b - a² > 0` in the paper's Theorem 6.1:
`firstKindMinimalZeroDiscWitness` (`f(u) = u`, `g(u) = 0`, `κ ≡ 0` on `(0, ∞)`) is minimal, yet
no constants `a, b, c, sg` with `b - a² > 0` realize `(f, g)`. -/
theorem firstKind_minimal_zero_disc_counterexample :
    firstKindMinimalZeroDiscWitness.IsMinimal ∧
      ¬ ∃ a b c sg : ℝ, 0 < b - a ^ 2 ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ firstKindMinimalZeroDiscWitness.I,
          0 < u ^ 2 + 2 * a * u + b ∧
          (firstKindMinimalZeroDiscWitness.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∨
            firstKindMinimalZeroDiscWitness.f u = -Real.sqrt (u ^ 2 + 2 * a * u + b)) ∧
          firstKindMinimalZeroDiscWitness.g u = sg * Real.sqrt (b - a ^ 2) *
            Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c := by
  refine ⟨firstKindMinimalZeroDiscWitness_isMinimal.1, ?_⟩
  rintro ⟨a, b, _, _, hD, _, hprof⟩
  obtain ⟨rfl, rfl⟩ := zero_disc_sq_id firstKindMinimalZeroDiscWitness_I
    firstKindMinimalZeroDiscWitness_f fun u hu ↦ ⟨(hprof u hu).1, (hprof u hu).2.1⟩
  norm_num at hD

/-- Counterexample to the strict discriminant `a² - b > 0` in the paper's Theorem 6.2:
`secondKindMinimalZeroDiscWitness` (`f(u) = u`, `g(u) = 0`, `κ ≡ 0` on `(0, ∞)`) is minimal, yet
no constants `a, b, c, sg` with `a² - b > 0` realize `(f, g)`. -/
theorem secondKind_minimal_zero_disc_counterexample :
    secondKindMinimalZeroDiscWitness.IsMinimal ∧
      ¬ ∃ a b c sg : ℝ, 0 < a ^ 2 - b ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ secondKindMinimalZeroDiscWitness.I,
          0 < u ^ 2 + 2 * a * u + b ∧
          (secondKindMinimalZeroDiscWitness.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∨
            secondKindMinimalZeroDiscWitness.f u = -Real.sqrt (u ^ 2 + 2 * a * u + b)) ∧
          secondKindMinimalZeroDiscWitness.g u = sg * Real.sqrt (a ^ 2 - b) *
            Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c := by
  refine ⟨secondKindMinimalZeroDiscWitness_isMinimal.1, ?_⟩
  rintro ⟨a, b, _, _, hD, _, hprof⟩
  obtain ⟨rfl, rfl⟩ := zero_disc_sq_id secondKindMinimalZeroDiscWitness_I
    secondKindMinimalZeroDiscWitness_f fun u hu ↦ ⟨(hprof u hu).1, (hprof u hu).2.1⟩
  norm_num at hD

/-- Non-flat minimal first kind witness (`a = 0`, `b = 1`, `b - a² = 1 > 0` on `ℝ`):
`f(u) = √(u² + 1)`, `g(u) = log |u + √(u² + 1)|`, `κ ≡ 0`. -/
noncomputable def firstKindMinimalNonFlatWitness : FirstKindMeridianSurface :=
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + 2 * 0 * u + 1)
  let g : ℝ → ℝ := fun u ↦ Real.log (u + 0 + Real.sqrt (u ^ 2 + 2 * 0 * u + 1))
  have hQ : ∀ u : ℝ, 0 < u ^ 2 + 2 * 0 * u + 1 := fun u ↦ by linarith [sq_nonneg u]
  have hφ : ∀ u : ℝ, u + 0 + Real.sqrt (u ^ 2 + 2 * 0 * u + 1) ≠ 0 :=
    fun u ↦ shift_sqrt_quad_ne_zero (hQ u).le (by norm_num)
  have hf_sm : ContDiffOn ℝ ⊤ f Set.univ :=
    (((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)).add contDiff_const).contDiffOn.sqrt
      fun u _ ↦ (hQ u).ne'
  have hg_sm : ContDiffOn ℝ ⊤ g Set.univ :=
    (((contDiff_id.add contDiff_const).contDiffOn).add hf_sm).log fun u _ ↦ hφ u
  mkFirstKindOfConstSphere Set.univ isOpen_univ convex_univ ⟨0, mem_univ 0⟩ f g hf_sm hg_sm
    (fun u _ ↦ Real.sqrt_pos.mpr (hQ u))
    (fun u _ ↦ by
      have hdf : deriv f u = (u + 0) / Real.sqrt (u ^ 2 + 2 * 0 * u + 1) :=
        (hasDerivAt_sqrt_quad (hQ u)).deriv
      have hdg : deriv g u = 1 / Real.sqrt (u ^ 2 + 2 * 0 * u + 1) := by
        have hfun : g = fun s ↦ Real.log |s + 0 + Real.sqrt (s ^ 2 + 2 * 0 * s + 1)| := by
          ext s; exact (Real.log_abs _).symm
        rw [hfun]
        exact (hasDerivAt_log_abs_shift_sqrt_quad (hQ u) (hφ u)).deriv
      rw [hdf, hdg, div_pow, div_pow, Real.sq_sqrt (hQ u).le, ← add_div,
        div_eq_one_iff_eq (hQ u).ne']
      ring) 0

theorem firstKindMinimalNonFlatWitness_I :
    firstKindMinimalNonFlatWitness.I = Set.univ :=
  mkFirstKindOfConstSphere_I
theorem firstKindMinimalNonFlatWitness_J :
    firstKindMinimalNonFlatWitness.J = Set.univ :=
  mkFirstKindOfConstSphere_J
theorem firstKindMinimalNonFlatWitness_f (u : ℝ) :
    firstKindMinimalNonFlatWitness.f u = Real.sqrt (u ^ 2 + 2 * 0 * u + 1) :=
  congrFun mkFirstKindOfConstSphere_f u
theorem firstKindMinimalNonFlatWitness_g (u : ℝ) :
    firstKindMinimalNonFlatWitness.g u =
      Real.log (u + 0 + Real.sqrt (u ^ 2 + 2 * 0 * u + 1)) :=
  congrFun mkFirstKindOfConstSphere_g u
theorem firstKindMinimalNonFlatWitness_kappa (v : ℝ) :
    firstKindMinimalNonFlatWitness.kappa v = 0 :=
  kappa_mkFirstKindOfConstSphere v

theorem firstKindMinimalNonFlatWitness_props :
    firstKindMinimalNonFlatWitness.IsMinimal ∧
      ¬ firstKindMinimalNonFlatWitness.IsFlat ∧
      firstKindMinimalNonFlatWitness.LiesInHyperplane := by
  have hmin : firstKindMinimalNonFlatWitness.IsMinimal := by
    rw [firstKind_isMinimal_iff]
    refine ⟨fun v _ ↦ firstKindMinimalNonFlatWitness_kappa v, 0, 1, 0, 1, by norm_num,
      Or.inl rfl, fun u _ ↦ ?_⟩
    have hQ : 0 < u ^ 2 + 2 * 0 * u + 1 := by linarith [sq_nonneg u]
    have hφ : u + 0 + Real.sqrt (u ^ 2 + 2 * 0 * u + 1) ≠ 0 :=
      shift_sqrt_quad_ne_zero hQ.le (by norm_num)
    refine ⟨hQ, firstKindMinimalNonFlatWitness_f u, ?_⟩
    simp only [show (1 : ℝ) - 0 ^ 2 ≠ 0 by norm_num, ↓reduceIte]
    refine ⟨hφ, ?_⟩
    rw [firstKindMinimalNonFlatWitness_g u, Real.log_abs]
    norm_num
  have hnotFlat : ¬ firstKindMinimalNonFlatWitness.IsFlat := by
    intro hflat
    have h0mem : (0 : ℝ) ∈ firstKindMinimalNonFlatWitness.I := by
      rw [firstKindMinimalNonFlatWitness_I]; exact mem_univ 0
    have h0v : (0 : ℝ) ∈ firstKindMinimalNonFlatWitness.J := by
      rw [firstKindMinimalNonFlatWitness_J]; exact mem_univ 0
    have h0 := (FirstKindMeridianSurface.isFlat_iff _).mp hflat 0 h0mem 0 h0v
    rw [firstKindMinimalNonFlatWitness.gaussCurv_eq h0mem h0v] at h0
    have hd2 := (sqrt_quad_ode_on_open firstKindMinimalNonFlatWitness.isOpen_I (a := 0) (b := 1)
      (fun u _ ↦ ⟨by linarith [sq_nonneg u], firstKindMinimalNonFlatWitness_f u⟩) h0mem).2.1
    have hf0 : firstKindMinimalNonFlatWitness.f 0 = 1 := by
      rw [firstKindMinimalNonFlatWitness_f]; norm_num
    have hd2_val : deriv (deriv firstKindMinimalNonFlatWitness.f) 0 = 1 := by
      rw [hd2]; norm_num
    rw [hd2_val, hf0] at h0
    norm_num at h0
  exact ⟨hmin, hnotFlat, firstKind_minimal_liesInHyperplane hmin⟩

/-- Non-flat minimal second kind witness (`a = 2`, `b = 1`, `a² - b = 3 > 0` on `(0, ∞)`):
`f(u) = √(u² + 4 u + 1)`, `g(u) = √3 log |u + 2 + √(u² + 4 u + 1)|`, `κ ≡ 0`. -/
noncomputable def secondKindMinimalNonFlatWitness : SecondKindMeridianSurface :=
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + 2 * 2 * u + 1)
  let g : ℝ → ℝ := fun u ↦ Real.sqrt 3 * Real.log (u + 2 + Real.sqrt (u ^ 2 + 2 * 2 * u + 1))
  have hQ : ∀ u ∈ Ioi (0 : ℝ), 0 < u ^ 2 + 2 * 2 * u + 1 := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu
    nlinarith
  have hφ : ∀ u ∈ Ioi (0 : ℝ), u + 2 + Real.sqrt (u ^ 2 + 2 * 2 * u + 1) ≠ 0 :=
    fun u hu ↦ shift_sqrt_quad_ne_zero (hQ u hu).le (by norm_num)
  have hf_sm : ContDiffOn ℝ ⊤ f (Ioi 0) :=
    (((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)).add contDiff_const).contDiffOn.sqrt
      fun u hu ↦ (hQ u hu).ne'
  have hg_sm : ContDiffOn ℝ ⊤ g (Ioi 0) :=
    contDiffOn_const.mul
      ((((contDiff_id.add contDiff_const).contDiffOn).add hf_sm).log fun u hu ↦ hφ u hu)
  mkSecondKindOfGeodesic (Ioi 0) isOpen_Ioi (convex_Ioi 0) ⟨1, mem_Ioi.mpr one_pos⟩ f g
    hf_sm hg_sm (fun u hu ↦ Real.sqrt_pos.mpr (hQ u hu))
    (fun u hu ↦ by
      have hdf : deriv f u = (u + 2) / Real.sqrt (u ^ 2 + 2 * 2 * u + 1) :=
        (hasDerivAt_sqrt_quad (hQ u hu)).deriv
      have hdg : deriv g u = Real.sqrt 3 / Real.sqrt (u ^ 2 + 2 * 2 * u + 1) := by
        have hfun : g = fun s ↦
            Real.sqrt 3 * Real.log |s + 2 + Real.sqrt (s ^ 2 + 2 * 2 * s + 1)| := by
          ext s; rw [Real.log_abs]
        rw [hfun]
        have hd := ((hasDerivAt_log_abs_shift_sqrt_quad (hQ u hu) (hφ u hu)).const_mul
          (Real.sqrt 3)).deriv
        rw [hd]
        ring
      rw [hdf, hdg, div_pow, div_pow, Real.sq_sqrt (hQ u hu).le, Real.sq_sqrt (by norm_num),
        ← sub_div, div_eq_one_iff_eq (hQ u hu).ne']
      ring)

theorem secondKindMinimalNonFlatWitness_I :
    secondKindMinimalNonFlatWitness.I = Ioi 0 :=
  mkSecondKindOfGeodesic_I
theorem secondKindMinimalNonFlatWitness_J :
    secondKindMinimalNonFlatWitness.J = Set.univ :=
  mkSecondKindOfGeodesic_J
theorem secondKindMinimalNonFlatWitness_f (u : ℝ) :
    secondKindMinimalNonFlatWitness.f u = Real.sqrt (u ^ 2 + 2 * 2 * u + 1) :=
  congrFun mkSecondKindOfGeodesic_f u
theorem secondKindMinimalNonFlatWitness_g (u : ℝ) :
    secondKindMinimalNonFlatWitness.g u =
      Real.sqrt 3 * Real.log (u + 2 + Real.sqrt (u ^ 2 + 2 * 2 * u + 1)) :=
  congrFun mkSecondKindOfGeodesic_g u
theorem secondKindMinimalNonFlatWitness_kappa (v : ℝ) :
    secondKindMinimalNonFlatWitness.kappa v = 0 :=
  kappa_mkSecondKindOfGeodesic v

theorem secondKindMinimalNonFlatWitness_props :
    secondKindMinimalNonFlatWitness.IsMinimal ∧
      ¬ secondKindMinimalNonFlatWitness.IsFlat ∧
      secondKindMinimalNonFlatWitness.LiesInHyperplane := by
  have hmin : secondKindMinimalNonFlatWitness.IsMinimal := by
    rw [secondKind_isMinimal_iff]
    refine ⟨fun v _ ↦ secondKindMinimalNonFlatWitness_kappa v, 2, 1, 0, 1, by norm_num,
      Or.inl rfl, fun u hu ↦ ?_⟩
    rw [secondKindMinimalNonFlatWitness_I] at hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hQ : 0 < u ^ 2 + 2 * 2 * u + 1 := by nlinarith
    have hφ : u + 2 + Real.sqrt (u ^ 2 + 2 * 2 * u + 1) ≠ 0 :=
      shift_sqrt_quad_ne_zero hQ.le (by norm_num)
    refine ⟨hQ, secondKindMinimalNonFlatWitness_f u, ?_⟩
    simp only [show (2 : ℝ) ^ 2 - 1 ≠ 0 by norm_num, ↓reduceIte]
    refine ⟨hφ, ?_⟩
    rw [secondKindMinimalNonFlatWitness_g u, Real.log_abs]
    norm_num
  have hnotFlat : ¬ secondKindMinimalNonFlatWitness.IsFlat := by
    intro hflat
    have h1mem : (1 : ℝ) ∈ secondKindMinimalNonFlatWitness.I := by
      rw [secondKindMinimalNonFlatWitness_I]; exact mem_Ioi.mpr one_pos
    have h0v : (0 : ℝ) ∈ secondKindMinimalNonFlatWitness.J := by
      rw [secondKindMinimalNonFlatWitness_J]; exact mem_univ 0
    have h0 := (SecondKindMeridianSurface.isFlat_iff _).mp hflat 1 h1mem 0 h0v
    rw [secondKindMinimalNonFlatWitness.gaussCurv_eq h1mem h0v] at h0
    have hd2 := (sqrt_quad_ode_on_open secondKindMinimalNonFlatWitness.isOpen_I (a := 2) (b := 1)
      (fun u hu ↦ ⟨by
        rw [secondKindMinimalNonFlatWitness_I] at hu
        have hu0 : 0 < u := mem_Ioi.mp hu
        nlinarith, secondKindMinimalNonFlatWitness_f u⟩) h1mem).2.1
    rw [hd2] at h0
    have hf1 : secondKindMinimalNonFlatWitness.f 1 = Real.sqrt 6 := by
      rw [secondKindMinimalNonFlatWitness_f]; norm_num
    rw [hf1] at h0
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hnorm : ((1 ^ 2 + 2 * 2 * 1 + 1 : ℝ) * Real.sqrt (1 ^ 2 + 2 * 2 * 1 + 1)) =
        6 * Real.sqrt 6 := by norm_num
    rw [hnorm] at h0
    have hdiv := (div_eq_zero_iff.mp h0).resolve_right hs6
    have hdiv2 := (div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero (by norm_num) hs6)
    norm_num at hdiv2
  exact ⟨hmin, hnotFlat, secondKind_minimal_liesInHyperplane hmin⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2605_29037
