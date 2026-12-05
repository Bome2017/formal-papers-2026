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

import PaperLib.Analysis.ODE.ConstCoeffODE.ExponentialBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Timelike Meridian Surfaces of Hyperbolic Type with Constant Gauss Curvature (Section 5)

Formalizes Section 5 of Victoria Bencheva and Velichka Milousheva, "Timelike meridian surfaces
of hyperbolic type in the Minkowski 4-space" (`arXiv:2605.29037v1`):
1. Global sign-constancy lemmas (`eq_or_eq_neg_of_continuousOn_sq_eq`,
   `firstKind_deriv_g_sign_of_gaussCurv_ne_zero`, `secondKind_deriv_g_sign_of_gaussCurv_ne_zero`).
2. Flat meridian surface classifications (`firstKind_isFlat_iff`, `secondKind_isFlat_iff`).
3. Constant non-zero Gauss curvature classifications (`firstKind_hasConstGaussCurv_iff`,
   `secondKind_hasConstGaussCurv_iff`), proved via `ODE.sinusoidalBasisOn` and
   `ODE.expMonomialBasisOn` on `ODE.constCoeffSolSpaceOn`.
4. Explicit smooth concrete witnesses realizing `K₀ = 0`, `K₀ = 1`, and `K₀ = -1` for both kinds.

## Source correspondence

- `Timelike_hyperbolic_meridian_surfaces_ArXiv.tex`: Section 5
  (`\ref{Th:meridSurfFlat}`, `\ref{Th:meridSurfFlat2}`, `\ref{Th:meridSurfConstK}`,
  `\ref{Th:meridSurfConstK2}`).

## Formalization Notes

None for Section 5; the classifications hold unconditionally on nonempty open convex parameter
intervals, with a global sign `sg ∈ {1, -1}` in the non-zero curvature cases because `K₀ ≠ 0`
forces `g'(u) ≠ 0` everywhere on `I`.
-/

public section

open Real Set PaperLib

namespace Papers.arxiv_2605_29037

/-! ### 1. Global Sign Constancy and Second-Order ODE Helpers -/

section Helpers

private lemma sign_const_of_continuousOn_ne_zero {I : Set ℝ} (hIc : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hne : ∀ u ∈ I, φ u ≠ 0) :
    (∀ u ∈ I, 0 < φ u) ∨ (∀ u ∈ I, φ u < 0) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨u₁, hu₁, h1le⟩, ⟨u₂, hu₂, h2ge⟩⟩
  have h1 : φ u₁ < 0 := lt_of_le_of_ne h1le (hne u₁ hu₁)
  have h2 : 0 < φ u₂ := lt_of_le_of_ne h2ge (hne u₂ hu₂).symm
  have hord := convex_iff_ordConnected.mp hIc
  have h0 : ∃ u₀ ∈ I, φ u₀ = 0 := by
    rcases le_total u₁ u₂ with hle | hle
    · have hsub : Icc u₁ u₂ ⊆ I := hord.out hu₁ hu₂
      obtain ⟨u₀, hu₀, hz⟩ :=
        intermediate_value_Icc hle (hφ.mono hsub) ⟨h1.le, h2.le⟩
      exact ⟨u₀, hsub hu₀, hz⟩
    · have hsub : Icc u₂ u₁ ⊆ I := hord.out hu₂ hu₁
      obtain ⟨u₀, hu₀, hz⟩ :=
        intermediate_value_Icc' hle (hφ.mono hsub) ⟨h1.le, h2.le⟩
      exact ⟨u₀, hsub hu₀, hz⟩
  rcases h0 with ⟨u₀, hu₀, hz⟩
  exact hne u₀ hu₀ hz

/-- A continuous function on a convex subset `I ⊆ ℝ` satisfying `φ u ^ 2 = C ^ 2` everywhere
on `I` has constant sign on `I`. -/
theorem eq_or_eq_neg_of_continuousOn_sq_eq {I : Set ℝ} (hIc : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) {C : ℝ} (hsq : ∀ u ∈ I, φ u ^ 2 = C ^ 2) :
    (∀ u ∈ I, φ u = C) ∨ (∀ u ∈ I, φ u = -C) := by
  by_cases hC : C = 0
  · left
    intro u hu
    simpa [hC] using hsq u hu
  · have hne : ∀ u ∈ I, φ u ≠ 0 := fun u hu h0 ↦
      hC (by simpa [h0] using (hsq u hu).symm)
    rcases sign_const_of_continuousOn_ne_zero hIc hφ hne with hpos | hneg
    · by_cases hCpos : 0 < C
      · exact Or.inl fun u hu ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u hu)).resolve_right
          (by linarith [hpos u hu])
      · exact Or.inr fun u hu ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u hu)).resolve_left
          (by linarith [hpos u hu, lt_of_le_of_ne (not_lt.mp hCpos) hC])
    · by_cases hCpos : 0 < C
      · exact Or.inr fun u hu ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u hu)).resolve_left
          (by linarith [hneg u hu])
      · exact Or.inl fun u hu ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u hu)).resolve_right
          (by linarith [hneg u hu, lt_of_le_of_ne (not_lt.mp hCpos) hC])

private lemma deriv_g_sign_of_ne_zero {I : Set ℝ} (hIc : Convex ℝ I) {g : ℝ → ℝ}
    (hg : ContinuousOn (deriv g) I) (hne : ∀ u ∈ I, deriv g u ≠ 0) :
    ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ ∀ u ∈ I, deriv g u = sg * Real.sqrt (deriv g u ^ 2) := by
  rcases sign_const_of_continuousOn_ne_zero hIc hg hne with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun u hu ↦ by rw [one_mul, Real.sqrt_sq (hpos u hu).le]⟩
  · refine ⟨-1, Or.inr rfl, fun u hu ↦ ?_⟩
    rw [show deriv g u ^ 2 = (-deriv g u) ^ 2 by ring, Real.sqrt_sq (by linarith [hneg u hu])]
    ring

/-- On a first kind meridian surface with constant non-zero Gauss curvature `K₀ ≠ 0`, `deriv S.g`
never vanishes on `S.I`, giving a global constant sign `sg ∈ {1, -1}`. -/
theorem firstKind_deriv_g_sign_of_gaussCurv_ne_zero (S : FirstKindMeridianSurface) {K₀ : ℝ}
    (hK : K₀ ≠ 0) (hG : S.HasConstGaussCurv K₀) :
    ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
      ∀ u ∈ S.I, deriv S.g u = sg * Real.sqrt (1 - deriv S.f u ^ 2) := by
  rw [FirstKindMeridianSurface.hasConstGaussCurv_iff] at hG
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hne : ∀ u ∈ S.I, deriv S.g u ≠ 0 := fun u hu hg0 ↦ by
    have hKeq := hG u hu v₀ hv₀
    rw [S.gaussCurv_eq hu hv₀, S.deriv_deriv_f_eq hu, hg0] at hKeq
    simp only [mul_zero, neg_zero, zero_div] at hKeq
    exact hK hKeq.symm
  rcases deriv_g_sign_of_ne_zero S.convex_I S.continuousOn_deriv_g hne with ⟨sg, hsg, hval⟩
  refine ⟨sg, hsg, fun u hu ↦ ?_⟩
  rw [hval u hu, show 1 - deriv S.f u ^ 2 = deriv S.g u ^ 2 by linarith [S.unitSpeed_meridian u hu]]

/-- On a second kind meridian surface with constant non-zero Gauss curvature `K₀ ≠ 0`,
`deriv S.g` never vanishes on `S.I`, giving a global constant sign `sg ∈ {1, -1}`. -/
theorem secondKind_deriv_g_sign_of_gaussCurv_ne_zero (S : SecondKindMeridianSurface) {K₀ : ℝ}
    (hK : K₀ ≠ 0) (hG : S.HasConstGaussCurv K₀) :
    ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
      ∀ u ∈ S.I, deriv S.g u = sg * Real.sqrt (deriv S.f u ^ 2 - 1) := by
  rw [SecondKindMeridianSurface.hasConstGaussCurv_iff] at hG
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hne : ∀ u ∈ S.I, deriv S.g u ≠ 0 := fun u hu hg0 ↦ by
    have hKeq := hG u hu v₀ hv₀
    rw [S.gaussCurv_eq hu hv₀, S.deriv_deriv_f_eq hu, hg0] at hKeq
    simp only [mul_zero, zero_div] at hKeq
    exact hK hKeq.symm
  rcases deriv_g_sign_of_ne_zero S.convex_I S.continuousOn_deriv_g hne with ⟨sg, hsg, hval⟩
  refine ⟨sg, hsg, fun u hu ↦ ?_⟩
  rw [hval u hu, show deriv S.f u ^ 2 - 1 = deriv S.g u ^ 2 by linarith [S.unitSpeed_meridian u hu]]

private lemma linear_of_deriv_eq_const {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g I) {m : ℝ}
    (hm : ∀ u ∈ I, deriv g u = m) :
    ∃ c : ℝ, ∀ u ∈ I, g u = m * u + c := by
  obtain ⟨u₀, hu₀⟩ := hIn
  let h : ℝ → ℝ := fun u ↦ g u - m * u
  have hdiff : DifferentiableOn ℝ h I := fun u hu ↦
    ((differentiableAt_of_contDiffOn hIo hg hu).sub
      ((differentiableAt_id).const_mul m)).differentiableWithinAt
  have hderiv : Set.EqOn (deriv h) 0 I := fun u hu ↦ by
    have hd : HasDerivAt h (deriv g u - m * 1) u :=
      (differentiableAt_of_contDiffOn hIo hg hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul m)
    rw [Pi.zero_apply, hd.deriv, hm u hu]
    ring
  refine ⟨g u₀ - m * u₀, fun u hu ↦ ?_⟩
  have hconst := hIo.is_const_of_deriv_eq_zero hIc.isPreconnected hdiff hderiv hu hu₀
  dsimp only [h] at hconst
  linarith

private lemma affine_of_deriv_deriv_eq_zero {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f I)
    (h2 : ∀ u ∈ I, deriv (deriv f) u = 0) :
    ∃ a b : ℝ, ∀ u ∈ I, f u = a * u + b := by
  have hdf : ContDiffOn ℝ ⊤ (deriv f) I := contDiffOn_deriv_of_isOpen hIo hf
  obtain ⟨a, ha⟩ := linear_of_deriv_eq_const hIo hIc hIn hdf h2
  have hda : ∀ u ∈ I, deriv f u = a := fun u hu ↦ by
    have := ha u hu
    linarith
  obtain ⟨b, hb⟩ := linear_of_deriv_eq_const hIo hIc hIn hf hda
  exact ⟨a, b, hb⟩

private lemma deriv_eq_of_eqOn_affine {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    {a b u : ℝ} (hu : u ∈ I) (h : ∀ s ∈ I, f s = a * s + b) :
    deriv f u = a := by
  have heq : f =ᶠ[nhds u] fun s ↦ a * s + b := Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) h
  rw [heq.deriv_eq]
  exact (((hasDerivAt_id u).const_mul a).add_const b).deriv.trans (by ring)

private lemma deriv_deriv_eq_zero_of_eqOn_affine {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    {a b u : ℝ} (hu : u ∈ I) (h : ∀ s ∈ I, f s = a * s + b) :
    deriv (deriv f) u = 0 := by
  have heq : f =ᶠ[nhds u] fun s ↦ a * s + b := Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) h
  have hd : deriv (fun s ↦ a * s + b) = fun _ ↦ a :=
    funext fun s ↦ (((hasDerivAt_id s).const_mul a).add_const b).deriv.trans (by ring)
  rw [heq.deriv.deriv_eq, hd, deriv_const]

private lemma linear_of_deriv_sq_eq_const {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g I) (hdg : ContinuousOn (deriv g) I)
    {C : ℝ} (hsq : ∀ u ∈ I, deriv g u ^ 2 = C ^ 2) :
    ∃ c sg : ℝ, (sg = 1 ∨ sg = -1) ∧ ∀ u ∈ I, g u = sg * C * u + c := by
  rcases eq_or_eq_neg_of_continuousOn_sq_eq hIc hdg hsq with hpos | hneg
  · obtain ⟨c, hc⟩ := linear_of_deriv_eq_const hIo hIc hIn hg hpos
    exact ⟨c, 1, Or.inl rfl, fun u hu ↦ by simpa only [one_mul] using hc u hu⟩
  · have hneg' : ∀ u ∈ I, deriv g u = (-1) * C := fun u hu ↦ by rw [hneg u hu]; ring
    obtain ⟨c, hc⟩ := linear_of_deriv_eq_const hIo hIc hIn hg hneg'
    exact ⟨c, -1, Or.inr rfl, hc⟩

private lemma deriv_deriv_sin_cos (a₁ a₂ ω u : ℝ) :
    deriv (deriv (fun s ↦ a₁ * Real.sin (ω * s) + a₂ * Real.cos (ω * s))) u =
      -(ω ^ 2) * (a₁ * Real.sin (ω * u) + a₂ * Real.cos (ω * u)) := by
  have hd1 : deriv (fun s ↦ a₁ * Real.sin (ω * s) + a₂ * Real.cos (ω * s)) =
      fun s ↦ ω * a₁ * Real.cos (ω * s) - ω * a₂ * Real.sin (ω * s) := by
    ext s
    have h1 := ((Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).const_mul a₁
    have h2 := ((Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).const_mul a₂
    exact (h1.add h2).deriv.trans (by simp; ring)
  rw [hd1]
  have h1 := ((Real.hasDerivAt_cos (ω * u)).comp u
    ((hasDerivAt_id u).const_mul ω)).const_mul (ω * a₁)
  have h2 := ((Real.hasDerivAt_sin (ω * u)).comp u
    ((hasDerivAt_id u).const_mul ω)).const_mul (ω * a₂)
  exact (h1.sub h2).deriv.trans (by simp; ring)

private lemma deriv_deriv_sinh_cosh (a₁ a₂ ω u : ℝ) :
    deriv (deriv (fun s ↦ a₁ * Real.sinh (ω * s) + a₂ * Real.cosh (ω * s))) u =
      ω ^ 2 * (a₁ * Real.sinh (ω * u) + a₂ * Real.cosh (ω * u)) := by
  have hd1 : deriv (fun s ↦ a₁ * Real.sinh (ω * s) + a₂ * Real.cosh (ω * s)) =
      fun s ↦ ω * a₁ * Real.cosh (ω * s) + ω * a₂ * Real.sinh (ω * s) := by
    ext s
    have h1 := ((Real.hasDerivAt_sinh (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).const_mul a₁
    have h2 := ((Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).const_mul a₂
    exact (h1.add h2).deriv.trans (by simp; ring)
  rw [hd1]
  have h1 := ((Real.hasDerivAt_cosh (ω * u)).comp u
    ((hasDerivAt_id u).const_mul ω)).const_mul (ω * a₁)
  have h2 := ((Real.hasDerivAt_sinh (ω * u)).comp u
    ((hasDerivAt_id u).const_mul ω)).const_mul (ω * a₂)
  exact (h1.add h2).deriv.trans (by simp; ring)

private lemma deriv_deriv_eq_of_eqOn_sin_cos {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    {a₁ a₂ ω u : ℝ} (hu : u ∈ I)
    (h : ∀ s ∈ I, f s = a₁ * Real.sin (ω * s) + a₂ * Real.cos (ω * s)) :
    deriv (deriv f) u = -(ω ^ 2) * f u := by
  have heq : f =ᶠ[nhds u] fun s ↦ a₁ * Real.sin (ω * s) + a₂ * Real.cos (ω * s) :=
    Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) h
  rw [heq.deriv.deriv_eq, deriv_deriv_sin_cos, h u hu]

private lemma deriv_deriv_eq_of_eqOn_sinh_cosh {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    {a₁ a₂ ω u : ℝ} (hu : u ∈ I)
    (h : ∀ s ∈ I, f s = a₁ * Real.sinh (ω * s) + a₂ * Real.cosh (ω * s)) :
    deriv (deriv f) u = ω ^ 2 * f u := by
  have heq : f =ᶠ[nhds u] fun s ↦ a₁ * Real.sinh (ω * s) + a₂ * Real.cosh (ω * s) :=
    Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) h
  rw [heq.deriv.deriv_eq, deriv_deriv_sinh_cosh, h u hu]

private lemma second_order_ode_mem {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f I) (α : ℝ) (hode : ∀ u ∈ I, deriv (deriv f) u + α * f u = 0) :
    I.domRestrict f ∈ ODE.constCoeffSolSpaceOn 2 ![α, 0, 1] I := by
  rw [ODE.mem_constCoeffSolSpaceOn_restrict_iff 2 ![α, 0, 1] hIo f,
    ODE.isConstCoeffSolOn_iff_contDiffOn hIo]
  refine ⟨hf.of_le le_top, fun t ht ↦ ?_⟩
  rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, zero_mul, add_zero, one_mul,
    iteratedDeriv_succ]
  linarith [hode t ht]

private lemma sum_fin_eq_one {m : ℕ} (hm : m = 1) (g : Fin m → ℝ) :
    ∑ y : Fin m, g y = g ⟨0, by omega⟩ := by
  subst hm
  exact Fin.sum_univ_one g

private lemma second_order_ode_pos {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f I) {α : ℝ} (hα : 0 < α)
    (hode : ∀ u ∈ I, deriv (deriv f) u + α * f u = 0) :
    ∃ a₁ a₂ : ℝ, ∀ u ∈ I,
      f u = a₁ * Real.sin (Real.sqrt α * u) + a₂ * Real.cos (Real.sqrt α * u) := by
  let c : Fin 3 → ℝ := ![α, 0, 1]
  have hc : c (Fin.last 2) ≠ 0 := by simp [c]
  let ω : ℝ := Real.sqrt α
  have hω : 0 < ω := Real.sqrt_pos.mpr hα
  have hωsq : ω ^ 2 = α := Real.sq_sqrt hα.le
  have hsplit : ODE.constCoeffCharPoly 2 c =
      (Polynomial.C (c (Fin.last 2)) *
        ∏ r : Fin 0, (Polynomial.X - Polynomial.C (Fin.elim0 r)) ^ (Fin.elim0 r)) *
      ∏ s : Fin 1, ((Polynomial.X - Polynomial.C ((![0] : Fin 1 → ℝ) s)) ^ 2 +
        Polynomial.C ((![ω] : Fin 1 → ℝ) s ^ 2)) ^ (![1] s) := by
    rw [ODE.constCoeffCharPoly_def, Fin.sum_univ_three, Fin.prod_univ_zero, Fin.prod_univ_one]
    simp [c, hωsq]
    ring
  have hρ : Function.Injective (Fin.elim0 : Fin 0 → ℝ) := fun x ↦ x.elim0
  have hβ : ∀ s : Fin 1, (0 : ℝ) < ![ω] s := fun _ ↦ by simpa using hω
  have hαβ : Function.Injective (fun s : Fin 1 ↦ ((![0] : Fin 1 → ℝ) s, ![ω] s)) :=
    fun x y _ ↦ Subsingleton.elim x y
  let b := ODE.sinusoidalBasisOn (by decide) hc hρ Fin.elim0 hβ hαβ ![1] hsplit hIo hIc hIn
  let sol : ODE.constCoeffSolSpaceOn 2 c I := ⟨I.domRestrict f, second_order_ode_mem hIo hf α hode⟩
  let a₁ : ℝ := b.repr sol (Sum.inr (Sum.inr ⟨0, ⟨0, Nat.one_pos⟩⟩))
  let a₂ : ℝ := b.repr sol (Sum.inr (Sum.inl ⟨0, ⟨0, Nat.one_pos⟩⟩))
  refine ⟨a₁, a₂, fun u hu ↦ ?_⟩
  have hrep := congrArg (fun x : ODE.constCoeffSolSpaceOn 2 c I ↦ (x : I → ℝ) ⟨u, hu⟩)
    (b.sum_repr sol)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Set.domRestrict_apply, sol] at hrep
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    Fintype.sum_sigma, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    Fin.sum_univ_one, Fin.sum_univ_one] at hrep
  have hs1 : ∑ y : Fin (![1] (0 : Fin 1)), (b.repr sol) (Sum.inr (Sum.inl ⟨0, y⟩)) *
      ((b (Sum.inr (Sum.inl ⟨0, y⟩)) : ODE.constCoeffSolSpaceOn 2 c I) : I → ℝ) ⟨u, hu⟩ =
      a₂ * Real.cos (ω * u) :=
    (sum_fin_eq_one rfl _).trans (congrArg (a₂ * ·) (by simp [b, ODE.sinusoidalBasisOn_apply]))
  have hs2 : ∑ y : Fin (![1] (0 : Fin 1)), (b.repr sol) (Sum.inr (Sum.inr ⟨0, y⟩)) *
      ((b (Sum.inr (Sum.inr ⟨0, y⟩)) : ODE.constCoeffSolSpaceOn 2 c I) : I → ℝ) ⟨u, hu⟩ =
      a₁ * Real.sin (ω * u) :=
    (sum_fin_eq_one rfl _).trans (congrArg (a₁ * ·) (by simp [b, ODE.sinusoidalBasisOn_apply]))
  rw [hs1, hs2] at hrep
  dsimp only [ω] at hrep
  linarith

private lemma second_order_ode_neg {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hIn : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f I) {α : ℝ} (hα : α < 0)
    (hode : ∀ u ∈ I, deriv (deriv f) u + α * f u = 0) :
    ∃ a₁ a₂ : ℝ, ∀ u ∈ I,
      f u = a₁ * Real.sinh (Real.sqrt (-α) * u) + a₂ * Real.cosh (Real.sqrt (-α) * u) := by
  let c : Fin 3 → ℝ := ![α, 0, 1]
  have hlast : c (Fin.last 2) = 1 := rfl
  let ω : ℝ := Real.sqrt (-α)
  have hω : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hα)
  have hωsq : ω ^ 2 = -α := Real.sq_sqrt (neg_pos.mpr hα).le
  let lam : Fin 2 → ℝ := ![ω, -ω]
  have hlam : Function.Injective lam := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> try rfl
    all_goals
      exfalso
      have : ω = -ω := by first | exact hxy | exact hxy.symm
      linarith
  have hsplit : ODE.constCoeffCharPoly 2 c =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i)) ^ (![1, 1] i) := by
    rw [ODE.constCoeffCharPoly_def, Fin.sum_univ_three, Fin.prod_univ_two]
    simp only [c, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, zero_mul, add_zero,
      Polynomial.C_0, Polynomial.C_1, one_mul, map_neg]
    rw [show Polynomial.C α = -(Polynomial.C ω ^ 2) by
      rw [← map_pow, ← map_neg]; exact congrArg Polynomial.C (by linarith)]
    ring
  let b := ODE.expMonomialBasisOn (by decide) hlast hlam ![1, 1] hsplit hIo hIc hIn
  let sol : ODE.constCoeffSolSpaceOn 2 c I := ⟨I.domRestrict f, second_order_ode_mem hIo hf α hode⟩
  let c₁ : ℝ := b.repr sol ⟨0, ⟨0, Nat.one_pos⟩⟩
  let c₂ : ℝ := b.repr sol ⟨1, ⟨0, Nat.one_pos⟩⟩
  refine ⟨c₁ - c₂, c₁ + c₂, fun u hu ↦ ?_⟩
  have hrep := congrArg (fun x : ODE.constCoeffSolSpaceOn 2 c I ↦ (x : I → ℝ) ⟨u, hu⟩)
    (b.sum_repr sol)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Set.domRestrict_apply, sol] at hrep
  rw [Fintype.sum_sigma, Fin.sum_univ_two] at hrep
  have hs0 : ∑ y : Fin (![1, 1] (0 : Fin 2)), (b.repr sol) ⟨0, y⟩ *
      ((b ⟨0, y⟩ : ODE.constCoeffSolSpaceOn 2 c I) : I → ℝ) ⟨u, hu⟩ = c₁ * Real.exp (ω * u) :=
    (sum_fin_eq_one rfl _).trans
      (congrArg (c₁ * ·) (by simp [b, ODE.expMonomialBasisOn_apply, lam, Real.exp_eq_exp_ℝ,
        mul_comm]))
  have hs1 : ∑ y : Fin (![1, 1] (1 : Fin 2)), (b.repr sol) ⟨1, y⟩ *
      ((b ⟨1, y⟩ : ODE.constCoeffSolSpaceOn 2 c I) : I → ℝ) ⟨u, hu⟩ = c₂ * Real.exp (-(ω * u)) :=
    (sum_fin_eq_one rfl _).trans
      (congrArg (c₂ * ·) (by simp [b, ODE.expMonomialBasisOn_apply, lam, Real.exp_eq_exp_ℝ,
        mul_comm]))
  rw [hs0, hs1, ← Real.cosh_add_sinh (ω * u), ← Real.cosh_sub_sinh (ω * u)] at hrep
  dsimp only [ω] at hrep
  linarith

end Helpers

/-! ### 2. Flat Meridian Surfaces (`K = 0`) -/

section FlatSurfaces

/-- Characterization of flat timelike first kind meridian surfaces (`K = 0`). -/
theorem firstKind_isFlat_iff (S : FirstKindMeridianSurface) :
    S.IsFlat ↔
      ∃ a b c sg : ℝ, a ^ 2 ≤ 1 ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, S.f u = a * u + b ∧ S.g u = sg * Real.sqrt (1 - a ^ 2) * u + c := by
  constructor
  · intro hflat
    rw [FirstKindMeridianSurface.isFlat_iff] at hflat
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hf2 : ∀ u ∈ S.I, deriv (deriv S.f) u = 0 := fun u hu ↦ by
      have h0 := hflat u hu v₀ hv₀
      rw [S.gaussCurv_eq hu hv₀, neg_div, neg_eq_zero, div_eq_zero_iff] at h0
      exact h0.resolve_right (S.f_ne_zero hu)
    obtain ⟨a, b, hab⟩ :=
      affine_of_deriv_deriv_eq_zero S.isOpen_I S.convex_I S.nonempty_I S.smooth_f hf2
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    have hdf : ∀ u ∈ S.I, deriv S.f u = a := fun u hu ↦
      deriv_eq_of_eqOn_affine S.isOpen_I hu hab
    have ha_le : a ^ 2 ≤ 1 := by
      have hs := S.unitSpeed_meridian u₀ hu₀
      rw [hdf u₀ hu₀] at hs
      linarith [sq_nonneg (deriv S.g u₀)]
    have hgsq : ∀ u ∈ S.I, deriv S.g u ^ 2 = Real.sqrt (1 - a ^ 2) ^ 2 := fun u hu ↦ by
      have hs := S.unitSpeed_meridian u hu
      rw [hdf u hu] at hs
      rw [Real.sq_sqrt (by linarith)]
      linarith
    obtain ⟨c, sg, hsg, hc⟩ := linear_of_deriv_sq_eq_const S.isOpen_I S.convex_I S.nonempty_I
      S.smooth_g S.continuousOn_deriv_g hgsq
    exact ⟨a, b, c, sg, ha_le, hsg, fun u hu ↦ ⟨hab u hu, hc u hu⟩⟩
  · rintro ⟨a, b, c, sg, -, -, hfg⟩
    rw [FirstKindMeridianSurface.isFlat_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv,
      deriv_deriv_eq_zero_of_eqOn_affine S.isOpen_I hu fun s hs ↦ (hfg s hs).1]
    ring

/-- Characterization of flat timelike second kind meridian surfaces (`K = 0`). -/
theorem secondKind_isFlat_iff (S : SecondKindMeridianSurface) :
    S.IsFlat ↔
      ∃ a b c sg : ℝ, 1 ≤ a ^ 2 ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, S.f u = a * u + b ∧ S.g u = sg * Real.sqrt (a ^ 2 - 1) * u + c := by
  constructor
  · intro hflat
    rw [SecondKindMeridianSurface.isFlat_iff] at hflat
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hf2 : ∀ u ∈ S.I, deriv (deriv S.f) u = 0 := fun u hu ↦ by
      have h0 := hflat u hu v₀ hv₀
      rw [S.gaussCurv_eq hu hv₀, div_eq_zero_iff] at h0
      exact h0.resolve_right (S.f_ne_zero hu)
    obtain ⟨a, b, hab⟩ :=
      affine_of_deriv_deriv_eq_zero S.isOpen_I S.convex_I S.nonempty_I S.smooth_f hf2
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    have hdf : ∀ u ∈ S.I, deriv S.f u = a := fun u hu ↦
      deriv_eq_of_eqOn_affine S.isOpen_I hu hab
    have ha_ge : 1 ≤ a ^ 2 := by
      have hs := S.unitSpeed_meridian u₀ hu₀
      rw [hdf u₀ hu₀] at hs
      linarith [sq_nonneg (deriv S.g u₀)]
    have hgsq : ∀ u ∈ S.I, deriv S.g u ^ 2 = Real.sqrt (a ^ 2 - 1) ^ 2 := fun u hu ↦ by
      have hs := S.unitSpeed_meridian u hu
      rw [hdf u hu] at hs
      rw [Real.sq_sqrt (by linarith)]
      linarith
    obtain ⟨c, sg, hsg, hc⟩ := linear_of_deriv_sq_eq_const S.isOpen_I S.convex_I S.nonempty_I
      S.smooth_g S.continuousOn_deriv_g hgsq
    exact ⟨a, b, c, sg, ha_ge, hsg, fun u hu ↦ ⟨hab u hu, hc u hu⟩⟩
  · rintro ⟨a, b, c, sg, -, -, hfg⟩
    rw [SecondKindMeridianSurface.isFlat_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv,
      deriv_deriv_eq_zero_of_eqOn_affine S.isOpen_I hu fun s hs ↦ (hfg s hs).1]
    ring

end FlatSurfaces

/-! ### 3. Meridian Surfaces with Constant Non-Zero Gauss Curvature (`K₀ ≠ 0`) -/

section ConstNonZeroGaussCurvature

/-- Characterization of timelike first kind meridian surfaces with constant non-zero Gauss
curvature `K₀ ≠ 0`. -/
theorem firstKind_hasConstGaussCurv_iff (S : FirstKindMeridianSurface) {K₀ : ℝ} (hK : K₀ ≠ 0) :
    S.HasConstGaussCurv K₀ ↔
      (∃ a₁ a₂ : ℝ, ∀ u ∈ S.I,
        S.f u = if 0 < K₀ then
            a₁ * Real.sin (Real.sqrt K₀ * u) + a₂ * Real.cos (Real.sqrt K₀ * u)
          else
            a₁ * Real.sinh (Real.sqrt (-K₀) * u) + a₂ * Real.cosh (Real.sqrt (-K₀) * u)) ∧
      ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, deriv S.g u = sg * Real.sqrt (1 - deriv S.f u ^ 2) := by
  constructor
  · intro hG
    have hsg := firstKind_deriv_g_sign_of_gaussCurv_ne_zero S hK hG
    rw [FirstKindMeridianSurface.hasConstGaussCurv_iff] at hG
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hode : ∀ u ∈ S.I, deriv (deriv S.f) u + K₀ * S.f u = 0 := fun u hu ↦ by
      have hKeq := hG u hu v₀ hv₀
      rw [S.gaussCurv_eq hu hv₀] at hKeq
      have hf0 := S.f_ne_zero hu
      field_simp at hKeq
      linarith
    rcases lt_or_gt_of_ne hK with hneg | hpos
    · obtain ⟨a₁, a₂, hsol⟩ :=
        second_order_ode_neg S.isOpen_I S.convex_I S.nonempty_I S.smooth_f hneg hode
      refine ⟨⟨a₁, a₂, fun u hu ↦ ?_⟩, hsg⟩
      rw [ite_eq_right (not_lt.mpr hneg.le)]
      exact hsol u hu
    · obtain ⟨a₁, a₂, hsol⟩ :=
        second_order_ode_pos S.isOpen_I S.convex_I S.nonempty_I S.smooth_f hpos hode
      refine ⟨⟨a₁, a₂, fun u hu ↦ ?_⟩, hsg⟩
      rw [ite_eq_left hpos]
      exact hsol u hu
  · rintro ⟨⟨a₁, a₂, hsol⟩, -⟩
    rw [FirstKindMeridianSurface.hasConstGaussCurv_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv]
    have hf0 := S.f_ne_zero hu
    rcases lt_or_gt_of_ne hK with hneg | hpos
    · have hsol' : ∀ s ∈ S.I, S.f s =
          a₁ * Real.sinh (Real.sqrt (-K₀) * s) + a₂ * Real.cosh (Real.sqrt (-K₀) * s) :=
        fun s hs ↦ by simpa [ite_eq_right (not_lt.mpr hneg.le)] using hsol s hs
      have hd2 := deriv_deriv_eq_of_eqOn_sinh_cosh S.isOpen_I hu hsol'
      rw [Real.sq_sqrt (neg_pos.mpr hneg).le] at hd2
      rw [hd2]
      field_simp
    · have hsol' : ∀ s ∈ S.I,
          S.f s = a₁ * Real.sin (Real.sqrt K₀ * s) + a₂ * Real.cos (Real.sqrt K₀ * s) :=
        fun s hs ↦ by simpa [ite_eq_left hpos] using hsol s hs
      have hd2 := deriv_deriv_eq_of_eqOn_sin_cos S.isOpen_I hu hsol'
      rw [Real.sq_sqrt hpos.le] at hd2
      rw [hd2]
      field_simp

/-- Characterization of timelike second kind meridian surfaces with constant non-zero Gauss
curvature `K₀ ≠ 0`. -/
theorem secondKind_hasConstGaussCurv_iff (S : SecondKindMeridianSurface) {K₀ : ℝ} (hK : K₀ ≠ 0) :
    S.HasConstGaussCurv K₀ ↔
      (∃ a₁ a₂ : ℝ, ∀ u ∈ S.I,
        S.f u = if K₀ < 0 then
            a₁ * Real.cos (Real.sqrt (-K₀) * u) + a₂ * Real.sin (Real.sqrt (-K₀) * u)
          else
            a₁ * Real.cosh (Real.sqrt K₀ * u) + a₂ * Real.sinh (Real.sqrt K₀ * u)) ∧
      ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, deriv S.g u = sg * Real.sqrt (deriv S.f u ^ 2 - 1) := by
  constructor
  · intro hG
    have hsg := secondKind_deriv_g_sign_of_gaussCurv_ne_zero S hK hG
    rw [SecondKindMeridianSurface.hasConstGaussCurv_iff] at hG
    obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hode : ∀ u ∈ S.I, deriv (deriv S.f) u + (-K₀) * S.f u = 0 := fun u hu ↦ by
      have hKeq := hG u hu v₀ hv₀
      rw [S.gaussCurv_eq hu hv₀] at hKeq
      have hf0 := S.f_ne_zero hu
      field_simp at hKeq
      linarith
    rcases lt_or_gt_of_ne hK with hneg | hpos
    · obtain ⟨c₁, c₂, hsol⟩ := second_order_ode_pos
        S.isOpen_I S.convex_I S.nonempty_I S.smooth_f (neg_pos.mpr hneg) hode
      refine ⟨⟨c₂, c₁, fun u hu ↦ ?_⟩, hsg⟩
      rw [ite_eq_left hneg]
      linarith [hsol u hu]
    · obtain ⟨c₁, c₂, hsol⟩ := second_order_ode_neg
        S.isOpen_I S.convex_I S.nonempty_I S.smooth_f (neg_lt_zero.mpr hpos) hode
      refine ⟨⟨c₂, c₁, fun u hu ↦ ?_⟩, hsg⟩
      rw [ite_eq_right (not_lt.mpr hpos.le)]
      have hfu := hsol u hu
      rw [neg_neg] at hfu
      linarith
  · rintro ⟨⟨a₁, a₂, hsol⟩, -⟩
    rw [SecondKindMeridianSurface.hasConstGaussCurv_iff]
    intro u hu v hv
    rw [S.gaussCurv_eq hu hv]
    have hf0 := S.f_ne_zero hu
    rcases lt_or_gt_of_ne hK with hneg | hpos
    · have hsol' : ∀ s ∈ S.I, S.f s =
          a₂ * Real.sin (Real.sqrt (-K₀) * s) + a₁ * Real.cos (Real.sqrt (-K₀) * s) :=
        fun s hs ↦ by simpa [ite_eq_left hneg, add_comm] using hsol s hs
      have hd2 := deriv_deriv_eq_of_eqOn_sin_cos S.isOpen_I hu hsol'
      rw [Real.sq_sqrt (neg_pos.mpr hneg).le] at hd2
      rw [hd2]
      field_simp
    · have hsol' : ∀ s ∈ S.I, S.f s =
          a₂ * Real.sinh (Real.sqrt K₀ * s) + a₁ * Real.cosh (Real.sqrt K₀ * s) :=
        fun s hs ↦ by simpa [ite_eq_right (not_lt.mpr hpos.le), add_comm] using hsol s hs
      have hd2 := deriv_deriv_eq_of_eqOn_sinh_cosh S.isOpen_I hu hsol'
      rw [Real.sq_sqrt hpos.le] at hd2
      rw [hd2]
      field_simp

end ConstNonZeroGaussCurvature

/-! ### 4. Concrete Constant Gauss Curvature Witnesses (`K₀ = 0, 1, -1`) -/

section Witnesses

private noncomputable def firstKindNegOneRad (u : ℝ) : ℝ :=
  Real.sqrt (1 - ((1 / 2 : ℝ) * Real.exp u) ^ 2)

private noncomputable def firstKindNegOneG (u : ℝ) : ℝ :=
  firstKindNegOneRad u - Real.log (1 + firstKindNegOneRad u) + u

private lemma firstKindNegOneRad_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 0) :
    0 < 1 - ((1 / 2 : ℝ) * Real.exp u) ^ 2 := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu.2
  nlinarith

private lemma firstKindNegOneG_contDiffOn :
    ContDiffOn ℝ ⊤ firstKindNegOneG (Ioo (-1 : ℝ) 0) := by
  have hrad : ContDiffOn ℝ ⊤ firstKindNegOneRad (Ioo (-1 : ℝ) 0) :=
    (contDiff_const.sub ((contDiff_const.mul Real.contDiff_exp).pow 2)).contDiffOn.sqrt
      fun u hu ↦ (firstKindNegOneRad_pos hu).ne'
  have hlog : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ Real.log (1 + firstKindNegOneRad u)) (Ioo (-1 : ℝ) 0) :=
    (contDiffOn_const.add hrad).log fun u _ ↦ by dsimp only [firstKindNegOneRad]; positivity
  exact (hrad.sub hlog).add contDiffOn_id

private lemma firstKindNegOneG_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 0) :
    HasDerivAt firstKindNegOneG (firstKindNegOneRad u) u := by
  have hrad_pos : 0 < 1 - ((1 / 2 : ℝ) * Real.exp u) ^ 2 := firstKindNegOneRad_pos hu
  set s : ℝ := (1 / 2 : ℝ) * Real.exp u
  set r : ℝ := firstKindNegOneRad u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hrad_pos.le
  have hs_hd : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.exp t) s u :=
    (Real.hasDerivAt_exp u).const_mul (1 / 2 : ℝ)
  have hinner_hd : HasDerivAt (fun t ↦ 1 - ((1 / 2 : ℝ) * Real.exp t) ^ 2) (-2 * s ^ 2) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hs_hd.pow 2)
    exact h.congr_deriv (by ring)
  have hrad_hd : HasDerivAt firstKindNegOneRad (-(s ^ 2) / r) u := by
    have h := hinner_hd.sqrt hrad_pos.ne'
    refine h.congr_deriv ?_
    change (-2 * s ^ 2) / (2 * r) = -(s ^ 2) / r
    field_simp [hr_pos.ne']
  have h1r_ne : 1 + r ≠ 0 := by linarith
  have hlog_hd : HasDerivAt (fun t ↦ Real.log (1 + firstKindNegOneRad t))
      (-(s ^ 2) / r / (1 + r)) u :=
    (hrad_hd.const_add (1 : ℝ)).log h1r_ne
  have hg_hd := (hrad_hd.sub hlog_hd).add (hasDerivAt_id u)
  refine hg_hd.congr_deriv ?_
  field_simp [hr_pos.ne', h1r_ne]
  linear_combination -r * hr_sq

/-- First kind constant Gauss curvature `K₀ = -1` witness on `(-1, 0)` with
`f(u) = (1/2) exp u`, `g'(u) = √(1 - f'(u)²)`, and `κ ≡ 0`. -/
noncomputable def firstKindConstKNegOneWitness : FirstKindMeridianSurface :=
  mkFirstKindOfConstSphere (Ioo (-1 : ℝ) 0) isOpen_Ioo (convex_Ioo (-1 : ℝ) 0)
    ⟨-(1 / 2 : ℝ), by norm_num⟩ (fun u ↦ (1 / 2 : ℝ) * Real.exp u) firstKindNegOneG
    (contDiff_const.mul Real.contDiff_exp).contDiffOn firstKindNegOneG_contDiffOn
    (fun u _ ↦ mul_pos (by norm_num) (Real.exp_pos u))
    (fun u hu ↦ by
      have hdf : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp t) u = (1 / 2 : ℝ) * Real.exp u :=
        ((Real.hasDerivAt_exp u).const_mul (1 / 2 : ℝ)).deriv
      have hdg : deriv firstKindNegOneG u = firstKindNegOneRad u :=
        (firstKindNegOneG_hasDerivAt hu).deriv
      rw [hdf, hdg, firstKindNegOneRad, Real.sq_sqrt (firstKindNegOneRad_pos hu).le]
      ring) 0

theorem firstKindConstKNegOneWitness_I : firstKindConstKNegOneWitness.I = Ioo (-1 : ℝ) 0 := by
  unfold firstKindConstKNegOneWitness; exact mkFirstKindOfConstSphere_I
theorem firstKindConstKNegOneWitness_J : firstKindConstKNegOneWitness.J = Set.univ := by
  unfold firstKindConstKNegOneWitness; exact mkFirstKindOfConstSphere_J
theorem firstKindConstKNegOneWitness_f :
    firstKindConstKNegOneWitness.f = fun u ↦ (1 / 2 : ℝ) * Real.exp u := by
  unfold firstKindConstKNegOneWitness; exact mkFirstKindOfConstSphere_f
theorem firstKindConstKNegOneWitness_kappa (v : ℝ) :
    firstKindConstKNegOneWitness.kappa v = 0 := kappa_mkFirstKindOfConstSphere v

/-- `firstKindConstKNegOneWitness` has constant Gauss curvature `K₀ = -1`. -/
theorem firstKindConstKNegOneWitness_props :
    firstKindConstKNegOneWitness.HasConstGaussCurv (-1) := by
  rw [FirstKindMeridianSurface.hasConstGaussCurv_iff]
  intro u hu v hv
  have hdf : deriv firstKindConstKNegOneWitness.f = fun t ↦ (1 / 2 : ℝ) * Real.exp t := by
    rw [firstKindConstKNegOneWitness_f]
    exact funext fun t ↦ ((Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)).deriv
  have hd2f : deriv (deriv firstKindConstKNegOneWitness.f) u = (1 / 2 : ℝ) * Real.exp u := by
    rw [hdf]; exact ((Real.hasDerivAt_exp u).const_mul (1 / 2 : ℝ)).deriv
  rw [firstKindConstKNegOneWitness.gaussCurv_eq hu hv, hd2f, firstKindConstKNegOneWitness_f]
  have hf0 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hf0]

private noncomputable def secondKindNegOneRad (t : ℝ) : ℝ :=
  Real.sqrt (4 * Real.sin t ^ 2 - 1)

private noncomputable def secondKindNegOneG (u : ℝ) : ℝ :=
  ∫ t in (Real.pi * 5 / 12)..u, secondKindNegOneRad t

private lemma secondKindNegOneRad_pos {u : ℝ} (hu : u ∈ Ioo (Real.pi / 3) (Real.pi / 2)) :
    0 < 4 * Real.sin u ^ 2 - 1 := by
  have hmem1 : Real.pi / 3 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem2 : u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩
  have hsin := Real.strictMonoOn_sin hmem1 hmem2 hu.1
  rw [Real.sin_pi_div_three] at hsin
  have hsq : 3 / 4 < Real.sin u ^ 2 := by
    have hpos3 : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

private lemma continuous_secondKindNegOneRad : Continuous secondKindNegOneRad :=
  ((continuous_const.mul (Real.continuous_sin.pow 2)).sub continuous_const).sqrt

private lemma secondKindNegOneG_contDiffOn :
    ContDiffOn ℝ ⊤ secondKindNegOneG (Ioo (Real.pi / 3) (Real.pi / 2)) := by
  rw [isOpen_Ioo.contDiffOn_iff]
  intro u₀ hu₀
  have hrad_an : AnalyticAt ℝ secondKindNegOneRad u₀ :=
    (((contDiff_const.mul (Real.contDiff_sin.pow 2)).sub contDiff_const).contDiffAt.sqrt
      (secondKindNegOneRad_pos hu₀).ne').analyticAt
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hL_meas : MeasureTheory.AEStronglyMeasurable L
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL_norm : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp only [L, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
      id_eq, smul_eq_mul, norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg x)
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hcomp_an : AnalyticAt ℝ
      (fun u ↦ ∫ t in (0 : ℝ)..1, secondKindNegOneRad (u₀ + t * (u - u₀))) u₀ := by
    simpa [L] using hrad_an.intervalIntegral_comp hL_meas hL_norm
  have htot_an : AnalyticAt ℝ (fun u ↦ (∫ t in (Real.pi * 5 / 12)..u₀, secondKindNegOneRad t) +
      (u - u₀) * ∫ t in (0 : ℝ)..1, secondKindNegOneRad (u₀ + t * (u - u₀))) u₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hcomp_an)
  have heq : secondKindNegOneG = fun u ↦ (∫ t in (Real.pi * 5 / 12)..u₀, secondKindNegOneRad t) +
      (u - u₀) * ∫ t in (0 : ℝ)..1, secondKindNegOneRad (u₀ + t * (u - u₀)) := by
    ext u
    dsimp only [secondKindNegOneG]
    have hcont := continuous_secondKindNegOneRad
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable)]
    congr 1
    by_cases hu : u = u₀
    · subst hu; simp
    · have hne : u - u₀ ≠ 0 := sub_ne_zero.mpr hu
      have hmul := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        secondKindNegOneRad hne u₀
      have hcm : (fun x ↦ secondKindNegOneRad (u₀ + x * (u - u₀))) =
          fun x ↦ secondKindNegOneRad (u₀ + (u - u₀) * x) := funext fun x ↦ by ring_nf
      rw [hcm, hmul, mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul,
        mul_inv_cancel_left₀ hne]
  rw [heq]
  exact htot_an.contDiffAt

/-- Second kind constant Gauss curvature `K₀ = -1` witness on `(π / 3, π / 2)` with
`f(u) = 2 cos u`, `g'(u) = √(4 sin² u - 1)`, and `κ ≡ 0`. -/
noncomputable def secondKindConstKNegOneWitness : SecondKindMeridianSurface :=
  mkSecondKindOfGeodesic (Ioo (Real.pi / 3) (Real.pi / 2)) isOpen_Ioo
    (convex_Ioo (Real.pi / 3) (Real.pi / 2))
    ⟨Real.pi * 5 / 12, by constructor <;> linarith [Real.pi_pos]⟩
    (fun u ↦ 2 * Real.cos u) secondKindNegOneG
    (contDiff_const.mul Real.contDiff_cos).contDiffOn secondKindNegOneG_contDiffOn
    (fun _ hu ↦ mul_pos two_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩))
    (fun u hu ↦ by
      have hdf : deriv (fun s : ℝ ↦ 2 * Real.cos s) u = -2 * Real.sin u :=
        ((Real.hasDerivAt_cos u).const_mul (2 : ℝ)).deriv.trans (by ring)
      have hdg : deriv secondKindNegOneG u = secondKindNegOneRad u :=
        (intervalIntegral.integral_hasDerivAt_right
          continuous_secondKindNegOneRad.continuousOn.intervalIntegrable
          (continuous_secondKindNegOneRad.stronglyMeasurableAtFilter _ _)
          continuous_secondKindNegOneRad.continuousAt).deriv
      rw [hdf, hdg, secondKindNegOneRad, Real.sq_sqrt (secondKindNegOneRad_pos hu).le]
      ring)

theorem secondKindConstKNegOneWitness_I :
    secondKindConstKNegOneWitness.I = Ioo (Real.pi / 3) (Real.pi / 2) := by
  unfold secondKindConstKNegOneWitness; exact mkSecondKindOfGeodesic_I
theorem secondKindConstKNegOneWitness_J : secondKindConstKNegOneWitness.J = Set.univ := by
  unfold secondKindConstKNegOneWitness; exact mkSecondKindOfGeodesic_J
theorem secondKindConstKNegOneWitness_f :
    secondKindConstKNegOneWitness.f = fun u ↦ 2 * Real.cos u := by
  unfold secondKindConstKNegOneWitness; exact mkSecondKindOfGeodesic_f
theorem secondKindConstKNegOneWitness_kappa (v : ℝ) :
    secondKindConstKNegOneWitness.kappa v = 0 := kappa_mkSecondKindOfGeodesic v

/-- `secondKindConstKNegOneWitness` has constant Gauss curvature `K₀ = -1`. -/
theorem secondKindConstKNegOneWitness_props :
    secondKindConstKNegOneWitness.HasConstGaussCurv (-1) := by
  rw [SecondKindMeridianSurface.hasConstGaussCurv_iff]
  intro u hu v hv
  have hd2 := deriv_deriv_eq_of_eqOn_sin_cos secondKindConstKNegOneWitness.isOpen_I hu
    (f := secondKindConstKNegOneWitness.f) (a₁ := 0) (a₂ := 2) (ω := 1) fun s _ ↦ by
      rw [secondKindConstKNegOneWitness_f]; ring
  rw [secondKindConstKNegOneWitness.gaussCurv_eq hu hv, hd2]
  have hf0 := secondKindConstKNegOneWitness.f_ne_zero hu
  field_simp

/-- Concrete non-vacuity witnesses realizing `K₀ = 0`, `K₀ = 1`, and `K₀ = -1` for timelike first
kind meridian surfaces. -/
theorem firstKind_constGaussCurv_witnesses :
    (firstKindCylinderWitness 1 0 one_pos).IsFlat ∧
      (firstKindCylinderWitness 1 0 one_pos).HasConstGaussCurv 0 ∧
      firstKindCircleWitness.HasConstGaussCurv 1 ∧
      firstKindConstKNegOneWitness.HasConstGaussCurv (-1) := by
  have hflat := (firstKindCylinderWitness_props (r := 1) (c := 0) one_pos).1
  refine ⟨hflat, ?_, firstKindCircleWitness_props.1, firstKindConstKNegOneWitness_props⟩
  exact (FirstKindMeridianSurface.hasConstGaussCurv_iff _ 0).mpr
    ((FirstKindMeridianSurface.isFlat_iff _).mp hflat)

/-- Concrete non-vacuity witnesses realizing `K₀ = 0`, `K₀ = 1`, and `K₀ = -1` for timelike second
kind meridian surfaces. -/
theorem secondKind_constGaussCurv_witnesses :
    secondKindMinimalZeroDiscWitness.IsFlat ∧
      secondKindMinimalZeroDiscWitness.HasConstGaussCurv 0 ∧
      secondKindSinhCoshWitness.HasConstGaussCurv 1 ∧
      secondKindConstKNegOneWitness.HasConstGaussCurv (-1) := by
  have hflat := secondKindMinimalZeroDiscWitness_isMinimal.2
  refine ⟨hflat, ?_, secondKindSinhCoshWitness_props.1, secondKindConstKNegOneWitness_props⟩
  exact (SecondKindMeridianSurface.hasConstGaussCurv_iff _ 0).mpr
    ((SecondKindMeridianSurface.isFlat_iff _).mp hflat)

end Witnesses

end Papers.arxiv_2605_29037
