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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Timelike Meridian Surfaces with Parallel Mean Curvature Vector Field (Section 8)

Formalizes Section 8 of Victoria Bencheva and Velichka Milousheva, "Timelike meridian surfaces
of hyperbolic type in the Minkowski 4-space" (`arXiv:2605.29037v1`):
1. Normal covariant derivatives `D_X H` and `D_Y H` (`normConnX_meanCurvVec_eq`,
   `normConnX_meanCurvVec_eq_paper`, `normConnY_meanCurvVec_eq`) for both
   `FirstKindMeridianSurface` and `SecondKindMeridianSurface`.
2. Repaired Theorem 8.1 (`firstKind_hasParallelMeanCurv_iff`, `\ref{Th:meridSurfParralelH}`),
   hyperplane containment and CMC norm constancy in Cases (i)–(ii), and the flat cylinder
   counterexample `firstKind_pmc_case1_flat_counterexample` (`firstKindCylinderWitness 1 0`).
3. Emptiness of Case (ii) for `SecondKindMeridianSurface` (`secondKind_pmc_case2_impossible`),
   repaired Theorem 8.2 (`secondKind_hasParallelMeanCurv_iff`) including non-flatness, and
   non-vacuity instantiation via `secondKindSinhCoshWitness`.
4. Corollary 8.3 (`firstKind_pmc_isCMC_and_liesInHyperplane`,
   `secondKind_pmc_isCMC_and_liesInHyperplane`).

## Source correspondence

- `Timelike_hyperbolic_meridian_surfaces_ArXiv.tex`: Section 8
  (`\eqref{Eq:MeanCurvDeriv}`, `\ref{Th:meridSurfParralelH}`, `\eqref{Eq:MeanCurvDeriv2}`,
  Corollary 8.3).

## Formalization Notes

- Theorem 8.1(i) claims every Case (i) first kind surface with `DH = 0` is non-flat, whereas
  `firstKindCylinderWitness 1 0` satisfies `H ≠ 0`, `DH = 0`, `κ ≡ 0`, and Case (i) yet is flat.
- Theorem 8.2(ii) (`κ ≠ 0`, `f(u) = a`, `g(u) = ± u + b`) is empty because every
  `SecondKindMeridianSurface` satisfies `f'² - g'² = 1`, forcing `f' ≠ 0` everywhere.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Normal Covariant Derivatives of `H` -/

private lemma hasDerivAt_const_div_two_mul {f : ℝ → ℝ} {u c : ℝ}
    (hf : DifferentiableAt ℝ f u) (hfu : f u ≠ 0) :
    HasDerivAt (fun s ↦ c / (2 * f s)) (-(c * deriv f u / (2 * f u ^ 2))) u := by
  refine ((hasDerivAt_const u c).fun_div (hf.hasDerivAt.const_mul 2)
    (mul_ne_zero two_ne_zero hfu)).congr_deriv ?_
  field_simp [hfu]; ring

namespace FirstKindMeridianSurface

/-- Normal covariant derivative `D_X H` of `FirstKindMeridianSurface` in division-free form
valid across all of `S.I × S.J` (`\eqref{Eq:MeanCurvDeriv}`). -/
theorem normConnX_meanCurvVec_eq (S : FirstKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnX S.meanCurvVec u v =
      (S.kappa v * deriv S.f u / (2 * S.f u ^ 2)) • S.frameN1 u v -
        deriv (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) u • S.frameN2 u v := by
  have hx : (fun s ↦ S.meanCurvVec s v) =ᶠ[nhds u]
      fun s ↦ (-(S.kappa v / (2 * S.f s))) • S.frameN1 s v +
        (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s v :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ by
      rw [S.meanCurvVec_eq hs hv]; simp [sub_eq_add_neg, neg_smul]
  have hf0 : S.f u ≠ 0 := S.f_ne_zero hu
  have hα : DifferentiableAt ℝ (fun s ↦ -(S.kappa v / (2 * S.f s))) u :=
    ((differentiableAt_const (S.kappa v)).div ((S.differentiableAt_f hu).const_mul 2)
      (mul_ne_zero two_ne_zero hf0)).neg
  have hβ : DifferentiableAt ℝ (fun s ↦ -((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) u :=
    ((((S.differentiableAt_f hu).mul (S.differentiableAt_kappaM hu)).add
      (S.differentiableAt_deriv_g hu)).div ((S.differentiableAt_f hu).const_mul 2)
      (mul_ne_zero two_ne_zero hf0)).neg
  have hdα : deriv (fun s ↦ -(S.kappa v / (2 * S.f s))) u =
      S.kappa v * deriv S.f u / (2 * S.f u ^ 2) := by
    rw [(hasDerivAt_const_div_two_mul (S.differentiableAt_f hu) hf0
      (c := S.kappa v)).fun_neg.deriv]; ring
  rw [normConnX_def, covDerivX_def, partialU_def, hx.deriv_eq,
    ← partialU_def (fun s t ↦ (-(S.kappa v / (2 * S.f s))) • S.frameN1 s t +
      (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s t) u v,
    ← covDerivX_def, ← normConnX_def, S.normConnX_linear hu hv hα hβ, hdα, deriv.fun_neg]
  simp [neg_smul, sub_eq_add_neg]

/-- Paper-form `D_X H` for `FirstKindMeridianSurface` at points with `deriv S.g u ≠ 0`
(`\eqref{Eq:MeanCurvDeriv}`). -/
theorem normConnX_meanCurvVec_eq_paper (S : FirstKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) (hg : deriv S.g u ≠ 0) :
    S.normConnX S.meanCurvVec u v =
      (S.kappa v * deriv S.f u / (2 * S.f u ^ 2)) • S.frameN1 u v +
        deriv (fun s ↦ (S.f s * deriv (deriv S.f) s + deriv S.f s ^ 2 - 1) /
          (2 * S.f s * deriv S.g s)) u • S.frameN2 u v := by
  have hev : (fun s ↦ -((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) =ᶠ[nhds u]
      fun s ↦ (S.f s * deriv (deriv S.f) s + deriv S.f s ^ 2 - 1) / (2 * S.f s * deriv S.g s) := by
    filter_upwards [S.isOpen_I.mem_nhds hu,
      (S.differentiableAt_deriv_g hu).continuousAt.eventually_ne hg] with s hs hgs
    have hf0 := S.f_ne_zero hs; have hmul := S.deriv_g_mul_curvature_term hs
    field_simp; linear_combination -hmul
  rw [S.normConnX_meanCurvVec_eq hu hv, sub_eq_add_neg, ← neg_smul, ← deriv.fun_neg, hev.deriv_eq]

/-- Normal covariant derivative `D_Y H` of `FirstKindMeridianSurface`
(`\eqref{Eq:MeanCurvDeriv}`). -/
theorem normConnY_meanCurvVec_eq (S : FirstKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.meanCurvVec u v =
      (-(deriv S.kappa v / (2 * S.f u ^ 2))) • S.frameN1 u v := by
  have hy : (fun t ↦ S.meanCurvVec u t) =ᶠ[nhds v]
      fun t ↦ (-(S.kappa t / (2 * S.f u))) • S.frameN1 u t +
        (-((S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u))) • S.frameN2 u t :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ by
      rw [S.meanCurvVec_eq hu ht]; simp [sub_eq_add_neg, neg_smul]
  have hα : DifferentiableAt ℝ (fun t ↦ -(S.kappa t / (2 * S.f u))) v :=
    ((S.differentiableAt_kappa hv).div_const (2 * S.f u)).neg
  have hβ : DifferentiableAt ℝ
      (fun _ : ℝ ↦ -((S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u))) v :=
    differentiableAt_const _
  have hdα : deriv (fun t ↦ -(S.kappa t / (2 * S.f u))) v = -(deriv S.kappa v / (2 * S.f u)) :=
    ((S.differentiableAt_kappa hv).hasDerivAt.div_const (2 * S.f u)).fun_neg.deriv
  rw [normConnY_def, covDerivY_def, partialV_def, hy.deriv_eq,
    ← partialV_def (fun s t ↦ (-(S.kappa t / (2 * S.f s))) • S.frameN1 s t +
      (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s t) u v,
    ← covDerivY_def, ← normConnY_def, S.normConnY_linear hu hv hα hβ, hdα, deriv_const, mul_zero,
    zero_smul, add_zero]
  have hf0 := S.f_ne_zero hu; congr 1; field_simp

end FirstKindMeridianSurface

namespace SecondKindMeridianSurface

/-- Normal covariant derivative `D_X H` of `SecondKindMeridianSurface` in division-free form
valid across all of `S.I × S.J` (`\eqref{Eq:MeanCurvDeriv2}`). -/
theorem normConnX_meanCurvVec_eq (S : SecondKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnX S.meanCurvVec u v =
      (-(S.kappa v * deriv S.f u / (2 * S.f u ^ 2))) • S.frameN1 u v -
        deriv (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) u • S.frameN2 u v := by
  have hx : (fun s ↦ S.meanCurvVec s v) =ᶠ[nhds u]
      fun s ↦ (S.kappa v / (2 * S.f s)) • S.frameN1 s v +
        (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s v :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ by
      rw [S.meanCurvVec_eq hs hv, sub_eq_add_neg, neg_smul]
  have hf0 : S.f u ≠ 0 := S.f_ne_zero hu
  have hα : DifferentiableAt ℝ (fun s ↦ S.kappa v / (2 * S.f s)) u :=
    (differentiableAt_const (S.kappa v)).div ((S.differentiableAt_f hu).const_mul 2)
      (mul_ne_zero two_ne_zero hf0)
  have hβ : DifferentiableAt ℝ (fun s ↦ -((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) u :=
    ((((S.differentiableAt_f hu).mul (S.differentiableAt_kappaM hu)).add
      (S.differentiableAt_deriv_g hu)).div ((S.differentiableAt_f hu).const_mul 2)
      (mul_ne_zero two_ne_zero hf0)).neg
  rw [normConnX_def, covDerivX_def, partialU_def, hx.deriv_eq,
    ← partialU_def (fun s t ↦ (S.kappa v / (2 * S.f s)) • S.frameN1 s t +
      (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s t) u v,
    ← covDerivX_def, ← normConnX_def, S.normConnX_linear hu hv hα hβ,
    (hasDerivAt_const_div_two_mul (S.differentiableAt_f hu) hf0 (c := S.kappa v)).deriv,
    deriv.fun_neg]
  simp [neg_smul, sub_eq_add_neg]

/-- Paper-form `D_X H` for `SecondKindMeridianSurface` at points with `deriv S.g u ≠ 0`
(`\eqref{Eq:MeanCurvDeriv2}`). -/
theorem normConnX_meanCurvVec_eq_paper (S : SecondKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) (hg : deriv S.g u ≠ 0) :
    S.normConnX S.meanCurvVec u v =
      (-(S.kappa v * deriv S.f u / (2 * S.f u ^ 2))) • S.frameN1 u v -
        deriv (fun s ↦ (S.f s * deriv (deriv S.f) s + deriv S.f s ^ 2 - 1) /
          (2 * S.f s * deriv S.g s)) u • S.frameN2 u v := by
  have hev : (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) =ᶠ[nhds u]
      fun s ↦ (S.f s * deriv (deriv S.f) s + deriv S.f s ^ 2 - 1) / (2 * S.f s * deriv S.g s) := by
    filter_upwards [S.isOpen_I.mem_nhds hu,
      (S.differentiableAt_deriv_g hu).continuousAt.eventually_ne hg] with s hs hgs
    have hf0 := S.f_ne_zero hs; have hmul := S.deriv_g_mul_curvature_term hs
    field_simp; linear_combination hmul
  rw [S.normConnX_meanCurvVec_eq hu hv, hev.deriv_eq]

/-- Normal covariant derivative `D_Y H` of `SecondKindMeridianSurface`
(`\eqref{Eq:MeanCurvDeriv2}`). -/
theorem normConnY_meanCurvVec_eq (S : SecondKindMeridianSurface) {u v : ℝ}
    (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.meanCurvVec u v =
      (deriv S.kappa v / (2 * S.f u ^ 2)) • S.frameN1 u v := by
  have hy : (fun t ↦ S.meanCurvVec u t) =ᶠ[nhds v]
      fun t ↦ (S.kappa t / (2 * S.f u)) • S.frameN1 u t +
        (-((S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u))) • S.frameN2 u t :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ by
      rw [S.meanCurvVec_eq hu ht, sub_eq_add_neg, neg_smul]
  have hα : DifferentiableAt ℝ (fun t ↦ S.kappa t / (2 * S.f u)) v :=
    (S.differentiableAt_kappa hv).div_const (2 * S.f u)
  have hβ : DifferentiableAt ℝ
      (fun _ : ℝ ↦ -((S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u))) v :=
    differentiableAt_const _
  have hdα : deriv (fun t ↦ S.kappa t / (2 * S.f u)) v = deriv S.kappa v / (2 * S.f u) :=
    ((S.differentiableAt_kappa hv).hasDerivAt.div_const (2 * S.f u)).deriv
  rw [normConnY_def, covDerivY_def, partialV_def, hy.deriv_eq,
    ← partialV_def (fun s t ↦ (S.kappa t / (2 * S.f s)) • S.frameN1 s t +
      (-((S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s))) • S.frameN2 s t) u v,
    ← covDerivY_def, ← normConnY_def, S.normConnY_linear hu hv hα hβ, hdα, deriv_const, mul_zero,
    zero_smul, add_zero]
  have hf0 := S.f_ne_zero hu; congr 1; field_simp

end SecondKindMeridianSurface

/-! ### 2. First Kind Parallel Mean Curvature Surfaces (Theorem 8.1) -/

private lemma firstKind_Q_const_of_case1 (S : FirstKindMeridianSurface) {a c : ℝ} (ha : a ≠ 0)
    (hfg : ∀ u ∈ S.I, S.f u * deriv S.g u = c - a * S.f u ^ 2) :
    ∃ q : ℝ, q ≠ 0 ∧ ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u) = q := by
  let Q : ℝ → ℝ := fun u ↦ (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u)
  let U₁ : Set ℝ := {u ∈ S.I | deriv S.f u ≠ 0}
  have hQ_diff : ∀ u ∈ S.I, DifferentiableAt ℝ Q u := fun u hu ↦
    (((S.differentiableAt_f hu).mul (S.differentiableAt_kappaM hu)).add
      (S.differentiableAt_deriv_g hu)).div ((S.differentiableAt_f hu).const_mul 2)
      (mul_ne_zero two_ne_zero (S.f_ne_zero hu))
  have hQ_flat : ∀ t ∈ S.I \ closure U₁, HasDerivAt Q 0 t := fun t ht ↦ by
    have hV_open : IsOpen (S.I ∩ (closure U₁)ᶜ) := S.isOpen_I.inter isClosed_closure.isOpen_compl
    have hV_mem : S.I ∩ (closure U₁)ᶜ ∈ nhds t := hV_open.mem_nhds ⟨ht.1, ht.2⟩
    have hdf_ev : deriv S.f =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem hV_mem
      fun s hs ↦ by_contra fun hne ↦ hs.2 (subset_closure ⟨hs.1, hne⟩)
    have hd2f_ev : deriv (deriv S.f) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_mem] with s hs
      have hds : deriv S.f =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
        (hV_open.mem_nhds hs) fun r hr ↦ by_contra fun hne ↦ hr.2 (subset_closure ⟨hr.1, hne⟩)
      rw [hds.deriv_eq, deriv_const]
    have hd2g_ev : deriv (deriv S.g) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_mem, hdf_ev] with s hs hds; rw [S.deriv_deriv_g_eq hs.1, hds, mul_zero]
    have hkm_ev : S.kappaM =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdf_ev, hd2f_ev, hd2g_ev] with s hs1 hs2 hs3
      rw [FirstKindMeridianSurface.kappaM_def, hs1, hs2, hs3]; ring
    have h_f : HasDerivAt S.f 0 t := by
      simpa [hdf_ev.eq_of_nhds] using (S.differentiableAt_f ht.1).hasDerivAt
    have h_km : HasDerivAt S.kappaM 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hkm_ev
    have h_dg : HasDerivAt (deriv S.g) 0 t := by
      simpa [hd2g_ev.eq_of_nhds] using (S.differentiableAt_deriv_g ht.1).hasDerivAt
    exact (((h_f.fun_mul h_km).fun_add h_dg).fun_div (h_f.const_mul (2 : ℝ))
      (mul_ne_zero two_ne_zero (S.f_ne_zero ht.1))).congr_deriv (by ring)
  by_cases hU : U₁.Nonempty
  · obtain ⟨u₁, hu₁⟩ := hU
    have hQ_U1 : ∀ u ∈ U₁, Q u = -a := fun u hu ↦ by
      have hev : (fun s ↦ S.f s * deriv S.g s) =ᶠ[nhds u] fun s ↦ c - a * S.f s ^ 2 :=
        Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu.1) fun s hs ↦ hfg s hs
      have h1 := S.hasDerivAt_f_mul_deriv_g hu.1
      have h2 := ((hasDerivAt_const u c).fun_sub
        (((S.differentiableAt_f hu.1).hasDerivAt.fun_pow 2).const_mul a)).congr_of_eventuallyEq hev
      have hdeq : deriv S.f u * (S.f u * S.kappaM u + deriv S.g u) =
          deriv S.f u * (-2 * a * S.f u) := by linear_combination h1.unique h2
      dsimp only [Q]; rw [mul_left_cancel₀ hu.2 hdeq]; have hf0 := S.f_ne_zero hu.1; field_simp
    have hQ_cl : ∀ u ∈ S.I ∩ closure U₁, Q u = -a := fun u hu ↦ by
      have : (nhdsWithin u U₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu.2
      exact tendsto_nhds_unique ((hQ_diff u hu.1).continuousAt.continuousWithinAt (s := U₁))
        (tendsto_const_nhds.congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (hQ_U1 s hs).symm))
    have hmvt : ∀ x y : ℝ, x < y → Icc x y ⊆ S.I → (∀ t ∈ Ioo x y, t ∉ closure U₁) →
        Q x = Q y := fun x y hxy hsub hdisj ↦ by
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) hxy
        (fun s hs ↦ (hQ_diff s (hsub hs)).continuousAt.continuousWithinAt)
        fun t ht ↦ hQ_flat t ⟨hsub ⟨ht.1.le, ht.2.le⟩, hdisj t ht⟩
      linarith [(div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hslope.symm]
    refine ⟨-a, neg_ne_zero.mpr ha, fun u hu ↦ ?_⟩
    by_cases hcl : u ∈ closure U₁
    · exact hQ_cl u ⟨hu, hcl⟩
    · rcases lt_trichotomy u u₁ with hlt | rfl | hgt
      · have hsub := S.convex_I.ordConnected.out hu hu₁.1
        have hKb : BddBelow (closure U₁ ∩ Icc u u₁) := ⟨u, fun _ hx ↦ hx.2.1⟩
        let t₀ := sInf (closure U₁ ∩ Icc u u₁)
        have ht₀ : t₀ ∈ closure U₁ ∩ Icc u u₁ := (isClosed_closure.inter isClosed_Icc).csInf_mem
          ⟨u₁, subset_closure hu₁, le_of_lt hlt, le_rfl⟩ hKb
        exact (hmvt u t₀ (lt_of_le_of_ne ht₀.2.1 fun h ↦ hcl (h ▸ ht₀.1))
          (fun s hs ↦ hsub ⟨hs.1, hs.2.trans ht₀.2.2⟩)
          fun t ht htcl ↦ absurd (csInf_le hKb ⟨htcl, ht.1.le, ht.2.le.trans ht₀.2.2⟩)
            (not_le_of_gt ht.2)).trans (hQ_cl t₀ ⟨hsub ht₀.2, ht₀.1⟩)
      · exact absurd (subset_closure hu₁) hcl
      · have hsub := S.convex_I.ordConnected.out hu₁.1 hu
        have hKb : BddAbove (closure U₁ ∩ Icc u₁ u) := ⟨u, fun _ hx ↦ hx.2.2⟩
        let t₀ := sSup (closure U₁ ∩ Icc u₁ u)
        have ht₀ : t₀ ∈ closure U₁ ∩ Icc u₁ u := (isClosed_closure.inter isClosed_Icc).csSup_mem
          ⟨u₁, subset_closure hu₁, le_rfl, le_of_lt hgt⟩ hKb
        exact (hmvt t₀ u (lt_of_le_of_ne ht₀.2.2 fun h ↦ hcl (h.symm ▸ ht₀.1))
          (fun s hs ↦ hsub ⟨ht₀.2.1.trans hs.1, hs.2⟩)
          fun t ht htcl ↦ absurd (le_csSup hKb ⟨htcl, ht₀.2.1.trans ht.1.le, ht.2.le⟩)
            (not_le_of_gt ht.1)).symm.trans (hQ_cl t₀ ⟨hsub ht₀.2, ht₀.1⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    have hdf0 : ∀ u ∈ S.I, deriv S.f u = 0 := fun u hu ↦
      by_contra fun hne ↦ Set.eq_empty_iff_forall_notMem.mp hU u ⟨hu, hne⟩
    have hQ_diffOn : DifferentiableOn ℝ Q S.I :=
      fun u hu ↦ (hQ_diff u hu).differentiableWithinAt
    obtain ⟨q, hq⟩ := S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected
      hQ_diffOn fun u hu ↦ (hQ_flat u ⟨hu, by simp [hU]⟩).deriv
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    have hq_ne : q ≠ 0 := by
      have hd2f : deriv (deriv S.f) u₀ = 0 := by
        have hev : deriv S.f =ᶠ[nhds u₀] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu₀) hdf0
        rw [hev.deriv_eq, deriv_const]
      have hd2g : deriv (deriv S.g) u₀ = 0 := by rw [S.deriv_deriv_g_eq hu₀, hdf0 u₀ hu₀, mul_zero]
      have hkm : S.kappaM u₀ = 0 := by
        rw [FirstKindMeridianSurface.kappaM_def, hdf0 u₀ hu₀, hd2f, hd2g]; ring
      have hdg2 : deriv S.g u₀ ^ 2 = 1 := by
        have hm := S.unitSpeed_meridian u₀ hu₀; rw [hdf0 u₀ hu₀] at hm; linarith
      rw [← hq u₀ hu₀]; dsimp only [Q]; rw [hkm, mul_zero, zero_add]
      exact div_ne_zero (fun h0 ↦ by rw [h0] at hdg2; norm_num at hdg2)
        (mul_ne_zero two_ne_zero (S.f_ne_zero hu₀))
    exact ⟨q, hq_ne, hq⟩

/-- Case (i) of Theorem 8.1 implies `HasParallelMeanCurv`, nonzero constant mean curvature norm,
and hyperplane containment for `FirstKindMeridianSurface`. -/
theorem firstKind_pmc_case1_props (S : FirstKindMeridianSurface) {a c : ℝ} (ha : a ≠ 0)
    (hk : ∀ v ∈ S.J, S.kappa v = 0)
    (hfg : ∀ u ∈ S.I, S.f u * deriv S.g u = c - a * S.f u ^ 2) :
    S.HasParallelMeanCurv ∧ (∃ a₀ : ℝ, a₀ ≠ 0 ∧ S.HasConstMeanCurvNorm a₀) ∧
      S.LiesInHyperplane := by
  obtain ⟨q, hq_ne, hq⟩ := firstKind_Q_const_of_case1 S ha hfg
  refine ⟨?_, ⟨|q|, abs_ne_zero.mpr hq_ne, ?_⟩, S.liesInHyperplane_of_kappa_eq_zero hk⟩
  · rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff]
    intro u hu v hv
    have hevQ : (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) =ᶠ[nhds u]
        fun _ ↦ q := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) hq
    have hevK : S.kappa =ᶠ[nhds v] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) hk
    exact ⟨by rw [S.normConnX_meanCurvVec_eq hu hv, hk v hv, hevQ.deriv_eq, deriv_const]; simp,
      by rw [S.normConnY_meanCurvVec_eq hu hv, hevK.deriv_eq, deriv_const]; simp⟩
  · rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff]
    intro u hu v hv
    have hmul : S.f u * S.kappaM u + deriv S.g u = q * (2 * S.f u) :=
      (div_eq_iff (mul_ne_zero two_ne_zero (S.f_ne_zero hu))).mp (hq u hu)
    rw [S.meanCurvNorm_eq hu hv, hk v hv, hmul, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos (S.pos_f u hu)),
      mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero (S.f_ne_zero hu))]

/-- Case (ii) of Theorem 8.1 (`κ ≡ k₀ ≠ 0`, `f ≡ a`, `g(u) = sg * u + b`) implies
`HasParallelMeanCurv`, flatness, nonzero constant mean curvature norm, and containment in the
hyperplane orthogonal to the constant normal vector `sg • N₁ - k₀ • N₂`. -/
theorem firstKind_pmc_case2_props (S : FirstKindMeridianSurface) {k₀ a b sg : ℝ}
    (hk0 : k₀ ≠ 0) (hsg : sg = 1 ∨ sg = -1) (hk : ∀ v ∈ S.J, S.kappa v = k₀)
    (hfg : ∀ u ∈ S.I, S.f u = a ∧ S.g u = sg * u + b) :
    S.HasParallelMeanCurv ∧ S.IsFlat ∧
      S.HasConstMeanCurvNorm (Real.sqrt (k₀ ^ 2 + 1) / (2 * a)) ∧
      Real.sqrt (k₀ ^ 2 + 1) / (2 * a) ≠ 0 ∧ S.LiesInHyperplane := by
  obtain ⟨u₀, hu₀⟩ := S.nonempty_I; obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have ha_pos : 0 < a := by rw [← (hfg u₀ hu₀).1]; exact S.pos_f u₀ hu₀
  have hdf : ∀ u ∈ S.I, deriv S.f u = 0 := fun u hu ↦
    (Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦
      (hfg s hs).1).deriv_eq.trans (deriv_const _ _)
  have hdg : ∀ u ∈ S.I, deriv S.g u = sg := fun u hu ↦ by
    have hev := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ (hfg s hs).2
    rw [hev.deriv_eq]; exact (((hasDerivAt_id u).const_mul sg).add_const b).deriv.trans (by ring)
  have hkm : ∀ u ∈ S.I, S.kappaM u = 0 := fun u hu ↦ by
    have hfev := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) hdf
    have hgev := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) hdg
    rw [FirstKindMeridianSurface.kappaM_def, hdf u hu, hdg u hu,
      hfev.deriv_eq, hgev.deriv_eq, deriv_const, deriv_const]; ring
  have hsg_sq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  refine ⟨?_, (S.isFlat_of_kappaM_eq_zero hkm).1, ?_,
    div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (mul_ne_zero two_ne_zero ha_pos.ne'), ?_⟩
  · rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff]; intro u hu v hv
    have hevQ : (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) =ᶠ[nhds u]
        fun _ ↦ sg / (2 * a) := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu)
      fun s hs ↦ by rw [(hfg s hs).1, hkm s hs, hdg s hs]; ring
    have hevK : S.kappa =ᶠ[nhds v] fun _ ↦ k₀ :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) hk
    exact ⟨by rw [S.normConnX_meanCurvVec_eq hu hv, hdf u hu, hevQ.deriv_eq, deriv_const]; simp,
      by rw [S.normConnY_meanCurvVec_eq hu hv, hevK.deriv_eq, deriv_const]; simp⟩
  · rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff]; intro u hu v hv
    rw [S.meanCurvNorm_eq hu hv, hk v hv, (hfg u hu).1, hkm u hu, hdg u hu, mul_zero, zero_add,
      hsg_sq]
  · rw [FirstKindMeridianSurface.liesInHyperplane_iff, liesInHyperplaneOn_iff]
    let nbar : ℝ → Fin 3 → ℝ := fun v ↦ sg • S.sphereNormal v - (k₀ * sg) • S.l v
    have hnbar_deriv : ∀ v ∈ S.J, deriv nbar v = 0 := fun v hv ↦ by
      have hd : HasDerivAt nbar (sg • deriv S.sphereNormal v - (k₀ * sg) • deriv S.l v) v :=
        ((S.differentiableAt_sphereNormal hv).hasDerivAt.const_smul sg).fun_sub
          ((S.differentiableAt_l hv).hasDerivAt.const_smul (k₀ * sg))
      rw [hd.deriv, S.deriv_sphereNormal_eq hv, S.deriv_l_eq v, hk v hv]; module
    have hnbar_const : ∀ v ∈ S.J, nbar v = nbar v₀ := fun v hv ↦
      S.isOpen_J.is_const_of_deriv_eq_zero S.convex_J.isPreconnected
        (fun w hw ↦ (((S.differentiableAt_sphereNormal hw).const_smul sg).sub
          ((S.differentiableAt_l hw).const_smul (k₀ * sg))).differentiableWithinAt)
        hnbar_deriv hv hv₀
    let N₀ : Fin 4 → ℝ := sg • S.frameN1 u₀ v₀ - k₀ • S.frameN2 u₀ v₀
    have hN₀_eq : N₀ = embedE31 (nbar v₀) := by
      dsimp only [N₀, nbar]
      rw [FirstKindMeridianSurface.frameN1_def, FirstKindMeridianSurface.frameN2_def,
        hdf u₀ hu₀, hdg u₀ hu₀, zero_smul, sub_zero, map_sub, map_smul, map_smul, smul_smul]
    have hN₀_ne : N₀ ≠ 0 := fun h0 ↦ hk0 <| neg_eq_zero.mp ((S.frameN_linear_eq_zero_iff hu₀ hv₀).mp
      (by simpa [N₀, sub_eq_add_neg, neg_smul] using h0)).2
    refine ⟨S.immersion u₀ v₀, N₀, hN₀_ne, fun u hu v hv ↦ ?_⟩
    have horth : ∀ s ∈ S.I, ∀ t ∈ S.J, r41Inner (S.immersion s t) N₀ = -(a * k₀ * sg) :=
      fun s hs t ht ↦ by
        rw [hN₀_eq, ← hnbar_const t ht, FirstKindMeridianSurface.immersion_def, (hfg s hs).1,
          r41Inner_add_left, r41Inner_smul_left, r41Inner_smul_left, r41Inner_embedE31,
          r41Inner_stdE1_embedE31, mul_zero, add_zero]
        dsimp only [nbar]
        rw [e31Inner_sub_right, e31Inner_smul_right, e31Inner_smul_right, e31Inner_comm (S.l t),
          S.e31Inner_normal_l t, S.e31Inner_l_self ht]; ring
    rw [r41Inner_sub_left, horth u hu v hv, horth u₀ hu₀ v₀ hv₀, sub_self]

/-- **Theorem 8.1 (repaired, `\ref{Th:meridSurfParralelH}`)**: Under the standing non-minimal
hypothesis `H ≠ 0`, a `FirstKindMeridianSurface` has parallel mean curvature vector field iff
either Case (i) (`κ ≡ 0`, `f g' = c - a f²`) or Case (ii) (`κ ≡ k₀ ≠ 0`, `f ≡ a`,
`g(u) = sg u + b`) holds. -/
theorem firstKind_hasParallelMeanCurv_iff (S : FirstKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) :
    S.HasParallelMeanCurv ↔
      ((∀ v ∈ S.J, S.kappa v = 0) ∧
        ∃ a c : ℝ, a ≠ 0 ∧
          (∀ u ∈ S.I, S.f u * deriv S.g u = c - a * S.f u ^ 2) ∧
          (∀ u ∈ S.I, deriv S.f u ^ 2 = 1 - ((c - a * S.f u ^ 2) / S.f u) ^ 2)) ∨
      (∃ k₀ a b sg : ℝ, k₀ ≠ 0 ∧ (sg = 1 ∨ sg = -1) ∧
        (∀ v ∈ S.J, S.kappa v = k₀) ∧
        (∀ u ∈ S.I, S.f u = a ∧ S.g u = sg * u + b)) := by
  constructor
  · intro hpmc
    rw [FirstKindMeridianSurface.hasParallelMeanCurv_iff] at hpmc
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I; obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hdk : ∀ v ∈ S.J, deriv S.kappa v = 0 := fun v hv ↦ by
      have hy := (hpmc u₀ hu₀ v hv).2; rw [S.normConnY_meanCurvVec_eq hu₀ hv] at hy
      have h0 : -(deriv S.kappa v / (2 * S.f u₀ ^ 2)) • S.frameN1 u₀ v +
          (0 : ℝ) • S.frameN2 u₀ v = 0 := by simpa using hy
      have hd := neg_eq_zero.mp ((S.frameN_linear_eq_zero_iff hu₀ hv).mp h0).1
      exact (div_eq_zero_iff.mp hd).resolve_right
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 (S.f_ne_zero hu₀)))
    obtain ⟨k₀, hk₀⟩ := S.isOpen_J.exists_is_const_of_deriv_eq_zero S.convex_J.isPreconnected
      (fun v hv ↦ (S.differentiableAt_kappa hv).differentiableWithinAt) hdk
    by_cases hkzero : k₀ = 0
    · left; subst hkzero; have hk : ∀ v ∈ S.J, S.kappa v = 0 := hk₀
      let Q : ℝ → ℝ := fun u ↦ (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u)
      have hdQ : ∀ u ∈ S.I, deriv Q u = 0 := fun u hu ↦ by
        have hx := (hpmc u hu v₀ hv₀).1; rw [S.normConnX_meanCurvVec_eq hu hv₀, hk v₀ hv₀] at hx
        have h0 : (0 : ℝ) • S.frameN1 u v₀ + (-deriv Q u) • S.frameN2 u v₀ = 0 := by
          simpa [Q, sub_eq_add_neg, neg_smul] using hx
        exact neg_eq_zero.mp ((S.frameN_linear_eq_zero_iff hu hv₀).mp h0).2
      have hQ_diff : DifferentiableOn ℝ Q S.I := fun u hu ↦
        ((((S.differentiableAt_f hu).mul (S.differentiableAt_kappaM hu)).add
          (S.differentiableAt_deriv_g hu)).div ((S.differentiableAt_f hu).const_mul 2)
          (mul_ne_zero two_ne_zero (S.f_ne_zero hu))).differentiableWithinAt
      obtain ⟨q₀, hq₀⟩ :=
        S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hQ_diff hdQ
      have hq₀_ne : q₀ ≠ 0 := fun hz ↦ hnz u₀ hu₀ v₀ hv₀ <| (S.meanCurvVec_eq_zero_iff hu₀ hv₀).mpr
        ⟨hk v₀ hv₀, (div_eq_zero_iff.mp (hz ▸ hq₀ u₀ hu₀)).resolve_right
          (mul_ne_zero two_ne_zero (S.f_ne_zero hu₀))⟩
      let a : ℝ := -q₀; let φ : ℝ → ℝ := fun u ↦ S.f u * deriv S.g u + a * S.f u ^ 2
      have hdφ : ∀ u ∈ S.I, deriv φ u = 0 := fun u hu ↦ by
        have h1 := S.hasDerivAt_f_mul_deriv_g hu
        have h2 := ((S.differentiableAt_f hu).hasDerivAt.fun_pow 2).const_mul a
        rw [(h1.fun_add h2).deriv]
        have hval := hq₀ u hu; dsimp only [Q] at hval
        rw [div_eq_iff (mul_ne_zero two_ne_zero (S.f_ne_zero hu))] at hval
        have hmul : S.f u * S.kappaM u + deriv S.g u = -2 * a * S.f u := by dsimp only [a]; linarith
        rw [hmul]; ring
      have hφ_diff : DifferentiableOn ℝ φ S.I := fun u hu ↦
        (((S.differentiableAt_f hu).mul (S.differentiableAt_deriv_g hu)).add
          (((S.differentiableAt_f hu).pow 2).const_mul a)).differentiableWithinAt
      obtain ⟨c, hc⟩ :=
        S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hφ_diff hdφ
      refine ⟨hk, a, c, neg_ne_zero.mpr hq₀_ne, fun u hu ↦ by linarith [hc u hu], fun u hu ↦ ?_⟩
      have hdg : deriv S.g u = (c - a * S.f u ^ 2) / S.f u :=
        (eq_div_iff (S.f_ne_zero hu)).mpr (by linarith [hc u hu])
      rw [← hdg]; linarith [S.unitSpeed_meridian u hu]
    · right
      have hdf : ∀ u ∈ S.I, deriv S.f u = 0 := fun u hu ↦ by
        have hx := (hpmc u hu v₀ hv₀).1; rw [S.normConnX_meanCurvVec_eq hu hv₀, hk₀ v₀ hv₀] at hx
        have h0 : (k₀ * deriv S.f u / (2 * S.f u ^ 2)) • S.frameN1 u v₀ +
            (-deriv (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) u) •
              S.frameN2 u v₀ = 0 := by simpa [sub_eq_add_neg, neg_smul] using hx
        have hd := ((S.frameN_linear_eq_zero_iff hu hv₀).mp h0).1
        have hmul := (div_eq_zero_iff.mp hd).resolve_right
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 (S.f_ne_zero hu)))
        exact (mul_eq_zero.mp hmul).resolve_left hkzero
      obtain ⟨a, ha⟩ := S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected
        (fun u hu ↦ (S.differentiableAt_f hu).differentiableWithinAt) hdf
      have hdg_diff : DifferentiableOn ℝ (deriv S.g) S.I :=
        fun u hu ↦ (S.differentiableAt_deriv_g hu).differentiableWithinAt
      obtain ⟨sg, hsg_eq⟩ := S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected
        hdg_diff fun u hu ↦ by
          change deriv (deriv S.g) u = 0; rw [S.deriv_deriv_g_eq hu, hdf u hu, mul_zero]
      have hsg_sq : sg ^ 2 = 1 := by
        have hm := S.unitSpeed_meridian u₀ hu₀; rw [hdf u₀ hu₀, hsg_eq u₀ hu₀] at hm; linarith
      let ψ : ℝ → ℝ := fun u ↦ S.g u - sg * u
      have hdψ : ∀ u ∈ S.I, deriv ψ u = 0 := fun u hu ↦ by
        have hd := (S.differentiableAt_g hu).hasDerivAt.fun_sub ((hasDerivAt_id u).const_mul sg)
        rw [show deriv ψ u = _ from hd.deriv, hsg_eq u hu]; ring
      have hψ_diff : DifferentiableOn ℝ ψ S.I := fun u hu ↦
        ((S.differentiableAt_g hu).sub ((differentiableAt_id).const_mul sg)).differentiableWithinAt
      obtain ⟨b, hb⟩ :=
        S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hψ_diff hdψ
      exact ⟨k₀, a, b, sg, hkzero, sq_eq_one_iff.mp hsg_sq, hk₀,
        fun u hu ↦ ⟨ha u hu, by linarith [hb u hu]⟩⟩
  · rintro (⟨hk, a, c, ha, hfg, _⟩ | ⟨k₀, a, b, sg, hk0, hsg, hk, hfg⟩)
    · exact (firstKind_pmc_case1_props S ha hk hfg).1
    · exact (firstKind_pmc_case2_props S hk0 hsg hk hfg).1

/-! ### 3. Second Kind Parallel Mean Curvature Surfaces (Theorem 8.2) -/

/-- Any `SecondKindMeridianSurface` with `HasParallelMeanCurv` automatically has `κ ≡ 0` on
`S.J`, because `D_X H = 0` gives `κ(v) f'(u) = 0` while `S.deriv_f_ne_zero` forces `f'(u) ≠ 0`. -/
theorem secondKind_kappa_eq_zero_of_hasParallelMeanCurv (S : SecondKindMeridianSurface)
    (hpmc : S.HasParallelMeanCurv) : ∀ v ∈ S.J, S.kappa v = 0 := by
  rw [SecondKindMeridianSurface.hasParallelMeanCurv_iff] at hpmc
  obtain ⟨u₀, hu₀⟩ := S.nonempty_I
  intro v hv
  have hx := (hpmc u₀ hu₀ v hv).1; rw [S.normConnX_meanCurvVec_eq hu₀ hv] at hx
  have h0 : (-(S.kappa v * deriv S.f u₀ / (2 * S.f u₀ ^ 2))) • S.frameN1 u₀ v +
      (-deriv (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) u₀) •
        S.frameN2 u₀ v = 0 := by simpa [sub_eq_add_neg, neg_smul] using hx
  have hmul := (div_eq_zero_iff.mp (neg_eq_zero.mp
    ((S.frameN_linear_eq_zero_iff hu₀ hv).mp h0).1)).resolve_right
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (S.f_ne_zero hu₀)))
  exact (mul_eq_zero.mp hmul).resolve_right (S.deriv_f_ne_zero hu₀)

/-- Refutation of Theorem 8.2(ii) (`\ref{Th:meridSurfParralelH}`): no
`SecondKindMeridianSurface` with parallel mean curvature has `κ ≠ 0`, and no
`SecondKindMeridianSurface` has constant `f(u) = a`. -/
theorem secondKind_pmc_case2_impossible :
    (¬ ∃ S : SecondKindMeridianSurface,
      (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
        S.HasParallelMeanCurv ∧ ∃ v ∈ S.J, S.kappa v ≠ 0) ∧
    (¬ ∃ S : SecondKindMeridianSurface,
      ∃ a b sg : ℝ, ∀ u ∈ S.I, S.f u = a ∧ S.g u = sg * u + b) := by
  constructor
  · rintro ⟨S, _, hpmc, v, hv, hkne⟩
    exact hkne (secondKind_kappa_eq_zero_of_hasParallelMeanCurv S hpmc v hv)
  · rintro ⟨S, a, b, sg, hfg⟩
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I
    have hev : S.f =ᶠ[nhds u₀] fun _ ↦ a :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu₀) fun u hu ↦ (hfg u hu).1
    exact S.deriv_f_ne_zero hu₀ (by rw [hev.deriv_eq, deriv_const])

/-- Every `SecondKindMeridianSurface` satisfying Case (i) of Theorem 8.2 is non-flat, has
constant nonzero mean curvature norm `|a|`, and lies in an affine hyperplane. -/
theorem secondKind_pmc_case1_props (S : SecondKindMeridianSurface) {a c : ℝ} (ha : a ≠ 0)
    (hk : ∀ v ∈ S.J, S.kappa v = 0)
    (hfg : ∀ u ∈ S.I, S.f u * deriv S.g u = c + a * S.f u ^ 2) :
    S.HasParallelMeanCurv ∧ ¬ S.IsFlat ∧ S.HasConstMeanCurvNorm |a| ∧
      (|a| : ℝ) ≠ 0 ∧ S.LiesInHyperplane := by
  have hQ : ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u) = a := fun u hu ↦ by
    have hev : (fun s ↦ S.f s * deriv S.g s) =ᶠ[nhds u] fun s ↦ c + a * S.f s ^ 2 :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hfg s hs
    have h1 := S.hasDerivAt_f_mul_deriv_g hu
    have h2 := ((hasDerivAt_const u c).fun_add
      (((S.differentiableAt_f hu).hasDerivAt.fun_pow 2).const_mul a)).congr_of_eventuallyEq hev
    have hdeq : deriv S.f u * (S.f u * S.kappaM u + deriv S.g u) =
        deriv S.f u * (2 * a * S.f u) := by linear_combination h1.unique h2
    rw [mul_left_cancel₀ (S.deriv_f_ne_zero hu) hdeq]; have hf0 := S.f_ne_zero hu; field_simp
  have hpmc : S.HasParallelMeanCurv := by
    rw [SecondKindMeridianSurface.hasParallelMeanCurv_iff]; intro u hu v hv
    have hevQ : (fun s ↦ (S.f s * S.kappaM s + deriv S.g s) / (2 * S.f s)) =ᶠ[nhds u]
        fun _ ↦ a := Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) hQ
    have hevK : S.kappa =ᶠ[nhds v] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) hk
    exact ⟨by rw [S.normConnX_meanCurvVec_eq hu hv, hk v hv, hevQ.deriv_eq, deriv_const]; simp,
      by rw [S.normConnY_meanCurvVec_eq hu hv, hevK.deriv_eq, deriv_const]; simp⟩
  have hnotFlat : ¬ S.IsFlat := fun hflat ↦ by
    rw [SecondKindMeridianSurface.isFlat_iff] at hflat
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I; obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    have hpoly : ∀ u ∈ S.I, a ^ 2 * S.f u ^ 4 - c ^ 2 = 0 := fun u hu ↦ by
      have hf0 := S.f_ne_zero hu
      have hd2 : deriv (deriv S.f) u = 0 :=
        (div_eq_zero_iff.mp (S.gaussCurv_eq hu hv₀ ▸ hflat u hu v₀ hv₀)).resolve_right hf0
      have hmul : S.f u * S.kappaM u + deriv S.g u = 2 * a * S.f u := by
        have h := (div_eq_iff (mul_ne_zero two_ne_zero hf0)).mp (hQ u hu); linarith
      have hdg : deriv S.g u = (c + a * S.f u ^ 2) / S.f u :=
        (eq_div_iff hf0).mpr (by linarith [hfg u hu])
      have hterm := S.deriv_g_mul_curvature_term hu
      have hspd : deriv S.f u ^ 2 - 1 = ((c + a * S.f u ^ 2) / S.f u) ^ 2 := by
        rw [← hdg]; linarith [S.unitSpeed_meridian u hu]
      rw [hd2, mul_zero, zero_add, hmul, hdg, hspd] at hterm; field_simp at hterm; linarith
    have hev : (fun s ↦ a ^ 2 * S.f s ^ 4 - c ^ 2) =ᶠ[nhds u₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu₀) hpoly
    have hd := ((((S.differentiableAt_f hu₀).hasDerivAt.fun_pow 4).const_mul (a ^ 2)).sub_const
      (c ^ 2)).congr_of_eventuallyEq hev.symm
    have hd0 : 4 * a ^ 2 * S.f u₀ ^ 3 * deriv S.f u₀ = 0 := by
      have h := hd.deriv; rw [deriv_const, show (4 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat] at h
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
      (pow_ne_zero 3 (S.f_ne_zero hu₀))) (S.deriv_f_ne_zero hu₀) hd0
  have hcmc : S.HasConstMeanCurvNorm |a| := by
    rw [SecondKindMeridianSurface.hasConstMeanCurvNorm_iff]; intro u hu v hv
    have hmul : S.f u * S.kappaM u + deriv S.g u = a * (2 * S.f u) :=
      (div_eq_iff (mul_ne_zero two_ne_zero (S.f_ne_zero hu))).mp (hQ u hu)
    rw [S.meanCurvNorm_eq hu hv, hk v hv, hmul, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos (S.pos_f u hu)),
      mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero (S.f_ne_zero hu))]
  exact ⟨hpmc, hnotFlat, hcmc, abs_ne_zero.mpr ha, S.liesInHyperplane_of_kappa_eq_zero hk⟩

/-- **Theorem 8.2 (repaired)**: Under `H ≠ 0`, a `SecondKindMeridianSurface` has parallel mean
curvature vector field iff `κ ≡ 0` and `(f g')' = 2 a f f'` integrates to `f g' = c + a f²`
(`a ≠ 0`) with `f'² = 1 + ((c + a f²) / f)²`. Case (ii) is empty. -/
theorem secondKind_hasParallelMeanCurv_iff (S : SecondKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) :
    S.HasParallelMeanCurv ↔
      (∀ v ∈ S.J, S.kappa v = 0) ∧
        ∃ a c : ℝ, a ≠ 0 ∧
          ∀ u ∈ S.I,
            S.f u * deriv S.g u = c + a * S.f u ^ 2 ∧
              deriv S.f u ^ 2 = 1 + ((c + a * S.f u ^ 2) / S.f u) ^ 2 := by
  constructor
  · intro hpmc
    have hk := secondKind_kappa_eq_zero_of_hasParallelMeanCurv S hpmc
    rw [SecondKindMeridianSurface.hasParallelMeanCurv_iff] at hpmc
    obtain ⟨u₀, hu₀⟩ := S.nonempty_I; obtain ⟨v₀, hv₀⟩ := S.nonempty_J
    let Q : ℝ → ℝ := fun u ↦ (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u)
    have hdQ : ∀ u ∈ S.I, deriv Q u = 0 := fun u hu ↦ by
      have hx := (hpmc u hu v₀ hv₀).1; rw [S.normConnX_meanCurvVec_eq hu hv₀, hk v₀ hv₀] at hx
      have h0 : (0 : ℝ) • S.frameN1 u v₀ + (-deriv Q u) • S.frameN2 u v₀ = 0 := by
        simpa [Q, sub_eq_add_neg, neg_smul] using hx
      exact neg_eq_zero.mp ((S.frameN_linear_eq_zero_iff hu hv₀).mp h0).2
    have hQ_diff : DifferentiableOn ℝ Q S.I := fun u hu ↦
      ((((S.differentiableAt_f hu).mul (S.differentiableAt_kappaM hu)).add
        (S.differentiableAt_deriv_g hu)).div ((S.differentiableAt_f hu).const_mul 2)
        (mul_ne_zero two_ne_zero (S.f_ne_zero hu))).differentiableWithinAt
    obtain ⟨a, ha_eq⟩ :=
      S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hQ_diff hdQ
    have ha : a ≠ 0 := fun hz ↦ hnz u₀ hu₀ v₀ hv₀ <| (S.meanCurvVec_eq_zero_iff hu₀ hv₀).mpr
      ⟨hk v₀ hv₀, (div_eq_zero_iff.mp (hz ▸ ha_eq u₀ hu₀)).resolve_right
        (mul_ne_zero two_ne_zero (S.f_ne_zero hu₀))⟩
    let φ : ℝ → ℝ := fun u ↦ S.f u * deriv S.g u - a * S.f u ^ 2
    have hdφ : ∀ u ∈ S.I, deriv φ u = 0 := fun u hu ↦ by
      have h1 := S.hasDerivAt_f_mul_deriv_g hu
      have h2 := ((S.differentiableAt_f hu).hasDerivAt.fun_pow 2).const_mul a
      rw [(h1.fun_sub h2).deriv]
      have hval := ha_eq u hu; dsimp only [Q] at hval
      rw [div_eq_iff (mul_ne_zero two_ne_zero (S.f_ne_zero hu))] at hval
      have hmul : S.f u * S.kappaM u + deriv S.g u = 2 * a * S.f u := by linarith
      rw [hmul]; ring
    have hφ_diff : DifferentiableOn ℝ φ S.I := fun u hu ↦
      (((S.differentiableAt_f hu).mul (S.differentiableAt_deriv_g hu)).sub
        (((S.differentiableAt_f hu).pow 2).const_mul a)).differentiableWithinAt
    obtain ⟨c, hc⟩ :=
      S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hφ_diff hdφ
    refine ⟨hk, a, c, ha, fun u hu ↦ ?_⟩
    have hfg : S.f u * deriv S.g u = c + a * S.f u ^ 2 := by linarith [hc u hu]
    have hdg : deriv S.g u = (c + a * S.f u ^ 2) / S.f u :=
      (eq_div_iff (S.f_ne_zero hu)).mpr (by linarith)
    refine ⟨hfg, ?_⟩; rw [← hdg]; linarith [S.unitSpeed_meridian u hu]
  · rintro ⟨hk, a, c, ha, hcond⟩
    exact (secondKind_pmc_case1_props S ha hk fun u hu ↦ (hcond u hu).1).1

/-! ### 4. Corollary 8.3 -/

/-- **Corollary 8.3 (first kind)**: Every non-minimal `FirstKindMeridianSurface` with parallel
mean curvature vector field is a CMC surface (`‖H‖ = a₀ ≠ 0`) lying in an affine hyperplane of
`R^4_1`. -/
theorem firstKind_pmc_isCMC_and_liesInHyperplane (S : FirstKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0)
    (hpmc : S.HasParallelMeanCurv) :
    (∃ a₀ : ℝ, a₀ ≠ 0 ∧ S.HasConstMeanCurvNorm a₀) ∧ S.LiesInHyperplane := by
  rcases (firstKind_hasParallelMeanCurv_iff S hnz).mp hpmc with
    ⟨hk, a, c, ha, hfg, _⟩ | ⟨k₀, a, b, sg, hk0, hsg, hk, hfg⟩
  · exact (firstKind_pmc_case1_props S ha hk hfg).2
  · have h := firstKind_pmc_case2_props S hk0 hsg hk hfg
    exact ⟨⟨_, h.2.2.2.1, h.2.2.1⟩, h.2.2.2.2⟩

/-- **Corollary 8.3 (second kind)**: Every non-minimal `SecondKindMeridianSurface` with parallel
mean curvature vector field is a non-flat CMC surface (`‖H‖ = a₀ ≠ 0`) lying in an affine
hyperplane of `R^4_1`. -/
theorem secondKind_pmc_isCMC_and_liesInHyperplane (S : SecondKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0)
    (hpmc : S.HasParallelMeanCurv) :
    (∃ a₀ : ℝ, a₀ ≠ 0 ∧ S.HasConstMeanCurvNorm a₀) ∧ S.LiesInHyperplane ∧ ¬ S.IsFlat := by
  obtain ⟨hk, a, c, ha, hcond⟩ := (secondKind_hasParallelMeanCurv_iff S hnz).mp hpmc
  have h := secondKind_pmc_case1_props S ha hk fun u hu ↦ (hcond u hu).1
  exact ⟨⟨|a|, h.2.2.2.1, h.2.2.1⟩, h.2.2.2.2, h.2.1⟩

/-! ### 5. Counterexamples and Non-Vacuity Witnesses -/

/-- Counterexample refuting Theorem 8.1(i)'s "non-flat" claim: `firstKindCylinderWitness 1 0`
(`f ≡ 1`, `g(u) = u`, `κ ≡ 0`) has `H ≠ 0`, `DH = 0`, `κ ≡ 0`, and satisfies Case (i) with
`a = -1/2 ≠ 0`, `c = 1/2`, yet is flat (`K ≡ 0`). -/
theorem firstKind_pmc_case1_flat_counterexample :
    let S := firstKindCylinderWitness 1 0 one_pos
    S.IsFlat ∧ S.HasParallelMeanCurv ∧
      (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ S.J, S.kappa v = 0) ∧ ((-1 / 2 : ℝ) ≠ 0) ∧
      (∀ u ∈ S.I, S.f u * deriv S.g u = (1 / 2 : ℝ) - (-1 / 2 : ℝ) * S.f u ^ 2 ∧
        deriv S.f u ^ 2 = 1 - (((1 / 2 : ℝ) - (-1 / 2 : ℝ) * S.f u ^ 2) / S.f u) ^ 2) := by
  intro S
  have hp := firstKindCylinderWitness_props (r := 1) (c := 0) one_pos
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v _ ↦ firstKindCylinderWitness_kappa 1 0 one_pos v,
    by norm_num, fun u _ ↦ ?_⟩
  rw [firstKindCylinderWitness_f, firstKindCylinderWitness_deriv_f,
    firstKindCylinderWitness_deriv_g]; norm_num

/-- Non-flat Case (i) witness for Theorem 8.1: `firstKindCircleWitness` (`f = sin`, `g = cos`,
`κ ≡ 0` on `(0, π/2)`) satisfies `¬ IsFlat`, `DH = 0`, `H ≠ 0`, `LiesInHyperplane`,
`HasConstMeanCurvNorm 1`, and Case (i) with `a = 1`, `c = 0`. -/
theorem firstKind_pmc_case1_nonflat_witness :
    let S := firstKindCircleWitness
    ¬ S.IsFlat ∧ S.HasParallelMeanCurv ∧ S.HasConstMeanCurvNorm 1 ∧ S.LiesInHyperplane ∧
      (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ S.J, S.kappa v = 0) ∧
      ∀ u ∈ S.I, S.f u * deriv S.g u = (0 : ℝ) - (1 : ℝ) * S.f u ^ 2 ∧
        deriv S.f u ^ 2 = 1 - (((0 : ℝ) - (1 : ℝ) * S.f u ^ 2) / S.f u) ^ 2 := by
  intro S; have hp := firstKindCircleWitness_props
  have hnotFlat : ¬ S.IsFlat := fun hflat ↦ by
    have hu : Real.pi / 4 ∈ S.I := by
      rw [firstKindCircleWitness_I, mem_Ioo]; constructor <;> linarith [Real.pi_pos]
    have hv : (0 : ℝ) ∈ S.J := by rw [firstKindCircleWitness_J]; exact mem_univ 0
    linarith [(FirstKindMeridianSurface.hasConstGaussCurv_iff _ _).mp hp.1 _ hu _ hv,
      (FirstKindMeridianSurface.isFlat_iff _).mp hflat _ hu _ hv]
  refine ⟨hnotFlat, hp.2.2.1, hp.2.1, S.liesInHyperplane_of_kappa_eq_zero hp.2.2.2.2,
    hp.2.2.2.1, hp.2.2.2.2, fun u hu ↦ ?_⟩
  rw [firstKindCircleWitness_I, mem_Ioo] at hu
  have hsin_ne : Real.sin u ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
  rw [show deriv S.f u = Real.cos u by rw [firstKindCircleWitness_f, (Real.hasDerivAt_sin u).deriv],
    show deriv S.g u = -Real.sin u by rw [firstKindCircleWitness_g, (Real.hasDerivAt_cos u).deriv],
    firstKindCircleWitness_f]
  have hsq : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linear_combination Real.sin_sq_add_cos_sq u
  refine ⟨by ring, by rw [hsq]; field_simp; ring⟩

/-- Case (ii) witness for Theorem 8.1: `firstKindCylinderWitness 1 1` (`f ≡ 1`, `g(u) = u`,
`κ ≡ 1`) satisfies `IsFlat`, `HasParallelMeanCurv`, `HasConstMeanCurvNorm (√2 / 2)`,
`LiesInHyperplane`, and Case (ii) with `k₀ = 1`, `a = 1`, `b = S.g 0`, `sg = 1`. -/
theorem firstKind_pmc_case2_witness :
    let S := firstKindCylinderWitness 1 1 one_pos
    S.IsFlat ∧ S.HasParallelMeanCurv ∧ S.HasConstMeanCurvNorm (Real.sqrt 2 / 2) ∧
      S.LiesInHyperplane ∧ (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ S.J, S.kappa v = 1) ∧
      ∀ u ∈ S.I, S.f u = 1 ∧ S.g u = 1 * u + S.g 0 := by
  intro S; have hp := firstKindCylinderWitness_props (r := 1) (c := 1) one_pos
  have hcmc : S.HasConstMeanCurvNorm (Real.sqrt 2 / 2) := by
    have h := hp.2.2.2; rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at h ⊢
    intro u hu v hv; have := h u hu v hv; norm_num at this; exact this
  have hg_const : ∀ u : ℝ, S.g u - 1 * u = S.g 0 := fun u ↦ by
    let ψ : ℝ → ℝ := fun t ↦ S.g t - 1 * t
    have hd : ∀ s ∈ S.I, deriv ψ s = 0 := fun s hs ↦ by
      have hds := (S.differentiableAt_g hs).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul 1)
      rw [show deriv ψ s = _ from hds.deriv, firstKindCylinderWitness_deriv_g]; ring
    have hψ : DifferentiableOn ℝ ψ S.I := fun s hs ↦
      ((S.differentiableAt_g hs).sub ((differentiableAt_id).const_mul 1)).differentiableWithinAt
    have h0_eq := S.isOpen_I.is_const_of_deriv_eq_zero S.convex_I.isPreconnected hψ hd
      (firstKindCylinderWitness_I 1 1 one_pos ▸ mem_univ u)
      (firstKindCylinderWitness_I 1 1 one_pos ▸ mem_univ 0)
    dsimp only [ψ] at h0_eq; linarith
  refine ⟨hp.1, hp.2.1, hcmc, (firstKind_pmc_isCMC_and_liesInHyperplane S hp.2.2.1 hp.2.1).2,
    hp.2.2.1, fun v _ ↦ firstKindCylinderWitness_kappa 1 1 one_pos v,
    fun u _ ↦ ⟨firstKindCylinderWitness_f 1 1 one_pos u, by linarith [hg_const u]⟩⟩

/-- Non-vacuity witness for Theorem 8.2: `secondKindSinhCoshWitness` (`f = sinh`, `g = cosh`,
`κ ≡ 0` on `(0, ∞)`) satisfies `¬ IsFlat`, `HasParallelMeanCurv`, `HasConstMeanCurvNorm 1`,
`LiesInHyperplane`, and Case (i) with `a = 1`, `c = 0`. -/
theorem secondKind_pmc_witness :
    let S := secondKindSinhCoshWitness
    ¬ S.IsFlat ∧ S.HasParallelMeanCurv ∧ S.HasConstMeanCurvNorm 1 ∧ S.LiesInHyperplane ∧
      (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      (∀ v ∈ S.J, S.kappa v = 0) ∧
      ∀ u ∈ S.I, S.f u * deriv S.g u = (0 : ℝ) + (1 : ℝ) * S.f u ^ 2 ∧
        deriv S.f u ^ 2 = 1 + (((0 : ℝ) + (1 : ℝ) * S.f u ^ 2) / S.f u) ^ 2 := by
  intro S; have hp := secondKindSinhCoshWitness_props
  have hnotFlat : ¬ S.IsFlat := fun hflat ↦ by
    have hu : (1 : ℝ) ∈ S.I := by rw [secondKindSinhCoshWitness_I]; exact mem_Ioi.mpr one_pos
    have hv : (0 : ℝ) ∈ S.J := by rw [secondKindSinhCoshWitness_J]; exact mem_univ 0
    linarith [(SecondKindMeridianSurface.hasConstGaussCurv_iff _ _).mp hp.1 _ hu _ hv,
      (SecondKindMeridianSurface.isFlat_iff _).mp hflat _ hu _ hv]
  refine ⟨hnotFlat, hp.2.2.1, hp.2.1, S.liesInHyperplane_of_kappa_eq_zero hp.2.2.2.2,
    hp.2.2.2.1, hp.2.2.2.2, fun u hu ↦ ?_⟩
  rw [secondKindSinhCoshWitness_I, mem_Ioi] at hu
  have hsh_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  rw [show deriv S.f u = Real.cosh u by
      rw [secondKindSinhCoshWitness_f, (Real.hasDerivAt_sinh u).deriv],
    show deriv S.g u = Real.sinh u by
      rw [secondKindSinhCoshWitness_g, (Real.hasDerivAt_cosh u).deriv],
    secondKindSinhCoshWitness_f]
  have hsq : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq u
  refine ⟨by ring, by rw [hsq]; field_simp; ring⟩

/-- Counterexample refuting the printed `+` sign in `N̄₁ ∝ N₁ ± κ N₂` (TeX line 887, proof of
Theorem 8.1(ii)) for `g(u) = +u + b`: on `firstKindCylinderWitness 1 1`, `∇̃_Y (N₁ + κ N₂) ≠ 0`,
whereas `∇̃_Y (N₁ - κ N₂) = 0`. -/
theorem firstKind_pmc_case2_nbar_sign_counterexample :
    let S := firstKindCylinderWitness 1 1 one_pos
    S.covDerivY (fun u v ↦ S.frameN1 u v + (1 : ℝ) • S.frameN2 u v) 0 0 ≠ 0 ∧
      S.covDerivY (fun u v ↦ S.frameN1 u v - (1 : ℝ) • S.frameN2 u v) 0 0 = 0 := by
  intro S
  have h0I : (0 : ℝ) ∈ S.I := by rw [firstKindCylinderWitness_I]; exact mem_univ 0
  have h0J : (0 : ℝ) ∈ S.J := by rw [firstKindCylinderWitness_J]; exact mem_univ 0
  have hdN1 : HasDerivAt (fun t ↦ S.frameN1 0 t) (S.frameY 0 0) 0 := by
    have hfun : (fun t ↦ S.frameN1 0 t) = fun t ↦ embedE31 (S.sphereNormal t) := by
      ext t; rw [FirstKindMeridianSurface.frameN1_def]
    rw [hfun, S.frameY_eq h0I h0J]
    have hd := hasDerivAt_embedE31 (S.differentiableAt_sphereNormal h0J).hasDerivAt
    rw [S.deriv_sphereNormal_eq h0J, firstKindCylinderWitness_kappa, one_smul] at hd
    exact hd
  have hdN2 : HasDerivAt (fun t ↦ S.frameN2 0 t) (S.frameY 0 0) 0 := by
    have hfun : (fun t ↦ S.frameN2 0 t) =
        fun t ↦ deriv S.g 0 • embedE31 (S.l t) - deriv S.f 0 • stdE1 := by
      ext t; rw [FirstKindMeridianSurface.frameN2_def]
    rw [hfun, S.frameY_eq h0I h0J]
    have hd := ((hasDerivAt_const 0 (deriv S.g 0)).fun_smul
      (hasDerivAt_embedE31 (S.differentiableAt_l h0J).hasDerivAt)).fun_sub
      (hasDerivAt_const 0 (deriv S.f 0 • stdE1))
    exact hd.congr_deriv (by
      rw [firstKindCylinderWitness_deriv_g]; simp [FirstKindMeridianSurface.sphereTangent_def])
  constructor
  · intro h0
    rw [FirstKindMeridianSurface.covDerivY_def, partialV_def, firstKindCylinderWitness_f,
      inv_one, one_smul] at h0
    simp only [one_smul] at h0
    rw [(hdN1.fun_add hdN2).deriv] at h0
    have hdot := congrArg (fun w ↦ r41Inner w (S.frameY 0 0)) h0
    rw [r41Inner_add_left, r41Inner_zero_left, (S.r41Inner_frame h0I h0J).2.2.2.2.1] at hdot
    norm_num at hdot
  · rw [FirstKindMeridianSurface.covDerivY_def, partialV_def, firstKindCylinderWitness_f,
      inv_one, one_smul]
    simp only [one_smul]
    rw [(hdN1.fun_sub hdN2).deriv, sub_self]

end Papers.arxiv_2605_29037
