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

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constant Mean Curvature Timelike Meridian Surfaces (Section 7)

Classifies timelike meridian surfaces of hyperbolic type in `R^4_1` with constant mean curvature
norm `‖H‖ = a > 0`, giving algebraic and integral-primitive characterizations for both
`FirstKindMeridianSurface` and `SecondKindMeridianSurface`, counterexamples when `κ = 0` or `f`
is constant, and non-vacuity witnesses.

## Source correspondence

- `Timelike_hyperbolic_meridian_surfaces_ArXiv.tex`: Section 7
  (`\ref{Th:meridSurfConstH}`, `\ref{Th:meridSurfConstH2}`).

## Formalization Notes

- `\ref{Th:meridSurfConstH}` and `\ref{Th:meridSurfConstH2}` exclude `b = 0` (`κ = 0`), whereas
  `firstKindCircleWitness` and `secondKindSinhCoshWitness` have `‖H‖ = 1 > 0` and `κ ≡ 0`.
- The converse of `\ref{Th:meridSurfConstH}` fails for constant `f` (`f' = 0`), as shown by
  `firstKindCylinderWitness 2 1` (`‖H‖ = √2 / 4 ≠ 1`).
- In `\ref{Th:meridSurfConstH}` and `\ref{Th:meridSurfConstH2}`, the ODEs require `b² < 4 a² f²`
  (automatically forced when `f' ≠ 0` by Fermat's theorem) and `a > 0` rather than `a ≠ 0`.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Calculus Foundations for `cmcPrimitive` and Extremal Bounds -/

section CalculusFoundations

/-- Positivity of `2 a t + √(4 a² t² - b²)` inside the logarithm of `cmcPrimitive a b t` for
`0 < a` and `0 < t`. -/
theorem two_mul_add_sqrt_pos {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < 2 * a * t + Real.sqrt (4 * a ^ 2 * t ^ 2 - b ^ 2) := by
  have h1 : 0 < 2 * a * t := by positivity
  have h2 : 0 ≤ Real.sqrt (4 * a ^ 2 * t ^ 2 - b ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Specialization of `cmcPrimitive a b t` at `b = 0`. -/
theorem cmcPrimitive_zero_right (a t : ℝ) :
    cmcPrimitive a 0 t = (t / 2) * Real.sqrt (4 * a ^ 2 * t ^ 2) := by
  simp [cmcPrimitive_def]

/-- Closed form `cmcPrimitive a 0 t = a t²` when `0 ≤ a` and `0 ≤ t`. -/
theorem cmcPrimitive_zero_right_of_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    cmcPrimitive a 0 t = a * t ^ 2 := by
  rw [cmcPrimitive_zero_right,
    show 4 * a ^ 2 * t ^ 2 = (2 * a * t) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- Derivative `(cmcPrimitive a b)'(t) = √(4 a² t² - b²)` for `0 < a`, `0 < t`, and
`b² < 4 a² t²`. -/
theorem hasDerivAt_cmcPrimitive {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hb : b ^ 2 < 4 * a ^ 2 * t ^ 2) :
    HasDerivAt (cmcPrimitive a b) (Real.sqrt (4 * a ^ 2 * t ^ 2 - b ^ 2)) t := by
  have hfun : cmcPrimitive a b = fun s ↦
      (s / 2) * Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2) -
        (b ^ 2 / (4 * a)) * Real.log |2 * a * s + Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2)| := by
    ext s; exact cmcPrimitive_def a b s
  rw [hfun]
  have hrad_pos : 0 < 4 * a ^ 2 * t ^ 2 - b ^ 2 := sub_pos.mpr hb
  set R : ℝ := Real.sqrt (4 * a ^ 2 * t ^ 2 - b ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = 4 * a ^ 2 * t ^ 2 - b ^ 2 := Real.sq_sqrt hrad_pos.le
  have hpoly : HasDerivAt (fun s ↦ 4 * a ^ 2 * s ^ 2 - b ^ 2) (8 * a ^ 2 * t) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul (4 * a ^ 2)).sub_const (b ^ 2)
    exact h.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2))
      (4 * a ^ 2 * t / R) t := by
    have h := hpoly.sqrt hrad_pos.ne'
    refine h.congr_deriv ?_
    change (8 * a ^ 2 * t) / (2 * R) = 4 * a ^ 2 * t / R
    field_simp [hR_pos.ne']
    ring
  have hfirst : HasDerivAt (fun s ↦ (s / 2) * Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2))
      (R / 2 + 2 * a ^ 2 * t ^ 2 / R) t := by
    have h := ((hasDerivAt_id t).div_const 2).fun_mul hsqrt
    refine h.congr_deriv ?_
    change (1 / 2) * R + (t / 2) * (4 * a ^ 2 * t / R) = R / 2 + 2 * a ^ 2 * t ^ 2 / R
    field_simp [hR_pos.ne']
    ring
  have harg : HasDerivAt (fun s ↦ 2 * a * s + Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2))
      (2 * a + 4 * a ^ 2 * t / R) t := by
    have h := ((hasDerivAt_id t).const_mul (2 * a)).fun_add hsqrt
    exact h.congr_deriv (by ring)
  have hD_pos : 0 < 2 * a * t + R := two_mul_add_sqrt_pos ha ht
  have habs : HasDerivAt (fun s ↦ |2 * a * s + Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2)|)
      (2 * a + 4 * a ^ 2 * t / R) t := by
    have h := (hasDerivAt_abs_pos hD_pos).comp t harg
    exact h.congr_deriv (by ring)
  have hlog : HasDerivAt
      (fun s ↦ Real.log |2 * a * s + Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2)|)
      (2 * a / R) t := by
    have h_abs_ne : |2 * a * t + R| ≠ 0 := abs_ne_zero.mpr hD_pos.ne'
    have h := (Real.hasDerivAt_log h_abs_ne).comp t habs
    refine h.congr_deriv ?_
    rw [abs_of_pos hD_pos]
    field_simp [hD_pos.ne', hR_pos.ne']
    ring
  have hsecond : HasDerivAt
      (fun s ↦ (b ^ 2 / (4 * a)) *
        Real.log |2 * a * s + Real.sqrt (4 * a ^ 2 * s ^ 2 - b ^ 2)|)
      (b ^ 2 / (2 * R)) t := by
    have h := hlog.const_mul (b ^ 2 / (4 * a))
    refine h.congr_deriv ?_
    field_simp [ha.ne', hR_pos.ne']
    ring
  have hsub := hfirst.fun_sub hsecond
  refine hsub.congr_deriv ?_
  field_simp [hR_pos.ne']
  linear_combination -hR_sq

private lemma sq_lt_four_mul_sq_of_le {I : Set ℝ} (hIo : IsOpen I) {f : ℝ → ℝ}
    {u a b : ℝ} (hu : u ∈ I) (hf_diff : DifferentiableAt ℝ f u) (hf_pos : 0 < f u)
    (hf' : deriv f u ≠ 0) (ha : 0 < a) (hle : ∀ s ∈ I, b ^ 2 ≤ 4 * a ^ 2 * f s ^ 2) :
    b ^ 2 < 4 * a ^ 2 * f u ^ 2 := by
  by_contra hlt
  let ψ : ℝ → ℝ := fun s ↦ 4 * a ^ 2 * f s ^ 2 - b ^ 2
  have hmin : IsLocalMin ψ u :=
    Filter.eventually_of_mem (hIo.mem_nhds hu) fun s hs ↦ by
      change 4 * a ^ 2 * f u ^ 2 - b ^ 2 ≤ 4 * a ^ 2 * f s ^ 2 - b ^ 2
      linarith [hle s hs]
  have hd0 : deriv ψ u = 0 := hmin.deriv_eq_zero
  have hd_val : HasDerivAt ψ (8 * a ^ 2 * f u * deriv f u) u := by
    have h := ((hf_diff.hasDerivAt.fun_pow 2).const_mul (4 * a ^ 2)).sub_const (b ^ 2)
    exact h.congr_deriv (by ring)
  rw [hd_val.deriv] at hd0
  have hne : 8 * a ^ 2 * f u * deriv f u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha.ne')) hf_pos.ne') hf'
  exact hne hd0

private lemma exists_sign_eq_of_sq_eq {I₀ : Set ℝ} (hIc : Convex ℝ I₀) {P Q : ℝ → ℝ}
    (hP : ContinuousOn P I₀) (hQ : ContinuousOn Q I₀)
    (hsq : ∀ u ∈ I₀, P u ^ 2 = Q u ^ 2) (hQpos : ∀ u ∈ I₀, 0 < Q u) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u ∈ I₀, P u = s * Q u := by
  by_cases hne : I₀.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    let r : ℝ → ℝ := fun u ↦ P u / Q u
    have hr_cont : ContinuousOn r I₀ := hP.div hQ fun u hu ↦ (hQpos u hu).ne'
    have hr_sq : ∀ u ∈ I₀, r u ^ 2 = 1 := fun u hu ↦ by
      dsimp only [r]
      rw [div_pow, hsq u hu, div_self (pow_ne_zero 2 (hQpos u hu).ne')]
    have hr0 : r u₀ = 1 ∨ r u₀ = -1 := sq_eq_one_iff.mp (hr_sq u₀ hu₀)
    refine ⟨r u₀, hr0, fun u hu ↦ ?_⟩
    have hru : r u = r u₀ := by
      by_contra hne_u
      have hru_sq : r u = 1 ∨ r u = -1 := sq_eq_one_iff.mp (hr_sq u hu)
      have hzero_mem : (0 : ℝ) ∈ r '' I₀ := by
        rcases hr0 with h0 | h0 <;> rcases hru_sq with h1 | h1
        · exact absurd (h1.trans h0.symm) hne_u
        · exact hIc.isPreconnected.intermediate_value hu hu₀ hr_cont ⟨by linarith, by linarith⟩
        · exact hIc.isPreconnected.intermediate_value hu₀ hu hr_cont ⟨by linarith, by linarith⟩
        · exact absurd (h1.trans h0.symm) hne_u
      rcases hzero_mem with ⟨w, hw, hrw⟩
      have h1 := hr_sq w hw
      rw [hrw] at h1
      norm_num at h1
    have hq0 : Q u ≠ 0 := (hQpos u hu).ne'
    dsimp only [r] at hru
    exact (div_eq_iff hq0).mp hru
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, Or.inl rfl, fun _ hu ↦ absurd hu (Set.notMem_empty _)⟩

private lemma const_of_sq_eq_on_preconnected {J : Set ℝ} (hJc : Convex ℝ J) (hJn : J.Nonempty)
    {k : ℝ → ℝ} (hk_cont : ContinuousOn k J)
    (hsq : ∀ v₁ ∈ J, ∀ v₂ ∈ J, k v₁ ^ 2 = k v₂ ^ 2) :
    ∃ b : ℝ, ∀ v ∈ J, k v = b := by
  obtain ⟨v₀, hv₀⟩ := hJn
  refine ⟨k v₀, fun v hv ↦ ?_⟩
  by_cases hb0 : k v₀ = 0
  · have hkv : k v ^ 2 = 0 := by simpa [hb0] using hsq v hv v₀ hv₀
    exact (sq_eq_zero_iff.mp hkv).trans hb0.symm
  · obtain ⟨s, _hs, hkeq⟩ := exists_sign_eq_of_sq_eq hJc hk_cont
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ |k v₀|) J)
      (fun w hw ↦ by rw [sq_abs]; exact hsq w hw v₀ hv₀)
      (fun _ _ ↦ abs_pos.mpr hb0)
    rw [hkeq v hv, ← hkeq v₀ hv₀]

private lemma algebraic_cmc_iff_of_formula {I J : Set ℝ} {f kappa P : ℝ → ℝ}
    {norm : ℝ → ℝ → ℝ} (hI_ne : I.Nonempty) (hJc : Convex ℝ J) (hJn : J.Nonempty)
    (hf_pos : ∀ u ∈ I, 0 < f u) (hk_cont : ContinuousOn kappa J)
    (hnorm : ∀ u ∈ I, ∀ v ∈ J, norm u v = Real.sqrt (kappa v ^ 2 + P u ^ 2) / (2 * f u))
    {a : ℝ} (ha : 0 < a) :
    (∀ u ∈ I, ∀ v ∈ J, norm u v = a) ↔
      ∃ b : ℝ, (∀ v ∈ J, kappa v = b) ∧ ∀ u ∈ I, P u ^ 2 = 4 * a ^ 2 * f u ^ 2 - b ^ 2 := by
  constructor
  · intro hH
    have hsq : ∀ u ∈ I, ∀ v ∈ J, kappa v ^ 2 + P u ^ 2 = 4 * a ^ 2 * f u ^ 2 := by
      intro u hu v hv
      have heq := hH u hu v hv
      rw [hnorm u hu v hv] at heq
      have hfu : 0 < f u := hf_pos u hu
      have hrt : Real.sqrt (kappa v ^ 2 + P u ^ 2) = 2 * a * f u := by
        calc
          Real.sqrt (kappa v ^ 2 + P u ^ 2)
              = (Real.sqrt (kappa v ^ 2 + P u ^ 2) / (2 * f u)) * (2 * f u) := by
                field_simp [hfu.ne']
          _ = a * (2 * f u) := by rw [heq]
          _ = 2 * a * f u := by ring
      have hsq' := congrArg (fun x ↦ x ^ 2) hrt
      rw [Real.sq_sqrt (by positivity)] at hsq'
      linarith [hsq']
    obtain ⟨u₀, hu₀⟩ := hI_ne
    obtain ⟨b, hb⟩ := const_of_sq_eq_on_preconnected hJc hJn hk_cont
      fun v₁ hv₁ v₂ hv₂ ↦ by linarith [hsq u₀ hu₀ v₁ hv₁, hsq u₀ hu₀ v₂ hv₂]
    obtain ⟨v₀, hv₀⟩ := hJn
    refine ⟨b, hb, fun u hu ↦ ?_⟩
    have h0 := hsq u hu v₀ hv₀
    rw [hb v₀ hv₀] at h0
    linarith
  · rintro ⟨b, hk, hu_eq⟩ u hu v hv
    rw [hnorm u hu v hv, hk v hv, hu_eq u hu]
    have hfu : 0 < f u := hf_pos u hu
    rw [show b ^ 2 + (4 * a ^ 2 * f u ^ 2 - b ^ 2) = (2 * a * f u) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp [hfu.ne']

end CalculusFoundations

/-! ### 2. First Kind CMC Meridian Surfaces -/

section FirstKindCMC

/-- Any nonzero constant mean curvature norm `‖H‖ = a ≠ 0` on `FirstKindMeridianSurface`
satisfies `0 < a`. -/
theorem firstKind_pos_of_hasConstMeanCurvNorm_ne_zero (S : FirstKindMeridianSurface)
    {a : ℝ} (ha : a ≠ 0) (hH : S.HasConstMeanCurvNorm a) : 0 < a := by
  rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at hH
  obtain ⟨u₀, hu₀⟩ := S.nonempty_I
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hval := hH u₀ hu₀ v₀ hv₀
  rw [S.meanCurvNorm_eq hu₀ hv₀] at hval
  have hnn : 0 ≤ a := by
    rw [← hval]
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith [S.pos_f u₀ hu₀])
  exact lt_of_le_of_ne hnn ha.symm

/-- Global algebraic characterization of constant mean curvature norm `‖H‖ = a > 0` for
`FirstKindMeridianSurface` (allowing `κ ≡ b = 0` and constant `f`). -/
theorem firstKind_hasConstMeanCurvNorm_iff (S : FirstKindMeridianSurface) {a : ℝ}
    (ha : 0 < a) :
    S.HasConstMeanCurvNorm a ↔
      ∃ b : ℝ, (∀ v ∈ S.J, S.kappa v = b) ∧
        ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) ^ 2 = 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := by
  rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff]
  exact algebraic_cmc_iff_of_formula S.nonempty_I S.convex_J S.nonempty_J S.pos_f
    S.continuousOn_kappa (fun _ hu _ hv ↦ S.meanCurvNorm_eq hu hv) ha

/-- Forward integral-primitive representation for a CMC first kind meridian surface on any
nonempty open convex subinterval `I₀ ⊆ S.I` where `b² < 4 a² f(u)²` and `f'(u) ≠ 0`. -/
theorem firstKind_cmc_primitive_forward (S : FirstKindMeridianSurface) {a b : ℝ}
    (ha : 0 < a) (hH : S.HasConstMeanCurvNorm a) (hk : ∀ v ∈ S.J, S.kappa v = b)
    {I₀ : Set ℝ} (hI₀_sub : I₀ ⊆ S.I) (hI₀_open : IsOpen I₀) (hI₀_conv : Convex ℝ I₀)
    (hI₀_ne : I₀.Nonempty)
    (hnondeg : ∀ u ∈ I₀, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 ∧ deriv S.f u ≠ 0) :
    ∃ c s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ∀ u ∈ I₀, S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u) ∧
        deriv S.f u =
          s₂ * Real.sqrt (1 - (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2) := by
  obtain ⟨b', hk', halg⟩ := (firstKind_hasConstMeanCurvNorm_iff S ha).mp hH
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hbb' : b = b' := by rw [← hk v₀ hv₀, hk' v₀ hv₀]
  subst hbb'
  let P : ℝ → ℝ := fun u ↦ S.f u * S.kappaM u + deriv S.g u
  let R : ℝ → ℝ := fun u ↦ Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2)
  have hP_cont : ContinuousOn P I₀ :=
    ((S.continuousOn_f.mono hI₀_sub).mul (S.continuousOn_kappaM.mono hI₀_sub)).add
      (S.continuousOn_deriv_g.mono hI₀_sub)
  have hR_cont : ContinuousOn R I₀ :=
    ((continuousOn_const.mul ((S.continuousOn_f.mono hI₀_sub).pow 2)).sub continuousOn_const).sqrt
  have hPR_sq : ∀ u ∈ I₀, P u ^ 2 = R u ^ 2 := fun u hu ↦ by
    have hrad : 0 ≤ 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := sub_nonneg.mpr (hnondeg u hu).1.le
    dsimp only [P, R]
    rw [halg u (hI₀_sub hu), Real.sq_sqrt hrad]
  have hR_pos : ∀ u ∈ I₀, 0 < R u := fun u hu ↦ Real.sqrt_pos.mpr (sub_pos.mpr (hnondeg u hu).1)
  obtain ⟨s₁, hs₁, hP_eq⟩ := exists_sign_eq_of_sq_eq hI₀_conv hP_cont hR_cont hPR_sq hR_pos
  let φ : ℝ → ℝ := fun u ↦ S.f u * deriv S.g u - s₁ * cmcPrimitive a b (S.f u)
  have hφ_deriv : ∀ u ∈ I₀, HasDerivAt φ 0 u := fun u hu ↦ by
    have huS := hI₀_sub hu
    have h1 := S.hasDerivAt_f_mul_deriv_g huS
    have h2 := ((hasDerivAt_cmcPrimitive ha (S.pos_f u huS) (hnondeg u hu).1).comp u
      (S.differentiableAt_f huS).hasDerivAt).const_mul s₁
    have hsub := h1.fun_sub h2
    refine hsub.congr_deriv ?_
    change deriv S.f u * P u - s₁ * (R u * deriv S.f u) = 0
    rw [hP_eq u hu]
    ring
  have hφ_diff : DifferentiableOn ℝ φ I₀ :=
    fun u hu ↦ (hφ_deriv u hu).differentiableAt.differentiableWithinAt
  have hφ_d0 : I₀.EqOn (deriv φ) 0 := fun u hu ↦ (hφ_deriv u hu).deriv
  obtain ⟨u₀, hu₀⟩ := hI₀_ne
  let c : ℝ := φ u₀
  have hfg_eq : ∀ u ∈ I₀, S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u) := by
    intro u hu
    have hc : φ u = c :=
      hI₀_open.is_const_of_deriv_eq_zero hI₀_conv.isPreconnected hφ_diff hφ_d0 hu hu₀
    dsimp only [φ] at hc
    linarith
  let Q : ℝ → ℝ := fun u ↦ Real.sqrt (1 - (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2)
  have hQ_abs : ∀ u ∈ I₀, Q u = |deriv S.f u| := fun u hu ↦ by
    have huS := hI₀_sub hu
    have hfu : S.f u ≠ 0 := S.f_ne_zero huS
    have hdg : deriv S.g u ^ 2 = (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2 := by
      rw [← hfg_eq u hu]
      field_simp [hfu]
    have hsp := S.unitSpeed_meridian u huS
    dsimp only [Q]
    rw [← hdg, show 1 - deriv S.g u ^ 2 = deriv S.f u ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hQ_cont : ContinuousOn Q I₀ :=
    ((S.continuousOn_deriv_f.mono hI₀_sub).abs).congr fun u hu ↦ hQ_abs u hu
  have hQ_sq : ∀ u ∈ I₀, deriv S.f u ^ 2 = Q u ^ 2 := fun u hu ↦ by
    rw [hQ_abs u hu, sq_abs]
  have hQ_pos : ∀ u ∈ I₀, 0 < Q u := fun u hu ↦ by
    rw [hQ_abs u hu]
    exact abs_pos.mpr (hnondeg u hu).2
  obtain ⟨s₂, hs₂, hf'_eq⟩ := exists_sign_eq_of_sq_eq hI₀_conv
    (S.continuousOn_deriv_f.mono hI₀_sub) hQ_cont hQ_sq hQ_pos
  exact ⟨c, s₁, s₂, hs₁, hs₂, fun u hu ↦ ⟨hfg_eq u hu, hf'_eq u hu⟩⟩

/-- Converse integral-primitive implication for a first kind meridian surface when `κ ≡ b`,
`b² < 4 a² f(u)²`, and `f'(u) ≠ 0` everywhere on `S.I`. -/
theorem firstKind_cmc_primitive_converse (S : FirstKindMeridianSurface) {a b c s₁ : ℝ}
    (ha : 0 < a) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hk : ∀ v ∈ S.J, S.kappa v = b)
    (hnondeg : ∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 ∧ deriv S.f u ≠ 0)
    (hprim : ∀ u ∈ S.I, S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u)) :
    S.HasConstMeanCurvNorm a := by
  refine (firstKind_hasConstMeanCurvNorm_iff S ha).mpr ⟨b, hk, fun u hu ↦ ?_⟩
  have hev : (fun s ↦ S.f s * deriv S.g s) =ᶠ[nhds u]
      fun s ↦ c + s₁ * cmcPrimitive a b (S.f s) :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ hprim s hs
  have h1 := S.hasDerivAt_f_mul_deriv_g hu
  have h2 := ((hasDerivAt_cmcPrimitive ha (S.pos_f u hu) (hnondeg u hu).1).comp u
    (S.differentiableAt_f hu).hasDerivAt).const_mul s₁
  have h2' := (h2.const_add c).congr_of_eventuallyEq hev
  have hderiv_eq := h1.unique h2'
  have hcancel : S.f u * S.kappaM u + deriv S.g u =
      s₁ * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2) :=
    mul_left_cancel₀ (hnondeg u hu).2 (by linear_combination hderiv_eq)
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hrad : 0 ≤ 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := sub_nonneg.mpr (hnondeg u hu).1.le
  calc
    (S.f u * S.kappaM u + deriv S.g u) ^ 2
        = (s₁ * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2)) ^ 2 := by rw [hcancel]
    _ = s₁ ^ 2 * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2) ^ 2 := by ring
    _ = 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := by rw [hs₁_sq, one_mul, Real.sq_sqrt hrad]

/-- Global CMC integral-primitive equivalence for `FirstKindMeridianSurface` under the
nondegeneracy hypothesis `f'(u) ≠ 0` on `S.I` (automatically forcing `b² < 4 a² f(u)²` via
Fermat's theorem). -/
theorem firstKind_hasConstMeanCurvNorm_on_nondegenerate_iff (S : FirstKindMeridianSurface)
    {a : ℝ} (ha : 0 < a) (hf' : ∀ u ∈ S.I, deriv S.f u ≠ 0) :
    S.HasConstMeanCurvNorm a ↔
      ∃ b c s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        (∀ v ∈ S.J, S.kappa v = b) ∧
        ∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 ∧
          S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u) ∧
          deriv S.f u =
            s₂ * Real.sqrt (1 - (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2) ∧
          deriv S.g u = (c + s₁ * cmcPrimitive a b (S.f u)) / S.f u := by
  constructor
  · intro hH
    obtain ⟨b, hk, halg⟩ := (firstKind_hasConstMeanCurvNorm_iff S ha).mp hH
    have hstrict : ∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 := fun u hu ↦
      sq_lt_four_mul_sq_of_le S.isOpen_I hu (S.differentiableAt_f hu) (S.pos_f u hu) (hf' u hu)
        ha fun s hs ↦ by linarith [halg s hs, sq_nonneg (S.f s * S.kappaM s + deriv S.g s)]
    obtain ⟨c, s₁, s₂, hs₁, hs₂, hprim⟩ := firstKind_cmc_primitive_forward S ha hH hk
      Subset.rfl S.isOpen_I S.convex_I S.nonempty_I fun u hu ↦ ⟨hstrict u hu, hf' u hu⟩
    refine ⟨b, c, s₁, s₂, hs₁, hs₂, hk, fun u hu ↦ ?_⟩
    obtain ⟨hfg, hfd⟩ := hprim u hu
    refine ⟨hstrict u hu, hfg, hfd, ?_⟩
    exact (eq_div_iff (S.f_ne_zero hu)).mpr (by linarith [hfg])
  · rintro ⟨b, c, s₁, _s₂, hs₁, _hs₂, hk, hcond⟩
    exact firstKind_cmc_primitive_converse S ha hs₁ hk
      (fun u hu ↦ ⟨(hcond u hu).1, hf' u hu⟩) (fun u hu ↦ (hcond u hu).2.1)

end FirstKindCMC

/-! ### 3. Second Kind CMC Meridian Surfaces -/

section SecondKindCMC

/-- Any nonzero constant mean curvature norm `‖H‖ = a ≠ 0` on `SecondKindMeridianSurface`
satisfies `0 < a`. -/
theorem secondKind_pos_of_hasConstMeanCurvNorm_ne_zero (S : SecondKindMeridianSurface)
    {a : ℝ} (ha : a ≠ 0) (hH : S.HasConstMeanCurvNorm a) : 0 < a := by
  rw [SecondKindMeridianSurface.hasConstMeanCurvNorm_iff] at hH
  obtain ⟨u₀, hu₀⟩ := S.nonempty_I
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hval := hH u₀ hu₀ v₀ hv₀
  rw [S.meanCurvNorm_eq hu₀ hv₀] at hval
  have hnn : 0 ≤ a := by
    rw [← hval]
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith [S.pos_f u₀ hu₀])
  exact lt_of_le_of_ne hnn ha.symm

/-- Global algebraic characterization of `‖H‖ = a > 0` for `SecondKindMeridianSurface`. -/
theorem secondKind_hasConstMeanCurvNorm_algebraic_iff (S : SecondKindMeridianSurface) {a : ℝ}
    (ha : 0 < a) :
    S.HasConstMeanCurvNorm a ↔
      ∃ b : ℝ, (∀ v ∈ S.J, S.kappa v = b) ∧
        ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) ^ 2 = 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := by
  rw [SecondKindMeridianSurface.hasConstMeanCurvNorm_iff]
  exact algebraic_cmc_iff_of_formula S.nonempty_I S.convex_J S.nonempty_J S.pos_f
    S.continuousOn_kappa (fun _ hu _ hv ↦ S.meanCurvNorm_eq hu hv) ha

/-- Global CMC integral-primitive equivalence for `SecondKindMeridianSurface`: since
`S.deriv_f_ne_zero` holds everywhere on `S.I`, Fermat's theorem automatically forces
`b² < 4 a² f(u)²` on `S.I`, yielding a global equivalence (allowing `κ ≡ b = 0`). -/
theorem secondKind_hasConstMeanCurvNorm_iff (S : SecondKindMeridianSurface) {a : ℝ}
    (ha : 0 < a) :
    S.HasConstMeanCurvNorm a ↔
      ∃ b c s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        (∀ v ∈ S.J, S.kappa v = b) ∧
        ∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 ∧
          S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u) ∧
          deriv S.f u =
            s₂ * Real.sqrt (1 + (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2) ∧
          deriv S.g u = (c + s₁ * cmcPrimitive a b (S.f u)) / S.f u := by
  constructor
  · intro hH
    obtain ⟨b, hk, halg⟩ := (secondKind_hasConstMeanCurvNorm_algebraic_iff S ha).mp hH
    have hstrict : ∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 := fun u hu ↦
      sq_lt_four_mul_sq_of_le S.isOpen_I hu (S.differentiableAt_f hu) (S.pos_f u hu)
        (S.deriv_f_ne_zero hu) ha fun s hs ↦ by
          linarith [halg s hs, sq_nonneg (S.f s * S.kappaM s + deriv S.g s)]
    let P : ℝ → ℝ := fun u ↦ S.f u * S.kappaM u + deriv S.g u
    let R : ℝ → ℝ := fun u ↦ Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2)
    have hP_cont : ContinuousOn P S.I :=
      (S.continuousOn_f.mul S.continuousOn_kappaM).add S.continuousOn_deriv_g
    have hR_cont : ContinuousOn R S.I :=
      ((continuousOn_const.mul (S.continuousOn_f.pow 2)).sub continuousOn_const).sqrt
    have hPR_sq : ∀ u ∈ S.I, P u ^ 2 = R u ^ 2 := fun u hu ↦ by
      have hrad : 0 ≤ 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := sub_nonneg.mpr (hstrict u hu).le
      dsimp only [P, R]
      rw [halg u hu, Real.sq_sqrt hrad]
    have hR_pos : ∀ u ∈ S.I, 0 < R u := fun u hu ↦
      Real.sqrt_pos.mpr (sub_pos.mpr (hstrict u hu))
    obtain ⟨s₁, hs₁, hP_eq⟩ := exists_sign_eq_of_sq_eq S.convex_I hP_cont hR_cont hPR_sq hR_pos
    let φ : ℝ → ℝ := fun u ↦ S.f u * deriv S.g u - s₁ * cmcPrimitive a b (S.f u)
    have hφ_deriv : ∀ u ∈ S.I, HasDerivAt φ 0 u := fun u hu ↦ by
      have h1 := S.hasDerivAt_f_mul_deriv_g hu
      have h2 := ((hasDerivAt_cmcPrimitive ha (S.pos_f u hu) (hstrict u hu)).comp u
        (S.differentiableAt_f hu).hasDerivAt).const_mul s₁
      refine (h1.fun_sub h2).congr_deriv ?_
      change deriv S.f u * P u - s₁ * (R u * deriv S.f u) = 0
      rw [hP_eq u hu]
      ring
    have hφ_diff : DifferentiableOn ℝ φ S.I :=
      fun u hu ↦ (hφ_deriv u hu).differentiableAt.differentiableWithinAt
    have hφ_d0 : S.I.EqOn (deriv φ) 0 := fun u hu ↦ (hφ_deriv u hu).deriv
    obtain ⟨c, hc⟩ :=
      S.isOpen_I.exists_is_const_of_deriv_eq_zero S.convex_I.isPreconnected hφ_diff hφ_d0
    have hfg_eq : ∀ u ∈ S.I, S.f u * deriv S.g u = c + s₁ * cmcPrimitive a b (S.f u) := by
      intro u hu
      have hcu := hc u hu
      dsimp only [φ] at hcu
      linarith
    let Q : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2)
    have hQ_abs : ∀ u ∈ S.I, Q u = |deriv S.f u| := fun u hu ↦ by
      have hfu : S.f u ≠ 0 := S.f_ne_zero hu
      have hdg : deriv S.g u ^ 2 = (c + s₁ * cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2 := by
        rw [← hfg_eq u hu]
        field_simp [hfu]
      have hsp := S.unitSpeed_meridian u hu
      dsimp only [Q]
      rw [← hdg, show 1 + deriv S.g u ^ 2 = deriv S.f u ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hQ_cont : ContinuousOn Q S.I := S.continuousOn_deriv_f.abs.congr fun u hu ↦ hQ_abs u hu
    have hQ_sq : ∀ u ∈ S.I, deriv S.f u ^ 2 = Q u ^ 2 := fun u hu ↦ by
      rw [hQ_abs u hu, sq_abs]
    have hQ_pos : ∀ u ∈ S.I, 0 < Q u := fun u hu ↦ by
      rw [hQ_abs u hu]
      exact abs_pos.mpr (S.deriv_f_ne_zero hu)
    obtain ⟨s₂, hs₂, hf'_eq⟩ :=
      exists_sign_eq_of_sq_eq S.convex_I S.continuousOn_deriv_f hQ_cont hQ_sq hQ_pos
    refine ⟨b, c, s₁, s₂, hs₁, hs₂, hk, fun u hu ↦ ?_⟩
    exact ⟨hstrict u hu, hfg_eq u hu, hf'_eq u hu,
      (eq_div_iff (S.f_ne_zero hu)).mpr (by linarith [hfg_eq u hu])⟩
  · rintro ⟨b, c, s₁, _s₂, hs₁, _hs₂, hk, hcond⟩
    refine (secondKind_hasConstMeanCurvNorm_algebraic_iff S ha).mpr ⟨b, hk, fun u hu ↦ ?_⟩
    have hev : (fun s ↦ S.f s * deriv S.g s) =ᶠ[nhds u]
        fun s ↦ c + s₁ * cmcPrimitive a b (S.f s) :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ (hcond s hs).2.1
    have h1 := S.hasDerivAt_f_mul_deriv_g hu
    have h2 := ((hasDerivAt_cmcPrimitive ha (S.pos_f u hu) (hcond u hu).1).comp u
      (S.differentiableAt_f hu).hasDerivAt).const_mul s₁
    have hderiv_eq := h1.unique ((h2.const_add c).congr_of_eventuallyEq hev)
    have hcancel : S.f u * S.kappaM u + deriv S.g u =
        s₁ * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2) :=
      mul_left_cancel₀ (S.deriv_f_ne_zero hu) (by linear_combination hderiv_eq)
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hrad : 0 ≤ 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := sub_nonneg.mpr (hcond u hu).1.le
    calc
      (S.f u * S.kappaM u + deriv S.g u) ^ 2
          = (s₁ * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2)) ^ 2 := by rw [hcancel]
      _ = s₁ ^ 2 * Real.sqrt (4 * a ^ 2 * S.f u ^ 2 - b ^ 2) ^ 2 := by ring
      _ = 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := by rw [hs₁_sq, one_mul, Real.sq_sqrt hrad]

end SecondKindCMC

/-! ### 4. Counterexamples and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample showing `κ ≡ 0` occurs in a non-minimal CMC first kind surface:
`firstKindCircleWitness` (`f = sin`, `g = cos`, `κ ≡ 0` on `(0, π/2)`) satisfies `‖H‖ = 1 > 0`,
`f' ≠ 0`, and the integral-primitive equations with `b = 0`, `c = 0`, `s₁ = -1`, `s₂ = 1`, while
`∀ v ∈ J, κ v = 0`. -/
theorem firstKind_cmc_kappa_zero_counterexample :
    ∃ S : FirstKindMeridianSurface,
      S.HasConstMeanCurvNorm 1 ∧ (0 : ℝ) < 1 ∧
        (∀ v ∈ S.J, S.kappa v = 0) ∧
        (∀ u ∈ S.I, deriv S.f u ≠ 0) ∧
        ∀ u ∈ S.I,
          (0 : ℝ) ^ 2 < 4 * 1 ^ 2 * S.f u ^ 2 ∧
          S.f u * deriv S.g u = 0 + (-1 : ℝ) * cmcPrimitive 1 0 (S.f u) ∧
          deriv S.f u =
            (1 : ℝ) * Real.sqrt (1 - (0 + (-1 : ℝ) * cmcPrimitive 1 0 (S.f u)) ^ 2 / S.f u ^ 2) ∧
          deriv S.g u = (0 + (-1 : ℝ) * cmcPrimitive 1 0 (S.f u)) / S.f u := by
  let S := firstKindCircleWitness
  have hprops := firstKindCircleWitness_props
  refine ⟨S, hprops.2.1, one_pos, hprops.2.2.2.2, ?_, ?_⟩
  · intro u hu
    rw [firstKindCircleWitness_f, (Real.hasDerivAt_sin u).deriv]
    rw [firstKindCircleWitness_I, mem_Ioo] at hu
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu.2⟩).ne'
  · intro u hu
    rw [firstKindCircleWitness_I, mem_Ioo] at hu
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu.2⟩
    have hprim : cmcPrimitive 1 0 (S.f u) = Real.sin u ^ 2 := by
      rw [firstKindCircleWitness_f, cmcPrimitive_zero_right_of_nonneg zero_le_one hsin_pos.le,
        one_mul]
    have hdg : deriv S.g u = -Real.sin u := by
      rw [firstKindCircleWitness_g, (Real.hasDerivAt_cos u).deriv]
    have hdf : deriv S.f u = Real.cos u := by
      rw [firstKindCircleWitness_f, (Real.hasDerivAt_sin u).deriv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [firstKindCircleWitness_f]
      norm_num
      exact pow_pos hsin_pos 2
    · rw [hprim, firstKindCircleWitness_f, hdg]
      ring
    · rw [hdf, hprim, firstKindCircleWitness_f]
      have hdiv : (0 + -1 * Real.sin u ^ 2) ^ 2 / Real.sin u ^ 2 = Real.sin u ^ 2 := by
        field_simp [hsin_pos.ne']; ring
      have hsq : 1 - (0 + -1 * Real.sin u ^ 2) ^ 2 / Real.sin u ^ 2 = Real.cos u ^ 2 := by
        rw [hdiv]
        linear_combination -Real.sin_sq_add_cos_sq u
      rw [hsq, Real.sqrt_sq hcos_pos.le, one_mul]
    · rw [hprim, firstKindCircleWitness_f, hdg]
      field_simp [hsin_pos.ne']
      ring

/-- Counterexample showing `κ ≡ 0` occurs in a non-minimal CMC second kind surface:
`secondKindSinhCoshWitness` (`f = sinh`, `g = cosh`, `κ ≡ 0` on `(0, ∞)`) satisfies `‖H‖ = 1 > 0`
and the integral-primitive equations with `b = 0`, `c = 0`, `s₁ = 1`, `s₂ = 1`, while
`∀ v ∈ J, κ v = 0`. -/
theorem secondKind_cmc_kappa_zero_counterexample :
    ∃ S : SecondKindMeridianSurface,
      S.HasConstMeanCurvNorm 1 ∧ (0 : ℝ) < 1 ∧
        (∀ v ∈ S.J, S.kappa v = 0) ∧
        ∀ u ∈ S.I,
          (0 : ℝ) ^ 2 < 4 * 1 ^ 2 * S.f u ^ 2 ∧
          S.f u * deriv S.g u = 0 + (1 : ℝ) * cmcPrimitive 1 0 (S.f u) ∧
          deriv S.f u =
            (1 : ℝ) * Real.sqrt (1 + (0 + (1 : ℝ) * cmcPrimitive 1 0 (S.f u)) ^ 2 / S.f u ^ 2) ∧
          deriv S.g u = (0 + (1 : ℝ) * cmcPrimitive 1 0 (S.f u)) / S.f u := by
  let S := secondKindSinhCoshWitness
  have hprops := secondKindSinhCoshWitness_props
  refine ⟨S, hprops.2.1, one_pos, hprops.2.2.2.2, ?_⟩
  intro u hu
  rw [secondKindSinhCoshWitness_I, mem_Ioi] at hu
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hprim : cmcPrimitive 1 0 (S.f u) = Real.sinh u ^ 2 := by
    rw [secondKindSinhCoshWitness_f, cmcPrimitive_zero_right_of_nonneg zero_le_one hsinh_pos.le,
      one_mul]
  have hdg : deriv S.g u = Real.sinh u := by
    rw [secondKindSinhCoshWitness_g, (Real.hasDerivAt_cosh u).deriv]
  have hdf : deriv S.f u = Real.cosh u := by
    rw [secondKindSinhCoshWitness_f, (Real.hasDerivAt_sinh u).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [secondKindSinhCoshWitness_f]
    norm_num
    exact pow_pos hsinh_pos 2
  · rw [hprim, secondKindSinhCoshWitness_f, hdg]
    ring
  · rw [hdf, hprim, secondKindSinhCoshWitness_f]
    have hdiv : (0 + 1 * Real.sinh u ^ 2) ^ 2 / Real.sinh u ^ 2 = Real.sinh u ^ 2 := by
      field_simp [hsinh_pos.ne']; ring
    have hsq : 1 + (0 + 1 * Real.sinh u ^ 2) ^ 2 / Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
      rw [hdiv]
      linear_combination -Real.cosh_sq_sub_sinh_sq u
    rw [hsq, Real.sqrt_sq hcosh_pos.le, one_mul]
  · rw [hprim, secondKindSinhCoshWitness_f, hdg]
    field_simp [hsinh_pos.ne']
    ring

/-- Counterexample refuting the integral-primitive converse for first kind surfaces with constant
`f`: `firstKindCylinderWitness 2 1` (`f ≡ 2`, `g(u) = u`, `κ ≡ 1 ≠ 0`) satisfies the primitive ODE
formulas for `a = 1 > 0`, `b = 1 ≠ 0`, `c := 2 + cmcPrimitive 1 1 2`, yet has `‖H‖ = √2 / 4 ≠ 1`,
so `¬ S.HasConstMeanCurvNorm 1`. -/
theorem firstKind_cmc_constant_f_converse_counterexample :
    ∃ S : FirstKindMeridianSurface, ∃ a b c : ℝ,
      0 < a ∧ b ≠ 0 ∧ (∀ v ∈ S.J, S.kappa v = b) ∧
        (∀ u ∈ S.I, b ^ 2 < 4 * a ^ 2 * S.f u ^ 2 ∧
          S.f u * deriv S.g u = c - cmcPrimitive a b (S.f u) ∧
          deriv S.f u = Real.sqrt (1 - (c - cmcPrimitive a b (S.f u)) ^ 2 / S.f u ^ 2) ∧
          deriv S.g u = Real.sqrt (1 - deriv S.f u ^ 2)) ∧
        ¬ S.HasConstMeanCurvNorm a := by
  let S := firstKindCylinderWitness 2 1 (by norm_num)
  let c : ℝ := 2 + cmcPrimitive 1 1 2
  refine ⟨S, 1, 1, c, one_pos, one_ne_zero,
    fun v _ ↦ firstKindCylinderWitness_kappa 2 1 (by norm_num) v, ?_, ?_⟩
  · intro u _
    have hf : S.f u = 2 := firstKindCylinderWitness_f 2 1 (by norm_num) u
    have hdf : deriv S.f u = 0 := firstKindCylinderWitness_deriv_f 2 1 (by norm_num) u
    have hdg : deriv S.g u = 1 := firstKindCylinderWitness_deriv_g 2 1 (by norm_num) u
    rw [hf, hdf, hdg]
    refine ⟨by norm_num, ?_, ?_, by norm_num⟩
    · dsimp only [c]; ring
    · have hsub : c - cmcPrimitive 1 1 2 = 2 := by dsimp only [c]; ring
      rw [hsub]
      norm_num
  · intro hH
    rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at hH
    have hprops := (firstKindCylinderWitness_props (r := 2) (c := 1) (by norm_num)).2.2.2
    rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at hprops
    have h0I : (0 : ℝ) ∈ S.I := by
      rw [firstKindCylinderWitness_I]; exact mem_univ 0
    have h0J : (0 : ℝ) ∈ S.J := by
      rw [firstKindCylinderWitness_J]; exact mem_univ 0
    have h0 := hH 0 h0I 0 h0J
    have hval := hprops 0 h0I 0 h0J
    have hrt : Real.sqrt 2 = 4 := by
      have : Real.sqrt (1 ^ 2 + 1) / (2 * 2) = 1 := hval.symm.trans h0
      norm_num at this
      linarith
    have hsq := congrArg (fun x ↦ x ^ 2) hrt
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Positive non-vacuity witness with `κ ≡ 1 ≠ 0` for `firstKind_hasConstMeanCurvNorm_iff`:
`firstKindCylinderWitness 1 1` satisfies `HasConstMeanCurvNorm (√2 / 2)`. -/
theorem firstKind_cmc_kappa_nonzero_witness :
    ∃ S : FirstKindMeridianSurface, ∃ a b : ℝ,
      0 < a ∧ b ≠ 0 ∧ S.HasConstMeanCurvNorm a ∧
        (∀ v ∈ S.J, S.kappa v = b) ∧
        ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) ^ 2 = 4 * a ^ 2 * S.f u ^ 2 - b ^ 2 := by
  let S := firstKindCylinderWitness 1 1 one_pos
  have ha : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hH : S.HasConstMeanCurvNorm (Real.sqrt 2 / 2) := by
    have h := (firstKindCylinderWitness_props (r := 1) (c := 1) one_pos).2.2.2
    rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at h ⊢
    intro u hu v hv
    have := h u hu v hv
    norm_num at this
    exact this
  refine ⟨S, Real.sqrt 2 / 2, 1, ha, one_ne_zero, hH,
    fun v _ ↦ firstKindCylinderWitness_kappa 1 1 one_pos v, fun u _ ↦ ?_⟩
  rw [firstKindCylinderWitness_f, firstKindCylinderWitness_kappaM, firstKindCylinderWitness_deriv_g,
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Negative non-vacuity witness: minimal surfaces (`firstKindMinimalZeroDiscWitness`,
`secondKindMinimalZeroDiscWitness`) have `‖H‖ = 0`, so neither satisfies `HasConstMeanCurvNorm a`
for any `a > 0`. -/
theorem cmc_negative_nonvacuity_witness {a : ℝ} (ha : 0 < a) :
    ¬ firstKindMinimalZeroDiscWitness.HasConstMeanCurvNorm a ∧
      ¬ secondKindMinimalZeroDiscWitness.HasConstMeanCurvNorm a := by
  constructor
  · intro hH
    rw [FirstKindMeridianSurface.hasConstMeanCurvNorm_iff] at hH
    have h1I : (1 : ℝ) ∈ firstKindMinimalZeroDiscWitness.I := by
      rw [firstKindMinimalZeroDiscWitness_I]; exact mem_Ioi.mpr one_pos
    have h0J : (0 : ℝ) ∈ firstKindMinimalZeroDiscWitness.J := by
      rw [firstKindMinimalZeroDiscWitness_J]; exact mem_univ 0
    have h0 := hH 1 h1I 0 h0J
    rw [firstKindMinimalZeroDiscWitness.meanCurvNorm_eq h1I h0J,
      firstKindMinimalZeroDiscWitness_f, firstKindMinimalZeroDiscWitness_kappa,
      firstKindMinimalZeroDiscWitness_kappaM, firstKindMinimalZeroDiscWitness_deriv_g] at h0
    norm_num at h0
    linarith
  · intro hH
    rw [SecondKindMeridianSurface.hasConstMeanCurvNorm_iff] at hH
    have h1I : (1 : ℝ) ∈ secondKindMinimalZeroDiscWitness.I := by
      rw [secondKindMinimalZeroDiscWitness_I]; exact mem_Ioi.mpr one_pos
    have h0J : (0 : ℝ) ∈ secondKindMinimalZeroDiscWitness.J := by
      rw [secondKindMinimalZeroDiscWitness_J]; exact mem_univ 0
    have h0 := hH 1 h1I 0 h0J
    rw [secondKindMinimalZeroDiscWitness.meanCurvNorm_eq h1I h0J,
      secondKindMinimalZeroDiscWitness_f, secondKindMinimalZeroDiscWitness_kappa,
      secondKindMinimalZeroDiscWitness_kappaM, secondKindMinimalZeroDiscWitness_deriv_g] at h0
    norm_num at h0
    linarith

end CounterexamplesAndWitnesses

end Papers.arxiv_2605_29037
