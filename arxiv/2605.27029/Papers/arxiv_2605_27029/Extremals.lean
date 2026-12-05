module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_27029.GeodesicSurface

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Euler–Lagrange Extremals and Loxodromes for Newton's Resistance Functional

Smooth Euler–Lagrange extremals of Newton's minimal resistance functional on Riemannian surfaces
with geodesic coordinates $ds^2 = du^2 + f(u)^2\,dv^2$, variational optimality of meridians and
parallels, reduction to graph profiles $u = u(v)$, explicit loxodrome classification on general
geodesic surfaces and two-dimensional space forms, and the $\pi / 3$ critical-angle family.

## Main declarations

- **Regular curves & parametric Euler–Lagrange extremals**:
  `Papers.arxiv_2605_27029.GeodesicSurface.IsRegularCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsParametricExtremal`,
  `Papers.arxiv_2605_27029.GeodesicSurface.deriv_paramLagrangian_first`,
  `Papers.arxiv_2605_27029.GeodesicSurface.deriv_paramLagrangian_second`,
  `Papers.arxiv_2605_27029.GeodesicSurface.deriv_paramLagrangian_third`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isParametricExtremal_iff_factored`,
  `Papers.arxiv_2605_27029.GeodesicSurface.parametricExtremal_eq_one`,
  `Papers.arxiv_2605_27029.GeodesicSurface.exists_conservation_const`.
- **Meridians, parallels & variational bounds**:
  `Papers.arxiv_2605_27029.meridianCurve`, `Papers.arxiv_2605_27029.parallelCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isParametricExtremal_meridianCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric_const_snd`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric_meridianCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isParametricExtremal_parallelCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric_parallelCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric_nonneg`,
  `Papers.arxiv_2605_27029.GeodesicSurface.meridianCurve_isGlobalMinimizer`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric_le_sub_snd`,
  `Papers.arxiv_2605_27029.GeodesicSurface.parallelCurve_isGlobalMaximizer`.
- **Non-tangency to meridians & graph extremals**:
  `Papers.arxiv_2605_27029.GeodesicSurface.eq_meridian_of_exists_derivWithin_snd_eq_zero`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsGraphExtremal`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isGraphExtremal_iff_isParametricExtremal`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isGraphExtremal_iff_factored`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isGraphExtremal_iff_const_slope`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isGraphExtremal_loxodromeProfile`.
- **Loxodromes, space-form profiles & critical $\pi / 3$ extremals**:
  `Papers.arxiv_2605_27029.GeodesicSurface.secondFactor_eq_zero_iff_const_slope`,
  `Papers.arxiv_2605_27029.GeodesicSurface.pos_slope_iff_exists_deriv_mul_pos`,
  `Papers.arxiv_2605_27029.GeodesicSurface.pos_slope_iff_forall_deriv_mul_pos`,
  `Papers.arxiv_2605_27029.GeodesicSurface.meridianCos_of_const_slope`,
  `Papers.arxiv_2605_27029.GeodesicSurface.abs_meridianCos_of_const_slope`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_of_const_slope`,
  `Papers.arxiv_2605_27029.neg_exp_satisfies_second_factor_no_pos_slope`,
  `Papers.arxiv_2605_27029.sphereLoxodrome`,
  `Papers.arxiv_2605_27029.isGraphExtremal_sphereLoxodrome`,
  `Papers.arxiv_2605_27029.exists_eqOn_sphereLoxodrome_of_isGraphExtremal`,
  `Papers.arxiv_2605_27029.euclideanSpiral`,
  `Papers.arxiv_2605_27029.isGraphExtremal_euclideanSpiral`,
  `Papers.arxiv_2605_27029.exists_eqOn_euclideanSpiral_of_isGraphExtremal`,
  `Papers.arxiv_2605_27029.hyperbolicLoxodrome`,
  `Papers.arxiv_2605_27029.isGraphExtremal_hyperbolicLoxodrome`,
  `Papers.arxiv_2605_27029.exists_eqOn_hyperbolicLoxodrome_of_isGraphExtremal`,
  `Papers.arxiv_2605_27029.GeodesicSurface.firstFactor_eq_zero_extremal_and_angle`,
  `Papers.arxiv_2605_27029.GeodesicSurface.arccos_meridianCos_of_firstFactor_eq_zero_of_pos`.

## Source correspondence

Corresponds to Section 3 (items 3.1–3.8) of Rafael López, *Generalization of Newton's minimal
resistance problem to Riemannian surfaces*, `arXiv:2605.27029v1`:
- Proposition 3.1: `IsRegularCurve`, `IsParametricExtremal`,
  `deriv_paramLagrangian_second`, `deriv_paramLagrangian_third`,
  `isParametricExtremal_iff_factored`, `parametricExtremal_eq_one`, `exists_conservation_const`.
- Corollaries 3.2–3.4: `meridianCurve`, `parallelCurve`,
  `isParametricExtremal_meridianCurve`, `resistanceParametric_meridianCurve`,
  `isParametricExtremal_parallelCurve`, `resistanceParametric_parallelCurve`,
  `meridianCurve_isGlobalMinimizer`, `parallelCurve_isGlobalMaximizer`.
- Proposition 3.5 and `\label{EL}`: `eq_meridian_of_exists_derivWithin_snd_eq_zero`,
  `IsGraphExtremal`, `isGraphExtremal_iff_isParametricExtremal`, `isGraphExtremal_iff_factored`,
  `isGraphExtremal_iff_const_slope`.
- Theorem 3.6:
  `secondFactor_eq_zero_iff_const_slope`, `meridianCos_of_const_slope`,
  `abs_meridianCos_of_const_slope`, `resistance_of_const_slope`,
  `neg_exp_satisfies_second_factor_no_pos_slope`.
- Corollary 3.7: `sphereLoxodrome`, `euclideanSpiral`, `hyperbolicLoxodrome`, and their two-sided
  graph-extremal characterizations on $\mathbb{S}^2$, $\mathbb{R}^2$, and $\mathbb{H}^2$.
- Theorem 3.8: `firstFactor_eq_zero_extremal_and_angle`,
  `arccos_meridianCos_of_firstFactor_eq_zero_of_pos`.

## Formalization Notes

In Theorem 3.6 of `arXiv:2605.27029v1`, solutions to the second factor
$f(u)u'' - (f(u)u' / v')v'' - f'(u)u'^2 = 0$ are stated to satisfy $u' = k v' f(u)$ with a
positive constant $k > 0$. Integrating $\frac{d}{dt} \log |u' / (v' f(u))| = 0$ (together with the
parallel case $u' \equiv 0$) yields an arbitrary real constant $k \in \mathbb{R}$, with $k > 0$
holding specifically when $u'$ and $v'$ share the same sign ($u' v' > 0$). On the Euclidean polar
surface $f(u) = u$, the logarithmic spiral $u(v) = e^{-v}$ on $[0, 1]$ satisfies `IsGraphExtremal`
and the second-factor ODE while having negative slope constant $k = -1$
(`neg_exp_satisfies_second_factor_no_pos_slope`). `secondFactor_eq_zero_iff_const_slope` proves the
equivalence for general $k \in \mathbb{R}$, and `pos_slope_iff_forall_deriv_mul_pos` characterizes
the $k > 0$ regime via $u' v' > 0$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

/-! ### Closed-interval calculus and algebraic helpers -/

section IntervalHelpers

private lemma eq_const_of_derivWithin_eq_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : DifferentiableOn ℝ φ (Icc a b)) (hd : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t = 0) :
    ∀ t ∈ Icc a b, φ t = φ a := by
  have hs := uniqueDiffOn_Icc hab
  refine fun t ht ↦ (convex_Icc a b).is_const_of_fderivWithin_eq_zero hφ (fun s hs_mem ↦ ?_)
    ht ⟨le_rfl, hab.le⟩
  have h0 : HasDerivWithinAt φ 0 (Icc a b) s := hd s hs_mem ▸ (hφ s hs_mem).hasDerivWithinAt
  rw [h0.hasFDerivWithinAt.fderivWithin (hs s hs_mem)]; ext; simp

private lemma eq_mul_exp_of_hasDerivWithinAt {φ : ℝ → ℝ} {v₀ v₁ k : ℝ} (hv₀₁ : v₀ < v₁)
    (hφ : ∀ v ∈ Icc v₀ v₁, HasDerivWithinAt φ (k * φ v) (Icc v₀ v₁) v) :
    ∀ v ∈ Icc v₀ v₁, φ v = (φ v₀ * Real.exp (-k * v₀)) * Real.exp (k * v) := by
  have hs := uniqueDiffOn_Icc hv₀₁
  let G : ℝ → ℝ := fun v ↦ φ v * Real.exp (-k * v)
  have hdG : ∀ v ∈ Icc v₀ v₁, HasDerivWithinAt G 0 (Icc v₀ v₁) v := fun v hv ↦
    ((hφ v hv).mul ((((hasDerivWithinAt_id v (Icc v₀ v₁)).const_mul (-k)).congr_deriv
      (mul_one (-k))).exp)).congr_deriv (by ring)
  have hG := eq_const_of_derivWithin_eq_zero hv₀₁ (fun v hv ↦ (hdG v hv).differentiableWithinAt)
    fun v hv ↦ (hdG v hv).derivWithin (hs v hv)
  intro v hv
  calc φ v = G v * Real.exp (k * v) := by
        dsimp only [G]; rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          mul_one]
    _ = (φ v₀ * Real.exp (-k * v₀)) * Real.exp (k * v) := by rw [hG v hv]

private lemma ae_restrict_Ioc_of_off_finset' {a b : ℝ} (p : Finset ℝ) {P : ℝ → Prop}
    (hP : ∀ t ∈ Ioo a b \ (p : Set ℝ), P t) : ∀ᵐ t ∂volume.restrict (Ioc a b), P t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume (({b} ∪ (p : Set ℝ)) : Set ℝ) = 0 :=
    ((Set.finite_singleton b).union p.finite_toSet).measure_zero volume
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun t ht hmem ↦ hP t
    ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ ht (Or.inl (by simp [h]))⟩, fun hp ↦ ht (Or.inr hp)⟩

private lemma const_of_sub_cube_const {g : ℝ → ℝ} {a b : ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hcub : ∀ t ∈ Icc a b, g t - (g t) ^ 3 = g a - (g a) ^ 3) :
    ∀ t ∈ Icc a b, g t = g a := by
  intro t ht; by_contra hne; set c := g a
  have hsub : uIcc a t ⊆ Icc a b := (uIcc_of_le ht.1).trans_subset (Icc_subset_Icc_right ht.2)
  have hivt := intermediate_value_uIcc (hg_cont.mono hsub)
  have hquad : ∀ y ∈ uIcc c (g t), y ≠ c → (y + c / 2) ^ 2 = 1 - 3 * c ^ 2 / 4 := by
    intro y hy hyc; obtain ⟨s, hs, rfl⟩ := hivt hy
    have h0 : (g s - c) * ((g s + c / 2) ^ 2 - (1 - 3 * c ^ 2 / 4)) = 0 := by
      linear_combination -(hcub s (hsub hs))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hyc))
  have hconv : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) * c + θ * g t ∈ uIcc c (g t) := fun θ h0 h1 ↦ by
    simpa only [smul_eq_mul] using (convex_uIcc c (g t)) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 θ)
  let y₁ := (1 - (1 / 4 : ℝ)) * c + (1 / 4 : ℝ) * g t
  let y₂ := (1 - (1 / 2 : ℝ)) * c + (1 / 2 : ℝ) * g t
  let y₃ := (1 - (3 / 4 : ℝ)) * c + (3 / 4 : ℝ) * g t
  have hq₁ := hquad y₁ (hconv (1 / 4) (by norm_num) (by norm_num))
    (by intro h; apply hne; dsimp only [y₁] at h; linarith)
  have hq₂ := hquad y₂ (hconv (1 / 2) (by norm_num) (by norm_num))
    (by intro h; apply hne; dsimp only [y₂] at h; linarith)
  have hq₃ := hquad y₃ (hconv (3 / 4) (by norm_num) (by norm_num))
    (by intro h; apply hne; dsimp only [y₃] at h; linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq₁.trans hq₂.symm) with h12 | h12 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq₁.trans hq₃.symm) with h13 | h13 <;>
    (apply hne; dsimp only [y₁, y₂, y₃] at h12 h13; linarith)

private lemma eq_one_or_eq_neg_one_of_sq_eq_one {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn ψ (Icc a b)) (hsq : ∀ t ∈ Icc a b, (ψ t) ^ 2 = 1) :
    (∀ t ∈ Icc a b, ψ t = 1) ∨ (∀ t ∈ Icc a b, ψ t = -1) := by
  have hconst : ∀ t ∈ Icc a b, ψ t = ψ a := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := (uIcc_of_le ht.1).trans_subset (Icc_subset_Icc_right ht.2)
    have hivt := intermediate_value_uIcc (hcont.mono hsub)
    rcases sq_eq_one_iff.mp (hsq a ⟨le_rfl, hab.le⟩) with ha1 | ha1 <;>
      rcases sq_eq_one_iff.mp (hsq t ht) with ht1 | ht1
    · rw [ha1, ht1]
    · exfalso; rw [ha1, ht1] at hivt
      obtain ⟨s, hs_mem, hs0⟩ := hivt (show (0 : ℝ) ∈ uIcc 1 (-1) by rw [uIcc_comm]; norm_num)
      have h1 := hsq s (hsub hs_mem); rw [hs0] at h1; norm_num at h1
    · exfalso; rw [ha1, ht1] at hivt
      obtain ⟨s, hs_mem, hs0⟩ := hivt (show (0 : ℝ) ∈ uIcc (-1) 1 by norm_num)
      have h1 := hsq s (hsub hs_mem); rw [hs0] at h1; norm_num at h1
    · rw [ha1, ht1]
  rcases sq_eq_one_iff.mp (hsq a ⟨le_rfl, hab.le⟩) with ha1 | ha1
  · exact Or.inl fun t ht ↦ (hconst t ht).trans ha1
  · exact Or.inr fun t ht ↦ (hconst t ht).trans ha1

end IntervalHelpers

namespace GeodesicSurface

/-! ### Regular parametric curves and Euler–Lagrange equations -/

section ParametricExtremals

variable (S : GeodesicSurface)

/-- A `C²` parametric curve `γ : ℝ → ℝ × ℝ` on `[a, b]` (`a < b`) staying in `S.radialDomain`
with everywhere positive Riemannian speed squared `u'^2 + v'^2 f(u)^2 > 0`. -/
def IsRegularCurve (γ : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 2 γ (Icc a b) ∧ (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
    ∀ t ∈ Icc a b, 0 < (derivWithin (Prod.fst ∘ γ) (Icc a b) t) ^ 2 +
      (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 * (S.warping (γ t).1) ^ 2
theorem isRegularCurve_def (γ : ℝ → ℝ × ℝ) (a b : ℝ) : S.IsRegularCurve γ a b =
    (a < b ∧ ContDiffOn ℝ 2 γ (Icc a b) ∧ (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
      ∀ t ∈ Icc a b, 0 < (derivWithin (Prod.fst ∘ γ) (Icc a b) t) ^ 2 +
        (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 * (S.warping (γ t).1) ^ 2) := rfl
@[simp, grind =] theorem isRegularCurve_iff {γ : ℝ → ℝ × ℝ} {a b : ℝ} :
    S.IsRegularCurve γ a b ↔
      a < b ∧ ContDiffOn ℝ 2 γ (Icc a b) ∧ (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
        ∀ t ∈ Icc a b, 0 < (derivWithin (Prod.fst ∘ γ) (Icc a b) t) ^ 2 +
          (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 * (S.warping (γ t).1) ^ 2 := Iff.rfl

/-- Smooth Euler–Lagrange extremal of `GeodesicSurface.resistanceParametric` on `[a, b]`: a
regular `C²` curve satisfying both Euler–Lagrange equations for `S.paramLagrangian` (where
`∂L/∂v = 0` since `S.paramLagrangian` is independent of `v`). -/
def IsParametricExtremal (γ : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  S.IsRegularCurve γ a b ∧
    (∀ t ∈ Icc a b, deriv (fun x ↦ S.paramLagrangian x (derivWithin (Prod.fst ∘ γ) (Icc a b) t)
        (derivWithin (Prod.snd ∘ γ) (Icc a b) t)) (γ t).1 -
      derivWithin (fun s ↦ deriv (fun p ↦ S.paramLagrangian (γ s).1 p
        (derivWithin (Prod.snd ∘ γ) (Icc a b) s)) (derivWithin (Prod.fst ∘ γ) (Icc a b) s))
        (Icc a b) t = 0) ∧
    (∀ t ∈ Icc a b, derivWithin (fun s ↦ deriv (fun q ↦ S.paramLagrangian (γ s).1
        (derivWithin (Prod.fst ∘ γ) (Icc a b) s) q) (derivWithin (Prod.snd ∘ γ) (Icc a b) s))
        (Icc a b) t = 0)
theorem isParametricExtremal_def (γ : ℝ → ℝ × ℝ) (a b : ℝ) : S.IsParametricExtremal γ a b =
    (S.IsRegularCurve γ a b ∧
      (∀ t ∈ Icc a b, deriv (fun x ↦ S.paramLagrangian x (derivWithin (Prod.fst ∘ γ) (Icc a b) t)
          (derivWithin (Prod.snd ∘ γ) (Icc a b) t)) (γ t).1 -
        derivWithin (fun s ↦ deriv (fun p ↦ S.paramLagrangian (γ s).1 p
          (derivWithin (Prod.snd ∘ γ) (Icc a b) s)) (derivWithin (Prod.fst ∘ γ) (Icc a b) s))
          (Icc a b) t = 0) ∧
      (∀ t ∈ Icc a b, derivWithin (fun s ↦ deriv (fun q ↦ S.paramLagrangian (γ s).1
          (derivWithin (Prod.fst ∘ γ) (Icc a b) s) q) (derivWithin (Prod.snd ∘ γ) (Icc a b) s))
          (Icc a b) t = 0)) := rfl
@[simp, grind =] theorem isParametricExtremal_iff {γ : ℝ → ℝ × ℝ} {a b : ℝ} :
    S.IsParametricExtremal γ a b ↔
      S.IsRegularCurve γ a b ∧
        (∀ t ∈ Icc a b, deriv (fun x ↦ S.paramLagrangian x (derivWithin (Prod.fst ∘ γ) (Icc a b) t)
            (derivWithin (Prod.snd ∘ γ) (Icc a b) t)) (γ t).1 -
          derivWithin (fun s ↦ deriv (fun p ↦ S.paramLagrangian (γ s).1 p
            (derivWithin (Prod.snd ∘ γ) (Icc a b) s)) (derivWithin (Prod.fst ∘ γ) (Icc a b) s))
            (Icc a b) t = 0) ∧
        (∀ t ∈ Icc a b, derivWithin (fun s ↦ deriv (fun q ↦ S.paramLagrangian (γ s).1
            (derivWithin (Prod.fst ∘ γ) (Icc a b) s) q) (derivWithin (Prod.snd ∘ γ) (Icc a b) s))
            (Icc a b) t = 0) := Iff.rfl

/-- Explicit partial derivative `∂L/∂u` of `GeodesicSurface.paramLagrangian` at regular
velocities on `S.radialDomain`. -/
theorem deriv_paramLagrangian_first {u u' v' : ℝ} (hu : u ∈ S.radialDomain)
    (hreg : 0 < u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) :
    deriv (fun x ↦ S.paramLagrangian x u' v') u =
      2 * u' ^ 2 * v' ^ 3 * S.warping u * deriv S.warping u /
        (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) ^ 2 := by
  have hfsq : HasDerivAt (fun x ↦ (S.warping x) ^ 2) (2 * S.warping u * deriv S.warping u) u :=
    (((S.differentiableAt_warping hu).hasDerivAt).pow 2).congr_deriv (by push_cast; ring)
  refine (((hfsq.const_mul (v' ^ 3)).div ((hfsq.const_mul (v' ^ 2)).const_add (u' ^ 2))
    hreg.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ S.paramLagrangian_apply x u' v')).deriv.trans (by ring)

/-- Explicit partial derivative `∂L/∂u'` of `GeodesicSurface.paramLagrangian` at regular
velocities. -/
theorem deriv_paramLagrangian_second {u u' v' : ℝ}
    (hreg : 0 < u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) :
    deriv (fun p ↦ S.paramLagrangian u p v') u' =
      -2 * u' * v' ^ 3 * (S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) ^ 2 := by
  have hden : HasDerivAt (fun p : ℝ ↦ p ^ 2 + v' ^ 2 * (S.warping u) ^ 2) (2 * u') u' :=
    (((hasDerivAt_id' u').pow 2).add_const _).congr_deriv (by push_cast; ring)
  refine (((hasDerivAt_const u' _).div hden hreg.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ S.paramLagrangian_apply u p v')).deriv.trans (by ring)

/-- Explicit partial derivative `∂L/∂v'` of `GeodesicSurface.paramLagrangian` at regular
velocities. -/
theorem deriv_paramLagrangian_third {u u' v' : ℝ}
    (hreg : 0 < u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) :
    deriv (fun q ↦ S.paramLagrangian u u' q) v' =
      v' ^ 2 * (S.warping u) ^ 2 * (3 * u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) /
        (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) ^ 2 := by
  have hnum : HasDerivAt (fun q : ℝ ↦ q ^ 3 * (S.warping u) ^ 2)
      (3 * v' ^ 2 * (S.warping u) ^ 2) v' :=
    (((hasDerivAt_id' v').pow 3).mul_const _).congr_deriv (by push_cast; ring)
  have hden : HasDerivAt (fun q : ℝ ↦ u' ^ 2 + q ^ 2 * (S.warping u) ^ 2)
      (2 * v' * (S.warping u) ^ 2) v' :=
    ((((hasDerivAt_id' v').pow 2).mul_const _).const_add _).congr_deriv (by push_cast; ring)
  refine ((hnum.div hden hreg.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ S.paramLagrangian_apply u u' q)).deriv.trans (by ring)

private lemma regularCurve_derivWithin_props {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hreg : S.IsRegularCurve γ a b) :
    ContDiffOn ℝ 1 (derivWithin (Prod.fst ∘ γ) (Icc a b)) (Icc a b) ∧
      ContDiffOn ℝ 1 (derivWithin (Prod.snd ∘ γ) (Icc a b)) (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (Prod.fst ∘ γ)
        (derivWithin (Prod.fst ∘ γ) (Icc a b) t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (Prod.snd ∘ γ)
        (derivWithin (Prod.snd ∘ γ) (Icc a b) t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (derivWithin (Prod.fst ∘ γ) (Icc a b))
        (derivWithin (derivWithin (Prod.fst ∘ γ) (Icc a b)) (Icc a b) t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (derivWithin (Prod.snd ∘ γ) (Icc a b))
        (derivWithin (derivWithin (Prod.snd ∘ γ) (Icc a b)) (Icc a b) t) (Icc a b) t) := by
  obtain ⟨hab, hγ, -, -⟩ := hreg
  have hs := uniqueDiffOn_Icc hab
  have hu' := hγ.fst.derivWithin hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hv' := hγ.snd.derivWithin hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have htwo : (2 : ℕ∞ω) ≠ 0 := by norm_num
  exact ⟨hu', hv', fun t ht ↦ (hγ.fst.differentiableOn htwo t ht).hasDerivWithinAt,
    fun t ht ↦ (hγ.snd.differentiableOn htwo t ht).hasDerivWithinAt,
    fun t ht ↦ (hu'.differentiableOn one_ne_zero t ht).hasDerivWithinAt,
    fun t ht ↦ (hv'.differentiableOn one_ne_zero t ht).hasDerivWithinAt⟩

private def elFactorProd (γ : ℝ → ℝ × ℝ) (a b t : ℝ) : ℝ :=
  let u := Prod.fst ∘ γ
  let v := Prod.snd ∘ γ
  let u' := derivWithin u (Icc a b)
  let v' := derivWithin v (Icc a b)
  (3 * (u' t) ^ 2 - (S.warping (u t)) ^ 2 * (v' t) ^ 2) *
    (S.warping (u t) * v' t * derivWithin u' (Icc a b) t -
      S.warping (u t) * u' t * derivWithin v' (Icc a b) t -
      deriv S.warping (u t) * (u' t) ^ 2 * v' t)

private lemma hasDerivWithinAt_eulerLagrange_momentum {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hreg : S.IsRegularCurve γ a b) :
    let u' := derivWithin (Prod.fst ∘ γ) (Icc a b)
    let v' := derivWithin (Prod.snd ∘ γ) (Icc a b)
    (∀ t ∈ Icc a b, deriv (fun x ↦ S.paramLagrangian x (u' t) (v' t)) (γ t).1 -
        derivWithin (fun s ↦ deriv (fun p ↦ S.paramLagrangian (γ s).1 p (v' s)) (u' s))
          (Icc a b) t =
        (-2 * S.warping (γ t).1 / ((u' t) ^ 2 + (v' t) ^ 2 * (S.warping (γ t).1) ^ 2) ^ 3) *
          ((v' t) ^ 2 * S.elFactorProd γ a b t)) ∧
    (∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ deriv (fun q ↦ S.paramLagrangian (γ s).1 (u' s) q) (v' s))
        ((-2 * S.warping (γ t).1 / ((u' t) ^ 2 + (v' t) ^ 2 * (S.warping (γ t).1) ^ 2) ^ 3) *
          (u' t * v' t * S.elFactorProd γ a b t)) (Icc a b) t) := by
  obtain ⟨_, _, hdu, _, hdu', hdv'⟩ := S.regularCurve_derivWithin_props hreg
  obtain ⟨hab, _, hdom, hspeed⟩ := hreg
  have hs := uniqueDiffOn_Icc hab
  let u' := derivWithin (Prod.fst ∘ γ) (Icc a b)
  let v' := derivWithin (Prod.snd ∘ γ) (Icc a b)
  let u'' := derivWithin u' (Icc a b)
  let v'' := derivWithin v' (Icc a b)
  have hdfu : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ S.warping (γ s).1) (deriv S.warping (γ t).1 * u' t) (Icc a b) t :=
    fun t ht ↦ (S.differentiableAt_warping (hdom t ht)).hasDerivAt.comp_hasDerivWithinAt t
      (hdu t ht)
  have hdw2 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ (v' s * S.warping (γ s).1) ^ 2)
      (2 * (v' t * S.warping (γ t).1) *
        (v'' t * S.warping (γ t).1 + v' t * (deriv S.warping (γ t).1 * u' t))) (Icc a b) t :=
    fun t ht ↦ (((hdv' t ht).mul (hdfu t ht)).pow 2).congr_deriv
      (by dsimp only [u', v', u'', v'', Pi.mul_apply]; push_cast; ring)
  have hdD2 : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ ((u' s) ^ 2 + (v' s * S.warping (γ s).1) ^ 2) ^ 2)
        (2 * ((u' t) ^ 2 + (v' t * S.warping (γ t).1) ^ 2) *
          (2 * u' t * u'' t + 2 * (v' t * S.warping (γ t).1) *
            (v'' t * S.warping (γ t).1 + v' t * (deriv S.warping (γ t).1 * u' t))))
        (Icc a b) t := fun t ht ↦ by
    have hu2 : HasDerivWithinAt (fun s ↦ (u' s) ^ 2) (2 * u' t * u'' t) (Icc a b) t :=
      ((hdu' t ht).pow 2).congr_deriv (by dsimp only [u', u'']; push_cast; ring)
    exact ((hu2.add (hdw2 t ht)).pow 2).congr_deriv
      (by dsimp only [u', v', u'', v'', Pi.add_apply, Pi.pow_apply]; push_cast; ring)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hDpos := hspeed t ht
    have hD_eq : (u' t) ^ 2 + (v' t * S.warping (γ t).1) ^ 2 =
        (u' t) ^ 2 + (v' t) ^ 2 * (S.warping (γ t).1) ^ 2 := by ring
    have hnum_p := (((hdu' t ht).const_mul (-2)).mul (hdv' t ht)).mul (hdw2 t ht)
    have hquot : HasDerivWithinAt
        (fun s ↦ deriv (fun p ↦ S.paramLagrangian (γ s).1 p (v' s)) (u' s)) _ (Icc a b) t :=
      (hnum_p.div (hdD2 t ht) (hD_eq ▸ pow_ne_zero 2 hDpos.ne')).congr
        (fun s hs_mem ↦ by
          rw [S.deriv_paramLagrangian_second (hspeed s hs_mem)]
          dsimp only [Pi.div_apply, Pi.mul_apply]; ring)
        (by
          rw [S.deriv_paramLagrangian_second hDpos]
          dsimp only [Pi.div_apply, Pi.mul_apply]; ring)
    rw [S.deriv_paramLagrangian_first (hdom t ht) hDpos, hquot.derivWithin (hs t ht), hD_eq]
    have hDne := hDpos.ne'
    dsimp only [u', v', u'', v'', elFactorProd, Function.comp_apply, Pi.mul_apply]
    field_simp [hDne]; ring
  · have hDpos := hspeed t ht
    have hD_eq : (u' t) ^ 2 + (v' t * S.warping (γ t).1) ^ 2 =
        (u' t) ^ 2 + (v' t) ^ 2 * (S.warping (γ t).1) ^ 2 := by ring
    have hu2 : HasDerivWithinAt (fun s ↦ 3 * (u' s) ^ 2) (6 * u' t * u'' t) (Icc a b) t :=
      (((hdu' t ht).pow 2).const_mul 3).congr_deriv (by dsimp only [u', u'']; push_cast; ring)
    have hnum_q := (hdw2 t ht).mul (hu2.add (hdw2 t ht))
    refine ((hnum_q.div (hdD2 t ht) (hD_eq ▸ pow_ne_zero 2 hDpos.ne')).congr
      (fun s hs_mem ↦ by
        rw [S.deriv_paramLagrangian_third (hspeed s hs_mem)]
        dsimp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]; ring)
      (by
        rw [S.deriv_paramLagrangian_third hDpos]
        dsimp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]; ring)).congr_deriv ?_
    rw [hD_eq]; have hDne := hDpos.ne'
    dsimp only [u', v', u'', v'', elFactorProd, Function.comp_apply, Pi.mul_apply, Pi.add_apply]
    field_simp [hDne]; ring

/-- **Factored Euler–Lagrange characterization (polynomial-cleared form).** A curve `γ` on `[a, b]`
satisfies `S.IsParametricExtremal γ a b` if and only if `S.IsRegularCurve γ a b` holds and both
factored second-order equations vanish identically on `[a, b]`. -/
theorem isParametricExtremal_iff_factored {γ : ℝ → ℝ × ℝ} {a b : ℝ} :
    S.IsParametricExtremal γ a b ↔
      let u := Prod.fst ∘ γ; let v := Prod.snd ∘ γ
      let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
      let u'' := derivWithin u' (Icc a b); let v'' := derivWithin v' (Icc a b)
      S.IsRegularCurve γ a b ∧
        (∀ t ∈ Icc a b,
          (v' t) ^ 2 * (3 * (u' t) ^ 2 - (S.warping (u t)) ^ 2 * (v' t) ^ 2) *
            (S.warping (u t) * v' t * u'' t - S.warping (u t) * u' t * v'' t -
              deriv S.warping (u t) * (u' t) ^ 2 * v' t) = 0) ∧
        (∀ t ∈ Icc a b,
          u' t * v' t * (3 * (u' t) ^ 2 - (S.warping (u t)) ^ 2 * (v' t) ^ 2) *
            (S.warping (u t) * v' t * u'' t - S.warping (u t) * u' t * v'' t -
              deriv S.warping (u t) * (u' t) ^ 2 * v' t) = 0) := by
  dsimp only
  refine ⟨fun ⟨hreg, hel1, hel2⟩ ↦ ⟨hreg, ?_, ?_⟩, fun ⟨hreg, hf1, hf2⟩ ↦ ⟨hreg, ?_, ?_⟩⟩
  · obtain ⟨hid1, -⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
    intro t ht
    have hc := div_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
      (S.warping_ne_zero (hreg.2.2.1 t ht))) (pow_ne_zero 3 (hreg.2.2.2 t ht).ne')
    have h0 := (mul_eq_zero.mp ((hid1 t ht).symm.trans (hel1 t ht))).resolve_left hc
    dsimp only [elFactorProd] at h0; linear_combination h0
  · obtain ⟨-, hid2⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
    have hs := uniqueDiffOn_Icc hreg.1
    intro t ht
    have hc := div_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
      (S.warping_ne_zero (hreg.2.2.1 t ht))) (pow_ne_zero 3 (hreg.2.2.2 t ht).ne')
    have h0 := (mul_eq_zero.mp (((hid2 t ht).derivWithin (hs t ht)).symm.trans
      (hel2 t ht))).resolve_left hc
    dsimp only [elFactorProd] at h0; linear_combination h0
  · obtain ⟨hid1, -⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
    intro t ht; rw [hid1 t ht]
    have h : (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 * S.elFactorProd γ a b t = 0 := by
      dsimp only [elFactorProd]; linear_combination hf1 t ht
    rw [h, mul_zero]
  · obtain ⟨-, hid2⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
    have hs := uniqueDiffOn_Icc hreg.1
    intro t ht; rw [(hid2 t ht).derivWithin (hs t ht)]
    have h : derivWithin (Prod.fst ∘ γ) (Icc a b) t * derivWithin (Prod.snd ∘ γ) (Icc a b) t *
        S.elFactorProd γ a b t = 0 := by
      dsimp only [elFactorProd]; linear_combination hf2 t ht
    rw [h, mul_zero]

/-- **Quotient form of the Euler–Lagrange equations.** At every point `t ∈ [a, b]` of a parametric
extremal where `v'(t) ≠ 0`, both quotient-form Euler–Lagrange equations hold. -/
theorem parametricExtremal_eq_one {γ : ℝ → ℝ × ℝ} {a b t : ℝ}
    (hext : S.IsParametricExtremal γ a b) (ht : t ∈ Icc a b)
    (hv' : derivWithin (Prod.snd ∘ γ) (Icc a b) t ≠ 0) :
    let u := Prod.fst ∘ γ; let v := Prod.snd ∘ γ
    let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
    let u'' := derivWithin u' (Icc a b); let v'' := derivWithin v' (Icc a b)
    (v' t) ^ 3 * (3 * (u' t) ^ 2 - (S.warping (u t)) ^ 2 * (v' t) ^ 2) *
        (S.warping (u t) * u'' t - (S.warping (u t) * u' t / v' t) * v'' t -
          deriv S.warping (u t) * (u' t) ^ 2) = 0 ∧
      u' t * (v' t) ^ 2 * (3 * (u' t) ^ 2 - (S.warping (u t)) ^ 2 * (v' t) ^ 2) *
        (S.warping (u t) * u'' t - (S.warping (u t) * u' t / v' t) * v'' t -
          deriv S.warping (u t) * (u' t) ^ 2) = 0 := by
  obtain ⟨_, hf1, hf2⟩ := S.isParametricExtremal_iff_factored.mp hext
  dsimp only; refine ⟨?_, ?_⟩
  · have h1 := hf1 t ht; field_simp [hv'] at h1 ⊢; linear_combination h1
  · have h2 := hf2 t ht; field_simp [hv'] at h2 ⊢; linear_combination h2

/-- **Noether angular-momentum conservation law (`∂L/∂v' = C`).** Along any parametric extremal `γ`
on `[a, b]`, the conjugate momentum `(v'^2 f(u)^2 (3 u'^2 + v'^2 f(u)^2)) / (u'^2 + v'^2 f(u)^2)^2`
is constant on `[a, b]`. -/
theorem exists_conservation_const {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hext : S.IsParametricExtremal γ a b) :
    let u := Prod.fst ∘ γ; let v := Prod.snd ∘ γ
    let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
    ∃ C : ℝ, ∀ t ∈ Icc a b,
      (v' t) ^ 2 * (S.warping (u t)) ^ 2 * (3 * (u' t) ^ 2 + (v' t) ^ 2 * (S.warping (u t)) ^ 2) /
        ((u' t) ^ 2 + (v' t) ^ 2 * (S.warping (u t)) ^ 2) ^ 2 = C := by
  obtain ⟨hreg, -, hel2⟩ := hext
  obtain ⟨-, hid2⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
  let F : ℝ → ℝ := fun s ↦ deriv (fun q ↦ S.paramLagrangian (γ s).1
    (derivWithin (Prod.fst ∘ γ) (Icc a b) s) q) (derivWithin (Prod.snd ∘ γ) (Icc a b) s)
  have hF := eq_const_of_derivWithin_eq_zero hreg.1
    (fun t ht ↦ (hid2 t ht).differentiableWithinAt) hel2
  exact ⟨F a, fun t ht ↦ (S.deriv_paramLagrangian_third (hreg.2.2.2 t ht)).symm.trans (hF t ht)⟩

end ParametricExtremals

end GeodesicSurface

/-! ### Meridians, parallels, and variational bounds -/

section MeridiansAndParallels

/-- Affine meridian segment `(u₀ + (u₁ - u₀) t, v₀)` at constant angular coordinate `v₀`. -/
def meridianCurve (u₀ u₁ v₀ t : ℝ) : ℝ × ℝ := (u₀ + (u₁ - u₀) * t, v₀)
theorem meridianCurve_def : meridianCurve = fun u₀ u₁ v₀ t ↦ (u₀ + (u₁ - u₀) * t, v₀) := rfl
@[simp, grind =] theorem meridianCurve_apply (u₀ u₁ v₀ t : ℝ) :
    meridianCurve u₀ u₁ v₀ t = (u₀ + (u₁ - u₀) * t, v₀) := rfl

/-- Unit-speed coordinate parallel `(u₀, t)` at constant radial coordinate `u₀`. -/
def parallelCurve (u₀ t : ℝ) : ℝ × ℝ := (u₀, t)
theorem parallelCurve_def : parallelCurve = fun u₀ t ↦ (u₀, t) := rfl
@[simp, grind =] theorem parallelCurve_apply (u₀ t : ℝ) : parallelCurve u₀ t = (u₀, t) := rfl

namespace GeodesicSurface

variable (S : GeodesicSurface)

private lemma meridianCurve_fst_mem_radialDomain {u₀ u₁ v₀ t : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (ht : t ∈ Icc (0 : ℝ) 1) :
    (meridianCurve u₀ u₁ v₀ t).1 ∈ S.radialDomain := by
  convert S.convex_radialDomain hu₀ hu₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
  simp; ring

/-- Non-degenerate meridian segments (`u₀ ≠ u₁`) are smooth parametric extremals on `[0, 1]`. -/
theorem isParametricExtremal_meridianCurve {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hne : u₀ ≠ u₁) (v₀ : ℝ) :
    S.IsParametricExtremal (meridianCurve u₀ u₁ v₀) 0 1 := by
  have hs := uniqueDiffOn_Icc zero_lt_one
  have hfst : Prod.fst ∘ meridianCurve u₀ u₁ v₀ = fun t ↦ u₀ + (u₁ - u₀) * t := rfl
  have hsnd : Prod.snd ∘ meridianCurve u₀ u₁ v₀ = fun _ ↦ v₀ := rfl
  have hdu : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (Prod.fst ∘ meridianCurve u₀ u₁ v₀) (Icc 0 1) t = u₁ - u₀ := fun t ht ↦ by
    rw [hfst]
    exact ((((hasDerivWithinAt_id t (Icc 0 1)).const_mul (u₁ - u₀)).const_add u₀).congr_deriv
      (by ring)).derivWithin (hs t ht)
  have hdv : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (Prod.snd ∘ meridianCurve u₀ u₁ v₀) (Icc 0 1) t = 0 := fun t ht ↦ by
    rw [hsnd]; exact (hasDerivWithinAt_const t (Icc 0 1) v₀).derivWithin (hs t ht)
  have hreg : S.IsRegularCurve (meridianCurve u₀ u₁ v₀) 0 1 :=
    ⟨zero_lt_one,
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const).contDiffOn,
      fun _ ht ↦ S.meridianCurve_fst_mem_radialDomain hu₀ hu₁ ht, fun t ht ↦ by
        rw [hdu t ht, hdv t ht]; have : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr hne.symm; positivity⟩
  refine S.isParametricExtremal_iff_factored.mpr ⟨hreg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    · rw [hdv t ht]; ring

/-- Any parametric curve `(t ↦ (u t, v₀))` with constant angular coordinate `v₀` has zero
resistance. -/
theorem resistanceParametric_const_snd (u : ℝ → ℝ) (v₀ a b : ℝ) :
    S.resistanceParametric (fun t ↦ (u t, v₀)) a b = 0 := by
  rw [S.resistanceParametric_def]
  have hsnd : Prod.snd ∘ (fun t ↦ (u t, v₀)) = fun _ ↦ v₀ := rfl
  simp [hsnd]

/-- Every meridian segment has zero resistance. -/
@[simp] theorem resistanceParametric_meridianCurve (u₀ u₁ v₀ : ℝ) :
    S.resistanceParametric (meridianCurve u₀ u₁ v₀) 0 1 = 0 :=
  S.resistanceParametric_const_snd (fun t ↦ u₀ + (u₁ - u₀) * t) v₀ 0 1

/-- Coordinate parallel segments `(t ↦ (u₀, t))` on `[v₀, v₁]` (`v₀ < v₁`, `u₀ ∈ S.radialDomain`)
are smooth parametric extremals. -/
theorem isParametricExtremal_parallelCurve {u₀ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hv : v₀ < v₁) : S.IsParametricExtremal (parallelCurve u₀) v₀ v₁ := by
  have hs := uniqueDiffOn_Icc hv
  have hfst : Prod.fst ∘ parallelCurve u₀ = fun _ ↦ u₀ := rfl
  have hsnd : Prod.snd ∘ parallelCurve u₀ = id := rfl
  have hdu : ∀ t ∈ Icc v₀ v₁, derivWithin (Prod.fst ∘ parallelCurve u₀) (Icc v₀ v₁) t = 0 :=
    fun t ht ↦ by rw [hfst]; exact (hasDerivWithinAt_const t (Icc v₀ v₁) u₀).derivWithin (hs t ht)
  have hdv : ∀ t ∈ Icc v₀ v₁, derivWithin (Prod.snd ∘ parallelCurve u₀) (Icc v₀ v₁) t = 1 :=
    fun t ht ↦ by rw [hsnd]; exact (hasDerivWithinAt_id t (Icc v₀ v₁)).derivWithin (hs t ht)
  have hdu'' : ∀ t ∈ Icc v₀ v₁,
      derivWithin (derivWithin (Prod.fst ∘ parallelCurve u₀) (Icc v₀ v₁)) (Icc v₀ v₁) t = 0 :=
    fun t ht ↦ ((hasDerivWithinAt_const t (Icc v₀ v₁) (0 : ℝ)).congr hdu (hdu t ht)).derivWithin
      (hs t ht)
  have hreg : S.IsRegularCurve (parallelCurve u₀) v₀ v₁ :=
    ⟨hv, (contDiff_const.prodMk contDiff_id).contDiffOn, fun _ _ ↦ hu₀, fun t ht ↦ by
      rw [hdu t ht, hdv t ht]; simp [S.warping_sq_pos hu₀]⟩
  refine S.isParametricExtremal_iff_factored.mpr ⟨hreg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hdu t ht, hdv t ht, hdu'' t ht]; ring
  · rw [hdu t ht]; ring

/-- The resistance of a parallel segment `(t ↦ (u₀, t))` over `[v₀, v₁]` equals its angular
amplitude `v₁ - v₀`. -/
theorem resistanceParametric_parallelCurve {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) (v₀ v₁ : ℝ) :
    S.resistanceParametric (parallelCurve u₀) v₀ v₁ = v₁ - v₀ := by
  have hf := S.warping_ne_zero hu₀
  rw [S.resistanceParametric_def]
  have hfst : Prod.fst ∘ parallelCurve u₀ = fun _ ↦ u₀ := rfl
  have hsnd : Prod.snd ∘ parallelCurve u₀ = id := rfl
  have hcongr : (fun t ↦ S.paramLagrangian (parallelCurve u₀ t).1
      (deriv (Prod.fst ∘ parallelCurve u₀) t) (deriv (Prod.snd ∘ parallelCurve u₀) t)) =
      fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    rw [hfst, hsnd, deriv_const, deriv_id, parallelCurve_apply, S.paramLagrangian_apply]
    field_simp [hf]; ring
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma intervalIntegrable_paramLagrangian_of_isSingleImpactCurve
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} {A B : ℝ × ℝ} (hγ : S.IsSingleImpactCurve γ a b A B) :
    IntervalIntegrable (fun t ↦ S.paramLagrangian (γ t).1
      (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t)) volume a b ∧
    (∀ᵐ t ∂volume.restrict (Ioc a b),
      0 ≤ S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t) ∧
        S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t) ≤
          deriv (Prod.snd ∘ γ) t) := by
  obtain ⟨hab, hpw, -, -, hdom, hv'_nonneg⟩ := S.isSingleImpactCurve_iff.mp hγ
  obtain ⟨p, hp⟩ := hpw.exists_finset_differentiableAt
  rw [min_eq_left hab, max_eq_right hab] at hp
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a b),
      0 ≤ S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t) ∧
        S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t) ≤
          deriv (Prod.snd ∘ γ) t := by
    refine ae_restrict_Ioc_of_off_finset' p fun t ht ↦ ?_
    have hv0 := hv'_nonneg t ht.1 (hp t ht)
    rw [S.paramLagrangian_apply]; refine ⟨by positivity, ?_⟩
    by_cases hden : (deriv (Prod.fst ∘ γ) t) ^ 2 +
        (deriv (Prod.snd ∘ γ) t) ^ 2 * (S.warping (γ t).1) ^ 2 = 0
    · rw [hden, div_zero]; exact hv0
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hden))]
      nlinarith [sq_nonneg (deriv (Prod.fst ∘ γ) t)]
  have hfst_pw := contDiff_fst.contDiffOn.comp_isPiecewiseC1On hpw (mapsTo_univ _ _)
  have hsnd_pw := contDiff_snd.contDiffOn.comp_isPiecewiseC1On hpw (mapsTo_univ _ _)
  have hu_cont : ContinuousOn (Prod.fst ∘ γ) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hfst_pw.continuousOn
  have hw_meas : AEStronglyMeasurable (fun t ↦ (S.warping (γ t).1) ^ 2)
      (volume.restrict (uIoc a b)) :=
    (((S.contDiffOn_warping.continuousOn.comp hu_cont hdom).pow 2).mono
      (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  have hdu_m := hfst_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
  have hdv_m := hsnd_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
  have hL_meas : AEStronglyMeasurable (fun t ↦ S.paramLagrangian (γ t).1
      (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t)) (volume.restrict (uIoc a b)) :=
    (((hdv_m.pow 3).mul hw_meas).div₀ ((hdu_m.pow 2).add ((hdv_m.pow 2).mul hw_meas))).congr
      (ae_of_all _ fun _ ↦ rfl)
  refine ⟨hsnd_pw.intervalIntegrable_deriv.mono_fun hL_meas ?_, hae⟩
  rw [uIoc_of_le hab]; filter_upwards [hae] with _ ⟨h0, hle⟩
  rwa [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]

/-- Nonnegativity of `GeodesicSurface.resistanceParametric` on all single-impact curves. -/
theorem resistanceParametric_nonneg {γ : ℝ → ℝ × ℝ} {a b : ℝ} {A B : ℝ × ℝ}
    (hγ : S.IsSingleImpactCurve γ a b A B) : 0 ≤ S.resistanceParametric γ a b := by
  obtain ⟨hab, -⟩ := S.isSingleImpactCurve_iff.mp hγ
  rw [S.resistanceParametric_def, intervalIntegral.integral_of_le hab]
  exact integral_nonneg_of_ae
    ((S.intervalIntegrable_paramLagrangian_of_isSingleImpactCurve hγ).2.mono fun _ ht ↦ ht.1)

/-- `meridianCurve u₀ u₁ v₀` is a single-impact curve connecting `(u₀, v₀)` to `(u₁, v₁)` when
`v₀ = v₁`. -/
theorem isSingleImpactCurve_meridianCurve {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hv : v₀ = v₁) :
    S.IsSingleImpactCurve (meridianCurve u₀ u₁ v₀) 0 1 (u₀, v₀) (u₁, v₁) := by
  refine S.isSingleImpactCurve_iff.mpr ⟨zero_le_one, TauCeti.IsPiecewiseC1On.of_contDiffOn
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const).contDiffOn,
    by simp, by simp [hv], fun _ ht ↦ S.meridianCurve_fst_mem_radialDomain hu₀ hu₁ ht,
    fun _ _ _ ↦ ?_⟩
  have hsnd : Prod.snd ∘ meridianCurve u₀ u₁ v₀ = fun _ ↦ v₀ := rfl; simp [hsnd]

/-- **Global minimization by meridians.** When `v₀ = v₁` and `u₀, u₁ ∈ S.radialDomain`, the
meridian segment `meridianCurve u₀ u₁ v₀` is a single-impact curve connecting `(u₀, v₀)` to
`(u₁, v₁)` and minimizes `S.resistanceParametric` among all single-impact curves joining those
endpoints. -/
theorem meridianCurve_isGlobalMinimizer {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hv : v₀ = v₁) :
    S.IsSingleImpactCurve (meridianCurve u₀ u₁ v₀) 0 1 (u₀, v₀) (u₁, v₁) ∧
      ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ), S.IsSingleImpactCurve γ a b (u₀, v₀) (u₁, v₁) →
        S.resistanceParametric (meridianCurve u₀ u₁ v₀) 0 1 ≤ S.resistanceParametric γ a b :=
  ⟨S.isSingleImpactCurve_meridianCurve hu₀ hu₁ hv, fun _ _ _ hγ ↦ by
    rw [S.resistanceParametric_meridianCurve]; exact S.resistanceParametric_nonneg hγ⟩

/-- Upper bound `S.resistanceParametric γ a b ≤ v₁ - v₀` for any single-impact curve connecting
`(u₀, v₀)` to `(u₁, v₁)`. -/
theorem resistanceParametric_le_sub_snd {γ : ℝ → ℝ × ℝ} {a b u₀ u₁ v₀ v₁ : ℝ}
    (hγ : S.IsSingleImpactCurve γ a b (u₀, v₀) (u₁, v₁)) :
    S.resistanceParametric γ a b ≤ v₁ - v₀ := by
  obtain ⟨hint, hae⟩ := S.intervalIntegrable_paramLagrangian_of_isSingleImpactCurve hγ
  obtain ⟨hab, hpw, hγa, hγb, -, -⟩ := S.isSingleImpactCurve_iff.mp hγ
  have hsnd_pw := contDiff_snd.contDiffOn.comp_isPiecewiseC1On hpw (mapsTo_univ _ _)
  calc S.resistanceParametric γ a b
      ≤ ∫ t in a..b, deriv (Prod.snd ∘ γ) t := by
        rw [S.resistanceParametric_def, intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_of_le hab]
        exact setIntegral_mono_ae_restrict hint.1 hsnd_pw.intervalIntegrable_deriv.1
          (hae.mono fun _ ht ↦ ht.2)
    _ = (Prod.snd ∘ γ) b - (Prod.snd ∘ γ) a := IsPiecewiseC1On.integral_deriv_eq_sub hab hsnd_pw
    _ = v₁ - v₀ := by simp [Function.comp_apply, hγa, hγb]

/-- `parallelCurve u₀` is a single-impact curve connecting `(u₀, v₀)` to `(u₁, v₁)` when
`u₀ = u₁` and `v₀ ≤ v₁`. -/
theorem isSingleImpactCurve_parallelCurve {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u₀ = u₁) (hv : v₀ ≤ v₁) :
    S.IsSingleImpactCurve (parallelCurve u₀) v₀ v₁ (u₀, v₀) (u₁, v₁) := by
  refine S.isSingleImpactCurve_iff.mpr ⟨hv, TauCeti.IsPiecewiseC1On.of_contDiffOn
    (contDiff_const.prodMk contDiff_id).contDiffOn, by simp, by simp [hu], fun _ _ ↦ hu₀,
    fun _ _ _ ↦ ?_⟩
  have hsnd : Prod.snd ∘ parallelCurve u₀ = id := rfl; simp [hsnd]

/-- **Global maximization by parallels.** When `u₀ = u₁` in `S.radialDomain` and `v₀ ≤ v₁`, the
parallel segment `parallelCurve u₀` on `[v₀, v₁]` is a single-impact curve connecting `(u₀, v₀)`
to `(u₁, v₁)` and maximizes `S.resistanceParametric` among all single-impact curves joining those
endpoints. -/
theorem parallelCurve_isGlobalMaximizer {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u₀ = u₁) (hv : v₀ ≤ v₁) :
    S.IsSingleImpactCurve (parallelCurve u₀) v₀ v₁ (u₀, v₀) (u₁, v₁) ∧
      ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ), S.IsSingleImpactCurve γ a b (u₀, v₀) (u₁, v₁) →
        S.resistanceParametric γ a b ≤ S.resistanceParametric (parallelCurve u₀) v₀ v₁ :=
  ⟨S.isSingleImpactCurve_parallelCurve hu₀ hu hv, fun _ _ _ hγ ↦ by
    rw [S.resistanceParametric_parallelCurve hu₀]; exact S.resistanceParametric_le_sub_snd hγ⟩

end GeodesicSurface

end MeridiansAndParallels

namespace GeodesicSurface

/-! ### Non-tangency to meridians and reduction to graph extremals -/

section GraphExtremals

variable (S : GeodesicSurface)

/-- **Non-tangency to meridians.** If a parametric extremal `γ` on `[a, b]` has `v'(t₀) = 0` at
some point `t₀ ∈ [a, b]`, then `v'(t) = 0` and `(γ t).2 = (γ a).2` for every `t ∈ [a, b]`. -/
theorem eq_meridian_of_exists_derivWithin_snd_eq_zero {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hext : S.IsParametricExtremal γ a b)
    (ht₀ : ∃ t₀ ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t₀ = 0) :
    (∀ t ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t = 0) ∧
      (∀ t ∈ Icc a b, (γ t).2 = (γ a).2) := by
  obtain ⟨C, hC⟩ := S.exists_conservation_const hext
  obtain ⟨t₀, ht₀_mem, hvt₀⟩ := ht₀
  have hC0 : C = 0 := by have h := hC t₀ ht₀_mem; rw [hvt₀] at h; simpa using h.symm
  have hv_all : ∀ t ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t = 0 := fun t ht ↦ by
    have h := (hC t ht).trans hC0
    have hDpos := hext.1.2.2.2 t ht
    have h3pos : 0 < 3 * (derivWithin (Prod.fst ∘ γ) (Icc a b) t) ^ 2 +
        (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 * (S.warping (γ t).1) ^ 2 := by
      linarith [sq_nonneg (derivWithin (Prod.fst ∘ γ) (Icc a b) t)]
    have hnum := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hDpos.ne')
    exact sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right h3pos.ne')).resolve_right
        (S.warping_sq_pos (hext.1.2.2.1 t ht)).ne')
  obtain ⟨_, _, _, hdv, _, _⟩ := S.regularCurve_derivWithin_props hext.1
  exact ⟨hv_all, eq_const_of_derivWithin_eq_zero hext.1.1
    (fun t ht ↦ (hdv t ht).differentiableWithinAt) hv_all⟩

/-- Smooth Euler–Lagrange extremal `u : ℝ → ℝ` of the graph resistance functional `S.resistance`
on `[v₀, v₁]`. -/
def IsGraphExtremal (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  v₀ < v₁ ∧ ContDiffOn ℝ 2 u (Icc v₀ v₁) ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
    ∀ v ∈ Icc v₀ v₁,
      deriv (fun x ↦ S.graphLagrangian x (derivWithin u (Icc v₀ v₁) v)) (u v) -
        derivWithin (fun s ↦ deriv (fun p ↦ S.graphLagrangian (u s) p)
          (derivWithin u (Icc v₀ v₁) s)) (Icc v₀ v₁) v = 0
theorem isGraphExtremal_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.IsGraphExtremal u v₀ v₁ =
    (v₀ < v₁ ∧ ContDiffOn ℝ 2 u (Icc v₀ v₁) ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
      ∀ v ∈ Icc v₀ v₁,
        deriv (fun x ↦ S.graphLagrangian x (derivWithin u (Icc v₀ v₁) v)) (u v) -
          derivWithin (fun s ↦ deriv (fun p ↦ S.graphLagrangian (u s) p)
            (derivWithin u (Icc v₀ v₁) s)) (Icc v₀ v₁) v = 0) := rfl
@[simp, grind =] theorem isGraphExtremal_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsGraphExtremal u v₀ v₁ ↔
      v₀ < v₁ ∧ ContDiffOn ℝ 2 u (Icc v₀ v₁) ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        ∀ v ∈ Icc v₀ v₁,
          deriv (fun x ↦ S.graphLagrangian x (derivWithin u (Icc v₀ v₁) v)) (u v) -
            derivWithin (fun s ↦ deriv (fun p ↦ S.graphLagrangian (u s) p)
              (derivWithin u (Icc v₀ v₁) s)) (Icc v₀ v₁) v = 0 := Iff.rfl

private lemma graph_regularCurve_and_snd_deriv {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hv₀₁ : v₀ < v₁) (hu : ContDiffOn ℝ 2 u (Icc v₀ v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) :
    S.IsRegularCurve (fun v ↦ (u v, v)) v₀ v₁ ∧
      (∀ v ∈ Icc v₀ v₁, derivWithin (Prod.snd ∘ (fun s ↦ (u s, s))) (Icc v₀ v₁) v = 1) ∧
      (∀ v ∈ Icc v₀ v₁,
        derivWithin (derivWithin (Prod.snd ∘ (fun s ↦ (u s, s))) (Icc v₀ v₁)) (Icc v₀ v₁) v = 0) :=
    by
  have hs := uniqueDiffOn_Icc hv₀₁
  have hfst : Prod.fst ∘ (fun s ↦ (u s, s)) = u := rfl
  have hsnd : Prod.snd ∘ (fun s ↦ (u s, s)) = id := rfl
  have hdv : ∀ v ∈ Icc v₀ v₁, derivWithin (Prod.snd ∘ (fun s ↦ (u s, s))) (Icc v₀ v₁) v = 1 :=
    fun v hv ↦ by rw [hsnd]; exact (hasDerivWithinAt_id v (Icc v₀ v₁)).derivWithin (hs v hv)
  have hdv'' : ∀ v ∈ Icc v₀ v₁,
      derivWithin (derivWithin (Prod.snd ∘ (fun s ↦ (u s, s))) (Icc v₀ v₁)) (Icc v₀ v₁) v = 0 :=
    fun v hv ↦ ((hasDerivWithinAt_const v (Icc v₀ v₁) (1 : ℝ)).congr hdv (hdv v hv)).derivWithin
      (hs v hv)
  refine ⟨⟨hv₀₁, hu.prodMk contDiffOn_id, hdom, fun v hv ↦ ?_⟩, hdv, hdv''⟩
  rw [hfst, hdv v hv, one_pow, one_mul]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (S.warping_sq_pos (hdom v hv))

/-- **Equivalence between graph extremals and parametric graph extremals.** A profile `u` satisfies
`S.IsGraphExtremal u v₀ v₁` if and only if its coordinate graph `v ↦ (u v, v)` satisfies
`S.IsParametricExtremal (fun v ↦ (u v, v)) v₀ v₁`. -/
theorem isGraphExtremal_iff_isParametricExtremal {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsGraphExtremal u v₀ v₁ ↔ S.IsParametricExtremal (fun v ↦ (u v, v)) v₀ v₁ := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (u s, s)
  have hparam_one : ∀ x p : ℝ, S.paramLagrangian x p 1 = S.graphLagrangian x p := fun x p ↦ by simp
  have hfst : Prod.fst ∘ γ = u := rfl
  have hcongr_el : ∀ (hv₀₁ : v₀ < v₁) (hu : ContDiffOn ℝ 2 u (Icc v₀ v₁))
      (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain), ∀ v ∈ Icc v₀ v₁,
      deriv (fun x ↦ S.paramLagrangian x (derivWithin (Prod.fst ∘ γ) (Icc v₀ v₁) v)
        (derivWithin (Prod.snd ∘ γ) (Icc v₀ v₁) v)) (u v) -
      derivWithin (fun s ↦ deriv (fun p ↦ S.paramLagrangian (u s) p
        (derivWithin (Prod.snd ∘ γ) (Icc v₀ v₁) s)) (derivWithin (Prod.fst ∘ γ) (Icc v₀ v₁) s))
        (Icc v₀ v₁) v =
      deriv (fun x ↦ S.graphLagrangian x (derivWithin u (Icc v₀ v₁) v)) (u v) -
        derivWithin (fun s ↦ deriv (fun p ↦ S.graphLagrangian (u s) p)
          (derivWithin u (Icc v₀ v₁) s)) (Icc v₀ v₁) v := by
    intro hv₀₁ hu hdom v hv
    obtain ⟨_, hdv, _⟩ := S.graph_regularCurve_and_snd_deriv hv₀₁ hu hdom
    have hcongr : EqOn (fun s ↦ deriv (fun p ↦ S.paramLagrangian (u s) p
        (derivWithin (Prod.snd ∘ γ) (Icc v₀ v₁) s)) (derivWithin u (Icc v₀ v₁) s))
      (fun s ↦ deriv (fun p ↦ S.graphLagrangian (u s) p) (derivWithin u (Icc v₀ v₁) s))
      (Icc v₀ v₁) := fun s hs_mem ↦ by dsimp only [γ]; rw [hdv s hs_mem]; simp_rw [hparam_one]
    dsimp only [γ]; rw [hfst, hdv v hv, derivWithin_congr hcongr (hcongr hv)]; simp_rw [hparam_one]
  refine ⟨fun ⟨hv₀₁, hu, hdom, hel⟩ ↦ ?_, fun ⟨⟨hv₀₁, hγ, hdom, _⟩, hel1, _⟩ ↦
    ⟨hv₀₁, hγ.fst, hdom, fun v hv ↦ (hcongr_el hv₀₁ hγ.fst hdom v hv).symm.trans (hel1 v hv)⟩⟩
  obtain ⟨hreg, hdv, _⟩ := S.graph_regularCurve_and_snd_deriv hv₀₁ hu hdom
  obtain ⟨hid1, hid2⟩ := S.hasDerivWithinAt_eulerLagrange_momentum hreg
  have hs := uniqueDiffOn_Icc hv₀₁
  have hel1 := fun v hv ↦ (hcongr_el hv₀₁ hu hdom v hv).trans (hel v hv)
  refine ⟨hreg, hel1, fun v hv ↦ ?_⟩
  rw [(hid2 v hv).derivWithin (hs v hv)]
  have h1 := (hid1 v hv).symm.trans (hel1 v hv)
  rw [hdv v hv] at h1 ⊢; linear_combination derivWithin (Prod.fst ∘ γ) (Icc v₀ v₁) v * h1

/-- **Factored Euler–Lagrange equation for graph profiles.** A function `u` on `[v₀, v₁]` satisfies
`S.IsGraphExtremal u v₀ v₁` if and only if `v₀ < v₁`, `u` is `C²` on `[v₀, v₁]`, `u` maps
`[v₀, v₁]` into `S.radialDomain`, and `(f(u)^2 - 3 u'^2) (f(u) u'' - f'(u) u'^2) = 0` holds
everywhere on `[v₀, v₁]`. -/
theorem isGraphExtremal_iff_factored {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsGraphExtremal u v₀ v₁ ↔
      v₀ < v₁ ∧ ContDiffOn ℝ 2 u (Icc v₀ v₁) ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        ∀ v ∈ Icc v₀ v₁,
          ((S.warping (u v)) ^ 2 - 3 * (derivWithin u (Icc v₀ v₁) v) ^ 2) *
            (S.warping (u v) * derivWithin (derivWithin u (Icc v₀ v₁)) (Icc v₀ v₁) v -
              deriv S.warping (u v) * (derivWithin u (Icc v₀ v₁) v) ^ 2) = 0 := by
  refine S.isGraphExtremal_iff_isParametricExtremal.trans
    (S.isParametricExtremal_iff_factored.trans ?_)
  have hfst : Prod.fst ∘ (fun s ↦ (u s, s)) = u := rfl
  refine ⟨fun ⟨⟨hv₀₁, hγ, hdom, _⟩, hf1, _⟩ ↦ ?_, fun ⟨hv₀₁, hu, hdom, hfac⟩ ↦ ?_⟩
  · obtain ⟨_, hdv, hdv''⟩ := S.graph_regularCurve_and_snd_deriv hv₀₁ hγ.fst hdom
    refine ⟨hv₀₁, hγ.fst, hdom, fun v hv ↦ ?_⟩
    have h := hf1 v hv; rw [hfst, hdv v hv, hdv'' v hv] at h; linear_combination -h
  · obtain ⟨hreg, hdv, hdv''⟩ := S.graph_regularCurve_and_snd_deriv hv₀₁ hu hdom
    refine ⟨hreg, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hfst, hdv v hv, hdv'' v hv]; linear_combination -(hfac v hv)
    · rw [hfst, hdv v hv, hdv'' v hv]
      linear_combination -(derivWithin u (Icc v₀ v₁) v * hfac v hv)

private lemma graph_secondFactor_eq_zero_of_const_slope {u : ℝ → ℝ} {v₀ v₁ k : ℝ}
    (hv₀₁ : v₀ < v₁) (hu : ContDiffOn ℝ 2 u (Icc v₀ v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) v = k * S.warping (u v)) :
    ∀ v ∈ Icc v₀ v₁, S.warping (u v) * derivWithin (derivWithin u (Icc v₀ v₁)) (Icc v₀ v₁) v -
      deriv S.warping (u v) * (derivWithin u (Icc v₀ v₁) v) ^ 2 = 0 := by
  have hs := uniqueDiffOn_Icc hv₀₁
  intro v hv
  have hdu := (hu.differentiableOn (by norm_num) v hv).hasDerivWithinAt
  have hdfu :=
    ((S.differentiableAt_warping (hdom v hv)).hasDerivAt.comp_hasDerivWithinAt v hdu).const_mul k
  rw [(hdfu.congr hk (hk v hv)).derivWithin (hs v hv), hk v hv]; ring

/-- **Constant-slope (loxodrome) characterization of graph extremals.** A profile `u` satisfies
`S.IsGraphExtremal u v₀ v₁` if and only if `v₀ < v₁`, `u` is `C²` on `[v₀, v₁]`, `u` stays in
`S.radialDomain`, and there exists `k : ℝ` with `u'(v) = k f(u(v))` for all `v ∈ [v₀, v₁]`. -/
theorem isGraphExtremal_iff_const_slope {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsGraphExtremal u v₀ v₁ ↔
      v₀ < v₁ ∧ ContDiffOn ℝ 2 u (Icc v₀ v₁) ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        ∃ k : ℝ, ∀ v ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) v = k * S.warping (u v) := by
  rw [S.isGraphExtremal_iff_factored]
  refine ⟨fun ⟨hv₀₁, hu, hdom, hfac⟩ ↦ ⟨hv₀₁, hu, hdom, ?_⟩,
    fun ⟨hv₀₁, hu, hdom, k, hk⟩ ↦ ⟨hv₀₁, hu, hdom, fun v hv ↦ ?_⟩⟩
  · have hs := uniqueDiffOn_Icc hv₀₁
    have hu' := hu.derivWithin hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    let g : ℝ → ℝ := fun v ↦ derivWithin u (Icc v₀ v₁) v / S.warping (u v)
    have hdg : ∀ v ∈ Icc v₀ v₁, HasDerivWithinAt g
        ((S.warping (u v) * derivWithin (derivWithin u (Icc v₀ v₁)) (Icc v₀ v₁) v -
            deriv S.warping (u v) * (derivWithin u (Icc v₀ v₁) v) ^ 2) /
          (S.warping (u v)) ^ 2) (Icc v₀ v₁) v := fun v hv ↦ by
      have hdu := (hu.differentiableOn (by norm_num) v hv).hasDerivWithinAt
      have hdu' := (hu'.differentiableOn one_ne_zero v hv).hasDerivWithinAt
      have hdfu := (S.differentiableAt_warping (hdom v hv)).hasDerivAt.comp_hasDerivWithinAt v hdu
      exact (hdu'.div hdfu (S.warping_ne_zero (hdom v hv))).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)
    have hdH : ∀ v ∈ Icc v₀ v₁, HasDerivWithinAt (fun s ↦ g s - (g s) ^ 3) 0 (Icc v₀ v₁) v :=
      fun v hv ↦ by
        refine ((hdg v hv).sub ((hdg v hv).pow 3)).congr_deriv ?_
        have hf := S.warping_ne_zero (hdom v hv)
        dsimp only [g]; push_cast; field_simp [hf]; linear_combination hfac v hv
    have hH := eq_const_of_derivWithin_eq_zero hv₀₁
      (fun v hv ↦ (hdH v hv).differentiableWithinAt)
      (fun v hv ↦ (hdH v hv).derivWithin (hs v hv))
    have hg_const := const_of_sub_cube_const (fun v hv ↦ (hdg v hv).continuousWithinAt) hH
    exact ⟨g v₀, fun v hv ↦ (div_eq_iff (S.warping_ne_zero (hdom v hv))).mp (hg_const v hv)⟩
  · rw [S.graph_secondFactor_eq_zero_of_const_slope hv₀₁ hu hdom hk v hv, mul_zero]

private lemma isGraphExtremal_and_secondFactor_of_hasDerivAt {u : ℝ → ℝ} {v₀ v₁ : ℝ} (k : ℝ)
    (hv₀₁ : v₀ < v₁) (hu : ContDiffOn ℝ 2 u (Icc v₀ v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hd : ∀ v ∈ Icc v₀ v₁, HasDerivAt u (k * S.warping (u v)) v) :
    S.IsGraphExtremal u v₀ v₁ ∧ ∀ v ∈ Icc v₀ v₁,
      S.warping (u v) * derivWithin (derivWithin u (Icc v₀ v₁)) (Icc v₀ v₁) v -
        deriv S.warping (u v) * (derivWithin u (Icc v₀ v₁) v) ^ 2 = 0 := by
  have hs := uniqueDiffOn_Icc hv₀₁
  have hk : ∀ v ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) v = k * S.warping (u v) :=
    fun v hv ↦ (hd v hv).hasDerivWithinAt.derivWithin (hs v hv)
  exact ⟨S.isGraphExtremal_iff_const_slope.mpr ⟨hv₀₁, hu, hdom, k, hk⟩,
    S.graph_secondFactor_eq_zero_of_const_slope hv₀₁ hu hdom hk⟩

/-- Every smooth `GeodesicSurface.loxodromeProfile` connecting `(u₀, v₀)` to `(u₁, v₁)` (`u₀ ≤ u₁`
in `S.radialDomain`, `v₀ < v₁`) satisfies `S.IsGraphExtremal`. -/
theorem isGraphExtremal_loxodromeProfile {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) :
    S.IsGraphExtremal (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨-, hdom, -⟩ :=
    S.mem_admissibleMonotone_iff.mp (S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu₀₁ hv₀₁)
  exact (S.isGraphExtremal_and_secondFactor_of_hasDerivAt (S.radialDistance u₀ u₁ / (v₁ - v₀))
    hv₀₁ ((S.contDiffOn_loxodromeProfile hu₀ hu₁ hu₀₁ hv₀₁).of_le h2le) hdom
    (fun _ hv ↦ S.hasDerivAt_loxodromeProfile hu₀ hu₁ hu₀₁ hv₀₁ hv)).1

end GraphExtremals

/-! ### Loxodromes, constant meridian angle, and critical `π / 3` extremals -/

section LoxodromeClassification

variable (S : GeodesicSurface)

/-- **Loxodrome ODE characterization of the second Euler–Lagrange factor.** For a regular curve `γ`
on `[a, b]` with nowhere-vanishing angular velocity `v'(t) ≠ 0`, the second Euler–Lagrange factor
`f(u) u'' - (f(u) u' / v') v'' - f'(u) u'^2 = 0` holds identically on `[a, b]` if and only if
`u'(t) = k v'(t) f(u(t))` on `[a, b]` for some real constant `k : ℝ`. -/
theorem secondFactor_eq_zero_iff_const_slope {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hreg : S.IsRegularCurve γ a b)
    (hv' : ∀ t ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t ≠ 0) :
    let u := Prod.fst ∘ γ; let v := Prod.snd ∘ γ
    let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
    let u'' := derivWithin u' (Icc a b); let v'' := derivWithin v' (Icc a b)
    (∀ t ∈ Icc a b, S.warping (u t) * u'' t - (S.warping (u t) * u' t / v' t) * v'' t -
        deriv S.warping (u t) * (u' t) ^ 2 = 0) ↔
      ∃ k : ℝ, ∀ t ∈ Icc a b, u' t = k * v' t * S.warping (u t) := by
  dsimp only
  obtain ⟨_, _, hdu, _, hdu', hdv'⟩ := S.regularCurve_derivWithin_props hreg
  obtain ⟨hab, _, hdom, -⟩ := hreg
  have hs := uniqueDiffOn_Icc hab
  let u' := derivWithin (Prod.fst ∘ γ) (Icc a b)
  let v' := derivWithin (Prod.snd ∘ γ) (Icc a b)
  let φ : ℝ → ℝ := fun t ↦ u' t / (v' t * S.warping (γ t).1)
  have hdφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ
      (v' t * (S.warping (γ t).1 * derivWithin u' (Icc a b) t -
          (S.warping (γ t).1 * u' t / v' t) * derivWithin v' (Icc a b) t -
          deriv S.warping (γ t).1 * (u' t) ^ 2) /
        (v' t * S.warping (γ t).1) ^ 2) (Icc a b) t := fun t ht ↦ by
    have hdfu := (S.differentiableAt_warping (hdom t ht)).hasDerivAt.comp_hasDerivWithinAt t
      (hdu t ht)
    have hden_ne := mul_ne_zero (hv' t ht) (S.warping_ne_zero (hdom t ht))
    refine ((hdu' t ht).div ((hdv' t ht).mul hdfu) hden_ne).congr_deriv ?_
    have hvne := hv' t ht; have hfne := S.warping_ne_zero (hdom t ht)
    dsimp only [u', v', Pi.mul_apply, Function.comp_apply]; field_simp [hvne, hfne]; ring
  refine ⟨fun hode ↦ ?_, fun ⟨k, hk⟩ t ht ↦ ?_⟩
  · have hφ := eq_const_of_derivWithin_eq_zero hab (fun t ht ↦ (hdφ t ht).differentiableWithinAt)
      fun t ht ↦ by
        rw [(hdφ t ht).derivWithin (hs t ht)]
        have h0 : S.warping (γ t).1 * derivWithin u' (Icc a b) t -
            S.warping (γ t).1 * u' t / v' t * derivWithin v' (Icc a b) t -
            deriv S.warping (γ t).1 * (u' t) ^ 2 = 0 := hode t ht
        rw [h0, mul_zero, zero_div]
    refine ⟨φ a, fun t ht ↦ ?_⟩
    have h := (div_eq_iff (mul_ne_zero (hv' t ht) (S.warping_ne_zero (hdom t ht)))).mp (hφ t ht)
    dsimp only [Function.comp_apply]; linear_combination h
  · have hφ_eq : EqOn φ (fun _ ↦ k) (Icc a b) := fun s hs_mem ↦ by
      dsimp only [φ]
      have hks : u' s = k * v' s * S.warping (γ s).1 := hk s hs_mem
      rw [hks, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (hv' s hs_mem) (S.warping_ne_zero (hdom s hs_mem)))]
    have hd0 := ((hasDerivWithinAt_const t (Icc a b) k).congr hφ_eq (hφ_eq ht)).derivWithin
      (hs t ht)
    have h := ((hdφ t ht).derivWithin (hs t ht)).symm.trans hd0
    have hden_ne := pow_ne_zero 2 (mul_ne_zero (hv' t ht) (S.warping_ne_zero (hdom t ht)))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden_ne)).resolve_left (hv' t ht)

/-- Along a loxodrome `u'(t) = k v'(t) f(u(t))` on `[a, b]` (`a ≤ b`) with `v'(t) ≠ 0`, the slope
parameter `k` is strictly positive iff `0 < u'(t) * v'(t)` at some `t ∈ [a, b]`. -/
theorem pos_slope_iff_exists_deriv_mul_pos {γ : ℝ → ℝ × ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hdom : ∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain)
    (hv' : ∀ t ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t ≠ 0)
    (hk : ∀ t ∈ Icc a b, derivWithin (Prod.fst ∘ γ) (Icc a b) t =
      k * derivWithin (Prod.snd ∘ γ) (Icc a b) t * S.warping (γ t).1) :
    0 < k ↔ ∃ t ∈ Icc a b,
      0 < derivWithin (Prod.fst ∘ γ) (Icc a b) t * derivWithin (Prod.snd ∘ γ) (Icc a b) t := by
  refine ⟨fun hk_pos ↦ ⟨a, ⟨le_rfl, hab⟩, ?_⟩, fun ⟨t, ht, hpos⟩ ↦ ?_⟩
  · rw [hk a ⟨le_rfl, hab⟩]
    have hfac := mul_pos (sq_pos_of_ne_zero (hv' a ⟨le_rfl, hab⟩))
      (S.warping_pos _ (hdom a ⟨le_rfl, hab⟩))
    nlinarith [mul_pos hk_pos hfac]
  · rw [hk t ht] at hpos
    have hfac := mul_pos (sq_pos_of_ne_zero (hv' t ht)) (S.warping_pos _ (hdom t ht))
    exact (mul_pos_iff_of_pos_right hfac).mp (by linarith)

/-- Along a loxodrome `u'(t) = k v'(t) f(u(t))` on `[a, b]` (`a ≤ b`) with `v'(t) ≠ 0`, the slope
parameter `k` is strictly positive iff `0 < u'(t) * v'(t)` for all `t ∈ [a, b]`. -/
theorem pos_slope_iff_forall_deriv_mul_pos {γ : ℝ → ℝ × ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hdom : ∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain)
    (hv' : ∀ t ∈ Icc a b, derivWithin (Prod.snd ∘ γ) (Icc a b) t ≠ 0)
    (hk : ∀ t ∈ Icc a b, derivWithin (Prod.fst ∘ γ) (Icc a b) t =
      k * derivWithin (Prod.snd ∘ γ) (Icc a b) t * S.warping (γ t).1) :
    0 < k ↔ ∀ t ∈ Icc a b,
      0 < derivWithin (Prod.fst ∘ γ) (Icc a b) t * derivWithin (Prod.snd ∘ γ) (Icc a b) t := by
  refine ⟨fun hk_pos t ht ↦ ?_, fun hall ↦
    (S.pos_slope_iff_exists_deriv_mul_pos hab hdom hv' hk).mpr
      ⟨a, ⟨le_rfl, hab⟩, hall a ⟨le_rfl, hab⟩⟩⟩
  rw [hk t ht]
  have hfac := mul_pos (sq_pos_of_ne_zero (hv' t ht)) (S.warping_pos _ (hdom t ht))
  nlinarith [mul_pos hk_pos hfac]

/-- **Constant meridian-angle cosine (`v' > 0`).** When `u' = k v' f(u)` with `u ∈ S.radialDomain`
and `0 < v'`, the meridian angle cosine `⟨(u', v'), (1, 0)⟩_u / ‖(u', v')‖_u` equals
`k / √(1 + k^2)`. -/
theorem meridianCos_of_const_slope {u u' v' k : ℝ} (hu : u ∈ S.radialDomain) (hv' : 0 < v')
    (hslope : u' = k * v' * S.warping u) :
    S.metricInner u (u', v') (1, 0) / S.metricNorm u (u', v') = k / √(1 + k ^ 2) := by
  have hf := S.warping_pos u hu
  have hvf : 0 < v' * S.warping u := mul_pos hv' hf
  rw [S.metricInner_apply, S.metricNorm_apply, hslope]
  have hsq : (k * v' * S.warping u) ^ 2 + (S.warping u) ^ 2 * v' ^ 2 =
      (v' * S.warping u) ^ 2 * (1 + k ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvf.le]
  have hvne := hv'.ne'
  have hfne := hf.ne'
  have h1k : √(1 + k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hvne, hfne, h1k]; ring

/-- **Constant unoriented meridian-angle cosine (`v' ≠ 0`).** When `u' = k v' f(u)` with
`u ∈ S.radialDomain` and `v' ≠ 0`, `|⟨(u', v'), (1, 0)⟩_u| / ‖(u', v')‖_u = |k| / √(1 + k^2)`. -/
theorem abs_meridianCos_of_const_slope {u u' v' k : ℝ} (hu : u ∈ S.radialDomain) (hv' : v' ≠ 0)
    (hslope : u' = k * v' * S.warping u) :
    |S.metricInner u (u', v') (1, 0)| / S.metricNorm u (u', v') = |k| / √(1 + k ^ 2) := by
  have hvf_ne : |v' * S.warping u| ≠ 0 :=
    abs_ne_zero.mpr (mul_ne_zero hv' (S.warping_ne_zero hu))
  rw [S.metricInner_apply, S.metricNorm_apply, hslope]
  have hnum : |k * v' * S.warping u * 1 + (S.warping u) ^ 2 * v' * 0| =
      |k| * |v' * S.warping u| := by rw [mul_zero, add_zero, mul_one, mul_assoc, abs_mul]
  have hsq : (k * v' * S.warping u) ^ 2 + (S.warping u) ^ 2 * v' ^ 2 =
      (v' * S.warping u) ^ 2 * (1 + k ^ 2) := by ring
  rw [hnum, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have h1k : √(1 + k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hvf_ne, h1k]

/-- **Resistance of a loxodrome profile.** Any `C¹` profile `u` on `[v₀, v₁]` (`v₀ ≤ v₁`) in
`S.radialDomain` satisfying `u'(v) = k f(u(v))` has total resistance `(v₁ - v₀) / (1 + k^2)`. -/
theorem resistance_of_const_slope {u : ℝ → ℝ} {v₀ v₁ k : ℝ} (hv : v₀ ≤ v₁)
    (hu : ContDiffOn ℝ 1 u (Icc v₀ v₁)) (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) v = k * S.warping (u v)) :
    S.resistance u v₀ v₁ = (v₁ - v₀) / (1 + k ^ 2) := by
  have hu₀ : u v₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv⟩
  have hpw : TauCeti.IsPiecewiseC1On u v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv])
  rw [S.resistance_eq_potential_integral hv hpw hu₀ hdom]
  have hae : ∀ᵐ v ∂volume.restrict (uIoc v₀ v₁),
      1 / (1 + (deriv (S.radialPotential (u v₀) ∘ u) v) ^ 2) = 1 / (1 + k ^ 2) := by
    rw [uIoc_of_le hv]; refine ae_restrict_Ioc_of_off_finset' ∅ fun v hv_mem ↦ ?_
    have hv_Icc := Ioo_subset_Icc_self hv_mem.1
    have hd := (hu.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hv_mem.1.1 hv_mem.1.2)
    rw [S.deriv_radialPotential_comp hu₀ (hdom v hv_Icc) hd,
      ← derivWithin_of_mem_nhds (Icc_mem_nhds hv_mem.1.1 hv_mem.1.2), hk v hv_Icc,
      mul_div_cancel_right₀ _ (S.warping_ne_zero (hdom v hv_Icc))]
  rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const,
    smul_eq_mul, mul_one_div]

/-- **Classification of extremals from the first Euler–Lagrange factor
(`3 u'^2 - f(u)^2 v'^2 = 0`).** Any regular curve `γ` on `[a, b]` satisfying
`3 u'^2 - f(u)^2 v'^2 = 0` everywhere on `[a, b]` is a parametric extremal, is a loxodrome of
constant slope `k = 1 / √3` or `k = -1 / √3`, and forms a constant unoriented meridian angle
`π / 3`. -/
theorem firstFactor_eq_zero_extremal_and_angle {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hreg : S.IsRegularCurve γ a b)
    (hfirst : ∀ t ∈ Icc a b,
      3 * (derivWithin (Prod.fst ∘ γ) (Icc a b) t) ^ 2 -
        (S.warping (γ t).1) ^ 2 * (derivWithin (Prod.snd ∘ γ) (Icc a b) t) ^ 2 = 0) :
    let u := Prod.fst ∘ γ; let v := Prod.snd ∘ γ
    let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
    S.IsParametricExtremal γ a b ∧
      ((∀ t ∈ Icc a b, u' t = (1 / √3) * v' t * S.warping (u t)) ∨
        (∀ t ∈ Icc a b, u' t = -(1 / √3) * v' t * S.warping (u t))) ∧
      (∀ t ∈ Icc a b,
        Real.arccos (|S.metricInner (u t) (u' t, v' t) (1, 0)| /
          S.metricNorm (u t) (u' t, v' t)) = Real.pi / 3) := by
  dsimp only
  obtain ⟨hu'_cd, hv'_cd, _, _, _, _⟩ := S.regularCurve_derivWithin_props hreg
  obtain ⟨hab, hγ, hdom, hspeed⟩ := hreg
  let u' := derivWithin (Prod.fst ∘ γ) (Icc a b)
  let v' := derivWithin (Prod.snd ∘ γ) (Icc a b)
  have hext : S.IsParametricExtremal γ a b := by
    refine S.isParametricExtremal_iff_factored.mpr ⟨⟨hab, hγ, hdom, hspeed⟩,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h := hfirst t ht; dsimp only [Function.comp_apply]; linear_combination
        (v' t) ^ 2 * h * (S.warping (γ t).1 * v' t * derivWithin u' (Icc a b) t -
          S.warping (γ t).1 * u' t * derivWithin v' (Icc a b) t -
          deriv S.warping (γ t).1 * (u' t) ^ 2 * v' t)
    · have h := hfirst t ht; dsimp only [Function.comp_apply]; linear_combination
        u' t * v' t * h * (S.warping (γ t).1 * v' t * derivWithin u' (Icc a b) t -
          S.warping (γ t).1 * u' t * derivWithin v' (Icc a b) t -
          deriv S.warping (γ t).1 * (u' t) ^ 2 * v' t)
  have hu_pos : ∀ t ∈ Icc a b, 0 < (u' t) ^ 2 := fun t ht ↦ by linarith [hfirst t ht, hspeed t ht]
  have hv_ne : ∀ t ∈ Icc a b, v' t ≠ 0 := fun t ht hv0 ↦ by
    have h1 := hfirst t ht; have hu2 := hu_pos t ht
    change 3 * (u' t) ^ 2 - (S.warping (γ t).1) ^ 2 * (v' t) ^ 2 = 0 at h1
    rw [hv0] at h1; linarith
  let ψ : ℝ → ℝ := fun t ↦ √3 * u' t / (v' t * S.warping (γ t).1)
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (continuousOn_const.mul hu'_cd.continuousOn).div
      (hv'_cd.continuousOn.mul (S.contDiffOn_warping.continuousOn.comp hγ.fst.continuousOn hdom))
      fun t ht ↦ mul_ne_zero (hv_ne t ht) (S.warping_ne_zero (hdom t ht))
  have hψ_sq : ∀ t ∈ Icc a b, (ψ t) ^ 2 = 1 := fun t ht ↦ by
    dsimp only [ψ]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero (hv_ne t ht) (S.warping_ne_zero (hdom t ht))))]
    linear_combination hfirst t ht
  have hs3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbranches : (∀ t ∈ Icc a b, u' t = (1 / √3) * v' t * S.warping ((Prod.fst ∘ γ) t)) ∨
      (∀ t ∈ Icc a b, u' t = -(1 / √3) * v' t * S.warping ((Prod.fst ∘ γ) t)) := by
    rcases eq_one_or_eq_neg_one_of_sq_eq_one hab hψ_cont hψ_sq with h1 | h1
    · left; intro t ht
      have hm := (div_eq_iff (mul_ne_zero (hv_ne t ht) (S.warping_ne_zero (hdom t ht)))).mp
        (h1 t ht)
      dsimp only [Function.comp_apply]; field_simp [hs3] at hm ⊢; linarith
    · right; intro t ht
      have hm := (div_eq_iff (mul_ne_zero (hv_ne t ht) (S.warping_ne_zero (hdom t ht)))).mp
        (h1 t ht)
      dsimp only [Function.comp_apply]; field_simp [hs3] at hm ⊢; linarith
  refine ⟨hext, hbranches, fun t ht ↦ ?_⟩
  have hcos : |S.metricInner ((Prod.fst ∘ γ) t) (u' t, v' t) (1, 0)| /
      S.metricNorm ((Prod.fst ∘ γ) t) (u' t, v' t) = 1 / 2 := by
    rw [S.metricInner_apply, S.metricNorm_apply]
    have hnorm : (u' t) ^ 2 + (S.warping ((Prod.fst ∘ γ) t)) ^ 2 * (v' t) ^ 2 =
        (2 * |u' t|) ^ 2 := by
      have h1 := hfirst t ht; dsimp only [Function.comp_apply]; rw [mul_pow, sq_abs]; linarith
    have habs_ne : |u' t| ≠ 0 := abs_ne_zero.mpr (sq_pos_iff.mp (hu_pos t ht))
    rw [mul_zero, add_zero, mul_one, hnorm, Real.sqrt_sq (by positivity)]; field_simp [habs_ne]
  rw [hcos]
  exact Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
    Real.cos_pi_div_three.symm

/-- **Oriented meridian angle `π / 3` for positive-slope first-factor extremals.** At any point
`t ∈ [a, b]` of a regular curve satisfying `3 u'^2 - f(u)^2 v'^2 = 0` where `0 < u'(t)`, the
oriented meridian angle `arccos (⟨(u', v'), (1, 0)⟩_u / ‖(u', v')‖_u)` equals `π / 3`. -/
theorem arccos_meridianCos_of_firstFactor_eq_zero_of_pos {γ : ℝ → ℝ × ℝ} {a b t : ℝ}
    (hreg : S.IsRegularCurve γ a b)
    (hfirst : ∀ s ∈ Icc a b,
      3 * (derivWithin (Prod.fst ∘ γ) (Icc a b) s) ^ 2 -
        (S.warping (γ s).1) ^ 2 * (derivWithin (Prod.snd ∘ γ) (Icc a b) s) ^ 2 = 0)
    (ht : t ∈ Icc a b) (hu' : 0 < derivWithin (Prod.fst ∘ γ) (Icc a b) t) :
    Real.arccos
      (S.metricInner (γ t).1
        (derivWithin (Prod.fst ∘ γ) (Icc a b) t, derivWithin (Prod.snd ∘ γ) (Icc a b) t) (1, 0) /
        S.metricNorm (γ t).1
          (derivWithin (Prod.fst ∘ γ) (Icc a b) t, derivWithin (Prod.snd ∘ γ) (Icc a b) t)) =
      Real.pi / 3 := by
  obtain ⟨-, -, hang⟩ := S.firstFactor_eq_zero_extremal_and_angle hreg hfirst
  have habs := hang t ht; dsimp only [Function.comp_apply] at habs
  have hinn : 0 < S.metricInner (γ t).1
      (derivWithin (Prod.fst ∘ γ) (Icc a b) t, derivWithin (Prod.snd ∘ γ) (Icc a b) t) (1, 0) := by
    simpa [S.metricInner_apply] using hu'
  rwa [abs_of_pos hinn] at habs

end LoxodromeClassification

end GeodesicSurface

/-! ### Negative-slope spiral benchmark and explicit space-form loxodromes -/

section SpaceFormLoxodromes

/-- **Negative-slope Euclidean spiral benchmark.** On `euclideanGeodesicSurface`, the profile
`u(v) = exp(-v)` on `[0, 1]` satisfies `IsGraphExtremal` and the second-factor ODE everywhere on
`[0, 1]`, yet admits no positive slope constant `k > 0` with `u'(v) = k f(u(v))`. -/
theorem neg_exp_satisfies_second_factor_no_pos_slope :
    let u : ℝ → ℝ := fun v ↦ Real.exp (-v)
    euclideanGeodesicSurface.IsGraphExtremal u 0 1 ∧
      (∀ v ∈ Icc (0 : ℝ) 1,
        u v * deriv (deriv u) v -
          deriv euclideanGeodesicSurface.warping (u v) * (deriv u v) ^ 2 = 0) ∧
      ¬ ∃ k > 0, ∀ v ∈ Icc (0 : ℝ) 1,
        derivWithin u (Icc 0 1) v = k * euclideanGeodesicSurface.warping (u v) := by
  let u : ℝ → ℝ := fun v ↦ Real.exp (-v)
  have hdu_at : ∀ v : ℝ, HasDerivAt u (-Real.exp (-v)) v := fun v ↦
    ((hasDerivAt_neg v).exp).congr_deriv (by ring)
  have hdu : deriv u = fun v ↦ -Real.exp (-v) := funext fun v ↦ (hdu_at v).deriv
  have hddu : deriv (deriv u) = fun v ↦ Real.exp (-v) := by
    rw [hdu]; exact funext fun v ↦ (((hdu_at v).neg).congr_deriv (by ring)).deriv
  have hs := uniqueDiffOn_Icc zero_lt_one
  refine ⟨?_, fun v _ ↦ ?_, ?_⟩
  · exact (euclideanGeodesicSurface.isGraphExtremal_and_secondFactor_of_hasDerivAt (-1) zero_lt_one
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn (fun v _ ↦ Real.exp_pos (-v))
      fun v _ ↦ (hdu_at v).congr_deriv (by simp)).1
  · rw [hddu, hdu, euclideanGeodesicSurface_warping, deriv_id'']; dsimp only [u]; ring
  · rintro ⟨k, hk_pos, hk⟩
    have h0 := hk 0 ⟨le_rfl, zero_le_one⟩
    rw [(hdu_at 0).hasDerivWithinAt.derivWithin (hs 0 ⟨le_rfl, zero_le_one⟩),
      euclideanGeodesicSurface_warping] at h0
    dsimp only [u] at h0; simp only [neg_zero, Real.exp_zero, mul_one] at h0; linarith

/-- Explicit spherical loxodrome profile `u(v) = 2 arctan(A exp(k v)) - π / 2` on `𝕊²`. -/
def sphereLoxodrome (A k v : ℝ) : ℝ := 2 * Real.arctan (A * Real.exp (k * v)) - Real.pi / 2
theorem sphereLoxodrome_def :
    sphereLoxodrome = fun A k v ↦ 2 * Real.arctan (A * Real.exp (k * v)) - Real.pi / 2 := rfl
@[simp, grind =] theorem sphereLoxodrome_apply (A k v : ℝ) :
    sphereLoxodrome A k v = 2 * Real.arctan (A * Real.exp (k * v)) - Real.pi / 2 := rfl

/-- Explicit Euclidean logarithmic spiral profile `u(v) = A exp(k v)` on `ℝ²` in polar
coordinates. -/
def euclideanSpiral (A k v : ℝ) : ℝ := A * Real.exp (k * v)
theorem euclideanSpiral_def : euclideanSpiral = fun A k v ↦ A * Real.exp (k * v) := rfl
@[simp, grind =] theorem euclideanSpiral_apply (A k v : ℝ) :
    euclideanSpiral A k v = A * Real.exp (k * v) := rfl

/-- Explicit hyperbolic loxodrome profile `u(v) = 2 artanh(A exp(k v))` on `ℍ²`. -/
def hyperbolicLoxodrome (A k v : ℝ) : ℝ := 2 * Real.artanh (A * Real.exp (k * v))
theorem hyperbolicLoxodrome_def :
    hyperbolicLoxodrome = fun A k v ↦ 2 * Real.artanh (A * Real.exp (k * v)) := rfl
@[simp, grind =] theorem hyperbolicLoxodrome_apply (A k v : ℝ) :
    hyperbolicLoxodrome A k v = 2 * Real.artanh (A * Real.exp (k * v)) := rfl

private lemma cos_sphereLoxodrome {x : ℝ} :
    Real.cos (2 * Real.arctan x - Real.pi / 2) = 2 * x / (1 + x ^ 2) := by
  rw [Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsqrt : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  calc 2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))
      = 2 * x / (√(1 + x ^ 2) * √(1 + x ^ 2)) := by ring
    _ = 2 * x / (1 + x ^ 2) := by rw [hsqrt]

/-- **Spherical loxodrome forward theorem.** For `0 < A`, `k : ℝ`, and `v₀ < v₁`,
`sphereLoxodrome A k` satisfies `sphereGeodesicSurface.IsGraphExtremal` and the second-factor ODE
on `[v₀, v₁]`. -/
theorem isGraphExtremal_sphereLoxodrome {A k v₀ v₁ : ℝ} (hA : 0 < A) (hv₀₁ : v₀ < v₁) :
    sphereGeodesicSurface.IsGraphExtremal (sphereLoxodrome A k) v₀ v₁ ∧
      ∀ v ∈ Icc v₀ v₁,
        sphereGeodesicSurface.warping (sphereLoxodrome A k v) *
          derivWithin (derivWithin (sphereLoxodrome A k) (Icc v₀ v₁)) (Icc v₀ v₁) v -
          deriv sphereGeodesicSurface.warping (sphereLoxodrome A k v) *
            (derivWithin (sphereLoxodrome A k) (Icc v₀ v₁) v) ^ 2 = 0 := by
  have hin : ContDiff ℝ 2 (fun v ↦ A * Real.exp (k * v)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hcd : ContDiffOn ℝ 2 (sphereLoxodrome A k) (Icc v₀ v₁) :=
    ((contDiff_const.mul (Real.contDiff_arctan.comp hin)).sub contDiff_const).contDiffOn
  have hdom : ∀ v ∈ Icc v₀ v₁, sphereLoxodrome A k v ∈ sphereGeodesicSurface.radialDomain := by
    intro v _; rw [sphereGeodesicSurface_radialDomain, sphereLoxodrome_apply, mem_Ioo]
    have h0 := Real.arctan_pos.mpr (mul_pos hA (Real.exp_pos (k * v)))
    have hpi := Real.arctan_lt_pi_div_two (A * Real.exp (k * v))
    exact ⟨by linarith, by linarith⟩
  refine sphereGeodesicSurface.isGraphExtremal_and_secondFactor_of_hasDerivAt k hv₀₁ hcd hdom
    fun v _ ↦ ?_
  have hexp : HasDerivAt (fun s ↦ A * Real.exp (k * s)) (A * (Real.exp (k * v) * k)) v :=
    (((hasDerivAt_id v).const_mul k).congr_deriv (mul_one k)).exp.const_mul A
  refine ((hexp.arctan.const_mul 2).sub_const (Real.pi / 2)).congr_deriv ?_
  rw [sphereGeodesicSurface_warping, sphereLoxodrome_apply, cos_sphereLoxodrome]; ring

/-- **Spherical loxodrome converse theorem.** Every graph extremal `u` of `sphereGeodesicSurface`
on `[v₀, v₁]` agrees on `[v₀, v₁]` with `sphereLoxodrome A k` for some `A > 0` and `k : ℝ`. -/
theorem exists_eqOn_sphereLoxodrome_of_isGraphExtremal {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hu : sphereGeodesicSurface.IsGraphExtremal u v₀ v₁) :
    ∃ A > 0, ∃ k : ℝ, EqOn u (sphereLoxodrome A k) (Icc v₀ v₁) := by
  obtain ⟨hv₀₁, hcd, hdom, k, hk⟩ := sphereGeodesicSurface.isGraphExtremal_iff_const_slope.mp hu
  let θ : ℝ → ℝ := fun v ↦ (u v + Real.pi / 2) / 2
  have hθ_Ioo : ∀ v ∈ Icc v₀ v₁, θ v ∈ Ioo 0 (Real.pi / 2) := fun v hv ↦ by
    have huv := hdom v hv; rw [sphereGeodesicSurface_radialDomain, mem_Ioo] at huv
    exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hcos_pos : ∀ v ∈ Icc v₀ v₁, 0 < Real.cos (θ v) := fun v hv ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ_Ioo v hv).1, Real.pi_pos], (hθ_Ioo v hv).2⟩
  have hdtan : ∀ v ∈ Icc v₀ v₁,
      HasDerivWithinAt (fun s ↦ Real.tan (θ s)) (k * Real.tan (θ v)) (Icc v₀ v₁) v := fun v hv ↦ by
    have hdθ := (((hcd.differentiableOn (by norm_num) v hv).hasDerivWithinAt).add_const
      (Real.pi / 2)).div_const 2
    have hd0 := (Real.hasDerivAt_tan (hcos_pos v hv).ne').comp_hasDerivWithinAt v hdθ
    refine hd0.congr_deriv ?_
    have hcos_u : Real.cos (u v) = 2 * Real.sin (θ v) * Real.cos (θ v) := by
      rw [show u v = 2 * θ v - Real.pi / 2 by dsimp only [θ]; ring,
        Real.cos_sub_pi_div_two, Real.sin_two_mul]
    rw [hk v hv, sphereGeodesicSurface_warping, hcos_u, Real.tan_eq_sin_div_cos]
    have hcne := (hcos_pos v hv).ne'; field_simp [hcne]
  have htan := eq_mul_exp_of_hasDerivWithinAt hv₀₁ hdtan
  have hθ0 := hθ_Ioo v₀ ⟨le_rfl, hv₀₁.le⟩
  have hA_pos : 0 < Real.tan (θ v₀) * Real.exp (-k * v₀) := by
    rw [Real.tan_eq_sin_div_cos]
    exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0.1 (by linarith [hθ0.2, Real.pi_pos]))
      (hcos_pos v₀ ⟨le_rfl, hv₀₁.le⟩)) (Real.exp_pos _)
  refine ⟨Real.tan (θ v₀) * Real.exp (-k * v₀), hA_pos, k, fun v hv ↦ ?_⟩
  have hθ_eq : θ v = Real.arctan ((Real.tan (θ v₀) * Real.exp (-k * v₀)) * Real.exp (k * v)) := by
    rw [← htan v hv, Real.arctan_tan (by linarith [(hθ_Ioo v hv).1, Real.pi_pos]) (hθ_Ioo v hv).2]
  rw [sphereLoxodrome_apply, ← hθ_eq]; dsimp only [θ]; ring

/-- **Euclidean logarithmic spiral forward theorem.** For `0 < A`, `k : ℝ`, and `v₀ < v₁`,
`euclideanSpiral A k` satisfies `euclideanGeodesicSurface.IsGraphExtremal` and the second-factor
ODE on `[v₀, v₁]`. -/
theorem isGraphExtremal_euclideanSpiral {A k v₀ v₁ : ℝ} (hA : 0 < A) (hv₀₁ : v₀ < v₁) :
    euclideanGeodesicSurface.IsGraphExtremal (euclideanSpiral A k) v₀ v₁ ∧
      ∀ v ∈ Icc v₀ v₁,
        euclideanGeodesicSurface.warping (euclideanSpiral A k v) *
          derivWithin (derivWithin (euclideanSpiral A k) (Icc v₀ v₁)) (Icc v₀ v₁) v -
          deriv euclideanGeodesicSurface.warping (euclideanSpiral A k v) *
            (derivWithin (euclideanSpiral A k) (Icc v₀ v₁) v) ^ 2 = 0 :=
  euclideanGeodesicSurface.isGraphExtremal_and_secondFactor_of_hasDerivAt k hv₀₁
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
    (fun v _ ↦ mul_pos hA (Real.exp_pos (k * v))) fun v _ ↦
      ((((hasDerivAt_id v).const_mul k).congr_deriv (mul_one k)).exp.const_mul A).congr_deriv
        (by rw [euclideanGeodesicSurface_warping, euclideanSpiral_apply]; dsimp only [id_eq]; ring)

/-- **Euclidean logarithmic spiral converse theorem.** Every graph extremal `u` of
`euclideanGeodesicSurface` on `[v₀, v₁]` agrees on `[v₀, v₁]` with `euclideanSpiral A k` for some
`A > 0` and `k : ℝ`. -/
theorem exists_eqOn_euclideanSpiral_of_isGraphExtremal {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hu : euclideanGeodesicSurface.IsGraphExtremal u v₀ v₁) :
    ∃ A > 0, ∃ k : ℝ, EqOn u (euclideanSpiral A k) (Icc v₀ v₁) := by
  obtain ⟨hv₀₁, hcd, hdom, k, hk⟩ :=
    euclideanGeodesicSurface.isGraphExtremal_iff_const_slope.mp hu
  have hdu : ∀ v ∈ Icc v₀ v₁, HasDerivWithinAt u (k * u v) (Icc v₀ v₁) v := fun v hv ↦ by
    have hd := (hcd.differentiableOn (by norm_num) v hv).hasDerivWithinAt
    rwa [hk v hv, euclideanGeodesicSurface_warping] at hd
  exact ⟨u v₀ * Real.exp (-k * v₀), mul_pos (hdom v₀ ⟨le_rfl, hv₀₁.le⟩) (Real.exp_pos _), k,
    eq_mul_exp_of_hasDerivWithinAt hv₀₁ hdu⟩

private lemma hasStrictDerivAt_tanh (y : ℝ) :
    HasStrictDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
  refine (((Real.hasStrictDerivAt_sinh y).div (Real.hasStrictDerivAt_cosh y)
    (Real.cosh_pos y).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (Real.tanh_eq_sinh_div_cosh z).symm)).congr_deriv ?_
  have hnum : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq y
  rw [hnum]

private lemma hasStrictDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasStrictDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have hloc := (hasStrictDerivAt_tanh (Real.artanh x)).to_local_left_inverse
    (one_div_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne'))
    (Eventually.of_forall Real.artanh_tanh)
  rw [Real.tanh_artanh hx] at hloc
  refine hloc.congr_deriv ?_
  rw [Real.cosh_artanh hx, div_pow, one_pow,
    Real.sq_sqrt (by nlinarith [hx.1, hx.2] : 0 ≤ 1 - x ^ 2), one_div_one_div, one_div]

private lemma contDiffOn_artanh_Ioo : ContDiffOn ℝ ∞ Real.artanh (Ioo (-1 : ℝ) 1) := by
  have hdiff : DifferentiableOn ℝ Real.artanh (Ioo (-1 : ℝ) 1) :=
    fun x hx ↦ (hasStrictDerivAt_artanh hx).hasDerivAt.differentiableAt.differentiableWithinAt
  have hrat : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 1 / (1 - x ^ 2)) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.pow 2))
      fun x hx ↦ (by nlinarith [hx.1, hx.2] : 0 < 1 - x ^ 2).ne'
  exact (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨hdiff, hrat.congr fun x hx ↦ (hasStrictDerivAt_artanh hx).hasDerivAt.deriv⟩

private lemma sinh_two_mul_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.sinh (2 * Real.artanh x) = 2 * x / (1 - x ^ 2) := by
  rw [Real.sinh_two_mul, Real.sinh_artanh hx, Real.cosh_artanh hx]
  have hsqrt : √(1 - x ^ 2) * √(1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])
  calc 2 * (x / √(1 - x ^ 2)) * (1 / √(1 - x ^ 2))
      = 2 * x / (√(1 - x ^ 2) * √(1 - x ^ 2)) := by ring
    _ = 2 * x / (1 - x ^ 2) := by rw [hsqrt]

/-- **Hyperbolic loxodrome forward theorem.** For `0 < A`, `k : ℝ`, `v₀ < v₁`, and
`∀ v ∈ [v₀, v₁], A exp(k v) < 1`, `hyperbolicLoxodrome A k` satisfies
`hyperbolicGeodesicSurface.IsGraphExtremal` and the second-factor ODE on `[v₀, v₁]`. -/
theorem isGraphExtremal_hyperbolicLoxodrome {A k v₀ v₁ : ℝ} (hA : 0 < A) (hv₀₁ : v₀ < v₁)
    (hlt : ∀ v ∈ Icc v₀ v₁, A * Real.exp (k * v) < 1) :
    hyperbolicGeodesicSurface.IsGraphExtremal (hyperbolicLoxodrome A k) v₀ v₁ ∧
      ∀ v ∈ Icc v₀ v₁,
        hyperbolicGeodesicSurface.warping (hyperbolicLoxodrome A k v) *
          derivWithin (derivWithin (hyperbolicLoxodrome A k) (Icc v₀ v₁)) (Icc v₀ v₁) v -
          deriv hyperbolicGeodesicSurface.warping (hyperbolicLoxodrome A k v) *
            (derivWithin (hyperbolicLoxodrome A k) (Icc v₀ v₁) v) ^ 2 = 0 := by
  have hx_Ioo : ∀ v ∈ Icc v₀ v₁, A * Real.exp (k * v) ∈ Ioo (-1 : ℝ) 1 := fun v hv ↦
    ⟨by linarith [mul_pos hA (Real.exp_pos (k * v))], hlt v hv⟩
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hin : ContDiffOn ℝ 2 (fun v ↦ A * Real.exp (k * v)) (Icc v₀ v₁) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hcd : ContDiffOn ℝ 2 (hyperbolicLoxodrome A k) (Icc v₀ v₁) :=
    contDiffOn_const.mul ((contDiffOn_artanh_Ioo.of_le h2le).comp hin hx_Ioo)
  have hdom : ∀ v ∈ Icc v₀ v₁, hyperbolicLoxodrome A k v ∈ hyperbolicGeodesicSurface.radialDomain :=
    fun v hv ↦ by
      rw [hyperbolicGeodesicSurface_radialDomain, hyperbolicLoxodrome_apply, mem_Ioi]
      exact mul_pos zero_lt_two (Real.artanh_pos ⟨mul_pos hA (Real.exp_pos _), hlt v hv⟩)
  refine hyperbolicGeodesicSurface.isGraphExtremal_and_secondFactor_of_hasDerivAt k hv₀₁ hcd hdom
    fun v hv ↦ ?_
  have hexp : HasDerivAt (fun s ↦ A * Real.exp (k * s)) (A * (Real.exp (k * v) * k)) v :=
    (((hasDerivAt_id v).const_mul k).congr_deriv (mul_one k)).exp.const_mul A
  have hart0 := (hasStrictDerivAt_artanh (hx_Ioo v hv)).hasDerivAt.comp v hexp
  refine (hart0.const_mul 2).congr_deriv ?_
  rw [hyperbolicGeodesicSurface_warping, hyperbolicLoxodrome_apply,
    sinh_two_mul_artanh (hx_Ioo v hv)]; ring

/-- **Hyperbolic loxodrome converse theorem.** Every graph extremal `u` of
`hyperbolicGeodesicSurface` on `[v₀, v₁]` agrees on `[v₀, v₁]` with `hyperbolicLoxodrome A k` for
some `A > 0` and `k : ℝ` satisfying `∀ v ∈ [v₀, v₁], A exp(k v) < 1`. -/
theorem exists_eqOn_hyperbolicLoxodrome_of_isGraphExtremal {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hu : hyperbolicGeodesicSurface.IsGraphExtremal u v₀ v₁) :
    ∃ A > 0, ∃ k : ℝ, (∀ v ∈ Icc v₀ v₁, A * Real.exp (k * v) < 1) ∧
      EqOn u (hyperbolicLoxodrome A k) (Icc v₀ v₁) := by
  obtain ⟨hv₀₁, hcd, hdom, k, hk⟩ :=
    hyperbolicGeodesicSurface.isGraphExtremal_iff_const_slope.mp hu
  have hdtanh : ∀ v ∈ Icc v₀ v₁,
      HasDerivWithinAt (fun s ↦ Real.tanh (u s / 2))
        (k * Real.tanh (u v / 2)) (Icc v₀ v₁) v := fun v hv ↦ by
    have hd0 := (hasStrictDerivAt_tanh (u v / 2)).hasDerivAt.comp_hasDerivWithinAt v
      (((hcd.differentiableOn (by norm_num) v hv).hasDerivWithinAt).div_const 2)
    refine hd0.congr_deriv ?_
    have hsinh_u : Real.sinh (u v) = 2 * Real.sinh (u v / 2) * Real.cosh (u v / 2) := by
      conv_lhs => rw [show u v = 2 * (u v / 2) by ring]
      exact Real.sinh_two_mul (u v / 2)
    rw [hk v hv, hyperbolicGeodesicSurface_warping, hsinh_u, Real.tanh_eq_sinh_div_cosh]
    have hcne := (Real.cosh_pos (u v / 2)).ne'; field_simp [hcne]
  have htanh_eq := eq_mul_exp_of_hasDerivWithinAt hv₀₁ hdtanh
  have hA_pos : 0 < Real.tanh (u v₀ / 2) * Real.exp (-k * v₀) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_pos (div_pos (Real.sinh_pos_iff.mpr (half_pos (hdom v₀ ⟨le_rfl, hv₀₁.le⟩)))
      (Real.cosh_pos _)) (Real.exp_pos _)
  refine ⟨Real.tanh (u v₀ / 2) * Real.exp (-k * v₀), hA_pos, k, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← htanh_eq v hv]; exact Real.tanh_lt_one (u v / 2)
  · rw [hyperbolicLoxodrome_apply, ← htanh_eq v hv, Real.artanh_tanh]; ring

end SpaceFormLoxodromes

end Papers.arxiv_2605_27029
