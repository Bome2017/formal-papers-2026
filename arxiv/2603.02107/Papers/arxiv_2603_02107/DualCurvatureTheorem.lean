module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02107.CurvatureAndEulerLagrange
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric Curvature Characterization and Coordinate Euler–Lagrange Equation in $\mathbb{D}^2$

Curvature characterization of $\alpha$-catenaries in the dual plane $\mathbb{D}^2$, coordinate
Euler–Lagrange ODE equivalence for dual graph curves, constrained Lagrangian identities, and
boundary-case counterexamples (`arXiv:2603.02107v1`), proved under standard Lean axioms:

1. **Geometric curvature characterization (Theorem 3.2, Eq. (21))**: for $\alpha \neq 0$
   and any admissible curve $\gamma : [a, b] \to \mathbb{D}^2$ with $\mathrm{Re}(\gamma([a, b]))
   \subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$ whose real unit normal is not everywhere
   orthogonal to $\mathrm{Re}(\mathbf{u})$, $\gamma$ is a dual $\alpha$-catenary in direction
   $\mathbf{u}$ if and only if
   $$\kappa_\gamma = \alpha \frac{\langle N_\gamma, \mathbf{u} \rangle}
     {\langle \gamma, \mathbf{u} \rangle},$$
   together with the unconditional graph specialization
   `isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq` (where transversality holds
   automatically since $\langle N_\psi, (0, 1) \rangle = (1 + y'^2)^{-1/2} > 0$).
2. **Constrained Lagrangian & coordinate Euler–Lagrange ODE (Proposition 2.2, Eqs. (11),
   (12), (13))**: definition of `dualConstrainedLagrangian`, its partial
   derivatives and Lagrange-multiplier reduction identities for $\lambda = 1 / c$, the
   unconditional sufficiency `isDualAlphaCatenaryOn_dualGraphCurve_of_ode` for all
   $\alpha \in \mathbb{R}$, and the exact equivalence
   (`isDualAlphaCatenaryOn_dualGraphCurve_iff_ode` and
   `isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode`) characterizing dual graph
   $\alpha$-catenaries ($\alpha \neq 0$) via the Euclidean catenary ODE together with
   $$z'' + \alpha \frac{y'}{y}(z' + v) + \alpha \frac{z + v x}{y^2} = 0.$$
3. **Sharpness counterexamples for $\alpha = 0$ and non-transverse vertical lines**:
   - `zeroCatenaryGraphCounterexample`: at $\alpha = 0$, the dual potential energy reduces to pure
     real arc length, so $\gamma(x) = (x, x + 1) + \varepsilon(-(x^2 + x), x^2 + x)$ is a stationary
     admissible $0$-catenary on $[0, 1]$ even though $z'' = 2 \neq 0$, $z$ is non-affine, and
     $\kappa_\gamma \neq 0$.
   - `verticalCatenaryCounterexample`: at $\alpha = 1$ with $\mathbf{u} = (0, 1)$, the vertical
     admissible curve $\gamma(s) = (0, s) + \varepsilon(\log(s + 1), 0)$ on $[1, 2]$ satisfies
     $\langle N_\psi, \mathrm{Re}(\mathbf{u}) \rangle \equiv 0$ (so it cannot be written as a graph
     over $x$) and is a stationary dual catenary, yet $\kappa_\gamma(s) = \varepsilon (s + 1)^{-2}
     \neq \varepsilon (s(s + 1))^{-1} = \langle N_\gamma(s), \mathbf{u} \rangle /
     \langle \gamma(s), \mathbf{u} \rangle$ everywhere on $[1, 2]$.

## Main declarations

- `isDualAlphaCatenaryOn_iff_curvature_eq`
- `isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq`
- `dualConstrainedLagrangian`, `dualConstrainedLagrangian_el_y_reduction`
- `isDualAlphaCatenaryOn_dualGraphCurve_of_ode`
- `isDualAlphaCatenaryOn_dualGraphCurve_iff_ode`
- `isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode`
- `zeroCatenaryGraphCounterexample`, `isDualAlphaCatenaryOn_zeroCatenaryGraphCounterexample`,
  `zeroCatenaryGraphCounterexample_refutes_ode_and_curv`
- `verticalCatenaryCounterexample`, `isDualCatenaryOn_verticalCatenaryCounterexample`,
  `verticalCatenaryCounterexample_refutes_curvature_eq`

## Source correspondence

- `dualstationary.tex`: Section 2 (`dualstationary.tex:219-257`, Proposition 2.2,
  Eqs. (11), (12), (13)) and Section 3 (`dualstationary.tex:455-499`,
  Theorem 3.2, Eq. (21)).

## Formalization Notes

- Proposition 2.2 (`dualstationary.tex:220-225`, Eq. (11)), Proposition 2.3
  (`dualstationary.tex:263-274`, $\alpha = 0$), and Theorem 3.2 (`dualstationary.tex:457-464`,
  Eq. (21)) in `arXiv:2603.02107v1` omit the hypothesis $\alpha \neq 0$ already stated
  in Proposition 2.1 (`zeroCatenaryGraphCounterexample`).
- Theorem 3.2 in `arXiv:2603.02107v1` (`dualstationary.tex:457-464`) assumes in its proof that
  $\gamma$ can be represented in the graph form $(x, y(x)) + \varepsilon(w(x), z(x))$ relative to
  $\mathbf{u} = (0, 1) + \varepsilon(v, 0)$, which excludes admissible curves parallel to
  $\mathrm{Re}(\mathbf{u})$ where $\langle N_\psi, \mathrm{Re}(\mathbf{u}) \rangle \equiv 0$
  (`verticalCatenaryCounterexample`).
-/

public section

namespace Papers.arxiv_2603_02107

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

private theorem top_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Geometric Curvature Characterization of Dual $\alpha$-Catenaries -/

section CurvatureCharacterization

private theorem exists_nonconst_normal_of_curvature_ne_zero {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hκ : realSignedCurvature a b ψ t₀ ≠ 0) :
    ∃ t₁ ∈ Ioo a b, ∃ t₂ ∈ Ioo a b,
      ⟪realUnitNormal a b ψ t₁, realUnitTangent a b ψ t₂⟫_ℝ ≠ 0 := by
  have hκ_cont : ContinuousOn (realSignedCurvature a b ψ) (Icc a b) :=
    (hψ.contDiffOn_realSignedCurvature hab).continuousOn
  have hex_Ioo : ∃ t₂ ∈ Ioo a b, realSignedCurvature a b ψ t₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : (nhdsWithin t₀ (Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ ht₀)
    have hzero : realSignedCurvature a b ψ t₀ = 0 :=
      tendsto_nhds_unique ((hκ_cont.continuousWithinAt ht₀).mono Ioo_subset_Icc_self)
        (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hall s hs).symm))
    exact hκ hzero
  obtain ⟨t₂, ht₂, hκ₂⟩ := hex_Ioo
  by_contra hconst
  push Not at hconst
  have ht₂_Icc : t₂ ∈ Icc a b := Ioo_subset_Icc_self ht₂
  let g : ℝ → ℝ := fun s ↦ ⟪realUnitNormal a b ψ s, realUnitTangent a b ψ t₂⟫_ℝ
  have hg_zero : HasDerivAt g 0 t₂ :=
    (hasDerivAt_const t₂ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₂) fun s hs ↦ hconst s hs t₂ ht₂)
  have hN_d : HasDerivAt (realUnitNormal a b ψ)
      (-(‖derivWithin ψ (Icc a b) t₂‖ * realSignedCurvature a b ψ t₂) •
        realUnitTangent a b ψ t₂) t₂ := by
    have hd := (((hψ.contDiffOn_realUnitNormal hab) t₂ ht₂_Icc).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt
    rw [hψ.derivWithin_realUnitNormal hab ht₂_Icc] at hd
    exact hd.hasDerivAt (Icc_mem_nhds ht₂.1 ht₂.2)
  have hg_d : HasDerivAt g
      (-(‖derivWithin ψ (Icc a b) t₂‖ * realSignedCurvature a b ψ t₂)) t₂ := by
    have hi := hN_d.inner ℝ (hasDerivAt_const t₂ (realUnitTangent a b ψ t₂))
    refine hi.congr_deriv ?_
    simp [real_inner_smul_left, hψ.norm_realUnitTangent ht₂_Icc]
  have hprod_zero : -(‖derivWithin ψ (Icc a b) t₂‖ * realSignedCurvature a b ψ t₂) = 0 :=
    hg_d.unique hg_zero
  exact mul_ne_zero (hψ.norm_derivWithin_pos ht₂_Icc).ne' hκ₂ (neg_eq_zero.mp hprod_zero)

private theorem contDiffOn_dualInner_local {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u w : P → DualPlane} {s : Set P} (hu : ContDiffOn ℝ ∞ u s) (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun p ↦ dualInner (u p) (w p)) s := by
  rw [show (fun p ↦ dualInner (u p) (w p)) = fun p ↦ ∑ i : Fin 2, u p i * w p i from
    funext fun p ↦ dualInner_def (u p) (w p)]
  exact ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp hu i).mul (contDiffOn_pi.mp hw i)

private theorem hasDerivAt_param_rho_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b))
    {ρ t : ℝ} (hρ : ρ ∈ Ioo (-δ) δ) (ht : t ∈ Icc a b) : HasDerivAt (fun r ↦ F r t)
      (fderivWithin ℝ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b) (ρ, t) (1, 0)) ρ := by
  have h := (((hF (ρ, t) ⟨hρ, ht⟩).differentiableWithinAt
    infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt ρ
    ((hasDerivWithinAt_id ρ (Ioo (-δ) δ)).prodMk (hasDerivWithinAt_const ρ (Ioo (-δ) δ) t))
    (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt (isOpen_Ioo.mem_nhds hρ)
  simpa [Function.comp_def] using h

private theorem contDiffOn_deriv_param_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ deriv (fun ρ ↦ F ρ t) 0) (Icc a b) :=
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  (((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
    (hF.fderivWithin (isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))
      top_add_one_le_infty)).comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id)
    fun _ ht ↦ ⟨h0, ht⟩).congr fun _ ht ↦ (hasDerivAt_param_rho_local hF h0 ht).deriv

/-- **Geometric curvature characterization of dual $\alpha$-catenaries**: for $\alpha \neq 0$, a
unit dual vector $\mathbf{u} \in \mathbb{D}^2$, and an admissible curve
$\gamma : [a, b] \to \mathbb{D}^2$ ($a < b$) with $\mathrm{Re}(\gamma([a, b])) \subset
\mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$ whose real unit normal is not identically orthogonal to
$\mathrm{Re}(\mathbf{u})$, $\gamma$ is a dual $\alpha$-catenary on $[a, b]$ in direction
$\mathbf{u}$ if and only if
$$\kappa_\gamma(t) = \alpha \frac{\langle N_\gamma(t), \mathbf{u} \rangle}
  {\langle \gamma(t), \mathbf{u} \rangle}$$
for every $t \in [a, b]$. -/
theorem isDualAlphaCatenaryOn_iff_curvature_eq {u : DualPlane} {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) (hu : IsUnitDualVec u) {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u))
    (htrans : ∃ t ∈ Set.Icc a b,
      ⟪realUnitNormal a b (fun s ↦ realPart (γ s)) t, realPart u⟫_ℝ ≠ 0) :
    IsDualAlphaCatenaryOn u α a b γ ↔
      ∀ t ∈ Set.Icc a b,
        dualCurvature a b γ t =
          TrivSqZeroExt.inl α * (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) := by
  refine ⟨fun hcat ↦ ?_, fun hcurv ↦ isDualAlphaCatenaryOn_of_curvature_eq hab hu hγ hpos hcurv⟩
  let ψ := fun s ↦ realPart (γ s)
  have hreg : IsRealRegularCurveOn a b ψ := hγ.isRealRegularCurveOn_realPart
  have hψ_cat : IsRealAlphaCatenaryOn (realPart u) α a b ψ :=
    hcat.isRealAlphaCatenaryOn hab hα hu
  have hκ_real : ∀ t ∈ Icc a b,
      realSignedCurvature a b ψ t =
        α * (⟪realUnitNormal a b ψ t, realPart u⟫_ℝ / ⟪ψ t, realPart u⟫_ℝ) :=
    (isRealAlphaCatenaryOn_iff_curvature hab hu.norm_realPart hreg hpos).mp hψ_cat
  obtain ⟨t₀, ht₀, hNt₀⟩ := htrans
  have hκ_ne : realSignedCurvature a b ψ t₀ ≠ 0 := by
    rw [hκ_real t₀ ht₀]
    exact mul_ne_zero hα (div_ne_zero hNt₀ ((mem_openHalfPlane_iff _ _).mp (hpos t₀ ht₀)).ne')
  have hnonconst := exists_nonconst_normal_of_curvature_ne_zero hab hreg ht₀ hκ_ne
  let R : ℝ → DualNumber ℝ := fun t ↦
    TrivSqZeroExt.inl α * (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) -
      dualCurvature a b γ t
  have hN_real : ∀ t ∈ Icc a b, realPart (dualUnitNormal a b γ t) = realUnitNormal a b ψ t := by
    intro t ht; rw [hγ.dualUnitNormal_eq hab ht]; simp [ψ]
  have hR_fst : ∀ t ∈ Icc a b, (R t).fst = 0 := fun t ht ↦ by
    have hc : (dualInner (γ t) u).fst ≠ 0 := by
      rw [fst_dualInner]; exact ((mem_openHalfPlane_iff _ _).mp (hpos t ht)).ne'
    have hq := dual_mul_inv_eq (a := (dualInner (dualUnitNormal a b γ t) u).fst)
      (b := (dualInner (dualUnitNormal a b γ t) u).snd)
      (c := (dualInner (γ t) u).fst) (d := (dualInner (γ t) u).snd) hc
    rw [dualNum_fst_snd, dualNum_fst_snd] at hq
    rw [show R t = TrivSqZeroExt.inl α *
        (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) -
        dualCurvature a b γ t from rfl, hq, hγ.dualCurvature_eq hab ht]
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      fst_dualNum, fst_dualInner, hN_real t ht]
    change α * (⟪realUnitNormal a b ψ t, realPart u⟫_ℝ / ⟪ψ t, realPart u⟫_ℝ) -
      realSignedCurvature a b ψ t = 0
    rw [hκ_real t ht, sub_self]
  have hR_snd_sm : ContDiffOn ℝ ∞ (fun t ↦ (R t).snd) (Icc a b) := by
    have hNu_sm := contDiffOn_dualInner_local (hγ.contDiffOn_dualUnitNormal hab)
      (contDiffOn_const (c := u))
    have hγu_sm := contDiffOn_dualInner_local hγ.contDiffOn (contDiffOn_const (c := u))
    have ha_sm := (TrivSqZeroExt.fstCLM ℝ ℝ).contDiff.comp_contDiffOn (s := Icc a b)
      (f := fun t ↦ dualInner (dualUnitNormal a b γ t) u) hNu_sm
    have hb_sm := (TrivSqZeroExt.sndCLM ℝ ℝ).contDiff.comp_contDiffOn (s := Icc a b)
      (f := fun t ↦ dualInner (dualUnitNormal a b γ t) u) hNu_sm
    have hc_sm := (TrivSqZeroExt.fstCLM ℝ ℝ).contDiff.comp_contDiffOn (s := Icc a b)
      (f := fun t ↦ dualInner (γ t) u) hγu_sm
    have hd_sm := (TrivSqZeroExt.sndCLM ℝ ℝ).contDiff.comp_contDiffOn (s := Icc a b)
      (f := fun t ↦ dualInner (γ t) u) hγu_sm
    have hμ'_sm := (hγ.contDiffOn_normalDualSpeed hab).derivWithin (uniqueDiffOn_Icc hab)
      top_add_one_le_infty
    have hspd_sm := hreg.contDiffOn_norm_derivWithin hab
    have hquot_sm : ContDiffOn ℝ ∞ (fun t ↦
        α * (((dualInner (dualUnitNormal a b γ t) u).snd * (dualInner (γ t) u).fst -
          (dualInner (dualUnitNormal a b γ t) u).fst * (dualInner (γ t) u).snd) /
            (dualInner (γ t) u).fst ^ 2) -
        derivWithin (normalDualSpeed a b γ) (Icc a b) t / ‖derivWithin ψ (Icc a b) t‖)
        (Icc a b) := by
      refine (contDiffOn_const.mul (((hb_sm.mul hc_sm).sub (ha_sm.mul hd_sm)).div
        (hc_sm.pow 2) fun t ht ↦ pow_ne_zero 2 ?_)).sub
          (hμ'_sm.div hspd_sm fun t ht ↦ (hreg.norm_derivWithin_pos ht).ne')
      change (dualInner (γ t) u).fst ≠ 0
      rw [fst_dualInner]; exact ((mem_openHalfPlane_iff _ _).mp (hpos t ht)).ne'
    refine hquot_sm.congr fun t ht ↦ ?_
    have hc : (dualInner (γ t) u).fst ≠ 0 := by
      rw [fst_dualInner]; exact ((mem_openHalfPlane_iff _ _).mp (hpos t ht)).ne'
    have hq := dual_mul_inv_eq (a := (dualInner (dualUnitNormal a b γ t) u).fst)
      (b := (dualInner (dualUnitNormal a b γ t) u).snd)
      (c := (dualInner (γ t) u).fst) (d := (dualInner (γ t) u).snd) hc
    rw [dualNum_fst_snd, dualNum_fst_snd] at hq
    simp [R, hq, hγ.dualCurvature_eq hab ht, ψ]
  have hpot_sm : ContDiffOn ℝ ∞ (fun t ↦ ⟪realPart u, ψ t⟫_ℝ ^ α) (Icc a b) := fun t ht ↦ by
    change ContDiffWithinAt ℝ ∞ ((fun x : ℝ ↦ x ^ α) ∘ fun s ↦ ⟪realPart u, ψ s⟫_ℝ) (Icc a b) t
    have hpu : 0 < ⟪realPart u, ψ t⟫_ℝ := by
      rw [real_inner_comm]; exact (mem_openHalfPlane_iff _ _).mp (hpos t ht)
    exact (Real.contDiffAt_rpow_const_of_ne hpu.ne').comp_contDiffWithinAt t
      ((contDiffOn_const.inner ℝ hreg.contDiffOn) t ht)
  let f : ℝ → ℝ := fun t ↦ ‖derivWithin ψ (Icc a b) t‖ * ⟪realPart u, ψ t⟫_ℝ ^ α * (R t).snd
  have hf_sm : ContDiffOn ℝ ∞ f (Icc a b) :=
    ((hreg.contDiffOn_norm_derivWithin hab).mul hpot_sm).mul hR_snd_sm
  let q : ℝ → ℝ := fun t ↦ (t - a) * (b - t)
  have hq_sm : ContDiffOn ℝ ∞ q (Icc a b) :=
    (contDiffOn_id.sub contDiffOn_const).mul (contDiffOn_const.sub contDiffOn_id)
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (q t * f t) • realUnitNormal a b ψ t
  have hη_sm : ContDiffOn ℝ ∞ η (Icc a b) :=
    (hq_sm.mul hf_sm).smul (hreg.contDiffOn_realUnitNormal hab)
  obtain ⟨tm₀, htm₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
    (hreg.contDiffOn_norm_derivWithin hab).continuousOn
  obtain ⟨tm₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
    (hη_sm.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn.norm
  let m := ‖derivWithin ψ (Icc a b) tm₀‖
  let M := ‖derivWithin η (Icc a b) tm₁‖
  let δ := m / (M + 1)
  have hδ : 0 < δ := div_pos (hreg.norm_derivWithin_pos htm₀) (by positivity)
  let Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ ψ t + ρ • η t
  have hΨ : IsSmoothRealVariationOn a b ψ Ψ := by
    rw [isSmoothRealVariationOn_iff]
    refine ⟨fun t _ ↦ by simp [Ψ], δ, hδ, ?_, fun ρ hρ ↦ ⟨by simp [Ψ, η, q], by simp [Ψ, η, q],
      isRealRegularCurveOn_iff.mpr
        ⟨hreg.contDiffOn.add (hη_sm.const_smul ρ), fun t ht ↦ ?_⟩⟩⟩
    · have hsnd : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
      exact (hreg.contDiffOn.comp contDiffOn_snd hsnd).add
        (contDiffOn_fst.smul (hη_sm.comp contDiffOn_snd hsnd))
    · have hder : derivWithin (Ψ ρ) (Icc a b) t =
          derivWithin ψ (Icc a b) t + ρ • derivWithin η (Icc a b) t :=
        ((hreg.contDiffOn t ht).differentiableWithinAt infty_ne_zero |>.hasDerivWithinAt.add
          (((hη_sm t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_smul
            ρ)).derivWithin (uniqueDiffOn_Icc hab t ht)
      rw [hder]; intro h0
      have hnorm_eq : ‖derivWithin ψ (Icc a b) t‖ = |ρ| * ‖derivWithin η (Icc a b) t‖ := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs]
      have hlt : |ρ| * ‖derivWithin η (Icc a b) t‖ < m := by
        calc |ρ| * ‖derivWithin η (Icc a b) t‖
            < δ * (M + 1) := mul_lt_mul'' (abs_lt.mpr hρ)
              (lt_of_le_of_lt (hmax ht) (by linarith)) (abs_nonneg _) (norm_nonneg _)
          _ = m := div_mul_cancel₀ _ (by positivity)
      have hmin' : m ≤ ‖derivWithin ψ (Icc a b) t‖ := hmin ht
      linarith
  obtain ⟨Γ, hΓ, hΓ_real⟩ := exists_admissible_lift_of_nonconstant_normal hab hγ hnonconst hΨ
  obtain ⟨_, δ₁, hδ₁, hΓ_sm, _⟩ := (isSmoothAdmissibleVariationOn_iff _ _ _ _).mp hΓ
  have h0_δ₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
  have hreal_deriv : ∀ t ∈ Icc a b, realPart (deriv (fun ρ ↦ Γ ρ t) 0) = η t := fun t ht ↦ by
    have hdΓ := hasDerivAt_param_rho_local hΓ_sm h0_δ₁ ht
    have hd_lhs := ((realPartCLM 2).hasFDerivAt.comp_hasDerivAt 0
      (hdΓ.congr_deriv hdΓ.deriv.symm))
    simp only [Function.comp_def, realPartCLM_apply, hΓ_real] at hd_lhs
    have hd_rhs : HasDerivAt (fun ρ ↦ Ψ ρ t) (η t) 0 := by
      simpa [Ψ] using (((hasDerivAt_id (0 : ℝ)).smul_const (η t)).const_add (ψ t))
    exact hd_lhs.unique hd_rhs
  have hint_zero := (hasDerivAt_dualAlphaEnergy_variation (α := α) hab hu hγ hpos hΓ).unique
    (((isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat).2.2 Γ hΓ)
  have hint_sq : (∫ t in a..b, q t * f t ^ 2) = 0 := by
    have hcon : ∀ t ∈ Icc a b,
        TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * dualRpow (dualInner u (γ t)) α * R t *
          dualInner (dualUnitNormal a b γ t) (deriv (fun ρ ↦ Γ ρ t) 0) =
        (TrivSqZeroExt.inrCLM ℝ ℝ) (q t * f t ^ 2) := fun t ht ↦ by
      have hN_sq : ⟪realUnitNormal a b ψ t, realUnitNormal a b ψ t⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hreg.norm_realUnitNormal ht, one_pow]
      ext
      · simp [hR_fst t ht]
      · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, fst_dualRpow,
          fst_dualInner, hR_fst t ht, mul_zero, zero_mul, zero_add, hN_real t ht,
          hreal_deriv t ht, TrivSqZeroExt.inrCLM_apply, TrivSqZeroExt.snd_inr]
        simp only [η, real_inner_smul_right, hN_sq, mul_one, f, ψ]
        ring
    have hint_qf : IntervalIntegrable (fun t ↦ q t * f t ^ 2) volume a b :=
      (hq_sm.continuousOn.mul (hf_sm.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
    have hinr := ((TrivSqZeroExt.inrCLM ℝ ℝ).intervalIntegral_comp_comm hint_qf).symm.trans
      ((intervalIntegral.integral_congr fun t ht ↦ (hcon t (uIcc_of_le hab.le ▸ ht)).symm).trans
        hint_zero)
    simpa using congrArg TrivSqZeroExt.snd hinr
  have hf_Ioo : ∀ t ∈ Ioo a b, f t = 0 := fun t ht ↦ by
    by_contra hne
    have hpos_int := intervalIntegral.integral_pos hab
      (hq_sm.continuousOn.mul (hf_sm.continuousOn.pow 2))
      (fun s hs ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2))
        (sq_nonneg _)) ⟨t, Ioo_subset_Icc_self ht,
        mul_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (sq_pos_iff.mpr hne)⟩
    change 0 < ∫ s in a..b, q s * f s ^ 2 at hpos_int
    linarith
  intro t ht
  have hf_t : f t = 0 := by
    have : (nhdsWithin t (Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ ht)
    exact tendsto_nhds_unique ((hf_sm.continuousOn.continuousWithinAt ht).mono Ioo_subset_Icc_self)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hf_Ioo s hs).symm))
  have hp_pos : 0 < ‖derivWithin ψ (Icc a b) t‖ * ⟪realPart u, ψ t⟫_ℝ ^ α :=
    mul_pos (hreg.norm_derivWithin_pos ht)
      (Real.rpow_pos_of_pos
        (by rw [real_inner_comm]; exact (mem_openHalfPlane_iff _ _).mp (hpos t ht)) α)
  have hR_snd_t : (R t).snd = 0 := (mul_eq_zero.mp hf_t).resolve_left hp_pos.ne'
  have hR_eq : R t = 0 := TrivSqZeroExt.ext (hR_fst t ht) hR_snd_t
  exact (sub_eq_zero.mp hR_eq).symm

/-- **Curvature characterization of dual graph $\alpha$-catenaries**: for $\alpha \neq 0$,
$v \in \mathbb{R}$, and an admissible dual graph curve $\gamma(x) = (x, y(x)) +
\varepsilon(w(x), z(x))$ on $[a, b]$ ($a < b$) with $y > 0$, $\gamma$ is a dual $\alpha$-catenary
in direction $\mathbf{u} = (0, 1) + \varepsilon(v, 0)$ if and only if
$\kappa_\gamma(x) = \alpha \langle N_\gamma(x), \mathbf{u} \rangle / \langle \gamma(x),
\mathbf{u} \rangle$ for all $x \in [a, b]$. -/
theorem isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) (v : ℝ) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z))
    (hpos : ∀ x ∈ Set.Icc a b, 0 < y x) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) α a b (dualGraphCurve y w z) ↔
      ∀ x ∈ Set.Icc a b,
        dualCurvature a b (dualGraphCurve y w z) x =
          TrivSqZeroExt.inl α *
            (dualInner (dualUnitNormal a b (dualGraphCurve y w z) x) (canonicalUnitDualVec v) *
              (dualInner (dualGraphCurve y w z x) (canonicalUnitDualVec v))⁻¹) := by
  obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hpos' : ∀ x ∈ Icc a b,
      realPart (dualGraphCurve y w z x) ∈ openHalfPlane (realPart (canonicalUnitDualVec v)) := by
    intro x hx
    rw [realPart_dualGraphCurve, realPart_canonicalUnitDualVec, mem_openHalfPlane_vec2_zero_one]
    exact hpos x hx
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have htrans : ∃ x ∈ Icc a b,
      ⟪realUnitNormal a b (fun s ↦ realPart (dualGraphCurve y w z s)) x,
        realPart (canonicalUnitDualVec v)⟫_ℝ ≠ 0 := by
    refine ⟨a, ha, ?_⟩
    simp only [realPart_dualGraphCurve, realPart_canonicalUnitDualVec,
      realUnitNormal_vec2_graph hab hy ha, real_inner_smul_left, inner_vec2, mul_zero, mul_one,
      zero_add]
    exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  exact isDualAlphaCatenaryOn_iff_curvature_eq hab hα (isUnitDualVec_canonicalUnitDualVec v)
    hγ hpos' htrans

end CurvatureCharacterization

/-! ### 2. Constrained Lagrangian Identities and Coordinate Euler–Lagrange Equation -/

section CoordinateEulerLagrange

/-- The multiplier-augmented constrained Lagrangian
$$L(\alpha, v, x, y, y', w', z, z', \lambda) =
  \alpha (z + v x) y^{\alpha - 1} \sqrt{1 + y'^2} + \lambda (w' + y' z')$$
for the dual energy component $\mathcal{E}_1$ subject to the admissibility constraint
$w' + y' z' = 0$. -/
noncomputable def dualConstrainedLagrangian (α v x y y' w' z z' lam : ℝ) : ℝ :=
  α * (z + v * x) * y ^ (α - 1) * √(1 + y' ^ 2) + lam * (w' + y' * z')

theorem dualConstrainedLagrangian_def (α v x y y' w' z z' lam : ℝ) :
    dualConstrainedLagrangian α v x y y' w' z z' lam =
      α * (z + v * x) * y ^ (α - 1) * √(1 + y' ^ 2) + lam * (w' + y' * z') := by rfl

/-- Partial derivative $\partial L / \partial y = \alpha(\alpha - 1)(z + v x) y^{\alpha - 2}
\sqrt{1 + y'^2}$ for $y > 0$. -/
theorem hasDerivAt_dualConstrainedLagrangian_y {α v x y y' w' z z' lam : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u ↦ dualConstrainedLagrangian α v x u y' w' z z' lam)
      (α * (α - 1) * (z + v * x) * y ^ (α - 2) * √(1 + y' ^ 2)) y := by
  have hd := (((Real.hasStrictDerivAt_rpow_const (x := y) (p := α - 1)
    (Or.inl hy.ne')).hasDerivAt.const_mul (α * (z + v * x))).mul_const √(1 + y' ^ 2)).add_const
    (lam * (w' + y' * z'))
  refine hd.congr_deriv ?_
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

/-- Partial derivative $\partial L / \partial y' = \lambda z' + \alpha(z + v x) y^{\alpha - 1}
\frac{y'}{\sqrt{1 + y'^2}}$. -/
theorem hasDerivAt_dualConstrainedLagrangian_y' (α v x y y' w' z z' lam : ℝ) :
    HasDerivAt (fun u ↦ dualConstrainedLagrangian α v x y u w' z z' lam)
      (lam * z' + α * (z + v * x) * y ^ (α - 1) * (y' / √(1 + y' ^ 2))) y' := by
  have hpos : (1 + y' ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < 1 + y' ^ 2).ne'
  have hsqrt : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (y' / √(1 + y' ^ 2)) y' := by
    refine (((hasDerivAt_pow 2 y').const_add 1).sqrt hpos).congr_deriv ?_
    have hrt : √(1 + y' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hrt]; ring
  have hd := (hsqrt.const_mul (α * (z + v * x) * y ^ (α - 1))).add
    ((((hasDerivAt_id y').mul_const z').const_add w').const_mul lam)
  exact hd.congr_deriv (by ring)

/-- Partial derivative $\partial L / \partial w' = \lambda$. -/
theorem hasDerivAt_dualConstrainedLagrangian_w' (α v x y y' w' z z' lam : ℝ) :
    HasDerivAt (fun u ↦ dualConstrainedLagrangian α v x y y' u z z' lam) lam w' := by
  have hd := (((hasDerivAt_id w').add_const (y' * z')).const_mul lam).const_add
    (α * (z + v * x) * y ^ (α - 1) * √(1 + y' ^ 2))
  exact hd.congr_deriv (by ring)

/-- Partial derivative $\partial L / \partial z = \alpha y^{\alpha - 1} \sqrt{1 + y'^2}$. -/
theorem hasDerivAt_dualConstrainedLagrangian_z (α v x y y' w' z z' lam : ℝ) :
    HasDerivAt (fun u ↦ dualConstrainedLagrangian α v x y y' w' u z' lam)
      (α * y ^ (α - 1) * √(1 + y' ^ 2)) z := by
  have hd := (((((hasDerivAt_id z).add_const (v * x)).const_mul α).mul_const
    (y ^ (α - 1))).mul_const √(1 + y' ^ 2)).add_const (lam * (w' + y' * z'))
  exact hd.congr_deriv (by ring)

/-- Partial derivative $\partial L / \partial z' = \lambda y'$. -/
theorem hasDerivAt_dualConstrainedLagrangian_z' (α v x y y' w' z z' lam : ℝ) :
    HasDerivAt (fun u ↦ dualConstrainedLagrangian α v x y y' w' z u lam) (lam * y') z' := by
  have hd := ((((hasDerivAt_id z').const_mul y').const_add w').const_mul lam).const_add
    (α * (z + v * x) * y ^ (α - 1) * √(1 + y' ^ 2))
  exact hd.congr_deriv (by ring)

/-- First-integral reduction of $\partial L / \partial y$ and $\partial L / \partial z$, and
determination of the constant Lagrange multiplier $\lambda = 1 / c$ from
$1 + y'^2 = c^2 y^{2\alpha}$ and $y'' = \alpha c^2 y^{2\alpha - 1}$ ($y > 0$, $c > 0$). -/
theorem dualConstrainedLagrangian_firstIntegral_identities {α v x y y' y'' z c : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hfi : 1 + y' ^ 2 = c ^ 2 * y ^ (2 * α))
    (hy'' : y'' = α * c ^ 2 * y ^ (2 * α - 1)) :
    √(1 + y' ^ 2) = c * y ^ α ∧
      α * (α - 1) * (z + v * x) * y ^ (α - 2) * √(1 + y' ^ 2) =
        c * α * (α - 1) * (z + v * x) * y ^ (2 * α - 2) ∧
      α * y ^ (α - 1) * √(1 + y' ^ 2) = α * c * y ^ (2 * α - 1) ∧
      (1 / c) * y'' = α * c * y ^ (2 * α - 1) := by
  have hrt : √(1 + y' ^ 2) = c * y ^ α := by
    have hsq : c ^ 2 * y ^ (2 * α) = (c * y ^ α) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ α) 2, ← Real.rpow_mul hy.le, Nat.cast_ofNat,
        mul_comm α 2]
    rw [hfi, hsq, Real.sqrt_sq (mul_pos hc (Real.rpow_pos_of_pos hy α)).le]
  have hp2 : y ^ (α - 2) * y ^ α = y ^ (2 * α - 2) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hp1 : y ^ (α - 1) * y ^ α = y ^ (2 * α - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  refine ⟨hrt, ?_, ?_, ?_⟩
  · rw [hrt]; linear_combination c * α * (α - 1) * (z + v * x) * hp2
  · rw [hrt]; linear_combination α * c * hp1
  · rw [hy'']; field_simp [hc.ne']

/-- Algebraic Euler–Lagrange reduction of $\frac{d}{dx}(\partial L / \partial y') -
\partial L / \partial y$ along $1 + y'^2 = c^2 y^{2\alpha}$, $y'' / (1 + y'^2) = \alpha / y$,
and $\lambda = 1 / c$: the expression reduces to
$\frac{1}{c}\left(z'' + \alpha \frac{y'}{y}(z' + v) + \alpha \frac{z + v x}{y^2}\right)$. -/
theorem dualConstrainedLagrangian_el_y_reduction {α v x y y' y'' z z' z'' c : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hfi : 1 + y' ^ 2 = c ^ 2 * y ^ (2 * α))
    (hy_ode : y'' / (1 + y' ^ 2) = α / y) :
    let ν := √(1 + y' ^ 2)
    ((1 / c) * z'' +
        α * ((z' + v) * y ^ (α - 1) * (y' / ν) +
          (z + v * x) * ((α - 1) * y ^ (α - 2) * y') * (y' / ν) +
          (z + v * x) * y ^ (α - 1) * (y'' / ((1 + y' ^ 2) * ν))) -
        α * (α - 1) * (z + v * x) * y ^ (α - 2) * ν) =
      (1 / c) * z'' + α * (z + v * x) * y ^ (α - 2) * (1 / ν) +
        α * (z' + v) * y ^ (α - 1) * (y' / ν) ∧
      ((1 / c) * z'' + α * (z + v * x) * y ^ (α - 2) * (1 / ν) +
          α * (z' + v) * y ^ (α - 1) * (y' / ν)) =
        (1 / c) * (z'' + α * (y' / y) * (z' + v) + α * ((z + v * x) / y ^ 2)) := by
  intro ν
  have hpos1 : 0 < 1 + y' ^ 2 := by positivity
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hpos1
  have hν_sq : ν ^ 2 = 1 + y' ^ 2 := Real.sq_sqrt hpos1.le
  have hy''_eq : y'' / ((1 + y' ^ 2) * ν) = α / (y * ν) := by
    rw [← div_div, hy_ode, div_div]
  have hy_p1 : y ^ (α - 1) / y = y ^ (α - 2) := by
    rw [← Real.rpow_sub_one hy.ne']; congr 1; ring
  have hstep1 : ((1 / c) * z'' +
        α * ((z' + v) * y ^ (α - 1) * (y' / ν) +
          (z + v * x) * ((α - 1) * y ^ (α - 2) * y') * (y' / ν) +
          (z + v * x) * y ^ (α - 1) * (y'' / ((1 + y' ^ 2) * ν))) -
        α * (α - 1) * (z + v * x) * y ^ (α - 2) * ν) =
      (1 / c) * z'' + α * (z + v * x) * y ^ (α - 2) * (1 / ν) +
        α * (z' + v) * y ^ (α - 1) * (y' / ν) := by
    rw [hy''_eq, show (z + v * x) * y ^ (α - 1) * (α / (y * ν)) =
      α * (z + v * x) * (y ^ (α - 1) / y) * (1 / ν) by ring, hy_p1]
    have hdiff_ν : y' * (y' / ν) - ν = -(1 / ν) := by
      field_simp [hν_pos.ne']
      linarith [hν_sq]
    linear_combination α * (α - 1) * (z + v * x) * y ^ (α - 2) * hdiff_ν
  refine ⟨hstep1, ?_⟩
  have hrt : ν = c * y ^ α := by
    have hsq : c ^ 2 * y ^ (2 * α) = (c * y ^ α) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ α) 2, ← Real.rpow_mul hy.le, Nat.cast_ofNat,
        mul_comm α 2]
    dsimp only [ν]
    rw [hfi, hsq, Real.sqrt_sq (mul_pos hc (Real.rpow_pos_of_pos hy α)).le]
  have hy_ne : y ≠ 0 := hy.ne'
  have hyα_ne : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy α).ne'
  have hp2' : y ^ (α - 2) = y ^ α / y ^ 2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_sub hy, Nat.cast_ofNat]
  have hp1' : y ^ (α - 1) = y ^ α / y := by
    rw [Real.rpow_sub hy, Real.rpow_one]
  rw [hrt, hp2', hp1']
  field_simp [hc.ne', hy_ne, hyα_ne]
  ring

/-- **Coordinate Euler–Lagrange characterization of dual graph $\alpha$-catenaries**: for
$\alpha \neq 0$, $v \in \mathbb{R}$, and an admissible dual graph curve
$\gamma(x) = (x, y(x)) + \varepsilon(w(x), z(x))$ on $[a, b]$ ($a < b$), $\gamma$ is a dual
$\alpha$-catenary in direction $\mathbf{u} = (0, 1) + \varepsilon(v, 0)$ if and only if its
real part $\psi(x) = (x, y(x))$ is a real $\alpha$-catenary in direction $(0, 1)$ and $z$ satisfies
$$z''(x) + \alpha \frac{y'(x)}{y(x)}(z'(x) + v) + \alpha \frac{z(x) + v x}{y(x)^2} = 0$$
for all $x \in [a, b]$. -/
theorem isDualAlphaCatenaryOn_dualGraphCurve_iff_ode {α a b : ℝ} (hab : a < b) (hα : α ≠ 0)
    (v : ℝ) {y w z : ℝ → ℝ} (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) α a b (dualGraphCurve y w z) ↔
      IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x)) ∧
        ∀ x ∈ Set.Icc a b,
          derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x +
            α * (derivWithin y (Set.Icc a b) x / y x) *
              (derivWithin z (Set.Icc a b) x + v) +
            α * ((z x + v * x) / y x ^ 2) = 0 := by
  obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hcurv_ode_iff : ∀ (hpos : ∀ x ∈ Icc a b, 0 < y x),
      (∀ x ∈ Icc a b,
        dualCurvature a b (dualGraphCurve y w z) x =
          TrivSqZeroExt.inl α *
            (dualInner (dualUnitNormal a b (dualGraphCurve y w z) x) (canonicalUnitDualVec v) *
              (dualInner (dualGraphCurve y w z x) (canonicalUnitDualVec v))⁻¹)) ↔
      (∀ x ∈ Icc a b,
        derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
          (1 + derivWithin y (Icc a b) x ^ 2) = α / y x) ∧
      (∀ x ∈ Icc a b,
        derivWithin (derivWithin z (Icc a b)) (Icc a b) x +
          α * (derivWithin y (Icc a b) x / y x) * (derivWithin z (Icc a b) x + v) +
          α * ((z x + v * x) / y x ^ 2) = 0) := by
    intro hpos
    have hpt : ∀ x ∈ Icc a b,
        (dualCurvature a b (dualGraphCurve y w z) x =
          TrivSqZeroExt.inl α *
            (dualInner (dualUnitNormal a b (dualGraphCurve y w z) x) (canonicalUnitDualVec v) *
              (dualInner (dualGraphCurve y w z x) (canonicalUnitDualVec v))⁻¹)) ↔
        (derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
            (1 + derivWithin y (Icc a b) x ^ 2) = α / y x ∧
          derivWithin (derivWithin z (Icc a b)) (Icc a b) x +
            α * (derivWithin y (Icc a b) x / y x) * (derivWithin z (Icc a b) x + v) +
            α * ((z x + v * x) / y x ^ 2) = 0) := by
      intro x hx
      let y' := derivWithin y (Icc a b) x
      let y'' := derivWithin (derivWithin y (Icc a b)) (Icc a b) x
      let z' := derivWithin z (Icc a b) x
      let z'' := derivWithin (derivWithin z (Icc a b)) (Icc a b) x
      let ν := √(1 + y' ^ 2)
      have hpos1 : 0 < 1 + y' ^ 2 := by positivity
      have hν_pos : 0 < ν := Real.sqrt_pos.mpr hpos1
      have hν_ne : ν ≠ 0 := hν_pos.ne'
      have hyx_ne : y x ≠ 0 := (hpos x hx).ne'
      have hν_cube : ν ^ 3 = ν * (1 + y' ^ 2) := by
        dsimp only [ν]; rw [pow_succ', Real.sq_sqrt hpos1.le]
      have hγu : dualInner (dualGraphCurve y w z x) (canonicalUnitDualVec v) =
          dualNum (y x) (z x + v * x) := by
        rw [dualInner_eq, realPart_dualGraphCurve, dualPart_dualGraphCurve,
          realPart_canonicalUnitDualVec, dualPart_canonicalUnitDualVec]
        simp only [inner_vec2]
        congr 1 <;> ring
      have hNu : dualInner (dualUnitNormal a b (dualGraphCurve y w z) x) (canonicalUnitDualVec v) =
          dualNum ν⁻¹ (-ν⁻¹ * y' * (z' + v)) := by
        rw [dualUnitNormal_dualGraphCurve hab hγ hx, dualInner_eq,
          realUnitNormal_vec2_graph hab hy hx, realUnitTangent_vec2_graph hab hy hx]
        simp only [realPart_sub, dualPart_sub, realPart_mkDualVec, dualPart_mkDualVec,
          realPart_dualSmul, dualPart_dualSmul, realPart_canonicalUnitDualVec,
          dualPart_canonicalUnitDualVec, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
          DualNumber.fst_eps, DualNumber.snd_eps, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          zero_mul, mul_zero, add_zero, zero_add, zero_smul, sub_zero, zero_sub, inner_neg_left,
          real_inner_smul_left, inner_vec2]
        congr 1 <;> dsimp only [ν, y', z'] <;> ring
      rw [dualCurvature_dualGraphCurve hab hγ hx, hNu, hγu, dual_mul_inv_eq hyx_ne]
      change dualNum (y'' / ν ^ 3) (z'' / ν) =
        TrivSqZeroExt.inl α *
          dualNum (ν⁻¹ / y x) (((-ν⁻¹ * y' * (z' + v)) * y x - ν⁻¹ * (z x + v * x)) / y x ^ 2) ↔
        y'' / (1 + y' ^ 2) = α / y x ∧
          z'' + α * (y' / y x) * (z' + v) + α * ((z x + v * x) / y x ^ 2) = 0
      rw [TrivSqZeroExt.ext_iff]
      simp only [fst_dualNum, snd_dualNum, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
      refine and_congr ?_ ?_
      · rw [hν_cube]
        constructor <;> intro h
        · have hm := congrArg (· * ν) h
          field_simp [hν_ne, hyx_ne, hpos1.ne'] at hm ⊢
          exact hm
        · field_simp [hν_ne, hyx_ne, hpos1.ne'] at h ⊢
          exact h
      · constructor <;> intro h
        · have hm := congrArg (· * ν) h
          field_simp [hν_ne, hyx_ne] at hm ⊢
          linarith
        · field_simp [hν_ne, hyx_ne] at h ⊢
          linarith
    exact ⟨fun h ↦ ⟨fun x hx ↦ ((hpt x hx).mp (h x hx)).1, fun x hx ↦ ((hpt x hx).mp (h x hx)).2⟩,
      fun ⟨h1, h2⟩ x hx ↦ (hpt x hx).mpr ⟨h1 x hx, h2 x hx⟩⟩
  constructor
  · intro hcat
    have hpos : ∀ x ∈ Icc a b, 0 < y x := fun x hx ↦ by
      have hm := ((isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat).2.1 x hx
      rwa [realPart_dualGraphCurve, realPart_canonicalUnitDualVec,
        mem_openHalfPlane_vec2_zero_one] at hm
    have hcurv := (isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq hab hα v hγ hpos).mp hcat
    obtain ⟨hy_ode, hz_ode⟩ := (hcurv_ode_iff hpos).mp hcurv
    exact ⟨(isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mpr ⟨hpos, hy_ode⟩, hz_ode⟩
  · rintro ⟨hψ, hz_ode⟩
    obtain ⟨hpos, hy_ode⟩ := (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mp hψ
    exact (isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq hab hα v hγ hpos).mpr
      ((hcurv_ode_iff hpos).mpr ⟨hy_ode, hz_ode⟩)

/-- **Combined coordinate ODE characterization of dual graph $\alpha$-catenaries**: for
$\alpha \neq 0$ and $v \in \mathbb{R}$, a dual graph curve
$\gamma(x) = (x, y(x)) + \varepsilon(w(x), z(x))$ on $[a, b]$ ($a < b$) is a dual $\alpha$-catenary
in direction $\mathbf{u} = (0, 1) + \varepsilon(v, 0)$ if and only if $\gamma$ is admissible on
$[a, b]$, $y > 0$ on $[a, b]$, and $(y, z)$ satisfy the Euclidean and dual Euler–Lagrange ODEs on
$[a, b]$. -/
theorem isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) (v : ℝ) {y w z : ℝ → ℝ} :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) α a b (dualGraphCurve y w z) ↔
      IsAdmissibleCurveOn a b (dualGraphCurve y w z) ∧
        (∀ x ∈ Set.Icc a b, 0 < y x) ∧
        (∀ x ∈ Set.Icc a b,
          derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x /
            (1 + derivWithin y (Set.Icc a b) x ^ 2) = α / y x) ∧
        (∀ x ∈ Set.Icc a b,
          derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x +
            α * (derivWithin y (Set.Icc a b) x / y x) *
              (derivWithin z (Set.Icc a b) x + v) +
            α * ((z x + v * x) / y x ^ 2) = 0) := by
  constructor
  · intro hcat
    have hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z) :=
      ((isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat).1
    obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    obtain ⟨hψ, hz_ode⟩ := (isDualAlphaCatenaryOn_dualGraphCurve_iff_ode hab hα v hγ).mp hcat
    obtain ⟨hpos, hy_ode⟩ := (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mp hψ
    exact ⟨hγ, hpos, hy_ode, hz_ode⟩
  · rintro ⟨hγ, hpos, hy_ode, hz_ode⟩
    obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    have hψ := (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mpr ⟨hpos, hy_ode⟩
    exact (isDualAlphaCatenaryOn_dualGraphCurve_iff_ode hab hα v hγ).mpr ⟨hψ, hz_ode⟩

/-- **Unconditional sufficiency of the coordinate Euler–Lagrange ODE for dual graph
$\alpha$-catenaries**: for every $\alpha \in \mathbb{R}$ (including $\alpha = 0$), if an
admissible dual graph curve $\gamma(x) = (x, y(x)) + \varepsilon(w(x), z(x))$ on $[a, b]$
($a < b$) has real part $\psi(x) = (x, y(x))$ a real $\alpha$-catenary in direction $(0, 1)$ and
satisfies Eq. (11), then $\gamma$ is a dual $\alpha$-catenary in direction
$\mathbf{u} = (0, 1) + \varepsilon(v, 0)$. -/
theorem isDualAlphaCatenaryOn_dualGraphCurve_of_ode {α a b : ℝ} (hab : a < b) (v : ℝ)
    {y w z : ℝ → ℝ} (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z))
    (hψ : IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x)))
    (hz_ode : ∀ x ∈ Set.Icc a b,
      derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x +
        α * (derivWithin y (Set.Icc a b) x / y x) *
          (derivWithin z (Set.Icc a b) x + v) +
        α * ((z x + v * x) / y x ^ 2) = 0) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) α a b (dualGraphCurve y w z) := by
  by_cases hα : α = 0
  · subst hα
    refine isDualAlphaCatenaryOn_of_isRealAlphaCatenaryOn hab hγ (by simpa using hψ) fun _ _ ↦ ?_
    simp only [dualAlphaEnergyPart_zero_alpha]
    exact hasDerivAt_const 0 (0 : ℝ)
  · exact (isDualAlphaCatenaryOn_dualGraphCurve_iff_ode hab hα v hγ).mpr ⟨hψ, hz_ode⟩

end CoordinateEulerLagrange

/-! ### 3. Boundary Counterexamples ($\alpha = 0$ and Non-Transverse Vertical Lines) -/

section Counterexamples

/-- Explicit admissible dual graph curve $\gamma(x) = (x, x + 1) + \varepsilon(-(x^2 + x), x^2 + x)$
demonstrating that at $\alpha = 0$ the dual energy functional imposes no ODE or curvature
restriction beyond admissibility on the dual part. -/
def zeroCatenaryGraphCounterexample (x : ℝ) : DualPlane :=
  dualGraphCurve (fun t ↦ t + 1) (fun t ↦ -(t ^ 2 + t)) (fun t ↦ t ^ 2 + t) x

theorem zeroCatenaryGraphCounterexample_def (x : ℝ) :
    zeroCatenaryGraphCounterexample x =
      dualGraphCurve (fun t ↦ t + 1) (fun t ↦ -(t ^ 2 + t)) (fun t ↦ t ^ 2 + t) x := by rfl

private theorem derivWithin_quad_Icc_zero_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t : ℝ ↦ t ^ 2 + t) (Icc 0 1) x = 2 * x + 1 := by
  have hd : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 + t) (2 * x + 1) (Icc 0 1) x := by
    refine ((hasDerivWithinAt_pow 2 x (s := Icc 0 1)).add
      (hasDerivWithinAt_id x (Icc 0 1))).congr_deriv ?_
    ring
  exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private theorem derivWithin_add_one_Icc_zero_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t : ℝ ↦ t + 1) (Icc 0 1) x = 1 :=
  ((hasDerivWithinAt_id x (Icc 0 1)).add_const 1).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- The curve `zeroCatenaryGraphCounterexample` is smooth and admissible on $[0, 1]$. -/
theorem isAdmissibleCurveOn_zeroCatenaryGraphCounterexample :
    IsAdmissibleCurveOn 0 1 zeroCatenaryGraphCounterexample := by
  change IsAdmissibleCurveOn 0 1
    (dualGraphCurve (fun t ↦ t + 1) (fun t ↦ -(t ^ 2 + t)) (fun t ↦ t ^ 2 + t))
  rw [isAdmissibleCurveOn_dualGraphCurve_iff zero_lt_one]
  refine ⟨contDiffOn_id.add contDiffOn_const, ((contDiffOn_id.pow 2).add contDiffOn_id).neg,
    (contDiffOn_id.pow 2).add contDiffOn_id, fun x hx ↦ ?_⟩
  have hw' : derivWithin (fun t : ℝ ↦ -(t ^ 2 + t)) (Icc 0 1) x = -(2 * x + 1) := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ -(t ^ 2 + t)) (-(2 * x + 1)) (Icc 0 1) x := by
      refine (((hasDerivWithinAt_pow 2 x (s := Icc 0 1)).add
        (hasDerivWithinAt_id x (Icc 0 1))).neg).congr_deriv ?_
      ring
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  rw [hw', derivWithin_add_one_Icc_zero_one hx, derivWithin_quad_Icc_zero_one hx]
  ring

/-- The curve `zeroCatenaryGraphCounterexample` is a stationary dual $0$-catenary on $[0, 1]$ in
direction $\mathbf{u} = (0, 1)$. -/
theorem isDualAlphaCatenaryOn_zeroCatenaryGraphCounterexample :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec 0) 0 0 1 zeroCatenaryGraphCounterexample := by
  refine isDualAlphaCatenaryOn_of_isRealAlphaCatenaryOn zero_lt_one
    isAdmissibleCurveOn_zeroCatenaryGraphCounterexample ?_ fun Γ _ ↦ ?_
  · simp only [realPart_canonicalUnitDualVec, zeroCatenaryGraphCounterexample_def,
      realPart_dualGraphCurve]
    have hy1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t + 1) (Icc 0 1) :=
      contDiffOn_id.add contDiffOn_const
    rw [isRealAlphaCatenaryOn_vec2_graph_iff zero_lt_one hy1]
    refine ⟨fun x hx ↦ by linarith [hx.1], fun x hx ↦ ?_⟩
    have hcon : EqOn (derivWithin (fun t : ℝ ↦ t + 1) (Icc 0 1)) (fun _ ↦ (1 : ℝ)) (Icc 0 1) :=
      fun s hs ↦ derivWithin_add_one_Icc_zero_one hs
    rw [derivWithin_congr hcon (hcon hx),
      (hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    simp
  · simp only [dualAlphaEnergyPart_zero_alpha]
    exact hasDerivAt_const 0 0

/-- At $\alpha = 0$, `zeroCatenaryGraphCounterexample` has $z''(1/2) = 2 \neq 0$, non-affine dual
vertical coordinate $z(x) = x^2 + x$ on $[0, 1]$, and non-vanishing dual curvature
$\kappa_\gamma(1/2) \neq 0$. -/
theorem zeroCatenaryGraphCounterexample_refutes_ode_and_curv :
    derivWithin (derivWithin (fun t : ℝ ↦ t ^ 2 + t) (Set.Icc 0 1)) (Set.Icc 0 1) (1 / 2) = 2 ∧
      (¬ ∃ d₁ d₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 + x = d₁ * x + d₂) ∧
      dualCurvature 0 1 zeroCatenaryGraphCounterexample (1 / 2) ≠
        TrivSqZeroExt.inl (0 : ℝ) *
          (dualInner (dualUnitNormal 0 1 zeroCatenaryGraphCounterexample (1 / 2))
              (canonicalUnitDualVec 0) *
            (dualInner (zeroCatenaryGraphCounterexample (1 / 2)) (canonicalUnitDualVec 0))⁻¹) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdd : derivWithin (derivWithin (fun t : ℝ ↦ t ^ 2 + t) (Icc 0 1)) (Icc 0 1) (1 / 2) = 2 := by
    have hcon : EqOn (derivWithin (fun t : ℝ ↦ t ^ 2 + t) (Icc 0 1))
        (fun s : ℝ ↦ 2 * s + 1) (Icc 0 1) := fun s hs ↦ derivWithin_quad_Icc_zero_one hs
    rw [derivWithin_congr hcon (hcon hhalf)]
    have hd : HasDerivWithinAt (fun s : ℝ ↦ 2 * s + 1) 2 (Icc 0 1) (1 / 2) := by
      simpa using ((hasDerivWithinAt_id (1 / 2 : ℝ) (Icc 0 1)).const_mul 2).add_const 1
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one (1 / 2) hhalf)
  refine ⟨hdd, ?_, ?_⟩
  · rintro ⟨d₁, d₂, haff⟩
    have h0 := haff 0 ⟨le_rfl, zero_le_one⟩
    have h1 := haff 1 ⟨zero_le_one, le_rfl⟩
    have hm := haff (1 / 2) hhalf
    linarith
  · intro hcurv
    have hsnd := congrArg TrivSqZeroExt.snd hcurv
    have hcurv_eq := dualCurvature_dualGraphCurve zero_lt_one
      isAdmissibleCurveOn_zeroCatenaryGraphCounterexample hhalf
    change dualCurvature 0 1 zeroCatenaryGraphCounterexample (1 / 2) = _ at hcurv_eq
    rw [hcurv_eq, snd_dualNum, hdd] at hsnd
    simp only [TrivSqZeroExt.inl_zero, zero_mul, TrivSqZeroExt.snd_zero] at hsnd
    have hpos : (0 : ℝ) < 2 / √(1 + derivWithin (fun t : ℝ ↦ t + 1) (Icc 0 1) (1 / 2) ^ 2) :=
      div_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))
    linarith

/-- Explicit vertical admissible curve $\gamma(s) = (0, s) + \varepsilon(\log(s + 1), 0)$ whose
real part is parallel to $\mathrm{Re}(\mathbf{u}) = (0, 1)$, so $\langle N_\psi,
\mathrm{Re}(\mathbf{u}) \rangle \equiv 0$. -/
noncomputable def verticalCatenaryCounterexample (s : ℝ) : DualPlane :=
  mkDualVec (vec2 0 s) (vec2 (Real.log (s + 1)) 0)

theorem verticalCatenaryCounterexample_def (s : ℝ) :
    verticalCatenaryCounterexample s =
      mkDualVec (vec2 0 s) (vec2 (Real.log (s + 1)) 0) := by rfl

private theorem one_lt_two_real : (1 : ℝ) < 2 := one_lt_two

private theorem derivWithin_realPart_vertical {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    derivWithin (fun t ↦ realPart (verticalCatenaryCounterexample t)) (Icc 1 2) s = vec2 0 1 := by
  have heq : (fun t ↦ realPart (verticalCatenaryCounterexample t)) = fun t ↦ vec2 0 t :=
    funext fun t ↦ by rw [verticalCatenaryCounterexample_def, realPart_mkDualVec]
  rw [heq]
  exact (hasDerivWithinAt_vec2 (hasDerivWithinAt_const s (Icc 1 2) (0 : ℝ))
    (hasDerivWithinAt_id s (Icc 1 2))).derivWithin (uniqueDiffOn_Icc one_lt_two_real s hs)

private theorem derivWithin_dualPart_vertical {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    derivWithin (fun t ↦ dualPart (verticalCatenaryCounterexample t)) (Icc 1 2) s =
      vec2 (s + 1)⁻¹ 0 := by
  have heq : (fun t ↦ dualPart (verticalCatenaryCounterexample t)) =
      fun t ↦ vec2 (Real.log (t + 1)) 0 :=
    funext fun t ↦ by rw [verticalCatenaryCounterexample_def, dualPart_mkDualVec]
  rw [heq]
  have hlog : HasDerivWithinAt (fun t : ℝ ↦ Real.log (t + 1)) (s + 1)⁻¹ (Icc 1 2) s := by
    refine (((hasDerivWithinAt_id s (Icc 1 2)).add_const (1 : ℝ)).log
      (by simp only [id_eq]; linarith [hs.1])).congr_deriv ?_
    simp [one_div]
  exact (hasDerivWithinAt_vec2 hlog (hasDerivWithinAt_const s (Icc 1 2) (0 : ℝ))).derivWithin
    (uniqueDiffOn_Icc one_lt_two_real s hs)

/-- The vertical curve `verticalCatenaryCounterexample` is smooth and admissible on $[1, 2]$. -/
theorem isAdmissibleCurveOn_verticalCatenaryCounterexample :
    IsAdmissibleCurveOn 1 2 verticalCatenaryCounterexample := by
  rw [isAdmissibleCurveOn_iff]
  have hsm : ContDiffOn ℝ ∞ verticalCatenaryCounterexample (Icc 1 2) := by
    rw [contDiffOn_dualSpace_iff]
    have hr : (fun t ↦ realPart (verticalCatenaryCounterexample t)) = fun t ↦ vec2 0 t :=
      funext fun t ↦ by rw [verticalCatenaryCounterexample_def, realPart_mkDualVec]
    have hd : (fun t ↦ dualPart (verticalCatenaryCounterexample t)) =
        fun t ↦ vec2 (Real.log (t + 1)) 0 :=
      funext fun t ↦ by rw [verticalCatenaryCounterexample_def, dualPart_mkDualVec]
    rw [hr, hd, contDiffOn_vec2_iff, contDiffOn_vec2_iff]
    exact ⟨⟨contDiffOn_const, contDiffOn_id⟩,
      ⟨(contDiffOn_id.add contDiffOn_const).log fun t ht ↦ by
        simp only [id_eq]; linarith [ht.1], contDiffOn_const⟩⟩
  refine ⟨hsm, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [derivWithin_realPart_vertical hs]; simp [vec2_eq_zero_iff]
  · rw [derivWithin_realPart_vertical hs, derivWithin_dualPart_vertical hs, inner_vec2]; ring

private theorem frenet_verticalCatenaryCounterexample {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    ‖derivWithin (fun t ↦ realPart (verticalCatenaryCounterexample t)) (Icc 1 2) s‖ = 1 ∧
      dualUnitNormal 1 2 verticalCatenaryCounterexample s =
        mkDualVec (vec2 (-1) 0) (vec2 0 (s + 1)⁻¹) ∧
      dualCurvature 1 2 verticalCatenaryCounterexample s = dualNum 0 ((s + 1) ^ 2)⁻¹ ∧
      dualInner (verticalCatenaryCounterexample s) (canonicalUnitDualVec 0) = dualNum s 0 ∧
      dualInner (dualUnitNormal 1 2 verticalCatenaryCounterexample s)
        (canonicalUnitDualVec 0) = dualNum 0 (s + 1)⁻¹ := by
  have hγ := isAdmissibleCurveOn_verticalCatenaryCounterexample
  have hspd : ∀ r ∈ Icc (1 : ℝ) 2,
      ‖derivWithin (fun t ↦ realPart (verticalCatenaryCounterexample t)) (Icc 1 2) r‖ = 1 :=
    fun r hr ↦ by rw [derivWithin_realPart_vertical hr, norm_vec2]; norm_num
  have hT_real : ∀ r ∈ Icc (1 : ℝ) 2,
      realUnitTangent 1 2 (fun t ↦ realPart (verticalCatenaryCounterexample t)) r = vec2 0 1 :=
    fun r hr ↦ by rw [realUnitTangent_def, hspd r hr, inv_one, one_smul,
      derivWithin_realPart_vertical hr]
  have hN_real : ∀ r ∈ Icc (1 : ℝ) 2,
      realUnitNormal 1 2 (fun t ↦ realPart (verticalCatenaryCounterexample t)) r = vec2 (-1) 0 :=
    fun r hr ↦ by rw [realUnitNormal_def, hT_real r hr, rot90_vec2]
  have hμ : ∀ r ∈ Icc (1 : ℝ) 2,
      normalDualSpeed 1 2 verticalCatenaryCounterexample r = -(r + 1)⁻¹ := fun r hr ↦ by
    rw [normalDualSpeed_def, derivWithin_dualPart_vertical hr, hN_real r hr, hspd r hr,
      inner_vec2]
    ring
  have hκ_real : realSignedCurvature 1 2
      (fun t ↦ realPart (verticalCatenaryCounterexample t)) s = 0 := by
    rw [realSignedCurvature_def]
    have hcon : EqOn (realUnitTangent 1 2 fun t ↦ realPart (verticalCatenaryCounterexample t))
        (fun _ ↦ vec2 0 1) (Icc 1 2) := fun r hr ↦ hT_real r hr
    rw [derivWithin_congr hcon (hcon hs),
      (hasDerivWithinAt_const s (Icc 1 2) (vec2 0 1)).derivWithin
        (uniqueDiffOn_Icc one_lt_two_real s hs), inner_zero_left, zero_div]
  have hμ' : derivWithin (normalDualSpeed 1 2 verticalCatenaryCounterexample) (Icc 1 2) s =
      ((s + 1) ^ 2)⁻¹ := by
    have hcon : EqOn (normalDualSpeed 1 2 verticalCatenaryCounterexample)
        (fun r : ℝ ↦ -(r + 1)⁻¹) (Icc 1 2) := fun r hr ↦ hμ r hr
    rw [derivWithin_congr hcon (hcon hs)]
    have hd : HasDerivWithinAt (fun r : ℝ ↦ -(r + 1)⁻¹) (((s + 1) ^ 2)⁻¹) (Icc 1 2) s := by
      refine ((((hasDerivWithinAt_id s (Icc 1 2)).add_const (1 : ℝ)).inv
        (by simp only [id_eq]; linarith [hs.1])).neg).congr_deriv ?_
      simp only [id_eq]; ring
    exact hd.derivWithin (uniqueDiffOn_Icc one_lt_two_real s hs)
  have hN : dualUnitNormal 1 2 verticalCatenaryCounterexample s =
      mkDualVec (vec2 (-1) 0) (vec2 0 (s + 1)⁻¹) := by
    rw [hγ.dualUnitNormal_eq one_lt_two_real hs, hN_real s hs, hT_real s hs, hμ s hs]
    apply dualSpace_ext <;> simp [← vec2_smul]
  refine ⟨hspd s hs, hN, ?_, ?_, ?_⟩
  · rw [hγ.dualCurvature_eq one_lt_two_real hs, hκ_real, hμ', hspd s hs, div_one]
  · rw [verticalCatenaryCounterexample_def, dualInner_eq, realPart_mkDualVec, dualPart_mkDualVec,
      realPart_canonicalUnitDualVec, dualPart_canonicalUnitDualVec]
    simp only [inner_vec2]; congr 1 <;> ring
  · rw [hN, dualInner_eq, realPart_mkDualVec, dualPart_mkDualVec, realPart_canonicalUnitDualVec,
      dualPart_canonicalUnitDualVec]
    simp only [inner_vec2]; congr 1 <;> ring

private theorem hasDerivWithinAt_param_t_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b))
    {ρ t : ℝ} (hρ : ρ ∈ Ioo (-δ) δ) (ht : t ∈ Icc a b) : HasDerivWithinAt (F ρ)
      (fderivWithin ℝ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b) (ρ, t) (0, 1)) (Icc a b) t :=
  ((hF (ρ, t) ⟨hρ, ht⟩).differentiableWithinAt
    infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Icc a b) ρ).prodMk (hasDerivWithinAt_id t (Icc a b)))
    (by intro _ hs; exact ⟨hρ, hs⟩)

private theorem hasDerivAt_param_derivWithin_zero_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun ρ ↦ derivWithin (F ρ) (Icc a b) t)
      (derivWithin (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (Icc a b) t) 0 := by
  let S := Ioo (-δ) δ ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let DF := fderivWithin ℝ (Function.uncurry F) S
  have hDDF : HasFDerivWithinAt DF (fderivWithin ℝ DF S (0, t)) S (0, t) :=
    (((hF.fderivWithin hS top_add_one_le_infty) (0, t) ⟨h0, ht⟩).differentiableWithinAt
      infty_ne_zero).hasFDerivWithinAt
  have hd1 := ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt
    (0, t) hDDF |>.comp_hasDerivWithinAt 0 ((hasDerivWithinAt_id 0 (Ioo (-δ) δ)).prodMk
    (hasDerivWithinAt_const 0 (Ioo (-δ) δ) t)) (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt
    (isOpen_Ioo.mem_nhds h0)
  have hd1' : HasDerivAt (fun ρ ↦ derivWithin (F ρ) (Icc a b) t)
      (fderivWithin ℝ DF S (0, t) (1, 0) (0, 1)) 0 :=
    hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun ρ hρ ↦
      (hasDerivWithinAt_param_t_local hF hρ ht).derivWithin (uniqueDiffOn_Icc hab t ht))
  have hd2 := (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt
    (0, t) hDDF |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).prodMk
    (hasDerivWithinAt_id t (Icc a b))) (by intro _ hs; exact ⟨h0, hs⟩)
  have heq : EqOn (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (fun s ↦ DF (0, s) (1, 0)) (Icc a b) :=
    fun s hs ↦ (hasDerivAt_param_rho_local hF h0 hs).deriv
  have hRHS : derivWithin (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (Icc a b) t =
      fderivWithin ℝ DF S (0, t) (0, 1) (1, 0) := by
    rw [derivWithin_congr heq (heq ht)]; exact hd2.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hcl : ((0 : ℝ), t) ∈ closure (interior S) := by
    rw [interior_prod_eq, isOpen_Ioo.interior_eq, interior_Icc, closure_prod_eq,
      closure_Ioo (by linarith : -δ ≠ δ), closure_Ioo hab.ne]; exact ⟨⟨by linarith, hδ.le⟩, ht⟩
  have hsymm := (hF (0, t) ⟨h0, ht⟩).isSymmSndFDerivWithinAt (by simp) hS hcl ⟨h0, ht⟩ (1, 0) (0, 1)
  exact hd1'.congr_deriv (hsymm.trans hRHS.symm)

/-- The vertical curve `verticalCatenaryCounterexample` is a stationary dual catenary ($\alpha = 1$)
on $[1, 2]$ in direction $\mathbf{u} = (0, 1)$. -/
theorem isDualCatenaryOn_verticalCatenaryCounterexample :
    IsDualCatenaryOn (canonicalUnitDualVec 0) 1 2 verticalCatenaryCounterexample := by
  let u := canonicalUnitDualVec 0
  let γ := verticalCatenaryCounterexample
  have hγ := isAdmissibleCurveOn_verticalCatenaryCounterexample
  have hu : IsUnitDualVec u := isUnitDualVec_canonicalUnitDualVec 0
  have hpos : ∀ s ∈ Icc (1 : ℝ) 2, realPart (γ s) ∈ openHalfPlane (realPart u) := fun s hs ↦ by
    dsimp only [γ, u]
    rw [verticalCatenaryCounterexample_def, realPart_mkDualVec, realPart_canonicalUnitDualVec,
      mem_openHalfPlane_vec2_zero_one]
    linarith [hs.1]
  rw [isDualCatenaryOn_iff, isDualAlphaCatenaryOn_iff]
  refine ⟨hγ, hpos, fun Γ hΓ ↦ ?_⟩
  have hfv := hasDerivAt_dualAlphaEnergy_variation (α := 1) one_lt_two_real hu hγ hpos hΓ
  obtain ⟨hΓ0, δ, hδ, hΓ_sm, hΓ_prop⟩ := (isSmoothAdmissibleVariationOn_iff _ _ _ _).mp hΓ
  have h0_δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let η : ℝ → DualPlane := fun s ↦ deriv (fun ρ ↦ Γ ρ s) 0
  have hη_sm : ContDiffOn ℝ ∞ η (Icc 1 2) :=
    contDiffOn_deriv_param_local one_lt_two_real hδ hΓ_sm
  have hη_end : ∀ s₀, (∀ ρ ∈ Ioo (-δ) δ, Γ ρ s₀ = γ s₀) → η s₀ = 0 := fun s₀ hs₀ ↦ by
    have heq : (fun ρ ↦ Γ ρ s₀) =ᶠ[nhds 0] fun _ ↦ γ s₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_δ) hs₀
    dsimp only [η]; rw [heq.deriv_eq]; simp
  have hη1 : η 1 = 0 := hη_end 1 fun ρ hρ ↦ (hΓ_prop ρ hρ).1
  have hη2 : η 2 = 0 := hη_end 2 fun ρ hρ ↦ (hΓ_prop ρ hρ).2.1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  let dotX : ℝ → ℝ := fun s ↦ p0 (realPart (η s))
  let dotZ : ℝ → ℝ := fun s ↦ p1 (dualPart (η s))
  have hη_real_sm : ContDiffOn ℝ ∞ (fun s ↦ realPart (η s)) (Icc 1 2) := by
    have h := (realPartCLM 2).contDiff.comp_contDiffOn hη_sm
    simpa only [Function.comp_def, realPartCLM_apply] using h
  have hη_dual_sm : ContDiffOn ℝ ∞ (fun s ↦ dualPart (η s)) (Icc 1 2) := by
    have h := (dualPartCLM 2).contDiff.comp_contDiffOn hη_sm
    simpa only [Function.comp_def, dualPartCLM_apply] using h
  have hdotX_sm : ContDiffOn ℝ ∞ dotX (Icc 1 2) := p0.contDiff.comp_contDiffOn hη_real_sm
  have hdotZ_sm : ContDiffOn ℝ ∞ dotZ (Icc 1 2) := p1.contDiff.comp_contDiffOn hη_dual_sm
  have hort_var : ∀ s ∈ Icc (1 : ℝ) 2,
      derivWithin dotX (Icc 1 2) s * (s + 1)⁻¹ + derivWithin dotZ (Icc 1 2) s = 0 := by
    intro s hs
    let Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ realPart (Γ ρ t)
    let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ dualPart (Γ ρ t)
    have hΨ_sm : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioo (-δ) δ ×ˢ Icc 1 2) :=
      ((realPartCLM 2).contDiff.comp_contDiffOn hΓ_sm).congr
        (fun ⟨_, _⟩ _ ↦ by simp [Ψ, realPartCLM_apply])
    have hΦ_sm : ContDiffOn ℝ ∞ (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ Icc 1 2) :=
      ((dualPartCLM 2).contDiff.comp_contDiffOn hΓ_sm).congr
        (fun ⟨_, _⟩ _ ↦ by simp [Φ, dualPartCLM_apply])
    have hΨ_eta : ∀ t ∈ Icc (1 : ℝ) 2, deriv (fun ρ ↦ Ψ ρ t) 0 = realPart (η t) := fun t ht ↦ by
      have hd := hasDerivAt_param_rho_local hΓ_sm h0_δ ht
      simpa only [Function.comp_def, realPartCLM_apply] using
        ((realPartCLM 2).hasFDerivAt.comp_hasDerivAt 0 (hd.congr_deriv hd.deriv.symm)).deriv
    have hΦ_eta : ∀ t ∈ Icc (1 : ℝ) 2, deriv (fun ρ ↦ Φ ρ t) 0 = dualPart (η t) := fun t ht ↦ by
      have hd := hasDerivAt_param_rho_local hΓ_sm h0_δ ht
      simpa only [Function.comp_def, dualPartCLM_apply] using
        ((dualPartCLM 2).hasFDerivAt.comp_hasDerivAt 0 (hd.congr_deriv hd.deriv.symm)).deriv
    have hdΨ := (hasDerivAt_param_derivWithin_zero_local one_lt_two_real hδ hΨ_sm hs).congr_deriv
      (derivWithin_congr hΨ_eta (hΨ_eta s hs))
    have hdΦ := (hasDerivAt_param_derivWithin_zero_local one_lt_two_real hδ hΦ_sm hs).congr_deriv
      (derivWithin_congr hΦ_eta (hΦ_eta s hs))
    have hΨ0 : derivWithin (Ψ 0) (Icc 1 2) s = vec2 0 1 :=
      (derivWithin_congr (fun t ht ↦ congrArg realPart (hΓ0 t ht))
        (congrArg realPart (hΓ0 s hs))).trans (derivWithin_realPart_vertical hs)
    have hΦ0 : derivWithin (Φ 0) (Icc 1 2) s = vec2 (s + 1)⁻¹ 0 :=
      (derivWithin_congr (fun t ht ↦ congrArg dualPart (hΓ0 t ht))
        (congrArg dualPart (hΓ0 s hs))).trans (derivWithin_dualPart_vertical hs)
    have hin := hdΨ.inner ℝ hdΦ
    rw [hΨ0, hΦ0] at hin
    have hzero_ev : HasDerivAt (fun ρ ↦ ⟪derivWithin (Ψ ρ) (Icc 1 2) s,
        derivWithin (Φ ρ) (Icc 1 2) s⟫_ℝ) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_δ) fun ρ hρ ↦
          (hΓ_prop ρ hρ).2.2.inner_derivWithin_eq_zero hs)
    have hlin := hin.unique hzero_ev
    have hdX : p0 (derivWithin (fun t ↦ realPart (η t)) (Icc 1 2) s) =
        derivWithin dotX (Icc 1 2) s :=
      ((p0.hasFDerivAt.comp_hasDerivWithinAt s
        ((hη_real_sm s hs).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc one_lt_two_real s hs)).symm
    have hdZ : p1 (derivWithin (fun t ↦ dualPart (η t)) (Icc 1 2) s) =
        derivWithin dotZ (Icc 1 2) s :=
      ((p1.hasFDerivAt.comp_hasDerivWithinAt s
        ((hη_dual_sm s hs).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc one_lt_two_real s hs)).symm
    rw [← vec2_eta (derivWithin (fun t ↦ realPart (η t)) (Icc 1 2) s),
      ← vec2_eta (derivWithin (fun t ↦ dualPart (η t)) (Icc 1 2) s),
      inner_vec2, inner_vec2] at hlin
    simp only [zero_mul, mul_zero, one_mul, add_zero, zero_add] at hlin
    change p1 (derivWithin (fun t ↦ dualPart (η t)) (Icc 1 2) s) +
      p0 (derivWithin (fun t ↦ realPart (η t)) (Icc 1 2) s) * (s + 1)⁻¹ = 0 at hlin
    rw [hdX, hdZ, add_comm] at hlin
    exact hlin
  let G : ℝ → ℝ := fun s ↦ dotZ s + dotX s * (s + 1)⁻¹
  have hG1 : G 1 = 0 := by simp [G, dotX, dotZ, hη1]
  have hG2 : G 2 = 0 := by simp [G, dotX, dotZ, hη2]
  have hG_cont : ContinuousOn G (Icc 1 2) :=
    hdotZ_sm.continuousOn.add (hdotX_sm.continuousOn.mul
      ((continuousOn_id.add continuousOn_const).inv₀ fun s hs ↦ by
        simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
  have hG_deriv : ∀ s ∈ Ioo (1 : ℝ) 2, HasDerivAt G (-dotX s / (s + 1) ^ 2) s := fun s hs ↦ by
    have hs_Icc := Ioo_subset_Icc_self hs
    have hdZ := (((hdotZ_sm s hs_Icc).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hdX := (((hdotX_sm s hs_Icc).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hdinv : HasDerivAt (fun r : ℝ ↦ (r + 1)⁻¹) (-1 / (s + 1) ^ 2) s := by
      refine (((hasDerivAt_id s).add_const (1 : ℝ)).inv
        (by simp only [id_eq]; linarith [hs.1])).congr_deriv ?_
      simp only [id_eq]
    refine (hdZ.add (hdX.mul hdinv)).congr_deriv ?_
    linear_combination hort_var s hs_Icc
  have hint_scalar : (∫ s in (1 : ℝ)..2, -dotX s / (s + 1) ^ 2) = 0 := by
    have hint : IntervalIntegrable (fun s ↦ -dotX s / (s + 1) ^ 2) volume 1 2 :=
      (hdotX_sm.continuousOn.neg.div ((continuousOn_id.add continuousOn_const).pow 2)
        fun s hs ↦ pow_ne_zero 2 (by simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
        |>.intervalIntegrable_of_Icc one_lt_two_real.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le one_lt_two_real.le hG_cont hG_deriv
      hint, hG2, hG1, sub_self]
  have hint_eq : (∫ s in (1 : ℝ)..2,
      TrivSqZeroExt.inl ‖derivWithin (fun r ↦ realPart (γ r)) (Icc 1 2) s‖ *
        dualRpow (dualInner u (γ s)) 1 * (TrivSqZeroExt.inl (1 : ℝ) *
          (dualInner (dualUnitNormal 1 2 γ s) u * (dualInner (γ s) u)⁻¹) -
            dualCurvature 1 2 γ s) *
        dualInner (dualUnitNormal 1 2 γ s) (η s)) = 0 := by
    have hcon : ∀ s ∈ Icc (1 : ℝ) 2,
        TrivSqZeroExt.inl ‖derivWithin (fun r ↦ realPart (γ r)) (Icc 1 2) s‖ *
          dualRpow (dualInner u (γ s)) 1 * (TrivSqZeroExt.inl (1 : ℝ) *
            (dualInner (dualUnitNormal 1 2 γ s) u * (dualInner (γ s) u)⁻¹) -
              dualCurvature 1 2 γ s) *
          dualInner (dualUnitNormal 1 2 γ s) (η s) =
        (TrivSqZeroExt.inrCLM ℝ ℝ) (-dotX s / (s + 1) ^ 2) := by
      intro s hs
      obtain ⟨hspd, hN, hκ, hγu, hNu⟩ := frenet_verticalCatenaryCounterexample hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hs1_ne : (s + 1 : ℝ) ≠ 0 := by linarith [hs.1]
      have huγ : dualInner u (γ s) = dualNum s 0 := by rw [dualInner_comm]; exact hγu
      have hNη_fst : (dualInner (dualUnitNormal 1 2 γ s) (η s)).fst = -dotX s := by
        dsimp only [γ, dotX, p0]
        rw [fst_dualInner, hN, realPart_mkDualVec, ← vec2_eta (realPart (η s)), inner_vec2]
        simp
      have hq := dual_mul_inv_eq (a := 0) (b := (s + 1)⁻¹) (c := s) (d := 0) hs_pos.ne'
      have hrp : dualRpow (dualNum s 0) 1 = dualNum s 0 := dualRpow_one (by simp [hs_pos])
      dsimp only [γ, u] at hspd hκ hNu hγu huγ hNη_fst ⊢
      rw [hspd, huγ, hrp, hNu, hγu, hq, hκ]
      ext
      · simp
      · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
          TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, fst_dualNum,
          snd_dualNum, TrivSqZeroExt.inrCLM_apply, TrivSqZeroExt.snd_inr, hNη_fst]
        field_simp [hs_pos.ne', hs1_ne]
        ring
    have hint_s : IntervalIntegrable (fun s ↦ -dotX s / (s + 1) ^ 2) volume 1 2 :=
      (hdotX_sm.continuousOn.neg.div ((continuousOn_id.add continuousOn_const).pow 2)
        fun s hs ↦ pow_ne_zero 2 (by simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
        |>.intervalIntegrable_of_Icc one_lt_two_real.le
    rw [intervalIntegral.integral_congr fun s hs ↦ hcon s (uIcc_of_le one_lt_two_real.le ▸ hs),
      (TrivSqZeroExt.inrCLM ℝ ℝ).intervalIntegral_comp_comm hint_s, hint_scalar, map_zero]
  rwa [hint_eq] at hfv

/-- At every $s \in [1, 2]$, the stationary vertical catenary `verticalCatenaryCounterexample`
violates the geometric curvature identity
$\kappa_\gamma(s) = \langle N_\gamma(s), \mathbf{u} \rangle / \langle \gamma(s), \mathbf{u}
\rangle$. -/
theorem verticalCatenaryCounterexample_refutes_curvature_eq :
    ∀ s ∈ Set.Icc (1 : ℝ) 2,
      dualCurvature 1 2 verticalCatenaryCounterexample s ≠
        TrivSqZeroExt.inl (1 : ℝ) *
          (dualInner (dualUnitNormal 1 2 verticalCatenaryCounterexample s)
              (canonicalUnitDualVec 0) *
            (dualInner (verticalCatenaryCounterexample s) (canonicalUnitDualVec 0))⁻¹) := by
  intro s hs heq
  obtain ⟨_, _, hκ, hγu, hNu⟩ := frenet_verticalCatenaryCounterexample hs
  have hs_pos : 0 < s := by linarith [hs.1]
  have hs1_ne : (s + 1 : ℝ) ≠ 0 := by linarith [hs.1]
  rw [hκ, hNu, hγu, dual_mul_inv_eq hs_pos.ne'] at heq
  have hsnd := congrArg TrivSqZeroExt.snd heq
  simp only [snd_dualNum, DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    fst_dualNum, zero_mul, add_zero] at hsnd
  field_simp [hs_pos.ne', hs1_ne] at hsnd
  linarith

end Counterexamples

end Papers.arxiv_2603_02107
