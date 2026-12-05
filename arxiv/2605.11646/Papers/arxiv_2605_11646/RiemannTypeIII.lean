module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.RiemannTypeII

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Riemann-Type Stationary Surfaces of Type III and Dilation Reduction

Explicit horizontal-circle foliation, global harmonic graph representation, 180-degree
Schwarz-reflection extension, boundary-line and planar-end asymptotics for the Riemann-type
stationary surfaces of Type III (`typeIIIFoliation`, `typeIIIExtendedSurface`, `typeIIIHeight`),
and one-parameter dilation reductions for Types I, II, and III.

## Main declarations

- Type III (`\ref{t7}`): `typeIIIa`, `typeIIIr`, `typeIIIDomain`, `typeIIIParam`,
  `typeIIIFoliation`, `typeIIISurface`, `isDirichletCAMC_typeIIIFoliation`, `rotYAxis`,
  `typeIIIExtendedSurface`, `typeIIIHeight`, `harmonicAt_typeIIIHeight`,
  `isDirichletCAMCOn_typeIIIHeight`, `graphImmersion_typeIIIHeight_image`, and all five properties
  of Theorem `\ref{t7}`.
- Dilation remark: `typeIParam_dilation_scaling`, `typeIParam_dilation_elim_c`,
  `typeIIParam_dilation_scaling`, `typeIIParam_translate_dilation_to_unit`,
  `typeIISurface_translate_dilation_eq_unit`, `typeIIIParam_dilation_scaling`,
  `typeIIIParam_dilation_elim_c`, `typeIIISurface_dilation_elim_c`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 3 (`\label{s3}`): Theorem `\ref{t7}` (`\eqref{rie3}`)
and the dilation-reduction remark.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_11646

open Filter Function InnerProductSpace Laplacian Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Analytic and Geometric Helpers -/

private lemma exists_cos_sin_of_sq_add_sq_eq_one {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = α ∧ Real.sin θ = β := by
  let φ := Real.arccos α
  have hcos : Real.cos φ = α := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin φ = |β| := by
    rw [Real.sin_arccos, show 1 - α ^ 2 = β ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hβ : 0 ≤ β
  · exact ⟨φ, hcos, by rwa [abs_of_nonneg hβ] at hsin⟩
  · exact ⟨-φ, by rw [Real.cos_neg, hcos],
      by rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hβ), neg_neg]⟩

private lemma second_coord_deriv_eq_fderiv {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p)
    (i : Fin 2) :
    let e : ℝ² := EuclideanSpace.single i 1
    let γ : ℝ → ℝ² := fun t ↦ p + (t - p i) • e
    deriv (fun x ↦ deriv (fun t ↦ f (γ t)) x) (p i) = fderiv ℝ (fderiv ℝ f) p e e := by
  intro e γ
  have hγ_p : γ (p i) = p := by simp [γ]
  have hγ_d : ∀ x : ℝ, HasDerivAt γ e x := fun x ↦ by
    simpa [γ] using (hasDerivAt_const x p).fun_add
      (((hasDerivAt_id x).sub_const (p i)).smul_const e)
  have hf_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hev : (fun x ↦ deriv (fun t ↦ f (γ t)) x) =ᶠ[𝓝 (p i)] fun x ↦ fderiv ℝ f (γ x) e := by
    filter_upwards [(hγ_d (p i)).continuousAt.eventually (hγ_p.symm ▸ hf_ev)] with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt x (hγ_d x)).deriv
  have h2f := hf.hasFDerivAt_fderiv_apply le_rfl e
  have h2γ : HasDerivAt (fun x ↦ fderiv ℝ f (γ x) e) (fderiv ℝ (fderiv ℝ f) p e e) (p i) :=
    ((hγ_p.symm ▸ h2f).comp_hasDerivAt (p i) (hγ_d (p i))).congr_deriv (by simp [hγ_p])
  exact (h2γ.congr_of_eventuallyEq hev).deriv

private lemma laplacian_eq_coord_derivs {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) :
    Δ f p =
      deriv (fun x ↦ deriv (fun t ↦ f (toLp 2 ![t, p 1])) x) (p 0) +
        deriv (fun y ↦ deriv (fun t ↦ f (toLp 2 ![p 0, t])) y) (p 1) := by
  have hL := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f := f)
    (EuclideanSpace.basisFun (Fin 2) ℝ)) p
  rw [hL, Fin.sum_univ_two]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hγ0 : (fun t : ℝ ↦ p + (t - p 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      fun t ↦ toLp 2 ![t, p 1] := by funext t; ext k; fin_cases k <;> simp
  have hγ1 : (fun t : ℝ ↦ p + (t - p 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun t ↦ toLp 2 ![p 0, t] := by funext t; ext k; fin_cases k <;> simp
  rw [← second_coord_deriv_eq_fderiv hf 0, ← second_coord_deriv_eq_fderiv hf 1, hγ0, hγ1]

private lemma graphImmersion_toLp2 (u : ℝ² → ℝ) (p : ℝ²) :
    TauCeti.graphImmersion u p = toLp 2 ![p 0, p 1, u p] := by
  ext k; fin_cases k
  · simpa using TauCeti.graphImmersion_castSucc (u := u) (x := p) 0
  · simpa using TauCeti.graphImmersion_castSucc (u := u) (x := p) 1
  · exact TauCeti.graphImmersion_last (u := u) (x := p)

private lemma isDirichletCAMCOn_graphImmersion_of_harmonicAt {u : ℝ² → ℝ} {U : Set ℝ²}
    (hu : ∀ p ∈ U, HarmonicAt u p) :
    IsDirichletCAMCOn (TauCeti.graphImmersion u) 0 U := by
  rw [isDirichletCAMCOn_iff]; intro p hp
  have hud := (hu p hp).1.differentiableAt (by norm_num)
  have hN : normalCross (TauCeti.graphImmersion u) p =
      toLp 2 ![-fderiv ℝ u p (EuclideanSpace.single 0 1),
        -fderiv ℝ u p (EuclideanSpace.single 1 1), 1] := by
    have hX0 : paramTangent (TauCeti.graphImmersion u) p 0 =
        toLp 2 ![1, 0, fderiv ℝ u p (EuclideanSpace.single 0 1)] := by
      rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud]
      ext k; fin_cases k <;> simp [Fin.snoc]
    have hX1 : paramTangent (TauCeti.graphImmersion u) p 1 =
        toLp 2 ![0, 1, fderiv ℝ u p (EuclideanSpace.single 1 1)] := by
      rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud]
      ext k; fin_cases k <;> simp [Fin.snoc]
    rw [normalCross_def, hX0, hX1]; ext k; fin_cases k <;> simp [cross_apply]
  have hnc : normalCross (TauCeti.graphImmersion u) p ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0; rw [hN] at h2; norm_num at h2
  have hν : unitNormal (TauCeti.graphImmersion u) p 2 ≠ 0 := by
    rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul, hN]
    simp [inv_ne_zero (norm_ne_zero_iff.mpr (hN ▸ hnc))]
  exact ⟨hnc, hν, dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt (hu p hp)⟩

private lemma isDirichletCAMC_horizCircle_zero {I : Set ℝ} {a r : ℝ → ℝ}
    (hopen : IsOpen I) (hne : I.Nonempty) (hconn : IsPreconnected I)
    (ha : ContDiffOn ℝ ⊤ a I) (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hθ₀ : ∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ ≠ 0)
    (heq : ∀ s ∈ I, ∀ θ : ℝ,
      (deriv r s + deriv a s * Real.cos θ) ^ 2 + (deriv a s * Real.sin θ) ^ 2 =
        r s * (deriv (deriv r) s + deriv (deriv a) s * Real.cos θ)) :
    (horizCircleFoliation I a (fun _ ↦ 0) r hopen hne hconn ha contDiffOn_const hr hr_pos)
      |>.IsDirichletCAMC 0 := by
  rw [CyclicFoliation.isDirichletCAMC_iff]
  simp only [horizCircleFoliation_domain, horizCircleFoliation_param]
  refine ⟨fun s hs ↦ ?_, fun s hs θ hν ↦ ?_⟩
  · rcases hθ₀ s hs with ⟨θ, hq⟩
    have had := (ha.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)
    have hrd := (hr.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)
    have hnc := normalCross_horizCircleParam had (differentiableAt_const (0 : ℝ)) hrd θ
    have hnc_ne := normalCross_horizCircleParam_ne_zero had (differentiableAt_const (0 : ℝ)) hrd
      (hr_pos s hs).ne' θ
    refine ⟨θ, ?_⟩
    rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul, hnc]
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hnc ▸ hnc_ne))) ?_
    simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, Matrix.cons_val_zero, deriv_const', zero_mul, add_zero]
    exact mul_ne_zero (hr_pos s hs).ne' hq
  · have ha2 : ContDiffAt ℝ 2 a s := (ha.contDiffAt (hopen.mem_nhds hs)).of_le (by simp)
    have hr2 : ContDiffAt ℝ 2 r s := (hr.contDiffAt (hopen.mem_nhds hs)).of_le (by simp)
    have hnc := normalCross_horizCircleParam (ha2.differentiableAt (by norm_num))
      (differentiableAt_const (0 : ℝ)) (hr2.differentiableAt (by norm_num)) θ
    have hq : deriv r s + deriv a s * Real.cos θ + deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.sin θ ≠
        0 := fun h0 ↦ hν (by
      rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul, hnc]
      simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Matrix.cons_val_succ, Matrix.cons_val_zero, h0, mul_zero])
    have hiff := horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff (Λ := 0) ha2
      contDiffAt_const hr2 (hr_pos s hs) hq
    dsimp only at hiff; rw [hiff]
    have hdb : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
    have hdb2 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) s = 0 := by
      have : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t 0
      rw [this]; exact deriv_const s 0
    rw [hdb, hdb2]; linarith [heq s hs θ]

private lemma norm_sq_sub_toLp_fin3 (x : ℝ³) (a b c : ℝ) :
    ‖x - toLp 2 ![a, b, c]‖ ^ 2 = (x 0 - a) ^ 2 + (x 1 - b) ^ 2 + (x 2 - c) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp

private lemma sq_add_sq_pos_of_ne_toLp {p : ℝ²} {a : ℝ} (hp : p ≠ toLp 2 ![a, 0]) :
    0 < (p 0 - a) ^ 2 + p 1 ^ 2 := by
  have hne : p 0 - a ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hp (by ext i; fin_cases i <;> simp [sub_eq_zero.mp h.1, h.2])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

private lemma tendsto_toLp_fin3 {α : Type*} {l : Filter α} {f₀ f₁ f₂ : α → ℝ} {a₀ a₁ a₂ : ℝ}
    (h0 : Tendsto f₀ l (𝓝 a₀)) (h1 : Tendsto f₁ l (𝓝 a₁)) (h2 : Tendsto f₂ l (𝓝 a₂)) :
    Tendsto (fun t ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : ℝ³)) l (𝓝 (toLp 2 ![a₀, a₁, a₂])) := by
  have hpi : Tendsto (fun t ↦ ![f₀ t, f₁ t, f₂ t]) l (𝓝 ![a₀, a₁, a₂]) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;> simpa
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).tendsto _).comp hpi

private lemma tendsto_div_nhdsGT_zero_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    Tendsto (fun t ↦ f t / t) (𝓝[>] 0) (𝓝 f') :=
  ((hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ne_of_gt ht))).congr
    fun _ ↦ by simp [hf0, div_eq_inv_mul]

private lemma deriv2_log_sq_add_const {a b x : ℝ} (hpos : 0 < (x - a) ^ 2 + b) :
    deriv (fun u ↦ deriv (fun t ↦ Real.log ((t - a) ^ 2 + b)) u) x =
      2 * (b - (x - a) ^ 2) / ((x - a) ^ 2 + b) ^ 2 := by
  have h1 : ∀ u : ℝ, (u - a) ^ 2 + b ≠ 0 →
      HasDerivAt (fun t ↦ Real.log ((t - a) ^ 2 + b)) (2 * (u - a) / ((u - a) ^ 2 + b)) u :=
    fun u hu ↦ (show HasDerivAt (fun t ↦ (t - a) ^ 2 + b) (2 * (u - a)) u by
      simpa using (((hasDerivAt_id u).sub_const a).fun_pow 2).add_const b).log hu
  have hev : deriv (fun t ↦ Real.log ((t - a) ^ 2 + b)) =ᶠ[𝓝 x]
      fun u ↦ 2 * (u - a) / ((u - a) ^ 2 + b) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (u - a) ^ 2 + b).continuousAt.eventually_ne
      hpos.ne').mono fun u hu ↦ (h1 u hu).deriv
  have hnum : HasDerivAt (fun u ↦ 2 * (u - a)) 2 x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul 2
  have hden : HasDerivAt (fun u ↦ (u - a) ^ 2 + b) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id x).sub_const a).fun_pow 2).add_const b
  exact ((hnum.fun_div hden hpos.ne').congr_deriv (by ring) |>.congr_of_eventuallyEq hev).deriv

private lemma harmonicAt_log_sq_add_sq (a : ℝ) {p : ℝ²} (hp : p ≠ toLp 2 ![a, 0]) :
    HarmonicAt (fun q : ℝ² ↦ Real.log ((q 0 - a) ^ 2 + q 1 ^ 2)) p := by
  have hcd : ∀ q : ℝ², q ≠ toLp 2 ![a, 0] →
      ContDiffAt ℝ 2 (fun r : ℝ² ↦ Real.log ((r 0 - a) ^ 2 + r 1 ^ 2)) q := fun q hq ↦ by
    have hD : ContDiff ℝ 2 (fun r : ℝ² ↦ (r 0 - a) ^ 2 + r 1 ^ 2) :=
      (((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2).add
        ((EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.pow 2)
    exact (Real.contDiffAt_log.mpr (sq_add_sq_pos_of_ne_toLp hq).ne').comp q hD.contDiffAt
  refine ⟨hcd p hp, Filter.eventually_of_mem (isOpen_ne.mem_nhds hp) fun q hq ↦ ?_⟩
  rw [Pi.zero_apply, laplacian_eq_coord_derivs (hcd q hq)]
  have hpos := sq_add_sq_pos_of_ne_toLp hq
  have hx := deriv2_log_sq_add_const (a := a) (b := q 1 ^ 2) (x := q 0) hpos
  have hy := deriv2_log_sq_add_const (a := 0) (b := (q 0 - a) ^ 2) (x := q 1) (by linarith)
  have h0 : deriv (fun x ↦ deriv (fun t ↦ Real.log (((toLp 2 ![t, q 1] : ℝ²) 0 - a) ^ 2 +
      (toLp 2 ![t, q 1] : ℝ²) 1 ^ 2)) x) (q 0) =
      2 * (q 1 ^ 2 - (q 0 - a) ^ 2) / ((q 0 - a) ^ 2 + q 1 ^ 2) ^ 2 := by simpa using hx
  have h1 : deriv (fun y ↦ deriv (fun t ↦ Real.log (((toLp 2 ![q 0, t] : ℝ²) 0 - a) ^ 2 +
      (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2)) y) (q 1) =
      2 * ((q 0 - a) ^ 2 - q 1 ^ 2) / ((q 0 - a) ^ 2 + q 1 ^ 2) ^ 2 := by
    rw [show (fun t : ℝ ↦ Real.log (((toLp 2 ![q 0, t] : ℝ²) 0 - a) ^ 2 +
        (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2)) = fun t ↦ Real.log ((t - 0) ^ 2 + (q 0 - a) ^ 2) by
      funext t; simp [add_comm], hy]; ring
  rw [h0, h1]; ring


/-! ### 3. Theorem `\ref{t7}` — Riemann-Type Stationary Surfaces of Type III -/

/-- Horizontal center `a(s) = (c / λ) cosh(c s) / sinh(c s)` of the Type III foliation. -/
def typeIIIa (lam c s : ℝ) : ℝ := (c / lam) * (Real.cosh (c * s) / Real.sinh (c * s))
theorem typeIIIa_def (lam c : ℝ) :
    typeIIIa lam c = fun s ↦ (c / lam) * (Real.cosh (c * s) / Real.sinh (c * s)) := by rfl
@[simp, grind =] theorem typeIIIa_apply (lam c s : ℝ) :
    typeIIIa lam c s = (c / lam) * (Real.cosh (c * s) / Real.sinh (c * s)) := by rfl

/-- Circle radius `r(s) = c / (λ sinh(c s))` of the Type III foliation. -/
def typeIIIr (lam c s : ℝ) : ℝ := c / (lam * Real.sinh (c * s))
theorem typeIIIr_def (lam c : ℝ) :
    typeIIIr lam c = fun s ↦ c / (lam * Real.sinh (c * s)) := by rfl
@[simp, grind =] theorem typeIIIr_apply (lam c s : ℝ) :
    typeIIIr lam c s = c / (lam * Real.sinh (c * s)) := by rfl

/-- Parameter domain `(0, +∞)` of the Type III foliation. -/
def typeIIIDomain : Set ℝ := Set.Ioi 0
theorem typeIIIDomain_def : typeIIIDomain = Set.Ioi 0 := by rfl
@[simp, grind =] theorem mem_typeIIIDomain_iff (s : ℝ) : s ∈ typeIIIDomain ↔ 0 < s := Iff.rfl

/-- Horizontal-circle parametrization of the Type III Riemann-type surface. -/
def typeIIIParam (lam c : ℝ) : ℝ² → ℝ³ :=
  horizCircleParam (typeIIIa lam c) (fun _ ↦ 0) (typeIIIr lam c)
theorem typeIIIParam_def (lam c : ℝ) :
    typeIIIParam lam c = horizCircleParam (typeIIIa lam c) (fun _ ↦ 0) (typeIIIr lam c) := by rfl

/-- Explicit coordinate formula for `typeIIIParam`. -/
theorem typeIIIParam_eq_rie3 (lam c s θ : ℝ) :
    typeIIIParam lam c (toLp 2 ![s, θ]) =
      toLp 2 ![(c / lam) * ((Real.cosh (c * s) + Real.cos θ) / Real.sinh (c * s)),
        (c / (lam * Real.sinh (c * s))) * Real.sin θ, s] := by
  ext k; fin_cases k <;> simp [typeIIIParam_def]; ring

private lemma sinh_mul_pos {c s : ℝ} (hc : 0 < c) (hs : s ∈ typeIIIDomain) :
    0 < Real.sinh (c * s) := Real.sinh_pos_iff.mpr (mul_pos hc hs)

private lemma contDiffOn_typeIIIr (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    ContDiffOn ℝ ⊤ (typeIIIr lam c) typeIIIDomain := by
  rw [typeIIIr_def]
  exact contDiffOn_const.div
    (contDiffOn_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffOn)
    fun _ hs ↦ mul_ne_zero hlam.ne' (sinh_mul_pos hc hs).ne'

private lemma contDiffOn_typeIIIa (lam c : ℝ) (hc : 0 < c) :
    ContDiffOn ℝ ⊤ (typeIIIa lam c) typeIIIDomain := by
  rw [typeIIIa_def]
  exact contDiffOn_const.mul
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffOn.div
      (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffOn
      fun _ hs ↦ (sinh_mul_pos hc hs).ne')

/-- Smooth horizontal-circle foliation of the Type III surface over `(0, +∞)`. -/
def typeIIIFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : CyclicFoliation :=
  horizCircleFoliation typeIIIDomain (typeIIIa lam c) (fun _ ↦ 0) (typeIIIr lam c)
    isOpen_Ioi ⟨1, zero_lt_one⟩ isPreconnected_Ioi
    (contDiffOn_typeIIIa lam c hc) contDiffOn_const (contDiffOn_typeIIIr lam c hlam hc)
    (fun _ hs ↦ div_pos hc (mul_pos hlam (sinh_mul_pos hc hs)))

@[simp, grind =] theorem typeIIIFoliation_domain (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIIIFoliation lam c hlam hc).domain = typeIIIDomain := horizCircleFoliation_domain ..

@[simp, grind =] theorem typeIIIFoliation_param (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIIIFoliation lam c hlam hc).param = typeIIIParam lam c := horizCircleFoliation_param ..

/-- Geometric Type III surface `Σ_{λ,c}` in `ℝ³`. -/
def typeIIISurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : Set ℝ³ :=
  (typeIIIFoliation lam c hlam hc).surface
theorem typeIIISurface_def (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeIIISurface lam c hlam hc = (typeIIIFoliation lam c hlam hc).surface := by rfl
@[simp, grind =] theorem mem_typeIIISurface_iff (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    {x : ℝ³} :
    x ∈ typeIIISurface lam c hlam hc ↔ ∃ s ∈ typeIIIDomain, ∃ θ : ℝ,
      typeIIIParam lam c (toLp 2 ![s, θ]) = x := by
  rw [typeIIISurface_def, CyclicFoliation.mem_surface_iff, typeIIIFoliation_domain,
    typeIIIFoliation_param]

private lemma typeIII_derivs {lam c s : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hs : s ∈ typeIIIDomain) :
    let S := Real.sinh (c * s)
    let C := Real.cosh (c * s)
    deriv (typeIIIr lam c) s = -(c ^ 2 / lam) * C / S ^ 2 ∧
      deriv (deriv (typeIIIr lam c)) s = (c ^ 3 / lam) * (C ^ 2 + 1) / S ^ 3 ∧
      deriv (typeIIIa lam c) s = -(c ^ 2 / lam) / S ^ 2 ∧
      deriv (deriv (typeIIIa lam c)) s = 2 * (c ^ 3 / lam) * C / S ^ 3 := by
  intro S C
  have hsh_d : ∀ t, HasDerivAt (fun x : ℝ ↦ Real.sinh (c * x)) (c * Real.cosh (c * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).sinh
  have hch_d : ∀ t, HasDerivAt (fun x : ℝ ↦ Real.cosh (c * x)) (c * Real.sinh (c * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).cosh
  have hr1_at : ∀ t, Real.sinh (c * t) ≠ 0 →
      HasDerivAt (typeIIIr lam c) (-(c ^ 2 / lam) * Real.cosh (c * t) / Real.sinh (c * t) ^ 2) t :=
    fun t ht ↦ by
      rw [typeIIIr_def]
      exact ((hasDerivAt_const t c).fun_div ((hsh_d t).const_mul lam)
        (mul_ne_zero hlam.ne' ht)).congr_deriv (by field_simp [hlam.ne', ht]; ring)
  have ha1_at : ∀ t, Real.sinh (c * t) ≠ 0 →
      HasDerivAt (typeIIIa lam c) (-(c ^ 2 / lam) / Real.sinh (c * t) ^ 2) t := fun t ht ↦ by
    rw [typeIIIa_def]
    refine (((hch_d t).fun_div (hsh_d t) ht).const_mul (c / lam)).congr_deriv ?_
    have hnum : c * Real.sinh (c * t) * Real.sinh (c * t) -
        Real.cosh (c * t) * (c * Real.cosh (c * t)) = -c := by
      linear_combination -c * Real.cosh_sq_sub_sinh_sq (c * t)
    rw [hnum]; field_simp [hlam.ne', ht]
  have hS : S ≠ 0 := (sinh_mul_pos hc hs).ne'
  have hev_ne : ∀ᶠ t in 𝓝 s, Real.sinh (c * t) ≠ 0 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ (sinh_mul_pos hc ht).ne'
  have hS2 : HasDerivAt (fun x : ℝ ↦ Real.sinh (c * x) ^ 2) (2 * S * (c * C)) s := by
    simpa [S, C] using (hsh_d s).fun_pow 2
  refine ⟨(hr1_at s hS).deriv, ?_, (ha1_at s hS).deriv, ?_⟩
  · have hr2_d : HasDerivAt (fun x ↦ -(c ^ 2 / lam) * Real.cosh (c * x) / Real.sinh (c * x) ^ 2)
        ((c ^ 3 / lam) * (C ^ 2 + 1) / S ^ 3) s := by
      refine (((hch_d s).const_mul (-(c ^ 2 / lam))).fun_div hS2 (pow_ne_zero 2 hS)).congr_deriv ?_
      rw [show C ^ 2 + 1 = 2 * C ^ 2 - S ^ 2 by
        dsimp [S, C]; linarith [Real.cosh_sq_sub_sinh_sq (c * s)]]
      dsimp only [S, C]; field_simp [hlam.ne', hS]; ring
    exact (hr2_d.congr_of_eventuallyEq (hev_ne.mono fun t ht ↦ (hr1_at t ht).deriv)).deriv
  · have ha2_d : HasDerivAt (fun x ↦ -(c ^ 2 / lam) / Real.sinh (c * x) ^ 2)
        (2 * (c ^ 3 / lam) * C / S ^ 3) s := by
      refine ((hasDerivAt_const s (-(c ^ 2 / lam))).fun_div hS2 (pow_ne_zero 2 hS)).congr_deriv ?_
      dsimp only [S, C]; field_simp [hlam.ne', hS]; ring
    exact (ha2_d.congr_of_eventuallyEq (hev_ne.mono fun t ht ↦ (ha1_at t ht).deriv)).deriv

/-- The Type III horizontal-circle foliation is stationary (`Λ = 0`) for the Dirichlet energy. -/
theorem isDirichletCAMC_typeIIIFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIIIFoliation lam c hlam hc).IsDirichletCAMC 0 := by
  refine isDirichletCAMC_horizCircle_zero _ _ _ _ _ _ (fun s hs ↦ ⟨0, ?_⟩) (fun s hs θ ↦ ?_)
  · rcases typeIII_derivs hlam hc hs with ⟨hr1, _, ha1, _⟩
    have hS_pos := sinh_mul_pos hc hs
    have hC_pos : 0 < Real.cosh (c * s) := Real.cosh_pos _
    rw [hr1, ha1, Real.cos_zero, mul_one]
    have h1 : 0 < (c ^ 2 / lam) * (Real.cosh (c * s) + 1) / Real.sinh (c * s) ^ 2 :=
      div_pos (mul_pos (div_pos (sq_pos_of_pos hc) hlam) (by linarith)) (sq_pos_of_pos hS_pos)
    have h2 : -(c ^ 2 / lam) * Real.cosh (c * s) / Real.sinh (c * s) ^ 2 +
        -(c ^ 2 / lam) / Real.sinh (c * s) ^ 2 =
        -((c ^ 2 / lam) * (Real.cosh (c * s) + 1) / Real.sinh (c * s) ^ 2) := by ring
    linarith
  · rcases typeIII_derivs hlam hc hs with ⟨hr1, hr2, ha1, ha2⟩
    rw [hr1, hr2, ha1, ha2, typeIIIr_apply]
    field_simp [hlam.ne', (sinh_mul_pos hc hs).ne']
    linear_combination Real.cos_sq_add_sin_sq θ

/-- 180-degree rotation around the `y`-axis `{x = 0, z = 0}`. -/
def rotYAxis (x : ℝ³) : ℝ³ := toLp 2 ![-x 0, x 1, -x 2]
theorem rotYAxis_def : rotYAxis = fun x ↦ toLp 2 ![-x 0, x 1, -x 2] := by rfl
@[simp, grind =] theorem rotYAxis_apply_zero (x : ℝ³) : rotYAxis x 0 = -x 0 := by rfl
@[simp, grind =] theorem rotYAxis_apply_one (x : ℝ³) : rotYAxis x 1 = x 1 := by rfl
@[simp, grind =] theorem rotYAxis_apply_two (x : ℝ³) : rotYAxis x 2 = -x 2 := by rfl

/-- `rotYAxis` coincides with the 180-degree Euclidean axis rotation about the `y`-axis. -/
theorem rotYAxis_eq_rotateAroundAxis (x : ℝ³) :
    rotYAxis x = rotateAroundAxis 0 (EuclideanSpace.single 1 1) Real.pi x := by
  ext k; fin_cases k <;>
    simp [rotYAxis_def, rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply]

/-- `rotYAxis` is an involution. -/
theorem rotYAxis_involutive (x : ℝ³) : rotYAxis (rotYAxis x) = x := by
  ext k; fin_cases k <;> simp

/-- Extended Type III surface `Σ̃_{λ,c}` obtained by 180-degree rotation about the `y`-axis
together with the `y`-axis `{x = 0, z = 0}`. -/
def typeIIIExtendedSurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : Set ℝ³ :=
  typeIIISurface lam c hlam hc ∪ (rotYAxis '' typeIIISurface lam c hlam hc) ∪
    {x : ℝ³ | x 0 = 0 ∧ x 2 = 0}
theorem typeIIIExtendedSurface_def (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeIIIExtendedSurface lam c hlam hc =
      typeIIISurface lam c hlam hc ∪ (rotYAxis '' typeIIISurface lam c hlam hc) ∪
        {x : ℝ³ | x 0 = 0 ∧ x 2 = 0} := by rfl
@[simp, grind =] theorem mem_typeIIIExtendedSurface_iff (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    {x : ℝ³} :
    x ∈ typeIIIExtendedSurface lam c hlam hc ↔
      x ∈ typeIIISurface lam c hlam hc ∨ x ∈ rotYAxis '' typeIIISurface lam c hlam hc ∨
        (x 0 = 0 ∧ x 2 = 0) := by
  rw [typeIIIExtendedSurface_def]; simp [or_assoc]

/-- Exact global harmonic height function
`z = (1 / (2 c)) log (((x + c/λ)² + y²) / ((x - c/λ)² + y²))` of the extended Type III surface. -/
def typeIIIHeight (lam c : ℝ) (p : ℝ²) : ℝ :=
  (1 / (2 * c)) * Real.log (((p 0 + c / lam) ^ 2 + p 1 ^ 2) / ((p 0 - c / lam) ^ 2 + p 1 ^ 2))
theorem typeIIIHeight_def (lam c : ℝ) :
    typeIIIHeight lam c = fun p ↦
      (1 / (2 * c)) *
        Real.log (((p 0 + c / lam) ^ 2 + p 1 ^ 2) / ((p 0 - c / lam) ^ 2 + p 1 ^ 2)) := by rfl
@[simp, grind =] theorem typeIIIHeight_apply (lam c : ℝ) (p : ℝ²) :
    typeIIIHeight lam c p =
      (1 / (2 * c)) *
        Real.log (((p 0 + c / lam) ^ 2 + p 1 ^ 2) / ((p 0 - c / lam) ^ 2 + p 1 ^ 2)) := by rfl

/-- `typeIIIHeight lam c` is harmonic at every `p ∈ ℝ² \ {(c / λ, 0), (-c / λ, 0)}`. -/
theorem harmonicAt_typeIIIHeight {lam c : ℝ} {p : ℝ²}
    (hp₁ : p ≠ toLp 2 ![c / lam, 0]) (hp₂ : p ≠ toLp 2 ![-(c / lam), 0]) :
    HarmonicAt (typeIIIHeight lam c) p := by
  let g₁ : ℝ² → ℝ := fun q ↦ Real.log ((q 0 - -(c / lam)) ^ 2 + q 1 ^ 2)
  let g₂ : ℝ² → ℝ := fun q ↦ Real.log ((q 0 - c / lam) ^ 2 + q 1 ^ 2)
  have hcomb : HarmonicAt (fun q : ℝ² ↦ (1 / (2 * c)) • (g₁ q - g₂ q)) p :=
    ((harmonicAt_log_sq_add_sq (-(c / lam)) hp₂).sub (harmonicAt_log_sq_add_sq (c / lam) hp₁))
      |>.const_smul
  have hev : typeIIIHeight lam c =ᶠ[𝓝 p] fun q ↦ (1 / (2 * c)) • (g₁ q - g₂ q) := by
    filter_upwards [isOpen_ne.mem_nhds hp₁, isOpen_ne.mem_nhds hp₂] with q hq₁ hq₂
    have hA : 0 < (q 0 + c / lam) ^ 2 + q 1 ^ 2 := by
      simpa [sub_neg_eq_add] using sq_add_sq_pos_of_ne_toLp hq₂
    simp only [typeIIIHeight_apply, smul_eq_mul, g₁, g₂, sub_neg_eq_add,
      Real.log_div hA.ne' (sq_add_sq_pos_of_ne_toLp hq₁).ne']
  refine ⟨hcomb.1.congr_of_eventuallyEq hev, Filter.EventuallyEq.trans ?_ hcomb.2⟩
  filter_upwards [hev.eventuallyEq_nhds] with q hq
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := typeIIIHeight lam c) (EuclideanSpace.basisFun (Fin 2) ℝ)) q,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := fun r ↦ (1 / (2 * c)) • (g₁ r - g₂ r)) (EuclideanSpace.basisFun (Fin 2) ℝ)) q,
    (hq.iteratedFDeriv ℝ 2).self_of_nhds]

/-- The global harmonic graph `TauCeti.graphImmersion (typeIIIHeight lam c)` has vanishing
Dirichlet anisotropic mean curvature at every `p ∉ {(c / λ, 0), (-c / λ, 0)}`. -/
theorem dirichletAnisotropicMeanCurvature_typeIIIHeight {lam c : ℝ} {p : ℝ²}
    (hp₁ : p ≠ toLp 2 ![c / lam, 0]) (hp₂ : p ≠ toLp 2 ![-(c / lam), 0]) :
    dirichletAnisotropicMeanCurvature (TauCeti.graphImmersion (typeIIIHeight lam c)) p = 0 :=
  dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt
    (harmonicAt_typeIIIHeight hp₁ hp₂)

/-- The graph immersion of `typeIIIHeight lam c` is a Dirichlet CAMC (`Λ = 0`) surface on
`ℝ² \ {(c / λ, 0), (-c / λ, 0)}`. -/
theorem isDirichletCAMCOn_typeIIIHeight (lam c : ℝ) :
    IsDirichletCAMCOn (TauCeti.graphImmersion (typeIIIHeight lam c)) 0
      {p : ℝ² | p ≠ toLp 2 ![c / lam, 0] ∧ p ≠ toLp 2 ![-(c / lam), 0]} :=
  isDirichletCAMCOn_graphImmersion_of_harmonicAt fun _ ⟨hp₁, hp₂⟩ ↦
    harmonicAt_typeIIIHeight hp₁ hp₂

private lemma typeIIISurface_implicit_eq {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³}
    (hx : x ∈ typeIIISurface lam c hlam hc) :
    2 * (c / lam) * x 0 * Real.cosh (c * x 2) =
      (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * x 2) := by
  rw [mem_typeIIISurface_iff] at hx; rcases hx with ⟨s, hs, θ, rfl⟩
  rw [typeIIIParam_eq_rie3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  field_simp [hlam.ne', (sinh_mul_pos hc hs).ne']
  linear_combination Real.cosh_sq_sub_sinh_sq (c * s) - Real.cos_sq_add_sin_sq θ

private lemma mem_typeIIISurface_of_implicit {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³}
    (hz : 0 < x 2)
    (heq : 2 * (c / lam) * x 0 * Real.cosh (c * x 2) =
      (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * x 2)) :
    x ∈ typeIIISurface lam c hlam hc := by
  have hS : 0 < Real.sinh (c * x 2) := sinh_mul_pos hc hz
  let α : ℝ := (lam / c) * Real.sinh (c * x 2) * x 0 - Real.cosh (c * x 2)
  let β : ℝ := (lam / c) * Real.sinh (c * x 2) * x 1
  have hsq : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]
    have h1 : (lam / c) ^ 2 * Real.sinh (c * x 2) *
        (2 * (c / lam) * x 0 * Real.cosh (c * x 2) -
          (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * x 2)) = 0 := by
      rw [heq, sub_self, mul_zero]
    field_simp [hlam.ne', hc.ne'] at h1 ⊢
    linear_combination -h1 + c ^ 2 * Real.cosh_sq_sub_sinh_sq (c * x 2)
  rcases exists_cos_sin_of_sq_add_sq_eq_one hsq with ⟨θ, hcos, hsin⟩
  rw [mem_typeIIISurface_iff]; refine ⟨x 2, hz, θ, ?_⟩; rw [typeIIIParam_eq_rie3]
  ext k; fin_cases k
  · simp [hcos, α]; field_simp [hlam.ne', hc.ne', hS.ne']
  · simp [hsin, β]; field_simp [hlam.ne', hc.ne', hS.ne']
  · simp

private lemma mem_typeIIIExtendedSurface_iff_implicit {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {x : ℝ³} :
    x ∈ typeIIIExtendedSurface lam c hlam hc ↔
      2 * (c / lam) * x 0 * Real.cosh (c * x 2) =
        (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * x 2) := by
  rw [mem_typeIIIExtendedSurface_iff]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩ | ⟨hx0, hx2⟩)
    · exact typeIIISurface_implicit_eq hlam hc hx
    · have hYi := typeIIISurface_implicit_eq hlam hc hy
      simp only [rotYAxis_apply_zero, rotYAxis_apply_one, rotYAxis_apply_two, neg_sq, mul_neg,
        Real.cosh_neg, Real.sinh_neg]; linarith
    · rw [hx0, hx2]; simp
  · intro heq
    rcases lt_trichotomy (x 2) 0 with hlt | hzeq | hgt
    · right; left
      refine ⟨rotYAxis x, mem_typeIIISurface_of_implicit hlam hc
        (by rw [rotYAxis_apply_two]; linarith) ?_, rotYAxis_involutive x⟩
      simp only [rotYAxis_apply_zero, rotYAxis_apply_one, rotYAxis_apply_two, neg_sq, mul_neg,
        Real.cosh_neg, Real.sinh_neg]; linarith
    · right; right
      rw [hzeq, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero] at heq
      exact ⟨(mul_eq_zero.mp heq).resolve_left (mul_ne_zero two_ne_zero (div_pos hc hlam).ne'),
        hzeq⟩
    · left; exact mem_typeIIISurface_of_implicit hlam hc hgt heq

private lemma typeIII_height_eq_iff_implicit {lam c : ℝ} (hc : 0 < c)
    {p : ℝ²} (hp₁ : p ≠ toLp 2 ![c / lam, 0]) (hp₂ : p ≠ toLp 2 ![-(c / lam), 0]) (z : ℝ) :
    typeIIIHeight lam c p = z ↔
      2 * (c / lam) * p 0 * Real.cosh (c * z) =
        (p 0 ^ 2 + p 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * z) := by
  set d : ℝ := c / lam
  have hA : 0 < (p 0 + d) ^ 2 + p 1 ^ 2 := by
    simpa [d, sub_neg_eq_add] using sq_add_sq_pos_of_ne_toLp hp₂
  have hB : 0 < (p 0 - d) ^ 2 + p 1 ^ 2 := sq_add_sq_pos_of_ne_toLp hp₁
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc.ne'
  rw [typeIIIHeight_apply]
  have hlog : (1 / (2 * c)) * Real.log (((p 0 + d) ^ 2 + p 1 ^ 2) / ((p 0 - d) ^ 2 + p 1 ^ 2)) =
      z ↔ Real.exp (2 * c * z) = ((p 0 + d) ^ 2 + p 1 ^ 2) / ((p 0 - d) ^ 2 + p 1 ^ 2) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, Real.log_exp]; field_simp [h2c]⟩
    have hl : Real.log (((p 0 + d) ^ 2 + p 1 ^ 2) / ((p 0 - d) ^ 2 + p 1 ^ 2)) = 2 * c * z := by
      have := congrArg (fun t ↦ (2 * c) * t) h
      rwa [← mul_assoc, mul_one_div_cancel h2c, one_mul] at this
    rw [← hl, Real.exp_log (div_pos hA hB)]
  rw [hlog, Real.cosh_eq, Real.sinh_eq]
  have hexp_pos : 0 < Real.exp (c * z) := Real.exp_pos _
  rw [show Real.exp (2 * c * z) = Real.exp (c * z) ^ 2 by
      rw [show 2 * c * z = c * z + c * z by ring, Real.exp_add, sq],
    Real.exp_neg, eq_div_iff hB.ne']
  refine ⟨fun h ↦ mul_left_cancel₀ hexp_pos.ne' (by field_simp [hexp_pos.ne']; linarith),
    fun h ↦ ?_⟩
  have h' := congrArg (fun t ↦ Real.exp (c * z) * t) h
  field_simp [hexp_pos.ne'] at h'; linarith

/-- **Global harmonic graph identification of Type III.** The entire extended surface
`typeIIIExtendedSurface lam c hlam hc` (including the `y`-axis) coincides with the smooth harmonic
graph `TauCeti.graphImmersion (typeIIIHeight lam c)` on `ℝ² \ {(±c / λ, 0)}`. -/
theorem graphImmersion_typeIIIHeight_image (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    TauCeti.graphImmersion (typeIIIHeight lam c) ''
        {p : ℝ² | p ≠ toLp 2 ![c / lam, 0] ∧ p ≠ toLp 2 ![-(c / lam), 0]} =
      typeIIIExtendedSurface lam c hlam hc := by
  ext X
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_typeIIIExtendedSurface_iff_implicit hlam hc]
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    rw [graphImmersion_toLp2]
    simpa using (typeIII_height_eq_iff_implicit hc hp₁ hp₂ (typeIIIHeight lam c p)).mp rfl
  · intro himp
    let p : ℝ² := toLp 2 ![X 0, X 1]
    have hd_pos : 0 < c / lam := div_pos hc hlam
    have hp₁ : p ≠ toLp 2 ![c / lam, 0] := fun h ↦ by
      rw [show X 0 = c / lam from congrArg (fun v : ℝ² ↦ v 0) h,
        show X 1 = 0 from congrArg (fun v : ℝ² ↦ v 1) h] at himp
      have hdiff : 2 * (c / lam) ^ 2 * Real.exp (-(c * X 2)) = 0 := by
        rw [show Real.exp (-(c * X 2)) = Real.cosh (c * X 2) - Real.sinh (c * X 2) by
          rw [Real.cosh_eq, Real.sinh_eq]; ring]; linarith
      exact (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd_pos.ne'))
        (Real.exp_pos _).ne') hdiff
    have hp₂ : p ≠ toLp 2 ![-(c / lam), 0] := fun h ↦ by
      rw [show X 0 = -(c / lam) from congrArg (fun v : ℝ² ↦ v 0) h,
        show X 1 = 0 from congrArg (fun v : ℝ² ↦ v 1) h] at himp
      have hsum : 2 * (c / lam) ^ 2 * Real.exp (c * X 2) = 0 := by
        rw [show Real.exp (c * X 2) = Real.cosh (c * X 2) + Real.sinh (c * X 2) by
          rw [Real.cosh_eq, Real.sinh_eq]; ring]; linarith
      exact (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd_pos.ne'))
        (Real.exp_pos _).ne') hsum
    have hX2 : typeIIIHeight lam c p = X 2 :=
      (typeIII_height_eq_iff_implicit hc hp₁ hp₂ (X 2)).mpr (by simpa [p] using himp)
    refine ⟨p, ⟨hp₁, hp₂⟩, ?_⟩
    rw [graphImmersion_toLp2, hX2]; ext k; fin_cases k <;> simp [p]

/-- **Theorem `\ref{t7}` (1).** `typeIIISurface lam c hlam hc` lies in `{z > 0}`. -/
theorem typeIIISurface_subset_halfSpace (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeIIISurface lam c hlam hc ⊆ {x : ℝ³ | 0 < x 2} := by
  intro x hx; rw [mem_typeIIISurface_iff] at hx
  rcases hx with ⟨s, hs, _, rfl⟩; simpa [typeIIIParam_eq_rie3] using hs

/-- **Theorem `\ref{t7}` (2).** For every `θ`, as `s → +∞`, `typeIIIParam lam c (s, θ)` approaches
`(c / λ, 0, +∞)`, so `typeIIISurface lam c hlam hc` is asymptotic to `{x = c / λ, y = 0}`. -/
theorem tendsto_typeIIIParam_asymptotic_line {lam c : ℝ} (hc : 0 < c) (θ : ℝ) :
    Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, θ]) 0) atTop (𝓝 (c / lam)) ∧
      Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, θ]) 1) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, θ]) 2) atTop atTop := by
  have hcs : Tendsto (fun s : ℝ ↦ c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have hexp1 : Tendsto (fun s : ℝ ↦ Real.exp (-(c * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hcs)
  have hexp2 : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * (c * s)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hcs.const_mul_atTop two_pos))
  have hden_ne : ∀ s, 1 ≤ s → 1 - (Real.exp (c * s))⁻¹ * (Real.exp (c * s))⁻¹ ≠ 0 :=
    fun s hs ↦ by
      have hlt : (Real.exp (c * s))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (mul_pos hc (by linarith)))
      have hpos' : 0 < (Real.exp (c * s))⁻¹ := inv_pos.mpr (Real.exp_pos _)
      nlinarith
  have he2 : ∀ s, Real.exp (-(2 * (c * s))) = (Real.exp (c * s))⁻¹ * (Real.exp (c * s))⁻¹ :=
    fun s ↦ by rw [show -(2 * (c * s)) = -(c * s) + -(c * s) by ring, Real.exp_add, Real.exp_neg]
  have hcoth : Tendsto (fun s : ℝ ↦ Real.cosh (c * s) / Real.sinh (c * s)) atTop (𝓝 1) := by
    have hq := (tendsto_const_nhds (x := (1 : ℝ)).add hexp2).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub hexp2) (by norm_num)
    simp only [add_zero, sub_zero, div_one] at hq
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
    change (1 + Real.exp (-(2 * (c * s)))) / (1 - Real.exp (-(2 * (c * s)))) =
      Real.cosh (c * s) / Real.sinh (c * s)
    rw [Real.cosh_eq, Real.sinh_eq, he2 s, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', hden_ne s hs]
  have hcsch : Tendsto (fun s : ℝ ↦ (Real.sinh (c * s))⁻¹) atTop (𝓝 0) := by
    have hq := (hexp1.const_mul 2).div (tendsto_const_nhds (x := (1 : ℝ)).sub hexp2) (by norm_num)
    simp only [mul_zero, sub_zero, zero_div] at hq
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
    change 2 * Real.exp (-(c * s)) / (1 - Real.exp (-(2 * (c * s)))) = (Real.sinh (c * s))⁻¹
    rw [Real.sinh_eq, he2 s, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', hden_ne s hs]
  refine ⟨?_, ?_, tendsto_id.congr fun s ↦ by simp [typeIIIParam_eq_rie3]⟩
  · have hlim := (hcoth.add (hcsch.mul_const (Real.cos θ))).const_mul (c / lam)
    simp only [zero_mul, add_zero, mul_one] at hlim
    exact hlim.congr fun s ↦ by
      dsimp only; rw [typeIIIParam_eq_rie3]; simp only [Matrix.cons_val_zero]; ring
  · have hlim := hcsch.const_mul (c / lam * Real.sin θ)
    simp only [mul_zero] at hlim
    exact hlim.congr fun s ↦ by
      dsimp only; rw [typeIIIParam_eq_rie3]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- **Theorem `\ref{t7}` (3a).** Along `θ(s) = π - y / r(s)`, `typeIIIParam lam c (s, θ(s))`
converges to `(0, y, 0)` as `s → 0⁺`. -/
theorem tendsto_typeIIIParam_yAxis {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (y : ℝ) :
    Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, Real.pi - y / typeIIIr lam c s]))
      (𝓝[>] 0) (𝓝 (toLp 2 ![0, y, 0])) := by
  let u : ℝ → ℝ := fun s ↦ (y * lam / c) * Real.sinh (c * s)
  have hu0 : u 0 = 0 := by simp [u]
  have hsh_d : HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) c 0 := by
    simpa using ((hasDerivAt_id 0).const_mul c).sinh
  have hu_d : HasDerivAt u (y * lam) 0 :=
    (hsh_d.const_mul (y * lam / c)).congr_deriv (by field_simp [hc.ne'])
  have hch_d : HasDerivAt (fun t : ℝ ↦ Real.cosh (c * t) - 1) 0 0 := by
    simpa using (((hasDerivAt_id 0).const_mul c).cosh).sub_const 1
  have hcosu_d : HasDerivAt (fun t : ℝ ↦ Real.cos (u t) - 1) 0 0 := by
    simpa [hu0] using (hu_d.cos).sub_const 1
  have hsinu_d : HasDerivAt (fun t : ℝ ↦ Real.sin (u t)) (y * lam) 0 := by
    simpa [hu0] using hu_d.sin
  have hsh_lim := tendsto_div_nhdsGT_zero_of_hasDerivAt hsh_d (by simp)
  have hu_eq : ∀ s : ℝ, y / typeIIIr lam c s = u s := fun s ↦ by
    simp only [typeIIIr_apply, u]; field_simp [hlam.ne', hc.ne']
  have h0 : Tendsto (fun s ↦ (c / lam) *
      ((Real.cosh (c * s) + Real.cos (Real.pi - y / typeIIIr lam c s)) / Real.sinh (c * s)))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ (c / lam) *
        (((Real.cosh (c * s) - 1) / s - (Real.cos (u s) - 1) / s) / (Real.sinh (c * s) / s)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_div_nhdsGT_zero_of_hasDerivAt hch_d (by simp)).sub
        (tendsto_div_nhdsGT_zero_of_hasDerivAt hcosu_d (by simp [hu0]))).div hsh_lim hc.ne')
        |>.const_mul (c / lam)
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    dsimp only; rw [hu_eq s, Real.cos_pi_sub]; field_simp [hs.ne', (sinh_mul_pos hc hs).ne']; ring
  have h1 : Tendsto (fun s ↦ (c / (lam * Real.sinh (c * s))) *
      Real.sin (Real.pi - y / typeIIIr lam c s)) (𝓝[>] 0) (𝓝 y) := by
    have hlim : Tendsto (fun s : ℝ ↦ (c / lam) * ((Real.sin (u s) / s) / (Real.sinh (c * s) / s)))
        (𝓝[>] 0) (𝓝 y) := by
      have h := ((tendsto_div_nhdsGT_zero_of_hasDerivAt hsinu_d (by simp [hu0])).div
        hsh_lim hc.ne').const_mul (c / lam)
      rwa [show (c / lam) * ((y * lam) / c) = y by field_simp [hlam.ne', hc.ne']] at h
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    dsimp only; rw [hu_eq s, Real.sin_pi_sub]
    field_simp [hlam.ne', hs.ne', (sinh_mul_pos hc hs).ne']
  exact (tendsto_toLp_fin3 h0 h1 (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).congr
    fun s ↦ by rw [typeIIIParam_eq_rie3]; rfl

/-- **Theorem `\ref{t7}` (3b).** The boundary intersection of
`closure (typeIIISurface lam c hlam hc)` with `z = 0` is the `y`-axis. -/
theorem closure_typeIIISurface_inter_plane (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    closure (typeIIISurface lam c hlam hc) ∩ {x : ℝ³ | x 2 = 0} = {x : ℝ³ | x 0 = 0 ∧ x 2 = 0} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hx2⟩; refine ⟨?_, hx2⟩
    let F : ℝ³ → ℝ := fun v ↦
      2 * (c / lam) * v 0 * Real.cosh (c * v 2) -
        (v 0 ^ 2 + v 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * v 2)
    have hF_cont : Continuous F := by
      have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      exact ((continuous_const.mul h0).mul (Real.continuous_cosh.comp
        (continuous_const.mul h2))).sub (((h0.pow 2).add (h1.pow 2) |>.add continuous_const).mul
          (Real.continuous_sinh.comp (continuous_const.mul h2)))
    have hFx : F x = 0 := closure_minimal
      (fun v hv ↦ by dsimp [F]; linarith [typeIIISurface_implicit_eq hlam hc hv])
      (isClosed_eq hF_cont continuous_const) hx
    dsimp [F] at hFx
    rw [hx2, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at hFx
    exact (mul_eq_zero.mp hFx).resolve_left (mul_ne_zero two_ne_zero (div_pos hc hlam).ne')
  · rintro ⟨hx0, hx2⟩; refine ⟨?_, hx2⟩
    rw [show x = toLp 2 ![0, x 1, 0] by ext k; fin_cases k <;> simp [hx0, hx2]]
    exact mem_closure_of_tendsto (tendsto_typeIIIParam_yAxis hlam hc (x 1))
      (eventually_nhdsWithin_of_forall fun s hs ↦
        (mem_typeIIISurface_iff lam c hlam hc).mpr ⟨s, hs, Real.pi - x 1 / typeIIIr lam c s, rfl⟩)

/-- **Theorem `\ref{t7}` (4a).** The horizontal slice of `typeIIIExtendedSurface` at `z = 0` is
the `y`-axis `{x = 0, z = 0}`. -/
theorem typeIIIExtendedSurface_inter_plane_eq_yAxis (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeIIIExtendedSurface lam c hlam hc ∩ {x : ℝ³ | x 2 = 0} = {x : ℝ³ | x 0 = 0 ∧ x 2 = 0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_typeIIIExtendedSurface_iff_implicit hlam hc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨heq, hx2⟩ ↦ ?_, fun ⟨hx0, hx2⟩ ↦ ⟨by rw [hx0, hx2]; simp, hx2⟩⟩
  rw [hx2, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero] at heq
  exact ⟨(mul_eq_zero.mp heq).resolve_left (mul_ne_zero two_ne_zero (div_pos hc hlam).ne'), hx2⟩

/-- **Theorem `\ref{t7}` (4b).** For every `z ≠ 0`, the horizontal slice of
`typeIIIExtendedSurface` at height `z` is the Euclidean circle of radius `c / (λ |sinh(c z)|)`
centered at `((c / λ) cosh(c z) / sinh(c z), 0, z)`. -/
theorem typeIIIExtendedSurface_inter_plane_eq_circle {lam c z : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hz : z ≠ 0) :
    typeIIIExtendedSurface lam c hlam hc ∩ {x : ℝ³ | x 2 = z} =
      {x : ℝ³ | x 2 = z ∧
        ‖x - toLp 2 ![(c / lam) * (Real.cosh (c * z) / Real.sinh (c * z)), 0, z]‖ =
          c / (lam * |Real.sinh (c * z)|)} := by
  have hS_ne : Real.sinh (c * z) ≠ 0 := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hc hlt)).ne
    · exact (Real.sinh_pos_iff.mpr (mul_pos hc hgt)).ne'
  have hnonneg : 0 ≤ c / (lam * |Real.sinh (c * z)|) :=
    div_nonneg hc.le (mul_nonneg hlam.le (abs_nonneg _))
  ext x
  simp only [Set.mem_inter_iff, mem_typeIIIExtendedSurface_iff_implicit hlam hc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨heq, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, hnorm⟩ ↦ ⟨?_, hx2⟩⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, norm_sq_sub_toLp_fin3, hx2, sub_self,
      zero_pow two_ne_zero, add_zero, sub_zero, div_pow, mul_pow, sq_abs]
    rw [hx2] at heq
    have h' : lam ^ 2 * (2 * (c / lam) * x 0 * Real.cosh (c * z) -
        (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * z)) = 0 := by
      rw [heq, sub_self, mul_zero]
    field_simp [hlam.ne'] at h'; field_simp [hlam.ne', hS_ne]
    linear_combination -Real.sinh (c * z) * h' + c ^ 2 * Real.cosh_sq_sub_sinh_sq (c * z)
  · rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, norm_sq_sub_toLp_fin3, hx2, sub_self,
      zero_pow two_ne_zero, add_zero, sub_zero, div_pow, mul_pow, sq_abs] at hnorm
    have h1 : Real.sinh (c * z) *
        (2 * (c / lam) * x 0 * Real.cosh (c * z) -
          (x 0 ^ 2 + x 1 ^ 2 + (c / lam) ^ 2) * Real.sinh (c * z)) = 0 := by
      field_simp [hlam.ne', hS_ne] at hnorm ⊢
      linear_combination -hnorm + c ^ 2 * Real.cosh_sq_sub_sinh_sq (c * z)
    rw [hx2]; linarith [(mul_eq_zero.mp h1).resolve_left hS_ne]

/-- **Theorem `\ref{t7}` (5a).** For any `θ` with `Real.cos θ ≠ -1`, as `s → 0⁺`, the horizontal
radius squared of `typeIIIParam lam c (s, θ)` diverges to `+∞` while `z → 0`. -/
theorem tendsto_typeIIIParam_planarEnd {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {θ : ℝ}
    (hθ : Real.cos θ ≠ -1) :
    Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, θ]) 0 ^ 2 +
        typeIIIParam lam c (toLp 2 ![s, θ]) 1 ^ 2) (𝓝[>] 0) atTop ∧
      Tendsto (fun s ↦ typeIIIParam lam c (toLp 2 ![s, θ]) 2) (𝓝[>] 0) (𝓝 0) := by
  have hc_pos : 0 < (c / lam) ^ 2 * (2 * (1 + Real.cos θ)) :=
    mul_pos (sq_pos_of_pos (div_pos hc hlam))
      (by linarith [lt_of_le_of_ne (Real.neg_one_le_cos θ) hθ.symm])
  have hsh2 : Tendsto (fun s : ℝ ↦ Real.sinh (c * s) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hs ↦ sq_pos_of_pos (sinh_mul_pos hc hs)⟩
    have hcont : Continuous (fun s : ℝ ↦ Real.sinh (c * s) ^ 2) :=
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hnum : Tendsto (fun s : ℝ ↦ (c / lam) ^ 2 *
      ((Real.cosh (c * s) + Real.cos θ) ^ 2 + Real.sin θ ^ 2)) (𝓝[>] 0)
      (𝓝 ((c / lam) ^ 2 * (2 * (1 + Real.cos θ)))) := by
    have hcont : Continuous (fun s : ℝ ↦ (c / lam) ^ 2 *
        ((Real.cosh (c * s) + Real.cos θ) ^ 2 + Real.sin θ ^ 2)) :=
      continuous_const.mul (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add
        continuous_const).pow 2 |>.add continuous_const)
    have h := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show (c / lam) ^ 2 * ((Real.cosh (c * 0) + Real.cos θ) ^ 2 + Real.sin θ ^ 2) =
        (c / lam) ^ 2 * (2 * (1 + Real.cos θ)) by
      simp only [mul_zero, Real.cosh_zero]
      linear_combination (c / lam) ^ 2 * Real.cos_sq_add_sin_sq θ] at h
  refine ⟨?_, (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr
    fun s ↦ by simp [typeIIIParam_eq_rie3]⟩
  refine (hnum.pos_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp hsh2)).congr'
    (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [typeIIIParam_eq_rie3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hlam.ne', (sinh_mul_pos hc hs).ne']

/-- **Theorem `\ref{t7}` (5b).** Symmetrically on `rotYAxis '' Σ_{λ,c}`, as `s → 0⁺`, the
horizontal radius squared diverges to `+∞` while `z → 0⁻`. -/
theorem tendsto_rotYAxis_typeIIIParam_planarEnd {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {θ : ℝ}
    (hθ : Real.cos θ ≠ -1) :
    Tendsto (fun s ↦ rotYAxis (typeIIIParam lam c (toLp 2 ![s, θ])) 0 ^ 2 +
        rotYAxis (typeIIIParam lam c (toLp 2 ![s, θ])) 1 ^ 2) (𝓝[>] 0) atTop ∧
      Tendsto (fun s ↦ rotYAxis (typeIIIParam lam c (toLp 2 ![s, θ])) 2) (𝓝[>] 0) (𝓝[<] 0) := by
  rcases tendsto_typeIIIParam_planarEnd hlam hc hθ with ⟨hrad, _⟩
  refine ⟨by simpa using hrad, tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by simp [typeIIIParam_eq_rie3, hs]⟩⟩
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact hneg.congr fun s ↦ by simp [typeIIIParam_eq_rie3]

/-! ### 4. Remark Following Theorem `\ref{t7}` — One-Parameter Dilation Reduction -/

private lemma mul_div_mul_cancel_left_real {a b r : ℝ} (hr : r ≠ 0) :
    r * (a / (r * b)) = a / b := by
  by_cases hb : b = 0 <;> [simp [hb]; field_simp [hr, hb]]

private lemma scale_c_lam_div {c lam d r : ℝ} (hr : r ≠ 0) :
    r * (c / (lam * d)) = (c / r) / ((lam / r ^ 2) * d) := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · by_cases hd : d = 0 <;> [simp [hd]; field_simp [hr, hlam, hd]]

/-- **Dilation scaling of Type I.** Positive homothety by `r ≠ 0` maps the Type I horizontal-circle
parametrization with parameters `(λ, c)` to parameters `(λ / r², c / r)`. -/
theorem typeIParam_dilation_scaling {lam c r : ℝ} (hr : r ≠ 0) (s θ : ℝ) :
    r • horizCircleParam (fun t ↦ (c / lam) * Real.tan (c * t)) (fun _ ↦ 0)
        (fun t ↦ c / (lam * Real.cos (c * t))) (toLp 2 ![s / r, θ]) =
      horizCircleParam (fun t ↦ ((c / r) / (lam / r ^ 2)) * Real.tan ((c / r) * t)) (fun _ ↦ 0)
        (fun t ↦ (c / r) / ((lam / r ^ 2) * Real.cos ((c / r) * t))) (toLp 2 ![s, θ]) := by
  have harg : c * (s / r) = (c / r) * s := by ring
  have hcl : r * (c / lam) = (c / r) / (lam / r ^ 2) := by
    simpa using scale_c_lam_div (c := c) (lam := lam) (d := 1) hr
  ext k; fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, horizCircleParam_apply_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, harg, mul_add, ← mul_assoc, hcl,
      scale_c_lam_div hr]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, horizCircleParam_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, harg, ← mul_assoc, scale_c_lam_div hr]
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, horizCircleParam_apply_two,
      Matrix.cons_val_zero]; exact mul_div_cancel₀ s hr

/-- **Dilation elimination of `c` for Type I.** Scaling by `c > 0` reduces `(λ, c)` to
`(λ / c², 1)`. -/
theorem typeIParam_dilation_elim_c {lam c : ℝ} (hc : 0 < c) (s θ : ℝ) :
    c • horizCircleParam (fun t ↦ (c / lam) * Real.tan (c * t)) (fun _ ↦ 0)
        (fun t ↦ c / (lam * Real.cos (c * t))) (toLp 2 ![s / c, θ]) =
      horizCircleParam (fun t ↦ (1 / (lam / c ^ 2)) * Real.tan (1 * t)) (fun _ ↦ 0)
        (fun t ↦ 1 / ((lam / c ^ 2) * Real.cos (1 * t))) (toLp 2 ![s, θ]) := by
  simpa [div_self hc.ne'] using typeIParam_dilation_scaling (lam := lam) (c := c) hc.ne' s θ

/-- **Dilation scaling of Type II.** Scaling by `r ≠ 0` maps `typeIIParam lam c` to
`typeIIParam (λ / r²) (c / r)`. -/
theorem typeIIParam_dilation_scaling {lam c r : ℝ} (hr : r ≠ 0) (s θ : ℝ) :
    r • typeIIParam lam c (toLp 2 ![s / r, θ]) =
      typeIIParam (lam / r ^ 2) (c / r) (toLp 2 ![s, θ]) := by
  have hden : lam * (s / r) + c = r * ((lam / r ^ 2) * s + c / r) := by field_simp [hr]
  rw [typeIIParam_eq_rie2, typeIIParam_eq_rie2]
  ext k; fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hden,
      mul_div_mul_cancel_left_real hr]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      hden, mul_div_mul_cancel_left_real hr]
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
    exact mul_div_cancel₀ s hr

/-- **Translation + dilation reduction of Type II to `(1, 0)`.** Translating vertically by
`c / λ` and dilating by `√λ` maps `typeIIParam lam c` onto `typeIIParam 1 0`. -/
theorem typeIIParam_translate_dilation_to_unit {lam c : ℝ} (hlam : 0 < lam) (s θ : ℝ) :
    Real.sqrt lam • (typeIIParam lam c (toLp 2 ![s / Real.sqrt lam - c / lam, θ]) +
        toLp 2 ![0, 0, c / lam]) =
      typeIIParam 1 0 (toLp 2 ![s, θ]) := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hden : lam * (s / Real.sqrt lam - c / lam) + c = Real.sqrt lam * s := by
    refine mul_left_cancel₀ hsq_pos.ne' ?_
    field_simp [hlam.ne', hsq_pos.ne']; rw [Real.sq_sqrt hlam.le]; ring
  rw [typeIIParam_eq_rie2, typeIIParam_eq_rie2]
  ext k; fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      add_zero, one_mul, hden, mul_div_mul_cancel_left_real hsq_pos.ne']
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_zero, one_mul, hden, mul_div_mul_cancel_left_real hsq_pos.ne']
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
      Matrix.cons_val_zero, sub_add_cancel]
    exact mul_div_cancel₀ s hsq_pos.ne'

/-- Geometric set-level reduction of `typeIISurface lam c hlam` to `typeIISurface 1 0 zero_lt_one`
via vertical translation and positive homothety `x ↦ √λ • (x + (0, 0, c / λ))`. -/
theorem typeIISurface_translate_dilation_eq_unit (lam c : ℝ) (hlam : 0 < lam) :
    (fun x : ℝ³ ↦ Real.sqrt lam • (x + toLp 2 ![0, 0, c / lam])) '' typeIISurface lam c hlam =
      typeIISurface 1 0 zero_lt_one := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  ext y; simp only [Set.mem_image, mem_typeIISurface_iff, mem_typeIIDomain_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, θ, rfl⟩, rfl⟩
    let s' : ℝ := Real.sqrt lam * (s + c / lam)
    have heq : s' / Real.sqrt lam - c / lam = s := by
      dsimp [s']; field_simp [hsq_pos.ne']; ring
    refine ⟨s', by simp only [zero_div, neg_zero]; exact mul_pos hsq_pos (by linarith), θ, ?_⟩
    have h := (typeIIParam_translate_dilation_to_unit (c := c) hlam s' θ).symm; rwa [heq] at h
  · rintro ⟨s', hs', θ, rfl⟩
    let s : ℝ := s' / Real.sqrt lam - c / lam
    exact ⟨typeIIParam lam c (toLp 2 ![s, θ]),
      ⟨s, by dsimp [s]; linarith [div_pos (by simpa using hs') hsq_pos], θ, rfl⟩,
      typeIIParam_translate_dilation_to_unit hlam s' θ⟩

/-- **Dilation scaling of Type III.** Scaling by `r ≠ 0` maps `typeIIIParam lam c` to
`typeIIIParam (λ / r²) (c / r)`. -/
theorem typeIIIParam_dilation_scaling {lam c r : ℝ} (hr : r ≠ 0) (s θ : ℝ) :
    r • typeIIIParam lam c (toLp 2 ![s / r, θ]) =
      typeIIIParam (lam / r ^ 2) (c / r) (toLp 2 ![s, θ]) := by
  have harg : c * (s / r) = (c / r) * s := by ring
  have hcl : r * (c / lam) = (c / r) / (lam / r ^ 2) := by
    simpa using scale_c_lam_div (c := c) (lam := lam) (d := 1) hr
  rw [typeIIIParam_eq_rie3, typeIIIParam_eq_rie3]
  ext k; fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, harg, ← mul_assoc,
      hcl]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      harg, ← mul_assoc, scale_c_lam_div hr]
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
    exact mul_div_cancel₀ s hr

/-- **Dilation elimination of `c` for Type III.** Scaling by `c > 0` reduces `(λ, c)` to
`(λ / c², 1)`. -/
theorem typeIIIParam_dilation_elim_c {lam c : ℝ} (hc : 0 < c) (s θ : ℝ) :
    c • typeIIIParam lam c (toLp 2 ![s / c, θ]) =
      typeIIIParam (lam / c ^ 2) 1 (toLp 2 ![s, θ]) := by
  simpa [div_self hc.ne'] using typeIIIParam_dilation_scaling (lam := lam) (c := c) hc.ne' s θ

/-- Geometric set-level elimination of `c` for `typeIIISurface`: scaling by `c > 0` maps
`typeIIISurface lam c hlam hc` onto `typeIIISurface (λ / c²) 1 ...`. -/
theorem typeIIISurface_dilation_elim_c (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (fun x : ℝ³ ↦ c • x) '' typeIIISurface lam c hlam hc =
      typeIIISurface (lam / c ^ 2) 1 (div_pos hlam (sq_pos_of_pos hc)) zero_lt_one := by
  ext y; simp only [Set.mem_image, mem_typeIIISurface_iff, mem_typeIIIDomain_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, θ, rfl⟩, rfl⟩
    exact ⟨c * s, mul_pos hc hs, θ, by
      rw [← typeIIIParam_dilation_elim_c (lam := lam) hc (c * s) θ, mul_div_cancel_left₀ s hc.ne']⟩
  · rintro ⟨s', hs', θ, rfl⟩
    exact ⟨typeIIIParam lam c (toLp 2 ![s' / c, θ]), ⟨s' / c, div_pos hs' hc, θ, rfl⟩,
      typeIIIParam_dilation_elim_c hc s' θ⟩

end

end Papers.arxiv_2605_11646

end
