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

public import Papers.arxiv_2605_11646.AnisotropicCharts

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Riemann-Type Stationary Surfaces of Type II

Explicit horizontal-circle foliation, global harmonic graph representation, 180-degree
Schwarz-reflection extension, boundary-line and planar-end asymptotics for the Riemann-type
stationary surfaces of Type II (`typeIIFoliation`, `typeIIExtendedSurface`, `typeIIHeight`),
and non-harmonicity of `y(x, z)` on Type II (`typeIIYGraph`).

## Main declarations

- Type II (`\ref{t6}`): `typeIIa`, `typeIIr`, `typeIIDomain`, `typeIIParam`, `typeIIFoliation`,
  `typeIISurface`, `isDirichletCAMC_typeIIFoliation`, `rotLineII`, `typeIIExtendedSurface`,
  `typeIIHeight`, `harmonicAt_typeIIHeight`, `isDirichletCAMCOn_typeIIHeight`,
  `graphImmersion_typeIIHeight_image`, and all six properties of Theorem `\ref{t6}`.
- Type II remark: `typeIIYGraph`, `laplacian_typeIIYGraph`, `not_harmonicAt_typeIIYGraph`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 3 (`\label{s3}`): Theorem `\ref{t6}` (`\eqref{rie2}`)
and the non-harmonicity remark on `y(x, z)`.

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

private lemma sq_add_sq_pos_of_ne_zero {p : ℝ²} (hp : p ≠ 0) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
  have h0 : p ≠ toLp 2 ![0, 0] := fun h ↦ hp (by rw [h]; ext i; fin_cases i <;> rfl)
  simpa using sq_add_sq_pos_of_ne_toLp h0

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


/-! ### 1. Theorem `\ref{t6}` — Riemann-Type Stationary Surfaces of Type II -/

/-- Horizontal center `a(s) = -1 / (λ s + c)` of the Type II foliation. -/
def typeIIa (lam c s : ℝ) : ℝ := -(1 / (lam * s + c))
theorem typeIIa_def (lam c : ℝ) : typeIIa lam c = fun s ↦ -(1 / (lam * s + c)) := by rfl
@[simp, grind =] theorem typeIIa_apply (lam c s : ℝ) :
    typeIIa lam c s = -(1 / (lam * s + c)) := by rfl

/-- Circle radius `r(s) = 1 / (λ s + c)` of the Type II foliation. -/
def typeIIr (lam c s : ℝ) : ℝ := 1 / (lam * s + c)
theorem typeIIr_def (lam c : ℝ) : typeIIr lam c = fun s ↦ 1 / (lam * s + c) := by rfl
@[simp, grind =] theorem typeIIr_apply (lam c s : ℝ) :
    typeIIr lam c s = 1 / (lam * s + c) := by rfl

/-- Parameter domain `(-c / λ, +∞)` of the Type II foliation. -/
def typeIIDomain (lam c : ℝ) : Set ℝ := Set.Ioi (-(c / lam))
theorem typeIIDomain_def (lam c : ℝ) : typeIIDomain lam c = Set.Ioi (-(c / lam)) := by rfl
@[simp, grind =] theorem mem_typeIIDomain_iff (lam c s : ℝ) :
    s ∈ typeIIDomain lam c ↔ -(c / lam) < s := Iff.rfl

private lemma typeII_denom_pos {lam c s : ℝ} (hlam : 0 < lam) (hs : s ∈ typeIIDomain lam c) :
    0 < lam * s + c := by
  have hmul : lam * -(c / lam) < lam * s := mul_lt_mul_of_pos_left hs hlam
  rw [show lam * -(c / lam) = -c by field_simp [hlam.ne']] at hmul; linarith

/-- Horizontal-circle parametrization of the Type II Riemann-type surface. -/
def typeIIParam (lam c : ℝ) : ℝ² → ℝ³ :=
  horizCircleParam (typeIIa lam c) (fun _ ↦ 0) (typeIIr lam c)
theorem typeIIParam_def (lam c : ℝ) :
    typeIIParam lam c = horizCircleParam (typeIIa lam c) (fun _ ↦ 0) (typeIIr lam c) := by rfl

/-- Explicit coordinate formula for `typeIIParam`. -/
theorem typeIIParam_eq_rie2 (lam c s θ : ℝ) :
    typeIIParam lam c (toLp 2 ![s, θ]) =
      toLp 2 ![(-1 + Real.cos θ) / (lam * s + c), Real.sin θ / (lam * s + c), s] := by
  ext k; fin_cases k <;> simp [typeIIParam_def] <;> ring

private lemma contDiffOn_typeIIr (lam c : ℝ) (hlam : 0 < lam) :
    ContDiffOn ℝ ⊤ (typeIIr lam c) (typeIIDomain lam c) := by
  rw [typeIIr_def]
  exact contDiffOn_const.div ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
    fun _ hs ↦ (typeII_denom_pos hlam hs).ne'

private lemma contDiffOn_typeIIa (lam c : ℝ) (hlam : 0 < lam) :
    ContDiffOn ℝ ⊤ (typeIIa lam c) (typeIIDomain lam c) := by
  rw [show typeIIa lam c = fun s ↦ -(typeIIr lam c s) from funext fun _ ↦ rfl]
  exact (contDiffOn_typeIIr lam c hlam).neg

/-- Smooth horizontal-circle foliation of the Type II surface over `(-c / λ, +∞)`. -/
def typeIIFoliation (lam c : ℝ) (hlam : 0 < lam) : CyclicFoliation :=
  horizCircleFoliation (typeIIDomain lam c) (typeIIa lam c) (fun _ ↦ 0) (typeIIr lam c)
    isOpen_Ioi ⟨-(c / lam) + 1, by simp [typeIIDomain]⟩ isPreconnected_Ioi
    (contDiffOn_typeIIa lam c hlam) contDiffOn_const (contDiffOn_typeIIr lam c hlam)
    (fun _ hs ↦ div_pos one_pos (typeII_denom_pos hlam hs))

@[simp, grind =] theorem typeIIFoliation_domain (lam c : ℝ) (hlam : 0 < lam) :
    (typeIIFoliation lam c hlam).domain = typeIIDomain lam c := horizCircleFoliation_domain ..

@[simp, grind =] theorem typeIIFoliation_param (lam c : ℝ) (hlam : 0 < lam) :
    (typeIIFoliation lam c hlam).param = typeIIParam lam c := horizCircleFoliation_param ..

/-- Geometric Type II surface `Σ_{λ,c}` in `ℝ³`. -/
def typeIISurface (lam c : ℝ) (hlam : 0 < lam) : Set ℝ³ := (typeIIFoliation lam c hlam).surface
theorem typeIISurface_def (lam c : ℝ) (hlam : 0 < lam) :
    typeIISurface lam c hlam = (typeIIFoliation lam c hlam).surface := by rfl
@[simp, grind =] theorem mem_typeIISurface_iff (lam c : ℝ) (hlam : 0 < lam) {x : ℝ³} :
    x ∈ typeIISurface lam c hlam ↔ ∃ s ∈ typeIIDomain lam c, ∃ θ : ℝ,
      typeIIParam lam c (toLp 2 ![s, θ]) = x := by
  rw [typeIISurface_def, CyclicFoliation.mem_surface_iff, typeIIFoliation_domain,
    typeIIFoliation_param]

private lemma typeII_derivs {lam c s : ℝ} (hlam : 0 < lam) (hs : s ∈ typeIIDomain lam c) :
    let u := lam * s + c
    deriv (typeIIr lam c) s = -(lam / u ^ 2) ∧
      deriv (deriv (typeIIr lam c)) s = 2 * lam ^ 2 / u ^ 3 ∧
      deriv (typeIIa lam c) s = lam / u ^ 2 ∧
      deriv (deriv (typeIIa lam c)) s = -(2 * lam ^ 2 / u ^ 3) := by
  intro u
  have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ lam * x + c) lam t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const c
  have hr1_at : ∀ t : ℝ, lam * t + c ≠ 0 →
      HasDerivAt (typeIIr lam c) (-(lam / (lam * t + c) ^ 2)) t := fun t ht ↦ by
    rw [show typeIIr lam c = fun x ↦ (lam * x + c)⁻¹ by funext x; simp [typeIIr]]
    simpa [neg_div] using (hlin t).fun_inv ht
  have ha1_at : ∀ t : ℝ, lam * t + c ≠ 0 →
      HasDerivAt (typeIIa lam c) (lam / (lam * t + c) ^ 2) t := fun t ht ↦ by
    rw [show typeIIa lam c = fun x ↦ -(typeIIr lam c x) from funext fun _ ↦ rfl]
    simpa using (hr1_at t ht).fun_neg
  have hu : u ≠ 0 := (typeII_denom_pos hlam hs).ne'
  have hev_ne : ∀ᶠ t in 𝓝 s, lam * t + c ≠ 0 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ (typeII_denom_pos hlam ht).ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ (lam * x + c) ^ 2) (2 * u * lam) s := by
    simpa [u] using (hlin s).fun_pow 2
  have ha2_d : HasDerivAt (fun x ↦ lam / (lam * x + c) ^ 2) (-(2 * lam ^ 2 / u ^ 3)) s := by
    refine ((hasDerivAt_const s lam).fun_div hsq (pow_ne_zero 2 hu)).congr_deriv ?_
    dsimp only [u]; field_simp [hu]; ring
  refine ⟨(hr1_at s hu).deriv, ?_, (ha1_at s hu).deriv, ?_⟩
  · exact ((show HasDerivAt (fun x ↦ -(lam / (lam * x + c) ^ 2)) (2 * lam ^ 2 / u ^ 3) s by
      simpa using ha2_d.fun_neg).congr_of_eventuallyEq
      (hev_ne.mono fun t ht ↦ (hr1_at t ht).deriv)).deriv
  · exact (ha2_d.congr_of_eventuallyEq (hev_ne.mono fun t ht ↦ (ha1_at t ht).deriv)).deriv

/-- The Type II horizontal-circle foliation is stationary (`Λ = 0`) for the Dirichlet energy. -/
theorem isDirichletCAMC_typeIIFoliation (lam c : ℝ) (hlam : 0 < lam) :
    (typeIIFoliation lam c hlam).IsDirichletCAMC 0 := by
  refine isDirichletCAMC_horizCircle_zero _ _ _ _ _ _ (fun s hs ↦ ⟨Real.pi, ?_⟩) (fun s hs θ ↦ ?_)
  · rcases typeII_derivs hlam hs with ⟨hr1, _, ha1, _⟩
    have hu := (typeII_denom_pos hlam hs).ne'
    rw [hr1, ha1, Real.cos_pi, show -(lam / (lam * s + c) ^ 2) + lam / (lam * s + c) ^ 2 * -1 =
      -(2 * lam / (lam * s + c) ^ 2) by ring]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hlam.ne') (pow_ne_zero 2 hu))
  · rcases typeII_derivs hlam hs with ⟨hr1, hr2, ha1, ha2⟩
    rw [hr1, hr2, ha1, ha2, typeIIr_apply]
    field_simp [(typeII_denom_pos hlam hs).ne']; linear_combination Real.cos_sq_add_sin_sq θ

/-- 180-degree rotation around the horizontal line `L = {x = 0, z = -c / λ}`. -/
def rotLineII (lam c : ℝ) (x : ℝ³) : ℝ³ := toLp 2 ![-x 0, x 1, -(2 * c / lam) - x 2]
theorem rotLineII_def (lam c : ℝ) :
    rotLineII lam c = fun x ↦ toLp 2 ![-x 0, x 1, -(2 * c / lam) - x 2] := by rfl
@[simp, grind =] theorem rotLineII_apply_zero (lam c : ℝ) (x : ℝ³) :
    rotLineII lam c x 0 = -x 0 := by rfl
@[simp, grind =] theorem rotLineII_apply_one (lam c : ℝ) (x : ℝ³) :
    rotLineII lam c x 1 = x 1 := by rfl
@[simp, grind =] theorem rotLineII_apply_two (lam c : ℝ) (x : ℝ³) :
    rotLineII lam c x 2 = -(2 * c / lam) - x 2 := by rfl

/-- `rotLineII lam c` coincides with the 180-degree Euclidean axis rotation about `L`. -/
theorem rotLineII_eq_rotateAroundAxis (lam c : ℝ) (x : ℝ³) :
    rotLineII lam c x =
      rotateAroundAxis (toLp 2 ![0, 0, -(c / lam)]) (EuclideanSpace.single 1 1) Real.pi x := by
  ext k; fin_cases k <;>
    simp [rotLineII_def, rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply]
  ring

/-- `rotLineII lam c` is an involution. -/
theorem rotLineII_involutive (lam c : ℝ) (x : ℝ³) : rotLineII lam c (rotLineII lam c x) = x := by
  ext k; fin_cases k <;> simp

/-- Extended Type II surface `Σ̃_{λ,c}` obtained by 180-degree rotation about `L` together with
the line `L = {x = 0, z = -c / λ}`. -/
def typeIIExtendedSurface (lam c : ℝ) (hlam : 0 < lam) : Set ℝ³ :=
  typeIISurface lam c hlam ∪ (rotLineII lam c '' typeIISurface lam c hlam) ∪
    {x : ℝ³ | x 0 = 0 ∧ x 2 = -(c / lam)}
theorem typeIIExtendedSurface_def (lam c : ℝ) (hlam : 0 < lam) :
    typeIIExtendedSurface lam c hlam =
      typeIISurface lam c hlam ∪ (rotLineII lam c '' typeIISurface lam c hlam) ∪
        {x : ℝ³ | x 0 = 0 ∧ x 2 = -(c / lam)} := by rfl
@[simp, grind =] theorem mem_typeIIExtendedSurface_iff (lam c : ℝ) (hlam : 0 < lam) {x : ℝ³} :
    x ∈ typeIIExtendedSurface lam c hlam ↔
      x ∈ typeIISurface lam c hlam ∨ x ∈ rotLineII lam c '' typeIISurface lam c hlam ∨
        (x 0 = 0 ∧ x 2 = -(c / lam)) := by
  rw [typeIIExtendedSurface_def]; simp [or_assoc]

/-- Exact global harmonic height function `z = -c/λ - (2/λ) x / (x² + y²)` of the extended
Type II surface off the `z`-axis. -/
def typeIIHeight (lam c : ℝ) (p : ℝ²) : ℝ :=
  -(c / lam) - (2 / lam) * (p 0 / (p 0 ^ 2 + p 1 ^ 2))
theorem typeIIHeight_def (lam c : ℝ) :
    typeIIHeight lam c = fun p ↦ -(c / lam) - (2 / lam) * (p 0 / (p 0 ^ 2 + p 1 ^ 2)) := by rfl
@[simp, grind =] theorem typeIIHeight_apply (lam c : ℝ) (p : ℝ²) :
    typeIIHeight lam c p = -(c / lam) - (2 / lam) * (p 0 / (p 0 ^ 2 + p 1 ^ 2)) := by rfl

/-- `typeIIHeight lam c` is harmonic at every `p ≠ 0` in `ℝ²`. -/
theorem harmonicAt_typeIIHeight {lam c : ℝ} {p : ℝ²} (hp : p ≠ 0) :
    HarmonicAt (typeIIHeight lam c) p := by
  have hcd : ∀ q : ℝ², q ≠ 0 → ContDiffAt ℝ 2 (typeIIHeight lam c) q := fun q hq ↦ by
    rw [typeIIHeight_def]
    have hP0 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff (n := 2)
    have hP1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff (n := 2)
    exact contDiffAt_const.sub (contDiffAt_const.mul
      (hP0.contDiffAt.div ((hP0.pow 2).add (hP1.pow 2)).contDiffAt
        (sq_add_sq_pos_of_ne_zero hq).ne'))
  refine ⟨hcd p hp, Filter.eventually_of_mem (isOpen_ne.mem_nhds hp) fun q hq ↦ ?_⟩
  rw [Pi.zero_apply, laplacian_eq_coord_derivs (hcd q hq)]
  have hD := (sq_add_sq_pos_of_ne_zero hq).ne'
  have hdx : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 + q 1 ^ 2) (2 * x) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).fun_pow 2).add_const (q 1 ^ 2)
  have hdy : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ q 0 ^ 2 + t ^ 2) (2 * y) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).fun_pow 2).const_add (q 0 ^ 2)
  have hx1 : ∀ x : ℝ, x ^ 2 + q 1 ^ 2 ≠ 0 →
      HasDerivAt (fun t ↦ typeIIHeight lam c (toLp 2 ![t, q 1]))
        (-(2 / lam) * ((q 1 ^ 2 - x ^ 2) / (x ^ 2 + q 1 ^ 2) ^ 2)) x := fun x hx ↦ by
    rw [show (fun t ↦ typeIIHeight lam c (toLp 2 ![t, q 1])) =
      fun t ↦ -(c / lam) - (2 / lam) * (t / (t ^ 2 + q 1 ^ 2)) by funext t; simp]
    exact ((hasDerivAt_const x _).fun_sub
      (((hasDerivAt_id x).fun_div (hdx x) hx).const_mul (2 / lam))).congr_deriv
      (by simp only [id_eq]; ring)
  have hy1 : ∀ y : ℝ, q 0 ^ 2 + y ^ 2 ≠ 0 →
      HasDerivAt (fun t ↦ typeIIHeight lam c (toLp 2 ![q 0, t]))
        ((2 / lam) * (2 * q 0 * y / (q 0 ^ 2 + y ^ 2) ^ 2)) y := fun y hy ↦ by
    rw [show (fun t ↦ typeIIHeight lam c (toLp 2 ![q 0, t])) =
      fun t ↦ -(c / lam) - (2 / lam) * (q 0 / (q 0 ^ 2 + t ^ 2)) by funext t; simp]
    exact ((hasDerivAt_const y _).fun_sub
      (((hasDerivAt_const y _).fun_div (hdy y) hy).const_mul (2 / lam))).congr_deriv (by ring)
  have hx2 : HasDerivAt (fun x ↦ -(2 / lam) * ((q 1 ^ 2 - x ^ 2) / (x ^ 2 + q 1 ^ 2) ^ 2))
      (-(2 / lam) * (2 * q 0 * (q 0 ^ 2 - 3 * q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)) (q 0) := by
    have hn : HasDerivAt (fun x : ℝ ↦ q 1 ^ 2 - x ^ 2) (-2 * q 0) (q 0) := by
      simpa [neg_mul] using (hasDerivAt_const (q 0) (q 1 ^ 2)).fun_sub
        ((hasDerivAt_id (q 0)).fun_pow 2)
    have hd : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + q 1 ^ 2) ^ 2)
        (4 * q 0 * (q 0 ^ 2 + q 1 ^ 2)) (q 0) := ((hdx (q 0)).fun_pow 2).congr_deriv (by ring)
    exact ((hn.fun_div hd (pow_ne_zero 2 hD)).const_mul (-(2 / lam))).congr_deriv
      (by field_simp [hD]; ring)
  have hy2 : HasDerivAt (fun y ↦ (2 / lam) * (2 * q 0 * y / (q 0 ^ 2 + y ^ 2) ^ 2))
      ((2 / lam) * (2 * q 0 * (q 0 ^ 2 - 3 * q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)) (q 1) := by
    have hn : HasDerivAt (fun y : ℝ ↦ 2 * q 0 * y) (2 * q 0) (q 1) := by
      simpa using (hasDerivAt_id (q 1)).const_mul (2 * q 0)
    have hd : HasDerivAt (fun y : ℝ ↦ (q 0 ^ 2 + y ^ 2) ^ 2)
        (4 * q 1 * (q 0 ^ 2 + q 1 ^ 2)) (q 1) := ((hdy (q 1)).fun_pow 2).congr_deriv (by ring)
    exact ((hn.fun_div hd (pow_ne_zero 2 hD)).const_mul (2 / lam)).congr_deriv
      (by field_simp [hD]; ring)
  rw [(hx2.congr_of_eventuallyEq (((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + q 1 ^ 2)
        |>.continuousAt.eventually_ne hD).mono fun x hx ↦ (hx1 x hx).deriv)).deriv,
    (hy2.congr_of_eventuallyEq (((by fun_prop : Continuous fun y : ℝ ↦ q 0 ^ 2 + y ^ 2)
        |>.continuousAt.eventually_ne hD).mono fun y hy ↦ (hy1 y hy).deriv)).deriv]; ring

/-- The global harmonic graph `TauCeti.graphImmersion (typeIIHeight lam c)` has vanishing
Dirichlet anisotropic mean curvature at every `p ≠ 0`. -/
theorem dirichletAnisotropicMeanCurvature_typeIIHeight {lam c : ℝ} {p : ℝ²} (hp : p ≠ 0) :
    dirichletAnisotropicMeanCurvature (TauCeti.graphImmersion (typeIIHeight lam c)) p = 0 :=
  dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt
    (harmonicAt_typeIIHeight hp)

/-- The graph immersion of `typeIIHeight lam c` is a Dirichlet CAMC (`Λ = 0`) surface on
`ℝ² \ {0}`. -/
theorem isDirichletCAMCOn_typeIIHeight (lam c : ℝ) :
    IsDirichletCAMCOn (TauCeti.graphImmersion (typeIIHeight lam c)) 0 {p : ℝ² | p ≠ 0} :=
  isDirichletCAMCOn_graphImmersion_of_harmonicAt fun _ hp ↦ harmonicAt_typeIIHeight hp

private lemma typeIISurface_implicit_eq {lam c : ℝ} (hlam : 0 < lam) {x : ℝ³}
    (hx : x ∈ typeIISurface lam c hlam) :
    (lam * x 2 + c) * (x 0 ^ 2 + x 1 ^ 2) = -2 * x 0 := by
  rw [mem_typeIISurface_iff] at hx; rcases hx with ⟨s, hs, θ, rfl⟩
  rw [typeIIParam_eq_rie2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  field_simp [(typeII_denom_pos hlam hs).ne']; linear_combination Real.cos_sq_add_sin_sq θ

private lemma mem_typeIISurface_of_implicit {lam c : ℝ} (hlam : 0 < lam) {x : ℝ³}
    (hz : -(c / lam) < x 2) (heq : (lam * x 2 + c) * (x 0 ^ 2 + x 1 ^ 2) = -2 * x 0) :
    x ∈ typeIISurface lam c hlam := by
  have hu : 0 < lam * x 2 + c := typeII_denom_pos hlam hz
  let α : ℝ := (lam * x 2 + c) * x 0 + 1; let β : ℝ := (lam * x 2 + c) * x 1
  rcases exists_cos_sin_of_sq_add_sq_eq_one
    (show α ^ 2 + β ^ 2 = 1 by dsimp [α, β]; linear_combination (lam * x 2 + c) * heq) with
    ⟨θ, hcos, hsin⟩
  rw [mem_typeIISurface_iff]; refine ⟨x 2, hz, θ, ?_⟩; rw [typeIIParam_eq_rie2]
  ext k; fin_cases k
  · simp [hcos, α]; field_simp [hu.ne']
  · simp [hsin, β]; field_simp [hu.ne']
  · simp

private lemma mem_typeIIExtendedSurface_iff_implicit {lam c : ℝ} (hlam : 0 < lam) {x : ℝ³} :
    x ∈ typeIIExtendedSurface lam c hlam ↔
      (lam * x 2 + c) * (x 0 ^ 2 + x 1 ^ 2) = -2 * x 0 := by
  rw [mem_typeIIExtendedSurface_iff]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩ | ⟨hx0, hx2⟩)
    · exact typeIISurface_implicit_eq hlam hx
    · have hYi := typeIISurface_implicit_eq hlam hy
      simp only [rotLineII_apply_zero, rotLineII_apply_one, rotLineII_apply_two, neg_sq]
      rw [show lam * (-(2 * c / lam) - y 2) + c = -(lam * y 2 + c) by
        field_simp [hlam.ne']; ring]; linarith
    · rw [hx0, hx2]; field_simp [hlam.ne']; ring
  · intro heq
    rcases lt_trichotomy (x 2) (-(c / lam)) with hlt | hzeq | hgt
    · right; left
      refine ⟨rotLineII lam c x, mem_typeIISurface_of_implicit hlam
        (by rw [rotLineII_apply_two]
            linarith [show -(2 * c / lam) = -(c / lam) + -(c / lam) by ring])
        ?_, rotLineII_involutive ..⟩
      simp only [rotLineII_apply_zero, rotLineII_apply_one, rotLineII_apply_two, neg_sq]
      rw [show lam * (-(2 * c / lam) - x 2) + c = -(lam * x 2 + c) by
        field_simp [hlam.ne']; ring]; linarith
    · right; right
      rw [show lam * x 2 + c = 0 by rw [hzeq]; field_simp [hlam.ne']; ring, zero_mul] at heq
      exact ⟨by linarith, hzeq⟩
    · left; exact mem_typeIISurface_of_implicit hlam hgt heq

/-- **Global harmonic graph identification of Type II.** Off the `z`-axis, `typeIIExtendedSurface`
coincides exactly with the smooth harmonic graph `TauCeti.graphImmersion (typeIIHeight lam c)`. -/
theorem graphImmersion_typeIIHeight_image (lam c : ℝ) (hlam : 0 < lam) :
    TauCeti.graphImmersion (typeIIHeight lam c) '' {p : ℝ² | p ≠ 0} =
      typeIIExtendedSurface lam c hlam \ {x : ℝ³ | x 0 = 0 ∧ x 1 = 0} := by
  ext X
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff,
    mem_typeIIExtendedSurface_iff_implicit hlam]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hD := (sq_add_sq_pos_of_ne_zero hp).ne'
    rw [graphImmersion_toLp2]
    refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ hp ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, typeIIHeight_apply]
      field_simp [hlam.ne', hD]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
      ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro ⟨himp, hnotz⟩
    let p : ℝ² := toLp 2 ![X 0, X 1]
    have hp : p ≠ 0 := fun h0 ↦ hnotz ⟨congrArg (fun v : ℝ² ↦ v 0) h0,
      congrArg (fun v : ℝ² ↦ v 1) h0⟩
    have hD := (sq_add_sq_pos_of_ne_zero hp).ne'
    have hX2 : typeIIHeight lam c p = X 2 := by
      rw [typeIIHeight_apply]; refine mul_left_cancel₀ (mul_ne_zero hlam.ne' hD) ?_
      rw [show lam * (p 0 ^ 2 + p 1 ^ 2) *
          (-(c / lam) - 2 / lam * (p 0 / (p 0 ^ 2 + p 1 ^ 2))) =
          -c * (p 0 ^ 2 + p 1 ^ 2) - 2 * p 0 by field_simp [hlam.ne', hD]]
      dsimp [p]; linarith
    refine ⟨p, hp, ?_⟩
    rw [graphImmersion_toLp2, hX2]; ext k; fin_cases k <;> simp [p]

/-- **Theorem `\ref{t6}` (1).** `typeIISurface lam c hlam` lies in `{z > -c / λ}`. -/
theorem typeIISurface_subset_halfSpace (lam c : ℝ) (hlam : 0 < lam) :
    typeIISurface lam c hlam ⊆ {x : ℝ³ | -(c / lam) < x 2} := by
  intro x hx; rw [mem_typeIISurface_iff] at hx
  rcases hx with ⟨s, hs, _, rfl⟩; simpa [typeIIParam_eq_rie2] using hs

/-- **Theorem `\ref{t6}` (2).** For every `θ`, as `s → +∞`, `typeIIParam lam c (s, θ)` approaches
`(0, 0, +∞)`, so `typeIISurface lam c hlam` is asymptotic to the `z`-axis. -/
theorem tendsto_typeIIParam_asymptotic_zAxis {lam c : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, θ]) 0) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, θ]) 1) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, θ]) 2) atTop atTop := by
  have hden : Tendsto (fun s : ℝ ↦ lam * s + c) atTop atTop :=
    (tendsto_id.const_mul_atTop hlam).atTop_add tendsto_const_nhds
  exact ⟨(tendsto_const_nhds (x := -1 + Real.cos θ) |>.div_atTop hden).congr
      fun s ↦ by simp [typeIIParam_eq_rie2],
    (tendsto_const_nhds (x := Real.sin θ) |>.div_atTop hden).congr
      fun s ↦ by simp [typeIIParam_eq_rie2],
    tendsto_id.congr fun s ↦ by simp [typeIIParam_eq_rie2]⟩

/-- **Theorem `\ref{t6}` (3a).** At `θ = 0`, every horizontal circle meets the `z`-axis at
`(0, 0, s)`. -/
theorem typeIIParam_zero_eq_zAxis {lam c s : ℝ} :
    typeIIParam lam c (toLp 2 ![s, 0]) = toLp 2 ![0, 0, s] := by
  rw [typeIIParam_eq_rie2]; ext k; fin_cases k <;> simp

/-- **Theorem `\ref{t6}` (3b).** For `s ∈ typeIIDomain lam c`, `typeIIParam lam c (s, θ)` lies on
the `z`-axis if and only if `Real.cos θ = 1`. -/
theorem typeIIParam_mem_zAxis_iff {lam c s : ℝ} (hlam : 0 < lam) (hs : s ∈ typeIIDomain lam c)
    (θ : ℝ) :
    (typeIIParam lam c (toLp 2 ![s, θ]) 0 = 0 ∧ typeIIParam lam c (toLp 2 ![s, θ]) 1 = 0) ↔
      Real.cos θ = 1 := by
  have hu := (typeII_denom_pos hlam hs).ne'
  rw [typeIIParam_eq_rie2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_zero_iff, hu, or_false]
  exact ⟨fun ⟨h0, _⟩ ↦ by linarith, fun hc ↦ ⟨by linarith,
    sq_eq_zero_iff.mp (by nlinarith [Real.cos_sq_add_sin_sq θ, hc])⟩⟩

/-- **Theorem `\ref{t6}` (3c).** Each horizontal circle slice of `typeIIFoliation` intersects the
`z`-axis in the unique point `(0, 0, s)`. -/
theorem typeIIFoliation_circleSlice_inter_zAxis {lam c s : ℝ} (hlam : 0 < lam)
    (hs : s ∈ typeIIDomain lam c) :
    (typeIIFoliation lam c hlam).circleSlice s ∩ {x : ℝ³ | x 0 = 0 ∧ x 1 = 0} =
      {toLp 2 ![0, 0, s]} := by
  ext x
  simp only [Set.mem_inter_iff, CyclicFoliation.mem_circleSlice_iff, typeIIFoliation_param,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨θ, rfl⟩, h0, h1⟩
    have hcos : Real.cos θ = 1 := (typeIIParam_mem_zAxis_iff hlam hs θ).mp ⟨h0, h1⟩
    have hsin : Real.sin θ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.cos_sq_add_sin_sq θ, hcos])
    ext k; fin_cases k <;> simp [typeIIParam_eq_rie2, hcos, hsin]
  · rintro rfl; exact ⟨⟨0, typeIIParam_zero_eq_zAxis⟩, by simp, by simp⟩

/-- **Theorem `\ref{t6}` (4a).** Along `θ(s) = y / r(s)`, `typeIIParam lam c (s, θ(s))` converges
to `(0, y, -c / λ)` as `s → (-c / λ)⁺`. -/
theorem tendsto_typeIIParam_boundaryLine {lam c : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, y / typeIIr lam c s]))
      (𝓝[>] (-(c / lam))) (𝓝 (toLp 2 ![0, y, -(c / lam)])) := by
  have hu : Tendsto (fun s : ℝ ↦ lam * s + c) (𝓝[>] (-(c / lam))) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hs ↦ typeII_denom_pos hlam hs⟩
    have h := ((by fun_prop : Continuous fun s : ℝ ↦ lam * s + c).continuousAt
      (x := -(c / lam))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-(c / lam))))
    rwa [show lam * -(c / lam) + c = 0 by field_simp [hlam.ne']; ring] at h
  have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (y * t) - 1) 0 0 := by
    simpa using (((hasDerivAt_id 0).const_mul y).cos).sub_const 1
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (y * t)) y 0 := by
    simpa using ((hasDerivAt_id 0).const_mul y).sin
  have h0 : Tendsto (fun s ↦ (-1 + Real.cos (y / typeIIr lam c s)) / (lam * s + c))
      (𝓝[>] (-(c / lam))) (𝓝 0) :=
    ((tendsto_div_nhdsGT_zero_of_hasDerivAt hcos_d (by simp)).comp hu).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [typeIIr_apply, div_div_eq_mul_div, div_one]; ring
  have h1 : Tendsto (fun s ↦ Real.sin (y / typeIIr lam c s) / (lam * s + c))
      (𝓝[>] (-(c / lam))) (𝓝 y) :=
    ((tendsto_div_nhdsGT_zero_of_hasDerivAt hsin_d (by simp)).comp hu).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [typeIIr_apply, div_div_eq_mul_div, div_one]
  exact (tendsto_toLp_fin3 h0 h1 (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).congr
    fun s ↦ by rw [typeIIParam_eq_rie2]; rfl

/-- **Theorem `\ref{t6}` (4b).** The boundary intersection of `closure (typeIISurface lam c hlam)`
with `z = -c / λ` is the straight line `L = {x = 0, z = -c / λ}`. -/
theorem closure_typeIISurface_inter_plane (lam c : ℝ) (hlam : 0 < lam) :
    closure (typeIISurface lam c hlam) ∩ {x : ℝ³ | x 2 = -(c / lam)} =
      {x : ℝ³ | x 0 = 0 ∧ x 2 = -(c / lam)} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hx2⟩; refine ⟨?_, hx2⟩
    let F : ℝ³ → ℝ := fun v ↦ (lam * v 2 + c) * (v 0 ^ 2 + v 1 ^ 2) + 2 * v 0
    have hF_cont : Continuous F := by
      have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous
      exact ((continuous_const.mul h2 |>.add continuous_const).mul
        ((h0.pow 2).add (h1.pow 2))).add (continuous_const.mul h0)
    have hFx : F x = 0 := closure_minimal
      (fun v hv ↦ by dsimp [F]; linarith [typeIISurface_implicit_eq hlam hv])
      (isClosed_eq hF_cont continuous_const) hx
    dsimp [F] at hFx
    rw [show lam * x 2 + c = 0 by rw [hx2]; field_simp [hlam.ne']; ring, zero_mul, zero_add] at hFx
    linarith
  · rintro ⟨hx0, hx2⟩; refine ⟨?_, hx2⟩
    rw [show x = toLp 2 ![0, x 1, -(c / lam)] by ext k; fin_cases k <;> simp [hx0, hx2]]
    exact mem_closure_of_tendsto (tendsto_typeIIParam_boundaryLine hlam (x 1))
      (eventually_nhdsWithin_of_forall fun s hs ↦
        (mem_typeIISurface_iff lam c hlam).mpr ⟨s, hs, x 1 / typeIIr lam c s, rfl⟩)

/-- **Theorem `\ref{t6}` (5a).** The horizontal slice of `typeIIExtendedSurface` at `z = -c / λ`
is the straight line `L = {x = 0, z = -c / λ}`. -/
theorem typeIIExtendedSurface_inter_plane_eq_line (lam c : ℝ) (hlam : 0 < lam) :
    typeIIExtendedSurface lam c hlam ∩ {x : ℝ³ | x 2 = -(c / lam)} =
      {x : ℝ³ | x 0 = 0 ∧ x 2 = -(c / lam)} := by
  ext x
  simp only [Set.mem_inter_iff, mem_typeIIExtendedSurface_iff_implicit hlam, Set.mem_ofPred_eq]
  refine ⟨fun ⟨heq, hx2⟩ ↦ ?_,
    fun ⟨hx0, hx2⟩ ↦ ⟨by rw [hx0, hx2]; field_simp [hlam.ne']; ring, hx2⟩⟩
  rw [show lam * x 2 + c = 0 by rw [hx2]; field_simp [hlam.ne']; ring, zero_mul] at heq
  exact ⟨by linarith, hx2⟩

/-- **Theorem `\ref{t6}` (5b).** For every `z ≠ -c / λ`, the horizontal slice of
`typeIIExtendedSurface` at height `z` is the Euclidean circle of radius `1 / |λ z + c|` centered
at `(-1 / (λ z + c), 0, z)`. -/
theorem typeIIExtendedSurface_inter_plane_eq_circle {lam c z : ℝ} (hlam : 0 < lam)
    (hz : z ≠ -(c / lam)) :
    typeIIExtendedSurface lam c hlam ∩ {x : ℝ³ | x 2 = z} =
      {x : ℝ³ | x 2 = z ∧ ‖x - toLp 2 ![-(1 / (lam * z + c)), 0, z]‖ = 1 / |lam * z + c|} := by
  have hu_ne : lam * z + c ≠ 0 := fun h0 ↦ hz (by field_simp [hlam.ne']; linarith)
  ext x
  simp only [Set.mem_inter_iff, mem_typeIIExtendedSurface_iff_implicit hlam, Set.mem_ofPred_eq]
  refine ⟨fun ⟨heq, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, hnorm⟩ ↦ ⟨?_, hx2⟩⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg zero_le_one (abs_nonneg _)),
      norm_sq_sub_toLp_fin3, hx2, sub_self, zero_pow two_ne_zero, add_zero, sub_zero,
      div_pow, one_pow, sq_abs]
    rw [hx2] at heq; field_simp [hu_ne]; linear_combination (lam * z + c) * heq
  · rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg zero_le_one (abs_nonneg _)),
      norm_sq_sub_toLp_fin3, hx2, sub_self, zero_pow two_ne_zero, add_zero, sub_zero,
      div_pow, one_pow, sq_abs] at hnorm
    have h2 : (lam * z + c) * ((lam * z + c) * (x 0 ^ 2 + x 1 ^ 2) + 2 * x 0) = 0 := by
      field_simp [hu_ne] at hnorm ⊢; linarith
    rw [hx2]; linarith [(mul_eq_zero.mp h2).resolve_left hu_ne]

/-- **Theorem `\ref{t6}` (6a).** For any `θ` with `Real.cos θ ≠ 1`, as `s → (-c / λ)⁺`, the
horizontal radius squared of `typeIIParam lam c (s, θ)` diverges to `+∞` while `z → -c / λ`. -/
theorem tendsto_typeIIParam_planarEnd {lam c : ℝ} (hlam : 0 < lam) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, θ]) 0 ^ 2 +
        typeIIParam lam c (toLp 2 ![s, θ]) 1 ^ 2) (𝓝[>] (-(c / lam))) atTop ∧
      Tendsto (fun s ↦ typeIIParam lam c (toLp 2 ![s, θ]) 2) (𝓝[>] (-(c / lam)))
        (𝓝 (-(c / lam))) := by
  have hc_pos : 0 < 2 * (1 - Real.cos θ) := by linarith [lt_of_le_of_ne (Real.cos_le_one θ) hθ]
  have hu2 : Tendsto (fun s : ℝ ↦ (lam * s + c) ^ 2) (𝓝[>] (-(c / lam))) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hs ↦ sq_pos_of_pos (typeII_denom_pos hlam hs)⟩
    have h := ((by fun_prop : Continuous fun s : ℝ ↦ (lam * s + c) ^ 2).continuousAt
      (x := -(c / lam))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-(c / lam))))
    rwa [show (lam * -(c / lam) + c) ^ 2 = 0 by field_simp [hlam.ne']; ring] at h
  refine ⟨?_, (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr
    fun s ↦ by simp [typeIIParam_eq_rie2]⟩
  refine ((tendsto_inv_nhdsGT_zero.comp hu2).const_mul_atTop hc_pos).congr'
    (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [typeIIParam_eq_rie2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(typeII_denom_pos hlam hs).ne']
  linear_combination -Real.cos_sq_add_sin_sq θ

/-- **Theorem `\ref{t6}` (6b).** Symmetrically on `rotLineII lam c '' Σ_{λ,c}`, as
`s → (-c / λ)⁺`, the horizontal radius squared diverges to `+∞` while `z → (-c / λ)⁻`. -/
theorem tendsto_rotLineII_typeIIParam_planarEnd {lam c : ℝ} (hlam : 0 < lam) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun s ↦ rotLineII lam c (typeIIParam lam c (toLp 2 ![s, θ])) 0 ^ 2 +
        rotLineII lam c (typeIIParam lam c (toLp 2 ![s, θ])) 1 ^ 2) (𝓝[>] (-(c / lam))) atTop ∧
      Tendsto (fun s ↦ rotLineII lam c (typeIIParam lam c (toLp 2 ![s, θ])) 2)
        (𝓝[>] (-(c / lam))) (𝓝[<] (-(c / lam))) := by
  rcases tendsto_typeIIParam_planarEnd (c := c) hlam hθ with ⟨hrad, _⟩
  refine ⟨by simpa using hrad, tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_nhdsWithin_of_forall fun s (hs : -(c / lam) < s) ↦ ?_⟩⟩
  · have hlim : Tendsto (fun s : ℝ ↦ -(2 * c / lam) - s) (𝓝[>] (-(c / lam))) (𝓝 (-(c / lam))) := by
      have h := ((by fun_prop : Continuous fun s : ℝ ↦ -(2 * c / lam) - s).continuousAt
        (x := -(c / lam))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-(c / lam))))
      rwa [show -(2 * c / lam) - -(c / lam) = -(c / lam) by ring] at h
    exact hlim.congr fun s ↦ by simp [typeIIParam_eq_rie2]
  · simp only [rotLineII_apply_two, typeIIParam_eq_rie2, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Set.mem_Iio]
    linarith [show -(2 * c / lam) = -(c / lam) + -(c / lam) by ring]

/-! ### 2. Remark Following Theorem `\ref{t6}` — Non-Harmonicity of `y(x, z)` on Type II -/

/-- Upper sideways graph `y(x, z) = √(-2 x / (λ z + c) - x²)` over the `(x, z)`-plane for the
Type II surface. -/
def typeIIYGraph (lam c : ℝ) (q : ℝ²) : ℝ := Real.sqrt (-2 * q 0 / (lam * q 1 + c) - q 0 ^ 2)
theorem typeIIYGraph_def (lam c : ℝ) :
    typeIIYGraph lam c = fun q ↦ Real.sqrt (-2 * q 0 / (lam * q 1 + c) - q 0 ^ 2) := by rfl
@[simp, grind =] theorem typeIIYGraph_apply (lam c : ℝ) (q : ℝ²) :
    typeIIYGraph lam c q = Real.sqrt (-2 * q 0 / (lam * q 1 + c) - q 0 ^ 2) := by rfl

/-- Every point `(q 0, typeIIYGraph lam c q, q 1)` in the real domain lies on `typeIISurface`. -/
theorem typeIIYGraph_mem_typeIISurface {lam c : ℝ} (hlam : 0 < lam) {q : ℝ²}
    (hz : -(c / lam) < q 1) (hu : 0 ≤ -2 * q 0 / (lam * q 1 + c) - q 0 ^ 2) :
    toLp 2 ![q 0, typeIIYGraph lam c q, q 1] ∈ typeIISurface lam c hlam := by
  refine mem_typeIISurface_of_implicit hlam (by simpa using hz) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, typeIIYGraph_apply, Real.sq_sqrt hu]
  field_simp [(typeII_denom_pos hlam hz).ne']; ring

/-- Exact Euclidean Laplacian of `y(x, z) = typeIIYGraph lam c (x, z)` on the open domain where
`λ z + c ≠ 0` and `-2 x / (λ z + c) - x² > 0`. -/
theorem laplacian_typeIIYGraph {lam c : ℝ} {q : ℝ²} (hw : lam * q 1 + c ≠ 0)
    (hu : 0 < -2 * q 0 / (lam * q 1 + c) - q 0 ^ 2) :
    let w := lam * q 1 + c
    let u := -2 * q 0 / w - q 0 ^ 2
    Δ (typeIIYGraph lam c) q =
      (-(w ^ 2) + lam ^ 2 * q 0 ^ 2 * (3 + 2 * w * q 0)) / (w ^ 4 * u * Real.sqrt u) := by
  intro w u
  have hw' : w ≠ 0 := hw
  have hcd : ContDiffAt ℝ 2 (typeIIYGraph lam c) q := by
    rw [typeIIYGraph_def]
    have hP0 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff (n := 2)
    have hP1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff (n := 2)
    exact (Real.contDiffAt_sqrt hu.ne').comp q (((contDiffAt_const.mul hP0.contDiffAt).div
      ((contDiffAt_const.mul hP1.contDiffAt).add contDiffAt_const) hw).sub (hP0.pow 2).contDiffAt)
  rw [laplacian_eq_coord_derivs hcd,
    show (fun t ↦ typeIIYGraph lam c (toLp 2 ![t, q 1])) =
      fun t ↦ Real.sqrt (-2 * t / w - t ^ 2) by funext t; simp [w],
    show (fun t ↦ typeIIYGraph lam c (toLp 2 ![q 0, t])) =
      fun t ↦ Real.sqrt (-2 * q 0 / (lam * t + c) - q 0 ^ 2) by funext t; simp]
  have hx1 : ∀ x, 0 < -2 * x / w - x ^ 2 →
      HasDerivAt (fun t ↦ Real.sqrt (-2 * t / w - t ^ 2))
        ((-1 / w - x) / Real.sqrt (-2 * x / w - x ^ 2)) x := fun x hx ↦
    ((show HasDerivAt (fun t : ℝ ↦ -2 * t / w - t ^ 2) (-2 / w - 2 * x) x by
      simpa using (((hasDerivAt_id x).const_mul (-2)).div_const w).fun_sub
        ((hasDerivAt_id x).fun_pow 2)).sqrt hx.ne').congr_deriv (by ring)
  have hz1 : ∀ z, lam * z + c ≠ 0 → 0 < -2 * q 0 / (lam * z + c) - q 0 ^ 2 →
      HasDerivAt (fun t ↦ Real.sqrt (-2 * q 0 / (lam * t + c) - q 0 ^ 2))
        (lam * q 0 / ((lam * z + c) ^ 2 * Real.sqrt (-2 * q 0 / (lam * z + c) - q 0 ^ 2))) z :=
    fun z hzw hzu ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * t + c) lam z := by
        simpa using ((hasDerivAt_id z).const_mul lam).add_const c
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * q 0 / (lam * t + c) - q 0 ^ 2)
          (2 * lam * q 0 / (lam * z + c) ^ 2) z :=
        (((hasDerivAt_const z (-2 * q 0)).fun_div hlin hzw).sub_const _).congr_deriv (by ring)
      exact (hd.sqrt hzu.ne').congr_deriv (by field_simp [hzw, (Real.sqrt_pos.mpr hzu).ne'])
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hu' : u ≠ 0 := hu.ne'
  have h1 : (-1 / w - q 0) ^ 2 = 1 / w ^ 2 - u := by dsimp [u]; field_simp [hw']; ring
  have h2 : 2 * w * u + q 0 = -(q 0 * (3 + 2 * w * q 0)) := by dsimp [u]; field_simp [hw']; ring
  have hx2 : HasDerivAt (fun x ↦ (-1 / w - x) / Real.sqrt (-2 * x / w - x ^ 2))
      (-(1 / (w ^ 2 * u * Real.sqrt u))) (q 0) := by
    have hn : HasDerivAt (fun x : ℝ ↦ -1 / w - x) (-1) (q 0) := by
      simpa using (hasDerivAt_const (q 0) (-1 / w)).fun_sub (hasDerivAt_id (q 0))
    refine (hn.fun_div (hx1 (q 0) hu) hsu).congr_deriv ?_
    change (-1 * Real.sqrt u - (-1 / w - q 0) * ((-1 / w - q 0) / Real.sqrt u)) /
      Real.sqrt u ^ 2 = -(1 / (w ^ 2 * u * Real.sqrt u))
    rw [show -1 * Real.sqrt u - (-1 / w - q 0) * ((-1 / w - q 0) / Real.sqrt u) =
        -(Real.sqrt u ^ 2 + (-1 / w - q 0) ^ 2) / Real.sqrt u by field_simp [hsu]; ring,
      hsq, h1]; ring
  have hz2 : HasDerivAt (fun z ↦ lam * q 0 /
        ((lam * z + c) ^ 2 * Real.sqrt (-2 * q 0 / (lam * z + c) - q 0 ^ 2)))
      (lam ^ 2 * q 0 ^ 2 * (3 + 2 * w * q 0) / (w ^ 4 * u * Real.sqrt u)) (q 1) := by
    have hsq_w : HasDerivAt (fun t : ℝ ↦ (lam * t + c) ^ 2) (2 * w * lam) (q 1) := by
      simpa [w] using (show HasDerivAt (fun t : ℝ ↦ lam * t + c) lam (q 1) by
        simpa using ((hasDerivAt_id (q 1)).const_mul lam).add_const c).fun_pow 2
    refine ((hasDerivAt_const (q 1) (lam * q 0)).fun_div (hsq_w.fun_mul (hz1 (q 1) hw hu))
      (mul_ne_zero (pow_ne_zero 2 hw) hsu)).congr_deriv ?_
    change (0 * (w ^ 2 * Real.sqrt u) -
        lam * q 0 * (2 * w * lam * Real.sqrt u + w ^ 2 * (lam * q 0 / (w ^ 2 * Real.sqrt u)))) /
        (w ^ 2 * Real.sqrt u) ^ 2 =
      lam ^ 2 * q 0 ^ 2 * (3 + 2 * w * q 0) / (w ^ 4 * u * Real.sqrt u)
    rw [show 0 * (w ^ 2 * Real.sqrt u) -
        lam * q 0 * (2 * w * lam * Real.sqrt u + w ^ 2 * (lam * q 0 / (w ^ 2 * Real.sqrt u))) =
        -(lam ^ 2 * q 0 * (2 * w * Real.sqrt u ^ 2 + q 0)) / Real.sqrt u by
      field_simp [hw', hsu]; ring, mul_pow, hsq, h2]; ring
  have hcw : Continuous fun z : ℝ ↦ lam * z + c := by fun_prop
  have hcz : ContinuousAt (fun z : ℝ ↦ -2 * q 0 / (lam * z + c) - q 0 ^ 2) (q 1) :=
    (continuousAt_const.div hcw.continuousAt hw).sub continuousAt_const
  rw [(hx2.congr_of_eventuallyEq (((by fun_prop : Continuous fun x : ℝ ↦ -2 * x / w - x ^ 2)
        |>.continuousAt.eventually (isOpen_Ioi.mem_nhds hu)).mono
        fun x hx ↦ (hx1 x hx).deriv)).deriv,
    (hz2.congr_of_eventuallyEq (((hcw.continuousAt.eventually_ne hw).and
      (hcz.eventually (isOpen_Ioi.mem_nhds hu))).mono
      fun z ⟨hzw, hzu⟩ ↦ (hz1 z hzw hzu).deriv)).deriv]
  field_simp [hw', hu', hsu]

/-- **Remark following Theorem `\ref{t6}`.** For every `λ > 0` and `c : ℝ`, the sideways graph
`y(x, z) = typeIIYGraph lam c (x, z)` is not harmonic on `typeIISurface lam c hlam`. -/
theorem not_harmonicAt_typeIIYGraph (lam c : ℝ) (hlam : 0 < lam) :
    ∃ q : ℝ², toLp 2 ![q 0, typeIIYGraph lam c q, q 1] ∈ typeIISurface lam c hlam ∧
      Δ (typeIIYGraph lam c) q ≠ 0 ∧ ¬ HarmonicAt (typeIIYGraph lam c) q := by
  let w : ℝ := lam + 1
  have hw_pos : 0 < w := by dsimp [w]; linarith
  let q : ℝ² := toLp 2 ![-(1 / w), (w - c) / lam]
  have hlin : lam * q 1 + c = w := by
    change lam * ((w - c) / lam) + c = w; field_simp [hlam.ne']; ring
  have hz : -(c / lam) < q 1 := by
    change -(c / lam) < (w - c) / lam
    linarith [div_pos hw_pos hlam, show (w - c) / lam = w / lam + -(c / lam) by ring]
  have hu : -2 * q 0 / (lam * q 1 + c) - q 0 ^ 2 = 1 / w ^ 2 := by
    rw [hlin]; change -2 * -(1 / w) / w - (-(1 / w)) ^ 2 = 1 / w ^ 2; field_simp [hw_pos.ne']; ring
  have hu_pos : 0 < -2 * q 0 / (lam * q 1 + c) - q 0 ^ 2 := by rw [hu]; positivity
  have hnum_neg : -(w ^ 2) + lam ^ 2 * q 0 ^ 2 * (3 + 2 * w * q 0) < 0 := by
    rw [show -(w ^ 2) + lam ^ 2 * q 0 ^ 2 * (3 + 2 * w * q 0) = (lam ^ 2 - w ^ 4) / w ^ 2 by
      change -(w ^ 2) + lam ^ 2 * (-(1 / w)) ^ 2 * (3 + 2 * w * -(1 / w)) = _
      field_simp [hw_pos.ne']; ring]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hw_pos)
    have : lam < w ^ 2 := by dsimp [w]; nlinarith
    nlinarith
  have hlap_ne : Δ (typeIIYGraph lam c) q ≠ 0 := by
    rw [laplacian_typeIIYGraph (by rw [hlin]; exact hw_pos.ne') hu_pos, hlin]
    refine div_ne_zero hnum_neg.ne ?_
    have hu' : 0 < -2 * q 0 / w - q 0 ^ 2 := by rwa [← hlin]
    exact (mul_pos (mul_pos (pow_pos hw_pos 4) hu') (Real.sqrt_pos.mpr hu')).ne'
  exact ⟨q, typeIIYGraph_mem_typeIISurface hlam hz hu_pos.le, hlap_ne,
    fun hh ↦ hlap_ne hh.2.self_of_nhds⟩


end

end Papers.arxiv_2605_11646

end
