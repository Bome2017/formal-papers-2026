module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aarif A, Soumya Chakrabarti,
   "Conformal Symmetry and Non-Singular Scalar field Collapse", arXiv:2605.28246 (v1),
   https://arxiv.org/abs/2605.28246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28246.SchwarzschildMatching
public import Papers.arxiv_2605_28246.SelfSimilar

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Exterior Vaidya Matching, Extrinsic Curvature Repairs, and Self-Similar Mass Monotonicity

Formalizes Section 3 (Vaidya matching) of Aarif & Chakrabarti (`arXiv:2605.28246v1`):
1. Outgoing Vaidya exterior metric `vaidyaEFMetric`, `(1, 3)` signature, Misner--Sharp mass `M(v)`,
   and exact exterior Levi--Civita connection `∇_{∂_θ} ∂_θ = R ∂_v - R (1 - 2 M(v)/R) ∂_R`.
2. Boundary areal radius `boundaryRadius`, first fundamental form matching `FirstFundamentalMatch`,
   induced metric equivalence, and quadratic solution for `v̇` (`vdot_quadratic_iff`).
3. Counterexamples and sharp geometric repairs for `Γ^r_{θθ}`, `K⁻_{θθ}`, and `K⁺_{θθ}`.
4. Exact equivalence `K⁻_{θθ} = K⁺_{θθ}` + `FirstFundamentalMatch` ↔ `M = m(t, r_b)` and
   disproof of `K⁻_{θθ} = K⁺_{θθ} ⇒ p|_Σ = q|_Σ` (`Ktheta_match_does_not_imply_p_eq_q`).
5. Self-similar Misner--Sharp mass `selfSimilarMass`, counterexample (`D = 100, k = 0.01`,
   negative and increasing mass), sharp repair (`D > 0 ∧ -3 D ≤ k < 0`), and joint witness.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

section LocalHelpers

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "T4" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption

private lemma contMDiff_openPt_coord (U : Opens SphericalDom) (i : Fin 4) :
    ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ openPt y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (contMDiff_openPt U)

private lemma eq_of_pairing_openCoordField {U : Opens SphericalDom}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) {x : U} {u v : T4 x}
    (h : ∀ i : Fin 4, g x u (openCoordField U i x) = g x v (openCoordField U i x)) : u = v := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 (u - v) fun w ↦ ?_)
  rw [← (openCoordBasis U x).sum_equivFun w, ContinuousLinearMap.toBilinForm_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [map_smul, smul_eq_mul, map_sub, _root_.sub_apply, openCoordBasis_apply, h i,
      sub_self, mul_zero]

private lemma mvfderiv_westCoastEF_22_openCoordField (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
    (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
    (x : U) (i : Fin 4) :
    mvfderiv I4 (fun y : U ↦
        westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U 2 y))
        x (openCoordField U i x) = match i with | 1 => -2 * openPt x 1 | _ => 0 := by
  have hfun : (fun y : U ↦
      westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U 2 y)) =
      fun y : U ↦ -(openPt y 1 ^ 2) :=
    funext fun y ↦ westCoastEFMetric_openCoordField U f hf y 2 2
  have hd : HasFDerivAt (fun z : E4 ↦ -(z 1 ^ 2))
      (-((2 • openPt x 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) (openPt x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.pow 2).neg
  rw [hfun, mvfderiv_ambient_openCoordField hd.differentiableAt i, hd.fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj]

private lemma mvfderiv_westCoastEF_2i_openCoordField (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
    (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
    (x : U) (k : Fin 4) :
    mvfderiv I4 (fun y : U ↦
        westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U k y))
        x (openCoordField U 2 x) = 0 := by
  have hzero (c : ℝ) (hc : (fun y : U ↦
      westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U k y)) = fun _ : U ↦ c) :
      mvfderiv I4 (fun y : U ↦
        westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U k y))
        x (openCoordField U 2 x) = 0 := by rw [hc, mvfderiv_const]; rfl
  fin_cases k
  · exact hzero 0 (funext fun y ↦ westCoastEFMetric_openCoordField U f hf y 2 0)
  · exact hzero 0 (funext fun y ↦ westCoastEFMetric_openCoordField U f hf y 2 1)
  · simpa using mvfderiv_westCoastEF_22_openCoordField U f hf x 2
  · exact hzero 0 (funext fun y ↦ westCoastEFMetric_openCoordField U f hf y 2 3)

private lemma westCoastEFMetric_linear_combo (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
    (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
    (x : U) (a0 a1 b0 b1 : ℝ) :
    westCoastEFMetric U f hf x
        (a0 • openCoordField U 0 x + a1 • openCoordField U 1 x)
        (b0 • openCoordField U 0 x + b1 • openCoordField U 1 x) =
      f (openPt x 0) (openPt x 1) * (a0 * b0) + (a0 * b1 + a1 * b0) := by
  simp only [map_add, map_smul, _root_.add_apply, smul_apply,
    smul_eq_mul, westCoastEFMetric_openCoordField U f hf x]
  ring

private lemma radialTime_selfSimilar_derivs {U : Opens SphericalDom} {A : ℝ → ℝ → ℝ}
    {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0) (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1)) (x : U) :
    A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1) ∧
    deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) = 2 * k * openPt x 1 ^ 2 / openPt x 0 ^ 3 ∧
    deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) = -(2 * k * openPt x 1 / openPt x 0 ^ 2) ∧
    deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0) =
      -(6 * k * openPt x 1 ^ 2 / openPt x 0 ^ 4) ∧
    deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0) =
      4 * k * openPt x 1 / openPt x 0 ^ 3 ∧
    deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1) =
      -(2 * k / openPt x 0 ^ 2) := by
  let φ := fun p' : ℝ × ℝ ↦ mkSphericalPt p'.1 p'.2 (openPt x 2) (openPt x 3)
  have hφ : Continuous φ := by
    simp_rw [φ, mkSphericalPt_def]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi (fin4_elim continuous_fst continuous_snd continuous_const continuous_const))
  obtain ⟨Nt, Nr, hNt, hNr, hx0, hx1, hsub⟩ := isOpen_prod_iff.mp
    ((IsOpen.isOpenMap_subtype_val SphericalDom.isOpen _ U.isOpen).preimage hφ)
    (openPt x 0) (openPt x 1) ⟨x.1, x.2, by simp only [φ, openPt_def, mkSphericalPt_eta]⟩
  have hbox : ∀ t ∈ Nt, ∀ r ∈ Nr, A t r = selfSimilarFactor D k t r := fun t ht' r hr' ↦ by
    obtain ⟨y0, hy0, hy⟩ := hsub (Set.mk_mem_prod ht' hr')
    have hc (m : Fin 4) : (φ (t, r)) m = openPt (⟨y0, hy0⟩ : U) m := by
      rw [openPt_def]; exact congrArg (fun z : E4 ↦ z m) hy.symm
    rw [show t = openPt (⟨y0, hy0⟩ : U) 0 by simpa [φ, mkSphericalPt_zero] using hc 0,
      show r = openPt (⟨y0, hy0⟩ : U) 1 by simpa [φ, mkSphericalPt_one] using hc 1]
    exact hAgree ⟨y0, hy0⟩
  have ht0 := ht x
  have ht1 : ∀ s ≠ 0, deriv (fun u ↦ selfSimilarFactor D k u (openPt x 1)) s =
      2 * k * openPt x 1 ^ 2 / s ^ 3 := fun s hs ↦ by
    simp_rw [selfSimilarFactor_def]
    exact (((hasDerivAt_const s D).sub ((hasDerivAt_const s (k * openPt x 1 ^ 2)).div
      (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs))).congr_deriv (by field_simp [hs]; ring)).deriv
  have hr1 : ∀ t' u, deriv (fun v ↦ selfSimilarFactor D k t' v) u =
      -(2 * k * u / t' ^ 2) := fun t' u ↦ by
    simp_rw [selfSimilarFactor_def]
    exact (((hasDerivAt_const u D).sub (((hasDerivAt_pow 2 u).const_mul k).div_const
      (t' ^ 2))).congr_deriv (by ring)).deriv
  refine ⟨hAgree x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNt.mem_nhds hx0)
      fun s hs ↦ hbox s hs _ hx1)]; exact ht1 _ ht0
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNr.mem_nhds hx1)
      fun u hu ↦ hbox _ hx0 u hu)]; exact hr1 _ _
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNt.mem_nhds hx0)
      fun t' ht' ↦ Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNt.mem_nhds ht')
        fun s hs ↦ hbox s hs _ hx1)),
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ne.mem_nhds ht0) ht1)]
    exact (((hasDerivAt_const (openPt x 0) (2 * k * openPt x 1 ^ 2)).div
      (hasDerivAt_pow 3 (openPt x 0)) (pow_ne_zero 3 ht0)).congr_deriv
      (by field_simp [ht0]; ring)).deriv
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNt.mem_nhds hx0)
      fun t' ht' ↦ Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNr.mem_nhds hx1)
        fun s hs ↦ hbox t' ht' s hs)),
      show (fun t' ↦ deriv (fun s ↦ selfSimilarFactor D k t' s) (openPt x 1)) =
        fun t' ↦ -(2 * k * openPt x 1) / t' ^ 2 from funext fun s ↦ by rw [hr1 s _]; ring]
    exact (((hasDerivAt_const (openPt x 0) (-(2 * k * openPt x 1))).div
      (hasDerivAt_pow 2 (openPt x 0)) (pow_ne_zero 2 ht0)).congr_deriv
      (by field_simp [ht0]; ring)).deriv
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNr.mem_nhds hx1)
      fun r' hr' ↦ Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hNr.mem_nhds hr')
        fun s hs ↦ hbox _ hx0 s hs)),
      show (fun u ↦ deriv (fun s ↦ selfSimilarFactor D k (openPt x 0) s) u) =
        fun u ↦ -(2 * k / openPt x 0 ^ 2) * u from funext fun u ↦ by rw [hr1 _ u]; ring]
    simp

end LocalHelpers

/-! ### 1. Exterior Vaidya Metric, Misner--Sharp Mass, and Levi--Civita Connection -/

section VaidyaMetric

lemma contMDiff_vaidyaLapse (U : Opens SphericalDom) (M : ℝ → ℝ) (hM : ContDiff ℝ ∞ M) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : U ↦ 1 - 2 * M (openPt y 0) / openPt y 1) :=
  (contMDiff_const (c := (1 : ℝ))).sub (((contMDiff_const (c := (2 : ℝ))).mul
    ((hM.contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ M).comp (contMDiff_openPt_coord U 0))).div₀
    (contMDiff_openPt_coord U 1) fun y ↦ (openPt_r_pos y).ne')

/-- Outgoing Vaidya exterior metric `ds²_+ = (1 - 2 M(v)/R) dv² + 2 dv dR - R² dΩ²`
(`main.tex:417`). -/
def vaidyaEFMetric (U : Opens SphericalDom) (M : ℝ → ℝ) (hM : ContDiff ℝ ∞ M) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  westCoastEFMetric U (fun v r ↦ 1 - 2 * M v / r) (contMDiff_vaidyaLapse U M hM)

lemma vaidyaEFMetric_def (U : Opens SphericalDom) (M : ℝ → ℝ) (hM : ContDiff ℝ ∞ M) :
    vaidyaEFMetric U M hM =
      westCoastEFMetric U (fun v r ↦ 1 - 2 * M v / r) (contMDiff_vaidyaLapse U M hM) := by
  unfold vaidyaEFMetric; rfl

@[simp] lemma vaidyaEFMetric_apply (U : Opens SphericalDom) (M : ℝ → ℝ) (hM : ContDiff ℝ ∞ M)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    vaidyaEFMetric U M hM x u v =
      (1 - 2 * M (openPt x 0) / openPt x 1) * (toOpenVec x u 0 * toOpenVec x v 0) +
        (toOpenVec x u 0 * toOpenVec x v 1 + toOpenVec x u 1 * toOpenVec x v 0) -
        openPt x 1 ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
        (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 * toOpenVec x v 3) := by
  rw [vaidyaEFMetric_def, westCoastEFMetric_apply]

/-- The outgoing Vaidya metric `vaidyaEFMetric U M hM` has west-coast signature `(1, 3)`. -/
@[simp] theorem signature_vaidyaEFMetric (U : Opens SphericalDom) (M : ℝ → ℝ)
    (hM : ContDiff ℝ ∞ M) (x : U) :
    (vaidyaEFMetric U M hM).signature x = (1, 3) := by
  rw [vaidyaEFMetric_def, signature_westCoastEFMetric]

/-- Misner--Sharp mass of `vaidyaEFMetric U M hM` equals `M(v)` (`main.tex:488`). -/
theorem misnerSharpMass_vaidyaEFMetric (U : Opens SphericalDom) (M : ℝ → ℝ)
    (hM : ContDiff ℝ ∞ M) (x : U) :
    misnerSharpMass (vaidyaEFMetric U M hM) (fun y : U ↦ openPt y 1) x = M (openPt x 0) := by
  have hr := (openPt_r_pos x).ne'
  rw [vaidyaEFMetric_def, misnerSharpMass_westCoastEFMetric_r]; field_simp [hr]; ring

end VaidyaMetric

/-- Exact Levi--Civita covariant derivative `∇_{∂_θ} ∂_θ` for `westCoastEFMetric U f hf`:
`∇_{∂_θ} ∂_θ = R ∂_v - R f(v, R) ∂_R`. -/
theorem leviCivitaConnection_westCoastEFMetric_theta (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : U ↦ f (openPt y 0) (openPt y 1))) (x : U) :
    (westCoastEFMetric U f hf).leviCivitaConnection
        (openCoordField U 2) x (openCoordField U 2 x) =
      openPt x 1 • openCoordField U 0 x -
        (openPt x 1 * f (openPt x 0) (openPt x 1)) • openCoordField U 1 x := by
  refine eq_of_pairing_openCoordField (westCoastEFMetric U f hf) fun k ↦ ?_
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  have hkosz := (westCoastEFMetric U f hf).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_openCoordField U 2 x) (mdifferentiableAt_openCoordField U 2 x)
    (mdifferentiableAt_openCoordField U k x)
  rw [(westCoastEFMetric U f hf).koszul_apply] at hkosz
  simp only [mlieBracket_openCoordField, map_zero, _root_.zero_apply, add_zero, sub_zero] at hkosz
  have h2k := mvfderiv_westCoastEF_2i_openCoordField U f hf x k
  have hk2 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y : U ↦ westCoastEFMetric U f hf y (openCoordField U k y) (openCoordField U 2 y))
      x (openCoordField U 2 x) = 0 := by
    have hsym : (fun y : U ↦
        westCoastEFMetric U f hf y (openCoordField U k y) (openCoordField U 2 y)) =
        fun y : U ↦ westCoastEFMetric U f hf y (openCoordField U 2 y) (openCoordField U k y) :=
      funext fun y ↦ ((westCoastEFMetric U f hf).symm y).eq _ _
    rw [hsym]; exact mvfderiv_westCoastEF_2i_openCoordField U f hf x k
  rw [hkosz, h2k, hk2, mvfderiv_westCoastEF_22_openCoordField U f hf x k]
  simp only [map_sub, _root_.sub_apply, map_smul, smul_apply, smul_eq_mul,
    westCoastEFMetric_openCoordField U f hf x]
  fin_cases k <;> simp

/-- Exact Levi--Civita covariant derivative `∇_{∂_θ} ∂_θ` for `vaidyaEFMetric U M hM`:
`∇_{∂_θ} ∂_θ = R ∂_v - R (1 - 2 M(v)/R) ∂_R` (`Γ^v_{θθ} = R`, `Γ^R_{θθ} = -R(1 - 2M(v)/R)`). -/
theorem leviCivitaConnection_vaidyaEFMetric_theta (U : Opens SphericalDom) (M : ℝ → ℝ)
    (hM : ContDiff ℝ ∞ M) (x : U) :
    (vaidyaEFMetric U M hM).leviCivitaConnection
        (openCoordField U 2) x (openCoordField U 2 x) =
      openPt x 1 • openCoordField U 0 x -
        (openPt x 1 * (1 - 2 * M (openPt x 0) / openPt x 1)) • openCoordField U 1 x := by
  rw [vaidyaEFMetric_def, leviCivitaConnection_westCoastEFMetric_theta]

/-! ### 2. Boundary Radius, First Fundamental Form Matching, and Quadratic `v̇` -/

/-- Areal radius of the comoving boundary `r = r_b`: `R_Σ(t) = r_b / A(t, r_b)`
(`Rboundary`, `main.tex:422`). -/
def boundaryRadius (A : ℝ → ℝ → ℝ) (r_b t : ℝ) : ℝ := r_b / A t r_b

lemma boundaryRadius_def (A : ℝ → ℝ → ℝ) (r_b t : ℝ) :
    boundaryRadius A r_b t = r_b / A t r_b := by
  unfold boundaryRadius; rfl

@[simp] lemma boundaryRadius_apply (A : ℝ → ℝ → ℝ) (r_b t : ℝ) :
    boundaryRadius A r_b t = r_b / A t r_b :=
  boundaryRadius_def A r_b t

/-- Derivative of the boundary areal radius:
`Ṙ_Σ(t) = - (r_b * Ȧ(t, r_b)) / A(t, r_b)²` (`main.tex:444`). -/
theorem hasDerivAt_boundaryRadius (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {r_b t : ℝ} (ha : A t r_b ≠ 0) :
    HasDerivAt (boundaryRadius A r_b)
      (-(r_b * deriv (fun s ↦ A s r_b) t) / A t r_b ^ 2) t := by
  have hAt : HasDerivAt (fun s ↦ A s r_b) (deriv (fun s ↦ A s r_b) t) t :=
    ((hA.comp (contDiff_id.prodMk (contDiff_const (c := r_b)))).differentiable
      (by simp) t).hasDerivAt
  refine (((hasDerivAt_const t r_b).fun_div hAt ha).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (boundaryRadius_def A r_b s).symm)

/-- First fundamental form temporal matching condition on `Σ` (`ffmatch`, `main.tex:440`):
`A(t, r_b)⁻¹ ^ 2 = (1 - 2 M(v(t)) / R_Σ(t)) v̇(t)² + 2 v̇(t) Ṙ_Σ(t)`. -/
def FirstFundamentalMatch (A : ℝ → ℝ → ℝ) (M : ℝ → ℝ) (r_b : ℝ) (v : ℝ → ℝ) (t : ℝ) : Prop :=
  (A t r_b)⁻¹ ^ 2 =
    (1 - 2 * M (v t) / boundaryRadius A r_b t) * deriv v t ^ 2 +
      2 * deriv v t * deriv (boundaryRadius A r_b) t

lemma firstFundamentalMatch_def (A : ℝ → ℝ → ℝ) (M : ℝ → ℝ) (r_b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    FirstFundamentalMatch A M r_b v t ↔
      (A t r_b)⁻¹ ^ 2 =
        (1 - 2 * M (v t) / boundaryRadius A r_b t) * deriv v t ^ 2 +
          2 * deriv v t * deriv (boundaryRadius A r_b) t := by
  unfold FirstFundamentalMatch; rfl

/-- Equivalence between matching the pulled-back interior metric on `Σ`
(`A(t, r_b)⁻² dt² - (r_b / A(t, r_b))² dΩ²`) and the pulled-back exterior Vaidya metric
(`[(1 - 2 M(v)/R) v̇² + 2 v̇ Ṙ] dt² - R² dΩ²`) for positive radii `R > 0`, `r_b / A > 0`, and
`R = boundaryRadius A r_b t ∧ FirstFundamentalMatch A M r_b v t` (`main.tex:422, 428, 434, 440`). -/
theorem firstFundamentalMatch_iff_induced (A : ℝ → ℝ → ℝ) (M : ℝ → ℝ) (r_b : ℝ)
    (v : ℝ → ℝ) (t R : ℝ) (hR_pos : 0 < R) (hRb_pos : 0 < r_b / A t r_b) :
    ((A t r_b)⁻¹ ^ 2 =
        (1 - 2 * M (v t) / R) * deriv v t ^ 2 + 2 * deriv v t * deriv (boundaryRadius A r_b) t ∧
        (r_b / A t r_b) ^ 2 = R ^ 2) ↔
      (R = boundaryRadius A r_b t ∧ FirstFundamentalMatch A M r_b v t) := by
  rw [boundaryRadius_def, firstFundamentalMatch_def, boundaryRadius_def]
  constructor
  · rintro ⟨ht, hsph⟩
    have hEq : R = r_b / A t r_b := ((sq_eq_sq₀ hRb_pos.le hR_pos.le).mp hsph).symm
    exact ⟨hEq, hEq ▸ ht⟩
  · rintro ⟨rfl, ht⟩; exact ⟨ht, rfl⟩

/-- Quadratic equation and explicit root formula for `v̇` (`main.tex:490, 495`):
substituting `Ṙ_Σ = -(r_b * Ȧ) / A²` into `FirstFundamentalMatch` gives
`(A t r_b)⁻¹ ^ 2 = f * vd^2 - 2 * vd * (r_b * ad / a^2)`, which (when `f ≠ 0` and
`0 ≤ (r_b * ad / a^2)^2 + f / a^2`) holds iff
`vd = (r_b * ad / a^2 + √Δ) / f ∨ vd = (r_b * ad / a^2 - √Δ) / f`. -/
theorem vdot_quadratic_iff (a ad r_b M R_sig vd : ℝ) (ha : a ≠ 0)
    (hf : 1 - 2 * M / R_sig ≠ 0)
    (hdisc : 0 ≤ (r_b * ad / a ^ 2) ^ 2 + (1 - 2 * M / R_sig) / a ^ 2) :
    let f := 1 - 2 * M / R_sig
    let b := r_b * ad / a ^ 2
    let disc := b ^ 2 + f / a ^ 2
    (a⁻¹ ^ 2 = f * vd ^ 2 + 2 * vd * (-(r_b * ad) / a ^ 2)) ↔
      (vd = (b + Real.sqrt disc) / f ∨ vd = (b - Real.sqrt disc) / f) := by
  intro f b disc
  have hquad : a⁻¹ ^ 2 = f * vd ^ 2 + 2 * vd * (-(r_b * ad) / a ^ 2) ↔
      f * (vd * vd) + (-2 * b) * vd + (-a⁻¹ ^ 2) = 0 := by
    dsimp only [f, b]; constructor <;> intro h <;> linear_combination -h
  have hdisc_eq : discrim f (-2 * b) (-a⁻¹ ^ 2) = (2 * Real.sqrt disc) * (2 * Real.sqrt disc) := by
    rw [discrim]
    calc (-2 * b) ^ 2 - 4 * f * (-a⁻¹ ^ 2)
        = 4 * (b ^ 2 + f / a ^ 2) := by field_simp [ha]; ring
      _ = 4 * (Real.sqrt disc * Real.sqrt disc) := by rw [Real.mul_self_sqrt hdisc]
      _ = (2 * Real.sqrt disc) * (2 * Real.sqrt disc) := by ring
  rw [hquad, quadratic_eq_zero_iff hf hdisc_eq vd]
  rw [show (-(-2 * b) + 2 * Real.sqrt disc) / (2 * f) = (b + Real.sqrt disc) / f by
      field_simp [hf],
    show (-(-2 * b) - 2 * Real.sqrt disc) / (2 * f) = (b - Real.sqrt disc) / f by
      field_simp [hf]]

/-! ### 3. Disproofs and Sharp Repairs of `Γ^r_{θθ}`, `K⁻_{θθ}`, and `K⁺_{θθ}` -/

section ExtrinsicCurvature

/-- Exact radial Christoffel component `(∇_{∂_θ} ∂_θ)^r = -r + r² A' / A` for
`radialTimeMetric U A hA hAne` (`main.tex:456` repair). -/
theorem interior_gamma_r_theta_theta (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let a := A (openPt x 0) (openPt x 1)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let r := openPt x 1
    toOpenVec x ((radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U 2) x (openCoordField U 2 x)) 1 =
      -r + r ^ 2 * ap / a := by
  rw [leviCivitaConnection_radialTimeMetric_openCoordField]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toOpenVec_openCoordField, coordVec_apply, Fin.isValue]
  norm_num

/-- **Counterexample (`main.tex:456`)**: for `A ≡ 2` (so `A' = 0`) at `r = 1`, the true
interior Christoffel symbol `Γ^r_{θθ}` equals `-1`, whereas the paper's formula
`-r A⁻² + r² A' / A³` evaluates to `-1/4 ≠ -1` (missing `A²` from `g^{rr} = -A²`). -/
theorem paper_gamma_r_theta_theta_false :
    let U : Opens SphericalDom := ⊤
    let A : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_const
    let hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 := fun _ ↦ two_ne_zero
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩), trivial⟩
    let r := openPt x₀ 1
    let a := A (openPt x₀ 0) (openPt x₀ 1)
    let ap := deriv (fun s ↦ A (openPt x₀ 0) s) (openPt x₀ 1)
    toOpenVec x₀ ((radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U 2) x₀ (openCoordField U 2 x₀)) 1 = -1 ∧
      -r * a⁻¹ ^ 2 + r ^ 2 * ap / a ^ 3 = -1 / 4 ∧
      toOpenVec x₀ ((radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U 2) x₀ (openCoordField U 2 x₀)) 1 ≠
        -r * a⁻¹ ^ 2 + r ^ 2 * ap / a ^ 3 := by
  intro U A hA hAne x₀ r a ap
  have hx1 : r = 1 := by simp [r, x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_one]
  have ha2 : a = 2 := rfl
  have hap0 : ap = 0 := deriv_const _ _
  have htrue : toOpenVec x₀ ((radialTimeMetric U A hA hAne).leviCivitaConnection
      (openCoordField U 2) x₀ (openCoordField U 2 x₀)) 1 = -1 := by
    rw [interior_gamma_r_theta_theta]
    change -r + r ^ 2 * ap / a = -1
    rw [hx1, ha2, hap0]; norm_num
  refine ⟨htrue, ?_, ?_⟩ <;> [skip; rw [htrue]] <;> rw [hx1, ha2, hap0] <;> norm_num

/-- Outward unit spacelike normal `n⁻ = A ∂_r` to `r = r_b` in `radialTimeMetric` (`A > 0`). -/
def interiorOutwardNormal (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  A (openPt x 0) (openPt x 1) • openCoordField U 1 x

lemma interiorOutwardNormal_def (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) :
    interiorOutwardNormal U A x = A (openPt x 0) (openPt x 1) • openCoordField U 1 x := by
  unfold interiorOutwardNormal; rfl

/-- Normalization and orthogonality of `interiorOutwardNormal` to `∂_t, ∂_θ, ∂_φ`
(`main.tex:444`). -/
theorem interiorOutwardNormal_orthonormal (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let g := radialTimeMetric U A hA hAne
    let n := interiorOutwardNormal U A x
    g x n n = -1 ∧
      g x n (openCoordField U 0 x) = 0 ∧
      g x n (openCoordField U 2 x) = 0 ∧
      g x n (openCoordField U 3 x) = 0 := by
  intro g n
  have ha := hAne x
  dsimp only [g, n]
  simp only [interiorOutwardNormal_def, map_smul, smul_apply, smul_eq_mul,
    radialTimeMetric_openCoordField, Fin.isValue, mul_zero]
  exact ⟨by field_simp [ha], trivial, trivial, trivial⟩

/-- Exact interior extrinsic curvature `K⁻_{θθ} = g_-(n⁻, ∇_{∂_θ} ∂_θ) = r / A - r² A' / A²`
(`main.tex:460, 465` repair). -/
theorem interior_K_theta_theta (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let g := radialTimeMetric U A hA hAne
    let a := A (openPt x 0) (openPt x 1)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let r := openPt x 1
    g x (interiorOutwardNormal U A x)
        (g.leviCivitaConnection (openCoordField U 2) x (openCoordField U 2 x)) =
      r / a - r ^ 2 * ap / a ^ 2 := by
  intro g a ap r
  have ha : a ≠ 0 := hAne x
  dsimp only [g]
  rw [interiorOutwardNormal_def, leviCivitaConnection_radialTimeMetric_openCoordField]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul,
    radialTimeMetric_openCoordField, Fin.isValue, mul_zero]
  dsimp only [a, ap, r] at ha ⊢
  field_simp [ha]; ring

/-- **Counterexample (`main.tex:460, 465`)**: for `A ≡ 2` at `r = 1`, the true
extrinsic curvature component `K⁻_{θθ}` equals `1/2`, whereas the paper's formula
`r / A³ - r² A' / A⁴` evaluates to `1/8 ≠ 1/2` (off by `A⁻²`). -/
theorem paper_Kminus_false :
    let U : Opens SphericalDom := ⊤
    let A : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_const
    let hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 := fun _ ↦ two_ne_zero
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩), trivial⟩
    let g := radialTimeMetric U A hA hAne
    let r := openPt x₀ 1
    let a := A (openPt x₀ 0) (openPt x₀ 1)
    let ap := deriv (fun s ↦ A (openPt x₀ 0) s) (openPt x₀ 1)
    let Ktrue := g x₀ (interiorOutwardNormal U A x₀)
      (g.leviCivitaConnection (openCoordField U 2) x₀ (openCoordField U 2 x₀))
    Ktrue = 1 / 2 ∧
      r / a ^ 3 - r ^ 2 * ap / a ^ 4 = 1 / 8 ∧
      Ktrue ≠ r / a ^ 3 - r ^ 2 * ap / a ^ 4 := by
  intro U A hA hAne x₀ g r a ap Ktrue
  have hx1 : r = 1 := by simp [r, x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_one]
  have ha2 : a = 2 := rfl
  have hap0 : ap = 0 := deriv_const _ _
  have htrue : Ktrue = 1 / 2 := by
    dsimp only [Ktrue, g]; rw [interior_K_theta_theta]
    change r / a - r ^ 2 * ap / a ^ 2 = 1 / 2
    rw [hx1, ha2, hap0]; norm_num
  refine ⟨htrue, ?_, ?_⟩ <;> [skip; rw [htrue]] <;> rw [hx1, ha2, hap0] <;> norm_num

/-- Outward unit spacelike normal to `Σ` in `vaidyaEFMetric`:
`n⁺ = A • (-v̇ • ∂_v + (Ṙ_Σ + f v̇) • ∂_R)` (`main.tex:471` normalized). -/
def exteriorOutwardNormal (U : Opens SphericalDom) (M : ℝ → ℝ) (a vd rd : ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  let f := 1 - 2 * M (openPt x 0) / openPt x 1
  a • (-vd • openCoordField U 0 x + (rd + f * vd) • openCoordField U 1 x)

lemma exteriorOutwardNormal_def (U : Opens SphericalDom) (M : ℝ → ℝ) (a vd rd : ℝ) (x : U) :
    exteriorOutwardNormal U M a vd rd x =
      a • (-vd • openCoordField U 0 x +
        (rd + (1 - 2 * M (openPt x 0) / openPt x 1) * vd) • openCoordField U 1 x) := by
  unfold exteriorOutwardNormal; rfl

/-- Orthonormality (`g_+(n⁺, e_t) = 0`, `g_+(n⁺, ∂_θ) = 0`, `g_+(n⁺, ∂_φ) = 0`, and
`g_+(n⁺, n⁺) = -1` under `a⁻¹ ^ 2 = f * vd^2 + 2 * vd * rd`) and exact exterior extrinsic
curvature `K⁺_{θθ} = g_+(n⁺, ∇^+_{∂_θ} ∂_θ) =
  a * R * (rd + f * vd)` (`main.tex:471, 475` repair). -/
theorem exterior_K_theta_theta (U : Opens SphericalDom) (M : ℝ → ℝ) (hM : ContDiff ℝ ∞ M)
    {a vd rd : ℝ} (ha : a ≠ 0) (x : U)
    (hff : a⁻¹ ^ 2 = (1 - 2 * M (openPt x 0) / openPt x 1) * vd ^ 2 + 2 * vd * rd) :
    let g := vaidyaEFMetric U M hM
    let f := 1 - 2 * M (openPt x 0) / openPt x 1
    let n := exteriorOutwardNormal U M a vd rd x
    let et := vd • openCoordField U 0 x + rd • openCoordField U 1 x
    g x n et = 0 ∧
      g x n (openCoordField U 2 x) = 0 ∧
      g x n (openCoordField U 3 x) = 0 ∧
      g x n n = -1 ∧
      g x n (g.leviCivitaConnection (openCoordField U 2) x (openCoordField U 2 x)) =
        a * openPt x 1 * (rd + f * vd) := by
  intro g f n et
  have hn_eq : n =
      (-a * vd) • openCoordField U 0 x + (a * (rd + f * vd)) • openCoordField U 1 x := by
    dsimp only [n, f]
    rw [exteriorOutwardNormal_def, smul_add, smul_smul, smul_smul, mul_neg, neg_mul]
  have h1 : g x n et = 0 := by
    dsimp only [g, et]; rw [hn_eq, vaidyaEFMetric_def, westCoastEFMetric_linear_combo]
    dsimp only [f]; ring
  have h2 : g x n (openCoordField U 2 x) = 0 := by
    dsimp only [g]; rw [hn_eq, vaidyaEFMetric_def]
    simp only [map_add, map_smul, _root_.add_apply, smul_apply,
      smul_eq_mul, westCoastEFMetric_openCoordField _ _ _ x, mul_zero, add_zero]
  have h3 : g x n (openCoordField U 3 x) = 0 := by
    dsimp only [g]; rw [hn_eq, vaidyaEFMetric_def]
    simp only [map_add, map_smul, _root_.add_apply, smul_apply,
      smul_eq_mul, westCoastEFMetric_openCoordField _ _ _ x, mul_zero, add_zero]
  have hnorm : g x n n = -1 := by
    have hff' : a ^ 2 * ((1 - 2 * M (openPt x 0) / openPt x 1) * vd ^ 2 + 2 * vd * rd) = 1 := by
      rw [← hff]; field_simp [ha]
    dsimp only [g]; rw [hn_eq, vaidyaEFMetric_def, westCoastEFMetric_linear_combo]
    dsimp only [f]; linear_combination -hff'
  have hK : g x n (g.leviCivitaConnection (openCoordField U 2) x (openCoordField U 2 x)) =
      a * openPt x 1 * (rd + f * vd) := by
    dsimp only [g]
    rw [leviCivitaConnection_vaidyaEFMetric_theta, hn_eq, vaidyaEFMetric_def, sub_eq_add_neg,
      ← neg_smul, westCoastEFMetric_linear_combo]
    dsimp only [f]; ring
  exact ⟨h1, h2, h3, hnorm, hK⟩

/-- **Counterexample (`main.tex:475`)**: for `A ≡ 2, M ≡ 0, R_Σ = 1/2, Ṙ_Σ = 0, v̇ = 1/2`
(which satisfies `FirstFundamentalMatch`: `(1/2)² = 1/4 = 1/2²`), the true normalized extrinsic
curvature `K⁺_{θθ} = 2 * (1/2) * (1/2) = 1/2` (matching `K⁻_{θθ} = 1/2`), whereas the paper's
unnormalized Eq. (`Kplus_final`, `main.tex:475`) `-R_Σ (Ṙ_Σ + f v̇)` evaluates to `-1/4 ≠ 1/2`. -/
theorem paper_Kplus_false :
    let U : Opens SphericalDom := ⊤
    let M : ℝ → ℝ := fun _ ↦ 0
    let hM : ContDiff ℝ ∞ M := contDiff_const
    let x₀ : U := ⟨mkSphericalDom 1 (1 / 2) (Real.pi / 2) 0 (by norm_num)
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩), trivial⟩
    let a : ℝ := 2
    let vd : ℝ := 1 / 2
    let rd : ℝ := 0
    let f := 1 - 2 * M (openPt x₀ 0) / openPt x₀ 1
    let g := vaidyaEFMetric U M hM
    let KplusTrue := g x₀ (exteriorOutwardNormal U M a vd rd x₀)
      (g.leviCivitaConnection (openCoordField U 2) x₀ (openCoordField U 2 x₀))
    (a⁻¹ ^ 2 = f * vd ^ 2 + 2 * vd * rd) ∧
      KplusTrue = 1 / 2 ∧
      -(openPt x₀ 1 * (rd + f * vd)) = -1 / 4 ∧
      KplusTrue ≠ -(openPt x₀ 1 * (rd + f * vd)) := by
  intro U M hM x₀ a vd rd f g KplusTrue
  have hx1 : openPt x₀ 1 = 1 / 2 := by
    simp [x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_one]
  have hf1 : f = 1 := by simp [f, M]
  have hff : a⁻¹ ^ 2 = f * vd ^ 2 + 2 * vd * rd := by rw [hf1]; norm_num [a, vd, rd]
  have hK : KplusTrue = 1 / 2 := by
    obtain ⟨_, _, _, _, hK'⟩ := exterior_K_theta_theta U M hM (a := a) (vd := vd) (rd := rd)
      two_ne_zero x₀ hff
    dsimp only [KplusTrue, g]; rw [hK']
    change a * openPt x₀ 1 * (rd + f * vd) = 1 / 2
    rw [hx1, hf1]; norm_num [a, vd, rd]
  refine ⟨hff, hK, ?_, ?_⟩ <;> [skip; rw [hK]] <;> rw [hx1, hf1] <;> norm_num [vd, rd]

end ExtrinsicCurvature

lemma selfSimilarCutoff_two_negOne_ne_zero {U : Opens SphericalDom}
    (hU : ∀ x : U, 1 / 2 < openPt x 0) (x : U) :
    selfSimilarCutoff 2 (-1) (1 / 2) (openPt x 0) (openPt x 1) ≠ 0 := by
  rw [selfSimilarCutoff_eq (by norm_num) (hU x).le, selfSimilarFactor_def]
  have hpos : 0 < 2 - (-1 : ℝ) * openPt x 1 ^ 2 / openPt x 0 ^ 2 := by
    rw [show 2 - (-1 : ℝ) * openPt x 1 ^ 2 / openPt x 0 ^ 2 =
      2 + openPt x 1 ^ 2 / openPt x 0 ^ 2 by ring]
    positivity
  exact hpos.ne'

/-! ### 4. Equivalence `K⁻_{θθ} = K⁺_{θθ}` ↔ `M = m(t, r_b)` and Disproof of `p|_Σ = q|_Σ` -/

section SecondFundamentalAndDissipative

/-- **Sharp Repaired Equivalence (`main.tex:479, 485, 488`)**:
Given `a ≠ 0`, `r_b ≠ 0`, `R_Σ = r_b / a`, `Ṙ_Σ = -(r_b * ad) / a²`, `f = 1 - 2 M / R_Σ`, and
first fundamental form matching `a⁻¹ ^ 2 = f * vd^2 + 2 * vd * Ṙ_Σ`, for
`K⁻_{θθ} = (r_b / a) * (1 - r_b * ap / a)` and `K⁺_{θθ} = a * R_Σ * (Ṙ_Σ + f * vd)`:
1. `(K⁻_{θθ})² = (K⁺_{θθ})² ↔ M = (r_b / (2 * a)) * ((r_b² / a²) * (ad² - ap²) + 2 * r_b * ap / a)`
   (i.e. `M = m(t, r_b)`).
2. `K⁻_{θθ} = K⁺_{θθ} → M = (r_b / (2 * a)) * ((r_b² / a²) * (ad² - ap²) + 2 * r_b * ap / a)`,
   and conversely if `M = m(t, r_b)` and `0 ≤ K⁻_{θθ}` and `0 ≤ K⁺_{θθ}`, then `K⁻_{θθ} =
     K⁺_{θθ}`. -/
theorem Ktheta_match_iff_mass_match (a ad ap r_b M vd : ℝ) (ha : a ≠ 0) (hr : r_b ≠ 0)
    (hff : a⁻¹ ^ 2 =
      (1 - 2 * M / (r_b / a)) * vd ^ 2 + 2 * vd * (-(r_b * ad) / a ^ 2)) :
    let R_sig := r_b / a
    let rd := -(r_b * ad) / a ^ 2
    let f := 1 - 2 * M / R_sig
    let Kminus := (r_b / a) * (1 - r_b * ap / a)
    let Kplus := a * R_sig * (rd + f * vd)
    let m_int := (r_b / (2 * a)) * ((r_b ^ 2 / a ^ 2) * (ad ^ 2 - ap ^ 2) + 2 * r_b * ap / a)
    (Kminus ^ 2 = Kplus ^ 2 ↔ M = m_int) ∧
      (Kminus = Kplus → M = m_int) ∧
      (M = m_int → 0 ≤ Kminus → 0 ≤ Kplus → Kminus = Kplus) := by
  intro R_sig rd f Kminus Kplus m_int
  have hKplus_sq : Kplus ^ 2 = r_b ^ 2 * ((rd + f * vd) ^ 2) := by
    dsimp only [Kplus, R_sig]; field_simp [ha]
  have hquad_id : (rd + f * vd) ^ 2 = rd ^ 2 + f * (f * vd ^ 2 + 2 * vd * rd) := by ring
  have hKplus_eval : Kplus ^ 2 = (r_b ^ 2 / a ^ 2) * ((r_b ^ 2 / a ^ 2) * ad ^ 2 + 1) -
      2 * M * r_b / a := by
    have hff' : f * vd ^ 2 + 2 * vd * rd = a⁻¹ ^ 2 := hff.symm
    rw [hKplus_sq, hquad_id, hff']
    dsimp only [rd, f, R_sig]; field_simp [ha, hr]; ring
  have hKminus_eval : Kminus ^ 2 =
      (r_b ^ 2 / a ^ 2) * ((r_b ^ 2 / a ^ 2) * ap ^ 2 - 2 * r_b * ap / a + 1) := by
    dsimp only [Kminus]; field_simp [ha]; ring
  have hsq_iff : Kminus ^ 2 = Kplus ^ 2 ↔ M = m_int := by
    rw [hKminus_eval, hKplus_eval]
    dsimp only [m_int]
    constructor <;> intro h
    · have hM_mul : M * (2 * a ^ 3) =
          r_b ^ 3 * (ad ^ 2 - ap ^ 2) + 2 * r_b ^ 2 * a * ap := by
        field_simp [ha] at h
        linear_combination h
      have h2a : 2 * a ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 ha)
      rw [eq_div_of_mul_eq h2a hM_mul]; field_simp [ha]
    · rw [h]; field_simp [ha]; ring
  refine ⟨hsq_iff, fun hEq ↦ hsq_iff.mp (congrArg (· ^ 2) hEq), fun hM hKm hKp ↦ ?_⟩
  exact (sq_eq_sq₀ hKm hKp).mp (hsq_iff.mpr hM)

/-- **Disproof (`main.tex:479`)**: `K⁻_{θθ} = K⁺_{θθ}` (together with all standing
self-similar dissipative field equations, `R_Σ = r_b / A`, `M = m(t, r_b)`, and
`FirstFundamentalMatch`) does **not** imply `p|_Σ = q|_Σ` (nor `p|_Σ = q_paper|_Σ`).
Concrete witness: `D = 2, k = -1, r_b = 1` at `(t, r) = (1, 1)` on `U = {1/2 < t}`, where
`A = 3`, `K⁻_{θθ} = K⁺_{θθ} = 1/9`, `M = 2/9`, `v̇ = 1/3`, while `p = 12 ≠ 24 = q`
(and `p = 12 ≠ 1/(27π) = q_paper`). -/
theorem Ktheta_match_does_not_imply_p_eq_q :
    let c : ∀ i : Fin 4, Continuous (fun x : SphericalDom ↦ x.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    let U : Opens SphericalDom := ⟨{x : SphericalDom | 1 / 2 < x.1 0},
      isOpen_lt continuous_const (c 0)⟩
    let A := selfSimilarCutoff 2 (-1) (1 / 2)
    have hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_selfSimilarCutoff (by norm_num)
    have hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 :=
      selfSimilarCutoff_two_negOne_ne_zero fun y ↦ by rw [openPt_def]; exact y.2
    let g := radialTimeMetric U A hA hAne
    let q (x : U) := 8 * openPt x 1 * A (openPt x 0) (openPt x 1) / openPt x 0 ^ 3
    let ρ (x : U) := let t := openPt x 0; let r := openPt x 1; let a := A t r
      3 * (-2 * r ^ 2 / t ^ 3) ^ 2 - 3 * (2 * r / t ^ 2) ^ 2 + 2 * a * (2 / t ^ 2) +
        4 * a * (2 * r / t ^ 2) / r
    let p (x : U) := let t := openPt x 0; let r := openPt x 1; let a := A t r
      2 * a * (6 * r ^ 2 / t ^ 4) - 3 * (-2 * r ^ 2 / t ^ 3) ^ 2 +
        3 * (2 * r / t ^ 2) ^ 2 - 4 * a * (2 * r / t ^ 2) / r
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩),
      by change (1 : ℝ) / 2 < (mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos _).1 0
         rw [mkSphericalDom_coe, mkSphericalPt_zero]; norm_num⟩
    let r_b : ℝ := 1
    let a := A (openPt x₀ 0) (openPt x₀ 1)
    let ad := deriv (fun t ↦ A t (openPt x₀ 1)) (openPt x₀ 0)
    let R_sig := boundaryRadius A r_b (openPt x₀ 0)
    let rd := -(r_b * ad) / a ^ 2
    let M_val := misnerSharpMass g (fun y : U ↦ openPt y 1 / A (openPt y 0) (openPt y 1)) x₀
    let vd := (r_b * ad / a ^ 2 +
      Real.sqrt ((r_b * ad / a ^ 2) ^ 2 + (1 - 2 * M_val / R_sig) / a ^ 2)) /
      (1 - 2 * M_val / R_sig)
    let Kminus := g x₀ (interiorOutwardNormal U A x₀)
      (g.leviCivitaConnection (openCoordField U 2) x₀ (openCoordField U 2 x₀))
    let Kplus := a * R_sig * (rd + (1 - 2 * M_val / R_sig) * vd)
    (∀ x : U, einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
        (radialHeatFlux U A q) ρ p x + scalarEMT g (fun _ : U ↦ (0 : ℝ)) (fun _ ↦ 0) x) ∧
      M_val = 2 / 9 ∧
      (a⁻¹ ^ 2 = (1 - 2 * M_val / R_sig) * vd ^ 2 + 2 * vd * rd) ∧
      Kminus = Kplus ∧
      p x₀ ≠ q x₀ ∧
      p x₀ ≠ -(-1 * r_b) / (Real.pi * openPt x₀ 0 ^ 3 * a ^ 3) := by
  intro c U A hA hAne g q ρ p x₀ r_b a ad R_sig rd M_val vd Kminus Kplus
  let ap := deriv (fun r ↦ A (openPt x₀ 0) r) (openPt x₀ 1)
  have hx0_gt : ∀ x : U, 1 / 2 < openPt x 0 := fun x ↦ by rw [openPt_def]; exact x.2
  have hAgree : ∀ x : U, A (openPt x 0) (openPt x 1) =
      selfSimilarFactor 2 (-1) (openPt x 0) (openPt x 1) :=
    fun x ↦ selfSimilarCutoff_eq (by norm_num) (hx0_gt x).le
  have ht : ∀ x : U, openPt x 0 ≠ 0 := fun x ↦ by linarith [hx0_gt x]
  have hderivs := fun x ↦ radialTime_selfSimilar_derivs ht hAgree x
  have hEin : ∀ x : U, einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
      (radialHeatFlux U A q) ρ p x + scalarEMT g (fun _ : U ↦ (0 : ℝ)) (fun _ ↦ 0) x :=
    fun x ↦ (einsteinTensor_eq_dissipativeTotalEMT_iff U A hA hAne (φt := fun _ ↦ (0 : ℝ))
      contDiff_const ρ p q (fun _ ↦ 0) x).mpr (by
      obtain ⟨ha, had, hap, haddot, hadp, happ⟩ := hderivs x
      dsimp only [ρ, p, q]; rw [ha, had, hap, haddot, hadp, happ, deriv_const']
      refine ⟨by ring, by ring, by field_simp [hAne x, (openPt_r_pos x).ne']; ring, ?_⟩
      rw [← ha]; field_simp [ht x, hAne x]; ring)
  have hx0 : openPt x₀ 0 = 1 := by simp [x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_zero]
  have hx1 : openPt x₀ 1 = 1 := by simp [x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_one]
  obtain ⟨ha_eq, had_eq, hap_eq, _, _, _⟩ := hderivs x₀
  have ha3 : a = 3 := by dsimp only [a]; rw [ha_eq, selfSimilarFactor_def, hx0, hx1]; norm_num
  have had_val : ad = -2 := by dsimp only [ad]; rw [had_eq, hx0, hx1]; norm_num
  have hap_val : ap = 2 := by dsimp only [ap]; rw [hap_eq, hx0, hx1]; norm_num
  have hR_a : R_sig = r_b / a := by
    dsimp only [R_sig, a, r_b]; rw [boundaryRadius_def, hx1]
  have hM_val : M_val = 2 / 9 := by
    dsimp only [M_val, g]; rw [misnerSharpMass_radialTimeMetric]
    change (openPt x₀ 1 ^ 2 / (2 * a)) *
      ((openPt x₀ 1 / a ^ 2) * (ad ^ 2 - ap ^ 2) + 2 * ap / a) = 2 / 9
    rw [hx1, ha3, had_val, hap_val]; norm_num
  have hf_val : 1 - 2 * M_val / R_sig = -1 / 3 := by
    rw [hM_val, hR_a, ha3]; norm_num [r_b]
  have hff : a⁻¹ ^ 2 = (1 - 2 * M_val / R_sig) * vd ^ 2 + 2 * vd * rd :=
    (vdot_quadratic_iff a ad r_b M_val R_sig vd (by rw [ha3]; norm_num)
      (by rw [hf_val]; norm_num) (by rw [hf_val, ha3, had_val]; norm_num [r_b])).mpr
      (Or.inl (rfl : vd = _))
  have hKm : Kminus = 1 / 9 := by
    dsimp only [Kminus, g]; rw [interior_K_theta_theta]
    change openPt x₀ 1 / a - openPt x₀ 1 ^ 2 * ap / a ^ 2 = 1 / 9
    rw [hx1, ha3, hap_val]; norm_num
  have hKp : Kplus = 1 / 9 := by
    have hff_raw : a⁻¹ ^ 2 =
        (1 - 2 * M_val / (r_b / a)) * vd ^ 2 + 2 * vd * (-(r_b * ad) / a ^ 2) := by
      rw [← hR_a]; exact hff
    obtain ⟨_, _, hEq⟩ := Ktheta_match_iff_mass_match a ad ap r_b M_val vd
      (by rw [ha3]; norm_num) one_ne_zero hff_raw
    have hM_eq : M_val =
        (r_b / (2 * a)) * ((r_b ^ 2 / a ^ 2) * (ad ^ 2 - ap ^ 2) + 2 * r_b * ap / a) := by
      rw [hM_val, ha3, had_val, hap_val]; norm_num [r_b]
    have hKm_nonneg : 0 ≤ r_b / a * (1 - r_b * ap / a) := by
      rw [ha3, hap_val]; norm_num [r_b]
    have hKp_nonneg :
        0 ≤ a * (r_b / a) * (-(r_b * ad) / a ^ 2 + (1 - 2 * M_val / (r_b / a)) * vd) := by
      have hvd_val : vd = 1 / 3 := by
        dsimp only [vd]; rw [hf_val, ha3, had_val, show (r_b : ℝ) = 1 from rfl]
        rw [show (1 * -2 / 3 ^ 2 : ℝ) = -2 / 9 by norm_num,
          show (-2 / 9 : ℝ) ^ 2 + -1 / 3 / 3 ^ 2 = (1 / 9 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hM_val, ha3, had_val, hvd_val]; norm_num [r_b]
    have hKp_eq : Kplus =
        a * (r_b / a) * (-(r_b * ad) / a ^ 2 + (1 - 2 * M_val / (r_b / a)) * vd) := by
      dsimp only [Kplus, rd]; rw [hR_a]
    rw [hKp_eq, ← hEq hM_eq hKm_nonneg hKp_nonneg, ha3, hap_val]; norm_num [r_b]
  have ha11 : A 1 1 = 3 := (congrArg₂ A hx0.symm hx1.symm).trans ha3
  have hp_val : p x₀ = 12 := by dsimp only [p]; rw [hx0, hx1, ha11]; norm_num
  have hq_val : q x₀ = 24 := by dsimp only [q]; rw [hx0, hx1, ha11]; norm_num
  refine ⟨hEin, hM_val, hff, hKm.trans hKp.symm, ?_, ?_⟩
  · rw [hp_val, hq_val]; norm_num
  · rw [hp_val, hx0, ha3]
    have hpi : 0 < Real.pi := Real.pi_pos
    intro h
    have h1 : 12 * (Real.pi * 1 ^ 3 * 3 ^ 3) = 1 := by
      field_simp [hpi.ne'] at h ⊢; linarith
    linarith [Real.two_le_pi]

/-- **Disproof (`main.tex:479`)**: `K⁻_{θθ} = K⁺_{θθ}` together with all standing
self-similar dissipative field equations and first fundamental form matching does not imply
`p|_Σ = q|_Σ`. -/
theorem Ktheta_match_implies_p_eq_q_refuted :
    ¬ (∀ (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
      (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (M : ℝ → ℝ) (r_b : ℝ)
      (ρ p q : U → ℝ) (φt : ℝ → ℝ) (V : ℝ → ℝ) (x : U) (vd : ℝ),
      let g := radialTimeMetric U A hA hAne
      let a := A (openPt x 0) (openPt x 1)
      let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
      let R_sig := boundaryRadius A r_b (openPt x 0)
      let rd := -(r_b * ad) / a ^ 2
      (∀ y : U, einsteinTensor g y = dissipativeFluidEMT g (comovingVelocity U A)
          (radialHeatFlux U A q) ρ p y +
        scalarEMT g (fun z : U ↦ φt (openPt z 0)) V y) →
      (a⁻¹ ^ 2 = (1 - 2 * M (openPt x 0) / R_sig) * vd ^ 2 + 2 * vd * rd) →
      g x (interiorOutwardNormal U A x)
          (g.leviCivitaConnection (openCoordField U 2) x (openCoordField U 2 x)) =
        a * R_sig * (rd + (1 - 2 * M (openPt x 0) / R_sig) * vd) →
      p x = q x) := by
  intro hAll
  obtain ⟨hEin, _, hff, hKeq, hpq, _⟩ := Ktheta_match_does_not_imply_p_eq_q
  exact hpq (hAll _ _ _ _ (fun _ ↦ _) 1 _ _ _ (fun _ ↦ 0) (fun _ ↦ 0) _ _ hEin hff hKeq)

end SecondFundamentalAndDissipative

/-! ### 5. Self-Similar Misner--Sharp Mass: Counterexample (`D = 100, k = 0.01`) & Sharp Repair -/

section SelfSimilarMass

/-- Exact Misner--Sharp mass for the self-similar conformal factor `A₂(t, r) = D - k r² / t²`:
`m₂(D, k, t, r) = 2 k r³ (k r⁴ - D t⁴) / (A₂(t, r)³ t⁶)` (`main.tex:485, 488, 499, 507`). -/
def selfSimilarMass (D k t r : ℝ) : ℝ :=
  2 * k * r ^ 3 * (k * r ^ 4 - D * t ^ 4) / (selfSimilarFactor D k t r ^ 3 * t ^ 6)

lemma selfSimilarMass_def (D k t r : ℝ) :
    selfSimilarMass D k t r =
      2 * k * r ^ 3 * (k * r ^ 4 - D * t ^ 4) / (selfSimilarFactor D k t r ^ 3 * t ^ 6) := by
  unfold selfSimilarMass; rfl

@[simp] lemma selfSimilarMass_apply (D k t r : ℝ) :
    selfSimilarMass D k t r =
      2 * k * r ^ 3 * (k * r ^ 4 - D * t ^ 4) / (selfSimilarFactor D k t r ^ 3 * t ^ 6) :=
  selfSimilarMass_def D k t r

/-- On any open subdomain `U` with `t ≠ 0` where `A` agrees with `selfSimilarFactor D k`, the
Misner--Sharp mass `misnerSharpMass g (r / A)` equals `selfSimilarMass D k t r`
(`main.tex:485`). -/
theorem misnerSharpMass_selfSimilarFactor (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0)
    (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1))
    (x : U) :
    misnerSharpMass (radialTimeMetric U A hA hAne)
        (fun y : U ↦ openPt y 1 / A (openPt y 0) (openPt y 1)) x =
      selfSimilarMass D k (openPt x 0) (openPt x 1) := by
  obtain ⟨ha, had, hap, _, _, _⟩ := radialTime_selfSimilar_derivs ht hAgree x
  have ht0 := ht x
  have ha0 : selfSimilarFactor D k (openPt x 0) (openPt x 1) ≠ 0 := ha ▸ hAne x
  rw [misnerSharpMass_radialTimeMetric, ha, had, hap, selfSimilarMass_def, selfSimilarFactor_def]
  rw [selfSimilarFactor_def] at ha0
  field_simp [ht0, ha0]; ring

/-- Time derivative of `selfSimilarMass D k · r` for `t ≠ 0` and `selfSimilarFactor D k t r ≠ 0`:
`∂_t m₂ = 4 k D r³ (D t⁴ + 2 k r² t² - 3 k r⁴) / (t⁷ A₂⁴)` (`main.tex:488, 499, 507`). -/
theorem hasDerivAt_selfSimilarMass {D k t r : ℝ} (ht : t ≠ 0)
    (ha : selfSimilarFactor D k t r ≠ 0) :
    HasDerivAt (fun s ↦ selfSimilarMass D k s r)
      (4 * k * D * r ^ 3 * (D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4) /
        (t ^ 7 * selfSimilarFactor D k t r ^ 4)) t := by
  have hpoly : ∀ s ≠ 0,
      (fun y : ℝ ↦ (2 * k * r ^ 3 * (k * r ^ 4 - D * y ^ 4)) /
        (D * y ^ 2 - k * r ^ 2) ^ 3) s = selfSimilarMass D k s r := fun s hs ↦ by
    rw [selfSimilarMass_def, selfSimilarFactor_def,
      show (D - k * r ^ 2 / s ^ 2) ^ 3 * s ^ 6 = (D * s ^ 2 - k * r ^ 2) ^ 3 by field_simp [hs]]
  have hu0 : D * t ^ 2 - k * r ^ 2 ≠ 0 := by
    rw [selfSimilarFactor_def] at ha; intro h0; apply ha
    rw [show D - k * r ^ 2 / t ^ 2 = (D * t ^ 2 - k * r ^ 2) / t ^ 2 by field_simp [ht], h0,
      zero_div]
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * k * r ^ 3 * (k * r ^ 4 - D * s ^ 4))
      (2 * k * r ^ 3 * (-(4 * D * t ^ 3))) t :=
    (((hasDerivAt_const t (k * r ^ 4)).sub ((hasDerivAt_pow 4 t).const_mul D)).congr_deriv
      (by ring)).const_mul (2 * k * r ^ 3)
  have hden : HasDerivAt (fun s : ℝ ↦ (D * s ^ 2 - k * r ^ 2) ^ 3)
      (3 * (D * t ^ 2 - k * r ^ 2) ^ 2 * (2 * D * t)) t := by
    have hpow2 : HasDerivAt (fun s : ℝ ↦ D * s ^ 2) (D * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul D
    exact ((hpow2.sub_const (k * r ^ 2)).pow 3).congr_deriv (by ring)
  refine ((hnum.fun_div hden (pow_ne_zero 3 hu0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s hs ↦ (hpoly s hs).symm)).congr_deriv ?_
  rw [selfSimilarFactor_def]; field_simp [ht, hu0]; ring

/-- **Counterexample (`main.tex:34, 488, 499, 507`)**: for the paper's own parameter choice
`D = 100, k = 0.01, r = 1` (used in Figs. 6--7, `main.tex:395, 405`), at `t = 1` we have
`A₂ > 0`, `m₂ < 0`, `∂_t m₂ > 0`, and `m₂(1) < m₂(2)` (strictly increasing, negative mass!). -/
theorem selfSimilarMass_increasing_counterexample :
    0 < selfSimilarFactor 100 0.01 1 1 ∧
      selfSimilarMass 100 0.01 1 1 < 0 ∧
      0 < deriv (fun s ↦ selfSimilarMass 100 0.01 s 1) 1 ∧
      selfSimilarMass 100 0.01 1 1 < selfSimilarMass 100 0.01 2 1 := by
  have ha1 : selfSimilarFactor 100 0.01 1 1 = 99.99 := by norm_num [selfSimilarFactor_def]
  have hd := (hasDerivAt_selfSimilarMass (D := (100 : ℝ)) (k := (0.01 : ℝ)) (t := (1 : ℝ))
    (r := (1 : ℝ)) one_ne_zero (by rw [ha1]; norm_num)).deriv
  refine ⟨by rw [ha1]; norm_num, ?_, ?_, ?_⟩
  · norm_num [selfSimilarMass_def, selfSimilarFactor_def]
  · rw [hd, ha1]; norm_num
  · norm_num [selfSimilarMass_def, selfSimilarFactor_def]

/-- **General positive-`k` breakdown (`main.tex:34, 488, 499, 507`)**: for any `D > 0, k > 0`,
`r > 0`, and `t > r * max (Real.sqrt (k / D)) (Real.sqrt (Real.sqrt (3 * k / D)))`, we have
`0 < A₂`, `m₂ < 0`, and `0 < ∂_t m₂`. -/
theorem selfSimilarMass_eventually_increasing_of_pos {D k r : ℝ} (hD : 0 < D) (hk : 0 < k)
    (hr : 0 < r) :
    ∀ t : ℝ, r * max (Real.sqrt (k / D)) (Real.sqrt (Real.sqrt (3 * k / D))) < t →
      0 < selfSimilarFactor D k t r ∧
        selfSimilarMass D k t r < 0 ∧
        0 < deriv (fun s ↦ selfSimilarMass D k s r) t := by
  intro t ht
  have ht_pos : 0 < t := lt_of_le_of_lt
    (mul_nonneg hr.le (le_max_of_le_left (Real.sqrt_nonneg _))) ht
  have ht1 : r * Real.sqrt (k / D) < t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le) ht
  have ht2 : r * Real.sqrt (Real.sqrt (3 * k / D)) < t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le) ht
  have hsq1 : r ^ 2 * (k / D) < t ^ 2 := by
    simpa [mul_pow, (div_pos hk hD).le] using
      sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (k / D)]) ht1
  have hDt2 : k * r ^ 2 < D * t ^ 2 := by
    have h := (mul_lt_mul_iff_right₀ hD).mpr hsq1
    have hEq : r ^ 2 * (k / D) * D = k * r ^ 2 := by field_simp [hD.ne']
    linarith
  have ha_pos : 0 < selfSimilarFactor D k t r := by
    rw [selfSimilarFactor_def, sub_pos, div_lt_iff₀ (sq_pos_of_pos ht_pos)]; exact hDt2
  have hsq2 : r ^ 2 * Real.sqrt (3 * k / D) < t ^ 2 := by
    simpa [mul_pow, Real.sqrt_nonneg (3 * k / D)] using
      sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (Real.sqrt (3 * k / D))]) ht2
  have hpow4 : r ^ 4 * (3 * k / D) < t ^ 4 := by
    have h1 := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (3 * k / D)]) hsq2
    calc r ^ 4 * (3 * k / D)
        = (r ^ 2 * Real.sqrt (3 * k / D)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ < (t ^ 2) ^ 2 := h1
      _ = t ^ 4 := by ring
  have hDt4 : 3 * k * r ^ 4 < D * t ^ 4 := by
    have h := (mul_lt_mul_iff_right₀ hD).mpr hpow4
    have hEq : r ^ 4 * (3 * k / D) * D = 3 * k * r ^ 4 := by field_simp [hD.ne']
    linarith
  refine ⟨ha_pos, ?_, ?_⟩
  · rw [selfSimilarMass_def]
    have hkr4 : k * r ^ 4 < D * t ^ 4 := by linarith [show 0 < k * r ^ 4 by positivity]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hkr4))
      (by positivity)
  · rw [(hasDerivAt_selfSimilarMass ht_pos.ne' ha_pos.ne').deriv]
    have hpoly_pos : 0 < D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4 := by
      linarith [show 0 < 2 * k * r ^ 2 * t ^ 2 by positivity]
    exact div_pos (mul_pos (by positivity) hpoly_pos) (by positivity)

/-- **Sharp Repaired Theorem (`D > 0 ∧ -3 D ≤ k < 0`)**:
Under `D > 0`, `-3 * D ≤ k`, `k < 0`, and `r > 0`:
1. For all `t > 0`: `D < selfSimilarFactor D k t r`, `0 < selfSimilarMass D k t r`, and
   `deriv (fun s ↦ selfSimilarMass D k s r) t ≤ 0` (with strict `< 0` whenever `-3 * D < k` or
   `t ≠ r * Real.sqrt 3`).
2. `StrictAntiOn (fun t ↦ selfSimilarMass D k t r) (Set.Ioi 0)`!
3. Outward heat flux positivity for both Eq. (`:379`) and consistent `G_{01} = T_{01}` (`:355`). -/
theorem selfSimilarMass_pos_and_strictAnti_of_repair {D k r : ℝ} (hD : 0 < D)
    (hlo : -3 * D ≤ k) (hk : k < 0) (hr : 0 < r) :
    (∀ t : ℝ, 0 < t →
      D < selfSimilarFactor D k t r ∧
      0 < selfSimilarMass D k t r ∧
      deriv (fun s ↦ selfSimilarMass D k s r) t ≤ 0 ∧
      ((-3 * D < k ∨ t ≠ r * Real.sqrt 3) →
        deriv (fun s ↦ selfSimilarMass D k s r) t < 0)) ∧
    StrictAntiOn (fun t ↦ selfSimilarMass D k t r) (Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t →
      0 < -(k * r) / (Real.pi * t ^ 3 * selfSimilarFactor D k t r ^ 3) ∧
      0 < -2 * selfSimilarFactor D k t r * (4 * k * r / t ^ 3)) := by
  have hpoly_ge : ∀ t : ℝ, 0 < t →
      0 ≤ D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4 ∧
      ((-3 * D < k ∨ t ≠ r * Real.sqrt 3) →
        0 < D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4) := fun t ht ↦ by
    have hpoly : D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4 =
        (D + k / 3) * t ^ 4 + (-k / 3) * (t ^ 2 - 3 * r ^ 2) ^ 2 := by ring
    have h1 : 0 ≤ D + k / 3 := by linarith
    have h2 : 0 < -k / 3 := by linarith
    refine ⟨by rw [hpoly]; positivity, fun hne ↦ ?_⟩
    rw [hpoly]
    rcases hne with hk_strict | ht_ne
    · have h1' : 0 < D + k / 3 := by linarith
      linarith [show 0 < (D + k / 3) * t ^ 4 by positivity,
        show 0 ≤ (-k / 3) * (t ^ 2 - 3 * r ^ 2) ^ 2 by positivity]
    · have hsub_ne : t ^ 2 - 3 * r ^ 2 ≠ 0 := fun h0 ↦ ht_ne ((sq_eq_sq₀ ht.le (by positivity)).mp
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith))
      have h2' : 0 < (-k / 3) * (t ^ 2 - 3 * r ^ 2) ^ 2 := mul_pos h2 (sq_pos_of_ne_zero hsub_ne)
      linarith [show 0 ≤ (D + k / 3) * t ^ 4 by positivity]
  have hpt : ∀ t : ℝ, 0 < t →
      D < selfSimilarFactor D k t r ∧
      0 < selfSimilarMass D k t r ∧
      deriv (fun s ↦ selfSimilarMass D k s r) t ≤ 0 ∧
      ((-3 * D < k ∨ t ≠ r * Real.sqrt 3) →
        deriv (fun s ↦ selfSimilarMass D k s r) t < 0) := fun t ht ↦ by
    have hA_gt : D < selfSimilarFactor D k t r := by
      rw [selfSimilarFactor_def, lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, sub_self]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk (sq_pos_of_pos hr)) (sq_pos_of_pos ht)
    have hA_pos : 0 < selfSimilarFactor D k t r := lt_trans hD hA_gt
    have hm_pos : 0 < selfSimilarMass D k t r := by
      rw [selfSimilarMass_def]
      exact div_pos (mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hk) (pow_pos hr 3))
        (by linarith [mul_neg_of_neg_of_pos hk (pow_pos hr 4), mul_pos hD (pow_pos ht 4)]))
        (by positivity)
    have hd := (hasDerivAt_selfSimilarMass ht.ne' hA_pos.ne').deriv
    obtain ⟨hge, hgt⟩ := hpoly_ge t ht
    have hkDr_neg : 4 * k * D * r ^ 3 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hk) hD)
        (pow_pos hr 3)
    exact ⟨hA_gt, hm_pos,
      (by
        rw [hd]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hkDr_neg.le hge) (by positivity)),
      fun hne ↦ by
        rw [hd]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos hkDr_neg (hgt hne)) (by positivity)⟩
  have hstrict : StrictAntiOn (fun t ↦ selfSimilarMass D k t r) (Set.Ioi 0) := by
    let f : ℝ → ℝ := fun t ↦ selfSimilarMass D k t r
    let t₀ := r * Real.sqrt 3
    have hcont : ContinuousOn f (Set.Ioi 0) := fun t ht ↦
      (hasDerivAt_selfSimilarMass (ne_of_gt ht)
        (lt_trans hD (hpt t ht).1).ne').continuousAt.continuousWithinAt
    have hlt_left : StrictAntiOn f (Set.Ioc 0 t₀) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 t₀) (hcont.mono fun _ h ↦ h.1)
        fun t ht ↦ by rw [interior_Ioc] at ht; exact (hpt t ht.1).2.2.2 (Or.inr ht.2.ne)
    have hlt_right : StrictAntiOn f (Set.Ici t₀) :=
      strictAntiOn_of_deriv_neg (convex_Ici t₀)
        (hcont.mono fun t ht ↦ lt_of_lt_of_le (by positivity) ht)
        fun t ht ↦ by
          rw [interior_Ici] at ht; exact (hpt t (lt_trans (by positivity) ht)).2.2.2 (Or.inr ht.ne')
    intro t₁ ht₁ t₂ ht₂ hlt
    rcases le_or_gt t₂ t₀ with h2_le | h2_gt
    · exact hlt_left ⟨ht₁, (lt_of_lt_of_le hlt h2_le).le⟩ ⟨ht₂, h2_le⟩ hlt
    · rcases le_or_gt t₀ t₁ with h1_ge | h1_lt
      · exact hlt_right h1_ge h2_gt.le hlt
      · exact lt_trans (hlt_right le_rfl h2_gt.le h2_gt)
          (hlt_left ⟨ht₁, h1_lt.le⟩ ⟨by positivity, le_rfl⟩ h1_lt)
  refine ⟨hpt, hstrict, fun t ht ↦ ?_⟩
  have hA_pos : 0 < selfSimilarFactor D k t r := lt_trans hD (hpt t ht).1
  exact ⟨div_pos (by nlinarith)
      (mul_pos (mul_pos Real.pi_pos (pow_pos ht 3)) (pow_pos hA_pos 3)),
    mul_pos_of_neg_of_neg (by linarith) (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hk) hr) (pow_pos ht 3))⟩

/-- **Sharpness of `-3 * D ≤ k`**: for any `D > 0, r > 0` and `k < -3 * D`, at
`t = r * Real.sqrt 3 > 0`, we have `0 < selfSimilarFactor D k t r` and
`0 < deriv (fun s ↦ selfSimilarMass D k s r) t` (so `m₂` fails to be decreasing!). -/
theorem selfSimilarMass_sharp_lower_bound {D k r : ℝ} (hD : 0 < D) (hk : k < -3 * D)
    (hr : 0 < r) :
    let t := r * Real.sqrt 3
    0 < t ∧
      0 < selfSimilarFactor D k t r ∧
      0 < deriv (fun s ↦ selfSimilarMass D k s r) t := by
  intro t
  have ht_pos : 0 < t := mul_pos hr (Real.sqrt_pos.mpr (by norm_num))
  have ht_sq : t ^ 2 = 3 * r ^ 2 := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hk_neg : k < 0 := by linarith
  have hA_pos : 0 < selfSimilarFactor D k t r := by
    rw [selfSimilarFactor_def, sub_pos]
    exact lt_trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk_neg (sq_pos_of_pos hr))
      (sq_pos_of_pos ht_pos)) hD
  refine ⟨ht_pos, hA_pos, ?_⟩
  rw [(hasDerivAt_selfSimilarMass ht_pos.ne' hA_pos.ne').deriv]
  have hpoly : D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4 = 3 * r ^ 4 * (3 * D + k) := by
    calc D * t ^ 4 + 2 * k * r ^ 2 * t ^ 2 - 3 * k * r ^ 4
        = D * (t ^ 2) ^ 2 + 2 * k * r ^ 2 * (t ^ 2) - 3 * k * r ^ 4 := by ring
      _ = D * (3 * r ^ 2) ^ 2 + 2 * k * r ^ 2 * (3 * r ^ 2) - 3 * k * r ^ 4 := by rw [ht_sq]
      _ = 3 * r ^ 4 * (3 * D + k) := by ring
  rw [hpoly]
  have h1 : 4 * k * D * r ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hk_neg) hD)
      (pow_pos hr 3)
  exact div_pos (mul_pos_of_neg_of_neg h1 (mul_neg_of_pos_of_neg (by positivity) (by linarith)))
    (by positivity)

end SelfSimilarMass

/-! ### 6. Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness for Section 3**: on `U = {1/2 < t}` with `D = 2, k = -1`
(satisfying `D > 0 ∧ -3 D ≤ k < 0`) and `r_b = 1`:
1. `2 < A₂(t, r)` and `0 < selfSimilarMass 2 (-1) t r` for all `t > 0, r > 0`, and
   `StrictAntiOn (fun t ↦ selfSimilarMass 2 (-1) t 1) (Set.Ioi 0)`.
2. `vaidyaEFMetric U M hM` has signature `(1, 3)` and Misner--Sharp mass `M(v)`.
3. At `x₀ = (1, 1, π/2, 0)`, `FirstFundamentalMatch`, `K⁻_{θθ} = K⁺_{θθ} = 1/9`, `M = 2/9`, and
   `p x₀ ≠ q x₀` (boundary pressure-flux separation) hold simultaneously. -/
theorem vaidyaMatching_joint_witness :
    let c : ∀ i : Fin 4, Continuous (fun x : SphericalDom ↦ x.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    let U : Opens SphericalDom := ⟨{x : SphericalDom | 1 / 2 < x.1 0},
      isOpen_lt continuous_const (c 0)⟩
    let M : ℝ → ℝ := fun _ ↦ 2 / 9
    have hM : ContDiff ℝ ∞ M := contDiff_const
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩),
      by change (1 : ℝ) / 2 < (mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos _).1 0
         rw [mkSphericalDom_coe, mkSphericalPt_zero]; norm_num⟩
    (∀ t r : ℝ, 0 < t → 0 < r →
      2 < selfSimilarFactor 2 (-1) t r ∧ 0 < selfSimilarMass 2 (-1) t r) ∧
      StrictAntiOn (fun t ↦ selfSimilarMass 2 (-1) t 1) (Set.Ioi 0) ∧
      ((vaidyaEFMetric U M hM).signature x₀ = (1, 3) ∧
        misnerSharpMass (vaidyaEFMetric U M hM) (fun y : U ↦ openPt y 1) x₀ = M (openPt x₀ 0)) ∧
      ∃ (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
        (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p q : U → ℝ) (vd : ℝ),
        let g := radialTimeMetric U A hA hAne
        (∀ x : U, einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
          (radialHeatFlux U A q) ρ p x + scalarEMT g (fun _ : U ↦ (0 : ℝ)) (fun _ ↦ 0) x) ∧
        ((A (openPt x₀ 0) (openPt x₀ 1))⁻¹ ^ 2 =
          (1 - 2 * M (openPt x₀ 0) / boundaryRadius A 1 (openPt x₀ 0)) * vd ^ 2 +
            2 * vd * (-(1 * deriv (fun t ↦ A t (openPt x₀ 1)) (openPt x₀ 0)) /
              A (openPt x₀ 0) (openPt x₀ 1) ^ 2)) ∧
        g x₀ (interiorOutwardNormal U A x₀)
          (g.leviCivitaConnection (openCoordField U 2) x₀ (openCoordField U 2 x₀)) =
          A (openPt x₀ 0) (openPt x₀ 1) * boundaryRadius A 1 (openPt x₀ 0) *
            (-(1 * deriv (fun t ↦ A t (openPt x₀ 1)) (openPt x₀ 0)) /
              A (openPt x₀ 0) (openPt x₀ 1) ^ 2 +
              (1 - 2 * M (openPt x₀ 0) / boundaryRadius A 1 (openPt x₀ 0)) * vd) ∧
        p x₀ ≠ q x₀ := by
  intro c U M hM x₀
  obtain ⟨_, hstrict, _⟩ := selfSimilarMass_pos_and_strictAnti_of_repair
    (D := (2 : ℝ)) (k := (-1 : ℝ)) (r := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) one_pos
  have hrep : ∀ t r : ℝ, 0 < t → 0 < r →
      2 < selfSimilarFactor 2 (-1) t r ∧ 0 < selfSimilarMass 2 (-1) t r := fun t r ht hr ↦ by
    obtain ⟨h1, h2, _, _⟩ := (selfSimilarMass_pos_and_strictAnti_of_repair
      (D := (2 : ℝ)) (k := (-1 : ℝ)) (r := r) (by norm_num) (by norm_num) (by norm_num) hr).1 t ht
    exact ⟨h1, h2⟩
  refine ⟨hrep, hstrict, ⟨signature_vaidyaEFMetric U M hM x₀,
    misnerSharpMass_vaidyaEFMetric U M hM x₀⟩, ?_⟩
  obtain ⟨hEin, hM0, hff, hKeq, hpq, _⟩ := Ktheta_match_does_not_imply_p_eq_q
  rw [hM0] at hff hKeq
  exact ⟨_, _, _, _, _, _, _, hEin, hff, hKeq, hpq⟩

end Papers.arxiv_2605_28246

end
