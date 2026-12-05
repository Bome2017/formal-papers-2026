module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.Witnesses

import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_21870.SmoothIsothermic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Explicit `ℕ²` Bäcklund Lattice Witnesses in `ℝ^{4,1}` (Shared Helpers & 1D Parabola Lattice)

Provides shared translation-shift Bäcklund lattice helpers and constructs an explicit,
non-degenerate `ℕ²`-indexed `BacklundLattice` witness on the 1D shifted parabola in `ℝ^{4,1}`
(`parabolaBacklundLattice`, `𝔮 = e₂`, `H = 0`), proving unconditional non-vacuity of Theorem 2.10
(`backlundLattice_discreteSpecialIsothermic`) and Corollary 3.1
(`cmc_discrete_from_bianchi_lattice`) from `arXiv:2603.21870`.

See `Papers.arxiv_2603_21870.WitnessesLattice2D` for the 2D shifted round cylinder `ℕ²`
Bäcklund lattice witness (`cylBacklundLattice`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section SharedLatticeHelpers

private def bilinCLM41 : PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (pseudoMetric 3 0 u).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp }

private abbrev End41Lat := PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0

private def wedgeCLM41Lat :
    PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0 →L[ℝ] End41Lat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ ((pseudoMetric 3 0).wedgeSkewEndo
            (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w)).toContinuousLinearMap
          map_add' := fun _ _ ↦ by ext y; simp [mul_add, map_add]
          map_smul' := fun _ _ ↦ by ext y; simp [Algebra.mul_smul_comm, map_smul] }
      map_add' := fun _ _ ↦ by
        ext w y; simp [add_mul, map_add, LinearMap.coe_toContinuousLinearMap']
      map_smul' := fun _ _ ↦ by
        ext w y; simp [Algebra.smul_mul_assoc, map_smul, LinearMap.coe_toContinuousLinearMap'] }

private theorem wedgeCLM41Lat_apply (u w y : PseudoEuclideanSpace 3 0) :
    wedgeCLM41Lat u w y =
      (pseudoMetric 3 0).wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) y := by
  simp [wedgeCLM41Lat, LinearMap.coe_toContinuousLinearMap']

/-- Translates a smooth `1`-form on a normed space `E` by a constant vector `v₀`. -/
def shiftForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm 𝓘(ℝ, E) E F 1) (v₀ : E) : SmoothForm 𝓘(ℝ, E) E F 1 where
  val x := α.1 (x + v₀)
  property := IsSmoothForm.mem_smoothBundleForms <| isSmoothForm_modelSpace_iff.2 <|
    (isSmoothForm_modelSpace_iff.1 α.isSmoothForm).comp (contDiff_id.add contDiff_const)

/-- Pointwise evaluation of a translated smooth `1`-form. -/
@[simp] theorem shiftForm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm 𝓘(ℝ, E) E F 1) (v₀ x : E) : (shiftForm α v₀).1 x = α.1 (x + v₀) := by rfl

/-- Translation preserves closedness of smooth `1`-forms on a normed space `E`. -/
theorem shiftForm_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm 𝓘(ℝ, E) E F 1) (hα : α.IsClosed) (v₀ : E) : (shiftForm α v₀).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero] at hα ⊢; intro x
  rw [mextDeriv_eq_extDeriv]; refine ContinuousAlternatingMap.ext fun vw ↦ ?_
  have hvw : vw = ![vw 0, vw 1] := funext fun i ↦ by fin_cases i <;> rfl
  let f : E → E [⋀^Fin 1]→L[ℝ] F := fun y ↦ α.1 y
  rw [hvw]; change extDeriv (fun y : E ↦ f (y + v₀)) x ![vw 0, vw 1] = 0
  rw [TauCeti.extDeriv_apply_pair, fderiv_comp_add_right v₀, ← TauCeti.extDeriv_apply_pair]
  have hx := hα (x + v₀); rw [mextDeriv_eq_extDeriv] at hx
  exact congrArg (fun τ : E [⋀^Fin 2]→L[ℝ] F ↦ τ ![vw 0, vw 1]) hx

/-- Translates a smooth isothermic surface on a normed space `E` by a constant vector `v₀`. -/
def shiftSurface {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B 𝓘(ℝ, E) E) (v₀ : E) :
    SmoothIsothermicSurface B 𝓘(ℝ, E) E where
  f x := S.f (x + v₀)
  null_line x := S.null_line (x + v₀)
  lift x := S.lift (x + v₀)
  lift_mem x := S.lift_mem (x + v₀)
  lift_ne_zero x := S.lift_ne_zero (x + v₀)
  lift_smooth := S.lift_smooth.comp (contDiff_id.add contDiff_const).contMDiff
  etaWedge x := S.etaWedge (x + v₀)
  etaWedge_mem x w := S.etaWedge_mem (x + v₀) w
  eta := shiftForm S.eta v₀
  eta_eq_wedgeSkewEndo x w y := S.eta_eq_wedgeSkewEndo (x + v₀) w y
  eta_ne_zero h := S.eta_pt_ne_zero (0 + v₀)
    (by have h0 : (shiftForm S.eta v₀).1 0 = 0 := by rw [h]; rfl
        exact h0)
  eta_pt_ne_zero x := S.eta_pt_ne_zero (x + v₀)
  eta_closed := shiftForm_isClosed S.eta S.eta_closed v₀

/-- Null-line map of a translated smooth isothermic surface. -/
@[simp] theorem shiftSurface_f {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B 𝓘(ℝ, E) E) (v₀ x : E) :
    (shiftSurface S v₀).f x = S.f (x + v₀) := by rfl

/-- Smooth lift of a translated smooth isothermic surface. -/
@[simp] theorem shiftSurface_lift {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B 𝓘(ℝ, E) E) (v₀ x : E) :
    (shiftSurface S v₀).lift x = S.lift (x + v₀) := by rfl

/-- Retraction `1`-form of a translated smooth isothermic surface. -/
@[simp] theorem shiftSurface_eta {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B 𝓘(ℝ, E) E) (v₀ : E) :
    (shiftSurface S v₀).eta = shiftForm S.eta v₀ := by rfl

/-- Translates a polynomial conserved quantity along a domain translation `v₀`. -/
def shiftCQ {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : SmoothIsothermicSurface B 𝓘(ℝ, E) E} {d : ℕ}
    (p : PolynomialConservedQuantity 𝓘(ℝ, E) E S.eta d) (v₀ : E) :
    PolynomialConservedQuantity 𝓘(ℝ, E) E (shiftSurface S v₀).eta d where
  coeff ι x := p.coeff ι (x + v₀)
  coeff_smooth ι := (p.coeff_smooth ι).comp
    ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun y : E ↦ y + v₀)).contMDiff.mdifferentiable
      (by simp))
  parallel t x w := by
    simp only [assocConn_apply]
    let g : E → V := fun y ↦ ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι y
    have hmv : mvfderiv 𝓘(ℝ, E) (fun y ↦ g (y + v₀)) x w = mvfderiv 𝓘(ℝ, E) g (x + v₀) w := by
      rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv]
      exact congrArg (fun L : E →L[ℝ] V ↦ L w) (fderiv_comp_add_right v₀)
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ g (y + v₀)) x w + _ = 0
    rw [hmv]; exact p.parallel t (x + v₀) w

/-- Coefficient evaluation of a translated polynomial conserved quantity. -/
@[simp] theorem shiftCQ_coeff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : SmoothIsothermicSurface B 𝓘(ℝ, E) E} {d : ℕ}
    (p : PolynomialConservedQuantity 𝓘(ℝ, E) E S.eta d) (v₀ : E) (ι : Fin (d + 1)) (x : E) :
    (shiftCQ p v₀).coeff ι x = p.coeff ι (x + v₀) := by rfl

/-- Pointwise derivative-and-form term entering the Lorentz-boost gauge compatibility check. -/
def boostTerm {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (y v v' dv dv' : V) (c₁ c₂ : ℝ) (E : V) : V :=
  c₁ • (B y dv' • v + B y v' • dv) + c₂ • (B y dv • v' + B y v • dv') + E

/-- Scalar homogeneity of `boostTerm` in the derivative and form-value arguments. -/
theorem boostTerm_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (y v v' dv dv' E : V) (c₁ c₂ r : ℝ) :
    boostTerm B y v v' (r • dv) (r • dv') c₁ c₂ (r • E) =
      r • boostTerm B y v v' dv dv' c₁ c₂ E := by
  simp only [boostTerm, map_smul, smul_eq_mul]; module

/-- Linearity of `boostTerm` under a linear combination of two directional derivatives. -/
theorem boostTerm_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (y v v' u₁ u₂ w₁ w₂ E₁ E₂ : V) (c₁ c₂ q₁ q₂ : ℝ) :
    boostTerm B y v v' (q₁ • u₁ + q₂ • w₁) (q₁ • u₂ + q₂ • w₂) c₁ c₂ (q₁ • E₁ - q₂ • E₂) =
      q₁ • boostTerm B y v v' u₁ u₂ c₁ c₂ E₁ + q₂ • boostTerm B y v v' w₁ w₂ c₁ c₂ (-E₂) := by
  simp only [boostTerm, map_add, map_smul, smul_eq_mul]; module

private theorem lorentzBoostInv_fderiv_constDen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v v' s : E → PseudoEuclideanSpace 3 0}
    {dv dv' ds : E →L[ℝ] PseudoEuclideanSpace 3 0} {x : E}
    (hv : HasFDerivAt v dv x) (hv' : HasFDerivAt v' dv' x) (hs : HasFDerivAt s ds x)
    (c₁ c₂ : ℝ) (w : E) :
    fderiv ℝ (fun z ↦ s z + (c₁ * pseudoMetric 3 0 (s z) (v' z)) • v z +
        (c₂ * pseudoMetric 3 0 (s z) (v z)) • v' z) x w =
      (ds w + (c₁ * pseudoMetric 3 0 (ds w) (v' x)) • v x +
        (c₂ * pseudoMetric 3 0 (ds w) (v x)) • v' x) +
      (c₁ • (pseudoMetric 3 0 (s x) (dv' w) • v x + pseudoMetric 3 0 (s x) (v' x) • dv w) +
       c₂ • (pseudoMetric 3 0 (s x) (dv w) • v' x + pseudoMetric 3 0 (s x) (v x) • dv' w)) := by
  have htot := (hs.add (((bilinCLM41.hasFDerivAt.comp x hs).clm_apply hv').const_mul c₁ |>.smul
    hv)).add (((bilinCLM41.hasFDerivAt.comp x hs).clm_apply hv).const_mul c₂ |>.smul hv')
  change fderiv ℝ (s + (fun y ↦ c₁ * ((⇑bilinCLM41 ∘ s) y) (v' y)) • v +
      (fun y ↦ c₂ * ((⇑bilinCLM41 ∘ s) y) (v y)) • v') x w = _
  rw [htot.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  change ds w + ((c₁ * pseudoMetric 3 0 (s x) (v' x)) • dv w +
      (c₁ * (pseudoMetric 3 0 (s x) (dv' w) + pseudoMetric 3 0 (ds w) (v' x))) • v x) +
    ((c₂ * pseudoMetric 3 0 (s x) (v x)) • dv' w +
      (c₂ * (pseudoMetric 3 0 (s x) (dv w) + pseudoMetric 3 0 (ds w) (v x))) • v' x) = _
  module

private theorem lin_add_cancel {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] V)
    {u u' a b c d : V} (hu : u = u') (h1 : L u' = d) (h2 : L (a + b) = c) :
    L (u + a + b) = d + c := by
  rw [hu, add_assoc, L.map_add, h1, h2]

/-- Reduces Lorentz-boost gauge compatibility of two smooth isothermic surfaces with constant
lift pairing `⟨S.lift z, S'.lift z⟩ = d` to a pointwise identity in terms of `boostTerm`. -/
theorem gauge_compat_of_constDen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S S' : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, E) E) {d μ : ℝ} (hμ : μ ≠ 0)
    (hden : ∀ z : E, pseudoMetric 3 0 (S.lift z) (S'.lift z) = d)
    (hno : ∀ z : E, (pseudoMetric 3 0).NotOrthoLines (S.f z) (S'.f z))
    (dv dv' : E → (E →L[ℝ] PseudoEuclideanSpace 3 0))
    (hv_fd : ∀ x : E, HasFDerivAt S.lift (dv x) x) (hv'_fd : ∀ x : E, HasFDerivAt S'.lift (dv' x) x)
    (hpt : ∀ (t : ℝ), t ≠ μ → ∀ (x : E) (w : TangentSpace 𝓘(ℝ, E) x)
      (y : PseudoEuclideanSpace 3 0),
      let q : E := w
      (pseudoMetric 3 0).lorentzBoost (S.f x) (S'.f x) (1 - t / μ)
        (boostTerm (pseudoMetric 3 0) y (S.lift x) (S'.lift x) (dv x q) (dv' x q)
          (((1 - t / μ) - 1) / d) (((1 - t / μ)⁻¹ - 1) / d)
          (t • S.eta.1 x ![w] ((pseudoMetric 3 0).lorentzBoost (S.f x) (S'.f x) (1 - t / μ)⁻¹ y))) =
        t • S'.eta.1 x ![w] y)
    (t : ℝ) (ht : t ≠ μ) (st : E → PseudoEuclideanSpace 3 0)
    (hst : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, PseudoEuclideanSpace 3 0) st) :
    let G : E → (PseudoEuclideanSpace 3 0 ≃ₗ[ℝ] PseudoEuclideanSpace 3 0) := fun x ↦
      lorentzBoostEquiv (pseudoMetric 3 0) (pseudoMetric_isSymm 3 0) (S.null_line x)
        (S'.null_line x) (hno x) (1 -
          t / μ) (sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm))
    gaugeAct G (assocConn S.eta t) st = assocConn S'.eta t st := by
  intro G; funext x w; let qw : E := w
  have hlam : 1 - t / μ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
  have hinv_pt (z : E) (y : PseudoEuclideanSpace 3 0) :
      (pseudoMetric 3 0).lorentzBoost (S.f z) (S'.f z) (1 - t / μ)⁻¹ y =
        y + (((1 - t / μ) - 1) / d * pseudoMetric 3 0 y (S'.lift z)) • S.lift z +
          (((1 - t / μ)⁻¹ - 1) / d * pseudoMetric 3 0 y (S.lift z)) • S'.lift z := by
    rw [(pseudoMetric 3 0).lorentzBoost_apply_of_reps (S.lift_mem z) (S.lift_ne_zero z)
      (S'.lift_mem z) (S'.lift_ne_zero z), hden z, inv_inv]
    simp only [mul_div_assoc, div_mul_eq_mul_div]
  have hinv_fn : (fun z ↦ (G z).symm (st z)) =
      fun z ↦ st z + (((1 - t / μ) - 1) / d * pseudoMetric 3 0 (st z) (S'.lift z)) • S.lift z +
        (((1 - t / μ)⁻¹ - 1) / d * pseudoMetric 3 0 (st z) (S.lift z)) • S'.lift z :=
    funext fun z ↦ (lorentzBoostEquiv_symm_apply (st z)).trans (hinv_pt z (st z))
  have hfd := lorentzBoostInv_fderiv_constDen (hv_fd x) (hv'_fd x)
    (hst x).differentiableAt.hasFDerivAt (((1 - t / μ) - 1) / d) (((1 - t / μ)⁻¹ - 1) / d) qw
  have hid := LinearMap.congr_fun ((pseudoMetric 3 0).lorentzBoost_comp (pseudoMetric_isSymm 3 0)
    (S.null_line x) (S'.null_line x) (hno x) hlam (inv_ne_zero hlam)) (fderiv ℝ st x qw)
  rw [mul_inv_cancel₀ hlam, (pseudoMetric 3 0).lorentzBoost_one] at hid
  have hmvf (g : E → PseudoEuclideanSpace 3 0) : mvfderiv 𝓘(ℝ, E) g x w = fderiv ℝ g x qw := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [gaugeAct_apply, lorentzBoostEquiv_apply, assocConn_apply, assocConn_apply, hinv_fn,
    lorentzBoostEquiv_symm_apply, hmvf, hmvf, hfd]
  exact lin_add_cancel _ (hinv_pt x (fderiv ℝ st x qw)).symm hid (hpt t ht x w (st x))

/-- Pointwise Lorentz-boost gauge identity along a shift direction where `v' - v` is proportional
to `dv + dv'`. -/
theorem lorentzBoost_shift_gauge_pointwise {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {L L' : Projectivization ℝ V}
    {v v' dv dv' : V} (hv : v ∈ L.submodule) (hv0 : v ≠ 0) (hv' : v' ∈ L'.submodule)
    (hv'0 : v' ≠ 0) (hvv : B v v = 0) (hv'v' : B v' v' = 0) {a κ t : ℝ} (ha : a ≠ 0)
    (hκ : κ ≠ 0) (hvv' : B v v' = -(a ^ 2 / 2)) (hv_dv : B v dv = 0) (hv'_dv' : B v' dv' = 0)
    (hv'_dv : B v' dv = a) (hv_dv' : B v dv' = -a) (hdiff : v' - v = (a / 2) • (dv + dv'))
    (ht : t ≠ -(2 / (κ * a ^ 2))) (y : V) :
    let lam := 1 - t / -(2 / (κ * a ^ 2))
    B.lorentzBoost L L' lam (boostTerm B y v v' dv dv' ((lam - 1) / -(a ^ 2 / 2))
      ((lam⁻¹ - 1) / -(a ^ 2 / 2)) ((t * κ) • B.wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ dv) (B.lorentzBoost L L' lam⁻¹ y))) =
      (t * κ) • B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ v' * ExteriorAlgebra.ι ℝ dv') y := by
  intro lam; set c₁ := (lam - 1) / -(a ^ 2 / 2); set c₂ := (lam⁻¹ - 1) / -(a ^ 2 / 2)
  have hμ : -(2 / (κ * a ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero two_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 ha)))
  have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
  have hlam_eq : lam = 1 + κ * a ^ 2 * t / 2 := by simp only [lam]; field_simp [ha, hκ]; ring
  have hc₁ : c₁ = -(κ * t) := by simp only [c₁, hlam_eq]; field_simp [ha]; ring
  have hc₂ : c₂ = κ * t * lam⁻¹ := by
    simp only [c₂]; rw [show lam⁻¹ - 1 = -(κ * a ^ 2 * t / 2) * lam⁻¹ by
      field_simp [hlam]; rw [hlam_eq]; ring]; field_simp [ha, hlam]
  have hno : B.NotOrthoLines L L' := (B.notOrthoLines_iff_of_mem hv hv0 hv' hv'0).mpr
    (by rw [hvv']; exact neg_ne_zero.mpr (by positivity))
  have hGv := B.lorentzBoost_apply_left ((B.isNullLine_iff_of_mem hv hv0).mpr hvv) hno hv lam
  have hGv' :=
    B.lorentzBoost_apply_right hB ((B.isNullLine_iff_of_mem hv' hv'0).mpr hv'v') hno hv' lam
  have hGdv : B.lorentzBoost L L' lam dv = dv + (2 / a * (1 - lam⁻¹)) • v := by
    rw [B.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam dv, hvv', hB.eq dv v', hv'_dv,
      hB.eq dv v, hv_dv, zero_div, mul_zero, zero_smul, add_zero]; congr 2; field_simp [ha]; ring
  have hGdv' : B.lorentzBoost L L' lam dv' = dv' + (2 / a * (lam - 1)) • v' := by
    rw [B.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam dv', hvv', hB.eq dv' v', hv'_dv',
      hB.eq dv' v, hv_dv', zero_div, mul_zero, zero_smul, add_zero]; congr 2; field_simp [ha]
  have hGinv_y : B.lorentzBoost L L' lam⁻¹ y = y + (c₁ * B y v') • v + (c₂ * B y v) • v' := by
    rw [B.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam⁻¹ y, hvv', inv_inv]; simp only [c₁,
      c₂]; ring_nf
  have hBGinv_v : B (B.lorentzBoost L L' lam⁻¹ y) v = lam⁻¹ * B y v := by
    rw [hGinv_y]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hvv, hB.eq v' v, hvv', mul_zero, add_zero, hc₂]
    field_simp [hlam]; rw [hlam_eq]; ring
  have hBGinv_dv : B (B.lorentzBoost L L' lam⁻¹ y) dv = B y dv + a * c₂ * B y v := by
    rw [hGinv_y]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hv_dv, hv'_dv]; ring
  have hdv_eq : dv = (2 / a) • (v' - v) - dv' := by
    have h1 := congrArg ((2 / a) • ·) hdiff
    rw [smul_smul, show (2 / a) * (a / 2) = 1 by field_simp [ha], one_smul] at h1
    exact eq_sub_of_add_eq h1.symm
  have hBy_dv : B y dv = (2 / a) * (B y v' - B y v) - B y dv' := by
    rw [hdv_eq]; simp only [map_sub, map_smul, smul_eq_mul]
  dsimp only [boostTerm]
  rw [LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    hBGinv_v, hBGinv_dv]; simp only [map_add, map_sub, map_smul, hGv, hGv', hGdv, hGdv']
  rw [hBy_dv, hdv_eq, hc₁, hc₂]; set p := B y v; set q := B y v'; set r := B y dv'
  have hcv : -(κ * t) * r * lam⁻¹ + -(κ * t) * q * (2 / a * (1 - lam⁻¹)) - -(κ * t) * q * (2 / a) -
      t * κ * ((2 / a * (q - p) - r + a * (κ * t * lam⁻¹) * p) * lam⁻¹) +
      t * κ * (lam⁻¹ * p * (2 / a * (1 - lam⁻¹))) - t * κ * (lam⁻¹ * p * (2 / a)) = 0 := by
    field_simp [ha, hlam]; rw [hlam_eq]; ring
  have hcv' : -(κ * t) * q * (2 / a) + κ * t * lam⁻¹ * (2 / a * (q - p) - r) * lam +
      κ * t * lam⁻¹ * p * (2 / a * (lam - 1)) + t * κ * (lam⁻¹ * p * (2 / a)) = -(t * κ * r) := by
    field_simp [ha, hlam]; ring
  calc _ = (-(κ * t) * r * lam⁻¹ + -(κ * t) * q * (2 / a * (1 - lam⁻¹)) - -(κ * t) * q * (2 / a) -
              t * κ * ((2 / a * (q - p) - r + a * (κ * t * lam⁻¹) * p) * lam⁻¹) +
              t * κ * (lam⁻¹ * p * (2 / a * (1 - lam⁻¹))) - t * κ * (lam⁻¹ * p * (2 / a))) • v +
            (-(κ * t) * q * (2 / a) + κ * t * lam⁻¹ * (2 / a * (q - p) - r) * lam +
              κ * t * lam⁻¹ * p * (2 / a * (lam - 1)) + t * κ * (lam⁻¹ * p * (2 / a))) • v' +
            (-(-(κ * t) * q) + κ * t * lam⁻¹ * p - t * κ * (lam⁻¹ * p)) • dv' := by module
    _ = (t * κ) • (q • dv' - r • v') := by rw [hcv, hcv', zero_smul, zero_add]; ring_nf; module

/-- Pointwise Lorentz-boost gauge identity along a direction orthogonal to both shifted lifts. -/
theorem lorentzBoost_ortho_gauge_pointwise {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {L L' : Projectivization ℝ V}
    {v v' du : V} (hv : v ∈ L.submodule) (hv0 : v ≠ 0) (hv' : v' ∈ L'.submodule)
    (hv'0 : v' ≠ 0) (hvv : B v v = 0) (hv'v' : B v' v' = 0) {b t : ℝ} (hb : b ≠ 0)
    (hvv' : B v v' = -(b ^ 2 / 2)) (hv_du : B v du = 0) (hv'_du : B v' du = 0)
    (ht : t ≠ 4 / b ^ 2) (y : V) :
    let lam := 1 - t / (4 / b ^ 2)
    B.lorentzBoost L L' lam (boostTerm B y v v' du du ((lam - 1) / -(b ^ 2 / 2))
      ((lam⁻¹ - 1) / -(b ^ 2 / 2)) ((t / 2) • B.wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ du) (B.lorentzBoost L L' lam⁻¹ y))) =
      (t / 2) • B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ v' * ExteriorAlgebra.ι ℝ du) y := by
  intro lam; set c₁ := (lam - 1) / -(b ^ 2 / 2); set c₂ := (lam⁻¹ - 1) / -(b ^ 2 / 2)
  have hμ : (4 : ℝ) / b ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
  have hlam_eq : lam = 1 - b ^ 2 * t / 4 := by simp only [lam]; field_simp [hb]
  have hc₁ : c₁ = t / 2 := by simp only [c₁, hlam_eq]; field_simp [hb]; ring
  have hc₂ : c₂ = -(t / 2) * lam⁻¹ := by
    simp only [c₂]; rw [show lam⁻¹ - 1 = (b ^ 2 * t / 4) * lam⁻¹ by
      field_simp [hlam]; rw [hlam_eq]; ring]; field_simp [hb, hlam]; ring
  have hno : B.NotOrthoLines L L' := (B.notOrthoLines_iff_of_mem hv hv0 hv' hv'0).mpr
    (by rw [hvv']; exact neg_ne_zero.mpr (by positivity))
  have hGv := B.lorentzBoost_apply_left ((B.isNullLine_iff_of_mem hv hv0).mpr hvv) hno hv lam
  have hGv' :=
    B.lorentzBoost_apply_right hB ((B.isNullLine_iff_of_mem hv' hv'0).mpr hv'v') hno hv' lam
  have hGdu : B.lorentzBoost L L' lam du = du := by
    rw [B.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam du, hB.eq du v', hv'_du, hB.eq du v, hv_du]
    simp
  have hGinv_y : B.lorentzBoost L L' lam⁻¹ y = y + (c₁ * B y v') • v + (c₂ * B y v) • v' := by
    rw [B.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam⁻¹ y, hvv', inv_inv]; simp only [c₁,
      c₂]; ring_nf
  have hBGinv_v : B (B.lorentzBoost L L' lam⁻¹ y) v = lam⁻¹ * B y v := by
    rw [hGinv_y]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hvv, hB.eq v' v, hvv', mul_zero, add_zero, hc₂]
    field_simp [hlam]; rw [hlam_eq]; ring
  have hBGinv_du : B (B.lorentzBoost L L' lam⁻¹ y) du = B y du := by
    rw [hGinv_y]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hv_du, hv'_du, mul_zero, add_zero]
  dsimp only [boostTerm]
  rw [LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    hBGinv_v, hBGinv_du]; simp only [map_add, map_sub, map_smul, hGv, hGv', hGdu, hc₁, hc₂]
  have h1 : -(t / 2) * lam⁻¹ * B y du * lam = -(t / 2 * B y du) := by field_simp [hlam]
  calc _ = (-(t / 2) * lam⁻¹ * B y du * lam) • v' + (t / 2 * B y v') • du := by module
    _ = (t / 2) • (B y v' • du - B y du • v') := by rw [h1]; module

/-- Bianchi permutability image condition for four shifted null lines with quadratic pairing
`B vᵢ vⱼ = -(a²/2)`, `B vᵢ vₗ = -(b²/2)`, `B vⱼ vₗ = -((b - a)²/2)`: the Lorentz boost
`Γ_{Lᵢ}^{Lⱼ}(1 - (c / b²) / (c / a²))` maps `Lₗ.rep` into `Lₖ.submodule`. -/
theorem bianchi_shift_perm_k {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {Lᵢ Lⱼ Lₗ Lₖ : Projectivization ℝ V} {vᵢ vⱼ vₗ vₖ : V}
    (hvi : vᵢ ∈ Lᵢ.submodule) (hvi0 : vᵢ ≠ 0) (hvj : vⱼ ∈ Lⱼ.submodule) (hvj0 : vⱼ ≠ 0)
    (hvl : vₗ ∈ Lₗ.submodule) (hvl0 : vₗ ≠ 0) (hvk : vₖ ∈ Lₖ.submodule)
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab_add : a + b ≠ 0) (hc : c ≠ 0)
    (hij_val : B vᵢ vⱼ = -(a ^ 2 / 2)) (hil_val : B vᵢ vₗ = -(b ^ 2 / 2))
    (hjl_val : B vⱼ vₗ = -((b - a) ^ 2 / 2))
    (hcomb : (b + a) • vₗ + (b - a) • vᵢ - (b + a) • vⱼ = (b - a) • vₖ) :
    B.lorentzBoost Lᵢ Lⱼ (1 - (c / b ^ 2) / (c / a ^ 2)) Lₗ.rep ∈ Lₖ.submodule := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba_add : b + a ≠ 0 := by rwa [add_comm]
  have hba2 : b ^ 2 - a ^ 2 ≠ 0 := by
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]; exact mul_ne_zero hba hba_add
  have hTvl : B.lorentzBoost Lᵢ Lⱼ (1 - (c / b ^ 2) / (c / a ^ 2)) vₗ =
      ((b - a) / (b + a)) • vₖ := by
    rw [B.lorentzBoost_apply_of_reps hvi hvi0 hvj hvj0 _ vₗ, hij_val, hB.eq vₗ vⱼ,
      hjl_val, hB.eq vₗ vᵢ, hil_val]
    have hratio : 1 - (c / b ^ 2) / (c / a ^ 2) = (b ^ 2 - a ^ 2) / b ^ 2 := by
      field_simp [ha, hb, hc]
    rw [show ((1 - (c / b ^ 2) / (c / a ^ 2))⁻¹ - 1) * (-((b - a) ^ 2 / 2) / -(a ^ 2 / 2)) =
        (b - a) / (b + a) by rw [hratio]; field_simp [ha, hb, hba, hba_add, hba2]; ring,
      show ((1 - (c / b ^ 2) / (c / a ^ 2)) - 1) * (-(b ^ 2 / 2) / -(a ^ 2 / 2)) = -1 by
        rw [hratio]; field_simp [ha, hb]; ring]
    have h3 := congrArg ((b + a)⁻¹ • ·) hcomb
    simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hba_add, one_smul] at h3
    calc vₗ + ((b - a) / (b + a)) • vᵢ + (-1 : ℝ) • vⱼ
        = vₗ + ((b + a)⁻¹ * (b - a)) • vᵢ - vⱼ := by rw [div_eq_inv_mul]; module
      _ = ((b + a)⁻¹ * (b - a)) • vₖ := h3
      _ = ((b - a) / (b + a)) • vₖ := by rw [div_eq_inv_mul]
  have hsp : Lₗ.submodule = ℝ ∙ Lₗ.rep := by
    conv_lhs => rw [← Lₗ.mk_rep]; exact Projectivization.submodule_mk Lₗ.rep Lₗ.rep_ne_zero
  rcases Submodule.mem_span_singleton.mp (hsp ▸ hvl) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact hvl0 (by simpa using hr.symm)
  have hrep : Lₗ.rep = r⁻¹ • vₗ := by rw [← hr, inv_smul_smul₀ hr0]
  rw [hrep, map_smul, hTvl]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hvk)

/-- Assembles an `ℕ²`-indexed degree-`1` `BacklundLattice` from a 1-parameter shifted family
`s ↦ S s` with steps `1` (horizontal) and `2` (vertical) and compatible linear conserved
quantities `pCQ s`. -/
def mkBacklundShiftLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ → SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, E) E)
    (vL : E → ℝ → PseudoEuclideanSpace 3 0) (mHoriz mVert hc : ℝ) (hm_ne : mHoriz ≠ mVert)
    (hc_ne : hc ≠ 0) (hmH_eq : mHoriz = hc / (1 : ℝ) ^ 2) (hmV_eq : mVert = hc / (2 : ℝ) ^ 2)
    (hdH : ∀ s, IsDarbouxPair (pseudoMetric_isSymm 3 0) (S s) (S (s + 1)) mHoriz)
    (hdV : ∀ s, IsDarbouxPair (pseudoMetric_isSymm 3 0) (S s) (S (s + 2)) mVert)
    (hv_mem : ∀ s x, vL x s ∈ ((S s).f x).submodule) (hv_ne : ∀ x s, vL x s ≠ 0)
    (hv_inner : ∀ x s a, pseudoMetric 3 0 (vL x s) (vL x (s + a)) = -(a ^ 2 / 2))
    (hv_comb : ∀ x s, ((2 : ℝ) + 1) • vL x (s + 2) + ((2 : ℝ) - 1) • vL x s -
      ((2 : ℝ) + 1) • vL x (s + 1) = ((2 : ℝ) - 1) • vL x (s + 3))
    (pCQ : ∀ s, LinearConservedQuantity (S s).eta)
    (hp00 : ∀ x, ∃ ι, (pCQ ((0 : ℕ) + 2 * (0 : ℕ))).coeff ι x ≠ 0)
    (hp_ortho : ∀ s b, b ≠ 0 → ∀ x,
      pseudoMetric 3 0 ((pCQ s).eval (hc / b ^ 2) x) ((S (s + b)).f x).rep = 0)
    (hp_trans : ∀ s b, b ≠ 0 → ∀ t, t ≠ hc / b ^ 2 → ∀ x,
      (pCQ (s + b)).eval t x = (pseudoMetric 3 0).lorentzBoost ((S s).f x) ((S (s + b)).f x)
        (1 - t / (hc / b ^ 2)) ((pCQ s).eval t x)) :
    BacklundLattice (pseudoMetric_isSymm 3 0) 𝓘(ℝ, E) E 1 where
  base :=
    { S := fun m n ↦ S ((m : ℝ) + 2 * (n : ℝ))
      mHoriz := fun _ ↦ mHoriz
      mVert := fun _ ↦ mVert
      m_ne := fun _ _ ↦ hm_ne
      darboux_horiz := fun m n ↦ by
        rw [show ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) = ((m : ℝ) + 2 * (n : ℝ)) + 1 by push_cast; ring]
        exact hdH _
      darboux_vert := fun m n ↦ by
        rw [show (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = ((m : ℝ) + 2 * (n : ℝ)) + 2 by push_cast; ring]
        exact hdV _
      not_ortho_diag := fun m n x ↦ by
        set s := (m : ℝ) + 2 * (n : ℝ)
        have h1 : ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) = s + 1 := by push_cast; simp [s]; ring
        have h2 : (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 := by push_cast; simp [s]; ring
        rw [h1, h2]
        exact ((pseudoMetric 3 0).notOrthoLines_iff_of_mem
          (hv_mem (s + 1) x) (hv_ne x (s + 1)) (hv_mem (s + 2) x) (hv_ne x (s + 2))).mpr
          (by
            have h := hv_inner x (s + 1) 1
            rw [show s + 1 + 1 = s + 2 by ring] at h
            rw [h]; norm_num)
      perm_k := fun m n x ↦ by
        set s := (m : ℝ) + 2 * (n : ℝ)
        have h1 : ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) = s + 1 := by push_cast; simp [s]; ring
        have h2 : (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 := by push_cast; simp [s]; ring
        have h3 : ((m + 1 : ℕ) : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 3 := by push_cast; simp [s]; ring
        rw [h1, h2, h3, hmH_eq, hmV_eq]
        exact bianchi_shift_perm_k (pseudoMetric_isSymm 3 0)
          (hv_mem s x) (hv_ne x s) (hv_mem (s + 1) x) (hv_ne x (s + 1))
          (hv_mem (s + 2) x) (hv_ne x (s + 2)) (hv_mem (s + 3) x)
          (a := 1) (b := 2) (c := hc) one_ne_zero (by norm_num) (by norm_num) (by norm_num) hc_ne
          (hv_inner x s 1) (hv_inner x s 2)
          (by have h := hv_inner x (s + 1) 1; ring_nf at h ⊢; exact h)
          (hv_comb x s) }
  bdry :=
    { pRow := fun m ↦ pCQ ((m : ℝ) + 2 * (0 : ℕ))
      pCol := fun n ↦ pCQ ((0 : ℕ) + 2 * (n : ℝ))
      p_origin_eq := rfl
      p00_nonzero := hp00
      ortho_row := fun m x ↦ by
        have h := hp_ortho ((m : ℝ) + 2 * (0 : ℕ)) 1 one_ne_zero x
        rwa [show ((m : ℝ) + 2 * (0 : ℕ)) + 1 = ((m + 1 : ℕ) : ℝ) + 2 * (0 : ℕ) by push_cast; ring,
          ← hmH_eq] at h
      trans_row := fun m t ht x ↦ by
        have h := hp_trans ((m : ℝ) + 2 * (0 : ℕ)) 1 one_ne_zero t (by rwa [← hmH_eq]) x
        rwa [show ((m : ℝ) + 2 * (0 : ℕ)) + 1 = ((m + 1 : ℕ) : ℝ) + 2 * (0 : ℕ) by push_cast; ring,
          ← hmH_eq] at h
      ortho_col := fun n x ↦ by
        have h := hp_ortho ((0 : ℕ) + 2 * (n : ℝ)) 2 (by norm_num) x
        rwa [show ((0 : ℕ) + 2 * (n : ℝ)) + 2 = (0 : ℕ) + 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          ← hmV_eq] at h
      trans_col := fun n t ht x ↦ by
        have h := hp_trans ((0 : ℕ) + 2 * (n : ℝ)) 2 (by norm_num) t (by rwa [← hmV_eq]) x
        rwa [show ((0 : ℕ) + 2 * (n : ℝ)) + 2 = (0 : ℕ) + 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          ← hmV_eq] at h }

/-- Coefficient evaluation of the `(0, 0)` conserved quantity of a shifted Bäcklund lattice. -/
theorem mkBacklundShiftLattice_p_zero_zero_coeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : ℝ → SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, E) E}
    {vL : E → ℝ → PseudoEuclideanSpace 3 0} {mHoriz mVert hc : ℝ}
    {hm_ne : mHoriz ≠ mVert} {hc_ne : hc ≠ 0} {hmH_eq : mHoriz = hc / (1 : ℝ) ^ 2}
    {hmV_eq : mVert = hc / (2 : ℝ) ^ 2}
    {hdH : ∀ s, IsDarbouxPair (pseudoMetric_isSymm 3 0) (S s) (S (s + 1)) mHoriz}
    {hdV : ∀ s, IsDarbouxPair (pseudoMetric_isSymm 3 0) (S s) (S (s + 2)) mVert}
    {hv_mem : ∀ s x, vL x s ∈ ((S s).f x).submodule} {hv_ne : ∀ x s, vL x s ≠ 0}
    {hv_inner : ∀ x s a, pseudoMetric 3 0 (vL x s) (vL x (s + a)) = -(a ^ 2 / 2)}
    {hv_comb : ∀ x s, ((2 : ℝ) + 1) • vL x (s + 2) + ((2 : ℝ) - 1) • vL x s -
      ((2 : ℝ) + 1) • vL x (s + 1) = ((2 : ℝ) - 1) • vL x (s + 3)}
    {pCQ : ∀ s, LinearConservedQuantity (S s).eta}
    {hp00 : ∀ x, ∃ ι, (pCQ ((0 : ℕ) + 2 * (0 : ℕ))).coeff ι x ≠ 0}
    {hp_ortho : ∀ s b, b ≠ 0 → ∀ x,
      pseudoMetric 3 0 ((pCQ s).eval (hc / b ^ 2) x) ((S (s + b)).f x).rep = 0}
    {hp_trans : ∀ s b, b ≠ 0 → ∀ t, t ≠ hc / b ^ 2 → ∀ x,
      (pCQ (s + b)).eval t x = (pseudoMetric 3 0).lorentzBoost ((S s).f x) ((S (s + b)).f x)
        (1 - t / (hc / b ^ 2)) ((pCQ s).eval t x)} (ι : Fin 2) (x : E) :
    ((mkBacklundShiftLattice S vL mHoriz mVert hc hm_ne hc_ne hmH_eq hmV_eq hdH hdV hv_mem hv_ne
      hv_inner hv_comb pCQ hp00 hp_ortho hp_trans).p 0 0).coeff ι x =
      (pCQ ((0 : ℕ) + 2 * (0 : ℕ))).coeff ι x := by
  let L := mkBacklundShiftLattice S vL mHoriz mVert hc hm_ne hc_ne hmH_eq hmV_eq hdH hdV hv_mem
    hv_ne hv_inner hv_comb pCQ hp00 hp_ortho hp_trans
  have hp0 : L.p 0 0 = pCQ ((0 : ℕ) + 2 * (0 : ℕ)) := by
    change L.bdry.p 0 0 = _; exact L.bdry.p_zero_zero
  exact congrArg (fun q ↦ q.coeff ι x) hp0

end SharedLatticeHelpers

section ParabolaLattice

private def pVPlus : PseudoEuclideanSpace 3 0 := basis41 0 + basis41 4
private def pVMinus : PseudoEuclideanSpace 3 0 := basis41 0 - basis41 4
private def pLift (x : ℝ) : PseudoEuclideanSpace 3 0 :=
  pVMinus + x • basis41 1 - (x ^ 2 / 4) • pVPlus
private def pDeriv (x : ℝ) : PseudoEuclideanSpace 3 0 := basis41 1 - (x / 2) • pVPlus
private theorem pLift_null (x : ℝ) : pseudoMetric 3 0 (pLift x) (pLift x) = 0 := by
  simp [pLift, pVPlus, pVMinus, map_add, map_sub, map_smul]; ring
private theorem pLift_vPlus_inner (x : ℝ) : pseudoMetric 3 0 (pLift x) pVPlus = 2 := by
  simp [pLift, pVPlus, pVMinus, map_add, map_sub, map_smul]; norm_num
private theorem pLift_ne_zero (x : ℝ) : pLift x ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 0 · pVPlus) h
  rw [map_zero, pLift_vPlus_inner] at h0; norm_num at h0
private theorem pLift_pDeriv_ortho (x : ℝ) : pseudoMetric 3 0 (pLift x) (pDeriv x) = 0 := by
  simp [pLift, pDeriv, pVPlus, pVMinus, map_add, map_sub, map_smul]; ring
private theorem pLift_shift_inner (x a : ℝ) :
    pseudoMetric 3 0 (pLift x) (pLift (x + a)) = -(a ^ 2 / 2) := by
  simp [pLift, pVPlus, pVMinus, map_add, map_sub, map_smul]; ring
private theorem pLift_shift_deriv_inner (x a : ℝ) :
    pseudoMetric 3 0 (pLift (x + a)) (pDeriv x) = a := by
  simp [pLift, pDeriv, pVPlus, pVMinus, map_add, map_sub, map_smul]; ring
private theorem pLift_shift_sub (x a : ℝ) :
    pLift (x + a) - pLift x = (a / 2) • (pDeriv x + pDeriv (x + a)) := by
  simp only [pLift, pDeriv, smul_add, smul_sub, smul_smul]; module
private theorem pLift_shift_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ pLift (z + s)) (pDeriv (x + s)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ z + s) 1 x := (hasDerivAt_id x).add_const s
  have hpow : HasDerivAt (fun z : ℝ ↦ (z + s) ^ 2 / 4) ((x + s) / 2) x := by
    convert ((hlin.pow 2).div_const 4) using 1; ring
  exact (((hasDerivAt_const x pVMinus).add (hlin.smul_const (basis41 1))).sub
    (hpow.smul_const pVPlus)).congr_deriv (by simp only [pDeriv, zero_add, one_smul])
private def pEndo (x : ℝ) : End41Lat := wedgeCLM41Lat (pLift x) (pDeriv x)
private theorem pEndo_contDiff : ContDiff ℝ ∞ pEndo :=
  (wedgeCLM41Lat.contDiff.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).sub
    (((contDiff_id.pow 2).div_const 4).smul contDiff_const))).clm_apply
    (contDiff_const.sub ((contDiff_id.div_const 2).smul contDiff_const))
private theorem pEndo_ne_zero (x : ℝ) : pEndo x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T : End41Lat ↦ T pVPlus) h
  simp only [pEndo, wedgeCLM41Lat_apply, zero_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
    at h0
  rw [show pseudoMetric 3 0 pVPlus (pDeriv x) = 0 by simp [pDeriv, pVPlus, map_add], zero_smul,
    sub_zero, (pseudoMetric_isSymm 3 0).eq pVPlus (pLift x), pLift_vPlus_inner] at h0
  have h1 := congrArg (pseudoMetric 3 0 (basis41 1)) h0
  simp [pDeriv, pVPlus, map_add, map_smul] at h1

private def pBaseSurface : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ) ℝ where
  f x := Projectivization.mk ℝ (pLift x) (pLift_ne_zero x)
  null_line x := ((pseudoMetric 3 0).isNullLine_iff_of_mem (mem_mk_submodule _ (pLift_ne_zero x))
    (pLift_ne_zero x)).mpr (pLift_null x)
  lift := pLift
  lift_mem x := mem_mk_submodule _ (pLift_ne_zero x)
  lift_ne_zero := pLift_ne_zero
  lift_smooth := ((contDiff_const.add (contDiff_id.smul contDiff_const)).sub
    (((contDiff_id.pow 2).div_const 4).smul contDiff_const) : ContDiff ℝ ∞ pLift).contMDiff
  etaWedge x :=
    { toFun := fun u ↦ let r : ℝ := u
        r • (ExteriorAlgebra.ι ℝ (pLift x) * ExteriorAlgebra.ι ℝ (pDeriv x))
      map_add' := fun a b ↦ by
        let ra : ℝ := a; let rb : ℝ := b
        change (ra + rb) • _ = ra • _ + rb • _; exact add_smul ra rb _
      map_smul' := fun c a ↦ by
        let ra : ℝ := a; change (c * ra) • _ = c • (ra • _); exact mul_smul c ra _ }
  etaWedge_mem x u := by
    let r : ℝ := u; rw [inWedgePerp_iff]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨pLift x,
      mem_mk_submodule _ (pLift_ne_zero x), pDeriv x, fun z hz ↦ ?_, rfl⟩)
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩; simp [pLift_pDeriv_ortho]
  eta := oneFormOnReal pEndo pEndo_contDiff
  eta_eq_wedgeSkewEndo x u y := by
    let r : ℝ := u; rw [oneFormOnReal_apply]
    change r • pEndo x y = ((pseudoMetric 3 0).wedgeSkewEndo
      (r • (ExteriorAlgebra.ι ℝ (pLift x) * ExteriorAlgebra.ι ℝ (pDeriv x)))) y
    simp [pEndo, wedgeCLM41Lat_apply, map_smul]
  eta_ne_zero h := pEndo_ne_zero 0 (by
    let u1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have h0 : (oneFormOnReal pEndo pEndo_contDiff).1 0 ![u1] = 0 := by rw [h]; rfl
    rw [oneFormOnReal_apply] at h0; change (1 : ℝ) • pEndo 0 = 0 at h0; rwa [one_smul] at h0)
  eta_pt_ne_zero x h := pEndo_ne_zero x (by
    let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
    have h0 : (oneFormOnReal pEndo pEndo_contDiff).1 x ![u1] = 0 := by rw [h]; rfl
    rw [oneFormOnReal_apply] at h0; change (1 : ℝ) • pEndo x = 0 at h0; rwa [one_smul] at h0)
  eta_closed := (oneFormOnReal pEndo pEndo_contDiff).isClosed_of_finrank_le (by simp)

/-- Shifted smooth conformal parabola surface `σ_s(x) = σ(x + s)` in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`. -/
def parabolaShiftSurface (s : ℝ) : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ) ℝ :=
  shiftSurface pBaseSurface s

private theorem parabolaShift_lift (s : ℝ) :
    (parabolaShiftSurface s).lift = fun x ↦ pLift (x + s) := by rfl

private theorem parabolaShift_lift_apply (s x : ℝ) :
    (parabolaShiftSurface s).lift x = pLift (x + s) := by rfl

private theorem parabolaShift_eta_apply (s x r : ℝ) (y : PseudoEuclideanSpace 3 0) :
    (parabolaShiftSurface s).eta.1 x ![r] y = r • (pseudoMetric 3 0).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (pLift (x + s)) * ExteriorAlgebra.ι ℝ (pDeriv (x + s))) y := by
  let u' : TangentSpace 𝓘(ℝ, ℝ) (x + s) := r
  change (oneFormOnReal pEndo pEndo_contDiff).1 (x + s) ![u'] y = _
  rw [oneFormOnReal_apply]; exact congrArg (r • ·) (wedgeCLM41Lat_apply _ _ _)

private theorem parabolaShift_parallel (s a : ℝ) (ha : a ≠ 0) (x : ℝ)
    (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    assocConn (parabolaShiftSurface s).eta (-(2 / a ^ 2))
      (parabolaShiftSurface (s + a)).lift x u ∈ ((parabolaShiftSurface (s + a)).f x).submodule := by
  let ru : ℝ := u
  rw [assocConn_apply, parabolaShift_lift,
    mvfderiv_real_of_hasDerivAt (pLift_shift_hasDerivAt (s + a) x) u]
  change ru • pDeriv (x + (s + a)) + (-(2 / a ^ 2)) •
      (parabolaShiftSurface s).eta.1 x ![ru] (pLift (x + (s + a))) ∈ _
  rw [parabolaShift_eta_apply, show x + (s + a) = x + s + a by ring,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    (pseudoMetric_isSymm 3 0).eq (pLift (x + s + a)) (pLift (x + s)),
    pLift_shift_inner, pLift_shift_deriv_inner]
  have hcomb : ru • pDeriv (x + s + a) + (-(2 / a ^ 2)) •
      (ru • (-(a ^ 2 / 2) • pDeriv (x + s) - a • pLift (x + s))) =
      (ru * (2 / a)) • pLift (x + s + a) := by
    rw [eq_add_of_sub_eq' (pLift_shift_sub (x + s) a)]; simp only [smul_add, smul_sub, smul_smul]
    rw [show -(2 / a ^ 2) * (ru * -(a ^ 2 / 2)) = ru by field_simp [ha],
      show -(2 / a ^ 2) * (ru * a) = -(ru * (2 / a)) by field_simp [ha],
      show (ru * (2 / a)) * (a / 2) = ru by field_simp [ha]]; module
  rw [hcomb, show x + s + a = x + (s + a) by ring]
  exact Submodule.smul_mem _ _ ((parabolaShiftSurface (s + a)).lift_mem x)

/-- Any two shifted parabola surfaces `σ_s` and `σ_{s + a}` (`a ≠ 0`) form a Darboux pair with
spectral parameter `μ = -(2 / a ^ 2)`. -/
theorem parabolaShift_darboux (s a : ℝ) (ha : a ≠ 0) :
    IsDarbouxPair (pseudoMetric_isSymm 3 0) (parabolaShiftSurface s)
      (parabolaShiftSurface (s + a)) (-(2 / a ^ 2)) := by
  have hμ : -(2 / a ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 ha))
  have hden (z : ℝ) : pseudoMetric 3 0 ((parabolaShiftSurface s).lift z)
      ((parabolaShiftSurface (s + a)).lift z) = -(a ^ 2 / 2) := by
    rw [parabolaShift_lift_apply, parabolaShift_lift_apply, show z + (s + a) = z + s + a by ring,
      pLift_shift_inner]
  have hno (z : ℝ) : (pseudoMetric 3 0).NotOrthoLines
      ((parabolaShiftSurface s).f z) ((parabolaShiftSurface (s + a)).f z) :=
    ((pseudoMetric 3 0).notOrthoLines_iff_of_mem ((parabolaShiftSurface s).lift_mem z)
      ((parabolaShiftSurface s).lift_ne_zero z) ((parabolaShiftSurface (s + a)).lift_mem z)
      ((parabolaShiftSurface (s + a)).lift_ne_zero z)).mpr
      (by rw [hden z]; exact neg_ne_zero.mpr (by positivity))
  refine ⟨hμ, hno, parabolaShift_parallel s a ha,
    gauge_compat_of_constDen (parabolaShiftSurface s) (parabolaShiftSurface (s + a)) hμ hden hno
      (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (pDeriv (x + s)))
      (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (pDeriv (x + (s + a))))
      (fun x ↦ by rw [parabolaShift_lift]; exact (pLift_shift_hasDerivAt s x).hasFDerivAt)
      (fun x ↦ by rw [parabolaShift_lift]; exact (pLift_shift_hasDerivAt (s + a) x).hasFDerivAt)
      ?_⟩
  intro t ht x w y; dsimp only; let r : ℝ := w
  have hmem1 : pLift (x + s) ∈ ((parabolaShiftSurface s).f x).submodule :=
    (parabolaShiftSurface s).lift_mem x
  have hmem2 : pLift (x + s + a) ∈ ((parabolaShiftSurface (s + a)).f x).submodule := by
    rw [show x + s + a = x + (s + a) by ring]; exact (parabolaShiftSurface (s + a)).lift_mem x
  have hpt := lorentzBoost_shift_gauge_pointwise (pseudoMetric_isSymm 3 0)
    hmem1 (pLift_ne_zero _) hmem2 (pLift_ne_zero _)
    (pLift_null _) (pLift_null _) ha one_ne_zero (pLift_shift_inner (x + s) a)
    (pLift_pDeriv_ortho _) (pLift_pDeriv_ortho _) (pLift_shift_deriv_inner (x + s) a)
    (by have h := pLift_shift_deriv_inner (x + s +
      a) (-a); simpa only [add_neg_cancel_right] using h)
    (pLift_shift_sub (x + s) a) (by simpa only [one_mul] using ht) y
  dsimp only at hpt; rw [show -(2 / (1 * a ^ 2)) = -(2 / a ^ 2) by ring] at hpt
  have hdv1 : (ContinuousLinearMap.toSpanSingleton ℝ (pDeriv (x + (s + a)))) w =
      r • pDeriv (x + s + a) := by
    change r • pDeriv (x + (s + a)) = _; rw [show x + (s + a) = x + s + a by ring]
  have heta1 := parabolaShift_eta_apply s x r ((pseudoMetric 3 0).lorentzBoost
    ((parabolaShiftSurface s).f x) ((parabolaShiftSurface (s + a)).f x) (1 - t / -(2 / a ^ 2))⁻¹ y)
  have heta2 : (parabolaShiftSurface (s + a)).eta.1 x ![w] y = r • (pseudoMetric 3 0).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (pLift (x + s + a)) * ExteriorAlgebra.ι ℝ (pDeriv (x + s + a))) y := by
    rw [show x + s + a = x + (s + a) by ring]; exact parabolaShift_eta_apply (s + a) x r y
  rw [hdv1, show (ContinuousLinearMap.toSpanSingleton ℝ (pDeriv (x + s))) w =
      r • pDeriv (x + s) from rfl, heta1, heta2, parabolaShift_lift_apply, parabolaShift_lift_apply,
    show x + (s + a) = x + s + a by ring,
    show t • r • (pseudoMetric 3 0).wedgeSkewEndo _ _ =
      r • (t * 1) • (pseudoMetric 3 0).wedgeSkewEndo _ _ by rw [mul_one, smul_comm],
    boostTerm_smul, LinearMap.map_smul, hpt]; module

private def parabolaConstLinearCQ (s : ℝ) :
    LinearConservedQuantity (parabolaShiftSurface s).eta where
  coeff ι _ := if ι = 0 then basis41 2 else basis41 3
  coeff_smooth ι := by fin_cases ι <;> exact mdifferentiable_const
  parallel t x u := by
    let ru : ℝ := u
    have hsum : (fun _ : ℝ ↦ ∑ ι : Fin 2, (t ^ ι.1) • (if ι = 0 then basis41 2 else basis41 3)) =
        fun _ ↦ basis41 2 + t • basis41 3 := funext fun _ ↦ by simp [Fin.sum_univ_two]
    have hderiv : mvfderiv 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ basis41 2 + t • basis41 3) x u = 0 := by
      simp [mvfderiv, mfderiv_const]
    have hortho (k : Fin 5) (hk : k = 2 ∨ k = 3) :
        (parabolaShiftSurface s).eta.1 x ![ru] (basis41 k) = 0 := by
      rw [parabolaShift_eta_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
      rcases hk with rfl | rfl <;>
        simp [pLift, pDeriv, pVPlus, pVMinus, map_add, map_sub, map_smul]
    simp only [assocConn_apply]; rw [hsum, hderiv, zero_add, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, ↓reduceIte, Fin.val_one, pow_one,
      Fin.reduceEq, map_add, map_smul]
    change t • ((parabolaShiftSurface s).eta.1 x ![ru] (basis41 2) +
      t • (parabolaShiftSurface s).eta.1 x ![ru] (basis41 3)) = 0
    rw [hortho 2 (Or.inl rfl), hortho 3 (Or.inr rfl), smul_zero, add_zero, smul_zero]

private theorem parabolaConstLinearCQ_trans (s₁ s₂ lam t x : ℝ) :
    (parabolaConstLinearCQ s₂).eval t x =
      (pseudoMetric 3 0).lorentzBoost ((parabolaShiftSurface s₁).f x)
        ((parabolaShiftSurface s₂).f x) lam ((parabolaConstLinearCQ s₁).eval t x) := by
  have hperp (s' : ℝ) (v : PseudoEuclideanSpace 3 0)
      (hv : v ∈ ((parabolaShiftSurface s').f x).submodule) :
      pseudoMetric 3 0 (basis41 2 + t • basis41 3) v = 0 := by
    rw [show (parabolaShiftSurface s').f x = Projectivization.mk ℝ (pLift (x + s'))
      (pLift_ne_zero _) from rfl, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨r, rfl⟩; simp [pLift, pVPlus, pVMinus, map_add, map_sub, map_smul]
  have heval (s' : ℝ) : (parabolaConstLinearCQ s').eval t x = basis41 2 + t • basis41 3 := by
    simp [PolynomialConservedQuantity.eval_apply, Fin.sum_univ_two, parabolaConstLinearCQ]
  rw [heval, heval]
  exact ((pseudoMetric 3 0).lorentzBoost_apply_perp (hperp s₁) (hperp s₂) lam).symm

/-- Concrete `ℕ²` Bäcklund lattice of shifted parabola surfaces in `ℝ^{4,1}` with constant linear
conserved quantity `p(t) = e₂ + t • e₃` (minimal surface in `H³`). -/
def parabolaBacklundLattice : BacklundLattice (pseudoMetric_isSymm 3 0) 𝓘(ℝ, ℝ) ℝ 1 :=
  mkBacklundShiftLattice parabolaShiftSurface (fun x s ↦ pLift (x + s)) (-2) (-(1 / 2)) (-2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s ↦ by simpa only [show -(2 / (1 : ℝ) ^ 2) = -2 by norm_num] using
      parabolaShift_darboux s 1 one_ne_zero)
    (fun s ↦ by simpa only [show -(2 / (2 : ℝ) ^ 2) = -(1 / 2) by norm_num] using
      parabolaShift_darboux s 2 (by norm_num))
    (fun s x ↦ (parabolaShiftSurface s).lift_mem x) (fun x s ↦ pLift_ne_zero (x + s))
    (fun x s a ↦ by simpa only [add_assoc] using pLift_shift_inner (x + s) a)
    (fun x s ↦ by simp only [pLift, smul_add, smul_sub, smul_smul]; module)
    parabolaConstLinearCQ
    (fun _ ↦ ⟨0, fun h ↦ by
      have h0 := congrArg (pseudoMetric 3 0 (basis41 2)) h
      dsimp [parabolaConstLinearCQ] at h0; simp at h0⟩)
    (fun s b _ x ↦ by
      obtain ⟨r, _, hr⟩ := mk_rep_mem (pLift (x + (s + b))) (pLift_ne_zero _)
      change pseudoMetric 3 0 (∑ ι : Fin 2, _ • _) (Projectivization.mk ℝ _ _).rep = 0
      rw [hr, Fin.sum_univ_two]
      simp [parabolaConstLinearCQ, pLift, pVPlus, pVMinus, map_add, map_sub, map_smul])
    (fun s b _ t _ x ↦ parabolaConstLinearCQ_trans s (s + b) _ t x)

/-- Non-vacuity witness of `backlundLattice_discreteSpecialIsothermic` on the 1D shifted
parabola `ℕ²` Bäcklund lattice. -/
theorem parabolaBacklundLattice_specialIsothermic_witness (x : ℝ) :
    IsDiscreteSpecialIsothermic (pseudoMetric 3 0) natQuadGrid
      (parabolaBacklundLattice.sampleSurface x) 1 :=
  backlundLattice_discreteSpecialIsothermic parabolaBacklundLattice x

/-- Non-vacuity witness of `cmc_discrete_from_bianchi_lattice` on the 1D shifted parabola `ℕ²`
Bäcklund lattice (`𝔮 = e₂`, `H = 0`). -/
theorem parabolaBacklundLattice_cmc_witness (x : ℝ) :
    IsDiscreteCMCSurface (parabolaBacklundLattice.sampleSurface x) (basis41 2) 0 := by
  refine cmc_discrete_from_bianchi_lattice parabolaBacklundLattice (basis41 2)
    (fun h ↦ by have h0 := congrArg (pseudoMetric 3 0 (basis41 2)) h; simp at h0) 0 (fun y ↦ ?_) x
  have hp0 : parabolaBacklundLattice.p 0 0 = parabolaConstLinearCQ ((0 : ℕ) + 2 * (0 : ℕ)) := by
    change parabolaBacklundLattice.bdry.p 0 0 = _; exact parabolaBacklundLattice.bdry.p_zero_zero
  rw [hp0]; exact ⟨rfl, by simp [parabolaConstLinearCQ], by simp [parabolaConstLinearCQ]⟩

end ParabolaLattice

end Papers.arxiv_2603_21870
