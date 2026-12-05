module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Moreno-Insertis, E. R. Priest, D.
   Nóbrega-Siverio, "The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian
   Solutions", arXiv:2604.25013 (v1), https://arxiv.org/abs/2604.25013v1, DOI:
   https://doi.org/10.1051/0004-6361/202659489. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Foundations for 1D Cartesian Ambipolar Diffusion

Core definitions, characteristic timescales, multi-fluid drift identities, diffusive flux, 1D
ambipolar-Ohmic induction PDE predicate, and 3D-to-1D Cartesian vector-field curl reduction for
`arXiv:2604.25013v1` (reusing `Real.signedCbrt` from `PaperLib.Analysis.Real.CardanoCubic`).

## Main declarations

- `Papers.arxiv_2604_25013.ambipolarCoeff`, `Papers.arxiv_2604_25013.ohmicTimescale`,
  `Papers.arxiv_2604_25013.ambipolarTimescale`, `Papers.arxiv_2604_25013.advectiveTimescale`,
  `Papers.arxiv_2604_25013.parkerRatioSq`: physical diffusivity and timescale parameters.
- `Papers.arxiv_2604_25013.driftSpeed1D`, `Papers.arxiv_2604_25013.ionDrift_from_neutralSlip`,
  `Papers.arxiv_2604_25013.driftSpeed1D_eq_deriv_half_sq`: multi-fluid ion and neutral drift
  relations.
- `Papers.arxiv_2604_25013.diffusiveFlux`, `Papers.arxiv_2604_25013.stationaryFlux`,
  `Papers.arxiv_2604_25013.IsAmbipolarOhmicSol`: total diffusive flux and pointwise 1D
  ambipolar-Ohmic diffusion PDE.
- `Papers.arxiv_2604_25013.planarField3D`, `Papers.arxiv_2604_25013.vecCurl_planarField3D`,
  `Papers.arxiv_2604_25013.induction_3D_to_1D`: reduction of the 3D MHD induction operator to the
  1D Cartesian ambipolar-Ohmic operator.

## Source correspondence

- `ambipolar_diffusion_accepted.tex`, Sections 1, 2, 2.2, and 6.2 (`arXiv:2604.25013v1`):
  Eqs. (2), (4)--(5), (7)--(9), (11)--(12), (15), (23), and (49).

## Formalization Notes

None in the definitions of this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25013

open Real Filter Set
open IncompressibleNavierStokes EuclideanSpace
open scoped RealInnerProductSpace Topology

/-! ### Physical parameters and characteristic timescales -/

/-- Ambipolar diffusion coefficient $\chi_a = \frac{1}{\mu_0} (\rho_n / \rho)^2
\frac{1}{n_e m_{in} \nu_{in}}$. -/
def ambipolarCoeff (μ₀ ρₙ ρ nₑ m_in ν_in : ℝ) : ℝ :=
  (1 / μ₀) * (ρₙ / ρ) ^ 2 * (1 / (nₑ * m_in * ν_in))

theorem ambipolarCoeff_def (μ₀ ρₙ ρ nₑ m_in ν_in : ℝ) :
    ambipolarCoeff μ₀ ρₙ ρ nₑ m_in ν_in =
      (1 / μ₀) * (ρₙ / ρ) ^ 2 * (1 / (nₑ * m_in * ν_in)) := by rfl

/-- Positivity of `ambipolarCoeff` under physical positivity of parameters. -/
theorem ambipolarCoeff_pos {μ₀ ρₙ ρ nₑ m_in ν_in : ℝ}
    (hμ : 0 < μ₀) (hρₙ : 0 < ρₙ) (hρ : 0 < ρ) (hn : 0 < nₑ) (hm : 0 < m_in) (hν : 0 < ν_in) :
    0 < ambipolarCoeff μ₀ ρₙ ρ nₑ m_in ν_in := by
  rw [ambipolarCoeff_def]; positivity

/-- Ohmic diffusion timescale $\tau_d = L_0^2 / \eta$. -/
def ohmicTimescale (L₀ η : ℝ) : ℝ := L₀ ^ 2 / η

theorem ohmicTimescale_def (L₀ η : ℝ) : ohmicTimescale L₀ η = L₀ ^ 2 / η := by rfl

/-- Ambipolar diffusion timescale $\tau_a = L_0^2 / (\chi_a B_0^2)$. -/
def ambipolarTimescale (L₀ χ_a B₀ : ℝ) : ℝ := L₀ ^ 2 / (χ_a * B₀ ^ 2)

theorem ambipolarTimescale_def (L₀ χ_a B₀ : ℝ) :
    ambipolarTimescale L₀ χ_a B₀ = L₀ ^ 2 / (χ_a * B₀ ^ 2) := by rfl

/-- Advective timescale $\tau_0 = L_0 / v_0$. -/
def advectiveTimescale (L₀ v₀ : ℝ) : ℝ := L₀ / v₀

theorem advectiveTimescale_def (L₀ v₀ : ℝ) : advectiveTimescale L₀ v₀ = L₀ / v₀ := by rfl

/-- Dimensionless ratio $q^2 = \chi_a B_0^2 / \eta$ comparing ambipolar and Ohmic diffusion. -/
def parkerRatioSq (χ_a B₀ η : ℝ) : ℝ := χ_a * B₀ ^ 2 / η

theorem parkerRatioSq_def (χ_a B₀ η : ℝ) : parkerRatioSq χ_a B₀ η = χ_a * B₀ ^ 2 / η := by rfl

/-- Equivalence $q^2 = \tau_d / \tau_a$. -/
theorem parkerRatioSq_eq_timescale_ratio {L₀ χ_a B₀ η : ℝ}
    (hL : L₀ ≠ 0) (hχ : χ_a ≠ 0) (hB : B₀ ≠ 0) (hη : η ≠ 0) :
    parkerRatioSq χ_a B₀ η = ohmicTimescale L₀ η / ambipolarTimescale L₀ χ_a B₀ := by
  rw [parkerRatioSq_def, ohmicTimescale_def, ambipolarTimescale_def]
  field_simp [hL, hχ, hB, hη]

/-! ### Multi-fluid drift speeds (Eqs. 2 and 49) -/

/-- Relative drift speeds of ions and neutrals with respect to the center-of-mass velocity
`v = (ρ_i v_i + ρ_n v_n) / ρ` when `ρ = ρ_i + ρ_n`. -/
theorem ionDrift_from_neutralSlip {ρ_i ρ_n ρ v_i v_n : ℝ}
    (hρ : ρ = ρ_i + ρ_n) (hρ_ne : ρ ≠ 0) (hρn_ne : ρ_n ≠ 0) :
    let v := (ρ_i * v_i + ρ_n * v_n) / ρ
    v_i - v = (ρ_n / ρ) * (v_i - v_n) ∧ v_n - v = -(ρ_i / ρ_n) * (v_i - v) := by
  intro v
  have hsum : ρ_i + ρ_n ≠ 0 := hρ ▸ hρ_ne
  have h1 : v_i - v = (ρ_n / ρ) * (v_i - v_n) := by
    dsimp [v]; rw [hρ]; field_simp [hsum]; ring
  have h2 : v_n - v = -(ρ_i / ρ_n) * (v_i - v) := by
    rw [h1]; dsimp [v]; rw [hρ]; field_simp [hsum, hρn_ne]; ring
  exact ⟨h1, h2⟩

/-- 1D ion-bulk drift speed $v_i - v = -\chi_a B \, \partial_x B$. -/
def driftSpeed1D (χ_a : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ := -χ_a * B x * deriv B x

theorem driftSpeed1D_def (χ_a : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    driftSpeed1D χ_a B x = -χ_a * B x * deriv B x := by rfl

/-- Derivation of $v_i - v = -\mu_0 \chi_a \partial_x (B^2 / (2 \mu_0))$ whenever `B` is
differentiable at `x` and `μ₀ ≠ 0`. -/
theorem driftSpeed1D_eq_deriv_half_sq {μ₀ χ_a : ℝ} (hμ : μ₀ ≠ 0) {B : ℝ → ℝ} {x : ℝ}
    (hB : DifferentiableAt ℝ B x) :
    HasDerivAt (fun y ↦ -μ₀ * χ_a * (B y ^ 2 / (2 * μ₀))) (driftSpeed1D χ_a B x) x := by
  have hsq : HasDerivAt (fun y ↦ B y ^ 2) (2 * B x * deriv B x) x := by
    refine ((hB.hasDerivAt.mul hB.hasDerivAt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [sq])
  refine ((hsq.div_const (2 * μ₀)).const_mul (-μ₀ * χ_a)).congr_deriv ?_
  rw [driftSpeed1D_def]
  field_simp [hμ]

/-! ### Total diffusive flux and 1D ambipolar-Ohmic induction PDE -/

/-- Total (Ohmic plus ambipolar) 1D magnetic diffusive flux
$F_d(x, t) = -(\eta + \chi_a B(x, t)^2)\, \partial_x B(x, t)$. -/
def diffusiveFlux (η χ_a : ℝ) (B : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(η + χ_a * B x t ^ 2) * deriv (fun y ↦ B y t) x

theorem diffusiveFlux_def (η χ_a : ℝ) (B : ℝ → ℝ → ℝ) (x t : ℝ) :
    diffusiveFlux η χ_a B x t = -(η + χ_a * B x t ^ 2) * deriv (fun y ↦ B y t) x := by rfl

/-- Purely ambipolar ($\eta = 0$) diffusive flux $F_d = -\chi_a B^2 \partial_x B$. -/
theorem diffusiveFlux_pure (χ_a : ℝ) (B : ℝ → ℝ → ℝ) (x t : ℝ) :
    diffusiveFlux 0 χ_a B x t = -(χ_a * B x t ^ 2) * deriv (fun y ↦ B y t) x := by
  simp [diffusiveFlux_def]

/-- Stationary 1D total diffusive flux $F_d(x) = -(\eta + \chi_a B(x)^2)\, B'(x)$. -/
def stationaryFlux (η χ_a : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(η + χ_a * B x ^ 2) * deriv B x

theorem stationaryFlux_def (η χ_a : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    stationaryFlux η χ_a B x = -(η + χ_a * B x ^ 2) * deriv B x := by rfl

/-- Purely ambipolar ($\eta = 0$) stationary diffusive flux $F_d = -\chi_a B^2 B'$. -/
theorem stationaryFlux_pure (χ_a : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    stationaryFlux 0 χ_a B x = -(χ_a * B x ^ 2) * deriv B x := by
  simp [stationaryFlux_def]

/-- Pointwise classical solution to the 1D Cartesian ambipolar-Ohmic diffusion PDE
$\partial_t B = -\partial_x F_d$ on a spacetime set `U : Set (ℝ × ℝ)`. Requiring
`DifferentiableAt ℝ (fun y ↦ B y t) x` prevents spurious satisfaction by step discontinuities via
totalized `deriv = 0` inside `diffusiveFlux`. -/
def IsAmbipolarOhmicSol (η χ_a : ℝ) (B : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ U →
    let bt := deriv (fun s ↦ B x s) t
    DifferentiableAt ℝ (fun y ↦ B y t) x ∧
      HasDerivAt (fun s ↦ B x s) bt t ∧
      HasDerivAt (fun y ↦ diffusiveFlux η χ_a B y t) (-bt) x

theorem isAmbipolarOhmicSol_iff (η χ_a : ℝ) (B : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsAmbipolarOhmicSol η χ_a B U ↔
      ∀ x t, (x, t) ∈ U →
        let bt := deriv (fun s ↦ B x s) t
        DifferentiableAt ℝ (fun y ↦ B y t) x ∧
          HasDerivAt (fun s ↦ B x s) bt t ∧
          HasDerivAt (fun y ↦ diffusiveFlux η χ_a B y t) (-bt) x := Iff.rfl

/-- Equivalence between conservation form and expanded diffusion form when `B(·, t)` is
twice differentiable at `x`:
$\partial_t B = \eta \partial_{xx} B + \chi_a (B^2 \partial_{xx} B + 2 B (\partial_x B)^2)$. -/
theorem isAmbipolarOhmicSol_expanded {η χ_a : ℝ} {B : ℝ → ℝ → ℝ} {x t bt bx bxx : ℝ}
    (hx : HasDerivAt (fun y ↦ B y t) bx x)
    (hxx : HasDerivAt (fun y ↦ deriv (fun z ↦ B z t) y) bxx x) :
    HasDerivAt (fun y ↦ diffusiveFlux η χ_a B y t) (-bt) x ↔
      bt = (η + χ_a * B x t ^ 2) * bxx + 2 * χ_a * B x t * bx ^ 2 := by
  have hflux : HasDerivAt (fun y ↦ diffusiveFlux η χ_a B y t)
      (-((2 * χ_a * B x t * bx) * bx + (η + χ_a * B x t ^ 2) * bxx)) x := by
    have hc : HasDerivAt (fun y ↦ -(η + χ_a * B y t ^ 2)) (-(2 * χ_a * B x t * bx)) x := by
      have hsq : HasDerivAt (fun y ↦ B y t ^ 2) (2 * B x t * bx) x := by
        refine ((hx.mul hx).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [sq])
      exact ((hsq.const_mul χ_a).const_add η).neg |>.congr_deriv (by ring)
    have hmul := hc.mul hxx
    refine hmul.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · rw [hx.deriv]; ring
    · exact Eventually.of_forall fun y ↦ by simp [diffusiveFlux_def]
  constructor
  · intro h
    have heq := h.unique hflux
    linarith
  · intro hbt
    refine hflux.congr_deriv ?_
    linarith

/-! ### 3D-to-1D MHD induction operator reduction (Eq. 5 to Eq. 9) -/

/-- Embedding of a 1D planar magnetic field $B(x)\,\hat{\mathbf{y}}$ into 3D Euclidean space
`Vec3 = EuclideanSpace ℝ (Fin 3)` as $p \mapsto (0, B(p_0), 0)$. -/
def planarField3D (B : ℝ → ℝ) (p : Vec3) : Vec3 :=
  WithLp.toLp 2 ![0, B (p 0), 0]

@[simp]
theorem planarField3D_apply_zero (B : ℝ → ℝ) (p : Vec3) : planarField3D B p 0 = 0 := by rfl

@[simp]
theorem planarField3D_apply_one (B : ℝ → ℝ) (p : Vec3) : planarField3D B p 1 = B (p 0) := by rfl

@[simp]
theorem planarField3D_apply_two (B : ℝ → ℝ) (p : Vec3) : planarField3D B p 2 = 0 := by rfl

private lemma fderiv_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {p : Vec3}
    (hf : HasDerivAt f f' (p 0)) (j : Fin 3) :
    fderiv ℝ (fun y : Vec3 ↦ f (y 0)) p (single j 1) =
      if j = 0 then f' else 0 := by
  have hproj : HasFDerivAt (fun y : Vec3 ↦ y 0) (proj 0 : Vec3 →L[ℝ] ℝ) p :=
    (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hcomp := hf.hasFDerivAt.comp p hproj
  change (fderiv ℝ (f ∘ fun y : Vec3 ↦ y 0) p) (single j 1) = if j = 0 then f' else 0
  rw [hcomp.fderiv]
  fin_cases j <;> simp

/-- Divergence-free identity $\nabla \cdot (B(x)\,\hat{\mathbf{y}}) = 0$ in 3D Euclidean space. -/
theorem spatialDiv_planarField3D {B : ℝ → ℝ} {p : Vec3} (hB : DifferentiableAt ℝ B (p 0)) :
    spatialDiv (planarField3D B) p = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have h0 : (fun y : Vec3 ↦ planarField3D B y 0) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h2 : (fun y : Vec3 ↦ planarField3D B y 2) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h1 : fderiv ℝ (fun y : Vec3 ↦ planarField3D B y 1) p (single 1 1) = 0 := by
    simpa [planarField3D_apply_one] using fderiv_comp_coord0 hB.hasDerivAt 1
  rw [h0, h2, h1]; simp

/-- Curl of a 1D planar magnetic field:
$\nabla \times (B(x)\,\hat{\mathbf{y}}) = B'(x)\,\hat{\mathbf{z}}$. -/
theorem vecCurl_planarField3D {B : ℝ → ℝ} {p : Vec3} (hB : DifferentiableAt ℝ B (p 0)) :
    vecCurl (planarField3D B) p = WithLp.toLp 2 ![0, 0, deriv B (p 0)] := by
  ext m
  rw [vecCurl_apply]
  have h0 : (fun y : Vec3 ↦ planarField3D B y 0) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h2 : (fun y : Vec3 ↦ planarField3D B y 2) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h10 := fderiv_comp_coord0 hB.hasDerivAt 0
  have h12 := fderiv_comp_coord0 hB.hasDerivAt 2
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · rw [curlIndexPair_zero]; dsimp only
    rw [h2]; simp [planarField3D_apply_one, h12]
  · rw [curlIndexPair_one]; dsimp only
    rw [h0, h2]; simp
  · rw [curlIndexPair_two]; dsimp only
    rw [h0]; simp [planarField3D_apply_one, h10]

/-- Orthogonality of magnetic field and current density in 1D planar geometry:
$\mathbf{B} \cdot (\nabla \times \mathbf{B}) = 0$, so
$(\nabla \times \mathbf{B})_\perp = \nabla \times \mathbf{B}$. -/
theorem inner_planarField3D_vecCurl {B : ℝ → ℝ} {p : Vec3} (hB : DifferentiableAt ℝ B (p 0)) :
    ⟪planarField3D B p, vecCurl (planarField3D B) p⟫ = 0 := by
  rw [vecCurl_planarField3D hB, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  simp [planarField3D]

/-- Reduction of the 3D MHD diffusive induction term
$\nabla \times [-\eta (\nabla \times \mathbf{B}) - \chi_a B^2 (\nabla \times \mathbf{B})]$ to
$-\partial_x F_d(x)\,\hat{\mathbf{y}}$ for $\mathbf{B}(x,y,z) = (0, B(x), 0)$. -/
theorem induction_3D_to_1D {η χ_a : ℝ} {B : ℝ → ℝ} {p : Vec3}
    (hB : ∀ᶠ x in 𝓝 (p 0), DifferentiableAt ℝ B x)
    (hflux : DifferentiableAt ℝ (stationaryFlux η χ_a B) (p 0)) :
    vecCurl (fun q ↦ -(η + χ_a * ‖planarField3D B q‖ ^ 2) • vecCurl (planarField3D B) q) p =
      WithLp.toLp 2 ![0, -(deriv (stationaryFlux η χ_a B) (p 0)), 0] := by
  have hnorm : ∀ q : Vec3, ‖planarField3D B q‖ ^ 2 = B (q 0) ^ 2 := fun q ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [planarField3D]
  have hev : (fun q : Vec3 ↦
      -(η + χ_a * ‖planarField3D B q‖ ^ 2) • vecCurl (planarField3D B) q) =ᶠ[𝓝 p]
      fun q ↦ WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)] := by
    have hq0 : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ B (q 0) :=
      (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.continuousAt.tendsto.eventually hB
    filter_upwards [hq0] with q hBq
    ext m
    rw [PiLp.smul_apply, smul_eq_mul, vecCurl_planarField3D hBq, hnorm q]
    fin_cases m <;> simp [stationaryFlux_def]
  have hcurl : vecCurl (fun q ↦
      -(η + χ_a * ‖planarField3D B q‖ ^ 2) • vecCurl (planarField3D B) q) p =
      vecCurl (fun q ↦ WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)]) p := by
    ext m
    simp only [vecCurl_apply]
    have hm1 : (fun q ↦ (-(η + χ_a * ‖planarField3D B q‖ ^ 2) • vecCurl (planarField3D B) q)
        (curlIndexPair m).1) =ᶠ[𝓝 p]
        fun q ↦ (WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)] : Vec3)
          (curlIndexPair m).1 :=
      hev.mono fun q hq ↦ congrArg (fun v : Vec3 ↦ v (curlIndexPair m).1) hq
    have hm2 : (fun q ↦ (-(η + χ_a * ‖planarField3D B q‖ ^ 2) • vecCurl (planarField3D B) q)
        (curlIndexPair m).2) =ᶠ[𝓝 p]
        fun q ↦ (WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)] : Vec3)
          (curlIndexPair m).2 :=
      hev.mono fun q hq ↦ congrArg (fun v : Vec3 ↦ v (curlIndexPair m).2) hq
    rw [hm1.fderiv_eq, hm2.fderiv_eq]
  rw [hcurl]
  ext m
  rw [vecCurl_apply]
  have h0 : (fun q : Vec3 ↦ (WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)] : Vec3) 0) =
      fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h1 : (fun q : Vec3 ↦ (WithLp.toLp 2 ![0, 0, stationaryFlux η χ_a B (q 0)] : Vec3) 1) =
      fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h21 := fderiv_comp_coord0 hflux.hasDerivAt 1
  have h20 := fderiv_comp_coord0 hflux.hasDerivAt 0
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · rw [curlIndexPair_zero]; dsimp only
    rw [h1]; simp [h21]
  · rw [curlIndexPair_one]; dsimp only
    rw [h0]; simp [h20]
  · rw [curlIndexPair_two]; dsimp only
    rw [h0, h1]; simp

end Papers.arxiv_2604_25013
