module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Hernández, "Completeness of the
   Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials",
   arXiv:2605.21791 (v1), https://arxiv.org/abs/2605.21791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.HilbertBasis
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_21791.RadialLaguerre

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Three-Dimensional Klein--Gordon Oscillator: PDE, Orthonormality, and Completeness

Formalizes Section 3 (`\label{sec:3D}`) of `arXiv:2605.21791v1` under standard Lean axioms:

* **Cartesian representation & PDE**: `kgoRadialPolyFactor`, `kgoSolidHarmonic`,
  `kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic`, `contDiffOn_kgoEigenfun3D_compl_zero`,
  `laplacian_kgoSolidHarmonic`, `fderiv_kgoSolidHarmonic_apply_self`, `kgoEigenfun3D_pde`
  (`\eqref{eq:KGO-3D-expanded}`).
* **`L²(ℝ³; ℂ)` & orthonormality**: `memLp_kgoEigenfun3D`, `kgoEigenfun3DLp`,
  `coeFn_kgoEigenfun3DLp`, `integral_kgoEigenfun3D_mul` (`\eqref{eq:full-orthonorm-3D}`),
  `KGO3DIndex`, `inner_kgoEigenfun3DLp`, `orthonormal_kgoEigenfun3DLp`, `norm_kgoEigenfun3DLp`.
* **Completeness & Hilbert basis**: `orthogonal_span_kgoEigenfun3DLp_eq_bot`, `kgoHilbertBasis3D`,
  `hasSum_kgoEigenfun3DLp_expansion`, `tsum_inner_mul_inner_kgoEigenfun3DLp`,
  `tsum_norm_sq_inner_kgoEigenfun3DLp`, `summable_norm_sq_inner_kgoEigenfun3DLp`.
* **Closure, polar delta, & `𝓢'(ℝ³, ℂ)`**: `tsum_integral_kgoEigenfun3D_closure`,
  `tsum_integral_kgoEigenfun3D_closure_iterated` (`\eqref{eq:full-closure-3D}`),
  `kgoEigenfun3D_closure_schwartz`, `delta_3D_polar_decomp` (`\eqref{eq:delta-3D-decomp}`),
  `delta_3D_polar_decomp_of_ne_zero`, `hasSum_kgoEigenfun3DLp_temperedDistribution`,
  `tendsto_sum_kgoEigenfun3DLp_temperedDistribution`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian Real SchwartzMap

namespace Papers.arxiv_2605_21791

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Smooth Cartesian Representation and 3D KGO PDE -/

/-- Smooth radial-polynomial factor `C e^{-λ² s / 2} L_{n_r}^{(ℓ + 1/2)}(λ² s)` evaluated at
`s = ‖x‖²` when writing `Ψ_{n_r, ℓ, m}(x)` as a product with the Cartesian solid harmonic. -/
def kgoRadialPolyFactor (m ω : ℝ) (n_r ℓ : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (Nat.factorial n_r : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
    Real.exp (-(lambda m ω) ^ 2 * s / 2) *
    (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * s)

/-- Definitional unfolding of `kgoRadialPolyFactor`. -/
theorem kgoRadialPolyFactor_def (m ω : ℝ) (n_r ℓ : ℕ) (s : ℝ) :
    kgoRadialPolyFactor m ω n_r ℓ s =
      Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (Nat.factorial n_r : ℝ) /
          Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
        Real.exp (-(lambda m ω) ^ 2 * s / 2) *
        (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * s) := by
  unfold kgoRadialPolyFactor; rfl

/-- Cartesian solid harmonic `r^ℓ Y_ℓ^m(r̂)` on `ℝ³` defined by evaluating
`SphericalHarmonic.solidHarmonicPoly3D ℓ m_mag`. -/
def kgoSolidHarmonic (ℓ : ℕ) (m_mag : ℤ) (x : E3) : ℂ :=
  MvPolynomial.eval (fun i ↦ (x i : ℂ)) (SphericalHarmonic.solidHarmonicPoly3D ℓ m_mag)

/-- Definitional unfolding of `kgoSolidHarmonic`. -/
theorem kgoSolidHarmonic_def (ℓ : ℕ) (m_mag : ℤ) (x : E3) :
    kgoSolidHarmonic ℓ m_mag x =
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (SphericalHarmonic.solidHarmonicPoly3D ℓ m_mag) := by
  unfold kgoSolidHarmonic; rfl

/-- Homogeneity of degree `ℓ` for `kgoSolidHarmonic`: `P(t • x) = t^ℓ * P(x)`. -/
theorem kgoSolidHarmonic_smul (ℓ : ℕ) (m_mag : ℤ) (t : ℝ) (x : E3) :
    kgoSolidHarmonic ℓ m_mag (t • x) = (t : ℂ) ^ ℓ * kgoSolidHarmonic ℓ m_mag x := by
  have hhom : (SphericalHarmonic.solidHarmonicPoly3D ℓ m_mag).IsHomogeneous ℓ :=
    (SphericalHarmonic.mem_complexHarmonicHomog3D_iff.mp
      (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m_mag)).1
  have hcoord : (fun i : Fin 3 ↦ ((t • x) i : ℂ)) = (t : ℂ) • fun i : Fin 3 ↦ (x i : ℂ) := by
    ext i; simp [Pi.smul_apply, Complex.ofReal_mul]
  rw [kgoSolidHarmonic_def, kgoSolidHarmonic_def, hcoord, hhom.eval_smul]

/-- Restriction of `kgoSolidHarmonic` to the unit sphere `S²` coincides with
`SphericalHarmonic.sphereHarmonic3D`. -/
@[simp]
theorem kgoSolidHarmonic_sphere (ℓ : ℕ) (m_mag : ℤ) (u : S2) :
    kgoSolidHarmonic ℓ m_mag (u : E3) = SphericalHarmonic.sphereHarmonic3D ℓ m_mag u := by
  rw [kgoSolidHarmonic_def, SphericalHarmonic.sphereHarmonic3D_def,
    SphericalHarmonic.sphereEval3DC_apply]

/-- Smooth Cartesian factorization of `kgoEigenfun3D` away from the origin:
`\Psi_{n_r, \ell, m}(x) = kgoRadialPolyFactor m ω n_r ℓ (‖x‖²) * kgoSolidHarmonic ℓ m x`. -/
theorem kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ)
    {x : E3} (hx : x ≠ 0) :
    kgoEigenfun3D m ω n_r ℓ m_mag x =
      ((kgoRadialPolyFactor m ω n_r ℓ (‖x‖ ^ 2) : ℝ) : ℂ) *
        kgoSolidHarmonic ℓ m_mag x := by
  let u : S2 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxu : x = ‖x‖ • (u : E3) := by
    simp only [u]; rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hsolid : kgoSolidHarmonic ℓ m_mag x =
      (‖x‖ : ℂ) ^ ℓ * SphericalHarmonic.sphereHarmonic3D ℓ m_mag u := by
    rw [← kgoSolidHarmonic_sphere, ← kgoSolidHarmonic_smul, ← hxu]
  have hrad : ‖x‖⁻¹ * kgoRadialEigenfun m ω n_r ℓ ‖x‖ =
      kgoRadialPolyFactor m ω n_r ℓ (‖x‖ ^ 2) * ‖x‖ ^ ℓ := by
    rw [kgoRadialEigenfun_def, kgoRadialPolyFactor_def,
      show ‖x‖ ^ (ℓ + 1) = ‖x‖ * ‖x‖ ^ ℓ from pow_succ' ‖x‖ ℓ]
    field_simp [hnorm]
  rw [kgoEigenfun3D_of_ne_zero m ω n_r ℓ m_mag hx, hrad, hsolid]; push_cast; ring

/-- Global smoothness (`C^∞`) of `kgoRadialPolyFactor m ω n_r ℓ` on `ℝ`. -/
theorem contDiff_kgoRadialPolyFactor (m ω : ℝ) (n_r ℓ : ℕ) :
    ContDiff ℝ ⊤ (kgoRadialPolyFactor m ω n_r ℓ) := by
  rw [show kgoRadialPolyFactor m ω n_r ℓ = fun s : ℝ ↦
      Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (Nat.factorial n_r : ℝ) /
          Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
        Real.exp (-(lambda m ω) ^ 2 * s / 2) *
        (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * s) from
    funext (kgoRadialPolyFactor_def m ω n_r ℓ)]
  have hpoly : ContDiff ℝ ⊤ (fun s : ℝ ↦
      (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * s)) := by
    have hlin : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun s : ℝ ↦ lambda m ω ^ 2 * s) :=
      contDiff_const.mul contDiff_id
    simpa only [Function.comp_def, Polynomial.coe_aeval_eq_eval] using
      ((genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).contDiff_aeval (𝕜 := ℝ)
        (⊤ : WithTop ℕ∞)).comp hlin
  exact (contDiff_const.mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 2))).mul hpoly

private lemma exists_realHarmonic_kgoSolidHarmonic (ℓ : ℕ) (m_mag : ℤ) :
    ∃ pRe ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ,
      ∃ pIm ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ,
        ∀ x : E3, kgoSolidHarmonic ℓ m_mag x =
          ((MvPolynomial.eval (fun i ↦ x i) pRe : ℝ) : ℂ) +
            Complex.I * ((MvPolynomial.eval (fun i ↦ x i) pIm : ℝ) : ℂ) := by
  obtain ⟨pRe, hpRe, pIm, hpIm, hdec⟩ :=
    SphericalHarmonic.exists_realHarmonic_decomp_complexHarmonicHomog3D
      (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m_mag)
  have heval (x : E3) (q : MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.eval (fun i : Fin 3 ↦ (x i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) q) =
        ((MvPolynomial.eval (fun i : Fin 3 ↦ x i) q : ℝ) : ℂ) := by
    rw [MvPolynomial.eval_map, ← Complex.coe_algebraMap, ← MvPolynomial.eval₂_id (p := q)]
    exact (MvPolynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ) (fun i ↦ x i)).symm
  exact ⟨pRe, hpRe, pIm, hpIm, fun x ↦ by
    rw [kgoSolidHarmonic_def, hdec, map_add, map_mul, MvPolynomial.eval_C, heval, heval]⟩

private lemma contDiff_mvPolynomial_eval_euclidean (q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (fun x : E3 ↦ MvPolynomial.eval (fun i : Fin 3 ↦ x i) q) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap q).contDiff

/-- Global smoothness (`C^∞`) of `kgoSolidHarmonic ℓ m_mag` on `ℝ³`. -/
theorem contDiff_kgoSolidHarmonic (ℓ : ℕ) (m_mag : ℤ) :
    ContDiff ℝ ⊤ (kgoSolidHarmonic ℓ m_mag) := by
  obtain ⟨pRe, _, pIm, _, hdec⟩ := exists_realHarmonic_kgoSolidHarmonic ℓ m_mag
  rw [show kgoSolidHarmonic ℓ m_mag = fun x : E3 ↦
      Complex.ofRealCLM (MvPolynomial.eval (fun i ↦ x i) pRe) +
        Complex.I * Complex.ofRealCLM (MvPolynomial.eval (fun i ↦ x i) pIm) from funext hdec]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_mvPolynomial_eval_euclidean pRe)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_mvPolynomial_eval_euclidean pIm)))

/-- Away from the origin, `kgoEigenfun3D m ω n_r ℓ m_mag` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_kgoEigenfun3D_compl_zero (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ) :
    ContDiffOn ℝ ⊤ (kgoEigenfun3D m ω n_r ℓ m_mag) ({0}ᶜ) :=
  ((Complex.ofRealCLM.contDiff.comp ((contDiff_kgoRadialPolyFactor m ω n_r ℓ).comp
      (contDiff_norm_sq ℝ))).mul (contDiff_kgoSolidHarmonic ℓ m_mag)).contDiffOn.congr
    fun _ hx ↦ kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic m ω n_r ℓ m_mag
      (Set.mem_compl_singleton_iff.mp hx)

/-- Harmonicity of the solid harmonic `kgoSolidHarmonic ℓ m_mag` everywhere on `ℝ³`. -/
theorem laplacian_kgoSolidHarmonic (ℓ : ℕ) (m_mag : ℤ) (x : E3) :
    Δ (kgoSolidHarmonic ℓ m_mag) x = 0 := by
  obtain ⟨pRe, hpRe, pIm, hpIm, hdec⟩ := exists_realHarmonic_kgoSolidHarmonic ℓ m_mag
  let uRe : E3 → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) pRe
  let uIm : E3 → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) pIm
  have hRe_cd : ContDiff ℝ 2 uRe := (contDiff_mvPolynomial_eval_euclidean pRe).of_le le_top
  have hIm_cd : ContDiff ℝ 2 uIm := (contDiff_mvPolynomial_eval_euclidean pIm).of_le le_top
  have hcIm : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ uIm) x :=
    (Complex.ofRealCLM.contDiff.comp hIm_cd).contDiffAt
  have hlap_eval {q : MvPolynomial (Fin 3) ℝ}
      (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ) :
      Δ (fun y : E3 ↦ MvPolynomial.eval (fun i ↦ y i) q) x = 0 := by
    rw [show (fun y : E3 ↦ MvPolynomial.eval (fun i ↦ y i) q) =
        fun y : E3 ↦ MvPolynomial.eval y q from rfl,
      MvPolynomial.laplacian_eval_euclidean,
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hq).2]; exact map_zero _
  have hfun : kgoSolidHarmonic ℓ m_mag =
      (Complex.ofRealCLM ∘ uRe) + Complex.I • (Complex.ofRealCLM ∘ uIm) :=
    funext fun y ↦ by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdec y
  have hadd := (Complex.ofRealCLM.contDiff.comp hRe_cd).contDiffAt.laplacian_add
    (hcIm.const_smul Complex.I)
  rw [show (fun y ↦ Complex.I • (Complex.ofRealCLM ∘ uIm) y) =
      Complex.I • (Complex.ofRealCLM ∘ uIm) from rfl] at hadd
  rw [hfun, hadd, InnerProductSpace.laplacian_smul Complex.I hcIm,
    hRe_cd.contDiffAt.laplacian_CLM_comp_left, hIm_cd.contDiffAt.laplacian_CLM_comp_left]
  dsimp only [Function.comp_def, uRe, uIm]; rw [hlap_eval hpRe, hlap_eval hpIm]; simp

/-- Euler homogeneity identity for `kgoSolidHarmonic ℓ m_mag`:
`fderiv ℝ (kgoSolidHarmonic ℓ m_mag) x x = ℓ • kgoSolidHarmonic ℓ m_mag x`. -/
theorem fderiv_kgoSolidHarmonic_apply_self (ℓ : ℕ) (m_mag : ℤ) (x : E3) :
    fderiv ℝ (kgoSolidHarmonic ℓ m_mag) x x = (ℓ : ℝ) • kgoSolidHarmonic ℓ m_mag x := by
  have hP := ((contDiff_kgoSolidHarmonic ℓ m_mag).differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ kgoSolidHarmonic ℓ m_mag (t • x))
      (fderiv ℝ (kgoSolidHarmonic ℓ m_mag) x x) (1 : ℝ) := by
    simpa [Function.comp_def] using
      (by simpa using hP : HasFDerivAt _ (fderiv ℝ _ x) ((1 : ℝ) • x)).comp_hasDerivAt
        (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
  rw [show (fun t : ℝ ↦ kgoSolidHarmonic ℓ m_mag (t • x)) =
      fun t : ℝ ↦ (t : ℂ) ^ ℓ * kgoSolidHarmonic ℓ m_mag x from
    funext fun t ↦ kgoSolidHarmonic_smul ℓ m_mag t x] at hcomp
  refine hcomp.unique ?_
  simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul] using
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).pow ℓ)).mul_const (kgoSolidHarmonic ℓ m_mag x)

private lemma radialPolyFactor_laplacian_coeff {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω)
    (n_r ℓ : ℕ) (s : ℝ) :
    let ρ := kgoRadialPolyFactor m ω n_r ℓ
    4 * s * deriv (deriv ρ) s + (4 * (ℓ : ℝ) + 6) * deriv ρ s =
      ((m ^ 2 * ω ^ 2 * s - 3 * m * ω) -
        (energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2)) * ρ s := by
  intro ρ
  set C : ℝ := Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (Nat.factorial n_r : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2))
  set a : ℝ := m * ω
  set P := genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r
  have hρ_eq : ρ = fun t : ℝ ↦ C * Real.exp (-a * t / 2) * P.eval (a * t) :=
    funext fun t ↦ by dsimp only [ρ]; rw [kgoRadialPolyFactor_def, sq_lambda hm hω]
  have harg (t : ℝ) : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have hexp (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x / 2))
      (Real.exp (-a * t / 2) * (-a / 2)) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (-a)).div_const 2).exp
  have hP1 (t : ℝ) : HasDerivAt (fun x : ℝ ↦ P.eval (a * x))
      (P.derivative.eval (a * t) * a) t := (P.hasDerivAt (a * t)).comp t (harg t)
  have hd1 : deriv ρ = fun t : ℝ ↦ C * Real.exp (-a * t / 2) *
      ((-a / 2) * P.eval (a * t) + a * P.derivative.eval (a * t)) := funext fun t ↦
    (((hexp t).const_mul C).mul (hP1 t) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by rw [hρ_eq]; rfl)).deriv.trans (by ring)
  have hd2 : deriv (deriv ρ) s = C * Real.exp (-a * s / 2) *
      ((a ^ 2 / 4) * P.eval (a * s) - a ^ 2 * P.derivative.eval (a * s) +
        a ^ 2 * P.derivative.derivative.eval (a * s)) := by
    have hP2 := (P.derivative.hasDerivAt (a * s)).comp s (harg s)
    refine ((((hexp s).const_mul C).mul (((hP1 s).const_mul (-a / 2)).add
      (hP2.const_mul a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by rw [hd1]; rfl)).deriv.trans
      (by dsimp only [Pi.add_apply, Function.comp_def]; ring)
  have hkummer := genLaguerre_kummer_ode n_r ℓ (a * s)
  have hdP1 : deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t :=
    funext fun _ ↦ Polynomial.deriv P
  rw [hdP1, show deriv (fun t : ℝ ↦ P.derivative.eval t) (a * s) =
      P.derivative.derivative.eval (a * s) from Polynomial.deriv P.derivative] at hkummer
  rw [hd2, hd1, hρ_eq]; dsimp only
  linear_combination (4 * a * C * Real.exp (-a * s / 2)) * hkummer +
    (C * Real.exp (-a * s / 2) * P.eval (a * s)) * energySq3D_sub_sq_add_three_mul m ω n_r ℓ

/-- **Three-dimensional Klein--Gordon oscillator PDE** (`\eqref{eq:KGO-3D-expanded}`):
for `0 ≤ m`, `0 ≤ ω`, and `x ≠ 0`,
`[-Δ + m² ω² ‖x‖² - 3 m ω] Ψ_{n_r, ℓ, m_mag}(x) = (E_N² - m²) Ψ_{n_r, ℓ, m_mag}(x)`
with `N = 2 n_r + ℓ`. -/
theorem kgoEigenfun3D_pde {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (n_r ℓ : ℕ) (m_mag : ℤ)
    {x : E3} (hx : x ≠ 0) :
    -Δ (kgoEigenfun3D m ω n_r ℓ m_mag) x +
        ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω : ℝ) : ℂ) *
          kgoEigenfun3D m ω n_r ℓ m_mag x =
      ((energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 : ℝ) : ℂ) *
        kgoEigenfun3D m ω n_r ℓ m_mag x := by
  let ρ : ℝ → ℝ := kgoRadialPolyFactor m ω n_r ℓ
  let f : E3 → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  let g : E3 → ℂ := kgoSolidHarmonic ℓ m_mag
  let Φ : E3 → ℂ := fun y ↦ f y • g y
  have hnhds : kgoEigenfun3D m ω n_r ℓ m_mag =ᶠ[𝓝 x] Φ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic m ω n_r ℓ m_mag
      (Set.mem_compl_singleton_iff.mp hy)]; simp [Φ, f, ρ, g, Complex.real_smul]
  have hcongr := (InnerProductSpace.laplacian_congr_nhds hnhds).eq_of_nhds
  have hρ_cd : ContDiff ℝ 2 ρ := (contDiff_kgoRadialPolyFactor m ω n_r ℓ).of_le le_top
  have hgrad_f : ∇ f x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    have hfd : HasFDerivAt f (deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
      ((hρ_cd.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hdual : deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x) =
        InnerProductSpace.toDual ℝ E3 ((2 * deriv ρ (‖x‖ ^ 2)) • x) := by
      ext y; simp [InnerProductSpace.toDual_apply_apply]; ring
    rw [hdual] at hfd; simpa using hfd.hasGradientAt.gradient
  have hlap_f : Δ f x = 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 6 * deriv ρ (‖x‖ ^ 2) := by
    rw [hρ_cd.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin]; norm_num
  have hderiv_g : fderiv ℝ g x (∇ f x) = (2 * deriv ρ (‖x‖ ^ 2) * (ℓ : ℝ)) • g x := by
    rw [hgrad_f, map_smul, fderiv_kgoSolidHarmonic_apply_self, smul_smul]
  have hlap_Φ : Δ Φ x = ((m ^ 2 * ω ^ 2 * ‖x‖ ^ 2 - 3 * m * ω) -
      (energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2)) • Φ x := by
    have hf_cd : ContDiff ℝ 2 f := hρ_cd.comp ((contDiff_norm_sq ℝ).of_le le_top)
    rw [show Φ = fun y ↦ f y • g y from rfl,
      hf_cd.contDiffAt.laplacian_fun_smul
        ((contDiff_kgoSolidHarmonic ℓ m_mag).of_le le_top).contDiffAt,
      laplacian_kgoSolidHarmonic, smul_zero, zero_add, hderiv_g, hlap_f, smul_smul, ← add_smul,
      show (2 : ℝ) * (2 * deriv ρ (‖x‖ ^ 2) * (ℓ : ℝ)) +
          (4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 6 * deriv ρ (‖x‖ ^ 2)) =
        4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + (4 * (ℓ : ℝ) + 6) * deriv ρ (‖x‖ ^ 2) by
        ring,
      radialPolyFactor_laplacian_coeff hm hω n_r ℓ (‖x‖ ^ 2), smul_smul]
  rw [hcongr, hlap_Φ, kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic m ω n_r ℓ m_mag hx,
    show ((ρ (‖x‖ ^ 2) : ℝ) : ℂ) * g x = Φ x from by simp [Φ, f, Complex.real_smul],
    Complex.real_smul]; push_cast; ring

/-! ### 2. `L²(ℝ³; ℂ)` Membership and Full 3D Orthonormality -/

private lemma memLp_two_of_lintegral_enorm_sq_lt_top {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {g : α → E}
    (hgm : AEStronglyMeasurable g μ) (hlt : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ < ⊤) :
    MemLp g 2 μ := by
  change eLpNorm g 2 μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgm,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa using hlt.ne)

private lemma lintegral_enorm_sq_lt_top_of_memLp {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {g : α → E} (hg : MemLp g 2 μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ < ⊤ := by
  have hlp := hg.eLpNorm_lt_top; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofNat,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hlp
  simpa using hlp

private lemma lintegral_enorm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : MemLp g 2 μ) :
    ENNReal.ofReal (‖hg.toLp g‖ ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]; simp

private lemma inner_eq_integral_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : Lp ℂ 2 μ} {f g : α → ℂ} (hu : (u : α → ℂ) =ᵐ[μ] f) (hv : (v : α → ℂ) =ᵐ[μ] g) :
    inner ℂ u v = ∫ x, star (f x) * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (hu.mp (hv.mono fun _ h2 h1 ↦ by
    change inner ℂ _ _ = _; rw [h1, h2, RCLike.inner_apply']; rfl))

private lemma integrable_star_mul_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : Lp ℂ 2 μ} {f g : α → ℂ} (hu : (u : α → ℂ) =ᵐ[μ] f) (hv : (v : α → ℂ) =ᵐ[μ] g) :
    Integrable (fun x ↦ star (f x) * g x) μ :=
  (L2.integrable_inner u v).congr (hu.mp (hv.mono fun _ h2 h1 ↦ by
    change inner ℂ _ _ = _; rw [h1, h2, RCLike.inner_apply']; rfl))

/-- Every 3D KGO eigenfunction `kgoEigenfun3D m ω n_r ℓ m_mag` belongs to `L²(ℝ³; ℂ)` for
`0 < m` and `0 < ω`. -/
theorem memLp_kgoEigenfun3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) (m_mag : ℤ) :
    MemLp (kgoEigenfun3D m ω n_r ℓ m_mag) 2 (volume : Measure E3) := by
  set F : E3 → ℂ := fun x ↦
    ((kgoRadialPolyFactor m ω n_r ℓ (‖x‖ ^ 2) : ℝ) : ℂ) * kgoSolidHarmonic ℓ m_mag x
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp
      ((contDiff_kgoRadialPolyFactor m ω n_r ℓ).continuous.comp (continuous_norm.pow 2))).mul
      (contDiff_kgoSolidHarmonic ℓ m_mag).continuous
  have hae : kgoEigenfun3D m ω n_r ℓ m_mag =ᵐ[volume] F :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : E3))) fun _ hx ↦
      kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic m ω n_r ℓ m_mag
        (Set.mem_compl_singleton_iff.mp hx)
  refine (memLp_congr_ae hae.symm).mp
    (memLp_two_of_lintegral_enorm_sq_lt_top hF_cont.aestronglyMeasurable ?_)
  have hlint_eq : ∫⁻ x : E3, ‖F x‖ₑ ^ 2 ∂volume =
      (∫⁻ u : S2, ‖SphericalHarmonic.sphereHarmonic3D ℓ m_mag u‖ₑ ^ 2
          ∂(volume : Measure E3).toSphere) *
        (∫⁻ r in Ioi (0 : ℝ), ‖kgoRadialEigenfun m ω n_r ℓ r‖ₑ ^ 2) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E3))
      (f := fun x : E3 ↦ ‖F x‖ₑ ^ 2) (by fun_prop)]
    simp_rw [finrank_euclideanSpace_fin]
    have hinner (u : S2) :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * ‖F (r • (u : E3))‖ₑ ^ 2) =
          ‖SphericalHarmonic.sphereHarmonic3D ℓ m_mag u‖ₑ ^ 2 *
            ∫⁻ r in Ioi (0 : ℝ), ‖kgoRadialEigenfun m ω n_r ℓ r‖ₑ ^ 2 := by
      have hcongr : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * ‖F (r • (u : E3))‖ₑ ^ 2 =
          ∫⁻ r in Ioi (0 : ℝ), ‖kgoRadialEigenfun m ω n_r ℓ r‖ₑ ^ 2 *
            ‖SphericalHarmonic.sphereHarmonic3D ℓ m_mag u‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        have hne : r • (u : E3) ≠ 0 := smul_ne_zero hr.ne' fun h0 ↦ by
          simpa [h0] using mem_sphere_zero_iff_norm.mp u.2
        rw [show F (r • (u : E3)) = kgoEigenfun3D m ω n_r ℓ m_mag (r • (u : E3)) from
            (kgoEigenfun3D_eq_radialPolyFactor_mul_solidHarmonic m ω n_r ℓ m_mag hne).symm,
          kgoEigenfun3D_smul_sphere m ω n_r ℓ m_mag hr u, eNorm_mul, mul_pow,
          ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        congr 1; rw [sq_abs, mul_pow, inv_pow, show r ^ (3 - 1) = r ^ 2 by rfl, ← mul_assoc,
          mul_inv_cancel₀ (sq_pos_of_pos hr).ne', one_mul, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hcongr, lintegral_mul_const _
        ((continuous_kgoRadialEigenfun m ω n_r ℓ).measurable.eNorm.pow_const 2), mul_comm]
    simp_rw [hinner]
    exact lintegral_mul_const _
      ((SphericalHarmonic.sphereHarmonic3D ℓ m_mag).continuous.measurable.eNorm.pow_const 2)
  have hsphere_lt : ∫⁻ u : S2, ‖SphericalHarmonic.sphereHarmonic3D ℓ m_mag u‖ₑ ^ 2
      ∂(volume : Measure E3).toSphere < ⊤ :=
    (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp (SphericalHarmonic.sphereHarmonic3DLp ℓ m_mag)))
      |>.trans_eq' (lintegral_congr_ae
        ((SphericalHarmonic.coeFn_sphereHarmonic3DLp ℓ m_mag).mono fun _ hu ↦ by simp [hu]))
  have hrad_lt : ∫⁻ r in Ioi (0 : ℝ), ‖kgoRadialEigenfun m ω n_r ℓ r‖ₑ ^ 2 < ⊤ :=
    (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp (kgoRadialEigenfunLp ℝ hm hω ℓ n_r))).trans_eq'
      (lintegral_congr_ae
        ((coeFn_kgoRadialEigenfunLp ℝ hm hω ℓ n_r).mono fun _ hr ↦ by simp [hr]))
  exact hlint_eq ▸ ENNReal.mul_lt_top hsphere_lt hrad_lt

/-- Full 3D KGO eigenfunction `\Psi_{n_r, \ell, m}` packaged as a vector in `Lp ℂ 2 volume`. -/
def kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) (m_mag : ℤ) :
    Lp ℂ 2 (volume : Measure E3) :=
  (memLp_kgoEigenfun3D hm hω n_r ℓ m_mag).toLp _

/-- Definitional unfolding of `kgoEigenfun3DLp`. -/
theorem kgoEigenfun3DLp_def {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) (m_mag : ℤ) :
    kgoEigenfun3DLp hm hω n_r ℓ m_mag = (memLp_kgoEigenfun3D hm hω n_r ℓ m_mag).toLp _ := by
  unfold kgoEigenfun3DLp; rfl

/-- Almost-everywhere representative of `kgoEigenfun3DLp` on `ℝ³`. -/
theorem coeFn_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) (m_mag : ℤ) :
    ⇑(kgoEigenfun3DLp hm hω n_r ℓ m_mag) =ᵐ[volume] kgoEigenfun3D m ω n_r ℓ m_mag :=
  (memLp_kgoEigenfun3D hm hω n_r ℓ m_mag).coeFn_toLp

/-- **Full 3D KGO orthonormality integral** (`\eqref{eq:full-orthonorm-3D}`):
for `0 < m`, `0 < ω`, `|m₁| ≤ ℓ₁`, `|m₂| ≤ ℓ₂`,
`∫_{ℝ³} Ψ_{n₁,ℓ₁,m₁}^*(x) Ψ_{n₂,ℓ₂,m₂}(x) d³x = δ_{n₁ n₂} δ_{ℓ₁ ℓ₂} δ_{m₁ m₂}`. -/
theorem integral_kgoEigenfun3D_mul {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {n₁ ℓ₁ n₂ ℓ₂ : ℕ} {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    ∫ x : E3, star (kgoEigenfun3D m ω n₁ ℓ₁ m₁ x) * kgoEigenfun3D m ω n₂ ℓ₂ m₂ x =
      if (n₁, ℓ₁, m₁) = (n₂, ℓ₂, m₂) then 1 else 0 := by
  have hint := integrable_star_mul_of_ae (coeFn_kgoEigenfun3DLp hm hω n₁ ℓ₁ m₁)
    (coeFn_kgoEigenfun3DLp hm hω n₂ ℓ₂ m₂)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hinner (r : ℝ) (hr : 0 < r) :
      r ^ (3 - 1) • ∫ u : S2,
          star (kgoEigenfun3D m ω n₁ ℓ₁ m₁ (r • (u : E3))) *
            kgoEigenfun3D m ω n₂ ℓ₂ m₂ (r • (u : E3)) ∂(volume : Measure E3).toSphere =
        ((kgoRadialEigenfun m ω n₁ ℓ₁ r * kgoRadialEigenfun m ω n₂ ℓ₂ r : ℝ) : ℂ) *
          inner ℂ (SphericalHarmonic.sphereHarmonic3DLp ℓ₁ m₁)
            (SphericalHarmonic.sphereHarmonic3DLp ℓ₂ m₂) := by
    have hpt (u : S2) :
        star (kgoEigenfun3D m ω n₁ ℓ₁ m₁ (r • (u : E3))) *
            kgoEigenfun3D m ω n₂ ℓ₂ m₂ (r • (u : E3)) =
          ((r⁻¹ * kgoRadialEigenfun m ω n₁ ℓ₁ r *
              (r⁻¹ * kgoRadialEigenfun m ω n₂ ℓ₂ r) : ℝ) : ℂ) *
            (star (SphericalHarmonic.sphereHarmonic3D ℓ₁ m₁ u) *
              SphericalHarmonic.sphereHarmonic3D ℓ₂ m₂ u) := by
      rw [kgoEigenfun3D_smul_sphere m ω n₁ ℓ₁ m₁ hr u,
        kgoEigenfun3D_smul_sphere m ω n₂ ℓ₂ m₂ hr u, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring
    have hsphere := inner_eq_integral_of_ae (SphericalHarmonic.coeFn_sphereHarmonic3DLp ℓ₁ m₁)
      (SphericalHarmonic.coeFn_sphereHarmonic3DLp ℓ₂ m₂)
    simp_rw [hpt, integral_const_mul, ← hsphere, Complex.real_smul, show (3 - 1 : ℕ) = 2 by rfl]
    rw [← mul_assoc, ← Complex.ofReal_mul, show r ^ 2 * (r⁻¹ * kgoRadialEigenfun m ω n₁ ℓ₁ r *
      (r⁻¹ * kgoRadialEigenfun m ω n₂ ℓ₂ r)) =
      kgoRadialEigenfun m ω n₁ ℓ₁ r * kgoRadialEigenfun m ω n₂ ℓ₂ r by field_simp [hr.ne']]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    SphericalHarmonic.inner_sphereHarmonic3DLp hm₁ hm₂]
  by_cases hlm : (ℓ₁, m₁) = (ℓ₂, m₂)
  · rcases Prod.ext_iff.mp hlm with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one]
    have hint_rad : Integrable (fun r ↦ kgoRadialEigenfun m ω n₁ ℓ₁ r *
        kgoRadialEigenfun m ω n₂ ℓ₁ r) (volume.restrict (Ioi (0 : ℝ))) :=
      (memLp_kgoRadialEigenfun_Ioi ℝ hm hω n₁ ℓ₁).integrable_mul
        (memLp_kgoRadialEigenfun_Ioi ℝ hm hω n₂ ℓ₁)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_rad
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, integral_Ioi_kgoRadialEigenfun_mul hm hω ℓ₁ n₁ n₂]
    by_cases hn : n₁ = n₂ <;> simp [hn]
  · simp [hlm, show (n₁, ℓ₁, m₁) ≠ (n₂, ℓ₂, m₂) from fun h ↦ hlm (Prod.ext_iff.mp h).2]

/-- Index type `((Σ ℓ : ℕ, Set.Icc (-ℓ) ℓ) × ℕ)` for the 3D KGO Hilbert basis, pairing the
angular-momentum index `(ℓ, m)` with the radial quantum number `n_r`. -/
abbrev KGO3DIndex : Type := (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) × ℕ

/-- Inner product of two 3D KGO eigenfunctions in `L²(ℝ³; ℂ)`. -/
theorem inner_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {n₁ ℓ₁ n₂ ℓ₂ : ℕ} {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    inner ℂ (kgoEigenfun3DLp hm hω n₁ ℓ₁ m₁) (kgoEigenfun3DLp hm hω n₂ ℓ₂ m₂) =
      if (n₁, ℓ₁, m₁) = (n₂, ℓ₂, m₂) then 1 else 0 := by
  rw [inner_eq_integral_of_ae (coeFn_kgoEigenfun3DLp hm hω n₁ ℓ₁ m₁)
      (coeFn_kgoEigenfun3DLp hm hω n₂ ℓ₂ m₂),
    integral_kgoEigenfun3D_mul hm hω hm₁ hm₂]

/-- Orthonormality of the 3D KGO eigenfunction family indexed by `KGO3DIndex` in `L²(ℝ³; ℂ)`. -/
theorem orthonormal_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    Orthonormal ℂ (fun idx : KGO3DIndex ↦ kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨ℓ₁, m₁⟩, n₁⟩ ⟨⟨ℓ₂, m₂⟩, n₂⟩
  rw [inner_kgoEigenfun3DLp hm hω (abs_le.mpr m₁.2) (abs_le.mpr m₂.2)]
  by_cases heq : ((⟨ℓ₁, m₁⟩, n₁) : KGO3DIndex) = (⟨ℓ₂, m₂⟩, n₂)
  · rcases Prod.ext_iff.mp heq with ⟨h1, rfl⟩
    cases Sigma.ext_iff.mp h1 with | intro hℓ hm_eq => subst hℓ; cases eq_of_heq hm_eq; simp
  · have hneq : (n₁, ℓ₁, m₁.1) ≠ (n₂, ℓ₂, m₂.1) := fun h ↦ heq (by
      rcases Prod.ext_iff.mp h with ⟨rfl, hℓm⟩; rcases Prod.ext_iff.mp hℓm with ⟨rfl, hm_eq⟩
      exact Prod.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext hm_eq))) rfl)
    simp [heq, hneq]

/-- Unit `L²(ℝ³; ℂ)` norm of `kgoEigenfun3DLp hm hω n_r ℓ m_mag` when `|m_mag| ≤ ℓ`. -/
@[simp]
theorem norm_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) {m_mag : ℤ}
    (hm_mag : |m_mag| ≤ (ℓ : ℤ)) :
    ‖kgoEigenfun3DLp hm hω n_r ℓ m_mag‖ = 1 := by
  simpa using (orthonormal_kgoEigenfun3DLp hm hω).norm_eq_one
    ⟨⟨ℓ, ⟨m_mag, abs_le.mp hm_mag⟩⟩, n_r⟩

/-! ### 3. Full 3D Completeness and Hilbert Basis -/

private lemma lintegral_eq_lintegral_Ioi_lintegral_toSphere {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E3, g x ∂volume =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ u : S2, g (r • (u : E3)) ∂(volume : Measure E3).toSphere := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hg, finrank_euclideanSpace_fin,
    show (3 - 1 : ℕ) = 2 by rfl, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    exact lintegral_const_mul _ (hg.comp (measurable_subtype_coe.const_smul r))
  · exact ((measurable_snd.pow_const 2).ennreal_ofReal.mul
      (hg.comp (measurable_snd.smul measurable_fst.subtype_coe))).aemeasurable

/-- **Completeness of the 3D KGO eigenfunctions in `L²(ℝ³; ℂ)`**:
the orthogonal complement of their span is `⊥`. -/
theorem orthogonal_span_kgoEigenfun3DLp_eq_bot {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    (Submodule.span ℂ
      (Set.range fun idx : KGO3DIndex ↦ kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  let f₀ : E3 → ℂ := (Lp.aestronglyMeasurable f).mk (f : E3 → ℂ)
  have hf_ae : (f : E3 → ℂ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hnorm_fin : ∫⁻ x : E3, ‖f₀ x‖ₑ ^ 2 ∂volume < ⊤ :=
    (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp f)).trans_eq'
      (lintegral_congr_ae (hf_ae.mono fun x hx ↦ by simp [hx]))
  have hpolar_f₀ := lintegral_eq_lintegral_Ioi_lintegral_toSphere (g := fun x ↦ ‖f₀ x‖ₑ ^ 2)
    (by fun_prop)
  have hae_slice_lt : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∫⁻ u : S2, ‖f₀ (r • (u : E3))‖ₑ ^ 2 ∂(volume : Measure E3).toSphere < ⊤ := by
    have hmeas_slice : Measurable fun r : ℝ ↦
        ∫⁻ u : S2, ‖f₀ (r • (u : E3))‖ₑ ^ 2 ∂(volume : Measure E3).toSphere :=
      Measurable.lintegral_prod_right'
        ((hf₀_meas.comp (measurable_fst.smul measurable_snd.subtype_coe)).eNorm.pow_const 2)
    have hlt_prod := ae_lt_top ((measurable_id.pow_const 2).ennreal_ofReal.mul hmeas_slice)
      (hpolar_f₀ ▸ hnorm_fin).ne
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hlt_prod] with r hr hlt
    by_contra! htop
    have hr2 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mem_Ioi.mp hr))).ne'
    change ENNReal.ofReal (r ^ 2) * ∫⁻ u : S2, ‖f₀ (r • (u : E3))‖ₑ ^ 2
        ∂(volume : Measure E3).toSphere < ⊤ at hlt
    rw [top_le_iff.mp htop, ENNReal.mul_top hr2] at hlt; exact hlt.ne rfl
  have hae_slice_memLp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      MemLp (fun u : S2 ↦ f₀ (r • (u : E3))) 2 (volume : Measure E3).toSphere :=
    hae_slice_lt.mono fun r hr ↦ memLp_two_of_lintegral_enorm_sq_lt_top
      (hf₀_meas.comp (measurable_subtype_coe.const_smul r)).aestronglyMeasurable hr
  have hslice_vanish : ∀ idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
        ∫ u : S2, star (SphericalHarmonic.sphereHarmonic3D idx.1 idx.2.1 u) *
            f₀ (r • (u : E3)) ∂(volume : Measure E3).toSphere = 0 := by
    rintro ⟨ℓ, m_mag⟩
    let F : ℝ → ℂ := fun r ↦ r • ∫ u : S2,
      star (SphericalHarmonic.sphereHarmonic3D ℓ m_mag.1 u) *
        f₀ (r • (u : E3)) ∂(volume : Measure E3).toSphere
    have hF_meas : Measurable F := measurable_id.smul
      (((SphericalHarmonic.sphereHarmonic3D ℓ m_mag.1).continuous.star.measurable.comp
        measurable_snd).mul (hf₀_meas.comp (measurable_fst.smul measurable_snd.subtype_coe))
        |>.stronglyMeasurable.integral_prod_right.measurable)
    have hF_bound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
        ‖F r‖ₑ ^ 2 ≤ ENNReal.ofReal (r ^ 2) *
          ∫⁻ u : S2, ‖f₀ (r • (u : E3))‖ₑ ^ 2 ∂(volume : Measure E3).toSphere := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_slice_memLp] with r hr hr_lp
      have hr0 : 0 < r := mem_Ioi.mp hr
      let G := hr_lp.toLp _
      have hsn : ‖SphericalHarmonic.sphereHarmonic3DLp ℓ m_mag.1‖ = 1 := by
        simpa using SphericalHarmonic.orthonormal_sphereHarmonic3DLp.norm_eq_one ⟨ℓ, m_mag⟩
      have hFr : F r = r • inner ℂ (SphericalHarmonic.sphereHarmonic3DLp ℓ m_mag.1) G := by
        rw [inner_eq_integral_of_ae (SphericalHarmonic.coeFn_sphereHarmonic3DLp ℓ m_mag.1)
          hr_lp.coeFn_toLp]
      have hle' := norm_inner_le_norm (𝕜 := ℂ) (SphericalHarmonic.sphereHarmonic3DLp ℓ m_mag.1) G
      rw [hsn, one_mul] at hle'
      have hle : ‖F r‖ ≤ r * ‖G‖ := by
        rw [hFr, norm_smul, Real.norm_of_nonneg hr0.le]
        exact mul_le_mul_of_nonneg_left hle' hr0.le
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← lintegral_enorm_sq_toLp hr_lp, ← ENNReal.ofReal_mul (sq_nonneg r), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)
    have hF_lp : MemLp F 2 (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_two_of_lintegral_enorm_sq_lt_top hF_meas.aestronglyMeasurable
        ((lintegral_mono_ae hF_bound).trans_lt (by rwa [← hpolar_f₀]))
    have hF_orth (n_r : ℕ) :
        inner ℂ (kgoRadialEigenfunLp ℂ hm hω ℓ n_r) (hF_lp.toLp F) = 0 := by
      have h0_int : ∫ x : E3, star (kgoEigenfun3D m ω n_r ℓ m_mag.1 x) * f₀ x = 0 := by
        rw [← inner_eq_integral_of_ae (coeFn_kgoEigenfun3DLp hm hω n_r ℓ m_mag.1) hf_ae]
        exact (Submodule.mem_orthogonal _ _).mp hf _
          (Submodule.subset_span ⟨⟨⟨ℓ, m_mag⟩, n_r⟩, rfl⟩)
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
        (integrable_star_mul_of_ae (coeFn_kgoEigenfun3DLp hm hω n_r ℓ m_mag.1) hf_ae),
        finrank_euclideanSpace_fin] at h0_int
      have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • ∫ u : S2,
            star (kgoEigenfun3D m ω n_r ℓ m_mag.1 (r • (u : E3))) * f₀ (r • (u : E3))
            ∂(volume : Measure E3).toSphere =
          ∫ r in Ioi (0 : ℝ), ((kgoRadialEigenfun m ω n_r ℓ r : ℝ) : ℂ) * F r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        have hpt (u : S2) :
            star (kgoEigenfun3D m ω n_r ℓ m_mag.1 (r • (u : E3))) * f₀ (r • (u : E3)) =
              ((r⁻¹ * kgoRadialEigenfun m ω n_r ℓ r : ℝ) : ℂ) *
                (star (SphericalHarmonic.sphereHarmonic3D ℓ m_mag.1 u) * f₀ (r • (u : E3))) := by
          rw [kgoEigenfun3D_smul_sphere m ω n_r ℓ m_mag.1 hr u, star_mul',
            Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
        simp_rw [hpt, integral_const_mul, Complex.real_smul, show (3 - 1 : ℕ) = 2 by rfl]
        simp only [F, Complex.real_smul]; push_cast
        have hinv : (r : ℂ) ^ 2 * ((r : ℂ)⁻¹ * (kgoRadialEigenfun m ω n_r ℓ r : ℂ)) =
            (r : ℂ) * (kgoRadialEigenfun m ω n_r ℓ r : ℂ) := by field_simp [hr.ne']
        linear_combination (∫ u : S2, star (SphericalHarmonic.sphereHarmonic3D ℓ m_mag.1 u) *
          f₀ (r • (u : E3)) ∂(volume : Measure E3).toSphere) * hinv
      rw [inner_eq_integral_of_ae (coeFn_kgoRadialEigenfunLp ℂ hm hω ℓ n_r) hF_lp.coeFn_toLp]
      convert hcongr ▸ h0_int using 3 with r; simp [RCLike.algebraMap_eq_ofReal]
    have hF_lp_zero : hF_lp.toLp F = 0 :=
      (kgoRadialHilbertBasis ℂ hm hω ℓ).repr.injective (by
        ext n_r; simp [kgoRadialHilbertBasis_repr_apply, hF_orth n_r])
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      hF_lp.coeFn_toLp.symm.trans (hF_lp_zero ▸ Lp.coeFn_zero ℂ 2 _)] with r hr hFr
    dsimp only [F, Pi.zero_apply] at hFr
    exact (smul_eq_zero.mp hFr).resolve_left (mem_Ioi.mp hr).ne'
  have hae_zero_Ioi : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∫⁻ u : S2, ‖f₀ (r • (u : E3))‖ₑ ^ 2 ∂(volume : Measure E3).toSphere = 0 := by
    filter_upwards [hae_slice_memLp, ae_all_iff.mpr hslice_vanish] with r hr_lp hr_van
    set G := hr_lp.toLp _
    have hG_orth : G ∈ (Submodule.span ℂ
        (Set.range fun idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
          SphericalHarmonic.sphereHarmonic3DLp idx.1 idx.2.1))ᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ Submodule.span_induction
        (fun w hw ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
      rcases hw with ⟨idx, rfl⟩
      rw [inner_eq_integral_of_ae (SphericalHarmonic.coeFn_sphereHarmonic3DLp idx.1 idx.2.1)
        hr_lp.coeFn_toLp]; exact hr_van idx
    rw [SphericalHarmonic.orthogonal_span_sphereHarmonic3DLp_eq_bot, Submodule.mem_bot] at hG_orth
    exact lintegral_eq_zero_of_ae_eq_zero ((hr_lp.coeFn_toLp.symm.trans
      (hG_orth ▸ Lp.coeFn_zero ℂ 2 _)).mono fun u hu ↦ by simp [hu])
  have hf₀_ae0 : f₀ =ᵐ[volume] 0 := ((lintegral_eq_zero_iff (by fun_prop)).mp
    (hpolar_f₀ ▸ lintegral_eq_zero_of_ae_eq_zero
      (hae_zero_Ioi.mono fun r hr ↦ by simp [hr]))).mono fun x hx ↦ by
    simpa [eNorm_eq_zero] using hx
  exact Lp.ext (hf_ae.trans (hf₀_ae0.trans (Lp.coeFn_zero ℂ 2 (volume : Measure E3)).symm))

/-- **Complete orthonormal 3D KGO Hilbert basis** `{Ψ_{n_r, ℓ, m}}` of `L²(ℝ³; ℂ)`. -/
def kgoHilbertBasis3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    HilbertBasis KGO3DIndex ℂ (Lp ℂ 2 (volume : Measure E3)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_kgoEigenfun3DLp hm hω)
    (orthogonal_span_kgoEigenfun3DLp_eq_bot hm hω)

/-- Evaluation of `kgoHilbertBasis3D` at `(⟨ℓ, m⟩, n_r)`. -/
@[simp]
theorem kgoHilbertBasis3D_apply {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (idx : KGO3DIndex) :
    kgoHilbertBasis3D hm hω idx = kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1 := by
  rw [kgoHilbertBasis3D, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere representative of `kgoHilbertBasis3D` on `ℝ³`. -/
theorem coeFn_kgoHilbertBasis3D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (idx : KGO3DIndex) :
    ⇑(kgoHilbertBasis3D hm hω idx) =ᵐ[volume] kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 := by
  rw [kgoHilbertBasis3D_apply]; exact coeFn_kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1

/-- Representation coordinates in `kgoHilbertBasis3D`. -/
@[simp]
theorem kgoHilbertBasis3D_repr_apply {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) (idx : KGO3DIndex) :
    (kgoHilbertBasis3D hm hω).repr f idx =
      inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f := by
  simpa using (kgoHilbertBasis3D hm hω).repr_apply_apply f idx

/-- **3D KGO `L²(ℝ³; ℂ)` expansion**: every `f ∈ L²(ℝ³; ℂ)` equals its unconditionally
convergent eigenfunction series. -/
theorem hasSum_kgoEigenfun3DLp_expansion {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) :
    HasSum (fun idx : KGO3DIndex ↦
        inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f •
          kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f := by
  simpa using (kgoHilbertBasis3D hm hω).hasSum_repr f

/-- **Polarized 3D Parseval identity** on `L²(ℝ³; ℂ)`. -/
theorem tsum_inner_mul_inner_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f g : Lp ℂ 2 (volume : Measure E3)) :
    ∑' idx : KGO3DIndex,
        inner ℂ f (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) *
          inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) g =
      inner ℂ f g := by simpa using (kgoHilbertBasis3D hm hω).tsum_inner_mul_inner f g

/-- **Norm-squared 3D Parseval identity** on `L²(ℝ³; ℂ)`. -/
theorem tsum_norm_sq_inner_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) :
    ∑' idx : KGO3DIndex,
        ‖inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using (kgoHilbertBasis3D hm hω).tsum_norm_sq_inner f

/-- Summability of squared coordinates in `kgoHilbertBasis3D`. -/
theorem summable_norm_sq_inner_kgoEigenfun3DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) :
    Summable fun idx : KGO3DIndex ↦
      ‖inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f‖ ^ 2 := by
  simpa using (kgoHilbertBasis3D hm hω).summable_norm_sq_inner f

/-! ### 4. Full 3D Closure, Polar Delta Decomposition, and Tempered-Distribution Completeness -/

private lemma hasSum_integral_kgoEigenfun3D_closure {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {f g : E3 → ℂ} (hf : MemLp f 2 (volume : Measure E3))
    (hg : MemLp g 2 (volume : Measure E3)) :
    HasSum (fun idx : KGO3DIndex ↦
        (∫ x : E3, star (f x) * kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x) *
          (∫ x' : E3, star (kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x') * g x'))
      (∫ x : E3, star (f x) * g x) := by
  simpa only [fun idx ↦ inner_eq_integral_of_ae hf.coeFn_toLp (coeFn_kgoHilbertBasis3D hm hω idx),
    fun idx ↦ inner_eq_integral_of_ae (coeFn_kgoHilbertBasis3D hm hω idx) hg.coeFn_toLp,
    inner_eq_integral_of_ae hf.coeFn_toLp hg.coeFn_toLp] using
    (kgoHilbertBasis3D hm hω).hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)

private lemma sum_Icc_subtype_eq {M : Type*} [AddCommMonoid M] (ℓ : ℕ) (f : ℤ → M) :
    (∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), f m.1) =
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), f m :=
  (Finset.sum_subtype (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) (fun _ ↦ Finset.mem_Icc) f).symm

/-- **Unconditional 3D KGO closure relation** on `L²(ℝ³; ℂ)` indexed by `KGO3DIndex`. -/
theorem tsum_integral_kgoEigenfun3D_closure {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {f g : E3 → ℂ} (hf : MemLp f 2 (volume : Measure E3))
    (hg : MemLp g 2 (volume : Measure E3)) :
    ∑' idx : KGO3DIndex,
        (∫ x : E3, star (f x) * kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x) *
          (∫ x' : E3, star (kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x') * g x') =
      ∫ x : E3, star (f x) * g x :=
  (hasSum_integral_kgoEigenfun3D_closure hm hω hf hg).tsum_eq

/-- **Explicit iterated 3D KGO closure relation** (`\eqref{eq:full-closure-3D}`):
for all `f, g ∈ L²(ℝ³; ℂ)`,
`∑' ℓ, ∑ m_mag ∈ Icc (-ℓ) ℓ, ∑' n_r, (∫ f^* Ψ) (∫ Ψ^* g) = ∫ f^* g`. -/
theorem tsum_integral_kgoEigenfun3D_closure_iterated {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    {f g : E3 → ℂ} (hf : MemLp f 2 (volume : Measure E3))
    (hg : MemLp g 2 (volume : Measure E3)) :
    ∑' ℓ : ℕ, ∑ m_mag ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ∑' n_r : ℕ,
        (∫ x : E3, star (f x) * kgoEigenfun3D m ω n_r ℓ m_mag x) *
          (∫ x' : E3, star (kgoEigenfun3D m ω n_r ℓ m_mag x') * g x') =
      ∫ x : E3, star (f x) * g x := by
  let F : KGO3DIndex → ℂ := fun idx ↦
    (∫ x : E3, star (f x) * kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x) *
      (∫ x' : E3, star (kgoEigenfun3D m ω idx.2 idx.1.1 idx.1.2.1 x') * g x')
  have hhas := hasSum_integral_kgoEigenfun3D_closure hm hω hf hg
  have hfin (ℓ : ℕ) :
      (∑' m_mag : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ∑' n_r : ℕ, F (⟨ℓ, m_mag⟩, n_r)) =
        ∑ m_mag ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ∑' n_r : ℕ,
          (∫ x : E3, star (f x) * kgoEigenfun3D m ω n_r ℓ m_mag x) *
            (∫ x' : E3, star (kgoEigenfun3D m ω n_r ℓ m_mag x') * g x') := by
    rw [tsum_fintype]
    exact sum_Icc_subtype_eq ℓ fun m_mag ↦ ∑' n_r : ℕ,
      (∫ x : E3, star (f x) * kgoEigenfun3D m ω n_r ℓ m_mag x) *
        (∫ x' : E3, star (kgoEigenfun3D m ω n_r ℓ m_mag x') * g x')
  simpa only [F, hhas.summable.tsum_prod, hhas.summable.prod.tsum_sigma, hfin] using hhas.tsum_eq

/-- **3D KGO closure relation on Schwartz test functions** (`\eqref{eq:full-closure-3D}`):
for `φ χ : 𝓢(E3, ℂ)`,
`∑' ℓ, ∑ m_mag ∈ Icc (-ℓ) ℓ, ∑' n_r, (∫ φ Ψ) (∫ Ψ^* χ) = ∫ φ χ`. -/
theorem kgoEigenfun3D_closure_schwartz {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (φ χ : 𝓢(E3, ℂ)) :
    ∑' ℓ : ℕ, ∑ m_mag ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ∑' n_r : ℕ,
        (∫ x : E3, φ x * kgoEigenfun3D m ω n_r ℓ m_mag x) *
          (∫ x' : E3, star (kgoEigenfun3D m ω n_r ℓ m_mag x') * χ x') =
      ∫ x : E3, φ x * χ x := by
  let φc : 𝓢(E3, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hstar : ∀ x : E3, star (φc x) = φ x := fun x ↦ by simp [φc]
  have h := tsum_integral_kgoEigenfun3D_closure_iterated hm hω (φc.memLp 2) (χ.memLp 2)
  simp only [hstar] at h; exact h

/-- **Polar Dirac delta decomposition** (`\eqref{eq:delta-3D-decomp}`):
for `0 < r'`, `u' ∈ S²`, and `φ : 𝓢(E3, ℂ)`, evaluating `δ^{(3)}(r - r' u')` equals the polar
integral against `(r r')^{-1} δ(r - r') δ^{(2)}(u - u')` with volume weight `r^2`. -/
theorem delta_3D_polar_decomp {r' : ℝ} (hr' : 0 < r') (u' : S2) (φ : 𝓢(E3, ℂ)) :
    TemperedDistribution.delta (r' • (u' : E3)) φ =
      ∫ r in Ioi (0 : ℝ), r ^ 2 •
        (∫ u : S2, (((r * r')⁻¹ : ℝ) : ℂ) * φ (r • (u : E3)) ∂Measure.dirac u')
        ∂Measure.dirac r' := by
  simp_rw [integral_dirac _ u']
  rw [Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ioi).mpr hr'),
    integral_dirac _ r', TemperedDistribution.delta_apply, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul,
    show r' ^ 2 * (r' * r')⁻¹ = 1 by field_simp [hr'.ne'], Complex.ofReal_one, one_mul]

/-- Pointwise non-zero Cartesian form of `delta_3D_polar_decomp`
(`\eqref{eq:delta-3D-decomp}`). -/
theorem delta_3D_polar_decomp_of_ne_zero {x' : E3} (hx' : x' ≠ 0) (φ : 𝓢(E3, ℂ)) :
    let u' : S2 := ⟨‖x'‖⁻¹ • x', mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx')⟩
    TemperedDistribution.delta x' φ =
      ∫ r in Ioi (0 : ℝ), r ^ 2 •
        (∫ u : S2, (((r * ‖x'‖)⁻¹ : ℝ) : ℂ) * φ (r • (u : E3)) ∂Measure.dirac u')
        ∂Measure.dirac ‖x'‖ := by
  intro u'
  have hx'eq : x' = ‖x'‖ • (u' : E3) := by
    simp only [u']; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx'), one_smul]
  conv_lhs => rw [hx'eq]; exact delta_3D_polar_decomp (norm_pos_iff.mpr hx') u' φ

/-- **Weak-* completeness in `TemperedDistribution` (`𝓢'(ℝ³, ℂ)`)**:
the `L²` 3D KGO eigenfunction expansion converges unconditionally in `𝓢'(ℝ³, ℂ)`. -/
theorem hasSum_kgoEigenfun3DLp_temperedDistribution {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) :
    HasSum (fun idx : KGO3DIndex ↦
        inner ℂ (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1) f •
          (kgoEigenfun3DLp hm hω idx.2 idx.1.1 idx.1.2.1 : 𝓢'(E3, ℂ)))
      (f : 𝓢'(E3, ℂ)) := by
  simpa only [MeasureTheory.Lp.toTemperedDistributionCLM_apply, map_smul] using
    (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure E3) 2).hasSum
      (hasSum_kgoEigenfun3DLp_expansion hm hω f)

/-- **Weak-* partial-sum convergence in `TemperedDistribution` (`𝓢'(ℝ³, ℂ)`)**:
the spherical-cut finite partial sums converge to `f` in `𝓢'(ℝ³, ℂ)`. -/
theorem tendsto_sum_kgoEigenfun3DLp_temperedDistribution {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure E3)) :
    Tendsto
      (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
        ∑ m_mag ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), ∑ n_r ∈ Finset.range N,
          inner ℂ (kgoEigenfun3DLp hm hω n_r ℓ m_mag) f •
            (kgoEigenfun3DLp hm hω n_r ℓ m_mag : 𝓢'(E3, ℂ)))
      atTop (𝓝 (f : 𝓢'(E3, ℂ))) := by
  let box : ℕ → Finset KGO3DIndex := fun N ↦
    ((Finset.range N).sigma fun ℓ ↦ (Finset.univ : Finset (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)))) ×ˢ
      Finset.range N
  have hbox : Tendsto box atTop (atTop : Filter (Finset KGO3DIndex)) :=
    tendsto_atTop_atTop.mpr fun s ↦ ⟨(s.sup fun idx ↦ max idx.1.1 idx.2) + 1,
      fun N hN idx hidx ↦ by
        have hle := Finset.le_sup (f := fun j : KGO3DIndex ↦ max j.1.1 j.2) hidx
        exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩, Finset.mem_range.mpr (by omega)⟩⟩
  refine ((hasSum_kgoEigenfun3DLp_temperedDistribution hm hω f).comp hbox).congr fun N ↦ ?_
  dsimp only [Function.comp_def, box]; rw [Finset.sum_product, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun ℓ _ ↦ sum_Icc_subtype_eq ℓ fun m_mag ↦
    ∑ n_r ∈ Finset.range N, inner ℂ (kgoEigenfun3DLp hm hω n_r ℓ m_mag) f •
      (kgoEigenfun3DLp hm hω n_r ℓ m_mag : 𝓢'(E3, ℂ))

end Papers.arxiv_2605_21791
