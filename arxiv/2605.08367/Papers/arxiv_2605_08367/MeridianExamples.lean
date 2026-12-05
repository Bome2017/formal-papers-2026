module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.CanonicalParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Marginally Trapped Meridian Surfaces of Parabolic Type and Canonical Parameters

This module formalizes Section 6 (lines 697–867) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.CanonicalParameters`:

1. The pseudo-orthonormal basis $\{e_1, e_2, \xi_1, \xi_2\}$ of $\mathbb{R}^4_1$, rotational
   hypersurfaces with lightlike axis (`rotHypersurfaceParabolic`), meridian surfaces of parabolic
   type (`meridianSurfaceParabolic`), and the curvature formulas `meridianCurvature` and
   `paraboloidCurveCurvature`.
2. The concrete marginally trapped meridian surface (`exF`, `exG`, `exOmega`, `exMeridian`)
   corresponding to constants $a = -1, b = 0, c = 1$, together with its meridian curvature
   $\varkappa_m(u) = -1/u^2$, paraboloid curve curvature $\overline{\kappa}(v) = -1$, first
   fundamental form $E = u^2 / (u + 1)^2, F = 0, G = 4u^2$, and spacelikeness on $u > 0$.
3. The principal reparametrization `exPrincipalCoord` and `exPrincipalSurface` on the open
   half-plane `exDomain = {q | q.2 < q.1}`, its first fundamental form
   $\bar E = \bar G = 2(e^{\bar u - \bar v} - 1)^2, \bar F = 0$, the orthonormal normal frame
   `{exN1Vec, exN2Vec}`, the corrected signs for `meanCurvatureVec` and `conjugateNullNormal`,
   the second fundamental form $\sigma(X, X) = \sigma(Y, Y) = N_1$ and
   $\sigma(X, Y) = \lambda N_1 + \mu N_2$, principal-parameter and general-type verification, and
   exact geometric invariants $\nu = 0$, $\lambda = e^{\bar u - \bar v}/(e^{\bar u - \bar v} - 1)$,
   $\mu = 1 / (2(e^{\bar u - \bar v} - 1)^3)$.
4. Canonical parameter computations, exact closed forms for $\phi_1, \dots, \phi_4$,
   `canonAlpha`, `canonBeta`, `canonPhi`, `canonPsi`, and the Section 6 errata refutations are
   formalized in the companion module `Papers.arxiv_2605_08367.MeridianCanonical`.

## Main declarations

- `Papers.arxiv_2605_08367.e1Vec`..`e4Vec`, `xi1Vec`, `xi2Vec`,
  `Papers.arxiv_2605_08367.rotHypersurfaceParabolic`,
  `Papers.arxiv_2605_08367.meridianSurfaceParabolic`,
  `Papers.arxiv_2605_08367.meridianCurvature`,
  `Papers.arxiv_2605_08367.paraboloidCurveCurvature`
- `Papers.arxiv_2605_08367.exF`, `exG`, `exOmega`, `exMeridian`,
  `Papers.arxiv_2605_08367.meridianCurvature_ex`,
  `Papers.arxiv_2605_08367.paraboloidCurveCurvature_ex`,
  `Papers.arxiv_2605_08367.firstFund_exMeridian`,
  `Papers.arxiv_2605_08367.isSpacelikeSurfaceOn_exMeridian`
- `Papers.arxiv_2605_08367.exPrincipalCoord`, `exPrincipalSurface`, `exDomain`,
  `Papers.arxiv_2605_08367.firstFund_exPrincipalSurface`, `exN1Vec`, `exN2Vec`,
  `Papers.arxiv_2605_08367.meanCurvatureVec_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.conjugateNullNormal_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.paper_meanCurvature_sign_ne`,
  `Papers.arxiv_2605_08367.isPrincipalParamOn_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.geomNu_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.geomLambda_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.geomMu_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.isGeneralTypeOn_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.secondFundForm_exPrincipalSurface_frame`

## Source correspondence

- `canpmts.tex`, Section 6 (lines 697–828):
  - Pseudo-orthonormal basis and parabolic meridian surfaces (lines 712–740): `e1Vec`–`xi2Vec`,
    `rotHypersurfaceParabolic`, `meridianSurfaceParabolic`, `meridianCurvature`,
    `paraboloidCurveCurvature`
  - Concrete example $a = -1, b = 0, c = 1$ (lines 758–778): `exF`, `exG`, `exOmega`, `exMeridian`,
    `meridianCurvature_ex`, `paraboloidCurveCurvature_ex`, `firstFund_exMeridian`,
    `isSpacelikeSurfaceOn_exMeridian`
  - Principal reparametrization and invariants (lines 779–828): `exPrincipalCoord`,
    `exPrincipalSurface`, `exDomain`, `firstFund_exPrincipalSurface`, `exN1Vec`, `exN2Vec`,
    `meanCurvatureVec_exPrincipalSurface`, `conjugateNullNormal_exPrincipalSurface`,
    `isPrincipalParamOn_exPrincipalSurface`, `geomNu_exPrincipalSurface`,
    `geomLambda_exPrincipalSurface`, `geomMu_exPrincipalSurface`,
    `isGeneralTypeOn_exPrincipalSurface`, `secondFundForm_exPrincipalSurface_frame`

## Formalization Notes

- Lines 794, 809, 811: the paper writes $H = N_1 = -\frac{1}{2u}(n_1 + n_2)$ and
  $N_2 = u(n_1 - n_2)$, whereas the actual mean curvature vector of `exPrincipalSurface` is
  $-\frac{1}{2u}(n_1 - n_2)$ and its conjugate null normal is $u(n_1 + n_2)$ (refuted in
  `paper_meanCurvature_sign_ne`).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section PseudoOrthonormalBasisAndMeridian

/-- Standard first spacelike basis vector $e_1 = (1, 0, 0, 0)$ of $\mathbb{R}^4_1$. -/
def e1Vec : Minkowski31 := ![1, 0, 0, 0]
/-- Standard second spacelike basis vector $e_2 = (0, 1, 0, 0)$ of $\mathbb{R}^4_1$. -/
def e2Vec : Minkowski31 := ![0, 1, 0, 0]
/-- Standard third spacelike basis vector $e_3 = (0, 0, 1, 0)$ of $\mathbb{R}^4_1$. -/
def e3Vec : Minkowski31 := ![0, 0, 1, 0]
/-- Standard timelike basis vector $e_4 = (0, 0, 0, 1)$ of $\mathbb{R}^4_1$. -/
def e4Vec : Minkowski31 := ![0, 0, 0, 1]
/-- First null pseudo-orthonormal basis vector $\xi_1 = \frac{1}{\sqrt{2}}(e_3 + e_4)$. -/
noncomputable def xi1Vec : Minkowski31 := (1 / Real.sqrt 2) • (e3Vec + e4Vec)
/-- Second null pseudo-orthonormal basis vector $\xi_2 = \frac{1}{\sqrt{2}}(-e_3 + e_4)$. -/
noncomputable def xi2Vec : Minkowski31 := (1 / Real.sqrt 2) • (-e3Vec + e4Vec)

/-- Definitional unfolding of `e1Vec`. -/
theorem e1Vec_def : e1Vec = ![1, 0, 0, 0] := by rfl
/-- Definitional unfolding of `e2Vec`. -/
theorem e2Vec_def : e2Vec = ![0, 1, 0, 0] := by rfl
/-- Definitional unfolding of `e3Vec`. -/
theorem e3Vec_def : e3Vec = ![0, 0, 1, 0] := by rfl
/-- Definitional unfolding of `e4Vec`. -/
theorem e4Vec_def : e4Vec = ![0, 0, 0, 1] := by rfl
/-- Definitional unfolding of `xi1Vec`. -/
theorem xi1Vec_def : xi1Vec = (1 / Real.sqrt 2) • (e3Vec + e4Vec) := by rfl
/-- Definitional unfolding of `xi2Vec`. -/
theorem xi2Vec_def : xi2Vec = (1 / Real.sqrt 2) • (-e3Vec + e4Vec) := by rfl

/-- Self inner product $\langle e_1, e_1 \rangle = 1$. -/
theorem minkowski31Inner_e1Vec_self : minkowski31Inner e1Vec e1Vec = 1 := by simp [e1Vec_def]
/-- Self inner product $\langle e_2, e_2 \rangle = 1$. -/
theorem minkowski31Inner_e2Vec_self : minkowski31Inner e2Vec e2Vec = 1 := by simp [e2Vec_def]
/-- Self inner product $\langle e_3, e_3 \rangle = 1$. -/
theorem minkowski31Inner_e3Vec_self : minkowski31Inner e3Vec e3Vec = 1 := by simp [e3Vec_def]
/-- Self inner product $\langle e_4, e_4 \rangle = -1$. -/
theorem minkowski31Inner_e4Vec_self : minkowski31Inner e4Vec e4Vec = -1 := by simp [e4Vec_def]
/-- Cross inner product $\langle e_1, e_2 \rangle = 0$. -/
theorem minkowski31Inner_e1Vec_e2Vec : minkowski31Inner e1Vec e2Vec = 0 := by
  simp [e1Vec_def, e2Vec_def]
/-- Null self inner product $\langle \xi_1, \xi_1 \rangle = 0$. -/
theorem minkowski31Inner_xi1Vec_self : minkowski31Inner xi1Vec xi1Vec = 0 := by
  simp [xi1Vec_def, e3Vec_def, e4Vec_def]
/-- Null self inner product $\langle \xi_2, \xi_2 \rangle = 0$. -/
theorem minkowski31Inner_xi2Vec_self : minkowski31Inner xi2Vec xi2Vec = 0 := by
  simp [xi2Vec_def, e3Vec_def, e4Vec_def]
/-- Pseudo-orthonormal pairing $\langle \xi_1, \xi_2 \rangle = -1$. -/
theorem minkowski31Inner_xi1Vec_xi2Vec : minkowski31Inner xi1Vec xi2Vec = -1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [xi1Vec_def, e3Vec_def, e4Vec_def, xi2Vec_def, minkowski31Inner_apply, Pi.smul_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]; linarith
/-- Orthogonality $\langle e_1, \xi_1 \rangle = 0$. -/
theorem minkowski31Inner_e1Vec_xi1Vec : minkowski31Inner e1Vec xi1Vec = 0 := by
  simp [e1Vec_def, xi1Vec_def, e3Vec_def, e4Vec_def]
/-- Orthogonality $\langle e_1, \xi_2 \rangle = 0$. -/
theorem minkowski31Inner_e1Vec_xi2Vec : minkowski31Inner e1Vec xi2Vec = 0 := by
  simp [e1Vec_def, xi2Vec_def, e3Vec_def, e4Vec_def]
/-- Orthogonality $\langle e_2, \xi_1 \rangle = 0$. -/
theorem minkowski31Inner_e2Vec_xi1Vec : minkowski31Inner e2Vec xi1Vec = 0 := by
  simp [e2Vec_def, xi1Vec_def, e3Vec_def, e4Vec_def]
/-- Orthogonality $\langle e_2, \xi_2 \rangle = 0$. -/
theorem minkowski31Inner_e2Vec_xi2Vec : minkowski31Inner e2Vec xi2Vec = 0 := by
  simp [e2Vec_def, xi2Vec_def, e3Vec_def, e4Vec_def]

/-- Complete Gram table of the pseudo-orthonormal basis $\{e_1, e_2, \xi_1, \xi_2\}$. -/
theorem pseudoOrthonormalBasis_gram :
    minkowski31Inner e1Vec e1Vec = 1 ∧ minkowski31Inner e2Vec e2Vec = 1 ∧
    minkowski31Inner xi1Vec xi1Vec = 0 ∧ minkowski31Inner xi2Vec xi2Vec = 0 ∧
    minkowski31Inner xi1Vec xi2Vec = -1 ∧ minkowski31Inner e1Vec e2Vec = 0 ∧
    minkowski31Inner e1Vec xi1Vec = 0 ∧ minkowski31Inner e1Vec xi2Vec = 0 ∧
    minkowski31Inner e2Vec xi1Vec = 0 ∧ minkowski31Inner e2Vec xi2Vec = 0 :=
  ⟨minkowski31Inner_e1Vec_self, minkowski31Inner_e2Vec_self, minkowski31Inner_xi1Vec_self,
    minkowski31Inner_xi2Vec_self, minkowski31Inner_xi1Vec_xi2Vec, minkowski31Inner_e1Vec_e2Vec,
    minkowski31Inner_e1Vec_xi1Vec, minkowski31Inner_e1Vec_xi2Vec, minkowski31Inner_e2Vec_xi1Vec,
    minkowski31Inner_e2Vec_xi2Vec⟩

private lemma minkowski31Inner_pob (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    minkowski31Inner
      (a₁ • e1Vec + a₂ • e2Vec + a₃ • xi1Vec + a₄ • xi2Vec)
      (b₁ • e1Vec + b₂ • e2Vec + b₃ • xi1Vec + b₄ • xi2Vec) =
    a₁ * b₁ + a₂ * b₂ - a₃ * b₄ - a₄ * b₃ := by
  simp only [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, minkowski31Inner_e1Vec_self, minkowski31Inner_e2Vec_self,
    minkowski31Inner_xi1Vec_self, minkowski31Inner_xi2Vec_self, minkowski31Inner_xi1Vec_xi2Vec,
    minkowski31Inner_e1Vec_e2Vec, minkowski31Inner_e1Vec_xi1Vec, minkowski31Inner_e1Vec_xi2Vec,
    minkowski31Inner_e2Vec_xi1Vec, minkowski31Inner_e2Vec_xi2Vec,
    minkowski31Inner_comm e2Vec e1Vec, minkowski31Inner_comm xi1Vec e1Vec,
    minkowski31Inner_comm xi2Vec e1Vec, minkowski31Inner_comm xi1Vec e2Vec,
    minkowski31Inner_comm xi2Vec e2Vec, minkowski31Inner_comm xi2Vec xi1Vec]
  ring

private lemma hasDerivAt_pob {a₁ a₂ a₃ a₄ : ℝ → ℝ} {a₁' a₂' a₃' a₄' t : ℝ}
    (h₁ : HasDerivAt a₁ a₁' t) (h₂ : HasDerivAt a₂ a₂' t)
    (h₃ : HasDerivAt a₃ a₃' t) (h₄ : HasDerivAt a₄ a₄' t) :
    HasDerivAt (fun s ↦ a₁ s • e1Vec + a₂ s • e2Vec + a₃ s • xi1Vec + a₄ s • xi2Vec)
      (a₁' • e1Vec + a₂' • e2Vec + a₃' • xi1Vec + a₄' • xi2Vec) t :=
  (((h₁.smul_const e1Vec).add (h₂.smul_const e2Vec)).add
    (h₃.smul_const xi1Vec)).add (h₄.smul_const xi2Vec)

private lemma contDiffOn_pob {a₁ a₂ a₃ a₄ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (h₁ : ContDiffOn ℝ ∞ a₁ D) (h₂ : ContDiffOn ℝ ∞ a₂ D)
    (h₃ : ContDiffOn ℝ ∞ a₃ D) (h₄ : ContDiffOn ℝ ∞ a₄ D) :
    ContDiffOn ℝ ∞ (fun p ↦ a₁ p • e1Vec + a₂ p • e2Vec + a₃ p • xi1Vec + a₄ p • xi2Vec) D :=
  (((h₁.smul contDiffOn_const).add (h₂.smul contDiffOn_const)).add
    (h₃.smul contDiffOn_const)).add (h₄.smul contDiffOn_const)

/-- Rotational hypersurface $\mathcal{M}'''$ in $\mathbb{R}^4_1$ with lightlike axis $\xi_2$
generated by a plane meridian curve $(f(u), g(u))$. -/
noncomputable def rotHypersurfaceParabolic (f g : ℝ → ℝ) (u w₁ w₂ : ℝ) : Minkowski31 :=
  (f u * w₁ * Real.cos w₂) • e1Vec + (f u * w₁ * Real.sin w₂) • e2Vec +
    (f u * (w₁ ^ 2 / 2) + g u) • xi1Vec + f u • xi2Vec

/-- Definitional unfolding of `rotHypersurfaceParabolic`. -/
theorem rotHypersurfaceParabolic_def (f g : ℝ → ℝ) (u w₁ w₂ : ℝ) :
    rotHypersurfaceParabolic f g u w₁ w₂ =
      (f u * w₁ * Real.cos w₂) • e1Vec + (f u * w₁ * Real.sin w₂) • e2Vec +
        (f u * (w₁ ^ 2 / 2) + g u) • xi1Vec + f u • xi2Vec := by rfl

/-- Meridian surface of parabolic type $\mathcal{M}'''_m$ parametrized by
$z(u, v) = Z(u, \omega(v), v)$. -/
noncomputable def meridianSurfaceParabolic (f g om : ℝ → ℝ) (p : ℝ × ℝ) : Minkowski31 :=
  rotHypersurfaceParabolic f g p.1 (om p.2) p.2

/-- Definitional unfolding of `meridianSurfaceParabolic`. -/
theorem meridianSurfaceParabolic_def (f g om : ℝ → ℝ) (p : ℝ × ℝ) :
    meridianSurfaceParabolic f g om p =
      (f p.1 * om p.2 * Real.cos p.2) • e1Vec + (f p.1 * om p.2 * Real.sin p.2) • e2Vec +
        (f p.1 * (om p.2 ^ 2 / 2) + g p.1) • xi1Vec + f p.1 • xi2Vec := by rfl

/-- Curvature $\varkappa_m(u) = (f' g'' - g' f'') / (-2 f' g')^{3/2}$ of the generating meridian
curve $(f, g)$. -/
noncomputable def meridianCurvature (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (deriv f u * deriv (deriv g) u - deriv g u * deriv (deriv f) u) /
    (-2 * deriv f u * deriv g u) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `meridianCurvature`. -/
theorem meridianCurvature_def (f g : ℝ → ℝ) (u : ℝ) :
    meridianCurvature f g u =
      (deriv f u * deriv (deriv g) u - deriv g u * deriv (deriv f) u) /
        (-2 * deriv f u * deriv g u) ^ ((3 : ℝ) / 2) := by rfl

/-- Curvature $\overline{\kappa}(v) = (\omega \ddot{\omega} - 2 \dot{\omega}^2 - \omega^2) /
(\dot{\omega}^2 + \omega^2)^{3/2}$ of the generating paraboloid curve. -/
noncomputable def paraboloidCurveCurvature (om : ℝ → ℝ) (v : ℝ) : ℝ :=
  (om v * deriv (deriv om) v - 2 * deriv om v ^ 2 - om v ^ 2) /
    (deriv om v ^ 2 + om v ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `paraboloidCurveCurvature`. -/
theorem paraboloidCurveCurvature_def (om : ℝ → ℝ) (v : ℝ) :
    paraboloidCurveCurvature om v =
      (om v * deriv (deriv om) v - 2 * deriv om v ^ 2 - om v ^ 2) /
        (deriv om v ^ 2 + om v ^ 2) ^ ((3 : ℝ) / 2) := by rfl

end PseudoOrthonormalBasisAndMeridian

section ConcreteMeridianFamily

/-- First meridian profile function $f(u) = u$ for the concrete example ($a = -1, b = 0, c = 1$). -/
def exF (u : ℝ) : ℝ := u
/-- Second meridian profile function
$g(u) = -\frac{1}{2}\left(\frac{u^2 + 2u}{1 + u} - 2 \ln |1 + u|\right)$. -/
noncomputable def exG (u : ℝ) : ℝ :=
  -(1 / 2) * ((u ^ 2 + 2 * u) / (1 + u) - 2 * Real.log |1 + u|)
/-- Paraboloid curve profile $\omega(v) = 2 \cos v$ solving $\overline{\kappa}(v) = -1$. -/
noncomputable def exOmega (v : ℝ) : ℝ := 2 * Real.cos v
/-- Concrete marginally trapped meridian surface of parabolic type (`a = -1, b = 0, c = 1`). -/
noncomputable def exMeridian (p : ℝ × ℝ) : Minkowski31 :=
  meridianSurfaceParabolic exF exG exOmega p

/-- Definitional unfolding of `exF`. -/
theorem exF_def (u : ℝ) : exF u = u := by rfl
/-- Definitional unfolding of `exG`. -/
theorem exG_def (u : ℝ) :
    exG u = -(1 / 2) * ((u ^ 2 + 2 * u) / (1 + u) - 2 * Real.log |1 + u|) := by rfl
/-- Definitional unfolding of `exOmega`. -/
theorem exOmega_def (v : ℝ) : exOmega v = 2 * Real.cos v := by rfl
/-- Definitional unfolding of `exMeridian`. -/
theorem exMeridian_def (p : ℝ × ℝ) :
    exMeridian p = meridianSurfaceParabolic exF exG exOmega p := by rfl

private lemma exG_eq_of_pos {u : ℝ} (hu : 0 < 1 + u) :
    exG u = -(1 / 2) * (1 + u - (1 + u)⁻¹ - 2 * Real.log (1 + u)) := by
  rw [exG_def, abs_of_pos hu]
  have hne : 1 + u ≠ 0 := hu.ne'
  have hrat : (u ^ 2 + 2 * u) / (1 + u) = 1 + u - (1 + u)⁻¹ := by field_simp [hne]; ring
  rw [hrat]

private lemma hasDerivAt_exG {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt exG (-(u ^ 2 / (2 * (1 + u) ^ 2))) u := by
  have hopen : IsOpen {t : ℝ | 0 < 1 + t} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have heq : exG =ᶠ[𝓝 u] fun t ↦ -(1 / 2) * (1 + t - (1 + t)⁻¹ - 2 * Real.log (1 + t)) := by
    filter_upwards [hopen.mem_nhds hu] with t ht using exG_eq_of_pos ht
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-(1 / (1 + u) ^ 2)) u := by
    convert h1.inv hu.ne' using 1; ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + u)) u := h1.log hu.ne'
  have hd : HasDerivAt (fun t ↦ -(1 / 2) * (1 + t - (1 + t)⁻¹ - 2 * Real.log (1 + t)))
      (-(u ^ 2 / (2 * (1 + u) ^ 2))) u := by
    convert ((h1.sub hinv).sub (hlog.const_mul 2)).const_mul (-(1 / 2)) using 1
    have hne : 1 + u ≠ 0 := hu.ne'; field_simp [hne]; ring
  exact hd.congr_of_eventuallyEq heq

private lemma hasDerivAt_deriv_exG {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (deriv exG) (-(u / (1 + u) ^ 3)) u := by
  have hopen : IsOpen {t : ℝ | 0 < 1 + t} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have heq : deriv exG =ᶠ[𝓝 u] fun t ↦ -(t ^ 2 / (2 * (1 + t) ^ 2)) := by
    filter_upwards [hopen.mem_nhds hu] with t ht using (hasDerivAt_exG ht).deriv
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hden_ne : 2 * (1 + u) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hu.ne')
  have hd : HasDerivAt (fun t ↦ -(t ^ 2 / (2 * (1 + t) ^ 2))) (-(u / (1 + u) ^ 3)) u := by
    convert (((hasDerivAt_pow 2 u).div ((h1.pow 2).const_mul 2) hden_ne).neg) using 1
    simp only [Pi.pow_apply]
    have hne : 1 + u ≠ 0 := hu.ne'; field_simp [hne]; ring
  exact hd.congr_of_eventuallyEq heq

private lemma sq_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ ((3 : ℝ) / 2) = a ^ 3 := by
  have h1 : (a ^ 2) ^ ((3 : ℝ) / 2) = (a ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, ← Real.rpow_mul ha, show (2 : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Meridian curvature $\varkappa_m(u) = -1 / u^2$ for the concrete example on $u > 0$. -/
theorem meridianCurvature_ex {u : ℝ} (hu : 0 < u) :
    meridianCurvature exF exG u = -(1 / u ^ 2) := by
  have h1u : 0 < 1 + u := by linarith
  have hf_fun : exF = id := funext exF_def
  have hf1 : deriv exF u = 1 := by rw [hf_fun]; exact deriv_id u
  have hf2 : deriv (deriv exF) u = 0 := by
    have hfun : deriv exF = fun _ : ℝ ↦ (1 : ℝ) := by ext t; rw [hf_fun]; exact deriv_id t
    rw [hfun, deriv_const]
  rw [meridianCurvature_def, hf1, hf2, (hasDerivAt_exG h1u).deriv,
    (hasDerivAt_deriv_exG h1u).deriv]
  have hne : 1 + u ≠ 0 := h1u.ne'
  have hbase : -2 * 1 * -(u ^ 2 / (2 * (1 + u) ^ 2)) = (u / (1 + u)) ^ 2 := by
    field_simp [hne]
  rw [hbase, sq_rpow_three_halves (div_nonneg hu.le h1u.le)]
  field_simp [hu.ne', hne]; ring

/-- Paraboloid curve curvature $\overline{\kappa}(v) = -1$ for $\omega(v) = 2 \cos v$. -/
theorem paraboloidCurveCurvature_ex (v : ℝ) :
    paraboloidCurveCurvature exOmega v = -1 := by
  have hd1 : ∀ t, deriv exOmega t = -2 * Real.sin t := fun t ↦ by
    have h : HasDerivAt exOmega (2 * -Real.sin t) t := by
      rw [show exOmega = fun y ↦ 2 * Real.cos y from funext exOmega_def]
      exact (Real.hasDerivAt_cos t).const_mul 2
    rw [h.deriv]; ring
  have hd2 : deriv (deriv exOmega) v = -2 * Real.cos v := by
    rw [show deriv exOmega = fun t ↦ -2 * Real.sin t from funext hd1]
    exact ((Real.hasDerivAt_sin v).const_mul (-2)).deriv
  rw [paraboloidCurveCurvature_def, exOmega_def, hd1 v, hd2]
  have htrig : (-2 * Real.sin v) ^ 2 + (2 * Real.cos v) ^ 2 = (2 : ℝ) ^ 2 := by
    linear_combination 4 * Real.sin_sq_add_cos_sq v
  rw [htrig, sq_rpow_three_halves (by norm_num : (0 : ℝ) ≤ 2)]
  linear_combination -Real.sin_sq_add_cos_sq v

private lemma exMeridian_pob (p : ℝ × ℝ) :
    exMeridian p =
      (p.1 * (1 + Real.cos (2 * p.2))) • e1Vec + (p.1 * Real.sin (2 * p.2)) • e2Vec +
        (p.1 * (1 + Real.cos (2 * p.2)) + exG p.1) • xi1Vec + p.1 • xi2Vec := by
  rw [exMeridian_def, meridianSurfaceParabolic_def, exF_def, exOmega_def]
  have hc : 1 + Real.cos (2 * p.2) = 2 * Real.cos p.2 ^ 2 := by rw [Real.cos_two_mul]; ring
  have hs : Real.sin (2 * p.2) = 2 * Real.sin p.2 * Real.cos p.2 := Real.sin_two_mul p.2
  have h1 : p.1 * (2 * Real.cos p.2) * Real.cos p.2 = p.1 * (1 + Real.cos (2 * p.2)) := by
    rw [hc]; ring
  have h2 : p.1 * (2 * Real.cos p.2) * Real.sin p.2 = p.1 * Real.sin (2 * p.2) := by
    rw [hs]; ring
  have h3 : p.1 * ((2 * Real.cos p.2) ^ 2 / 2) + exG p.1 =
      p.1 * (1 + Real.cos (2 * p.2)) + exG p.1 := by rw [hc]; ring
  rw [h1, h2, h3]

private lemma partialU_exMeridian {p : ℝ × ℝ} (hp : 0 < 1 + p.1) :
    partialU exMeridian p =
      (1 + Real.cos (2 * p.2)) • e1Vec + Real.sin (2 * p.2) • e2Vec +
        (1 + Real.cos (2 * p.2) - p.1 ^ 2 / (2 * (1 + p.1) ^ 2)) • xi1Vec +
        (1 : ℝ) • xi2Vec := by
  rw [partialU_def, show (fun u ↦ exMeridian (u, p.2)) = _ from
    funext fun u ↦ exMeridian_pob (u, p.2)]
  have h1 : HasDerivAt (fun u ↦ u * (1 + Real.cos (2 * p.2))) (1 + Real.cos (2 * p.2)) p.1 := by
    simpa using (hasDerivAt_id p.1).mul_const (1 + Real.cos (2 * p.2))
  have h2 : HasDerivAt (fun u ↦ u * Real.sin (2 * p.2)) (Real.sin (2 * p.2)) p.1 := by
    simpa using (hasDerivAt_id p.1).mul_const (Real.sin (2 * p.2))
  have h3 : HasDerivAt (fun u ↦ u * (1 + Real.cos (2 * p.2)) + exG u)
      (1 + Real.cos (2 * p.2) - p.1 ^ 2 / (2 * (1 + p.1) ^ 2)) p.1 := by
    convert h1.add (hasDerivAt_exG hp) using 1
  exact (hasDerivAt_pob h1 h2 h3 (hasDerivAt_id p.1)).deriv

private lemma partialV_exMeridian (p : ℝ × ℝ) :
    partialV exMeridian p =
      (-2 * p.1 * Real.sin (2 * p.2)) • e1Vec + (2 * p.1 * Real.cos (2 * p.2)) • e2Vec +
        (-2 * p.1 * Real.sin (2 * p.2)) • xi1Vec + (0 : ℝ) • xi2Vec := by
  rw [partialV_def, show (fun v ↦ exMeridian (p.1, v)) = _ from
    funext fun v ↦ exMeridian_pob (p.1, v)]
  have h2v : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 p.2 := by simpa using (hasDerivAt_id p.2).const_mul 2
  have hc : HasDerivAt (fun v ↦ 1 + Real.cos (2 * v)) (-Real.sin (2 * p.2) * 2) p.2 :=
    ((Real.hasDerivAt_cos (2 * p.2)).comp p.2 h2v).const_add 1
  have hs : HasDerivAt (fun v ↦ Real.sin (2 * v)) (Real.cos (2 * p.2) * 2) p.2 :=
    (Real.hasDerivAt_sin (2 * p.2)).comp p.2 h2v
  have h1 : HasDerivAt (fun v ↦ p.1 * (1 + Real.cos (2 * v))) (-2 * p.1 * Real.sin (2 * p.2)) p.2 :=
    by convert hc.const_mul p.1 using 1; ring
  have h2 : HasDerivAt (fun v ↦ p.1 * Real.sin (2 * v)) (2 * p.1 * Real.cos (2 * p.2)) p.2 := by
    convert hs.const_mul p.1 using 1; ring
  have h3 : HasDerivAt (fun v ↦ p.1 * (1 + Real.cos (2 * v)) + exG p.1)
      (-2 * p.1 * Real.sin (2 * p.2)) p.2 := h1.add_const (exG p.1)
  exact (hasDerivAt_pob h1 h2 h3 (hasDerivAt_const p.2 p.1)).deriv

/-- First fundamental form $E = u^2 / (u + 1)^2, F = 0, G = 4u^2$ of `exMeridian` on $u > 0$. -/
theorem firstFund_exMeridian {p : ℝ × ℝ} (hp : 0 < p.1) :
    firstFundE exMeridian p = p.1 ^ 2 / (p.1 + 1) ^ 2 ∧
    firstFundF exMeridian p = 0 ∧
    firstFundG exMeridian p = 4 * p.1 ^ 2 := by
  have h1p : 0 < 1 + p.1 := by linarith
  have hU := partialU_exMeridian h1p
  have hV := partialV_exMeridian p
  have hsc := Real.sin_sq_add_cos_sq (2 * p.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [firstFundE_def, hU, minkowski31Inner_pob]
    have hne : p.1 + 1 ≠ 0 := by linarith
    rw [show (1 + p.1) ^ 2 = (p.1 + 1) ^ 2 by ring]
    field_simp [hne]; linear_combination 2 * (p.1 + 1) ^ 2 * hsc
  · rw [firstFundF_def, hU, hV, minkowski31Inner_pob]; ring
  · rw [firstFundG_def, hV, minkowski31Inner_pob]; linear_combination 4 * p.1 ^ 2 * hsc

/-- `exMeridian` is a smooth spacelike surface on the open half-plane $\{p \mid 0 < p.1\}$. -/
theorem isSpacelikeSurfaceOn_exMeridian :
    IsSpacelikeSurfaceOn exMeridian {p : ℝ × ℝ | 0 < p.1} := by
  refine ⟨isOpen_lt continuous_const continuous_fst, ?_, ?_⟩
  · have hD : ∀ p ∈ {p : ℝ × ℝ | 0 < p.1}, 0 < 1 + p.1 := fun p hp ↦ by
      have hp' : 0 < p.1 := hp; linarith
    have h1u : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 + p.1) {p : ℝ × ℝ | 0 < p.1} :=
      contDiffOn_const.add contDiffOn_fst
    have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ exG p.1) {p : ℝ × ℝ | 0 < p.1} :=
      (contDiffOn_const.mul ((h1u.sub (h1u.inv fun p hp ↦ (hD p hp).ne')).sub
        (contDiffOn_const.mul (h1u.log fun p hp ↦ (hD p hp).ne')))).congr
        fun p hp ↦ exG_eq_of_pos (hD p hp)
    have h2v : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * p.2) {p : ℝ × ℝ | 0 < p.1} :=
      contDiffOn_const.mul contDiffOn_snd
    have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 + Real.cos (2 * p.2)) {p : ℝ × ℝ | 0 < p.1} :=
      contDiffOn_const.add (Real.contDiff_cos.comp_contDiffOn h2v)
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2)) {p : ℝ × ℝ | 0 < p.1} :=
      Real.contDiff_sin.comp_contDiffOn h2v
    exact (contDiffOn_pob (contDiffOn_fst.mul hc) (contDiffOn_fst.mul hs)
      ((contDiffOn_fst.mul hc).add hG) contDiffOn_fst).congr fun p _ ↦ exMeridian_pob p
  · intro p hp
    have hp' : 0 < p.1 := hp
    rcases firstFund_exMeridian hp' with ⟨hE, hF, hG⟩
    have hE_pos : 0 < firstFundE exMeridian p := by
      rw [hE]; exact div_pos (sq_pos_of_pos hp') (sq_pos_of_pos (by linarith))
    have hG_pos : 0 < firstFundG exMeridian p := by rw [hG]; positivity
    exact ⟨hE_pos, by rw [firstFundDisc_def, hF]; nlinarith⟩

end ConcreteMeridianFamily

section PrincipalReparametrization

/-- Principal coordinate change $(\bar u, \bar v) \mapsto (e^{\bar u - \bar v} - 1,
(\bar u + \bar v) / 2)$. -/
noncomputable def exPrincipalCoord (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (q.1 - q.2) - 1, (q.1 + q.2) / 2)

/-- Principal parametrization $z(\bar u, \bar v)$ of the concrete marginally trapped meridian
surface. -/
noncomputable def exPrincipalSurface (q : ℝ × ℝ) : Minkowski31 :=
  exMeridian (exPrincipalCoord q)

/-- Open half-plane domain $\{(\bar u, \bar v) \mid \bar v < \bar u\}$ where
$u = e^{\bar u - \bar v} - 1 > 0$. -/
def exDomain : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}

/-- Definitional unfolding of `exPrincipalCoord`. -/
theorem exPrincipalCoord_def (q : ℝ × ℝ) :
    exPrincipalCoord q = (Real.exp (q.1 - q.2) - 1, (q.1 + q.2) / 2) := by rfl
/-- Definitional unfolding of `exPrincipalSurface`. -/
theorem exPrincipalSurface_def (q : ℝ × ℝ) :
    exPrincipalSurface q = exMeridian (exPrincipalCoord q) := by rfl
/-- Definitional unfolding of `exDomain`. -/
theorem exDomain_def : exDomain = {q : ℝ × ℝ | q.2 < q.1} := by rfl
/-- Membership characterization for `exDomain`. -/
@[simp, grind =] theorem mem_exDomain_iff {q : ℝ × ℝ} : q ∈ exDomain ↔ q.2 < q.1 := by
  exact Iff.rfl
/-- `exDomain` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_exDomain : IsOpen exDomain := isOpen_lt continuous_snd continuous_fst

/-- First unit spacelike normal vector $n_1(u, v)$ from Section 6. -/
noncomputable def exN1Vec (_u v : ℝ) : Minkowski31 :=
  Real.cos (2 * v) • e1Vec + Real.sin (2 * v) • e2Vec + (2 * Real.cos v ^ 2) • xi1Vec

/-- Second unit timelike normal vector $n_2(u, v)$ from Section 6. -/
noncomputable def exN2Vec (u v : ℝ) : Minkowski31 :=
  ((u + 1) / u) •
    ((2 * Real.cos v ^ 2) • e1Vec + Real.sin (2 * v) • e2Vec +
      (2 * Real.cos v ^ 2 + u ^ 2 / (2 * (u + 1) ^ 2)) • xi1Vec + xi2Vec)

/-- Definitional unfolding of `exN1Vec`. -/
theorem exN1Vec_def (u v : ℝ) :
    exN1Vec u v =
      Real.cos (2 * v) • e1Vec + Real.sin (2 * v) • e2Vec + (2 * Real.cos v ^ 2) • xi1Vec := by rfl

/-- Definitional unfolding of `exN2Vec`. -/
theorem exN2Vec_def (u v : ℝ) :
    exN2Vec u v =
      ((u + 1) / u) •
        ((2 * Real.cos v ^ 2) • e1Vec + Real.sin (2 * v) • e2Vec +
          (2 * Real.cos v ^ 2 + u ^ 2 / (2 * (u + 1) ^ 2)) • xi1Vec + xi2Vec) := by rfl

private lemma exN1Vec_pob (u v : ℝ) :
    exN1Vec u v =
      Real.cos (2 * v) • e1Vec + Real.sin (2 * v) • e2Vec +
        (1 + Real.cos (2 * v)) • xi1Vec + (0 : ℝ) • xi2Vec := by
  rw [exN1Vec_def, zero_smul, add_zero, show 2 * Real.cos v ^ 2 = 1 + Real.cos (2 * v) by
    rw [Real.cos_two_mul]; ring]

private lemma exN2Vec_pob (u v : ℝ) :
    exN2Vec u v =
      ((u + 1) / u * (1 + Real.cos (2 * v))) • e1Vec +
        ((u + 1) / u * Real.sin (2 * v)) • e2Vec +
        ((u + 1) / u * (1 + Real.cos (2 * v) + u ^ 2 / (2 * (u + 1) ^ 2))) • xi1Vec +
        ((u + 1) / u) • xi2Vec := by
  rw [exN2Vec_def, show 2 * Real.cos v ^ 2 = 1 + Real.cos (2 * v) by rw [Real.cos_two_mul]; ring,
    smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]

/-- Orthonormality of `{exN1Vec u v, exN2Vec u v}`: $\langle n_1, n_1 \rangle = 1$,
$\langle n_2, n_2 \rangle = -1$, and $\langle n_1, n_2 \rangle = 0$ whenever $u \neq 0$ and
$u + 1 \neq 0$. -/
theorem exN1Vec_exN2Vec_gram {u v : ℝ} (hu : u ≠ 0) (hu1 : u + 1 ≠ 0) :
    minkowski31Inner (exN1Vec u v) (exN1Vec u v) = 1 ∧
    minkowski31Inner (exN2Vec u v) (exN2Vec u v) = -1 ∧
    minkowski31Inner (exN1Vec u v) (exN2Vec u v) = 0 := by
  have hsc : Real.sin (2 * v) * Real.sin (2 * v) = 1 - Real.cos (2 * v) ^ 2 := by
    rw [← sq, Real.sin_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [exN1Vec_pob, minkowski31Inner_pob, hsc]; ring
  · rw [exN2Vec_pob, minkowski31Inner_pob]
    field_simp [hu, hu1]; linear_combination 2 * (u + 1) ^ 2 * Real.sin_sq_add_cos_sq (2 * v)
  · rw [exN1Vec_pob, exN2Vec_pob, minkowski31Inner_pob]
    field_simp [hu, hu1]
    linear_combination 2 * (u + 1) ^ 2 * Real.sin_sq_add_cos_sq (2 * v)

private lemma exN1Vec_exN2Vec_gram_on_exDomain {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    minkowski31Inner
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2))
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = 1 ∧
    minkowski31Inner
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2))
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -1 ∧
    minkowski31Inner
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2))
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = 0 := by
  have hw : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
  exact exN1Vec_exN2Vec_gram (by linarith) (by linarith)

private noncomputable def exPrincipalModel (q : ℝ × ℝ) : Minkowski31 :=
  ((Real.exp (q.1 - q.2) - 1) * (1 + Real.cos (q.1 + q.2))) • e1Vec +
    ((Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e2Vec +
    ((Real.exp (q.1 - q.2) - 1) * (1 + Real.cos (q.1 + q.2)) +
      (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2)) + (q.1 - q.2)) • xi1Vec +
    (Real.exp (q.1 - q.2) - 1) • xi2Vec

private lemma exPrincipalSurface_eq_model (q : ℝ × ℝ) :
    exPrincipalSurface q = exPrincipalModel q := by
  rw [exPrincipalSurface_def, exMeridian_pob, exPrincipalCoord_def, exPrincipalModel]
  dsimp only
  have hw : 0 < Real.exp (q.1 - q.2) := Real.exp_pos _
  have h1u : 1 + (Real.exp (q.1 - q.2) - 1) = Real.exp (q.1 - q.2) := by ring
  have hG : exG (Real.exp (q.1 - q.2) - 1) =
      (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2)) + (q.1 - q.2) := by
    rw [exG_eq_of_pos (by linarith), h1u, Real.log_exp, ← Real.exp_neg,
      show -(q.1 - q.2) = q.2 - q.1 by ring]
    ring
  rw [show 2 * ((q.1 + q.2) / 2) = q.1 + q.2 by ring, hG]
  congr 2; ring

private lemma hasDerivAt_u_pack (u v : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (x - v)) (Real.exp (u - v)) u ∧
    HasDerivAt (fun x ↦ Real.exp (v - x)) (-Real.exp (v - u)) u ∧
    HasDerivAt (fun x ↦ Real.exp (x - v) - 1) (Real.exp (u - v)) u ∧
    HasDerivAt (fun x ↦ Real.cos (x + v)) (-Real.sin (u + v)) u ∧
    HasDerivAt (fun x ↦ 1 + Real.cos (x + v)) (-Real.sin (u + v)) u ∧
    HasDerivAt (fun x ↦ Real.sin (x + v)) (Real.cos (u + v)) u := by
  have hw : HasDerivAt (fun x ↦ Real.exp (x - v)) (Real.exp (u - v)) u := by
    simpa using ((hasDerivAt_id u).sub_const v).exp
  have hwi : HasDerivAt (fun x ↦ Real.exp (v - x)) (-Real.exp (v - u)) u := by
    simpa using ((hasDerivAt_id u).const_sub v).exp
  have hc0 : HasDerivAt (fun x ↦ Real.cos (x + v)) (-Real.sin (u + v)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (u + v)).comp u ((hasDerivAt_id u).add_const v)
  have hs : HasDerivAt (fun x ↦ Real.sin (x + v)) (Real.cos (u + v)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (u + v)).comp u ((hasDerivAt_id u).add_const v)
  exact ⟨hw, hwi, hw.sub_const 1, hc0, hc0.const_add 1, hs⟩

private lemma hasDerivAt_v_pack (u v : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (u - y)) (-Real.exp (u - v)) v ∧
    HasDerivAt (fun y ↦ Real.exp (y - u)) (Real.exp (v - u)) v ∧
    HasDerivAt (fun y ↦ Real.exp (u - y) - 1) (-Real.exp (u - v)) v ∧
    HasDerivAt (fun y ↦ Real.cos (u + y)) (-Real.sin (u + v)) v ∧
    HasDerivAt (fun y ↦ 1 + Real.cos (u + y)) (-Real.sin (u + v)) v ∧
    HasDerivAt (fun y ↦ Real.sin (u + y)) (Real.cos (u + v)) v := by
  have hw : HasDerivAt (fun y ↦ Real.exp (u - y)) (-Real.exp (u - v)) v := by
    simpa using ((hasDerivAt_id v).const_sub u).exp
  have hwi : HasDerivAt (fun y ↦ Real.exp (y - u)) (Real.exp (v - u)) v := by
    simpa using ((hasDerivAt_id v).sub_const u).exp
  have hc0 : HasDerivAt (fun y ↦ Real.cos (u + y)) (-Real.sin (u + v)) v := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (u + v)).comp v ((hasDerivAt_id v).const_add u)
  have hs : HasDerivAt (fun y ↦ Real.sin (u + y)) (Real.cos (u + v)) v := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (u + v)).comp v ((hasDerivAt_id v).const_add u)
  exact ⟨hw, hwi, hw.sub_const 1, hc0, hc0.const_add 1, hs⟩

private lemma exPrincipalSurface_partialU (q : ℝ × ℝ) :
    partialU exPrincipalSurface q =
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e1Vec +
        (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) • e2Vec +
        (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2) -
          (1 / 2) * (Real.exp (q.2 - q.1) + Real.exp (q.1 - q.2)) + 1) • xi1Vec +
        Real.exp (q.1 - q.2) • xi2Vec := by
  rw [partialU_def, show (fun u ↦ exPrincipalSurface (u, q.2)) = _ from
    funext fun u ↦ exPrincipalSurface_eq_model (u, q.2)]
  rcases hasDerivAt_u_pack q.1 q.2 with ⟨hw, hwi, hu, _, hc, hs⟩
  have h1 : HasDerivAt (fun u ↦ (Real.exp (u - q.2) - 1) * (1 + Real.cos (u + q.2)))
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) q.1 := by
    convert hu.mul hc using 1; ring
  have h2 : HasDerivAt (fun u ↦ (Real.exp (u - q.2) - 1) * Real.sin (u + q.2))
      (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) q.1 := hu.mul hs
  have h3 : HasDerivAt (fun u ↦ (Real.exp (u - q.2) - 1) * (1 + Real.cos (u + q.2)) +
      (1 / 2) * (Real.exp (q.2 - u) - Real.exp (u - q.2)) + (u - q.2))
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2) -
        (1 / 2) * (Real.exp (q.2 - q.1) + Real.exp (q.1 - q.2)) + 1) q.1 := by
    convert (h1.add ((hwi.sub hw).const_mul (1 / 2))).add ((hasDerivAt_id q.1).sub_const q.2)
      using 1
    · funext u; dsimp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  exact (hasDerivAt_pob h1 h2 h3 hu).deriv

private lemma exPrincipalSurface_partialV (q : ℝ × ℝ) :
    partialV exPrincipalSurface q =
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e1Vec +
        (-Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) • e2Vec +
        (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2) +
          (1 / 2) * (Real.exp (q.2 - q.1) + Real.exp (q.1 - q.2)) - 1) • xi1Vec +
        (-Real.exp (q.1 - q.2)) • xi2Vec := by
  rw [partialV_def, show (fun v ↦ exPrincipalSurface (q.1, v)) = _ from
    funext fun v ↦ exPrincipalSurface_eq_model (q.1, v)]
  rcases hasDerivAt_v_pack q.1 q.2 with ⟨hw, hwi, hu, _, hc, hs⟩
  have h1 : HasDerivAt (fun v ↦ (Real.exp (q.1 - v) - 1) * (1 + Real.cos (q.1 + v)))
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) q.2 := by
    convert hu.mul hc using 1; ring
  have h2 : HasDerivAt (fun v ↦ (Real.exp (q.1 - v) - 1) * Real.sin (q.1 + v))
      (-Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) q.2 := hu.mul hs
  have h3 : HasDerivAt (fun v ↦ (Real.exp (q.1 - v) - 1) * (1 + Real.cos (q.1 + v)) +
      (1 / 2) * (Real.exp (v - q.1) - Real.exp (q.1 - v)) + (q.1 - v))
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2) +
        (1 / 2) * (Real.exp (q.2 - q.1) + Real.exp (q.1 - q.2)) - 1) q.2 := by
    convert (h1.add ((hwi.sub hw).const_mul (1 / 2))).add ((hasDerivAt_id q.2).const_sub q.1)
      using 1
    · funext v; dsimp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  exact (hasDerivAt_pob h1 h2 h3 hu).deriv

private lemma exp_sub_mul_exp_sub (a b : ℝ) :
    Real.exp (a - b) * Real.exp (b - a) = 1 := by
  rw [← Real.exp_add, show a - b + (b - a) = 0 by ring, Real.exp_zero]

/-- First fundamental form $\bar E = 2(e^{\bar u - \bar v} - 1)^2$, $\bar F = 0$,
$\bar G = 2(e^{\bar u - \bar v} - 1)^2$ of `exPrincipalSurface` on `exDomain`. -/
theorem firstFund_exPrincipalSurface {q : ℝ × ℝ} (_hq : q ∈ exDomain) :
    firstFundE exPrincipalSurface q = 2 * (Real.exp (q.1 - q.2) - 1) ^ 2 ∧
    firstFundF exPrincipalSurface q = 0 ∧
    firstFundG exPrincipalSurface q = 2 * (Real.exp (q.1 - q.2) - 1) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (q.1 + q.2)
  have hex := exp_sub_mul_exp_sub q.1 q.2
  refine ⟨?_, ?_, ?_⟩
  · rw [firstFundE_def, exPrincipalSurface_partialU, minkowski31Inner_pob]
    linear_combination (Real.exp (q.1 - q.2) ^ 2 + (Real.exp (q.1 - q.2) - 1) ^ 2) * hsc + hex
  · rw [firstFundF_def, exPrincipalSurface_partialU, exPrincipalSurface_partialV,
      minkowski31Inner_pob]
    linear_combination ((Real.exp (q.1 - q.2) - 1) ^ 2 - Real.exp (q.1 - q.2) ^ 2) * hsc - hex
  · rw [firstFundG_def, exPrincipalSurface_partialV, minkowski31Inner_pob]
    linear_combination (Real.exp (q.1 - q.2) ^ 2 + (Real.exp (q.1 - q.2) - 1) ^ 2) * hsc + hex

private lemma isSpacelikeSurfaceOn_exPrincipalSurface :
    IsSpacelikeSurfaceOn exPrincipalSurface exDomain := by
  refine ⟨isOpen_exDomain, ?_, ?_⟩
  · have hsub : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 - q.2) exDomain :=
      contDiffOn_fst.sub contDiffOn_snd
    have hadd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 + q.2) exDomain :=
      contDiffOn_fst.add contDiffOn_snd
    have hw : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (q.1 - q.2)) exDomain :=
      Real.contDiff_exp.comp_contDiffOn hsub
    have hwi : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1)) exDomain :=
      Real.contDiff_exp.comp_contDiffOn (contDiffOn_snd.sub contDiffOn_fst)
    have hu : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (q.1 - q.2) - 1) exDomain :=
      hw.sub contDiffOn_const
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ 1 + Real.cos (q.1 + q.2)) exDomain :=
      contDiffOn_const.add (Real.contDiff_cos.comp_contDiffOn hadd)
    have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sin (q.1 + q.2)) exDomain :=
      Real.contDiff_sin.comp_contDiffOn hadd
    exact (contDiffOn_pob (hu.mul hc) (hu.mul hs)
      (((hu.mul hc).add (contDiffOn_const.mul (hwi.sub hw))).add hsub) hu).congr
        fun q _ ↦ exPrincipalSurface_eq_model q
  · intro q hq
    rcases firstFund_exPrincipalSurface hq with ⟨hE, hF, hG⟩
    have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
      have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
      linarith
    have hE_pos : 0 < firstFundE exPrincipalSurface q := by rw [hE]; positivity
    have hG_pos : 0 < firstFundG exPrincipalSurface q := by rw [hG]; positivity
    exact ⟨hE_pos, by rw [firstFundDisc_def, hF]; nlinarith⟩

/-- `exN1Vec` belongs to `normalSubspace exPrincipalSurface q` on `exDomain`. -/
theorem exN1Vec_mem_normalSubspace {q : ℝ × ℝ} (_hq : q ∈ exDomain) :
    exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) ∈
      normalSubspace exPrincipalSurface q := by
  have h2v : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 := by ring
  have hsc := Real.sin_sq_add_cos_sq (q.1 + q.2)
  refine ⟨?_, ?_⟩
  · rw [exN1Vec_pob, h2v, exPrincipalSurface_partialU, minkowski31Inner_pob]
    linear_combination Real.exp (q.1 - q.2) * hsc
  · rw [exN1Vec_pob, h2v, exPrincipalSurface_partialV, minkowski31Inner_pob]
    linear_combination -Real.exp (q.1 - q.2) * hsc

/-- `exN2Vec` belongs to `normalSubspace exPrincipalSurface q` on `exDomain`. -/
theorem exN2Vec_mem_normalSubspace {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) ∈
      normalSubspace exPrincipalSurface q := by
  have h2v : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 := by ring
  have hsc := Real.sin_sq_add_cos_sq (q.1 + q.2)
  have hex := exp_sub_mul_exp_sub q.1 q.2
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hw_pos : 0 < Real.exp (q.1 - q.2) := Real.exp_pos _
  have hu1 : Real.exp (q.1 - q.2) - 1 + 1 = Real.exp (q.1 - q.2) := by ring
  refine ⟨?_, ?_⟩
  · rw [exN2Vec_pob, h2v, hu1, exPrincipalSurface_partialU, minkowski31Inner_pob]
    field_simp [hu_pos.ne', hw_pos.ne']
    linear_combination 2 * Real.exp (q.1 - q.2) ^ 2 * hsc + hex
  · rw [exN2Vec_pob, h2v, hu1, exPrincipalSurface_partialV, minkowski31Inner_pob]
    field_simp [hu_pos.ne', hw_pos.ne']
    linear_combination -2 * Real.exp (q.1 - q.2) ^ 2 * hsc - hex

private lemma exPrincipalSurface_partialUU (q : ℝ × ℝ) :
    partialU (partialU exPrincipalSurface) q =
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) • e1Vec +
        (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
          2 * Real.exp (q.1 - q.2) * Real.cos (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e2Vec +
        (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) +
          (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) • xi1Vec +
        Real.exp (q.1 - q.2) • xi2Vec := by
  rw [partialU_def, show (fun u ↦ partialU exPrincipalSurface (u, q.2)) = _ from
    funext fun u ↦ exPrincipalSurface_partialU (u, q.2)]
  rcases hasDerivAt_u_pack q.1 q.2 with ⟨hw, hwi, hu, hc0, hc, hs⟩
  have h1 : HasDerivAt (fun u ↦ Real.exp (u - q.2) * (1 + Real.cos (u + q.2)) -
      (Real.exp (u - q.2) - 1) * Real.sin (u + q.2))
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) q.1 := by
    convert (hw.mul hc).sub (hu.mul hs) using 1; ring
  have h2 : HasDerivAt (fun u ↦ Real.exp (u - q.2) * Real.sin (u + q.2) +
      (Real.exp (u - q.2) - 1) * Real.cos (u + q.2))
      (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) +
        2 * Real.exp (q.1 - q.2) * Real.cos (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) q.1 := by
    convert (hw.mul hs).add (hu.mul hc0) using 1; ring
  have h3 : HasDerivAt (fun u ↦ Real.exp (u - q.2) * (1 + Real.cos (u + q.2)) -
      (Real.exp (u - q.2) - 1) * Real.sin (u + q.2) -
      (1 / 2) * (Real.exp (q.2 - u) + Real.exp (u - q.2)) + 1)
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) +
        (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) q.1 := by
    convert (h1.sub ((hwi.add hw).const_mul (1 / 2))).add_const 1 using 1; ring
  exact (hasDerivAt_pob h1 h2 h3 hw).deriv

private lemma exPrincipalSurface_partialVV (q : ℝ × ℝ) :
    partialV (partialV exPrincipalSurface) q =
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) +
          2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) • e1Vec +
        (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          2 * Real.exp (q.1 - q.2) * Real.cos (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e2Vec +
        (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) +
          2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) +
          (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) • xi1Vec +
        Real.exp (q.1 - q.2) • xi2Vec := by
  rw [partialV_def, show (fun v ↦ partialV exPrincipalSurface (q.1, v)) = _ from
    funext fun v ↦ exPrincipalSurface_partialV (q.1, v)]
  rcases hasDerivAt_v_pack q.1 q.2 with ⟨hw, hwi, hu, hc0, hc, hs⟩
  have hwn : HasDerivAt (fun v ↦ -Real.exp (q.1 - v)) (Real.exp (q.1 - q.2)) q.2 := by
    simpa [Pi.neg_def] using hw.neg
  have h1 : HasDerivAt (fun v ↦ -Real.exp (q.1 - v) * (1 + Real.cos (q.1 + v)) -
      (Real.exp (q.1 - v) - 1) * Real.sin (q.1 + v))
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) +
        2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) q.2 := by
    convert (hwn.mul hc).sub (hu.mul hs) using 1; ring
  have h2 : HasDerivAt (fun v ↦ -Real.exp (q.1 - v) * Real.sin (q.1 + v) +
      (Real.exp (q.1 - v) - 1) * Real.cos (q.1 + v))
      (Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        2 * Real.exp (q.1 - q.2) * Real.cos (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) q.2 := by
    convert (hwn.mul hs).add (hu.mul hc0) using 1; ring
  have h3 : HasDerivAt (fun v ↦ -Real.exp (q.1 - v) * (1 + Real.cos (q.1 + v)) -
      (Real.exp (q.1 - v) - 1) * Real.sin (q.1 + v) +
      (1 / 2) * (Real.exp (v - q.1) + Real.exp (q.1 - v)) - 1)
      (Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) +
        2 * Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) +
        (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) q.2 := by
    convert (h1.add ((hwi.add hw).const_mul (1 / 2))).sub_const 1 using 1
  exact (hasDerivAt_pob h1 h2 h3 hwn).deriv

private lemma exPrincipalSurface_partialUV (q : ℝ × ℝ) :
    partialU (partialV exPrincipalSurface) q =
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) • e1Vec +
        (-Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
          (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) • e2Vec +
        (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
          (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) -
          (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) • xi1Vec +
        (-Real.exp (q.1 - q.2)) • xi2Vec := by
  rw [partialU_def, show (fun u ↦ partialV exPrincipalSurface (u, q.2)) = _ from
    funext fun u ↦ exPrincipalSurface_partialV (u, q.2)]
  rcases hasDerivAt_u_pack q.1 q.2 with ⟨hw, hwi, hu, hc0, hc, hs⟩
  have hwn : HasDerivAt (fun u ↦ -Real.exp (u - q.2)) (-Real.exp (q.1 - q.2)) q.1 := by
    simpa [Pi.neg_def] using hw.neg
  have h1 : HasDerivAt (fun u ↦ -Real.exp (u - q.2) * (1 + Real.cos (u + q.2)) -
      (Real.exp (u - q.2) - 1) * Real.sin (u + q.2))
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2)) q.1 := by
    convert (hwn.mul hc).sub (hu.mul hs) using 1; ring
  have h2 : HasDerivAt (fun u ↦ -Real.exp (u - q.2) * Real.sin (u + q.2) +
      (Real.exp (u - q.2) - 1) * Real.cos (u + q.2))
      (-Real.exp (q.1 - q.2) * Real.sin (q.1 + q.2) -
        (Real.exp (q.1 - q.2) - 1) * Real.sin (q.1 + q.2)) q.1 := by
    convert (hwn.mul hs).add (hu.mul hc0) using 1; ring
  have h3 : HasDerivAt (fun u ↦ -Real.exp (u - q.2) * (1 + Real.cos (u + q.2)) -
      (Real.exp (u - q.2) - 1) * Real.sin (u + q.2) +
      (1 / 2) * (Real.exp (q.2 - u) + Real.exp (u - q.2)) - 1)
      (-Real.exp (q.1 - q.2) * (1 + Real.cos (q.1 + q.2)) -
        (Real.exp (q.1 - q.2) - 1) * Real.cos (q.1 + q.2) -
        (1 / 2) * (Real.exp (q.2 - q.1) - Real.exp (q.1 - q.2))) q.1 := by
    convert (h1.add ((hwi.add hw).const_mul (1 / 2))).sub_const 1 using 1; ring
  exact (hasDerivAt_pob h1 h2 h3 hwn).deriv

private lemma normalProj_eq_of_orthonormal_normalBasis {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D)
    {n₁ n₂ : Minkowski31} (hn₁ : n₁ ∈ normalSubspace z p) (hn₂ : n₂ ∈ normalSubspace z p)
    (h11 : minkowski31Inner n₁ n₁ = 1) (h22 : minkowski31Inner n₂ n₂ = -1)
    (h12 : minkowski31Inner n₁ n₂ = 0) (w : Minkowski31) :
    normalProj z p w = minkowski31Inner w n₁ • n₁ - minkowski31Inner w n₂ • n₂ := by
  have hΔ := hz.firstFundDisc_ne_zero hp
  let r := normalProj z p w - (minkowski31Inner w n₁ • n₁ - minkowski31Inner w n₂ • n₂)
  have hr_mem : r ∈ normalSubspace z p :=
    Submodule.sub_mem _ (normalProj_mem_normalSubspace hΔ w)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hn₁) (Submodule.smul_mem _ _ hn₂))
  have hwn1 : minkowski31Inner (normalProj z p w) n₁ = minkowski31Inner w n₁ := by
    rw [normalProj_apply, minkowski31Inner_sub_left,
      minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p w) hn₁, sub_zero]
  have hwn2 : minkowski31Inner (normalProj z p w) n₂ = minkowski31Inner w n₂ := by
    rw [normalProj_apply, minkowski31Inner_sub_left,
      minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p w) hn₂, sub_zero]
  have hr1 : minkowski31Inner r n₁ = 0 := by
    dsimp only [r]
    rw [minkowski31Inner_sub_left, minkowski31Inner_sub_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hwn1, h11, minkowski31Inner_comm n₂ n₁, h12]; ring
  have hr2 : minkowski31Inner r n₂ = 0 := by
    dsimp only [r]
    rw [minkowski31Inner_sub_left, minkowski31Inner_sub_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hwn2, h12, h22]; ring
  have hli : LinearIndependent ℝ ![n₁, n₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    have h1 := congr_arg (minkowski31Inner · n₁) hc
    have h2 := congr_arg (minkowski31Inner · n₂) hc
    simp only [minkowski31Inner_add_left, minkowski31Inner_smul_left, minkowski31Inner_zero_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, h11, h22, h12, minkowski31Inner_comm n₂ n₁]
      at h1 h2
    intro i; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  let S : Submodule ℝ (normalSubspace z p) :=
    Submodule.span ℝ (Set.range ![(⟨n₁, hn₁⟩ : normalSubspace z p), ⟨n₂, hn₂⟩])
  have hli' : LinearIndependent ℝ ![(⟨n₁, hn₁⟩ : normalSubspace z p), ⟨n₂, hn₂⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' := congr_arg Subtype.val hc
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      ZeroMemClass.coe_zero] at hc'
    exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hc')
  have hrange : Set.range ![(⟨n₁, hn₁⟩ : normalSubspace z p), ⟨n₂, hn₂⟩] =
      {⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩} := by ext x; simp [or_comm]
  have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq
    (((finrank_span_eq_card hli').trans (Fintype.card_fin 2)).trans
      (hz.finrank_normalSubspace hp).symm)
  have hr_zero : r = 0 := by
    apply eq_zero_of_forall_minkowski31Inner; intro v
    rw [← tangentProj_add_normalProj z p v, minkowski31Inner_add_right,
      minkowski31Inner_comm r (tangentProj z p v),
      minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p v) hr_mem,
      zero_add]
    have hmem : (⟨normalProj z p v, normalProj_mem_normalSubspace hΔ v⟩ : normalSubspace z p) ∈
        Submodule.span ℝ {⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩} := by
      rw [← hrange]; change _ ∈ S; rw [htop]; exact Submodule.mem_top
    rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
    have hv_eq : normalProj z p v = a • n₁ + b • n₂ := by
      simpa using (congr_arg Subtype.val hab).symm
    rw [hv_eq, minkowski31Inner_add_right, minkowski31Inner_smul_right,
      minkowski31Inner_smul_right, hr1, hr2]; ring
  exact sub_eq_zero.mp hr_zero

private lemma exPrincipalSurface_normalProj_derivs {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    normalProj exPrincipalSurface q (partialU (partialU exPrincipalSurface) q) =
      (-(Real.exp (q.1 - q.2) - 1)) •
        (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) -
          exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) ∧
    normalProj exPrincipalSurface q (partialV (partialV exPrincipalSurface) q) =
      (-(Real.exp (q.1 - q.2) - 1)) •
        (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) -
          exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) ∧
    normalProj exPrincipalSurface q (partialU (partialV exPrincipalSurface) q) =
      (-(Real.exp (q.1 - q.2) - 1)) • exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) +
        (Real.exp (q.1 - q.2) + 1) • exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) := by
  have hw_pos : 0 < Real.exp (q.1 - q.2) := Real.exp_pos _
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hu1 : Real.exp (q.1 - q.2) - 1 + 1 = Real.exp (q.1 - q.2) := by ring
  have h2v : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 := by ring
  have hgram := exN1Vec_exN2Vec_gram_on_exDomain hq
  have hproj := normalProj_eq_of_orthonormal_normalBasis isSpacelikeSurfaceOn_exPrincipalSurface hq
    (exN1Vec_mem_normalSubspace hq) (exN2Vec_mem_normalSubspace hq)
    hgram.1 hgram.2.1 hgram.2.2
  have hsc := Real.sin_sq_add_cos_sq (q.1 + q.2)
  have hex := exp_sub_mul_exp_sub q.1 q.2
  have huu1 : minkowski31Inner (partialU (partialU exPrincipalSurface) q)
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) - 1) := by
    rw [exPrincipalSurface_partialUU, exN1Vec_pob, h2v, minkowski31Inner_pob]
    linear_combination hsc
  have hvv1 : minkowski31Inner (partialV (partialV exPrincipalSurface) q)
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) - 1) := by
    rw [exPrincipalSurface_partialVV, exN1Vec_pob, h2v, minkowski31Inner_pob]
    linear_combination hsc
  have huv1 : minkowski31Inner (partialU (partialV exPrincipalSurface) q)
      (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) - 1) := by
    rw [exPrincipalSurface_partialUV, exN1Vec_pob, h2v, minkowski31Inner_pob]
    linear_combination (-2 * Real.exp (q.1 - q.2) + 1) * hsc
  have huu2 : minkowski31Inner (partialU (partialU exPrincipalSurface) q)
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) - 1) := by
    rw [exPrincipalSurface_partialUU, exN2Vec_pob, h2v, hu1, minkowski31Inner_pob]
    field_simp [hu_pos.ne', hw_pos.ne']
    linear_combination 2 * Real.exp (q.1 - q.2) * hsc - hex
  have hvv2 : minkowski31Inner (partialV (partialV exPrincipalSurface) q)
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) - 1) := by
    rw [exPrincipalSurface_partialVV, exN2Vec_pob, h2v, hu1, minkowski31Inner_pob]
    field_simp [hu_pos.ne', hw_pos.ne']
    linear_combination 2 * Real.exp (q.1 - q.2) * hsc - hex
  have huv2 : minkowski31Inner (partialU (partialV exPrincipalSurface) q)
      (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) = -(Real.exp (q.1 - q.2) + 1) := by
    rw [exPrincipalSurface_partialUV, exN2Vec_pob, h2v, hu1, minkowski31Inner_pob]
    field_simp [hu_pos.ne', hw_pos.ne']
    linear_combination (2 * Real.exp (q.1 - q.2) - 4 * Real.exp (q.1 - q.2) ^ 2) * hsc + hex
  refine ⟨?_, ?_, ?_⟩
  · rw [hproj, huu1, huu2, smul_sub]
  · rw [hproj, hvv1, hvv2, smul_sub]
  · rw [hproj, huv1, huv2, neg_smul, neg_smul, sub_neg_eq_add]

/-- Mean curvature vector of `exPrincipalSurface` on `exDomain`:
$H = -\frac{1}{2u}(n_1 - n_2)$ (correcting the sign typo $n_1 + n_2$ in Section 6). -/
theorem meanCurvatureVec_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    meanCurvatureVec exPrincipalSurface q =
      -(1 / (2 * (Real.exp (q.1 - q.2) - 1))) •
        (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) -
          exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  rcases firstFund_exPrincipalSurface hq with ⟨hE, hF, hG⟩
  rcases exPrincipalSurface_normalProj_derivs hq with ⟨huu, hvv, _⟩
  rw [meanCurvatureVec_def, firstFundDisc_def, hE, hF, hG]
  simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, sub_zero,
    huu, hvv]
  rw [smul_smul, smul_smul, ← add_smul, smul_smul]
  congr 1; field_simp [hu_pos.ne']; ring

/-- Refutation of the paper's sign formula $H = -\frac{1}{2u}(n_1 + n_2)$ (Section 6, lines 794
and 809) at every point `q ∈ exDomain`. -/
theorem paper_meanCurvature_sign_ne {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    -(1 / (2 * (Real.exp (q.1 - q.2) - 1))) •
        (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) +
          exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) ≠
      meanCurvatureVec exPrincipalSurface q := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hgram := exN1Vec_exN2Vec_gram_on_exDomain hq
  intro heq
  rw [meanCurvatureVec_exPrincipalSurface hq] at heq
  have hpair := congr_arg
    (minkowski31Inner · (exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2))) heq
  simp only [minkowski31Inner_smul_left, minkowski31Inner_add_left, minkowski31Inner_sub_left,
    hgram.2.1, hgram.2.2] at hpair
  have hinv : 0 < 1 / (2 * (Real.exp (q.1 - q.2) - 1)) := by positivity
  linarith

private lemma isMarginallyTrappedOn_exPrincipalSurface :
    IsMarginallyTrappedOn exPrincipalSurface exDomain := by
  refine ⟨isSpacelikeSurfaceOn_exPrincipalSurface, fun q hq ↦ ?_⟩
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hgram := exN1Vec_exN2Vec_gram_on_exDomain hq
  rw [meanCurvatureVec_exPrincipalSurface hq]
  refine ⟨?_, ?_⟩
  · intro h0
    have hpair := congr_arg
      (minkowski31Inner · (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2))) h0
    simp only [minkowski31Inner_smul_left, minkowski31Inner_sub_left, minkowski31Inner_zero_left,
      hgram.1, minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _), hgram.2.2] at hpair
    have hinv : 0 < 1 / (2 * (Real.exp (q.1 - q.2) - 1)) := by positivity
    linarith
  · simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_sub_left,
      minkowski31Inner_sub_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    ring

/-- Conjugate null normal of `exPrincipalSurface` on `exDomain`:
$N_2 = u(n_1 + n_2)$ (correcting the sign typo $n_1 - n_2$ in Section 6, line 811). -/
theorem conjugateNullNormal_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    conjugateNullNormal exPrincipalSurface q =
      (Real.exp (q.1 - q.2) - 1) •
        (exN1Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2) +
          exN2Vec (Real.exp (q.1 - q.2) - 1) ((q.1 + q.2) / 2)) := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hgram := exN1Vec_exN2Vec_gram_on_exDomain hq
  symm
  refine isMarginallyTrappedOn_exPrincipalSurface.eq_conjugateNullNormal_of_mem_normalSubspace hq
    (Submodule.smul_mem _ _
      (Submodule.add_mem _ (exN1Vec_mem_normalSubspace hq) (exN2Vec_mem_normalSubspace hq))) ?_ ?_
  · simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_add_left,
      minkowski31Inner_add_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    ring
  · rw [meanCurvatureVec_exPrincipalSurface hq]
    simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_sub_left,
      minkowski31Inner_add_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    field_simp [hu_pos.ne']; ring

/-- $(\bar u, \bar v)$ are principal parameters of `exPrincipalSurface` on `exDomain`. -/
theorem isPrincipalParamOn_exPrincipalSurface :
    IsPrincipalParamOn exPrincipalSurface exDomain := by
  refine ⟨isMarginallyTrappedOn_exPrincipalSurface, fun q hq ↦ ?_⟩
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hgram := exN1Vec_exN2Vec_gram_on_exDomain hq
  rcases firstFund_exPrincipalSurface hq with ⟨_, hF, _⟩
  rcases exPrincipalSurface_normalProj_derivs hq with ⟨huu, hvv, huv⟩
  refine ⟨hF, ?_, ?_, ?_⟩
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_smul, huu]
    rw [meanCurvatureVec_exPrincipalSurface hq]
    simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_sub_left,
      minkowski31Inner_sub_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    ring
  · simp only [secondFundForm_def, mul_one, mul_zero, zero_add, zero_smul, hvv]
    rw [meanCurvatureVec_exPrincipalSurface hq]
    simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_sub_left,
      minkowski31Inner_sub_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    ring
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, huv]
    rw [meanCurvatureVec_exPrincipalSurface hq]
    simp only [minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_add_left,
      minkowski31Inner_sub_right, hgram.1, hgram.2.1, hgram.2.2,
      minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)]
    rw [show -(1 / (2 * (Real.exp (q.1 - q.2) - 1))) *
        (1 * (-(Real.exp (q.1 - q.2) - 1) * 1 + (Real.exp (q.1 - q.2) + 1) * 0) -
          1 * (-(Real.exp (q.1 - q.2) - 1) * 0 + (Real.exp (q.1 - q.2) + 1) * -1)) =
        -(1 / (Real.exp (q.1 - q.2) - 1)) by field_simp [hu_pos.ne']; ring]
    exact neg_ne_zero.mpr (one_div_ne_zero hu_pos.ne')

/-- Geometric invariant $\nu = 0$ of `exPrincipalSurface` on `exDomain`. -/
theorem geomNu_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    geomNu exPrincipalSurface q = 0 := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hcomp := (isPrincipalParamOn_exPrincipalSurface.secondFundForm_components hq).1
  have hgram := isPrincipalParamOn_exPrincipalSurface.frame_gram hq
  have hE := (firstFund_exPrincipalSurface hq).1
  have huu := (exPrincipalSurface_normalProj_derivs hq).1
  have h11 : secondFundForm exPrincipalSurface q (1, 0) (1, 0) =
      (2 * (Real.exp (q.1 - q.2) - 1) ^ 2) • geomN1 exPrincipalSurface q := by
    simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_smul, huu]
    rw [geomN1_def, meanCurvatureVec_exPrincipalSurface hq, smul_smul, smul_smul]
    congr 1; field_simp [hu_pos.ne']
  rw [h11, hE] at hcomp
  have hpair := congr_arg (minkowski31Inner · (geomN2 exPrincipalSurface q)) hcomp
  simp only [minkowski31Inner_smul_left, hgram.2.2.2.2.2.1] at hpair
  have h2u : 0 < 2 * (Real.exp (q.1 - q.2) - 1) ^ 2 := by positivity
  nlinarith

/-- Geometric invariant $\lambda = e^{\bar u - \bar v} / (e^{\bar u - \bar v} - 1)$ of
`exPrincipalSurface` on `exDomain`. -/
theorem geomLambda_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    geomLambda exPrincipalSurface q =
      Real.exp (q.1 - q.2) / (Real.exp (q.1 - q.2) - 1) := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hcomp := (isPrincipalParamOn_exPrincipalSurface.secondFundForm_components hq).2.1
  have hgram := isPrincipalParamOn_exPrincipalSurface.frame_gram hq
  have hgramN := exN1Vec_exN2Vec_gram_on_exDomain hq
  rcases firstFund_exPrincipalSurface hq with ⟨hE, _, hG⟩
  have huv := (exPrincipalSurface_normalProj_derivs hq).2.2
  have hpair := congr_arg (minkowski31Inner · (geomN2 exPrincipalSurface q)) hcomp
  rw [hE, hG] at hpair
  have hsq : Real.sqrt (2 * (Real.exp (q.1 - q.2) - 1) ^ 2) *
      Real.sqrt (2 * (Real.exp (q.1 - q.2) - 1) ^ 2) = 2 * (Real.exp (q.1 - q.2) - 1) ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, huv,
    minkowski31Inner_smul_left, minkowski31Inner_add_left, hgram.2.2.2.2.1,
    hgram.2.2.2.2.2.1, mul_zero] at hpair
  rw [geomN2_def, conjugateNullNormal_exPrincipalSurface hq] at hpair
  simp only [minkowski31Inner_smul_right, minkowski31Inner_add_right, hgramN.1, hgramN.2.1,
    hgramN.2.2, minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)] at hpair
  rw [hsq] at hpair
  have h2u : 0 < 2 * (Real.exp (q.1 - q.2) - 1) := by positivity
  have heq : (Real.exp (q.1 - q.2) - 1) * geomLambda exPrincipalSurface q =
      Real.exp (q.1 - q.2) := by nlinarith
  field_simp [hu_pos.ne']; linarith

/-- Geometric invariant $\mu = 1 / (2 (e^{\bar u - \bar v} - 1)^3)$ of `exPrincipalSurface` on
`exDomain`. -/
theorem geomMu_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    geomMu exPrincipalSurface q = 1 / (2 * (Real.exp (q.1 - q.2) - 1) ^ 3) := by
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by
    have : 1 < Real.exp (q.1 - q.2) := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
    linarith
  have hcomp := (isPrincipalParamOn_exPrincipalSurface.secondFundForm_components hq).2.1
  have hgram := isPrincipalParamOn_exPrincipalSurface.frame_gram hq
  have hgramN := exN1Vec_exN2Vec_gram_on_exDomain hq
  rcases firstFund_exPrincipalSurface hq with ⟨hE, _, hG⟩
  have huv := (exPrincipalSurface_normalProj_derivs hq).2.2
  have hpair := congr_arg (minkowski31Inner · (geomN1 exPrincipalSurface q)) hcomp
  rw [hE, hG] at hpair
  have hsq : Real.sqrt (2 * (Real.exp (q.1 - q.2) - 1) ^ 2) *
      Real.sqrt (2 * (Real.exp (q.1 - q.2) - 1) ^ 2) = 2 * (Real.exp (q.1 - q.2) - 1) ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, huv,
    minkowski31Inner_smul_left, minkowski31Inner_add_left, hgram.2.2.2.1,
    minkowski31Inner_comm (geomN2 exPrincipalSurface q) (geomN1 exPrincipalSurface q),
    hgram.2.2.2.2.2.1, mul_zero, zero_add] at hpair
  rw [geomN1_def, meanCurvatureVec_exPrincipalSurface hq] at hpair
  simp only [minkowski31Inner_smul_right, minkowski31Inner_sub_right, hgramN.1, hgramN.2.1,
    hgramN.2.2, minkowski31Inner_comm (exN2Vec _ _) (exN1Vec _ _)] at hpair
  rw [hsq] at hpair
  field_simp [hu_pos.ne'] at hpair ⊢
  nlinarith

/-- `exPrincipalSurface` is a marginally trapped surface of general type on `exDomain`. -/
theorem isGeneralTypeOn_exPrincipalSurface :
    IsGeneralTypeOn exPrincipalSurface exDomain := by
  rw [isPrincipalParamOn_exPrincipalSurface.isGeneralTypeOn_iff_four_mul]
  intro q hq
  rw [geomNu_exPrincipalSurface hq, geomLambda_exPrincipalSurface hq]
  set w := Real.exp (q.1 - q.2)
  have hw_gt : 1 < w := Real.one_lt_exp_iff.mpr (sub_pos.mpr hq)
  have hu_pos : 0 < w - 1 := by linarith
  have hpos : 0 < 4 * (0 : ℝ) ^ 2 + 4 * (w / (w - 1)) ^ 2 - 1 := by
    have hfac : 4 * (0 : ℝ) ^ 2 + 4 * (w / (w - 1)) ^ 2 - 1 =
        (3 * w - 1) * (w + 1) / (w - 1) ^ 2 := by field_simp [hu_pos.ne']; ring
    rw [hfac]
    exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hu_pos)
  exact hpos.ne'

/-- Second fundamental form identities in the principal orthonormal frame $\{X, Y, N_1, N_2\}$ on
`exDomain`: $\sigma(X, X) = N_1$, $\sigma(Y, Y) = N_1$, and
$\sigma(X, Y) = \lambda N_1 + \mu N_2$. -/
theorem secondFundForm_exPrincipalSurface_frame {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    let Xc : ℝ × ℝ := ((Real.sqrt (firstFundE exPrincipalSurface q))⁻¹, 0)
    let Yc : ℝ × ℝ := (0, (Real.sqrt (firstFundG exPrincipalSurface q))⁻¹)
    secondFundForm exPrincipalSurface q Xc Xc = geomN1 exPrincipalSurface q ∧
    secondFundForm exPrincipalSurface q Yc Yc = geomN1 exPrincipalSurface q ∧
    secondFundForm exPrincipalSurface q Xc Yc =
      geomLambda exPrincipalSurface q • geomN1 exPrincipalSurface q +
        geomMu exPrincipalSurface q • geomN2 exPrincipalSurface q := by
  have hE := isPrincipalParamOn_exPrincipalSurface.isSpacelikeSurfaceOn.firstFundE_pos hq
  have hG := isPrincipalParamOn_exPrincipalSurface.isSpacelikeSurfaceOn.firstFundG_pos hq
  have hcomp := isPrincipalParamOn_exPrincipalSurface.secondFundForm_components hq
  have hnu := geomNu_exPrincipalSurface hq
  refine ⟨?_, ?_, ?_⟩
  · rw [secondFundForm_expand]
    simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_smul, hcomp.1, hnu,
      mul_one, smul_smul, ← sq, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne', one_smul]
  · rw [secondFundForm_expand]
    simp only [mul_zero, zero_mul, zero_pow two_ne_zero, zero_add, zero_smul, hcomp.2.2, hnu,
      sub_zero, mul_one, smul_smul, ← sq, inv_pow, Real.sq_sqrt hG.le, inv_mul_cancel₀ hG.ne',
      one_smul]
  · rw [secondFundForm_expand]
    have hEs := (Real.sqrt_pos.mpr hE).ne'
    have hGs := (Real.sqrt_pos.mpr hG).ne'
    simp only [mul_zero, zero_mul, zero_add, add_zero, zero_smul, hcomp.2.1, smul_smul]
    have h1 : (Real.sqrt (firstFundE exPrincipalSurface q))⁻¹ *
        (Real.sqrt (firstFundG exPrincipalSurface q))⁻¹ *
        (Real.sqrt (firstFundE exPrincipalSurface q) *
          Real.sqrt (firstFundG exPrincipalSurface q)) = 1 := by field_simp [hEs, hGs]
    rw [h1, one_smul]

end PrincipalReparametrization

end Papers.arxiv_2605_08367
