module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.ErrorCertificate

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constraint Tightening and Kernel-Restricted Gradient Bounds

Formalizes the state-constraint tightening construction of Section IV (`\label{sec:core_mpc}`,
`\eqref{eq:tightening_constants}`--`\eqref{eq:affine_tightening}`) of Luis Pabon, Johannes Köhler,
Revant Kasichainula, and Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC*
(`arXiv:2610.19250v1`):

1. **Tightening Constants and Tightened Constraints** (`\eqref{eq:tightening_constants}`,
   `\eqref{eq:affine_tightening}`): `SatisfiesTighteningConstants`, `tightenedConstraint`,
   `constraint_le_tightenedConstraint`,
   `satisfiesStateConstraints_of_tightenedConstraint_nonpos`.
2. **Lipschitz, Jacobian, and Affine Tightening Certification** (lines 298--306):
   `satisfiesTighteningConstants_of_lipschitz`, `kerOpNorm`, `apply_le_kerOpNorm_mul_norm`,
   `satisfiesTighteningConstants_of_fderiv`, `isLeast_kerOpNorm_affine_transverse`,
   `satisfiesTighteningConstants_affine`, and `satisfiesTighteningConstants_affine_linear`.

## Main declarations

* `Papers.arxiv_2610_19250.SatisfiesTighteningConstants`,
  `Papers.arxiv_2610_19250.tightenedConstraint`,
  `Papers.arxiv_2610_19250.constraint_le_tightenedConstraint`,
  `Papers.arxiv_2610_19250.satisfiesStateConstraints_of_tightenedConstraint_nonpos`,
  `Papers.arxiv_2610_19250.satisfiesTighteningConstants_of_lipschitz`,
  `Papers.arxiv_2610_19250.kerOpNorm`,
  `Papers.arxiv_2610_19250.apply_le_kerOpNorm_mul_norm`,
  `Papers.arxiv_2610_19250.satisfiesTighteningConstants_of_fderiv`,
  `Papers.arxiv_2610_19250.isLeast_kerOpNorm_affine_transverse`,
  `Papers.arxiv_2610_19250.satisfiesTighteningConstants_affine`,
  `Papers.arxiv_2610_19250.satisfiesTighteningConstants_affine_linear`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section IV
  `\label{sec:core_mpc}` (`\eqref{eq:tightening_constants}`, `\eqref{eq:affine_tightening}`,
  lines 288--306).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250

/-! ### 1. Constraint Tightening `\eqref{eq:tightening_constants}`–`\eqref{eq:affine_tightening}` -/
section ConstraintTightening

/-- Nonnegative tangential and transverse constraint-tightening constants $c_j^\parallel(z),
c_j^\perp(z) \ge 0$ bounding the on-manifold and off-manifold increments of $h_j$ over
$\mathcal{E}_{\bar\rho}$ for all $z \in \mathcal{Z}$. -/
def SatisfiesTighteningConstants {X Z J : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] (P : X → Z) (Φ : Z → X) (ZSet : Set Z) (ρBar : Fin 2 → ℝ)
    (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ) : Prop :=
  ∀ j, ∀ z ∈ ZSet, (0 ≤ cPar j z ∧ 0 ≤ cPerp j z) ∧ ∀ e ∈ errorSet P ρBar,
    h j (Φ (z + e.1)) - h j (Φ z) ≤ cPar j z * ‖e.1‖ ∧
    h j (Φ (z + e.1) + e.2) - h j (Φ (z + e.1)) ≤ cPerp j z * ‖e.2‖

/-- Definitional unfolding of `SatisfiesTighteningConstants`. -/
theorem satisfiesTighteningConstants_def {X Z J : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] (P : X → Z) (Φ : Z → X) (ZSet : Set Z) (ρBar : Fin 2 → ℝ)
    (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ) :
    SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp =
      (∀ j, ∀ z ∈ ZSet, (0 ≤ cPar j z ∧ 0 ≤ cPerp j z) ∧ ∀ e ∈ errorSet P ρBar,
        h j (Φ (z + e.1)) - h j (Φ z) ≤ cPar j z * ‖e.1‖ ∧
        h j (Φ (z + e.1) + e.2) - h j (Φ (z + e.1)) ≤ cPerp j z * ‖e.2‖) := rfl

@[simp, grind =] theorem satisfiesTighteningConstants_iff {X Z J : Type*}
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X] {P : X → Z} {Φ : Z → X} {ZSet : Set Z}
    {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ} :
    SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp ↔
      ∀ j, ∀ z ∈ ZSet, (0 ≤ cPar j z ∧ 0 ≤ cPerp j z) ∧ ∀ e ∈ errorSet P ρBar,
        h j (Φ (z + e.1)) - h j (Φ z) ≤ cPar j z * ‖e.1‖ ∧
        h j (Φ (z + e.1) + e.2) - h j (Φ (z + e.1)) ≤ cPerp j z * ‖e.2‖ := Iff.rfl

/-- The tightened state constraint $\widehat{h}_j(z, \rho) := h_j(\Phi(z)) + c_j^\parallel(z)\rho_0
+ c_j^\perp(z)\rho_1$. -/
def tightenedConstraint {X Z J : Type*} (Φ : Z → X) (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (j : J) (z : Z) (ρ : Fin 2 → ℝ) : ℝ := h j (Φ z) + cPar j z * ρ 0 + cPerp j z * ρ 1

/-- Definitional unfolding of `tightenedConstraint`. -/
theorem tightenedConstraint_def {X Z J : Type*} (Φ : Z → X) (h : J → X → ℝ)
    (cPar cPerp : J → Z → ℝ) (j : J) (z : Z) (ρ : Fin 2 → ℝ) :
    tightenedConstraint Φ h cPar cPerp j z ρ = h j (Φ z) + cPar j z * ρ 0 + cPerp j z * ρ 1 := rfl

@[simp, grind =] theorem tightenedConstraint_apply {X Z J : Type*} (Φ : Z → X) (h : J → X → ℝ)
    (cPar cPerp : J → Z → ℝ) (j : J) (z : Z) (ρ : Fin 2 → ℝ) :
    tightenedConstraint Φ h cPar cPerp j z ρ = h j (Φ z) + cPar j z * ρ 0 + cPerp j z * ρ 1 := rfl

/-- Adding the tangential and transverse tightening bounds along $x = \Phi(z + e_\parallel) +
e_\perp$ yields $h_j(x) \le \widehat{h}_j(z, \rho)$ whenever $(e_\parallel, e_\perp) \in
\mathcal{E}_\rho$ and $\rho \le \bar{\rho}$. -/
theorem constraint_le_tightenedConstraint {X Z J : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] {P : X → Z} {Φ : Z → X} {ZSet : Set Z} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    (hTight : SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp) {x : X} {z : Z}
    (hz : z ∈ ZSet) {ρ : Fin 2 → ℝ} (hρ : ρ ≤ ρBar)
    (he : (tangentialError P x z, transverseError P Φ x) ∈ errorSet P ρ) (j : J) :
    h j x ≤ tightenedConstraint Φ h cPar cPerp j z ρ := by
  obtain ⟨⟨hcPar, hcPerp⟩, hB⟩ := hTight j z hz
  obtain ⟨hPar, hPerp⟩ := hB _ (errorSet_mono P hρ he)
  have h1 := mul_le_mul_of_nonneg_left he.2.1 hcPar
  have h2 := mul_le_mul_of_nonneg_left he.2.2 hcPerp
  rw [exact_state_decomposition P Φ x z, tightenedConstraint_apply]; linarith

/-- If $\widehat{h}_j(z, \rho) \le 0$ for all $j \in J$, then $x$ satisfies the full-order state
constraints $h_j(x) \le 0$. -/
theorem satisfiesStateConstraints_of_tightenedConstraint_nonpos {X Z J : Type*}
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X] {P : X → Z} {Φ : Z → X} {ZSet : Set Z}
    {ρBar : Fin 2 → ℝ} {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    (hTight : SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp) {x : X} {z : Z}
    (hz : z ∈ ZSet) {ρ : Fin 2 → ℝ} (hρ : ρ ≤ ρBar)
    (he : (tangentialError P x z, transverseError P Φ x) ∈ errorSet P ρ)
    (hhat : ∀ j, tightenedConstraint Φ h cPar cPerp j z ρ ≤ 0) : SatisfiesStateConstraints h x :=
  fun j ↦ (constraint_le_tightenedConstraint hTight hz hρ he j).trans (hhat j)

/-- Sufficient condition for `SatisfiesTighteningConstants` from Lipschitz bounds over
$\mathcal{E}_{\bar{\rho}}$. -/
theorem satisfiesTighteningConstants_of_lipschitz {X Z J : Type*} [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup X] {P : X → Z} {Φ : Z → X} {ZSet : Set Z} {ρBar : Fin 2 → ℝ}
    {h : J → X → ℝ} {cPar cPerp : J → Z → ℝ}
    (hnn : ∀ j, ∀ z ∈ ZSet, 0 ≤ cPar j z ∧ 0 ≤ cPerp j z)
    (hPar : ∀ j, ∀ z ∈ ZSet, ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      |h j (Φ (z + ePar)) - h j (Φ z)| ≤ cPar j z * ‖ePar‖)
    (hPerp : ∀ j, ∀ z ∈ ZSet, ∀ e ∈ errorSet P ρBar,
      |h j (Φ (z + e.1) + e.2) - h j (Φ (z + e.1))| ≤ cPerp j z * ‖e.2‖) :
    SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp :=
  fun j z hz ↦ ⟨hnn j z hz, fun e he ↦ ⟨(le_abs_self _).trans (hPar j z hz e.1 he.2.1),
    (le_abs_self _).trans (hPerp j z hz e he)⟩⟩

/-- Canonical subspace operator norm $\|\ell|_{\ker P}\|$ of a continuous linear functional
restricted to $\ker P$. -/
noncomputable def kerOpNorm {X Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (ℓ : X →L[ℝ] ℝ) : ℝ :=
  ‖ℓ.comp (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL‖

/-- Definitional unfolding of `kerOpNorm`. -/
theorem kerOpNorm_def {X Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (ℓ : X →L[ℝ] ℝ) :
    kerOpNorm P ℓ = ‖ℓ.comp (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL‖ := rfl

/-- Nonnegativity of `kerOpNorm`. -/
theorem kerOpNorm_nonneg {X Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (ℓ : X →L[ℝ] ℝ) :
    0 ≤ kerOpNorm P ℓ := norm_nonneg _

/-- Tight upper bound $\ell(v) \le \|\ell|_{\ker P}\|\,\|v\|$ for every $v \in \ker P$. -/
theorem apply_le_kerOpNorm_mul_norm {X Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (ℓ : X →L[ℝ] ℝ)
    {v : X} (hv : P v = 0) : ℓ v ≤ kerOpNorm P ℓ * ‖v‖ := by
  let vK : LinearMap.ker (P : X →ₗ[ℝ] Z) := ⟨v, LinearMap.mem_ker.mpr hv⟩
  have hbound := (ℓ.comp (LinearMap.ker (P : X →ₗ[ℝ] Z)).subtypeL).le_opNorm vK
  exact (le_abs_self (ℓ v)).trans (by simpa [kerOpNorm_def, vK] using hbound)

/-- **Gradient-based constraint tightening from Jacobian norms**: if $h_j \circ \Phi$ has
derivative norm $\|Dh_j(\Phi(z + e_\parallel)) D\Phi(z + e_\parallel)\| \le c_j^\parallel(z)$ on
$\|e_\parallel\| \le \bar{\rho}_0$, and $Dh_j(\Phi(z + e_\parallel) + e_\perp)$ restricted to
$\ker P$ has operator norm $\|Dh_j\|_{\ker P} \le c_j^\perp(z)$ over $(e_\parallel, e_\perp) \in
\mathcal{E}_{\bar{\rho}}$, then $(c^\parallel, c^\perp)$ satisfies `SatisfiesTighteningConstants`.
-/
theorem satisfiesTighteningConstants_of_fderiv {X Z J : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (Φ : Z → X)
    (ZSet : Set Z) {ρBar : Fin 2 → ℝ} (hρ0 : 0 ≤ ρBar 0) (hρ1 : 0 ≤ ρBar 1)
    (h : J → X → ℝ) (cPar cPerp : J → Z → ℝ)
    (hnn : ∀ j, ∀ z ∈ ZSet, 0 ≤ cPar j z ∧ 0 ≤ cPerp j z)
    (hΦ_diff : ∀ z ∈ ZSet, ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 → DifferentiableAt ℝ Φ (z + ePar))
    (hh_diff_on : ∀ j, ∀ z ∈ ZSet, ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      DifferentiableAt ℝ (h j) (Φ (z + ePar)))
    (hPar_bound : ∀ j, ∀ z ∈ ZSet, ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      ‖(fderiv ℝ (h j) (Φ (z + ePar))).comp (fderiv ℝ Φ (z + ePar))‖ ≤ cPar j z)
    (hh_diff_off : ∀ j, ∀ z ∈ ZSet, ∀ e ∈ errorSet P ρBar,
      DifferentiableAt ℝ (h j) (Φ (z + e.1) + e.2))
    (hPerp_bound : ∀ j, ∀ z ∈ ZSet, ∀ e ∈ errorSet P ρBar,
      kerOpNorm P (fderiv ℝ (h j) (Φ (z + e.1) + e.2)) ≤ cPerp j z) :
    SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp := by
  refine satisfiesTighteningConstants_of_lipschitz hnn (fun j z hz ePar hePar ↦ ?_)
    (fun j z hz e he ↦ ?_)
  · have hconv : Convex ℝ {v : Z | ‖v‖ ≤ ρBar 0} := by
      simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : Z) (ρBar 0)
    have hdiff : ∀ v ∈ {v : Z | ‖v‖ ≤ ρBar 0},
        HasFDerivAt (fun w ↦ h j (Φ (z + w)))
          ((fderiv ℝ (h j) (Φ (z + v))).comp (fderiv ℝ Φ (z + v))) v := fun v hv ↦ by
      have harg : HasFDerivAt (fun w ↦ z + w) (ContinuousLinearMap.id ℝ Z) v := by
        simpa using (hasFDerivAt_const z v).fun_add (hasFDerivAt_id v)
      have hΦv : HasFDerivAt (fun w ↦ Φ (z + w)) (fderiv ℝ Φ (z + v)) v :=
        (HasFDerivAt.comp (g := Φ) v (hΦ_diff z hz v hv).hasFDerivAt harg).congr_fderiv
          ((fderiv ℝ Φ (z + v)).comp_id)
      exact HasFDerivAt.comp (g := h j) v (hh_diff_on j z hz v hv).hasFDerivAt hΦv
    have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ (hdiff v hv).differentiableAt)
      (fun v hv ↦ by simpa [(hdiff v hv).fderiv] using hPar_bound j z hz v hv)
      (show (0 : Z) ∈ {v : Z | ‖v‖ ≤ ρBar 0} from by simpa using hρ0) hePar
    simpa [Real.norm_eq_abs] using hbound
  · let kerP := LinearMap.ker (P : X →ₗ[ℝ] Z)
    have hconv : Convex ℝ {v : kerP | ‖v‖ ≤ ρBar 1} := by
      simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : kerP) (ρBar 1)
    have hdiff : ∀ v ∈ {v : kerP | ‖v‖ ≤ ρBar 1},
        HasFDerivAt (fun w : kerP ↦ h j (Φ (z + e.1) + w.1))
          ((fderiv ℝ (h j) (Φ (z + e.1) + v.1)).comp kerP.subtypeL) v := fun v hv ↦ by
      have hev : (e.1, v.1) ∈ errorSet P ρBar := ⟨LinearMap.mem_ker.mp v.2, he.2.1, hv⟩
      have harg : HasFDerivAt (fun w : kerP ↦ Φ (z + e.1) + w.1) kerP.subtypeL v := by
        simpa using (hasFDerivAt_const (Φ (z + e.1)) v).fun_add kerP.subtypeL.hasFDerivAt
      exact HasFDerivAt.comp (g := h j) v (hh_diff_off j z hz _ hev).hasFDerivAt harg
    have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ (hdiff v hv).differentiableAt)
      (fun v hv ↦ by
        have hev : (e.1, v.1) ∈ errorSet P ρBar := ⟨LinearMap.mem_ker.mp v.2, he.2.1, hv⟩
        simpa [(hdiff v hv).fderiv, kerOpNorm_def] using hPerp_bound j z hz _ hev)
      (show (0 : kerP) ∈ {v : kerP | ‖v‖ ≤ ρBar 1} from by simpa using hρ1)
      (show (⟨e.2, LinearMap.mem_ker.mpr he.1⟩ : kerP) ∈ _ from he.2.2)
    simpa [Real.norm_eq_abs] using hbound

/-- **Exactness of the transverse tightening constant for affine state constraints**: for any
(possibly nonlinear) lifting $\Phi : Z \to X$, affine constraint $x \mapsto a(x) - \bar{h}$, and
radii $\bar{\rho}_0 \ge 0$, $\bar{\rho}_1 > 0$, the canonical subspace operator norm
$\|a|_{\ker P}\|$ is the least nonnegative constant $c$ satisfying
$(a(\Phi(z + e_\parallel) + e_\perp) - \bar{h}) - (a(\Phi(z + e_\parallel)) - \bar{h}) \le
c \|e_\perp\|$ over all $(e_\parallel, e_\perp) \in \mathcal{E}_{\bar{\rho}}$. -/
theorem isLeast_kerOpNorm_affine_transverse {X Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (Φ : Z → X)
    (z : Z) {ρBar : Fin 2 → ℝ} (hρ0 : 0 ≤ ρBar 0) (hρ1 : 0 < ρBar 1)
    (a : X →L[ℝ] ℝ) (hBar : ℝ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ e ∈ errorSet P ρBar,
      (a (Φ (z + e.1) + e.2) - hBar) - (a (Φ (z + e.1)) - hBar) ≤ c * ‖e.2‖}
      (kerOpNorm P a) := by
  refine ⟨⟨kerOpNorm_nonneg P a, fun e he ↦ ?_⟩, fun c ⟨hc_nn, hc⟩ ↦ ?_⟩
  · rw [show (a (Φ (z + e.1) + e.2) - hBar) - (a (Φ (z + e.1)) - hBar) = a e.2 by
      simp [map_add]]
    exact apply_le_kerOpNorm_mul_norm P a he.1
  · refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun v ↦ ?_
    have hone (w : LinearMap.ker (P : X →ₗ[ℝ] Z)) : a w.1 ≤ c * ‖w.1‖ := by
      by_cases hw : w.1 = 0
      · simp [hw]
      · have hnorm_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
        let s : ℝ := ρBar 1 / ‖w.1‖
        have hs : 0 < s := div_pos hρ1 hnorm_pos
        have he : ((0 : Z), s • w.1) ∈ errorSet P ρBar := by
          refine ⟨by simp [map_smul], by simpa using hρ0, ?_⟩
          rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hnorm_pos.ne']
        have hval := hc ((0 : Z), s • w.1) he
        have hsimp : (a (Φ (z + 0) + s • w.1) - hBar) - (a (Φ (z + 0)) - hBar) =
            s * a w.1 := by simp [map_add, map_smul]
        have hrhs : c * ‖s • w.1‖ = s * (c * ‖w.1‖) := by
          rw [norm_smul, Real.norm_of_nonneg hs.le]; ring
        rw [hsimp, hrhs] at hval
        exact le_of_mul_le_mul_left hval hs
    have hpos := hone v
    have hneg : -(a v.1) ≤ c * ‖v.1‖ := by simpa [map_neg, norm_neg] using hone (-v)
    simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith, hpos⟩

/-- For affine constraints $h_j(x) = a_j(x) - \bar{h}_j$ and an arbitrary (possibly nonlinear)
lifting $\Phi : Z \to X$, pairing any valid tangential tightening constants $c_j^\parallel(z) \ge 0$
with the exact transverse constants $c_j^\perp = \|a_j|_{\ker P}\|$ satisfies
`SatisfiesTighteningConstants`. -/
theorem satisfiesTighteningConstants_affine {X Z J : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (Φ : Z → X)
    (ZSet : Set Z) (ρBar : Fin 2 → ℝ) (a : J → (X →L[ℝ] ℝ)) (hBar : J → ℝ)
    {cPar : J → Z → ℝ} (hcPar_nn : ∀ j, ∀ z ∈ ZSet, 0 ≤ cPar j z)
    (hcPar : ∀ j, ∀ z ∈ ZSet, ∀ ePar : Z, ‖ePar‖ ≤ ρBar 0 →
      a j (Φ (z + ePar)) - a j (Φ z) ≤ cPar j z * ‖ePar‖) :
    SatisfiesTighteningConstants P Φ ZSet ρBar (fun j x ↦ a j x - hBar j)
      cPar (fun j _ ↦ kerOpNorm P (a j)) := by
  intro j z hz; refine ⟨⟨hcPar_nn j z hz, kerOpNorm_nonneg P (a j)⟩, fun e he ↦ ⟨?_, ?_⟩⟩
  · rw [show (a j (Φ (z + e.1)) - hBar j) - (a j (Φ z) - hBar j) =
        a j (Φ (z + e.1)) - a j (Φ z) by ring]
    exact hcPar j z hz e.1 he.2.1
  · rw [show (a j (Φ (z + e.1) + e.2) - hBar j) - (a j (Φ (z + e.1)) - hBar j) = a j e.2 by
      simp [map_add]]
    exact apply_le_kerOpNorm_mul_norm P (a j) he.1

/-- Specialization of `satisfiesTighteningConstants_affine` to a continuous linear lifting
$\Phi = V$: $c_j^\parallel = \|a_j \circ V\|$ and $c_j^\perp = \|a_j|_{\ker P}\|$ satisfy
`SatisfiesTighteningConstants` unconditionally. -/
theorem satisfiesTighteningConstants_affine_linear {X Z J : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X] (P : X →L[ℝ] Z) (V : Z →L[ℝ] X)
    (ZSet : Set Z) (ρBar : Fin 2 → ℝ) (a : J → (X →L[ℝ] ℝ)) (hBar : J → ℝ) :
    SatisfiesTighteningConstants P V ZSet ρBar (fun j x ↦ a j x - hBar j)
      (fun j _ ↦ ‖(a j).comp V‖) (fun j _ ↦ kerOpNorm P (a j)) :=
  satisfiesTighteningConstants_affine P V ZSet ρBar a hBar (fun _ _ _ ↦ norm_nonneg _)
    fun j z _ ePar _ ↦ by
      rw [show a j (V (z + ePar)) - a j (V z) = ((a j).comp V) ePar by simp [map_add]]
      exact (le_abs_self _).trans (((a j).comp V).le_opNorm ePar)

end ConstraintTightening

end Papers.arxiv_2610_19250
