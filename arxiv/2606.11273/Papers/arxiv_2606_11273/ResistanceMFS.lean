module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2606_11273.BasisWitnesses
public import Papers.arxiv_2606_11273.StokesGauss

/-!
# Resistance MFS Representation, One-Body and Two-Body Preconditioning, and $2 \times 2$ Recovery

This module formalizes Section 1 and Sections 3.1--3.2
of `arXiv:2606.11273v1` under standard Lean axioms:

1. **$2 \times 2$ far-field recovery of the standard resistance solution**:
   converting the nonstandard $w = 0$ resistance problem and two unit-translation problems into
   the standard prescribed-total-force resistance solution, instantiated explicitly on a single
   disk of radius $r \ne \sqrt{e}$.
2. **One-body resistance MFS preconditioning** (Section 3.1, Algorithm 1): global system
   `\eqref{stokes_system}`, backward-stable compact SVD apply `\eqref{howG+}`, exact nullspace
   dimension bound $2M - 2N \le \dim \ker(P P^+)$ for $N < M$, one-body resistance basis
   `mfsOneBodyResOp` (`\eqref{b1rep}`), exact equivalence with `oneBodyCollocMatrix` and
   `Matrix.rightPrecond_mulVec_mul_eq_iff` (`\eqref{resistance}`), and Algorithm 1 matrix-vector
   equivalence (`\eqref{getall}`--`\eqref{onesub}`).
3. **Two-body resistance MFS preconditioning** (Section 3.2): fine pair correction
   `mfsResPairCorrVel` (`\eqref{chi}`), cross-body maps `resQMatrix`, `resHMatrix = Q P^+`, fine
   pair system `resFMatrix` (`\eqref{sys2b}`), least-squares TSVD solver `resPairFineStrengths`
   (`\eqref{bfm}`), exact $4M \times 4M$ identity block reduction in `twoBodyCollocMatrix`,
   symmetrized pair decomposition, and a compiling counterexample for the double-minus sign in
   the Remark "Symmetrizing pairs" schematic (`main.tex:1571--1579`, `1581--1595`).

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `standardResistanceVel`, `standardResistancePress`, `translationForceMatrix`,
  `exists_standardResistance_from_unitTranslations`, `singleDisk_standardResistance_recovery`.
* `globalMfsMatrix_mulVec_eq_iff`, `mfsBlockMatrix_translate_self_eq`, `truncSvdPinv_mulVec_of_svd`,
  `finrank_ker_mul_truncSvdPinv_ge`, `mul_truncSvdPinv_mulVec_of_range`, `mfsOneBodyResExtOp`,
  `mfsOneBodyResExtPress`, `mfsOneBodyResOp`, `isReproducingOneBody_mfsOneBodyResOp`,
  `isHomogeneousStokesOn_mfsOneBodyResOp`, `resOneBodyPrecMatrix`,
  `oneBodyCollocMatrix_mfsOneBodyResOp_eq`, `resOneBodyPrecMatrix_mulVec_eq_iff`,
  `resBlockDiagPrecMatrix`, `resBlockDiagPinvMatrix`, `globalMfsMatrix_rightPrecond_eq_iff`,
  `resOneBodyMatvec`, `stackBodyVecs_resOneBodyMatvec_eq`.
* `mfsResPairCorrVel`, `mfsResPairCorrPress`, `mfsResPairCorrOp`,
  `isHomogeneousStokesOn_mfsResPairCorrVel`, `resQMatrix`, `resHMatrix`, `resHMatrix_mulVec`,
  `resFMatrix`, `pairResFineRhs`, `pairResFineRhs₂₁`, `resPairFineStrengths`,
  `resPairFineLeastSquares`, `isNodalPairCorrection_mfs_of_fineSolve`,
  `submatrix_twoBodyCollocMatrix_mfs_eq_one_of_fineSolve`,
  `twoBodyCollocMatrix_mfs_fin_two_eq_one`, `symmetrized_resPairFine_eq_add`,
  `two_body_colloc_offDiag_doubled_if_neg_pinv`.

## Source correspondence

* `\label{r:uinfty}`, `\label{winfty}` (Section 1, `main.tex:671--687`, `689--709`):
  `standardResistanceVel`, `translationForceMatrix`,
  `exists_standardResistance_from_unitTranslations`, `singleDisk_standardResistance_recovery`.
* `\label{stokes_system}`,
  `\label{onesub}` (Section 3.1): `globalMfsMatrix_mulVec_eq_iff`, `truncSvdPinv_mulVec_of_svd`,
  `finrank_ker_mul_truncSvdPinv_ge`, `mfsOneBodyResOp`, `resOneBodyPrecMatrix`,
  `oneBodyCollocMatrix_mfsOneBodyResOp_eq`, `globalMfsMatrix_rightPrecond_eq_iff`,
  `resOneBodyMatvec`, `stackBodyVecs_resOneBodyMatvec_eq`.
* `\label{sec:2body}`, Remark "Symmetrizing pairs"
  (Section 3.2): `mfsResPairCorrVel`, `resQMatrix`, `resHMatrix`, `resFMatrix`, `pairResFineRhs`,
  `resPairFineStrengths`, `resPairFineLeastSquares`,
  `submatrix_twoBodyCollocMatrix_mfs_eq_one_of_fineSolve`, `symmetrized_resPairFine_eq_add`.

## Formalization Notes

* In Section 3.2, Remark "Symmetrizing pairs" (`main.tex:1571--1579`, `1581--1595`,
  `arXiv:2606.11273v1`), the schematic apply diagram attaches a leading minus sign to both the
  coarse-strength step $-\mathrm{diag}(P^+, P^+)$ (`main.tex:1587`) and the cross-evaluation step
  $-\begin{bmatrix} 0 & Q^{(2,1)} \\ Q^{(1,2)} & 0 \end{bmatrix}$ (`main.tex:1571`). Together
  those two minus signs cancel, reversing the sign of $\beta^{(1\text{-}2)}$ relative to
  `\eqref{howG+}`, `\eqref{sys2b}`, and Section 3.3 (`main.tex:1783`) and doubling the
  cross-body residual to $+2\phi$ instead of $0$ (`two_body_colloc_offDiag_doubled_if_neg_pinv`).
* Note on Section 1, Remark 2 (`main.tex:706`): the prose writes `$(1,0)$ and $(1,0)$` where
  the standard basis translations $(1, 0)$ and $(0, 1)$ are meant, formalized faithfully here via
  `WithLp.toLp 2 ![1, 0]` and `WithLp.toLp 2 ![0, 1]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Asymptotics Filter Matrix Set TauCeti.PDE

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private Stokeslet and linear-map helpers -/

section Helpers

private lemma stokesletSumVel_add_lam_res {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam₁ lam₂ : ι → Vec2) (x : Vec2) :
    stokesletSumVel μ y (lam₁ + lam₂) x =
      stokesletSumVel μ y lam₁ x + stokesletSumVel μ y lam₂ x := by
  simp only [stokesletSumVel_def, Pi.add_apply, planarStokesletVel_add_force,
    Finset.sum_add_distrib]

private lemma stokesletSumVel_smul_lam_res {ι : Type*} [Fintype ι] (μ c : ℝ)
    (y lam : ι → Vec2) (x : Vec2) :
    stokesletSumVel μ y (c • lam) x = c • stokesletSumVel μ y lam x := by
  simp only [stokesletSumVel_def, Pi.smul_apply, planarStokesletVel_smul_force, Finset.smul_sum]

private lemma stokesletSumPress_add_lam_res {ι : Type*} [Fintype ι]
    (y lam₁ lam₂ : ι → Vec2) (x : Vec2) :
    stokesletSumPress y (lam₁ + lam₂) x =
      stokesletSumPress y lam₁ x + stokesletSumPress y lam₂ x := by
  simp only [stokesletSumPress_def, Pi.add_apply, stokesletPress_add_force, Finset.sum_add_distrib]

private lemma stokesletSumPress_smul_lam_res {ι : Type*} [Fintype ι] (c : ℝ)
    (y lam : ι → Vec2) (x : Vec2) :
    stokesletSumPress y (c • lam) x = c * stokesletSumPress y lam x := by
  simp only [stokesletSumPress_def, Pi.smul_apply, stokesletPress_smul_force, Finset.mul_sum]

private lemma nodalVecEquiv_symm_eq_res {N : ℕ} (v : Fin N × Fin 2 → ℝ) :
    nodalVecEquiv.symm v = fun n ↦ WithLp.toLp 2 fun b ↦ v (n, b) := by
  ext n b
  rw [nodalVecEquiv_symm_apply]

end Helpers

/-! ### Section 1 (Remark `r:uinfty`): $2 \times 2$ recovery of the standard resistance problem -/

section FarFieldRecovery

/-- Combined velocity field recovering the standard prescribed-force exterior resistance solution
from a $w = 0$ solution $u_0$ with Dirichlet data $g$ and two unit-translation solutions
$u_{e_0}, u_{e_1}$ with $w = 0$ at infinity (`\label{r:uinfty}`, `main.tex:705--708`):
$u(x) = u_0(x) - (w_0 u_{e_0}(x) + w_1 u_{e_1}(x)) + w$. -/
def standardResistanceVel (u₀ u_e0 u_e1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  u₀ x - (w 0 • u_e0 x + w 1 • u_e1 x) + w

/-- Definitional unfolding of `standardResistanceVel`. -/
theorem standardResistanceVel_def
    (u₀ u_e0 u_e1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (w x : EuclideanSpace ℝ (Fin 2)) :
    standardResistanceVel u₀ u_e0 u_e1 w x = u₀ x - (w 0 • u_e0 x + w 1 • u_e1 x) + w := rfl

/-- Associated pressure field for `standardResistanceVel`. -/
def standardResistancePress (p₀ p_e0 p_e1 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p₀ x - (w 0 * p_e0 x + w 1 * p_e1 x)

/-- Definitional unfolding of `standardResistancePress`. -/
theorem standardResistancePress_def (p₀ p_e0 p_e1 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w x : EuclideanSpace ℝ (Fin 2)) :
    standardResistancePress p₀ p_e0 p_e1 w x = p₀ x - (w 0 * p_e0 x + w 1 * p_e1 x) := rfl

/-- The $2 \times 2$ linear map `[F_e0 | F_e1]` mapping a constant translational velocity
$w \in \mathbb{R}^2$ to the resulting total far-field Stokeslet force in the $w = 0$ resistance
formulation (`main.tex:705--708`). -/
def translationForceMatrix (F_e0 F_e1 : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if b = 0 then F_e0 a else F_e1 a

/-- Definitional unfolding of `translationForceMatrix`. -/
theorem translationForceMatrix_def (F_e0 F_e1 : EuclideanSpace ℝ (Fin 2)) :
    translationForceMatrix F_e0 F_e1 =
      Matrix.of fun a b ↦ if b = 0 then F_e0 a else F_e1 a := rfl

/-- Applying `translationForceMatrix F_e0 F_e1` to `w.ofLp` computes `w 0 • F_e0 + w 1 • F_e1`. -/
@[simp, grind =]
theorem translationForceMatrix_mulVec (F_e0 F_e1 w : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (translationForceMatrix F_e0 F_e1 *ᵥ w.ofLp) = w 0 • F_e0 + w 1 • F_e1 := by
  ext a
  change (translationForceMatrix F_e0 F_e1 *ᵥ w.ofLp) a = (w 0 • F_e0 + w 1 • F_e1) a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [translationForceMatrix_def, Matrix.of_apply, ↓reduceIte, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  by_cases h1 : (1 : Fin 2) = 0
  · exact absurd h1 (by decide)
  · simp [h1]; ring

/-- **Standard resistance recovery theorem (`\label{r:uinfty}`, `main.tex:695--708`).** Given an
open exterior domain $\Omega$, boundary $\Gamma$, a nonstandard $w = 0$ solution $(u_0, p_0)$
matching Dirichlet data $g$ on $\Gamma$ with far-field force $F_0$, and two unit-translation $w = 0$
solutions $(u_{e_0}, p_{e_0}), (u_{e_1}, p_{e_1})$ whose $2 \times 2$ force matrix
`translationForceMatrix F_e0 F_e1` is invertible, for any prescribed total force $F_{\mathrm{tot}}$
setting $w = (\mathrm{translationForceMatrix}\,F_{e_0}\,F_{e_1})^{-1}(F_0 - F_{\mathrm{tot}})$
yields a classical homogeneous Stokes solution satisfying $u|_{\Gamma} = g$ and
$u(x) = \mathcal{U}^{\mathrm{St}}_{2, \mu}(F_{\mathrm{tot}})(x) + w + o(1)$ as $\|x\| \to \infty$.
-/
theorem exists_standardResistance_from_unitTranslations
    {Ω Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {μ : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u₀ u_e0 u_e1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ p_e0 p_e1 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {F₀ F_e0 F_e1 : EuclideanSpace ℝ (Fin 2)}
    (hsol₀ : IsHomogeneousStokesOn Ω μ u₀ p₀)
    (hsol_e0 : IsHomogeneousStokesOn Ω μ u_e0 p_e0)
    (hsol_e1 : IsHomogeneousStokesOn Ω μ u_e1 p_e1)
    (hbc₀ : Set.EqOn u₀ g Γ)
    (hbc_e0 : Set.EqOn u_e0 (fun _ ↦ WithLp.toLp 2 ![1, 0]) Γ)
    (hbc_e1 : Set.EqOn u_e1 (fun _ ↦ WithLp.toLp 2 ![0, 1]) Γ)
    (hfar₀ : (fun x ↦ u₀ x - planarStokesletVel μ F₀ x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (hfar_e0 : (fun x ↦ u_e0 x - planarStokesletVel μ F_e0 x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (hfar_e1 : (fun x ↦ u_e1 x - planarStokesletVel μ F_e1 x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (hunit : IsUnit (translationForceMatrix F_e0 F_e1))
    (F_tot : EuclideanSpace ℝ (Fin 2)) :
    let w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ((translationForceMatrix F_e0 F_e1)⁻¹ *ᵥ (F₀ - F_tot).ofLp)
    IsHomogeneousStokesOn Ω μ (standardResistanceVel u₀ u_e0 u_e1 w)
        (standardResistancePress p₀ p_e0 p_e1 w) ∧
      Set.EqOn (standardResistanceVel u₀ u_e0 u_e1 w) g Γ ∧
      ((fun x ↦ standardResistanceVel u₀ u_e0 u_e1 w x - (planarStokesletVel μ F_tot x + w))
        =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) := by
  intro w
  have hsol_const : IsClassicalStokesSolutionOn Ω μ 0 (fun _ : Vec2 ↦ w) (0 : Vec2 → ℝ) :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_const Ω μ w 0)
  have hsol_comb : IsHomogeneousStokesOn Ω μ
      (standardResistanceVel u₀ u_e0 u_e1 w) (standardResistancePress p₀ p_e0 p_e1 w) := by
    have h0 := isHomogeneousStokesOn_iff.mp hsol₀
    have he0 := (isHomogeneousStokesOn_iff.mp hsol_e0).smul hΩ (w 0)
    have he1 := (isHomogeneousStokesOn_iff.mp hsol_e1).smul hΩ (w 1)
    simp only [smul_zero] at he0 he1
    have hlin := h0.sub hΩ (he0.add hΩ he1)
    simp only [add_zero, sub_zero] at hlin
    have htot := hlin.add hΩ hsol_const
    simp only [add_zero] at htot
    rw [isHomogeneousStokesOn_iff]
    convert htot using 1 <;> rfl
  have hbc : Set.EqOn (standardResistanceVel u₀ u_e0 u_e1 w) g Γ := fun x hx ↦ by
    rw [standardResistanceVel_def, hbc₀ hx, hbc_e0 hx, hbc_e1 hx]
    have hcomb : w 0 • WithLp.toLp 2 ![1, 0] + w 1 • WithLp.toLp 2 ![0, 1] = w := by
      ext a; fin_cases a <;> simp
    rw [hcomb, sub_add_cancel]
  have hforce : w 0 • F_e0 + w 1 • F_e1 = F₀ - F_tot := by
    have hdet : IsUnit (translationForceMatrix F_e0 F_e1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [← translationForceMatrix_mulVec]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rfl
  have hfar : (fun x ↦ standardResistanceVel u₀ u_e0 u_e1 w x -
      (planarStokesletVel μ F_tot x + w)) =o[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ)) := by
    have hsub := hfar₀.sub ((hfar_e0.const_smul_left (w 0)).add (hfar_e1.const_smul_left (w 1)))
    refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    simp only [Pi.smul_apply]
    have hlin : planarStokesletVel μ F₀ x -
        (w 0 • planarStokesletVel μ F_e0 x + w 1 • planarStokesletVel μ F_e1 x) =
        planarStokesletVel μ F_tot x := by
      have hsum_F : F₀ = F_tot + (w 0 • F_e0 + w 1 • F_e1) := by rw [hforce]; abel
      conv_lhs =>
        rw [hsum_F, planarStokesletVel_add_force, planarStokesletVel_add_force,
          planarStokesletVel_smul_force, planarStokesletVel_smul_force]
      abel
    calc u₀ x - planarStokesletVel μ F₀ x -
          (w 0 • (u_e0 x - planarStokesletVel μ F_e0 x) +
            w 1 • (u_e1 x - planarStokesletVel μ F_e1 x))
        = (u₀ x - (w 0 • u_e0 x + w 1 • u_e1 x)) -
            (planarStokesletVel μ F₀ x -
              (w 0 • planarStokesletVel μ F_e0 x + w 1 • planarStokesletVel μ F_e1 x)) := by
          simp only [smul_sub]; abel
      _ = standardResistanceVel u₀ u_e0 u_e1 w x - (planarStokesletVel μ F_tot x + w) := by
          rw [hlin, standardResistanceVel_def]; abel
  exact ⟨hsol_comb, hbc, hfar⟩

/-- **Explicit single-disk standard resistance recovery for $r \ne \sqrt{e}$.** Instantiates
`exists_standardResistance_from_unitTranslations` on $\{x : \|x\| > r\}$ using
`singleDiskResonantVel`, computing the invertible scalar-multiple translation matrix
$\frac{4\pi\mu}{1/2 - \log r} I_2$ and the explicit far-field limit
$w = \frac{1/2 - \log r}{4\pi\mu}(F_0 - F_{\mathrm{tot}})$. -/
theorem singleDisk_standardResistance_recovery {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hr_ne : r ≠ Real.sqrt (Real.exp 1))
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {F₀ : EuclideanSpace ℝ (Fin 2)}
    (hsol₀ : IsHomogeneousStokesOn {x : EuclideanSpace ℝ (Fin 2) | r < ‖x‖} μ u₀ p₀)
    (hbc₀ : Set.EqOn u₀ g (Metric.sphere 0 r))
    (hfar₀ : (fun x ↦ u₀ x - planarStokesletVel μ F₀ x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ)))
    (F_tot : EuclideanSpace ℝ (Fin 2)) :
    let c_r := 4 * Real.pi * μ / (-Real.log r + 1 / 2)
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let w : EuclideanSpace ℝ (Fin 2) := c_r⁻¹ • (F₀ - F_tot)
    IsUnit (translationForceMatrix (c_r • e0) (c_r • e1)) ∧
    IsHomogeneousStokesOn {x : EuclideanSpace ℝ (Fin 2) | r < ‖x‖} μ
        (standardResistanceVel u₀ (singleDiskResonantVel μ r (c_r • e0))
          (singleDiskResonantVel μ r (c_r • e1)) w)
        (standardResistancePress p₀ (singleDiskResonantPress (c_r • e0))
          (singleDiskResonantPress (c_r • e1)) w) ∧
      Set.EqOn
        (standardResistanceVel u₀ (singleDiskResonantVel μ r (c_r • e0))
          (singleDiskResonantVel μ r (c_r • e1)) w)
        g (Metric.sphere 0 r) ∧
      ((fun x ↦
          standardResistanceVel u₀ (singleDiskResonantVel μ r (c_r • e0))
            (singleDiskResonantVel μ r (c_r • e1)) w x -
            (planarStokesletVel μ F_tot x + w))
        =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))] (fun _ ↦ (1 : ℝ))) := by
  intro c_r e0 e1 w
  have hden : -Real.log r + 1 / 2 ≠ 0 := by
    intro h0
    apply hr_ne
    have hlog : Real.log r = 1 / 2 := by linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
    exact Real.log_injOn_pos hr hsqrt_pos
      (by rw [hlog, Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp])
  have hc_ne : c_r ≠ 0 := by
    have hnum : 4 * Real.pi * μ ≠ 0 := by positivity
    exact div_ne_zero hnum hden
  have hmat :
      translationForceMatrix (c_r • e0) (c_r • e1) = c_r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [translationForceMatrix_def, e0, e1]
  have hunit : IsUnit (translationForceMatrix (c_r • e0) (c_r • e1)) := by
    rw [hmat]
    exact isUnit_iff_exists_inv.mpr ⟨c_r⁻¹ • 1, by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc_ne,
        one_smul]⟩
  have hw_eq : WithLp.toLp 2
      ((translationForceMatrix (c_r • e0) (c_r • e1))⁻¹ *ᵥ (F₀ - F_tot).ofLp) = w := by
    have hinv : (translationForceMatrix (c_r • e0) (c_r • e1))⁻¹ =
        c_r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [hmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hc_ne, one_smul])
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hunit_sol : ∀ v : Vec2,
      IsHomogeneousStokesOn {x : Vec2 | r < ‖x‖} μ (singleDiskResonantVel μ r (c_r • v))
        (singleDiskResonantPress (c_r • v)) ∧
      Set.EqOn (singleDiskResonantVel μ r (c_r • v)) (fun _ ↦ v) (Metric.sphere 0 r) ∧
      ((fun x ↦ singleDiskResonantVel μ r (c_r • v) x - planarStokesletVel μ (c_r • v) x)
        =o[Filter.cocompact Vec2] (fun _ ↦ (1 : ℝ))) := fun v ↦ by
    have hsub : {x : Vec2 | r < ‖x‖} ⊆ {0}ᶜ := fun x hx hx0 ↦ by
      have hlt : r < ‖x‖ := hx
      rw [mem_singleton_iff.mp hx0, norm_zero] at hlt; linarith
    refine ⟨(isHomogeneousStokesOn_singleDiskResonant hμ r (c_r • v)).mono hsub, fun x hx ↦ ?_,
      isLittleO_singleDiskResonantVel_sub_planarStokesletVel μ r (c_r • v)⟩
    rw [Metric.mem_sphere, dist_zero_right] at hx
    rw [singleDiskResonantVel_of_norm_eq hμ.ne' hr (c_r • v) hx, smul_smul]
    have h4μ : 4 * Real.pi * μ ≠ 0 := by positivity
    have h1 : (4 * Real.pi * μ)⁻¹ * (-Real.log r + 1 / 2) *
        (4 * Real.pi * μ / (-Real.log r + 1 / 2)) = 1 := by
      rw [mul_comm (4 * Real.pi * μ)⁻¹, mul_assoc, inv_mul_eq_div, div_div_cancel_left₀ h4μ,
        mul_inv_cancel₀ hden]
    dsimp [c_r]; rw [h1, one_smul]
  obtain ⟨hsol_e0, hbc_e0, hfar_e0⟩ := hunit_sol e0
  obtain ⟨hsol_e1, hbc_e1, hfar_e1⟩ := hunit_sol e1
  have hopen : IsOpen {x : Vec2 | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hrec := exists_standardResistance_from_unitTranslations hopen hsol₀ hsol_e0 hsol_e1 hbc₀
    hbc_e0 hbc_e1 hfar₀ hfar_e0 hfar_e1 hunit F_tot
  dsimp only at hrec
  rw [hw_eq] at hrec
  exact ⟨hunit, hrec⟩

end FarFieldRecovery

/-! ### Section 3.1: Standard MFS, SVD apply, nullspace bound, and one-body preconditioning -/

section OneBodyResistanceMFS

/-- **Equivalence between `\eqref{stokes_system}` and Stokeslet boundary collocation.**
Solving `globalMfsMatrix μ X Y *ᵥ stackBodyVecs lam = stackBodyVecs g` is equivalent to matching the
summed interior Stokeslets to `g k` at the coarse collocation nodes `X k` of every body `k`. -/
theorem globalMfsMatrix_mulVec_eq_iff {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (lam : Fin P → Fin N × Fin 2 → ℝ) (g : Fin P → Fin M × Fin 2 → ℝ) :
    globalMfsMatrix μ X Y *ᵥ stackBodyVecs lam = stackBodyVecs g ↔
      ∀ k : Fin P,
        sampleNodalVel (X k) (fun x ↦ ∑ i : Fin P,
            stokesletSumVel μ (Y i) (nodalVecEquiv.symm (lam i)) x) = g k := by
  have hmul : globalMfsMatrix μ X Y *ᵥ stackBodyVecs lam =
      stackBodyVecs fun k ↦ sampleNodalVel (X k) (fun x ↦ ∑ i : Fin P,
          stokesletSumVel μ (Y i) (nodalVecEquiv.symm (lam i)) x) := by
    ext ⟨k, ⟨m, a⟩⟩
    rw [stackBodyVecs_apply, sampleNodalVel_apply]
    change (globalMfsMatrix μ X Y *ᵥ fun knb ↦ lam knb.1 knb.2) (k, (m, a)) = _
    rw [globalMfsMatrix_mulVec_apply]
    rfl
  rw [hmul, stackBodyVecs.injective.eq_iff, funext_iff]

/-- Congruent translated disk discretizations $(c_i + X_0, c_i + Y_0)$ share an identical
self-interaction MFS block $P = \mathrm{mfsBlockMatrix}\,\mu\,X_0\,Y_0$ (`main.tex:1236--1237`).
-/
theorem mfsBlockMatrix_translate_self_eq {M N : ℕ} (μ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (X₀ : Fin M → EuclideanSpace ℝ (Fin 2)) (Y₀ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    mfsBlockMatrix μ (fun m ↦ c + X₀ m) (fun n ↦ c + Y₀ n) = mfsBlockMatrix μ X₀ Y₀ :=
  mfsBlockMatrix_translate μ c X₀ Y₀

/-- **Backward-stable two-step compact SVD apply (`\eqref{howG+}`).** Given any compact
orthonormal SVD `P = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ`), applying
`P.truncSvdPinv tol` to `mu` factors through `(V * diagonal σ⁺) *ᵥ (Uᵀ *ᵥ mu)`. -/
theorem truncSvdPinv_mulVec_of_svd {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {P : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hP : P = U * Matrix.diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (tol : ℝ) (mu : m → ℝ) :
    P.truncSvdPinv tol *ᵥ mu =
      V *ᵥ (Matrix.diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (σ k)⁻¹ else 0) *ᵥ
        (Uᵀ *ᵥ mu)) := by
  classical
  have hsvd := Matrix.truncSvdPinv_eq_of_svd (𝕜 := ℝ) (by simpa using hP) hU hV hσ tol
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] at hsvd
  rw [hsvd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Nullspace lower bound when $N < M$ (`main.tex:1244`, `1248`).** For any rectangular block
$P \in \mathbb{R}^{2M \times 2N}$, the preconditioned diagonal product $P P^+$ annihilates a
subspace of dimension at least $2M - 2N$ (strictly positive whenever $N < M$). -/
theorem finrank_ker_mul_truncSvdPinv_ge {M N : ℕ}
    (P : Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ) (tol : ℝ) :
    2 * M - 2 * N ≤ Module.finrank ℝ (LinearMap.ker (P * P.truncSvdPinv tol).mulVecLin) ∧
      (N < M → 0 < Module.finrank ℝ (LinearMap.ker (P * P.truncSvdPinv tol).mulVecLin)) := by
  have hdom : Module.finrank ℝ (Fin M × Fin 2 → ℝ) = 2 * M := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hrank : (P * P.truncSvdPinv tol).rank ≤ 2 * N := by
    calc (P * P.truncSvdPinv tol).rank
        ≤ (P.truncSvdPinv tol).rank := Matrix.rank_mul_le_right P (P.truncSvdPinv tol)
      _ ≤ Fintype.card (Fin N × Fin 2) := Matrix.rank_le_card_height (P.truncSvdPinv tol)
      _ = 2 * N := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hrn := (P * P.truncSvdPinv tol).mulVecLin.finrank_range_add_finrank_ker
  change (P * P.truncSvdPinv tol).rank +
      Module.finrank ℝ (LinearMap.ker (P * P.truncSvdPinv tol).mulVecLin) =
      Module.finrank ℝ (Fin M × Fin 2 → ℝ) at hrn
  rw [hdom] at hrn
  exact ⟨by omega, fun hNM ↦ by omega⟩

/-- On vectors `mu = P *ᵥ lam` in the column space of $P$, `(P * P.truncSvdPinv tol) *ᵥ mu = mu`
whenever no positive singular value of $P$ is truncated (`tol ≤ 0` or `∀ s ∈ P.posSingularValueSet,
tol ≤ s`), justifying the identity diagonal replacement in `\eqref{resistance}` for smooth data. -/
theorem mul_truncSvdPinv_mulVec_of_range {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (P : Matrix m n ℝ) {tol : ℝ}
    (htol : tol ≤ 0 ∨ ∀ s ∈ P.posSingularValueSet, tol ≤ s) (lam : n → ℝ) :
    (P * P.truncSvdPinv tol) *ᵥ (P *ᵥ lam) = P *ᵥ lam := by
  classical
  have htol_eq : P.truncSvdTol tol = P := by
    rcases htol with h0 | hs
    · exact Matrix.truncSvdTol_eq_self_of_nonpos P h0
    · exact Matrix.truncSvdTol_eq_self_of_forall_ge hs
  have hmp := Matrix.isMoorePenroseInverse_truncSvdTol_truncSvdPinv P tol
  rw [htol_eq] at hmp
  rw [Matrix.mulVec_mulVec, hmp.isInnerInverse.mul_mul_eq_self]

/-- Exterior one-body MFS resistance velocity operator
$u_{\mathrm{ext}}[\mu](x) = \mathbb{S}(x, Y) P^+ \mu$ from `\eqref{b1rep}`. -/
def mfsOneBodyResExtOp {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun mu x :=
    stokesletSumVel μ Y (nodalVecEquiv.symm ((mfsBlockMatrix μ X Y).truncSvdPinv tol *ᵥ mu)) x
  map_add' mu₁ mu₂ := by
    ext x a
    simp only [Matrix.mulVec_add, map_add, stokesletSumVel_add_lam_res, Pi.add_apply,
      PiLp.add_apply]
  map_smul' r mu := by
    ext x a
    simp only [Matrix.mulVec_smul, map_smul, stokesletSumVel_smul_lam_res, Pi.smul_apply,
      PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `mfsOneBodyResExtOp`. -/
theorem mfsOneBodyResExtOp_apply {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (mu : Fin M × Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsOneBodyResExtOp μ X Y tol mu x =
      stokesletSumVel μ Y (nodalVecEquiv.symm ((mfsBlockMatrix μ X Y).truncSvdPinv tol *ᵥ mu))
        x := rfl

/-- Associated pressure field of `mfsOneBodyResExtOp` and `mfsOneBodyResOp`. -/
def mfsOneBodyResExtPress {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (mu : Fin M × Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletSumPress Y (nodalVecEquiv.symm ((mfsBlockMatrix μ X Y).truncSvdPinv tol *ᵥ mu)) x

/-- Definitional unfolding of `mfsOneBodyResExtPress`. -/
theorem mfsOneBodyResExtPress_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (mu : Fin M × Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsOneBodyResExtPress μ X Y tol mu x =
      stokesletSumPress Y (nodalVecEquiv.symm ((mfsBlockMatrix μ X Y).truncSvdPinv tol *ᵥ mu))
        x := rfl

/-- Piecewise-nodal MFS one-body resistance basis operator $\phi^{(i)}[\mu]$ (`\eqref{b1rep}`),
equal to $\mu_m$ at each coarse collocation node $X_m$ and equal to `mfsOneBodyResExtOp` off
`Set.range X`. -/
def mfsOneBodyResOp {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  piecewiseNodalBasisOp X 0 (mfsOneBodyResExtOp μ X Y tol)

/-- Definitional unfolding of `mfsOneBodyResOp`. -/
theorem mfsOneBodyResOp_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    mfsOneBodyResOp μ X Y tol = piecewiseNodalBasisOp X 0 (mfsOneBodyResExtOp μ X Y tol) := rfl

/-- Off the coarse collocation nodes (`x ∉ Set.range X`), `mfsOneBodyResOp` evaluates the interior
Stokeslet sum `mfsOneBodyResExtOp`. -/
theorem mfsOneBodyResOp_apply_of_notMem {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (mu : Fin M × Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Set.range X) :
    mfsOneBodyResOp μ X Y tol mu x = mfsOneBodyResExtOp μ X Y tol mu x :=
  piecewiseNodalBasisOp_apply_of_notMem X 0 (mfsOneBodyResExtOp μ X Y tol) mu hx

/-- At each coarse collocation node `X j` of an injective node family, `mfsOneBodyResOp`
reproduces `WithLp.toLp 2 (fun a ↦ mu (j, a))`. -/
theorem mfsOneBodyResOp_apply_node {M N : ℕ} (μ : ℝ) {X : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX : Function.Injective X) (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (mu : Fin M × Fin 2 → ℝ) (j : Fin M) :
    mfsOneBodyResOp μ X Y tol mu (X j) = WithLp.toLp 2 fun a ↦ mu (j, a) := by
  rw [mfsOneBodyResOp_def, piecewiseNodalBasisOp_apply_node hX]
  simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero]

/-- When every body's coarse node map `X i` is injective, `mfsOneBodyResOp` satisfies
`ResistanceFramework.IsReproducingOneBody`. -/
theorem isReproducingOneBody_mfsOneBodyResOp {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i : Fin P, Function.Injective (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    IsReproducingOneBody X (fun i ↦ mfsOneBodyResOp μ (X i) (Y i) tol) :=
  isReproducingOneBody_piecewiseNodalBasisOp hX _

/-- On any open set $\Omega$ disjoint from `Set.range X` and `Set.range Y`,
`(mfsOneBodyResOp ..., mfsOneBodyResExtPress ...)` solves the homogeneous classical Stokes system
for $\mu > 0$. -/
theorem isHomogeneousStokesOn_mfsOneBodyResOp_of_isOpen {M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ x ∈ Ω, x ∉ Set.range X)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j ∉ Ω)
    (tol : ℝ) (mu : Fin M × Fin 2 → ℝ) :
    IsHomogeneousStokesOn Ω μ (mfsOneBodyResOp μ X Y tol mu)
      (mfsOneBodyResExtPress μ X Y tol mu) :=
  isHomogeneousStokesOn_piecewiseNodalBasisOp hΩ hX 0
    (isHomogeneousStokesOn_stokesletSum_of_isOpen hμ Y _ hΩ hY)

/-- **Exterior Stokes PDE satisfaction of `mfsOneBodyResOp` on `fluidDomain c R`.** -/
theorem isHomogeneousStokesOn_mfsOneBodyResOp {P M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ m, X m ∈ particleClosureUnion c R)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j ∈ particleClosureUnion c R)
    (tol : ℝ) (mu : Fin M × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsOneBodyResOp μ X Y tol mu)
      (mfsOneBodyResExtPress μ X Y tol mu) :=
  isHomogeneousStokesOn_piecewiseNodalBasisOp (isOpen_fluidDomain c R)
    (fun _ hx ⟨m, hm⟩ ↦ (fluidDomain_def c R ▸ hx) (hm ▸ hX m)) 0
    (isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R Y _ hY)

/-- One-body preconditioned $2PM \times 2PM$ MFS resistance matrix (`\eqref{resistance}`), with
identity diagonal blocks $I$ and off-diagonal blocks $S^{(ki)} (S^{(ii)})^+$. -/
def resOneBodyPrecMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  Matrix.of fun kja iqb ↦
    if kja.1 = iqb.1 then (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) kja.2 iqb.2
    else ((mfsBlockMatrix μ (X kja.1) (Y iqb.1) *
      (mfsBlockMatrix μ (X iqb.1) (Y iqb.1)).truncSvdPinv tol :
        Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) kja.2 iqb.2

/-- Definitional unfolding of `resOneBodyPrecMatrix`. -/
theorem resOneBodyPrecMatrix_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    resOneBodyPrecMatrix μ X Y tol = Matrix.of fun kja iqb ↦
      if kja.1 = iqb.1 then (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) kja.2 iqb.2
      else ((mfsBlockMatrix μ (X kja.1) (Y iqb.1) *
        (mfsBlockMatrix μ (X iqb.1) (Y iqb.1)).truncSvdPinv tol :
          Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) kja.2 iqb.2 := rfl

@[simp, grind =]
theorem resOneBodyPrecMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (k : Fin P) (ja : Fin M × Fin 2) (i : Fin P) (qb : Fin M × Fin 2) :
    resOneBodyPrecMatrix μ X Y tol (k, ja) (i, qb) =
      if k = i then (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) ja qb
      else ((mfsBlockMatrix μ (X k) (Y i) *
        (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol :
          Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) ja qb := rfl

/-- Diagonal block $(i, i)$ of `resOneBodyPrecMatrix` equals `1`. -/
theorem submatrix_resOneBodyPrecMatrix_diag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (i : Fin P) :
    (resOneBodyPrecMatrix μ X Y tol).submatrix (Prod.mk i) (Prod.mk i) = 1 := by
  ext ja qb; simp

/-- Off-diagonal block $(k, i)$ ($k \ne i$) of `resOneBodyPrecMatrix` equals
`mfsBlockMatrix μ (X k) (Y i) * (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol`. -/
theorem submatrix_resOneBodyPrecMatrix_offDiag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) {k i : Fin P} (hki : k ≠ i) :
    (resOneBodyPrecMatrix μ X Y tol).submatrix (Prod.mk k) (Prod.mk i) =
      mfsBlockMatrix μ (X k) (Y i) * (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol := by
  ext ja qb; simp [hki]

/-- **Exact equivalence between `ResistanceFramework.oneBodyCollocMatrix` and
`\eqref{resistance}`.** Whenever every body's coarse node map `X i` is injective and distinct
bodies have disjoint node ranges (`k ≠ i → X k m ∉ Set.range (X i)`), assembling
`oneBodyCollocMatrix` with `mfsOneBodyResOp` yields `resOneBodyPrecMatrix` identically. -/
theorem oneBodyCollocMatrix_mfsOneBodyResOp_eq {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ i : Fin P, Function.Injective (X i))
    (hX_disj : ∀ {k i : Fin P}, k ≠ i → ∀ m : Fin M, X k m ∉ Set.range (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    oneBodyCollocMatrix X (fun i ↦ mfsOneBodyResOp μ (X i) (Y i) tol) =
      resOneBodyPrecMatrix μ X Y tol := by
  have hrep := isReproducingOneBody_mfsOneBodyResOp μ hX_inj Y tol
  ext ⟨k, ja⟩ ⟨i, qb⟩
  by_cases hki : k = i
  · subst hki
    have hdiag := congrFun₂ (submatrix_oneBodyCollocMatrix_diag_eq_one hrep k) ja qb
    simpa [Matrix.submatrix_apply, resOneBodyPrecMatrix_apply] using hdiag
  · rw [oneBodyCollocMatrix_apply, mfsOneBodyResOp_apply_of_notMem _ _ _ _ _ (hX_disj hki ja.1),
      mfsOneBodyResExtOp_apply, resOneBodyPrecMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
    have hmul : (mfsBlockMatrix μ (X k) (Y i) *ᵥ
          ((mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ Pi.single qb (1 : ℝ))) ja =
        ((mfsBlockMatrix μ (X k) (Y i) *
          (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol :
            Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) ja qb := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← hmul, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq_res]

/-- **Linear-system characterization of `\eqref{resistance}` via `ResistanceFramework`.** Solving
`resOneBodyPrecMatrix *ᵥ stackBodyVecs mu = stackBodyVecs g` is equivalent to enforcing
`oneBodyFlow` at all coarse collocation nodes. -/
theorem resOneBodyPrecMatrix_mulVec_eq_iff {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ i : Fin P, Function.Injective (X i))
    (hX_disj : ∀ {k i : Fin P}, k ≠ i → ∀ m : Fin M, X k m ∉ Set.range (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (mu g : Fin P → Fin M × Fin 2 → ℝ) :
    (∀ k : Fin P,
        sampleNodalVel (X k) (oneBodyFlow (fun i ↦ mfsOneBodyResOp μ (X i) (Y i) tol) mu) = g k) ↔
      resOneBodyPrecMatrix μ X Y tol *ᵥ stackBodyVecs mu = stackBodyVecs g := by
  rw [← oneBodyCollocMatrix_mfsOneBodyResOp_eq μ hX_inj hX_disj Y tol,
    oneBodyCollocMatrix_mulVec_eq_stackBodyVecs_iff]

/-- Block-diagonal right preconditioner assembling `mfsBlockMatrix μ (X i) (Y i)` along the
diagonal in the square $M = N$ setting. -/
def resBlockDiagPrecMatrix {P N : ℕ} (μ : ℝ)
    (X Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  Matrix.of fun kja inb ↦
    if kja.1 = inb.1 then mfsBlockMatrix μ (X kja.1) (Y kja.1) kja.2 inb.2 else 0

/-- Block-diagonal TSVD pseudoinverse right-preconditioner assembling
`(mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol` along the diagonal. -/
def resBlockDiagPinvMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  Matrix.of fun kja iqb ↦
    if kja.1 = iqb.1 then
      (mfsBlockMatrix μ (X kja.1) (Y kja.1)).truncSvdPinv tol kja.2 iqb.2
    else 0

/-- Definitional unfolding of `resBlockDiagPinvMatrix`. -/
theorem resBlockDiagPinvMatrix_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    resBlockDiagPinvMatrix μ X Y tol = Matrix.of fun kja iqb ↦
      if kja.1 = iqb.1 then
        (mfsBlockMatrix μ (X kja.1) (Y kja.1)).truncSvdPinv tol kja.2 iqb.2
      else 0 := rfl

/-- Entrywise evaluation of `resBlockDiagPinvMatrix`. -/
@[simp, grind =]
theorem resBlockDiagPinvMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (k : Fin P) (ja : Fin N × Fin 2) (i : Fin P) (qb : Fin M × Fin 2) :
    resBlockDiagPinvMatrix μ X Y tol (k, ja) (i, qb) =
      if k = i then (mfsBlockMatrix μ (X k) (Y k)).truncSvdPinv tol ja qb else 0 := rfl

/-- Off-diagonal blocks of `globalMfsMatrix * resBlockDiagPinvMatrix` agree identically with
`resOneBodyPrecMatrix` for arbitrary rectangular $M, N$ and TSVD tolerance `tol`, while diagonal
blocks equal $S^{(kk)} (S^{(kk)})^+$. -/
theorem globalMfsMatrix_mul_resBlockDiagPinv_submatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (k i : Fin P) :
    ((globalMfsMatrix μ X Y * resBlockDiagPinvMatrix μ X Y tol).submatrix
        (Prod.mk k) (Prod.mk i)) =
      if k = i then
        mfsBlockMatrix μ (X k) (Y k) * (mfsBlockMatrix μ (X k) (Y k)).truncSvdPinv tol
      else
        (resOneBodyPrecMatrix μ X Y tol).submatrix (Prod.mk k) (Prod.mk i) := by
  ext ja qb
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ r : Fin P,
      (∑ nc : Fin N × Fin 2,
          globalMfsMatrix μ X Y (k, ja) (r, nc) *
            resBlockDiagPinvMatrix μ X Y tol (r, nc) (i, qb)) =
        if r = i then
          ∑ nc : Fin N × Fin 2,
            globalMfsMatrix μ X Y (k, ja) (i, nc) *
              (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol nc qb
        else 0 := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hki : k = i
  · subst hki; simp [Matrix.mul_apply, globalMfsMatrix_apply]
  · simp [Matrix.mul_apply, globalMfsMatrix_apply, resOneBodyPrecMatrix_apply, hki]

/-- **Square right-preconditioning equivalence via `Matrix.rightPrecond_mulVec_mul_eq_iff`.** When
$M = N$, `tol ≤ 0`, and each diagonal block `mfsBlockMatrix μ (X i) (Y i)` is a unit, the
block-diagonal preconditioner `resBlockDiagPrecMatrix` is invertible, satisfies
`globalMfsMatrix * P_prec⁻¹ = resOneBodyPrecMatrix`, and transforms `\eqref{stokes_system}` into
`\eqref{resistance}` under `lam = P_prec⁻¹ *ᵥ mu`. -/
theorem globalMfsMatrix_rightPrecond_eq_iff {P N : ℕ} (μ : ℝ)
    (X Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (hunit : ∀ i : Fin P, IsUnit (mfsBlockMatrix μ (X i) (Y i)))
    {tol : ℝ} (htol : tol ≤ 0) (b x : Fin P × (Fin N × Fin 2) → ℝ) :
    let P_prec := resBlockDiagPrecMatrix μ X Y
    IsUnit P_prec ∧
      globalMfsMatrix μ X Y * P_prec⁻¹ = resOneBodyPrecMatrix μ X Y tol ∧
      ((globalMfsMatrix μ X Y * P_prec⁻¹) *ᵥ (P_prec *ᵥ x) = b ↔
        globalMfsMatrix μ X Y *ᵥ x = b) := by
  intro P_prec
  let invBlocks : Fin P → Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
    fun i ↦ (mfsBlockMatrix μ (X i) (Y i))⁻¹
  let P_inv : Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
    Matrix.of fun kja iqb ↦ if kja.1 = iqb.1 then invBlocks kja.1 kja.2 iqb.2 else 0
  have hmul_inv : P_prec * P_inv = 1 := by
    ext ⟨k, ja⟩ ⟨i, qb⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
    have hterm : ∀ r : Fin P,
        (∑ nc : Fin N × Fin 2, P_prec (k, ja) (r, nc) * P_inv (r, nc) (i, qb)) =
          if k = r ∧ r = i then
            (mfsBlockMatrix μ (X i) (Y i) * invBlocks i) ja qb
          else 0 := fun r ↦ by
      by_cases hri : r = i
      · subst hri
        by_cases hkr : k = r
        · subst hkr; simp [P_prec, P_inv, resBlockDiagPrecMatrix, Matrix.mul_apply]
        · simp [P_prec, P_inv, resBlockDiagPrecMatrix, hkr]
      · simp [P_prec, P_inv, resBlockDiagPrecMatrix, hri]
    simp_rw [hterm]
    by_cases hki : k = i
    · subst hki
      rw [Finset.sum_eq_single k (fun r _ hr ↦ by simp [hr])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [invBlocks, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    · have hzero : ∑ r : Fin P,
          (if k = r ∧ r = i then
            (mfsBlockMatrix μ (X i) (Y i) * invBlocks i) ja qb else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) hki
      rw [hzero, Matrix.one_apply]
      simp [hki]
  have hP_unit : IsUnit P_prec := isUnit_iff_exists_inv.mpr ⟨P_inv, hmul_inv⟩
  have hP_inv_eq : P_prec⁻¹ = P_inv := Matrix.inv_eq_right_inv hmul_inv
  have hpinv_eq : ∀ i : Fin P,
      (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol = invBlocks i := fun i ↦ by
    rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol, (hunit i).pinv_eq_inv]
  have hPinv_eq_blockDiag : P_inv = resBlockDiagPinvMatrix μ X Y tol := by
    ext ⟨k, ja⟩ ⟨i, qb⟩
    by_cases hki : k = i
    · subst hki; simp [P_inv, resBlockDiagPinvMatrix, hpinv_eq k]
    · simp [P_inv, resBlockDiagPinvMatrix, hki]
  refine ⟨hP_unit, ?_, Matrix.rightPrecond_mulVec_mul_eq_iff hP_unit b x⟩
  rw [hP_inv_eq, hPinv_eq_blockDiag]
  ext ⟨k, ja⟩ ⟨i, qb⟩
  have hblk := congrFun₂ (globalMfsMatrix_mul_resBlockDiagPinv_submatrix μ X Y tol k i) ja qb
  rw [Matrix.submatrix_apply] at hblk
  rw [hblk]
  by_cases hki : k = i
  · subst hki
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hunit k)
    simp only [↓reduceIte, hpinv_eq k, invBlocks, Matrix.mul_nonsing_inv _ hdet,
      resOneBodyPrecMatrix_apply]
  · simp [hki]

/-- **Algorithm 1 one-body fast matrix-vector apply (`\eqref{getall}`--`\eqref{onesub}`).**
Step 1 maps `mu i` to `lamBar i = (S^{(ii)})^+ *ᵥ mu i`; Step 2a evaluates the global Stokeslet
sum `u_All k = ∑ i, S^{(ki)} *ᵥ lamBar i`; Step 2b subtracts the self-interaction block
`S^{(kk)} *ᵥ lamBar k` and adds `mu k`. -/
def resOneBodyMatvec {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (k : Fin P) : Fin M × Fin 2 → ℝ :=
  let lamBar : Fin P → Fin N × Fin 2 → ℝ :=
    fun i ↦ (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i
  let uAll : Fin M × Fin 2 → ℝ := ∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ lamBar i
  uAll - mfsBlockMatrix μ (X k) (Y k) *ᵥ lamBar k + mu k

/-- **Exact equivalence of Algorithm 1 (`\eqref{getall}`--`\eqref{onesub}`) and
`\eqref{resistance}`.** Stacking `resOneBodyMatvec μ X Y tol mu` agrees identically with
`resOneBodyPrecMatrix μ X Y tol *ᵥ stackBodyVecs mu`. -/
theorem stackBodyVecs_resOneBodyMatvec_eq {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) :
    stackBodyVecs (resOneBodyMatvec μ X Y tol mu) =
      resOneBodyPrecMatrix μ X Y tol *ᵥ stackBodyVecs mu := by
  ext ⟨k, ja⟩
  rw [stackBodyVecs_apply, resOneBodyMatvec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum : ∀ i : Fin P,
      (∑ qb : Fin M × Fin 2,
          resOneBodyPrecMatrix μ X Y tol (k, ja) (i, qb) * stackBodyVecs mu (i, qb)) =
        if k = i then mu k ja
        else (mfsBlockMatrix μ (X k) (Y i) *ᵥ
          ((mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i)) ja := fun i ↦ by
    by_cases hki : k = i
    · subst hki
      simp [resOneBodyPrecMatrix_apply, Matrix.one_apply, stackBodyVecs_apply]
    · simp only [resOneBodyPrecMatrix_apply, hki, ↓reduceIte, stackBodyVecs_apply]
      change ((mfsBlockMatrix μ (X k) (Y i) *
          (mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol) *ᵥ mu i) ja = _
      rw [← Matrix.mulVec_mulVec]
  simp_rw [hsum]
  have hrm : (∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ
        ((mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i)) ja -
      (mfsBlockMatrix μ (X k) (Y k) *ᵥ
        ((mfsBlockMatrix μ (X k) (Y k)).truncSvdPinv tol *ᵥ mu k)) ja =
      ∑ i ∈ Finset.univ.erase k, (mfsBlockMatrix μ (X k) (Y i) *ᵥ
        ((mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i)) ja := by
    rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin P ↦ if k = i then mu k ja
      else (mfsBlockMatrix μ (X k) (Y i) *ᵥ
        ((mfsBlockMatrix μ (X i) (Y i)).truncSvdPinv tol *ᵥ mu i)) ja)
    (Finset.mem_univ k)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hrm, add_comm, ← hsplit]
  simp only [↓reduceIte]
  refine congrArg (mu k ja + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
  simp [hki]

end OneBodyResistanceMFS

/-! ### Section 3.2: Two-body resistance preconditioning and fine pair BVP -/

section TwoBodyResistanceMFS

/-- Pairwise resistance correction velocity field (`\eqref{chi}`):
$\eta^{(1,2)}(x) = \sum_{q = 1}^{2 N_f} \mathbb{S}_\mu(x, \mathcal{Y}^{(1\text{-}2)}_q) \beta_q$. -/
def mfsResPairCorrVel {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stokesletSumVel μ (Sum.elim Yf₁ Yf₂)
    (Sum.elim (nodalVecEquiv.symm (beta ∘ Sum.inl)) (nodalVecEquiv.symm (beta ∘ Sum.inr))) x

/-- Definitional unfolding of `mfsResPairCorrVel`. -/
theorem mfsResPairCorrVel_def {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsResPairCorrVel μ Yf₁ Yf₂ beta x =
      stokesletSumVel μ (Sum.elim Yf₁ Yf₂)
        (Sum.elim (nodalVecEquiv.symm (beta ∘ Sum.inl)) (nodalVecEquiv.symm (beta ∘ Sum.inr)))
        x := rfl

private lemma mfsResPairCorrVel_eq_add {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsResPairCorrVel μ Yf₁ Yf₂ beta x =
      stokesletSumVel μ Yf₁ (nodalVecEquiv.symm (beta ∘ Sum.inl)) x +
        stokesletSumVel μ Yf₂ (nodalVecEquiv.symm (beta ∘ Sum.inr)) x := by
  rw [mfsResPairCorrVel_def, stokesletSumVel_sum_elim]

private lemma mfsResPairCorrVel_add_beta {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta₁ beta₂ : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsResPairCorrVel μ Yf₁ Yf₂ (beta₁ + beta₂) x =
      mfsResPairCorrVel μ Yf₁ Yf₂ beta₁ x + mfsResPairCorrVel μ Yf₁ Yf₂ beta₂ x := by
  rw [mfsResPairCorrVel_eq_add, mfsResPairCorrVel_eq_add, mfsResPairCorrVel_eq_add]
  have hl : (beta₁ + beta₂) ∘ Sum.inl = beta₁ ∘ Sum.inl + beta₂ ∘ Sum.inl := rfl
  have hr : (beta₁ + beta₂) ∘ Sum.inr = beta₁ ∘ Sum.inr + beta₂ ∘ Sum.inr := rfl
  rw [hl, hr, map_add, map_add, stokesletSumVel_add_lam_res, stokesletSumVel_add_lam_res]
  abel

private lemma mfsResPairCorrVel_smul_beta {N₁ N₂ : ℕ} (μ r : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsResPairCorrVel μ Yf₁ Yf₂ (r • beta) x =
      r • mfsResPairCorrVel μ Yf₁ Yf₂ beta x := by
  rw [mfsResPairCorrVel_eq_add, mfsResPairCorrVel_eq_add]
  have hl : (r • beta) ∘ Sum.inl = r • (beta ∘ Sum.inl) := rfl
  have hr : (r • beta) ∘ Sum.inr = r • (beta ∘ Sum.inr) := rfl
  rw [hl, hr, map_smul, map_smul, stokesletSumVel_smul_lam_res, stokesletSumVel_smul_lam_res,
    smul_add]

/-- Associated pressure field of `mfsResPairCorrVel`. -/
def mfsResPairCorrPress {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletSumPress (Sum.elim Yf₁ Yf₂)
    (Sum.elim (nodalVecEquiv.symm (beta ∘ Sum.inl)) (nodalVecEquiv.symm (beta ∘ Sum.inr))) x

/-- Definitional unfolding of `mfsResPairCorrPress`. -/
theorem mfsResPairCorrPress_def {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsResPairCorrPress Yf₁ Yf₂ beta x =
      stokesletSumPress (Sum.elim Yf₁ Yf₂)
        (Sum.elim (nodalVecEquiv.symm (beta ∘ Sum.inl)) (nodalVecEquiv.symm (beta ∘ Sum.inr)))
        x := rfl

/-- Linear pair correction operator $\eta^{(1,2)}[\mu_1]$ generated from a linear coarse-to-fine
strength map `betaMap`. -/
def mfsResPairCorrOp {M N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (betaMap : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun mu := mfsResPairCorrVel μ Yf₁ Yf₂ (betaMap mu)
  map_add' mu₁ mu₂ := by
    ext x a
    rw [Pi.add_apply, PiLp.add_apply, map_add, mfsResPairCorrVel_add_beta]; rfl
  map_smul' r mu := by
    ext x a
    rw [Pi.smul_apply, PiLp.smul_apply, map_smul, mfsResPairCorrVel_smul_beta]; rfl

/-- **Exterior Stokes PDE satisfaction of `mfsResPairCorrVel` on `fluidDomain c R`.** -/
theorem isHomogeneousStokesOn_mfsResPairCorrVel {P N₁ N₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)} (hYf₁ : ∀ j, Yf₁ j ∈ particleClosureUnion c R)
    {Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)} (hYf₂ : ∀ j, Yf₂ j ∈ particleClosureUnion c R)
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsResPairCorrVel μ Yf₁ Yf₂ beta)
      (mfsResPairCorrPress Yf₁ Yf₂ beta) := by
  refine isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R (Sum.elim Yf₁ Yf₂) _ fun q ↦ ?_
  cases q with
  | inl j => exact hYf₁ j
  | inr j => exact hYf₂ j

/-- Cross-body MFS kernel matrix $Q^{(1,2)} = \mathbb{S}(\mathcal{X}_{f, 2}, Y_1) \in
\mathbb{R}^{2M_f \times 2N_c}$ mapping active coarse source strengths on body 1 to fine
collocation nodes on body 2 (`main.tex:1496`). -/
def resQMatrix {Mf N : ℕ} (μ : ℝ)
    (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mf × Fin 2) (Fin N × Fin 2) ℝ :=
  mfsBlockMatrix μ Xf_other Y

/-- Definitional unfolding of `resQMatrix`. -/
theorem resQMatrix_def {Mf N : ℕ} (μ : ℝ)
    (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    resQMatrix μ Xf_other Y = mfsBlockMatrix μ Xf_other Y := rfl

/-- One-body resistance cross-evaluation matrix $H^{(1,2)} = Q^{(1,2)} P^+ \in
\mathbb{R}^{2M_f \times 2M_c}$ (`main.tex:1492`, `1496`). -/
def resHMatrix {Mf M N : ℕ} (μ : ℝ)
    (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) : Matrix (Fin Mf × Fin 2) (Fin M × Fin 2) ℝ :=
  resQMatrix μ Xf_other Y * (mfsBlockMatrix μ X Y).truncSvdPinv tol

/-- Definitional unfolding of `resHMatrix`. -/
theorem resHMatrix_def {Mf M N : ℕ} (μ : ℝ)
    (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) :
    resHMatrix μ Xf_other X Y tol =
      resQMatrix μ Xf_other Y * (mfsBlockMatrix μ X Y).truncSvdPinv tol := rfl

/-- When `Xf_other` avoids `Set.range X`, applying `resHMatrix` to `mu` evaluates `mfsOneBodyResOp`
(`main.tex:1492`, `1496`, `\eqref{b1rep}`) at the cross-body fine nodes `Xf_other`. -/
theorem resHMatrix_mulVec {Mf M N : ℕ} (μ : ℝ)
    {Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2)} {X : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hdisj : ∀ m : Fin Mf, Xf_other m ∉ Set.range X)
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (mu : Fin M × Fin 2 → ℝ) :
    resHMatrix μ Xf_other X Y tol *ᵥ mu =
      sampleNodalVel Xf_other (mfsOneBodyResOp μ X Y tol mu) := by
  ext ⟨m, a⟩
  rw [resHMatrix_def, resQMatrix_def, ← Matrix.mulVec_mulVec, mfsBlockMatrix_mulVec,
    sampleNodalVel_apply, mfsOneBodyResOp_apply_of_notMem _ _ _ _ _ (hdisj m),
    mfsOneBodyResExtOp_apply, nodalVecEquiv_symm_eq_res]

/-- Fine pair resistance system matrix $F^{(1\text{-}2)} \in \mathbb{R}^{4M_f \times 4N_f}$
(`\eqref{sys2b}`). -/
def resFMatrix {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2))
      ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) ℝ :=
  mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂

/-- Definitional unfolding of `resFMatrix`. -/
theorem resFMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) :
    resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ = mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ := rfl

/-- Applying `resFMatrix` to fine strengths `beta` evaluates `mfsResPairCorrVel` at both fine
collocation node sets `Xf₁` and `Xf₂`. -/
@[simp, grind =]
theorem resFMatrix_mulVec {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (beta : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta =
      Sum.elim (sampleNodalVel Xf₁ (mfsResPairCorrVel μ Yf₁ Yf₂ beta))
        (sampleNodalVel Xf₂ (mfsResPairCorrVel μ Yf₁ Yf₂ beta)) := by
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by
    ext (q | q) <;> rfl
  rw [resFMatrix_def]
  conv_lhs => rw [hsplit, mfsPairBlockMatrix_mulVec]
  ext (⟨m, a⟩ | ⟨m, a⟩)
  · simp only [Sum.elim_inl, Pi.add_apply, sampleNodalVel_apply, mfsResPairCorrVel_eq_add,
      PiLp.add_apply, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq_res]
  · simp only [Sum.elim_inr, Pi.add_apply, sampleNodalVel_apply, mfsResPairCorrVel_eq_add,
      PiLp.add_apply, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq_res]

/-- Right-hand side `[0; -phi₁[mu₁](Xf₂)]` of the fine resistance pair BVP for $\eta^{(1,2)}$
(`\eqref{sys2b}`). -/
def pairResFineRhs {M₁ Mf₁ Mf₂ : ℕ}
    (phi₁ : (Fin M₁ × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2)) (mu₁ : Fin M₁ × Fin 2 → ℝ) :
    (Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2) → ℝ :=
  Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-sampleNodalVel Xf₂ (phi₁ mu₁))

/-- Mirror right-hand side `[-phi₂[mu₂](Xf₁); 0]` of the fine resistance pair BVP for
$\eta^{(2,1)}$ (`main.tex:1539`). -/
def pairResFineRhs₂₁ {M₂ Mf₁ Mf₂ : ℕ}
    (phi₂ : (Fin M₂ × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (mu₂ : Fin M₂ × Fin 2 → ℝ) :
    (Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2) → ℝ :=
  Sum.elim (-sampleNodalVel Xf₁ (phi₂ mu₂)) (0 : Fin Mf₂ × Fin 2 → ℝ)

/-- Backward-stable TSVD fine strength solve
$\beta^{(1,2)} = (F^{(1\text{-}2)})^+ [0; -H^{(1,2)} \mu^{(1)}]$ (`\eqref{bfm}`). -/
def resPairFineStrengths {Mf₁ Mf₂ Nf₁ Nf₂ M₁ N₁ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (tol_f tol_c : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ) :
    (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ :=
  (resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂).truncSvdPinv tol_f *ᵥ
    Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resHMatrix μ Xf₂ X₁ Y₁ tol_c *ᵥ mu₁))

/-- Compact SVD two-step apply formula `\eqref{bfm}` for `resPairFineStrengths`. -/
theorem resPairFineStrengths_eq_of_svd {Mf₁ Mf₂ Nf₁ Nf₂ M₁ N₁ : ℕ} {r : Type*}
    [Fintype r] [DecidableEq r] (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (tol_f tol_c : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ)
    {U : Matrix ((Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2)) r ℝ}
    {V : Matrix ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) r ℝ} {σ : r → ℝ}
    (hF : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ = U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k) :
    resPairFineStrengths μ Xf₁ Xf₂ Yf₁ Yf₂ X₁ Y₁ tol_f tol_c mu₁ =
      V *ᵥ (Matrix.diagonal (fun k ↦ if 0 < σ k ∧ tol_f ≤ σ k then (σ k)⁻¹ else 0) *ᵥ
        (Uᵀ *ᵥ Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resHMatrix μ Xf₂ X₁ Y₁ tol_c *ᵥ mu₁)))) :=
  truncSvdPinv_mulVec_of_svd hF hU hV hσ tol_f _

/-- **Least-squares characterization of `\eqref{bfm}`.** `resPairFineStrengths` yields the
TSVD least-squares minimizer of `(resFMatrix ...).truncSvdTol tol_f` for `[0; -H^{(1,2)} μ₁]`
(and for `tol_f ≤ 0`, the exact Moore–Penrose least-squares minimizer of `resFMatrix`). -/
theorem resPairFineLeastSquares {Mf₁ Mf₂ Nf₁ Nf₂ M₁ N₁ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (tol_f tol_c : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ) :
    let F := resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂
    let b := WithLp.toLp 2
      (Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resHMatrix μ Xf₂ X₁ Y₁ tol_c *ᵥ mu₁)))
    let beta := WithLp.toLp 2 (resPairFineStrengths μ Xf₁ Xf₂ Yf₁ Yf₂ X₁ Y₁ tol_f tol_c mu₁)
    (F.truncSvdTol tol_f).IsLeastSquaresSol b beta ∧
      (tol_f ≤ 0 → F.IsLeastSquaresSol b beta) := by
  intro F b beta
  have htsvd := Matrix.isLeastSquaresSol_truncSvdPinv F tol_f b
  have hlin : (F.truncSvdPinv tol_f).toEuclideanLin b = beta := by
    ext (q | q) <;> rfl
  rw [hlin] at htsvd
  refine ⟨htsvd, fun htol ↦ ?_⟩
  rwa [Matrix.truncSvdTol_eq_self_of_nonpos F htol] at htsvd

/-- **Nodal pair cancellation from exact fine-BVP solve (`\eqref{sys2b}`).** When `betaMap` solves
`resFMatrix *ᵥ betaMap mu₁ = pairResFineRhs phi₁ Xf₂ mu₁` and the coarse nodes `X i`, `X k` embed
among `Xf₁`, `Xf₂`, `mfsResPairCorrOp μ Yf₁ Yf₂ betaMap` satisfies
`ResistanceFramework.IsNodalPairCorrection X phi eta i k`. -/
theorem isNodalPairCorrection_mfs_of_fineSolve {P M Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (phi : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (betaMap : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ))
    {i k : Fin P}
    (h_emb₁ : ∃ emb₁ : Fin M → Fin Mf₁, ∀ m : Fin M, X i m = Xf₁ (emb₁ m))
    (h_emb₂ : ∃ emb₂ : Fin M → Fin Mf₂, ∀ m : Fin M, X k m = Xf₂ (emb₂ m))
    (h_solve : ∀ mu₁ : Fin M × Fin 2 → ℝ,
      resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ betaMap mu₁ =
        pairResFineRhs (phi i) (Mf₁ := Mf₁) Xf₂ mu₁) :
    let eta : Fin P → Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun a b ↦ if a = i ∧ b = k then mfsResPairCorrOp μ Yf₁ Yf₂ betaMap else 0
    IsNodalPairCorrection X phi eta i k := by
  intro eta
  obtain ⟨emb₁, hemb₁⟩ := h_emb₁
  obtain ⟨emb₂, hemb₂⟩ := h_emb₂
  refine ⟨fun mu₁ ↦ ?_, fun mu₁ ↦ ?_⟩
  · have hs := h_solve mu₁
    rw [resFMatrix_mulVec, pairResFineRhs] at hs
    ext ⟨m, a⟩
    have hpt := congrFun hs (Sum.inl (emb₁ m, a))
    simp only [Sum.elim_inl, Pi.zero_apply, sampleNodalVel_apply] at hpt ⊢
    rw [← hemb₁ m] at hpt
    simpa [eta, mfsResPairCorrOp] using hpt
  · have hs := h_solve mu₁
    rw [resFMatrix_mulVec, pairResFineRhs] at hs
    ext ⟨m, a⟩
    have hpt := congrFun hs (Sum.inr (emb₂ m, a))
    simp only [Sum.elim_inr, Pi.neg_apply, sampleNodalVel_apply] at hpt ⊢
    rw [← hemb₂ m] at hpt
    simpa [eta, mfsResPairCorrOp] using hpt

/-- **Isolated-pair $4M \times 4M$ identity block of `twoBodyCollocMatrix` for MFS resistance.**
Given `mfsOneBodyResOp` and bidirectional exact fine-BVP solves `(beta₁₂, beta₂₁)` embedding both
coarse node sets `X i`, `X k` into `Xf₁`, `Xf₂`, the $(i, k)$ $4M \times 4M$ principal submatrix
of `twoBodyCollocMatrix` equals `1`. -/
theorem submatrix_twoBodyCollocMatrix_mfs_eq_one_of_fineSolve {P M N Mf₁ Mf₂ Nf₁ Nf₂ : ℕ}
    (μ : ℝ) {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ r : Fin P, Function.Injective (X r))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (contacts : Fin P → Finset (Fin P))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (beta₁₂ beta₂₁ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ))
    {i k : Fin P} (hik : i ≠ k) (hci : contacts i = {k}) (hck : contacts k = {i})
    (h_emb₁ : ∃ emb₁ : Fin M → Fin Mf₁, ∀ m : Fin M, X i m = Xf₁ (emb₁ m))
    (h_emb₂ : ∃ emb₂ : Fin M → Fin Mf₂, ∀ m : Fin M, X k m = Xf₂ (emb₂ m))
    (h_solve₁₂ : ∀ mu₁ : Fin M × Fin 2 → ℝ,
      resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₁₂ mu₁ =
        pairResFineRhs (mfsOneBodyResOp μ (X i) (Y i) tol) (Mf₁ := Mf₁) Xf₂ mu₁)
    (h_solve₂₁ : ∀ mu₂ : Fin M × Fin 2 → ℝ,
      resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₂₁ mu₂ =
        pairResFineRhs₂₁ (mfsOneBodyResOp μ (X k) (Y k) tol) (Mf₂ := Mf₂) Xf₁ mu₂) :
    let phi : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun r ↦ mfsOneBodyResOp μ (X r) (Y r) tol
    let eta : Fin P → Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun a b ↦
        if a = i ∧ b = k then mfsResPairCorrOp μ Yf₁ Yf₂ beta₁₂
        else if a = k ∧ b = i then mfsResPairCorrOp μ Yf₁ Yf₂ beta₂₁
        else 0
    (twoBodyCollocMatrix X contacts phi eta).submatrix
      (Sum.elim (Prod.mk i) (Prod.mk k)) (Sum.elim (Prod.mk i) (Prod.mk k)) = 1 := by
  intro phi eta
  obtain ⟨emb₁, hemb₁⟩ := h_emb₁
  obtain ⟨emb₂, hemb₂⟩ := h_emb₂
  have hrep : IsReproducingOneBody X phi := isReproducingOneBody_mfsOneBodyResOp μ hX_inj Y tol
  have hη₁₂ : IsNodalPairCorrection X phi eta i k := by
    refine ⟨fun mu₁ ↦ ?_, fun mu₁ ↦ ?_⟩
    · have hs := h_solve₁₂ mu₁
      rw [resFMatrix_mulVec, pairResFineRhs] at hs
      ext ⟨m, a⟩
      have hpt := congrFun hs (Sum.inl (emb₁ m, a))
      simp only [Sum.elim_inl, Pi.zero_apply, sampleNodalVel_apply] at hpt ⊢
      rw [← hemb₁ m] at hpt
      simpa [eta, mfsResPairCorrOp] using hpt
    · have hs := h_solve₁₂ mu₁
      rw [resFMatrix_mulVec, pairResFineRhs] at hs
      ext ⟨m, a⟩
      have hpt := congrFun hs (Sum.inr (emb₂ m, a))
      simp only [Sum.elim_inr, Pi.neg_apply, sampleNodalVel_apply] at hpt ⊢
      rw [← hemb₂ m] at hpt
      simpa [eta, phi, mfsResPairCorrOp] using hpt
  have hη₂₁ : IsNodalPairCorrection X phi eta k i := by
    refine ⟨fun mu₂ ↦ ?_, fun mu₂ ↦ ?_⟩
    · have hs := h_solve₂₁ mu₂
      rw [resFMatrix_mulVec, pairResFineRhs₂₁] at hs
      ext ⟨m, a⟩
      have hpt := congrFun hs (Sum.inr (emb₂ m, a))
      simp only [Sum.elim_inr, Pi.zero_apply, sampleNodalVel_apply] at hpt ⊢
      rw [← hemb₂ m] at hpt
      simpa [eta, hik.symm, mfsResPairCorrOp] using hpt
    · have hs := h_solve₂₁ mu₂
      rw [resFMatrix_mulVec, pairResFineRhs₂₁] at hs
      ext ⟨m, a⟩
      have hpt := congrFun hs (Sum.inl (emb₁ m, a))
      simp only [Sum.elim_inl, Pi.neg_apply, sampleNodalVel_apply] at hpt ⊢
      rw [← hemb₁ m] at hpt
      simpa [eta, hik.symm, phi, mfsResPairCorrOp] using hpt
  exact submatrix_twoBodyCollocMatrix_pair_eq_one hci hck hrep hη₁₂ hη₂₁

/-- Specialization of `submatrix_twoBodyCollocMatrix_mfs_eq_one_of_fineSolve` to the two-particle
case $P = 2$: `twoBodyCollocMatrix X contacts phi eta = 1`. -/
theorem twoBodyCollocMatrix_mfs_fin_two_eq_one {M N Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    {X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ r : Fin 2, Function.Injective (X r))
    (Y : Fin 2 → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (contacts : Fin 2 → Finset (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (beta₁₂ beta₂₁ : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ))
    (hc0 : contacts 0 = {1}) (hc1 : contacts 1 = {0})
    (h_emb₁ : ∃ emb₁ : Fin M → Fin Mf₁, ∀ m : Fin M, X 0 m = Xf₁ (emb₁ m))
    (h_emb₂ : ∃ emb₂ : Fin M → Fin Mf₂, ∀ m : Fin M, X 1 m = Xf₂ (emb₂ m))
    (h_solve₁₂ : ∀ mu₁ : Fin M × Fin 2 → ℝ,
      resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₁₂ mu₁ =
        pairResFineRhs (mfsOneBodyResOp μ (X 0) (Y 0) tol) (Mf₁ := Mf₁) Xf₂ mu₁)
    (h_solve₂₁ : ∀ mu₂ : Fin M × Fin 2 → ℝ,
      resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₂₁ mu₂ =
        pairResFineRhs₂₁ (mfsOneBodyResOp μ (X 1) (Y 1) tol) (Mf₂ := Mf₂) Xf₁ mu₂) :
    let phi : Fin 2 → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun r ↦ mfsOneBodyResOp μ (X r) (Y r) tol
    let eta : Fin 2 → Fin 2 → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun a b ↦
        if a = 0 ∧ b = 1 then mfsResPairCorrOp μ Yf₁ Yf₂ beta₁₂
        else if a = 1 ∧ b = 0 then mfsResPairCorrOp μ Yf₁ Yf₂ beta₂₁
        else 0
    twoBodyCollocMatrix X contacts phi eta = 1 := by
  intro phi eta
  have hpair := submatrix_twoBodyCollocMatrix_mfs_eq_one_of_fineSolve μ hX_inj Y tol contacts
    Xf₁ Xf₂ Yf₁ Yf₂ beta₁₂ beta₂₁ (by decide) hc0 hc1 h_emb₁ h_emb₂ h_solve₁₂ h_solve₂₁
  ext ⟨a, ja⟩ ⟨b, qb⟩
  fin_cases a <;> fin_cases b
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inl ja)) (Sum.inl qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inl ja)) (Sum.inr qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inr ja)) (Sum.inl qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hpair (Sum.inr ja)) (Sum.inr qb)

/-- **Symmetrized pair RHS linearity (Remark "Symmetrizing pairs", `main.tex:1538--1539`,
`1541`).** When `beta₁₂` solves `resFMatrix *ᵥ beta₁₂ = [0; -H₁₂ μ₁]` and `beta₂₁` solves
`resFMatrix *ᵥ beta₂₁ = [-H₂₁ μ₂; 0]`, the combined vector `beta₁₂ + beta₂₁` solves
`resFMatrix *ᵥ (beta₁₂ + beta₂₁) = -(fromBlocks 0 Q₂₁ Q₁₂ 0 *ᵥ Sum.elim lamBar₁ lamBar₂)` with
`lamBar_r = P_r^+ μ_r`. -/
theorem symmetrized_resPairFine_eq_add {Mf₁ Mf₂ Nf₁ Nf₂ M₁ M₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ) (mu₂ : Fin M₂ × Fin 2 → ℝ)
    (beta₁₂ beta₂₁ : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ)
    (h₁₂ : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₁₂ =
      Sum.elim (0 : Fin Mf₁ × Fin 2 → ℝ) (-(resHMatrix μ Xf₂ X₁ Y₁ tol *ᵥ mu₁)))
    (h₂₁ : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta₂₁ =
      Sum.elim (-(resHMatrix μ Xf₁ X₂ Y₂ tol *ᵥ mu₂)) (0 : Fin Mf₂ × Fin 2 → ℝ)) :
    let lamBar₁ := (mfsBlockMatrix μ X₁ Y₁).truncSvdPinv tol *ᵥ mu₁
    let lamBar₂ := (mfsBlockMatrix μ X₂ Y₂).truncSvdPinv tol *ᵥ mu₂
    resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ (beta₁₂ + beta₂₁) =
      -(Matrix.fromBlocks 0 (resQMatrix μ Xf₁ Y₂) (resQMatrix μ Xf₂ Y₁) 0 *ᵥ
          Sum.elim lamBar₁ lamBar₂) := by
  intro lamBar₁ lamBar₂
  rw [Matrix.mulVec_add, h₁₂, h₂₁, Matrix.fromBlocks_mulVec]
  ext (q | q)
  · simp [resHMatrix_def, lamBar₂, Matrix.mulVec_mulVec]
  · simp [resHMatrix_def, lamBar₁, Matrix.mulVec_mulVec]

/-- **Erratum schematic consequence for the double-minus schematic in Remark "Symmetrizing pairs"
(`main.tex:1571--1579`, `1581--1595`, `arXiv:2606.11273v1`).** Using `lamBarNeg := -(P^+ *ᵥ mu)`
(`main.tex:1587`) followed by `-(diag_offDiag Q)` (`main.tex:1571`) cancels the two minus signs,
giving RHS `+Sum.elim (H₂₁ *ᵥ mu₂) (H₁₂ *ᵥ mu₁)` instead of the negated RHS. Whenever the
resulting fine vector `beta_bad` solves `resFMatrix *ᵥ beta_bad = Sum.elim (H₂₁ *ᵥ mu₂) (H₁₂ *ᵥ
mu₁)`, the cross-body velocity residual on body 0 at `X 0` evaluates to `2 • sampleNodalVel (X 0)
(phi₁ mu₁)` (doubling the error rather than canceling it to `0`). A concrete non-vacuous two-disk
counterexample is formalized in `exists_two_body_offDiag_nonzero_of_neg_pinv`
(`ResistanceWitnesses`). -/
theorem two_body_colloc_offDiag_doubled_if_neg_pinv {M N Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin 2 → Fin N → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (hdisj₁ : ∀ m : Fin Mf₁, Xf₁ m ∉ Set.range (X 1))
    (hdisj₂ : ∀ m : Fin Mf₂, Xf₂ m ∉ Set.range (X 0))
    {emb₁ : Fin M → Fin Mf₁} (hemb₁ : ∀ m : Fin M, X 0 m = Xf₁ (emb₁ m))
    (mu₀ mu₁ : Fin M × Fin 2 → ℝ)
    (beta_bad : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ)
    (h_bad : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta_bad =
      -(Matrix.fromBlocks 0 (resQMatrix μ Xf₁ (Y 1)) (resQMatrix μ Xf₂ (Y 0)) 0 *ᵥ
        (-(Matrix.fromBlocks ((mfsBlockMatrix μ (X 0) (Y 0)).truncSvdPinv tol) 0 0
          ((mfsBlockMatrix μ (X 1) (Y 1)).truncSvdPinv tol) *ᵥ Sum.elim mu₀ mu₁)))) :
    sampleNodalVel (X 0) (mfsOneBodyResOp μ (X 1) (Y 1) tol mu₁) +
        sampleNodalVel (X 0) (mfsResPairCorrVel μ Yf₁ Yf₂ beta_bad) =
      (2 : ℝ) • sampleNodalVel (X 0) (mfsOneBodyResOp μ (X 1) (Y 1) tol mu₁) := by
  have hrhs : resFMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta_bad =
      Sum.elim (sampleNodalVel Xf₁ (mfsOneBodyResOp μ (X 1) (Y 1) tol mu₁))
        (sampleNodalVel Xf₂ (mfsOneBodyResOp μ (X 0) (Y 0) tol mu₀)) := by
    rw [h_bad, Matrix.mulVec_neg, neg_neg, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    have hL : (Sum.elim mu₀ mu₁) ∘ Sum.inl = mu₀ := rfl
    have hR : (Sum.elim mu₀ mu₁) ∘ Sum.inr = mu₁ := rfl
    ext (q | q)
    · simp only [Sum.elim_inl, Matrix.zero_mulVec, zero_add, add_zero]
      have h1 : ((mfsBlockMatrix μ (X 0) (Y 0)).truncSvdPinv tol *ᵥ
              (Sum.elim mu₀ mu₁ ∘ Sum.inl) ⊕ᵥ
            (mfsBlockMatrix μ (X 1) (Y 1)).truncSvdPinv tol *ᵥ
              (Sum.elim mu₀ mu₁ ∘ Sum.inr)) ∘ Sum.inr =
          (mfsBlockMatrix μ (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu₁ := by
        rw [hR]; rfl
      rw [h1, Matrix.mulVec_mulVec, ← resHMatrix_def, resHMatrix_mulVec μ hdisj₁]
    · simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
      have h0 : ((mfsBlockMatrix μ (X 0) (Y 0)).truncSvdPinv tol *ᵥ
              (Sum.elim mu₀ mu₁ ∘ Sum.inl) ⊕ᵥ
            (mfsBlockMatrix μ (X 1) (Y 1)).truncSvdPinv tol *ᵥ
              (Sum.elim mu₀ mu₁ ∘ Sum.inr)) ∘ Sum.inl =
          (mfsBlockMatrix μ (X 0) (Y 0)).truncSvdPinv tol *ᵥ mu₀ := by
        rw [hL]; rfl
      rw [h0, Matrix.mulVec_mulVec, ← resHMatrix_def, resHMatrix_mulVec μ hdisj₂]
  rw [resFMatrix_mulVec] at hrhs
  have h0 : sampleNodalVel (X 0) (mfsResPairCorrVel μ Yf₁ Yf₂ beta_bad) =
      sampleNodalVel (X 0) (mfsOneBodyResOp μ (X 1) (Y 1) tol mu₁) := by
    ext ⟨m, a⟩
    have hpt := congrFun hrhs (Sum.inl (emb₁ m, a))
    simp only [Sum.elim_inl, sampleNodalVel_apply] at hpt ⊢
    rwa [← hemb₁ m] at hpt
  rw [h0, two_smul]

end TwoBodyResistanceMFS

end Papers.arxiv_2606_11273

end

