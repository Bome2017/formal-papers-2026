module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo G Rebholz, "Convergence
   analysis and proof of acceleration for NGMRES applied to the Picard iteration for
   Navier-Stokes equations", arXiv:2604.12922, https://arxiv.org/abs/2604.12922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint
public import Papers.arxiv_2604_12922.GeneralDepth

/-!
# Concrete Infinite-Dimensional Sobolev Space Instantiation and Non-Vacuity

This module instantiates the NGMRES–Picard Navier–Stokes convergence theory of He and Rebholz
(`arXiv:2604.12922`) directly on the canonical infinite-dimensional divergence-free Sobolev
velocity space $V = \{ v \in H_0^1(\Omega)^d : (\nabla \cdot v, q) = 0 \; \forall q \in Q \}$
(`TauCeti.PDE.solenoidalH10Submodule Ω`) and canonical Oseen–Picard operator
`TauCeti.PDE.solenoidalOseenPicardMap` for any bounded open domain $\Omega \subset \mathbb{R}^d$
($d = 2, 3$).

## Main declarations

- **Convective form identification and trilinear constant $M$**:
  `galerkinTemamForm_solenoidal_eq_convective`, `exists_sobolevConvectiveConst`,
  `sobolevConvectiveConst`, `sobolevConvectiveConst_pos`, `abs_sobolevConvectiveForm_le`.
- **Infinite-dimensional Hilbert-space $V'$-minimizer existence**:
  `isDualFormBounded_of_strongDual_solenoidal`, `solenoidalGradRiesz`,
  `galerkinGradForm_solenoidalGradRiesz`, `dualFormNorm_eq_formNorm_solenoidalGradRiesz`,
  `solenoidalNonlinearResidualCLM`, `exists_isDualAffineMinimizer_solenoidal`.
- **Instantiated main results on $V$**: `sobolev_lemma_picard_nonlinear_residual`,
  `sobolev_thm_ngmres_depthZero`, `sobolev_thm_ngmres_generalDepth`.
- **Concrete unit-ball joint non-vacuity ($d = 2, 3$)**:
  `exists_nonvacuous_sobolev_ngmres_unitBall`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12922

open MeasureTheory TauCeti.PDE TopologicalSpace
open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section PolymorphicHilbertHelpers

private def hilbertGradRiesz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H →L[ℝ] ℝ)
    (hcoerc : ∃ α > 0, ∀ v : H, α * ‖v‖ * ‖v‖ ≤ A v v) :
    StrongDual ℝ H →L[ℝ] H :=
  IsCoercive.solutionOfFunctional (B := A) hcoerc

private theorem hilbertGradRiesz_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hAeq : ∀ u v : H, A u v = Aₗ u v)
    (hcoerc : ∃ α > 0, ∀ v : H, α * ‖v‖ * ‖v‖ ≤ A v v)
    (ℓ : StrongDual ℝ H) (v : H) :
    Aₗ (hilbertGradRiesz A hcoerc ℓ) v = ℓ v := by
  rw [← hAeq]
  exact IsCoercive.apply_solutionOfFunctional_eq (B := A) hcoerc ℓ v

private theorem dualFormNorm_eq_formNorm_hilbertGradRiesz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hAeq : ∀ u v : H, A u v = Aₗ u v) (hA : IsInnerProductForm Aₗ)
    (hcoerc : ∃ α > 0, ∀ v : H, α * ‖v‖ * ‖v‖ ≤ A v v) (ℓ : StrongDual ℝ H) :
    dualFormNorm Aₗ ℓ.toLinearMap = formNorm Aₗ (hilbertGradRiesz A hcoerc ℓ) := by
  have heq : ℓ.toLinearMap = Aₗ (hilbertGradRiesz A hcoerc ℓ) := by
    ext v
    exact (hilbertGradRiesz_spec hAeq hcoerc ℓ v).symm
  rw [heq]
  exact dualFormNorm_apply_left hA _

private theorem exists_isDualAffineMinimizer_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hAeq : ∀ u v : H, A u v = Aₗ u v) (hA : IsInnerProductForm Aₗ)
    (hcoerc : ∃ α > 0, ∀ v : H, α * ‖v‖ * ‖v‖ ≤ A v v) {n : ℕ}
    (r : Fin (n + 1) → StrongDual ℝ H) :
    ∃ α : Fin (n + 1) → ℝ, IsDualAffineMinimizer Aₗ (fun j ↦ (r j).toLinearMap) α := by
  obtain ⟨α, hα⟩ := exists_isAndersonMinimizer hA (fun j ↦ hilbertGradRiesz A hcoerc (r j))
  refine ⟨α, isDualAffineMinimizer_iff.mpr ⟨hα.isAffineWeight, fun α' hα' ↦ ?_⟩⟩
  have hnorm :
      ∀ β : Fin (n + 1) → ℝ,
        dualFormNorm Aₗ (affineComb (fun j ↦ (r j).toLinearMap) β) =
          formNorm Aₗ (affineComb (fun j ↦ hilbertGradRiesz A hcoerc (r j)) β) := fun β ↦ by
    let ℓ : StrongDual ℝ H := ∑ j : Fin (n + 1), β j • r j
    have hℓ_lin : ℓ.toLinearMap = affineComb (fun j ↦ (r j).toLinearMap) β := by
      ext v
      simp [ℓ, affineComb_def]
    have hℓ_riesz :
        hilbertGradRiesz A hcoerc ℓ = affineComb (fun j ↦ hilbertGradRiesz A hcoerc (r j)) β := by
      simp [ℓ, affineComb_def]
    rw [← hℓ_lin, dualFormNorm_eq_formNorm_hilbertGradRiesz hAeq hA hcoerc ℓ, hℓ_riesz]
  rw [hnorm α, hnorm α']
  exact hα.formNorm_le hα'

private def hilbertNonlinearResidualCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ)
    (f : StrongDual ℝ H) (v : H) : StrongDual ℝ H :=
  ν • A v + b v v - f

private theorem hilbertNonlinearResidualCLM_toLinearMap {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {A : H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {b : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {bₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hAeq : ∀ u v : H, A u v = Aₗ u v) (hbEq : ∀ u v w : H, b u v w = bₗ u v w)
    (ν : ℝ) (f : StrongDual ℝ H) (v : H) :
    (hilbertNonlinearResidualCLM A b ν f v).toLinearMap =
      nsNonlinearResidual Aₗ bₗ ν f.toLinearMap v := by
  ext χ
  simp [hilbertNonlinearResidualCLM, hAeq, hbEq]

private theorem thm_ngmres_generalDepth_of_picardMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    {f : V →ₗ[ℝ] ℝ} {q : V → V}
    (hA : IsInnerProductForm A) (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hκ : oseenKappa M ν F < 1) (hαBar : 0 ≤ αBar)
    (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : V, b w v v = 0)
    (hb : ∀ w u v : V, |b w u v| ≤ M * formNorm A w * formNorm A u * formNorm A v)
    (hq : ∀ u : V, IsOseenPicardStep A b ν f u (q u))
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (uHist : Fin (m + 1) → V) (uNext : V) (α : Fin (m + 2) → ℝ),
        (∀ j : Fin (m + 2), |α j| ≤ αBar) →
        IsNGMRESStep A b ν f uHist (q (uHist 0)) α uNext →
        dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
            ngmresGainTheta A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f) (q (uHist 0)) uHist) α *
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
            C * ∑ i : Fin (m + 1),
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 ∧
          dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
            ngmresGainGamma A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f) (q (uHist 0)) uHist) α *
              oseenKappa M ν F *
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
            C * ∑ i : Fin (m + 1),
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := thm_ngmres_generalDepth hA hν hM hF hκ hαBar hf hskew hb m
  exact ⟨C, hC_nn, fun uHist uNext α hαB hstep ↦
    hC uHist (q (uHist 0)) uNext α hαB hstep (fun s ↦ ⟨q (uHist s.succ), hq (uHist s.succ)⟩)⟩

private theorem exists_nonvacuous_ngmres_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {b : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {bₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {M : ℝ} (hAeq : ∀ u v : H, A u v = Aₗ u v) (hbEq : ∀ u v w : H, b u v w = bₗ u v w)
    (hA : IsInnerProductForm Aₗ) (hcoerc : ∃ α > 0, ∀ v : H, α * ‖v‖ * ‖v‖ ≤ A v v)
    (hM_pos : 0 < M)
    (q : StrongDual ℝ H → H → H)
    (hq : ∀ (f : StrongDual ℝ H) (u : H), IsOseenPicardStep Aₗ bₗ 1 f.toLinearMap u (q f u))
    {u₀ : H} (hu₀ : u₀ ≠ 0) (m : ℕ) :
    ∃ (f : StrongDual ℝ H) (uHist : Fin (m + 1) → H) (uNext : H)
      (α : Fin (m + 2) → ℝ) (αBar : ℝ),
      f ≠ 0 ∧ uHist 0 ≠ 0 ∧
      0 < oseenKappa M 1 (dualFormNorm Aₗ f.toLinearMap) ∧
      oseenKappa M 1 (dualFormNorm Aₗ f.toLinearMap) < 1 ∧
      (∀ j : Fin (m + 2), |α j| ≤ αBar) ∧
      IsNGMRESStep Aₗ bₗ 1 f.toLinearMap uHist (q f (uHist 0)) α uNext := by
  have hu₀_norm_pos : 0 < formNorm Aₗ u₀ := (formNorm_pos_iff hA).mpr hu₀
  let c : ℝ := (2 * M * formNorm Aₗ u₀)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let f : StrongDual ℝ H := c • A u₀
  have hf_norm : dualFormNorm Aₗ f.toLinearMap = c * formNorm Aₗ u₀ := by
    have hlin : f.toLinearMap = c • Aₗ u₀ := by
      ext v
      simp [f, hAeq]
    rw [hlin, dualFormNorm_smul, abs_of_pos hc_pos, dualFormNorm_apply_left hA u₀]
  have hf_norm_eq : dualFormNorm Aₗ f.toLinearMap = (2 * M)⁻¹ := by
    rw [hf_norm]
    dsimp only [c]
    field_simp [hM_pos.ne', hu₀_norm_pos.ne']
  have hf_ne : f ≠ 0 := by
    intro h0
    have hzero : dualFormNorm Aₗ f.toLinearMap = 0 := by
      rw [h0]
      exact dualFormNorm_zero Aₗ
    rw [hf_norm_eq] at hzero
    exact (inv_pos.mpr (mul_pos two_pos hM_pos)).ne' hzero
  have hκ_eq : oseenKappa M 1 (dualFormNorm Aₗ f.toLinearMap) = 1 / 2 := by
    rw [oseenKappa_def, hf_norm_eq]
    field_simp [hM_pos.ne']
  let uHist : Fin (m + 1) → H := fun _ ↦ u₀
  let uTilde := q f (uHist 0)
  let resCLM : H → StrongDual ℝ H := fun v ↦ (1 : ℝ) • A v + b v v - f
  have hresCLM : ∀ v : H, (resCLM v).toLinearMap = nsNonlinearResidual Aₗ bₗ 1 f.toLinearMap v :=
    fun v ↦ by
      ext χ
      simp [resCLM, hAeq, hbEq]
  let rCLM : Fin (m + 2) → StrongDual ℝ H := Fin.cons (resCLM uTilde) (fun i ↦ resCLM (uHist i))
  obtain ⟨α, hmin⟩ := exists_isDualAffineMinimizer_of_hilbert hAeq hA hcoerc rCLM
  have hr_eq :
      (fun j ↦ (rCLM j).toLinearMap) =
        ngmresResidualTuple (nsNonlinearResidual Aₗ bₗ 1 f.toLinearMap) uTilde uHist := by
    ext j v
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [rCLM, hresCLM]
    · simp [rCLM, hresCLM]
  rw [hr_eq] at hmin
  let αBar : ℝ := ∑ j : Fin (m + 2), |α j|
  refine ⟨f, uHist, affineComb (Fin.cons uTilde uHist) α, α, αBar, hf_ne, hu₀, ?_, ?_, ?_, ?_⟩
  · rw [hκ_eq]; norm_num
  · rw [hκ_eq]; norm_num
  · intro j
    exact Finset.single_le_sum (f := fun i : Fin (m + 2) ↦ |α i|)
      (fun i _ ↦ abs_nonneg (α i)) (Finset.mem_univ j)
  · exact isNGMRESStep_iff.mpr ⟨hq f (uHist 0), hmin, rfl⟩

end PolymorphicHilbertHelpers

section SobolevInstantiation

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- High-priority local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevH10VecNormedAddCommGroup :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- High-priority local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevH10VecInnerProductSpace :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- High-priority local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevH10VecNormedSpace :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- High-priority local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevH10VecAddCommGroup :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- High-priority local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevH10VecModule :
    Module ℝ (SobolevH10Vec Ω) := inferInstance
/-- High-priority local `NormedAddCommGroup` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevSubNormedAddCommGroup
    (V : Submodule ℝ (SobolevH10Vec Ω)) : NormedAddCommGroup V := Submodule.normedAddCommGroup V
/-- High-priority local `InnerProductSpace` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevSubInnerProductSpace
    (V : Submodule ℝ (SobolevH10Vec Ω)) : InnerProductSpace ℝ V := Submodule.innerProductSpace V
/-- High-priority local `NormedSpace` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance (priority := high) instSobolevSubNormedSpace
    (V : Submodule ℝ (SobolevH10Vec Ω)) : NormedSpace ℝ V := InnerProductSpace.toNormedSpace
/-- High-priority local `CompleteSpace` shortcut on `solenoidalH10Submodule Ω`. -/
local instance (priority := high) instSolenoidalH10CompleteSpace :
    CompleteSpace (solenoidalH10Submodule Ω) := completeSpace_solenoidalH10Submodule

/-- On the divergence-free space $V = \mathrm{solenoidalH10Submodule}\ \Omega$, the canonical
skew-symmetric Temam form `galerkinTemamForm` coincides identically with the unskewed convective
integral $(v \cdot \nabla w, \chi)$ (`TauCeti.PDE.sobolevConvectiveForm`). -/
theorem galerkinTemamForm_solenoidal_eq_convective
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (v w χ : solenoidalH10Submodule Ω) :
    galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) v w χ =
      sobolevConvectiveForm hb hd1 hd3 v.1 w.1 χ.1 :=
  (galerkinTemamForm_apply hb hd1 hd3 _ v w χ).trans
    (temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 v.2 w.1 χ.1)

/-- Trilinear boundedness of the convective form on $V = \mathrm{solenoidalH10Submodule}\ \Omega$:
there exists $M > 0$ depending only on $\Omega$ such that
$|(v \cdot \nabla w, \chi)| \le M \|\nabla v\| \|\nabla w\| \|\nabla \chi\|$ for all
$v, w, \chi \in V$. -/
theorem exists_sobolevConvectiveConst
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ M > 0, ∀ v w χ : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) v w χ| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) χ :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).elim fun _ hCp ↦
    (exists_temamCoupledConst hb hd1 hd3 hCp.1 hCp.2).elim fun M hM ↦
      ⟨M, hM.1, fun v w χ ↦
        (congrArg abs (galerkinTemamForm_apply hb hd1 hd3 _ v w χ)).le.trans <|
          (hM.2.2 v.1 w.1 χ.1).trans_eq <|
            congrArg₂ (· * ·)
              (congrArg₂ (· * ·)
                (congrArg (M * ·) (formNorm_galerkinGradForm_eq _ v).symm)
                (formNorm_galerkinGradForm_eq _ w).symm)
              (formNorm_galerkinGradForm_eq _ χ).symm⟩

/-- Canonical choice of convective constant $M > 0$ on a bounded domain
$\Omega \subset \mathbb{R}^d$ ($1 \le d \le 3$). -/
def sobolevConvectiveConst
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : ℝ :=
  Classical.choose (exists_sobolevConvectiveConst hb hd1 hd3)

/-- Positivity of `sobolevConvectiveConst`. -/
lemma sobolevConvectiveConst_pos
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    0 < sobolevConvectiveConst hb hd1 hd3 :=
  (Classical.choose_spec (exists_sobolevConvectiveConst hb hd1 hd3)).1

/-- Trilinear bound satisfied by `sobolevConvectiveConst` on `solenoidalH10Submodule Ω`. -/
lemma abs_sobolevConvectiveForm_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (v w χ : solenoidalH10Submodule Ω) :
    |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) v w χ| ≤
      sobolevConvectiveConst hb hd1 hd3 *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) χ :=
  (Classical.choose_spec (exists_sobolevConvectiveConst hb hd1 hd3)).2 v w χ

/-- Every continuous linear functional $f \in V'$ (`StrongDual ℝ (solenoidalH10Submodule Ω)`) is
bounded with respect to the gradient norm $\|\nabla \cdot\|$. -/
theorem isDualFormBounded_of_strongDual_solenoidal
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) :
    IsDualFormBounded (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c hc ↦
    isDualFormBounded_iff.mpr ⟨‖f‖ * c⁻¹, fun v ↦
      ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm v)).trans <|
        (mul_le_mul_of_nonneg_left
          (by rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe, le_inv_mul_iff₀ hc.1]
              exact hc.2 v.1)
          (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm⟩

/-- Gradient-form Riesz representation map $R_A : V' \to_L V$ on the infinite-dimensional Hilbert
space $V = \mathrm{solenoidalH10Submodule}\ \Omega$, satisfying
$(\nabla (R_A \ell), \nabla v) = \ell(v)$ for all $v \in V$. -/
def solenoidalGradRiesz
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    StrongDual ℝ (solenoidalH10Submodule Ω) →L[ℝ] solenoidalH10Submodule Ω :=
  hilbertGradRiesz (solenoidalGradBilinL Ω) (exists_coercive_solenoidalGradBilinL hb)

/-- Defining variational property of `solenoidalGradRiesz`:
$(\nabla (R_A \ell), \nabla v) = \ell(v)$ for all $v \in V$. -/
theorem galerkinGradForm_solenoidalGradRiesz
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ℓ : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    galerkinGradForm (solenoidalH10Submodule Ω) (solenoidalGradRiesz hb ℓ) v = ℓ v :=
  hilbertGradRiesz_spec (A := solenoidalGradBilinL Ω) solenoidalGradBilinL_apply
    (exists_coercive_solenoidalGradBilinL hb) ℓ v

/-- Riesz isometry: $\|\ell\|_{V'} = \|\nabla (R_A \ell)\|$ for every continuous functional
$\ell \in V'$. -/
theorem dualFormNorm_eq_formNorm_solenoidalGradRiesz
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ℓ : StrongDual ℝ (solenoidalH10Submodule Ω)) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) ℓ.toLinearMap =
      formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (solenoidalGradRiesz hb ℓ) :=
  dualFormNorm_eq_formNorm_hilbertGradRiesz (A := solenoidalGradBilinL Ω) solenoidalGradBilinL_apply
    (isInnerProductForm_galerkinGradForm hb _) (exists_coercive_solenoidalGradBilinL hb) ℓ

/-- Continuous-functional upgrade of the Navier–Stokes nonlinear residual $g(v) \in V'$. -/
def solenoidalNonlinearResidualCLM
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (v : solenoidalH10Submodule Ω) : StrongDual ℝ (solenoidalH10Submodule Ω) :=
  hilbertNonlinearResidualCLM (solenoidalGradBilinL Ω) (solenoidalTemamTrilinL hb hd1 hd3) ν f v

/-- `solenoidalNonlinearResidualCLM` agrees pointwise with `nsNonlinearResidual`. -/
@[simp]
lemma solenoidalNonlinearResidualCLM_toLinearMap
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (ν : ℝ)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    (solenoidalNonlinearResidualCLM hb hd1 hd3 ν f v).toLinearMap =
      nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap v :=
  hilbertNonlinearResidualCLM_toLinearMap (A := solenoidalGradBilinL Ω)
    (b := solenoidalTemamTrilinL hb hd1 hd3) solenoidalGradBilinL_apply
    (solenoidalTemamTrilinL_apply hb hd1 hd3) ν f v

/-- Existence of an exact $V'$-minimizer $\alpha \in \mathbb{R}^{n+1}$ for any finite family of
continuous functionals on the infinite-dimensional Hilbert space
$V = \mathrm{solenoidalH10Submodule}\ \Omega$. -/
theorem exists_isDualAffineMinimizer_solenoidal
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {n : ℕ}
    (r : Fin (n + 1) → StrongDual ℝ (solenoidalH10Submodule Ω)) :
    ∃ α : Fin (n + 1) → ℝ,
      IsDualAffineMinimizer (galerkinGradForm (solenoidalH10Submodule Ω))
        (fun j ↦ (r j).toLinearMap) α :=
  exists_isDualAffineMinimizer_of_hilbert (A := solenoidalGradBilinL Ω) solenoidalGradBilinL_apply
    (isInnerProductForm_galerkinGradForm hb _) (exists_coercive_solenoidalGradBilinL hb) r

/-- Oseen–Picard residual and contraction bounds instantiated on
$V = \mathrm{solenoidalH10Submodule}\ \Omega$ with the Lax–Milgram Picard operator
`solenoidalOseenPicardMap`. -/
theorem sobolev_lemma_picard_nonlinear_residual
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (u : solenoidalH10Submodule Ω) :
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let b := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    let uTilde := solenoidalOseenPicardMap hb hd1 hd3 hν f u
    let κ := oseenKappa (sobolevConvectiveConst hb hd1 hd3) ν (dualFormNorm A f.toLinearMap)
    formNorm A (picardResidual u uTilde) ≤
        ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap u) ∧
      dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uTilde) ≤
        κ * dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap u) :=
  lemma_picard_nonlinear_residual (isInnerProductForm_galerkinGradForm hb _) hν
    (sobolevConvectiveConst_pos hb hd1 hd3).le (dualFormNorm_nonneg _ _)
    (abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      (isDualFormBounded_iff.mp (isDualFormBounded_of_strongDual_solenoidal hb f)))
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ u)
    (abs_sobolevConvectiveForm_le hb hd1 hd3)
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f u)

/-- Depth-zero ($m = 0$) NGMRES–Picard convergence bounds instantiated on
$V = \mathrm{solenoidalH10Submodule}\ \Omega$. -/
theorem sobolev_thm_ngmres_depthZero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν α αBar : ℝ} (hν : 0 < ν) (hα : |α| ≤ αBar)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (uCurr uNext : solenoidalH10Submodule Ω)
    (hstep : IsNGMRESStepZero (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
      f.toLinearMap uCurr (solenoidalOseenPicardMap hb hd1 hd3 hν f uCurr) α uNext) :
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let b := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    let M := sobolevConvectiveConst hb hd1 hd3
    let uTilde := solenoidalOseenPicardMap hb hd1 hd3 hν f uCurr
    let r := ngmresResidualTuple (nsNonlinearResidual A b ν f.toLinearMap) uTilde ![uCurr]
    let κ := oseenKappa M ν (dualFormNorm A f.toLinearMap)
    dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uNext) ≤
        ngmresGainTheta A r ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uCurr) ^ 2 ∧
      dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uNext) ≤
        ngmresGainGamma A r ![α, 1 - α] * κ *
          dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uCurr) ^ 2 :=
  thm_ngmres_depthZero (isInnerProductForm_galerkinGradForm hb _) hν
    (sobolevConvectiveConst_pos hb hd1 hd3).le (dualFormNorm_nonneg _ _) hα
    (abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      (isDualFormBounded_iff.mp (isDualFormBounded_of_strongDual_solenoidal hb f)))
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ uCurr)
    (abs_sobolevConvectiveForm_le hb hd1 hd3) hstep

/-- General-depth ($m \ge 0$) NGMRES–Picard convergence bounds instantiated on
$V = \mathrm{solenoidalH10Submodule}\ \Omega$, where Lax–Milgram automatically supplies every
Picard update in the history window. -/
theorem sobolev_thm_ngmres_generalDepth
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν αBar : ℝ} (hν : 0 < ν) (hαBar : 0 ≤ αBar)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hκ : oseenKappa (sobolevConvectiveConst hb hd1 hd3) ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (m : ℕ) :
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let b := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    let κ := oseenKappa (sobolevConvectiveConst hb hd1 hd3) ν (dualFormNorm A f.toLinearMap)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (uHist : Fin (m + 1) → solenoidalH10Submodule Ω)
        (uNext : solenoidalH10Submodule Ω) (α : Fin (m + 2) → ℝ),
        (∀ j : Fin (m + 2), |α j| ≤ αBar) →
        IsNGMRESStep A b ν f.toLinearMap uHist
          (solenoidalOseenPicardMap hb hd1 hd3 hν f (uHist 0)) α uNext →
        dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uNext) ≤
            ngmresGainTheta A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 hν f (uHist 0)) uHist) α *
              dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap (uHist 0)) +
            C * ∑ i : Fin (m + 1),
              dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap (uHist i)) ^ 2 ∧
          dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap uNext) ≤
            ngmresGainGamma A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f.toLinearMap)
                  (solenoidalOseenPicardMap hb hd1 hd3 hν f (uHist 0)) uHist) α * κ *
              dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap (uHist 0)) +
            C * ∑ i : Fin (m + 1),
              dualFormNorm A (nsNonlinearResidual A b ν f.toLinearMap (uHist i)) ^ 2 :=
  thm_ngmres_generalDepth_of_picardMap (isInnerProductForm_galerkinGradForm hb _) hν
    (sobolevConvectiveConst_pos hb hd1 hd3).le (dualFormNorm_nonneg _ _) hκ hαBar
    (abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      (isDualFormBounded_iff.mp (isDualFormBounded_of_strongDual_solenoidal hb f)))
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (abs_sobolevConvectiveForm_le hb hd1 hd3)
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f) m

/-- Joint intended-domain non-vacuity on the unit ball $\Omega = B(0, 1) \subset \mathbb{R}^d$
($d = 2$ or $3$): there exist a nontrivial divergence-free velocity $u_0 \in V$, a nontrivial
forcing $f \in V'$ satisfying $0 < \kappa < 1$, and an exact infinite-dimensional NGMRES step of
any depth $m \ge 0$ with bounded coefficients $|\alpha_j| \le \bar{\alpha}$. -/
theorem exists_nonvacuous_sobolev_ngmres_unitBall {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (m : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
    let hd1 : 1 ≤ d := le_trans (by omega) hd2
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let b := galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)
    let M := sobolevConvectiveConst hb hd1 hd3
    ∃ (f : StrongDual ℝ (solenoidalH10Submodule Ω))
      (uHist : Fin (m + 1) → solenoidalH10Submodule Ω)
      (uNext : solenoidalH10Submodule Ω)
      (α : Fin (m + 2) → ℝ) (αBar : ℝ),
      f ≠ 0 ∧ uHist 0 ≠ 0 ∧
      0 < oseenKappa M 1 (dualFormNorm A f.toLinearMap) ∧
      oseenKappa M 1 (dualFormNorm A f.toLinearMap) < 1 ∧
      (∀ j : Fin (m + 2), |α j| ≤ αBar) ∧
      IsNGMRESStep A b 1 f.toLinearMap uHist
        (solenoidalOseenPicardMap hb hd1 hd3 zero_lt_one f (uHist 0)) α uNext :=
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
  let hd1 : 1 ≤ d := le_trans (by omega) hd2
  (exists_ne_zero_mem_solenoidalH10Submodule (Ω := Ω) hd2
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).elim fun u₀_val hu₀ ↦
      exists_nonvacuous_ngmres_of_hilbert (A := solenoidalGradBilinL Ω)
        (b := solenoidalTemamTrilinL hb hd1 hd3)
        solenoidalGradBilinL_apply (solenoidalTemamTrilinL_apply hb hd1 hd3)
        (isInnerProductForm_galerkinGradForm hb _) (exists_coercive_solenoidalGradBilinL hb)
        (sobolevConvectiveConst_pos hb hd1 hd3)
        (fun f u ↦ solenoidalOseenPicardMap hb hd1 hd3 zero_lt_one f u)
        (fun f u ↦ solenoidalOseenPicardMap_spec hb hd1 hd3 zero_lt_one f u)
        (u₀ := ⟨u₀_val, hu₀.2⟩) (fun h ↦ hu₀.1 (congrArg Subtype.val h)) m

end SobolevInstantiation

end Papers.arxiv_2604_12922
