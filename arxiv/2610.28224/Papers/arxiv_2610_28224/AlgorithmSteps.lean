module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_28224.BeamApplication
public import Papers.arxiv_2610_28224.BeamSpace
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.GmtOrthonormal
public import Papers.arxiv_2610_28224.GmtProjectionError
public import Papers.arxiv_2610_28224.GmtSystems
public import Papers.arxiv_2610_28224.GmtTransform
public import Papers.arxiv_2610_28224.GmtTransformCore
public import Papers.arxiv_2610_28224.HardySpecializations
public import Papers.arxiv_2610_28224.ModelSpace
public import Papers.arxiv_2610_28224.NecessaryConditionsEquilibrium
public import Papers.arxiv_2610_28224.SplineReLU

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Iterative MOR Algorithm Operators and Step Invariants

Formalization of the single-step transition operators, domain-preservation invariants, and
fixed-point/approximation properties for the five numerical algorithms presented in
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`):

- Algorithm `alg:hybrid_equilibrium` (`§3.2`, `preliminaries.tex:292-316`):
  `hybridEquibStep`, `hybridEquibStep_mem_ball`, `hybridEquib_output_equib`.
- Algorithm `alg:irkaRKHS` (`§6`, `mor_methods.tex:13-30`):
  `irkaRKHSStep`, `irkaRKHSOutput`, `irkaRKHS_fixedPoint_equibCond`.
- Algorithm `alg:cdcRKHS` (`§6`, `mor_methods.tex:46-58`):
  `cdcRKHSWeakOutput`, `cdcRKHSProjectedOutput`, `cdcRKHS_unitary_error`,
  `cdcRKHS_projected_error_le`.
- Algorithm `alg:eim` (`§7.3`, `experiments.tex:718-737`):
  `kernelEIMStep`, `kernelEIMStep_interp`, `kernelEIMStep_argmax_le`,
  `kernelEIMModel_eq_starProjection`, `kernelEIMStep_error_antitone`.
- Algorithm `alg:pdeSolver` (`§7.4`, `experiments.tex:1159-1178`):
  `pdeSolverStep`, `pdeSolverOutput`, `pdeSolver_output_interp`, `pdeSolver_output_cea`.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section HybridEquilibriumAlgorithm

/-- Single update step of Algorithm `alg:hybrid_equilibrium` (`preliminaries.tex:301-309`):
accepts the Euclidean Newton update `z + Δz` whenever every coordinate remains inside
`𝔻 = Metric.ball 0 1`, and otherwise falls back to the hyperbolic geodesic step
`retract z Δz_H ∈ (Metric.ball 0 1)^r`. -/
def hybridEquibStep {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (Δz : Fin r → ℂ)
    (hyperRetract : (Fin r → ↥(Metric.ball (0 : ℂ) 1)) → Fin r → ↥(Metric.ball (0 : ℂ) 1)) :
    Fin r → ↥(Metric.ball (0 : ℂ) 1) := by
  classical
  exact if h : ∀ j : Fin r, (z j : ℂ) + Δz j ∈ Metric.ball (0 : ℂ) 1 then
    fun j ↦ ⟨(z j : ℂ) + Δz j, h j⟩
  else hyperRetract z

theorem hybridEquibStep_def {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (Δz : Fin r → ℂ)
    (hyperRetract : (Fin r → ↥(Metric.ball (0 : ℂ) 1)) → Fin r → ↥(Metric.ball (0 : ℂ) 1)) :
    hybridEquibStep z Δz hyperRetract = by
      classical
      exact if h : ∀ j : Fin r, (z j : ℂ) + Δz j ∈ Metric.ball (0 : ℂ) 1 then
        fun j ↦ ⟨(z j : ℂ) + Δz j, h j⟩
      else hyperRetract z := rfl

/-- Domain-preservation invariant of Algorithm `alg:hybrid_equilibrium`
(`preliminaries.tex:284-289`): every iterate coordinate remains strictly inside the open unit
disk `𝔻`. -/
theorem hybridEquibStep_mem_ball {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (Δz : Fin r → ℂ)
    (hyperRetract : (Fin r → ↥(Metric.ball (0 : ℂ) 1)) → Fin r → ↥(Metric.ball (0 : ℂ) 1))
    (j : Fin r) :
    (hybridEquibStep z Δz hyperRetract j : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
  (hybridEquibStep z Δz hyperRetract j).2

/-- At any locally optimal distinct-pole reduced model produced by Algorithm
`alg:hybrid_equilibrium` in `H_2(𝔻)`, the equilibrium function `diskEquibFun` vanishes
(`thm:equib`). -/
theorem hybridEquib_output_equib {n r : ℕ} (γ : Fin n → ℂ)
    (lam : Fin n → ↥(Metric.ball (0 : ℂ) 1))
    {lamtilde : Fin r → ↥(Metric.ball (0 : ℂ) 1)} (hlam : Function.Injective lamtilde)
    {γtilde : Fin r → ℂ}
    (hmin : IsLocalMinOn (morError (∑ k : Fin n, γ k • szegoKer (lam k)))
      (genModelSpace DiskHardy (Metric.ball 0 1) r)
      (∑ j : Fin r, γtilde j • szegoKer (lamtilde j)))
    (j : Fin r) :
    diskEquibFun γ lam lamtilde j = 0 :=
  diskHardy_equib_eq_zero γ lam hlam hmin j

end HybridEquilibriumAlgorithm

section IrkaRkhsAlgorithm

/-- Newton step `λ̃^{(m+1)} = λ̃^{(m)} - J⁻¹ D(λ̃^{(m)})` for Algorithm `alg:irkaRKHS`
(`mor_methods.tex:21-22`). -/
def irkaRKHSStep {r : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (G : H) (J : Matrix (Fin r) (Fin r) ℂ)
    (lam : Fin r → ↥Ω) : Fin r → ℂ :=
  fun i ↦ (lam i : ℂ) - (J⁻¹ *ᵥ equibFun H Ω G lam) i

/-- Final projected ROM `G_r = P_{V_r^{λ̃}}[G]` returned by Algorithm `alg:irkaRKHS`
(`mor_methods.tex:26`). -/
def irkaRKHSOutput {r : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (G : H) (lam : Fin r → ↥Ω) : H :=
  ((equibSubspace H Ω lam : Submodule ℂ H).starProjection G : H)

/-- Fixed-point optimality of Algorithm `alg:irkaRKHS` (`mor_methods.tex:34`): whenever `J` is
invertible and `irkaRKHSStep H Ω G J lam = fun i ↦ (lam i).1` (`J⁻¹ D(λ̃) = 0`), we obtain
`D(λ̃) = 0` and hence Hermite interpolation and orthogonality (`thm:equibCond`). -/
theorem irkaRKHS_fixedPoint_equibCond {m r : ℕ} {Ω : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    (hΩ : IsOpen Ω) (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G : H) {lam : Fin r → ↥Ω} (hmult : ∀ i : Fin r, multCount lam i ≤ m)
    {J : Matrix (Fin r) (Fin r) ℂ} (hJ : IsUnit J.det)
    (hfix : irkaRKHSStep H Ω G J lam = fun i ↦ (lam i : ℂ)) :
    let Gr := irkaRKHSOutput H Ω G lam
    (∀ i : Fin r, equibFun H Ω G lam i = 0) ∧
    (∀ i : Fin r, ∀ d ≤ multCount lam i,
      iteratedWirtingerDeriv H Ω G d (lam i).1 = iteratedWirtingerDeriv H Ω Gr d (lam i).1) ∧
    (∀ H₁ ∈ (equibSubspace H Ω lam : Submodule ℂ H),
      ∀ H₂ ∈ Submodule.span ℂ
        {v : H | ∃ (i : Fin r) (d : ℕ),
          d < multCount lam i ∧ v = conjWirtingerSlice H Ω (d + 1) (lam i).1},
      ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) := by
  have hinv : J⁻¹ *ᵥ equibFun H Ω G lam = 0 := by
    ext i
    have hi := congrFun hfix i
    dsimp only [irkaRKHSStep] at hi
    exact sub_eq_self.mp hi
  have heq_vec : equibFun H Ω G lam = 0 := by
    calc equibFun H Ω G lam
        = (1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ equibFun H Ω G lam := (Matrix.one_mulVec _).symm
      _ = (J * J⁻¹) *ᵥ equibFun H Ω G lam := by rw [Matrix.mul_nonsing_inv J hJ]
      _ = J *ᵥ (J⁻¹ *ᵥ equibFun H Ω G lam) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hinv, Matrix.mulVec_zero]
  have heq : ∀ i : Fin r, equibFun H Ω G lam i = 0 := fun i ↦ congrFun heq_vec i
  exact ⟨heq, equibCond hΩ hm G hmult heq⟩

end IrkaRkhsAlgorithm

section CdcRkhsAlgorithm

/-- Weak ROM returned by Algorithm `alg:cdcRKHS` (`mor_methods.tex:52-55`). -/
def cdcRKHSWeakOutput {Ω Ωhat : Set ℂ} {H Hhat : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat] [RKHS ℂ Hhat ↥Ωhat ℂ]
    {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat)
    (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈ (gmtSubspace Hhat Ωhat
      (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)) : H :=
  weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hGhat_r

/-- Economical projected ROM `P_{V_r^{λ̃}}[G]` associated with Algorithm `alg:cdcRKHS`
(`mor_methods.tex:93`). -/
def cdcRKHSProjectedOutput (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ}
    (lamtilde : Fin r → ↥Ω) (fb : ↥Ω) (G : H) : H :=
  let Vr := (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H)
  let _ : CompleteSpace Vr :=
    (gmtSubspace H Ω (extendTuple lamtilde fb) r).isClosed.completeSpace_coe
  (Vr.starProjection G : H)

/-- Unitary error preservation of `cdcRKHSWeakOutput` (`mor_methods.tex:62-66`). -/
theorem cdcRKHS_unitary_error {Ω Ωhat : Set ℂ} {H Hhat : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat] [RKHS ℂ Hhat ↥Ωhat ℂ]
    {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {G : H} (hG_n : G ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H))
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let hli_n := linearIndependent_extendTuple_of_concat hli_nr
    let hliHat_n := linearIndependent_extendTuple_of_concat hliHat_nr
    let Ghat : Hhat :=
      (gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
        hli_n hliHat_n ⟨G, hG_n⟩ : Hhat)
    let hGhat_r_nr := gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat
      hGhat_r
    morError G (cdcRKHSWeakOutput lam lamtilde lamHat lamtildeHat fb fbHat
        hli_nr hliHat_nr hGhat_r_nr) = morError Ghat Ghat_r :=
  weakRom_morError_eq hli_nr hliHat_nr hG_n (Or.inr hGhat_r)

/-- Economical projected ROM error bound for Algorithm `alg:cdcRKHS` (`mor_methods.tex:93`,
`thm:ProjErrEco`). -/
theorem cdcRKHS_projected_error_le {Ω Ωhat : Set ℂ} {H Hhat : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat] [RKHS ℂ Hhat ↥Ωhat ℂ]
    {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥)
    (G : H) {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let hG_nr := gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat hGhat_r
    let Gweak := cdcRKHSWeakOutput lam lamtilde lamHat lamtildeHat fb fbHat
      hli_nr hliHat_nr hG_nr
    morError G (cdcRKHSProjectedOutput H Ω lamtilde fb G) ≤ morError G Gweak +
      gmtBridgeDiscrepancy lam lamtilde lamHat lamtildeHat fb fbHat
        hli_nr hliHat_nr hdisj hdisjHat * ‖Gweak‖ :=
  projErrEco_le hli_nr hliHat_nr hdisj hdisjHat G hGhat_r

end CdcRkhsAlgorithm

section EimAndPdeAlgorithms

/-- Single greedy augmentation step in Algorithm `alg:eim` (`experiments.tex:729-733`):
appends a new knot `nextKnot` to `lam : Fin j → Icc Δ T` and recomputes the exact
kernel-interpolating spline `kernelEIMModel G (Fin.snoc lam nextKnot)`. -/
def kernelEIMStep {Δ T : ℝ} [Fact (Δ < T)] {j : ℕ} (G : Icc Δ T → ℝ)
    (lam : Fin j → Icc Δ T) (nextKnot : Icc Δ T) : TaylorSobolev.TaylorSobolevSpace 1 Δ T :=
  kernelEIMModel G (Fin.snoc lam nextKnot)

/-- Exact residual-vanishing guarantee after one step of Algorithm `alg:eim`: if the augmented
knots `Fin.snoc lam nextKnot` are pairwise distinct, the new approximant interpolates `G` at every
selected knot `i : Fin (j + 1)`. -/
theorem kernelEIMStep_interp {Δ T : ℝ} [Fact (Δ < T)] {j : ℕ} (G : Icc Δ T → ℝ)
    (lam : Fin j → Icc Δ T) (nextKnot : Icc Δ T) (hlam : Function.Injective lam)
    (hnew : ∀ i : Fin j, lam i ≠ nextKnot) :
    ∀ i : Fin (j + 1),
      kernelEIMStep G lam nextKnot ((Fin.snoc lam nextKnot : Fin (j + 1) → Icc Δ T) i) =
        G ((Fin.snoc lam nextKnot : Fin (j + 1) → Icc Δ T) i) := by
  have hinj : Function.Injective (Fin.snoc lam nextKnot : Fin (j + 1) → Icc Δ T) := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast k => exact absurd hab.symm (by simpa using hnew k)
    | cast k =>
      cases b using Fin.lastCases with
      | last => exact absurd hab (by simpa using hnew k)
      | cast l => exact congrArg Fin.castSucc (hlam (by simpa using hab))
  exact (kernelEIMModel_interp G hinj).1

/-- Greedy argmax selection optimality condition in Algorithm `alg:eim` (`experiments.tex:730`):
if `nextKnot` maximizes `|G t - G_j t|` over `t ∈ [Δ, T]`, its residual dominates every point. -/
theorem kernelEIMStep_argmax_le {Δ T : ℝ} (G Gj : Icc Δ T → ℝ) (nextKnot : Icc Δ T)
    (hmax : IsMaxOn (fun t ↦ |G t - Gj t|) Set.univ nextKnot) (t : Icc Δ T) :
    |G t - Gj t| ≤ |G nextKnot - Gj nextKnot| :=
  hmax (Set.mem_univ t)

/-- For any target function `G : TaylorSobolevSpace 1 Δ T` and pairwise distinct knots `lam`,
the kernel-EIM interpolant `kernelEIMModel (fun t ↦ G t) lam` coincides with the orthogonal
projection of `G` onto `span {ξ_{λ_0}, ..., ξ_{λ_{m-1}}}`. -/
theorem kernelEIMModel_eq_starProjection {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ}
    (G : TaylorSobolev.TaylorSobolevSpace 1 Δ T) {lam : Fin m → Icc Δ T}
    (hlam : Function.Injective lam) :
    let V : Submodule ℝ (TaylorSobolev.TaylorSobolevSpace 1 Δ T) :=
      Submodule.span ℝ (Set.range fun i : Fin m ↦
        RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i))
    let _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    kernelEIMModel (fun t ↦ G t) lam =
      (V.starProjection G : TaylorSobolev.TaylorSobolevSpace 1 Δ T) := by
  intro V _ _
  have hu_mem : kernelEIMModel (fun t ↦ G t) lam ∈ V := by
    refine Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu_mem fun w hw ↦ ?_).symm
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨d, rfl⟩ := hw
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right, inner_sub_left, RKHS.inner_scalarKer_right, RKHS.inner_scalarKer_right]
  simp only [starRingEnd_apply, star_trivial, (kernelEIMModel_interp (fun t ↦ G t) hlam).2 i,
    mul_zero]

/-- Monotonicity of the RKHS approximation error in Algorithm `alg:eim`: appending a new knot
never increases the `TaylorSobolevSpace 1 Δ T` approximation error `‖G - G_j‖`. -/
theorem kernelEIMStep_error_antitone {Δ T : ℝ} [Fact (Δ < T)] {j : ℕ}
    (G : TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam : Fin j → Icc Δ T) (nextKnot : Icc Δ T)
    (hlam : Function.Injective lam) (hnew : ∀ i : Fin j, lam i ≠ nextKnot) :
    ‖G - kernelEIMStep (fun t ↦ G t) lam nextKnot‖ ≤ ‖G - kernelEIMModel (fun t ↦ G t) lam‖ := by
  let knots : Fin (j + 1) → Icc Δ T := Fin.snoc lam nextKnot
  have hinj : Function.Injective knots := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast k => exact absurd hab.symm (by simpa [knots] using hnew k)
    | cast k =>
      cases b using Fin.lastCases with
      | last => exact absurd hab (by simpa [knots] using hnew k)
      | cast l => exact congrArg Fin.castSucc (hlam (by simpa [knots] using hab))
  let Vnext : Submodule ℝ (TaylorSobolev.TaylorSobolevSpace 1 Δ T) :=
    Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (knots i))
  let _ : FiniteDimensional ℝ Vnext := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let _ : CompleteSpace Vnext := FiniteDimensional.completeSpace ℝ Vnext
  have hproj := kernelEIMModel_eq_starProjection G hinj
  dsimp only at hproj
  have hstep : kernelEIMStep (fun t ↦ G t) lam nextKnot = Vnext.starProjection G := hproj
  have hmem : kernelEIMModel (fun t ↦ G t) lam ∈ Vnext := by
    refine Submodule.sum_mem Vnext fun i _ ↦ Submodule.smul_mem Vnext _ ?_
    exact Submodule.subset_span ⟨i.castSucc, by simp [knots]⟩
  have horth : ⟪G - kernelEIMStep (fun t ↦ G t) lam nextKnot,
      kernelEIMStep (fun t ↦ G t) lam nextKnot - kernelEIMModel (fun t ↦ G t) lam⟫_ℝ = 0 := by
    rw [hstep]
    exact Vnext.starProjection_inner_eq_zero G _
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ G) hmem)
  have horth' : ⟪kernelEIMStep (fun t ↦ G t) lam nextKnot - kernelEIMModel (fun t ↦ G t) lam,
      G - kernelEIMStep (fun t ↦ G t) lam nextKnot⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans horth
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,
    show G - kernelEIMModel (fun t ↦ G t) lam =
        (G - kernelEIMStep (fun t ↦ G t) lam nextKnot) +
          (kernelEIMStep (fun t ↦ G t) lam nextKnot - kernelEIMModel (fun t ↦ G t) lam) by abel,
    inner_add_left, inner_add_right, inner_add_right, horth, horth']
  nlinarith [real_inner_self_nonneg
    (x := kernelEIMStep (fun t ↦ G t) lam nextKnot - kernelEIMModel (fun t ↦ G t) lam)]

/-- Damped Newton step `λ̃^{(m+1)} = λ̃^{(m)} - β J⁻¹ D(λ̃^{(m)})` for Algorithm `alg:pdeSolver`
(`experiments.tex:1168-1169`). -/
def pdeSolverStep {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1)
    (J : Matrix (Fin r) (Fin r) ℝ) (beta : ℝ) : Fin r → ℝ :=
  fun i ↦ (lam i : ℝ) - beta * (J⁻¹ *ᵥ beamEquibFun G lam) i

/-- Final boundary-augmented Galerkin projection output `P_{V_{r+1}^{(λ̃, 1)}}[G]` of Algorithm
`alg:pdeSolver` (`experiments.tex:1173`). -/
def pdeSolverOutput {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) : beamSubmodule :=
  (beamAugmentedSubspace lam).starProjection G

/-- Boundary-interpolation property of `pdeSolverOutput` (`alg:pdeSolver`,
`experiments.tex:1173`). -/
theorem pdeSolver_output_interp {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) :
    pdeSolverOutput G lam ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      G ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
  (beamAugmented_interp lam G).1

/-- Céa best-approximation optimality of `pdeSolverOutput` over the augmented Galerkin subspace
`V_{r+1}^{(λ̃, 1)}` (`alg:pdeSolver`, `experiments.tex:1084-1094, 1173`). -/
theorem pdeSolver_output_cea {r : ℕ} (G : beamSubmodule) (lam : Fin r → Ioo (0 : ℝ) 1) :
    (∀ H ∈ beamAugmentedSubspace lam, ‖G - pdeSolverOutput G lam‖ ≤ ‖G - H‖) ∧
      ‖G - pdeSolverOutput G lam‖ =
        ⨅ H : beamAugmentedSubspace lam, ‖G - (H : beamSubmodule)‖ := by
  refine ⟨fun H hH ↦ ?_, (beamAugmentedSubspace lam).starProjection_minimal G⟩
  have horth : ⟪G - pdeSolverOutput G lam, pdeSolverOutput G lam - H⟫_ℝ = 0 :=
    (beamAugmentedSubspace lam).starProjection_inner_eq_zero G _
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ G) hH)
  have horth' : ⟪pdeSolverOutput G lam - H, G - pdeSolverOutput G lam⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans horth
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,
    show G - H = (G - pdeSolverOutput G lam) + (pdeSolverOutput G lam - H) by abel,
    inner_add_left, inner_add_right, inner_add_right, horth, horth']
  nlinarith [real_inner_self_nonneg (x := pdeSolverOutput G lam - H)]

end EimAndPdeAlgorithms

end Papers.arxiv_2610_28224
