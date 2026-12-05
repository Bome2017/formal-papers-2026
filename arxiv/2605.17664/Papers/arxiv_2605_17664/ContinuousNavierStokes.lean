module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint
public import Papers.arxiv_2605_17664.DepthOne
public import Papers.arxiv_2605_17664.GeneralDepth

/-!
# Continuous Solenoidal Navier–Stokes Theory for Blended Anderson Acceleration (`AAg`)

Dual-norm maximum attainment (`\eqref{eq:def-V'norm}`), infinite-dimensional Hilbert-space `AAg`
trajectory existence, continuous solenoidal `H¹₀(Ω; ℝᵈ)` specializations of the depth-one,
general-depth, effective-depth, and startup-regime convergence bounds, steady-state fixed-point
uniqueness, and adaptive depth stepping, all proved under standard Lean axioms (genuine 2D and 3D
unit-ball non-vacuity witnesses reside in `UnitBallWitnesses.lean`).

## Main declarations

- **Dual-norm attainment (`\eqref{eq:def-V'norm}`)**:
  `dualFormNorm_eq_isGreatest_finiteDimensional`, `dualFormNorm_eq_isGreatest_hilbert`,
  `nsNonlinearResidualCLM_toLinearMap`, `dualFormNorm_nsNonlinearResidualCLM_eq_isGreatest`,
  `nontrivial_solenoidalH10Submodule`, `dualFormNorm_nsNonlinearResidual_eq_isGreatest_solenoidal`.
- **Hilbert-space `AAg` trajectory existence**: `exists_isAAgConsDualTrajectory_hilbert_ext`,
  `exists_isAAgConsDualTrajectory_hilbert`.
- **Continuous solenoidal Navier–Stokes theory**: `exists_solenoidalTemamBound`,
  `solenoidal_nsNonlinearResidual_eq_convective`, `exists_isAAgConsDualTrajectory_solenoidalOseen`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le_solenoidalOseen`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth_solenoidalOseen`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_solenoidalOseen`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le_solenoidalOseen`,
  `existsUnique_solenoidalSteadyNS_fixedPoint`, `adaptiveDepthStep_solenoidalOseen`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Sections 2 & 3):
  - Eq. `\eqref{bbounds}`, `\eqref{bbounds2}` on `V`: `exists_solenoidalTemamBound`.
  - Eq. `\eqref{gdefn}` on `V`: `solenoidal_nsNonlinearResidual_eq_convective`.
  - Eq. `\eqref{eq:def-V'norm}` (`\max_{0 ≠ χ ∈ V}`):
    `dualFormNorm_eq_isGreatest_finiteDimensional`, `dualFormNorm_eq_isGreatest_hilbert`,
    `dualFormNorm_nsNonlinearResidual_eq_isGreatest_solenoidal`.
  - Steady NS uniqueness (`\eqref{NSw}`): `existsUnique_solenoidalSteadyNS_fixedPoint`.
  - Continuous Theorem 3.1, Theorem 3.3, Remark 3.2, and adaptive depth step (Section 4.4):
    `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le_solenoidalOseen`,
    `IsAAgConsDualTrajectory.`
    `dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth_solenoidalOseen`,
    `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_solenoidalOseen`,
    `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le_solenoidalOseen`,
    `adaptiveDepthStep_solenoidalOseen`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open Bornology TauCeti TauCeti.PDE TopologicalSpace

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Dual-norm supremum attainment (`\eqref{eq:def-V'norm}`) -/

section DualNormAttainment

private theorem dualFormNorm_eq_isGreatest_of_repr {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {f : V →ₗ[ℝ] ℝ}
    (hbdd : ∀ χ : V, |f χ| ≤ dualFormNorm A f * formNorm A χ) (w : V) (hw : A w = f) :
    IsGreatest {r : ℝ | ∃ χ : V, χ ≠ 0 ∧ f χ / formNorm A χ = r} (dualFormNorm A f) := by
  refine ⟨?_, ?_⟩
  · have hnorm : dualFormNorm A f = formNorm A w := by
      rw [← hw, dualFormNorm_apply_left hA w]
    by_cases hw0 : w = 0
    · obtain ⟨χ, hχ⟩ := exists_ne (0 : V)
      refine ⟨χ, hχ, ?_⟩
      have hf0 : f = 0 := by rw [← hw, hw0, map_zero]
      rw [hf0, LinearMap.zero_apply, zero_div, dualFormNorm_zero]
    · refine ⟨w, hw0, ?_⟩
      have hpos : 0 < formNorm A w := (formNorm_pos_iff hA).mpr hw0
      have hfw : f w = formNorm A w ^ 2 := by rw [← hw, ← formNorm_sq hA w]
      rw [hfw, sq, mul_div_cancel_right₀ _ hpos.ne', hnorm]
  · rintro _ ⟨χ, hχ, rfl⟩
    have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
    exact (div_le_iff₀ hpos).mpr ((le_abs_self (f χ)).trans (hbdd χ))

/-- On a nontrivial finite-dimensional space `Vh`, `dualFormNorm A f` is attained as the maximum
of `f χ / formNorm A χ` over nonzero test vectors `χ ≠ 0`. -/
theorem dualFormNorm_eq_isGreatest_finiteDimensional {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    [FiniteDimensional ℝ Vh] [Nontrivial Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (f : Vh →ₗ[ℝ] ℝ) :
    IsGreatest {r : ℝ | ∃ χ : Vh, χ ≠ 0 ∧ f χ / formNorm A χ = r} (dualFormNorm A f) := by
  let e := LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)
  exact dualFormNorm_eq_isGreatest_of_repr hA
    (abs_apply_le_dualFormNorm_mul_of_finiteDimensional hA f) (e.symm f) (e.apply_symm_apply f)

private theorem abs_strongDual_le_dualFormNorm_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {c : ℝ}
    (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v) (φ : StrongDual ℝ H) (v : H) :
    |φ.toLinearMap v| ≤ dualFormNorm A φ.toLinearMap * formNorm A v := by
  have hbdd : ∃ C : ℝ, ∀ χ : H, |φ.toLinearMap χ| ≤ C * formNorm A χ := by
    refine ⟨‖φ‖ * c⁻¹, fun χ ↦ ?_⟩
    have hnorm : ‖χ‖ ≤ c⁻¹ * formNorm A χ := (le_inv_mul_iff₀ hc).mpr (hlo χ)
    calc |φ.toLinearMap χ| = ‖φ χ‖ := (Real.norm_eq_abs (φ χ)).symm
      _ ≤ ‖φ‖ * ‖χ‖ := φ.le_opNorm χ
      _ ≤ ‖φ‖ * (c⁻¹ * formNorm A χ) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg φ)
      _ = (‖φ‖ * c⁻¹) * formNorm A χ := (mul_assoc _ _ _).symm
  exact abs_apply_le_dualFormNorm_mul hA hbdd v

/-- On a nontrivial complete Hilbert space `H` carrying a norm-equivalent inner-product form `A`,
`dualFormNorm A φ.toLinearMap` is attained as the maximum of `φ χ / formNorm A χ` over nonzero
test vectors `χ ≠ 0`. -/
theorem dualFormNorm_eq_isGreatest_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (φ : StrongDual ℝ H) :
    IsGreatest {r : ℝ | ∃ χ : H, χ ≠ 0 ∧ φ χ / formNorm A χ = r}
      (dualFormNorm A φ.toLinearMap) :=
  dualFormNorm_eq_isGreatest_of_repr hA (abs_strongDual_le_dualFormNorm_mul hA hc hlo φ)
    (hilbertDualRep hA hc hlo hhi φ) (LinearMap.ext (hilbertDualRep_spec hA hc hlo hhi φ))

/-- Coercing `nsNonlinearResidualCLM` to a linear map recovers `nsNonlinearResidual`. -/
@[simp]
theorem nsNonlinearResidualCLM_toLinearMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F C : ℝ}
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ) (v : H) :
    (nsNonlinearResidualCLM hA ν hhi hbBound hf v).toLinearMap =
      nsNonlinearResidual A bStar ν f v :=
  LinearMap.ext fun χ ↦ nsNonlinearResidualCLM_apply hA ν hhi hbBound hf v χ

/-- Attainment of the dual norm of `nsNonlinearResidualCLM` as a maximum over nonzero test vectors
on any nontrivial Hilbert space `H` with `A`-equivalent norm. -/
theorem dualFormNorm_nsNonlinearResidualCLM_eq_isGreatest {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F c C : ℝ}
    (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ) (v : H) :
    IsGreatest
      {r : ℝ | ∃ χ : H, χ ≠ 0 ∧ nsNonlinearResidual A bStar ν f v χ / formNorm A χ = r}
      (dualFormNorm A (nsNonlinearResidualCLM hA ν hhi hbBound hf v).toLinearMap) := by
  simpa only [nsNonlinearResidualCLM_apply] using
    dualFormNorm_eq_isGreatest_hilbert hA hc hlo hhi (nsNonlinearResidualCLM hA ν hhi hbBound hf v)

/-- On any nonempty open domain `Ω ⊆ ℝ^d` with `2 ≤ d`, the divergence-free velocity space
`solenoidalH10Submodule Ω` is nontrivial. -/
theorem nontrivial_solenoidalH10Submodule {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 2 ≤ d) (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Nontrivial (solenoidalH10Submodule Ω) := by
  obtain ⟨u, hu0, humem⟩ := exists_ne_zero_mem_solenoidalH10Submodule (Ω := Ω) hd hΩ
  exact ⟨⟨⟨u, humem⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩

end DualNormAttainment

/-! ### Hilbert-space `AAg` trajectory existence -/

section HilbertAAgTrajectories

private def extendAAgSeqHilbert {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (g : E → StrongDual ℝ H) (q : E → E) (m N : ℕ) (u₀ : ℕ → E) : ℕ → E
  | k => if k ≤ N then u₀ k else
    let n := k - 1
    let prev : ℕ → E := fun i ↦ if i ≤ n then extendAAgSeqHilbert hA hc hlo hhi g q m N u₀ i else 0
    aagConsStep q prev m n
      (Classical.choose (exists_isAAgConsDualMinimizer_hilbert hA hc hlo hhi g q prev m n))
  termination_by k => k

/-- Extend any valid finite constrained `AAg(m)` trajectory prefix of length `N` on a complete
Hilbert space `H` (for `g : E → StrongDual ℝ H`) to an infinite `IsAAgConsDualTrajectory`. -/
theorem exists_isAAgConsDualTrajectory_hilbert_ext {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (g : E → StrongDual ℝ H) (q : E → E) (m N : ℕ) (u₀ : ℕ → E)
    (α₀ : ∀ k : ℕ, Fin (min k m + 1) → ℝ)
    (hinit : ∀ k < N,
      IsAAgConsDualMinimizer A (fun x ↦ (g x).toLinearMap) q u₀ m k (α₀ k) ∧
        u₀ (k + 1) = aagConsStep q u₀ m k (α₀ k)) :
    ∃ (u : ℕ → E) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      (∀ k ≤ N, u k = u₀ k) ∧ (∀ k < N, α k = α₀ k) ∧
        IsAAgConsDualTrajectory A (fun x ↦ (g x).toLinearMap) q m u α := by
  let u := extendAAgSeqHilbert hA hc hlo hhi g q m N u₀
  have hu_le (k : ℕ) (hk : k ≤ N) : u k = u₀ k := by
    dsimp [u]; rw [extendAAgSeqHilbert]; simp [hk]
  let α : ∀ k : ℕ, Fin (min k m + 1) → ℝ := fun k ↦ if k < N then α₀ k else
    Classical.choose (exists_isAAgConsDualMinimizer_hilbert hA hc hlo hhi g q
      (fun i ↦ if i ≤ k then u i else 0) m k)
  refine ⟨u, α, hu_le, fun k hk ↦ by simp [α, hk], (isAAgConsDualTrajectory_iff).mpr fun k ↦ ?_⟩
  by_cases hk : k < N
  · obtain ⟨hmin0, hstep0⟩ := hinit k hk
    have hcomb (α' : Fin (min k m + 1) → ℝ) :
        aagConstrainedResidualComb (fun x ↦ (g x).toLinearMap) q u m k α' =
          aagConstrainedResidualComb (fun x ↦ (g x).toLinearMap) q u₀ m k α' := by
      simp only [aagConstrainedResidualComb_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_le _ (by omega)]
    have hstep : aagConsStep q u m k (α₀ k) = aagConsStep q u₀ m k (α₀ k) := by
      simp only [aagConsStep_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_le _ (by omega)]
    have hm0 := (isAAgConsDualMinimizer_iff).mp hmin0
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by simpa [α, hk] using hm0.1, fun α' hα' ↦ ?_⟩, ?_⟩
    · simpa only [α, hk, ↓reduceIte, hcomb] using hm0.2 α' hα'
    · rw [hu_le (k + 1) (by omega), hstep0, ← hstep]; simp [α, hk]
  · have hcomb (α' : Fin (min k m + 1) → ℝ) :
        aagConstrainedResidualComb (fun x ↦ (g x).toLinearMap) q
            (fun i ↦ if i ≤ k then u i else 0) m k α' =
          aagConstrainedResidualComb (fun x ↦ (g x).toLinearMap) q u m k α' := by
      simp only [aagConstrainedResidualComb_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.sub_le k j.1]
    have hstep : aagConsStep q (fun i ↦ if i ≤ k then u i else 0) m k (α k) =
        aagConsStep q u m k (α k) := by
      simp only [aagConsStep_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.sub_le k j.1]
    have hmin := (isAAgConsDualMinimizer_iff).mp (Classical.choose_spec
      (exists_isAAgConsDualMinimizer_hilbert hA hc hlo hhi g q
        (fun i ↦ if i ≤ k then u i else 0) m k))
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by simpa [α, hk] using hmin.1, fun α' hα' ↦ ?_⟩, ?_⟩
    · simpa only [α, hk, ↓reduceIte, hcomb] using hmin.2 α' hα'
    · rw [← hstep]; dsimp [u]; conv_lhs => rw [extendAAgSeqHilbert]
      have hk1 : ¬ k + 1 ≤ N := by omega
      simp [hk1, α, hk]

/-- Unconditional existence of an infinite constrained `AAg(m)` trajectory in `dualFormNorm A`
starting from any initial point `u₀` for a residual map `g : E → StrongDual ℝ H` on a complete
Hilbert space `H` with `A`-equivalent norm. -/
theorem exists_isAAgConsDualTrajectory_hilbert {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (g : E → StrongDual ℝ H) (q : E → E) (m : ℕ) (u₀ : E) :
    ∃ (u : ℕ → E) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      u 0 = u₀ ∧ IsAAgConsDualTrajectory A (fun x ↦ (g x).toLinearMap) q m u α := by
  obtain ⟨u, α, hu, _, htraj⟩ := exists_isAAgConsDualTrajectory_hilbert_ext hA hc hlo hhi g q m 0
    (fun _ ↦ u₀) (fun _ _ ↦ 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
  exact ⟨u, α, hu 0 le_rfl, htraj⟩

end HilbertAAgTrajectories

/-! ### Continuous solenoidal Navier–Stokes theory on `solenoidalH10Submodule Ω` -/

section ContinuousSolenoidalNavierStokes

/-- Uniform trilinear continuity constant `M > 0` for `galerkinTemamForm` on the continuous
divergence-free velocity space `solenoidalH10Submodule Ω` (`1 ≤ d ≤ 3`, `Ω` bounded). -/
theorem exists_solenoidalTemamBound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ M > 0, ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).elim fun _ hCp ↦
    (exists_temamCoupledConst hb hd1 hd3 hCp.1 hCp.2).elim fun M hM ↦
      ⟨M, hM.1, fun x y z ↦ by
        rw [galerkinTemamForm_apply hb hd1 hd3 (solenoidalH10Submodule Ω),
          formNorm_galerkinGradForm_eq (solenoidalH10Submodule Ω),
          formNorm_galerkinGradForm_eq (solenoidalH10Submodule Ω),
          formNorm_galerkinGradForm_eq (solenoidalH10Submodule Ω)]
        exact hM.2.2 x.1 y.1 z.1⟩

private theorem nsNonlinearResidual_eq_convective_abstract
    {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {v χ : Vh}
    {a0 b0 f0 : ℝ} (ha : A v χ = a0) (hb : bStar v v χ = b0) (hf : f χ = f0) :
    nsNonlinearResidual A bStar ν f v χ = ν * a0 + b0 - f0 := by
  rw [nsNonlinearResidual_apply, ha, hb, hf]

/-- On `solenoidalH10Submodule Ω`, the skew-symmetric Temam residual `nsNonlinearResidual` equals
the standard convective form `\nu (\nabla v, \nabla \chi) + c(v, v, \chi) - f(\chi)`. -/
theorem solenoidal_nsNonlinearResidual_eq_convective
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (ν : ℝ) (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (v χ : solenoidalH10Submodule Ω) :
    nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap v χ =
      ν * velocityGradForm Ω v.1 χ.1 + sobolevConvectiveForm hb hd1 hd3 v.1 v.1 χ.1 - f χ :=
  nsNonlinearResidual_eq_convective_abstract
    (galerkinGradForm_apply (solenoidalH10Submodule Ω) v χ)
    ((galerkinTemamForm_apply hb hd1 hd3 (solenoidalH10Submodule Ω) v v χ).trans
      (temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 v.2 v.1 χ.1))
    rfl

private theorem exists_solenoidal_norm_lo {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ c > 0, ∀ w : solenoidalH10Submodule Ω,
      c * ‖w‖ ≤ formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c hc ↦
    ⟨c, hc.1, fun w ↦ by
      rw [formNorm_galerkinGradForm_eq (solenoidalH10Submodule Ω), ← Submodule.norm_coe]
      exact hc.2 w.1⟩

private theorem solenoidal_formNorm_le_one_mul_norm {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (w : solenoidalH10Submodule Ω) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) w ≤ 1 * ‖w‖ := by
  rw [one_mul, formNorm_galerkinGradForm_eq (solenoidalH10Submodule Ω), ← Submodule.norm_coe]
  exact formNorm_velocityGradForm_le_norm w.1

private theorem abs_strongDual_le_dualFormNorm_mul_solenoidal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    |f.toLinearMap v| ≤
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v :=
  let _ : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
  let _ : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
  let _ : NormedAddCommGroup (solenoidalH10Submodule Ω) := inferInstance
  (exists_solenoidal_norm_lo hb).elim fun c hc ↦
    abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      ⟨‖f‖ * c⁻¹, fun χ ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm χ)).trans
        ((mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc.1).mpr (hc.2 χ))
          (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm)⟩ v

private theorem dualFormNorm_nsNonlinearResidual_eq_isGreatest_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F c C : ℝ}
    (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ) (v : H) :
    IsGreatest
      {r : ℝ | ∃ χ : H, χ ≠ 0 ∧ nsNonlinearResidual A bStar ν f v χ / formNorm A χ = r}
      (dualFormNorm A (nsNonlinearResidual A bStar ν f v)) := by
  simpa only [nsNonlinearResidualCLM_toLinearMap] using
    dualFormNorm_nsNonlinearResidualCLM_eq_isGreatest hA ν hc hlo hhi hbBound hf v

/-- Dual-norm attainment (maximum over nonzero test vectors) for the continuous steady
Navier–Stokes nonlinear residual on `solenoidalH10Submodule Ω` (`2 ≤ d ≤ 3`, `Ω` bounded and
nonempty). -/
theorem dualFormNorm_nsNonlinearResidual_eq_isGreatest_solenoidal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (ν : ℝ)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    let hd1 : 1 ≤ d := Nat.le_trans (by decide) hd2
    IsGreatest
      {r : ℝ | ∃ χ : solenoidalH10Submodule Ω, χ ≠ 0 ∧
        nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap v χ /
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) χ = r}
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap v)) :=
  have hd1 : 1 ≤ d := Nat.le_trans (by decide) hd2
  let _ : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
  let _ : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
  let _ : NormedAddCommGroup (solenoidalH10Submodule Ω) := inferInstance
  let _ : InnerProductSpace ℝ (solenoidalH10Submodule Ω) := inferInstance
  have := completeSpace_solenoidalH10Submodule (Ω := Ω)
  have := nontrivial_solenoidalH10Submodule (Ω := Ω) hd2 hΩ
  (exists_solenoidal_norm_lo hb).elim fun _ hc ↦
    (exists_solenoidalTemamBound hb hd1 hd3).elim fun _ hM ↦
      dualFormNorm_nsNonlinearResidual_eq_isGreatest_hilbert
        (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) ν hc.1 hc.2
        (solenoidal_formNorm_le_one_mul_norm (Ω := Ω)) hM.2
        (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f) v

private theorem exists_isAAgConsDualTrajectory_hilbert_ns {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F c C : ℝ}
    (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ)
    (q : H → H) (m : ℕ) (u₀ : H) :
    ∃ (u : ℕ → H) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      u 0 = u₀ ∧ IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f) q m u α := by
  simpa only [nsNonlinearResidualCLM_toLinearMap] using
    exists_isAAgConsDualTrajectory_hilbert hA hc hlo hhi
      (nsNonlinearResidualCLM hA ν hhi hbBound hf) q m u₀

/-- Unconditional existence of an infinite constrained `AAg(m)` trajectory in `dualFormNorm` on
the continuous solenoidal space `solenoidalH10Submodule Ω` for `solenoidalOseenPicardMap`. -/
theorem exists_isAAgConsDualTrajectory_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (m : ℕ)
    (u₀ : solenoidalH10Submodule Ω) :
    ∃ (u : ℕ → solenoidalH10Submodule Ω) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      u 0 = u₀ ∧
      IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
        (solenoidalOseenPicardMap hb hd1 hd3 hν f) m u α :=
  let _ : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
  let _ : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
  let _ : NormedAddCommGroup (solenoidalH10Submodule Ω) := inferInstance
  let _ : InnerProductSpace ℝ (solenoidalH10Submodule Ω) := inferInstance
  have := completeSpace_solenoidalH10Submodule (Ω := Ω)
  (exists_solenoidal_norm_lo hb).elim fun _ hc ↦
    (exists_solenoidalTemamBound hb hd1 hd3).elim fun _ hM ↦
      exists_isAAgConsDualTrajectory_hilbert_ns
        (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) ν hc.1 hc.2
        (solenoidal_formNorm_le_one_mul_norm (Ω := Ω)) hM.2
        (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f)
        (solenoidalOseenPicardMap hb hd1 hd3 hν f) m u₀

private theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le_abstract
    {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hκ : oseenKappa M ν F < 1)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    (hskew : ∀ w v : Vh, bStar w v v = 0) {q : Vh → Vh}
    (hq : ∀ v : Vh, IsOseenPicardStep A bStar ν f v (q v))
    (hqNorm : ∀ v : Vh, formNorm A (q v) ≤ ν⁻¹ * F)
    {u : ℕ → Vh} {α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f) q 1 u α)
    {k : ℕ} (hk : 1 < k) {αBar : ℝ} (hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
        aagTheta A (nsNonlinearResidual A bStar ν f) q u 1 k (α k) * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) ∧
      dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
        aagGamma A (nsNonlinearResidual A bStar ν f) q u 1 k (α k) *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) := by
  rw [isAAgConsDualTrajectory_iff] at hu
  obtain ⟨hmin, hstep⟩ := hu k
  rw [hstep]
  exact ⟨dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta hA hν hM hκ hbBound hf
      hk.le hmin hαBar (hq (u k)) (hq (u (k - 1))) (hskew (u k)) (hskew (u (k - 1)))
      (hqNorm (u k)) (hqNorm (u (k - 1))),
    dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma hA hν hM hκ hbBound hf
      hk.le hmin hαBar (hq (u k)) (hq (u (k - 1))) (hskew (u k)) (hskew (u (k - 1)))
      (hqNorm (u k)) (hqNorm (u (k - 1)))⟩

/-- Continuous depth-one (`m = 1`, `1 < k`) convergence estimates in terms of `aagTheta` and
`aagGamma` for constrained `AAg(1)` trajectories of `solenoidalOseenPicardMap` on
`solenoidalH10Submodule Ω`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    {f : StrongDual ℝ (solenoidalH10Submodule Ω)}
    (hκ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    {u : ℕ → solenoidalH10Submodule Ω} {α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
      (solenoidalOseenPicardMap hb hd1 hd3 hν f) 1 u α)
    {k : ℕ} (hk : 1 < k) {αBar : ℝ} (hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
          (u (k + 1))) ≤
        aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
            (solenoidalOseenPicardMap hb hd1 hd3 hν f) u 1 k (α k) *
          oseenKappa M ν
            (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) *
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap (u k)) +
          2 * M * αBar ^ 2 *
            oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
            (ν ^ 2 * (1 - oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)) ^ 2) *
            (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
                  f.toLinearMap (u k)) ^ 2 +
              dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
                  f.toLinearMap (u (k - 1))) ^ 2) ∧
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
          (u (k + 1))) ≤
        aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
            (solenoidalOseenPicardMap hb hd1 hd3 hν f) u 1 k (α k) *
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap (u k)) +
          2 * M * αBar ^ 2 *
            oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
            (ν ^ 2 * (1 - oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)) ^ 2) *
            (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
                  f.toLinearMap (u k)) ^ 2 +
              dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
                (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                  (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
                  f.toLinearMap (u (k - 1))) ^ 2) :=
  hu.dualFormNorm_nsNonlinearResidual_depth_one_le_abstract
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν hM hκ hbBound
    (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (fun v ↦ solenoidalOseenPicardMap_spec hb hd1 hd3 hν f v)
    (fun v ↦ formNorm_solenoidalOseenPicardMap_le hb hd1 hd3 hν f v) hk hαBar

/-- Master continuous effective-depth convergence estimate (valid for all `m k : ℕ` with effective
depth `min k m`) for constrained `AAg(m)` trajectories of `solenoidalOseenPicardMap` on
`solenoidalH10Submodule Ω`. -/
theorem
    IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    {f : StrongDual ℝ (solenoidalH10Submodule Ω)}
    (hκ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    {m : ℕ} {u : ℕ → solenoidalH10Submodule Ω} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
      (solenoidalOseenPicardMap hb hd1 hd3 hν f) m u α)
    {k : ℕ} {αBar : ℝ} (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
          (u (k + 1))) ≤
      min (aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
              (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
              (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k) *
            oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap))
          (aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
            (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k)) *
        dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
          (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap (u k)) +
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 *
        oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)) ^ 2) *
        ∑ i ∈ Finset.range (min k m + 1),
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
              (u (k - i))) ^ 2 :=
  hu.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν hM
    (dualFormNorm_nonneg _ _) hκ hbBound (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (fun v ↦ solenoidalOseenPicardMap_spec hb hd1 hd3 hν f v) hαBar

/-- Continuous general-depth (`m < k`) convergence estimate for constrained `AAg(m)` trajectories
of `solenoidalOseenPicardMap` on `solenoidalH10Submodule Ω`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    {f : StrongDual ℝ (solenoidalH10Submodule Ω)}
    (hκ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    {m : ℕ} {u : ℕ → solenoidalH10Submodule Ω} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
      (solenoidalOseenPicardMap hb hd1 hd3 hν f) m u α)
    {k : ℕ} (hmk : m < k) {αBar : ℝ}
    (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
          (u (k + 1))) ≤
      min (aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
              (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
              (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k) *
            oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap))
          (aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
            (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k)) *
        dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
          (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap (u k)) +
      4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 *
        oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)) ^ 2) *
        ∑ i ∈ Finset.range (m + 1),
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
              (u (k - i))) ^ 2 :=
  hu.dualFormNorm_nsNonlinearResidual_le_min
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν hM
    (dualFormNorm_nonneg _ _) hκ hbBound (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (fun v ↦ solenoidalOseenPicardMap_spec hb hd1 hd3 hν f v) hmk hαBar

/-- Continuous startup-regime (`k ≤ m`) convergence estimate with effective depth `k` for
constrained `AAg(m)` trajectories of `solenoidalOseenPicardMap`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    {f : StrongDual ℝ (solenoidalH10Submodule Ω)}
    (hκ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    {m : ℕ} {u : ℕ → solenoidalH10Submodule Ω} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
      (solenoidalOseenPicardMap hb hd1 hd3 hν f) m u α)
    {k : ℕ} (hkm : k ≤ m) {αBar : ℝ}
    (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
          (u (k + 1))) ≤
      min (aagTheta (galerkinGradForm (solenoidalH10Submodule Ω))
              (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
                (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
              (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k) *
            oseenKappa M ν
              (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap))
          (aagGamma (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap)
            (solenoidalOseenPicardMap hb hd1 hd3 hν f) u m k (α k)) *
        dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
          (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
            (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap (u k)) +
      4 * M * (k + 1 : ℝ) * (k : ℝ) ^ 3 * αBar ^ 2 *
        oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν
          (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)) ^ 2) *
        ∑ i ∈ Finset.range (k + 1),
          dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
            (nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
              (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap
              (u (k - i))) ^ 2 :=
  hu.dualFormNorm_nsNonlinearResidual_le_min_of_le
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν hM
    (dualFormNorm_nonneg _ _) hκ hbBound (abs_strongDual_le_dualFormNorm_mul_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _)
    (fun v ↦ solenoidalOseenPicardMap_spec hb hd1 hd3 hν f v) hkm hαBar

private theorem existsUnique_steadyNS_fixedPoint_abstract
    {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {q : Vh → Vh}
    (hfix : ∀ u : Vh, q u = u ↔ IsWeakSteadyNSSolution A bStar ν f u)
    (huniq : ∃! u : Vh, IsWeakSteadyNSSolution A bStar ν f u) :
    ∃! u : Vh,
      nsNonlinearResidual A bStar ν f u = 0 ∧
        q u = u ∧
        IsWeakSteadyNSSolution A bStar ν f u :=
  huniq.elim fun u hu1 hu2 ↦
    ⟨u, ⟨nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution.mpr hu1,
      (hfix u).mpr hu1, hu1⟩, fun v ⟨_, _, hv⟩ ↦ hu2 v hv⟩

/-- Continuous steady Navier–Stokes fixed-point existence and uniqueness when `κ < 1`: there
exists a unique `u : solenoidalH10Submodule Ω` satisfying simultaneously `g(u) = 0`,
`solenoidalOseenPicardMap ... u = u`, and `IsWeakSteadyNSSolution`. -/
theorem existsUnique_solenoidalSteadyNS_fixedPoint
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hκ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1) :
    ∃! u : solenoidalH10Submodule Ω,
      nsNonlinearResidual (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u = 0 ∧
        solenoidalOseenPicardMap hb hd1 hd3 hν f u = u ∧
        IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u :=
  existsUnique_steadyNS_fixedPoint_abstract
    (solenoidalOseenPicardMap_fixed_iff_isWeakSteadyNSSolution hb hd1 hd3 hν f)
    (existsUnique_solenoidalSteadyNS_of_kappa_lt_one hb hd1 hd3 hν hM hbBound f hκ)

/-- Adaptive depth update bounds and threshold branch rules specialized to
`solenoidalOseenPicardMap` on `solenoidalH10Submodule Ω`. -/
theorem adaptiveDepthStep_solenoidalOseen
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (u : ℕ → solenoidalH10Submodule Ω) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (tol : ℝ) :
    let A := galerkinGradForm (solenoidalH10Submodule Ω)
    let g := nsNonlinearResidual A (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν
      f.toLinearMap
    let q := solenoidalOseenPicardMap hb hd1 hd3 hν f
    let mNext := adaptiveDepthStep A g q u m k α tol
    m ≤ mNext ∧ mNext ≤ m + 1 ∧
      (|aagGamma A g q u m k α - dualFormNorm A (g (u (k + 1))) / dualFormNorm A (g (u k))| <
          tol → mNext = m + 1) ∧
      (tol ≤
          |aagGamma A g q u m k α - dualFormNorm A (g (u (k + 1))) / dualFormNorm A (g (u k))| →
        mNext = m) := by
  dsimp only
  refine ⟨le_adaptiveDepthStep _ _ _ _ _ _ _ _, adaptiveDepthStep_le_succ _ _ _ _ _ _ _ _,
    fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · rw [adaptiveDepthStep_def]; exact adaptiveDepthNext_of_lt m hlt
  · rw [adaptiveDepthStep_def]; exact adaptiveDepthNext_of_le m hle

end ContinuousSolenoidalNavierStokes

end Papers.arxiv_2605_17664

end
