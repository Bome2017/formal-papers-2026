module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjib Dey, Andreas Fring,
   "Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative
   Hamiltonians", arXiv:2603.15395 (v1), https://arxiv.org/abs/2603.15395, DOI:
   https://doi.org/10.3390/universe12070200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15395.BiHamiltonian
public import Papers.arxiv_2603_15395.CentreSpectrum
public import Papers.arxiv_2603_15395.NormalizabilityAndFlow

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Figure 5 Caption Erratum, Critical Regime Summary, and Joint Non-Vacuity Witnesses

Under standard Lean axioms, this module formalizes:
1. The Figure 5 caption erratum and sharp repair (`PUBohmian.tex:425-448`, Fig. 5): reducing $\nu$
   by $0.1$ from the Figure 1 baseline keeps the system inside the globally bounded oscillatory
   regime (`erratum_fig5_caption_reduced_nu_bounded`), whereas increasing $\nu$ by $0.1$ enters
   the unstable spiral regime (`erratum_fig5_caption_increased_nu_unstable`).
2. The critical-regime summary (`PUBohmian.tex:450-471`, Fig. 3 and Table 1) on the locus
   $\Omega = g^2 / (4\nu^2)$ (`critical_regime_summary`).
3. Secular runaway trajectories for the degenerate Pais--Uhlenbeck bi-Hamiltonian pair
   $(H_g, J_g)$ and $(H_2, J_2)$ (`PUBohmian.tex:545-666`, Fig. 6,
   `biham_degenerate_secular_runaway_exists`).
4. Unconditional non-degenerate joint-hypothesis witnesses for the Figure 6 bi-Hamiltonian
   configuration (`biham_fig6_joint_witness`) and for the Section 2.3 first-order reduction
   guidance equivalence (`htdt_firstOrderReduction_witness`).

## Source correspondence

`PUBohmian.tex`, Sections 2.3, 3.1.3, 3.1.4, and 4 (Figs. 3, 5, 6,
and Table 1).
-/

public section

namespace Papers.arxiv_2603_15395

open Real PaperLib
open scoped InnerProductSpace

section Fig5Erratum

/-- **Figure 5 caption erratum (`PUBohmian.tex:425-448`, Fig. 5):**
Literal reduction of $\nu$ by $0.1$ relative to Figure 1 ($\nu_0 = 0.200703$, $\Omega = -0.105$,
$g = -0.0305556$) places $(\nu_{\mathrm{lit}}, \Omega, g)$ strictly inside the purely oscillatory
regime, so every classical/Gaussian-centre trajectory remains globally bounded on `ℝ` rather than
spiraling outward. -/
theorem erratum_fig5_caption_reduced_nu_bounded :
    let ν_lit : ℝ := 200703 / 1000000 - 1 / 10
    let Ω : ℝ := -105 / 1000
    let g : ℝ := -305556 / 10000000
    (0 < centreCharDiscriminant ν_lit Ω g ∧ 0 < ν_lit ^ 2 - Ω ∧ 0 < g ^ 2 - 4 * ν_lit ^ 2 * Ω) ∧
      ∀ qc pc : ℝ → EuclideanSpace ℝ (Fin 2),
        IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν_lit Ω g) qc pc →
          ∃ M : ℝ, ∀ t : ℝ, ‖qc t‖ ≤ M ∧ ‖pc t‖ ≤ M := by
  intro ν_lit Ω g
  have hΔ : 0 < centreCharDiscriminant ν_lit Ω g := by
    rw [centreCharDiscriminant_apply]; dsimp only [ν_lit, Ω, g]; norm_num
  have htr : 0 < ν_lit ^ 2 - Ω := by dsimp only [ν_lit, Ω]; norm_num
  have hdet : 0 < g ^ 2 - 4 * ν_lit ^ 2 * Ω := by dsimp only [ν_lit, Ω, g]; norm_num
  exact ⟨⟨hΔ, htr, hdet⟩, fun qc pc hsol ↦ oscillatory_centre_sol_bounded hΔ htr hdet hsol⟩

/-- **Sharp repair of the Figure 5 caption (`PUBohmian.tex:425-448`, Fig. 5):**
When $\nu$ is **increased** by $0.1$ relative to Figure 1 ($\nu_{\mathrm{rep}} = 0.300703$,
$\Omega = -0.105$, $g = -0.0305556$), the characteristic discriminant becomes strictly negative and
an exponentially growing unstable spiral trajectory exists. -/
theorem erratum_fig5_caption_increased_nu_unstable :
    let ν_rep : ℝ := 200703 / 1000000 + 1 / 10
    let Ω : ℝ := -105 / 1000
    let g : ℝ := -305556 / 10000000
    centreCharDiscriminant ν_rep Ω g < 0 ∧
      ∃ (α β : ℝ) (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)),
        0 < α ∧ 0 < β ∧
        IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν_rep Ω g) qc pc ∧
        (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c * Real.exp (α * t) ≤ ‖qc t‖) ∧
        Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop := by
  intro ν_rep Ω g
  have hΔ : centreCharDiscriminant ν_rep Ω g < 0 := by
    rw [centreCharDiscriminant_apply]; dsimp only [ν_rep, Ω, g]; norm_num
  exact ⟨hΔ, unstable_spiral_exists hΔ⟩

end Fig5Erratum

section CriticalRegimeSummary

/-- **Critical regime summary (`PUBohmian.tex:450-471`, Fig. 3 and Table 1):**
Along the critical parabola $\Omega = g^2 / (4\nu^2)$ with $\nu \neq 0$, the curvature matrix $C$
is singular, no positive-definite Gaussian spread matrix $A$ can cancel $C - A G A$, and an
unbounded linearly growing centre trajectory exists. -/
theorem critical_regime_summary {ν g : ℝ} (hν : ν ≠ 0) :
    let Ω : ℝ := g ^ 2 / (4 * ν ^ 2)
    (ghostCurvatureMatrix ν Ω g).det = 0 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef →
        ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A ≠ 0) ∧
      ∃ qc pc : ℝ → EuclideanSpace ℝ (Fin 2),
        IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ∧
        Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop := by
  intro Ω
  have hdet : (ghostCurvatureMatrix ν Ω g).det = 0 := by
    rw [ghostCurvatureMatrix_det]
    dsimp only [Ω]
    field_simp [hν]
    ring
  refine ⟨hdet, ?_, critical_linear_runaway_exists hdet⟩
  intro A hA
  exact curvatureMismatch_ne_zero_of_det_nonneg_of_posDef (le_of_eq hdet.symm) hA

end CriticalRegimeSummary

section BiHamiltonianRunawayAndWitnesses

private lemma bihamGg_eq_ghostKineticMatrix : bihamGg = ghostKineticMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma two_smul_bihamCg_eq_ghostCurvatureMatrix (ν Ω : ℝ) :
    (2 : ℝ) • bihamCg ν Ω = ghostCurvatureMatrix ν Ω (-(ν ^ 2 + Ω)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma grad_bihamHg_mom (ν Ω : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) p =
      (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix p := by
  have hfn : (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) =
      fun p' ↦ (1 / 2 : ℝ) * ⟪p', Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • bihamGg) p'⟫_ℝ +
        ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (bihamCg ν Ω) q⟫_ℝ := by
    ext p'
    rw [bihamHg_eq_quad]
    simp only [map_smul, smul_apply, inner_smul_right]
    ring
  have hsym : ((2 : ℝ) • bihamGg).IsSymm := bihamGg_isSymm.smul 2
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • bihamGg)
  have hd : HasFDerivAt (fun p' ↦ (1 / 2 : ℝ) * ⟪p', T p'⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (T p)) p := by
    have hmul := ((hasFDerivAt_id (𝕜 := ℝ) p).inner (𝕜 := ℝ) T.hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    have hadj : T.adjoint = T := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      smul_eq_mul]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, real_inner_comm v (T p)]
    ring
  have hgrad : HasGradientAt (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) (T p) p := by
    rw [hfn]
    exact hasGradientAt_iff_hasFDerivAt.mpr (hd.add_const _)
  rw [hgrad.gradient]
  dsimp only [T]
  rw [bihamGg_eq_ghostKineticMatrix, map_smul]
  rfl

private lemma grad_bihamHg_pos (ν Ω : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun q' ↦ bihamHg ν Ω (bihamPhaseEquiv (q', p))) q =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω (-(ν ^ 2 + Ω))) q := by
  have hfn : (fun q' ↦ bihamHg ν Ω (bihamPhaseEquiv (q', p))) =
      fun q' ↦ (1 / 2 : ℝ) * ⟪q', Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • bihamCg ν Ω) q'⟫_ℝ +
        ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg p⟫_ℝ := by
    ext q'
    rw [bihamHg_eq_quad]
    simp only [map_smul, smul_apply, inner_smul_right]
    ring
  have hsym : ((2 : ℝ) • bihamCg ν Ω).IsSymm := (bihamCg_isSymm ν Ω).smul 2
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • bihamCg ν Ω)
  have hd : HasFDerivAt (fun q' ↦ (1 / 2 : ℝ) * ⟪q', T q'⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (T q)) q := by
    have hmul := ((hasFDerivAt_id (𝕜 := ℝ) q).inner (𝕜 := ℝ) T.hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    have hadj : T.adjoint = T := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      smul_eq_mul]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, real_inner_comm v (T q)]
    ring
  have hgrad : HasGradientAt (fun q' ↦ bihamHg ν Ω (bihamPhaseEquiv (q', p))) (T q) q := by
    rw [hfn]
    exact hasGradientAt_iff_hasFDerivAt.mpr (hd.add_const _)
  rw [hgrad.gradient]
  dsimp only [T]
  rw [two_smul_bihamCg_eq_ghostCurvatureMatrix]

/-- **Bi-Hamiltonian degenerate Pais--Uhlenbeck secular runaway (`PUBohmian.tex:545-666`,
Fig. 6):** for any parameters with $\nu^2 - \Omega > 0$ and $\nu^2 + \Omega \neq 0$, there exists
a common classical integral curve `z : ℝ → (Fin 4 → ℝ)` of both $(H_g, J_g)$ and $(H_2, J_2)$
whose configuration projection is unbounded above. -/
theorem biham_degenerate_secular_runaway_exists {ν Ω : ℝ}
    (hsum : ν ^ 2 + Ω ≠ 0) (hdiff : 0 < ν ^ 2 - Ω) :
    ∃ z : ℝ → (Fin 4 → ℝ),
      (∀ t, HasDerivAt z
        (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) (z t)) t) ∧
      (∀ t, HasDerivAt z
        (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) (z t)) t) ∧
      ¬ BddAbove (Set.range fun t ↦ ‖(bihamPhaseEquiv.symm (z t)).1‖) := by
  obtain ⟨qc, pc, hsol, hunbdd⟩ :=
    degenerate_secular_runaway_exists (ν := ν) (Ω := Ω) rfl hsum hdiff
  let s : ℝ := √2
  have hs : 0 < s := by positivity
  have hssq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ qc (s * t)
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 / s) • pc (s * t)
  have htraj : IsClassicalHamiltonianTraj
      (fun q' p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q', p'))) q p := by
    rw [isClassicalHamiltonianTraj_iff]
    intro t
    obtain ⟨hqc, hpc⟩ := (isGaussianCentreSol_iff.mp hsol) (s * t)
    have hst : HasDerivAt (fun τ : ℝ ↦ s * τ) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    refine ⟨?_, ?_⟩
    · have hcomp := hqc.scomp t hst
      refine hcomp.congr_deriv ?_
      rw [grad_bihamHg_mom]
      dsimp only [p]
      rw [map_smul, smul_smul]
      congr 1
      field_simp [hs.ne']
      linarith [hssq]
    · have hcomp := (hpc.scomp t hst).const_smul (1 / s)
      refine hcomp.congr_deriv ?_
      rw [grad_bihamHg_pos]
      dsimp only [q]
      rw [smul_neg, smul_neg, smul_smul]
      congr 1
      have h1 : (1 / s) * s = 1 := one_div_mul_cancel hs.ne'
      rw [h1, one_smul]
  let z : ℝ → (Fin 4 → ℝ) := fun t ↦ bihamPhaseEquiv (q t, p t)
  refine ⟨z, ?_, ?_, ?_⟩
  · exact (biham_isClassicalHamiltonianTraj_iff
      ((contDiff_bihamHg ν Ω).differentiable (by norm_num)) q p).mp htraj
  · exact (bihamHg_classical_traj_iff_bihamH2 hdiff.ne' q p).mp htraj
  · intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    apply hunbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨τ, rfl⟩
    have hqeq : qc τ = (bihamPhaseEquiv.symm (z (τ / s))).1 := by
      simp [z, q, mul_div_cancel₀ _ hs.ne']
    simpa [hqeq] using hM ⟨τ / s, rfl⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Section 4 (`PUBohmian.tex:545-666`,
Fig. 6):** at the Figure 6 model parameters $\nu = 0.200703$, $\Omega = -0.105$, together with
an explicit positive-definite symmetric spread matrix $A_0$, symmetric chirp matrix $B_0$, and
non-zero centre momentum $p_{c,0}$, all standing assumptions and inequivalence conclusions of
Section 4 hold simultaneously without unproved hypotheses. -/
theorem biham_fig6_joint_witness :
    let ν : ℝ := 200703 / 1000000
    let Ω : ℝ := -105 / 1000
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![25 / 72, 1 / 5], ![1 / 5, 1 / 2]]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 100], ![1 / 100, 0]]
    let qc₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-3), 2]
    let pc₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -3 / 4]
    let q₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      gaussianPhase (fun _ ↦ B₀) (fun _ ↦ qc₀) (fun _ ↦ pc₀) (fun _ ↦ 0)
    (ν ^ 2 - Ω ≠ 0 ∧ ν ^ 2 + Ω ≠ 0 ∧ 0 < ν ^ 2 - Ω) ∧
      (A₀.PosDef ∧ A₀.IsSymm ∧ A₀.det ≠ 0 ∧ B₀.IsSymm) ∧
      (Dynamics.IsPoissonOperatorField (fun _ ↦ bihamJg) ∧
        Dynamics.IsPoissonOperatorField (fun _ ↦ bihamJ2 ν Ω)) ∧
      (∀ z, Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) z =
        Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) z) ∧
      (gradient (fun x ↦ S x 0) q₀ ≠ 0 ∧
        bohmianVelocity bihamGg S q₀ 0 ≠ bohmianVelocity (bihamG2 ν Ω) S q₀ 0 ∧
        bohmianVelocity ((2 : ℝ) • bihamGg) S q₀ 0 ≠
          bohmianVelocity ((2 : ℝ) • bihamG2 ν Ω) S q₀ 0) ∧
      (∃ q₁ : EuclideanSpace ℝ (Fin 2),
        bihamQuantumPotential_literal bihamGg A₀ 1 qc₀ q₁ ≠
          bihamQuantumPotential_literal (bihamG2 ν Ω) A₀ 1 qc₀ q₁ ∧
        2 * bihamQuantumPotential_literal bihamGg A₀ 1 qc₀ q₁ ≠
          2 * bihamQuantumPotential_literal (bihamG2 ν Ω) A₀ 1 qc₀ q₁) ∧
      ∃ z : ℝ → (Fin 4 → ℝ),
        (∀ t, HasDerivAt z
          (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) (z t)) t) ∧
        (∀ t, HasDerivAt z
          (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) (z t)) t) ∧
        ¬ BddAbove (Set.range fun t ↦ ‖(bihamPhaseEquiv.symm (z t)).1‖) := by
  intro ν Ω A₀ B₀ qc₀ pc₀ q₀ S
  have hsub : ν ^ 2 - Ω ≠ 0 := by dsimp only [ν, Ω]; norm_num
  have hsum : ν ^ 2 + Ω ≠ 0 := by dsimp only [ν, Ω]; norm_num
  have hdiff : 0 < ν ^ 2 - Ω := by dsimp only [ν, Ω]; norm_num
  have hAsym : A₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hBsym : B₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₀]
  have hApos : A₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hAh : A₀.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hAsym.eq
    refine ⟨hAh, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ A₀.mulVec x =
        (25 / 72 : ℝ) * (x 0 + (72 / 125 : ℝ) * x 1) ^ 2 + (481 / 1250 : ℝ) * (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, A₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have ht1 : 0 ≤ (25 / 72 : ℝ) * (x 0 + (72 / 125 : ℝ) * x 1) ^ 2 := by positivity
    have ht2 : 0 ≤ (481 / 1250 : ℝ) * (x 1) ^ 2 := by positivity
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · rcases eq_or_lt_of_le ht2 with h2 | h2
      · exfalso
        have hx1 : x 1 = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp h2.symm).resolve_left (by norm_num))
        have hx01 : x 0 + (72 / 125 : ℝ) * x 1 = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp h1.symm).resolve_left (by norm_num))
        have hx0 : x 0 = 0 := by linarith
        apply hx
        ext i; fin_cases i <;> simp [hx0, hx1]
      · linarith
    · linarith
  have hAdet : A₀.det ≠ 0 := hApos.det_pos.ne'
  have hgrad_val : gradient (fun x ↦ S x 0) q₀ =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) B₀ (q₀ - qc₀) + pc₀ := by
    have hfn : (fun x ↦ S x 0) = fun x ↦
        -((1 / 2 : ℝ) * ⟪x - qc₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B₀ (x - qc₀)⟫_ℝ) +
          (⟪pc₀, x - qc₀⟫_ℝ + 0) := by
      ext x; simp [S, gaussianPhase_apply]
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) B₀
    have hq1 : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ⟪x - qc₀, T (x - qc₀)⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (T (q₀ - qc₀))) q₀ := by
      have hsub' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - qc₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q₀ :=
        (hasFDerivAt_id q₀).sub_const qc₀
      have hT : HasFDerivAt (fun x ↦ T (x - qc₀)) T q₀ := by
        simpa [Function.comp_def] using T.hasFDerivAt.comp q₀ hsub'
      have hmul := (hsub'.inner (𝕜 := ℝ) hT).const_mul (1 / 2 : ℝ)
      refine hmul.congr_fderiv ?_
      ext v
      have hadj : T.adjoint = T := by
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hBsym.eq]
      simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
        smul_eq_mul]
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj, real_inner_comm v (T (q₀ - qc₀))]
      ring
    have hq2 : HasFDerivAt (fun x ↦ ⟪pc₀, x - qc₀⟫_ℝ + (0 : ℝ))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) pc₀) q₀ := by
      have hsub' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - qc₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q₀ :=
        (hasFDerivAt_id q₀).sub_const qc₀
      have hin := ((hasFDerivAt_const (𝕜 := ℝ) pc₀ q₀).inner (𝕜 := ℝ) hsub').add_const (0 : ℝ)
      refine hin.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply]
    have htot : HasGradientAt (fun x ↦ S x 0) (-T (q₀ - qc₀) + pc₀) q₀ := by
      rw [hfn]
      refine hasGradientAt_iff_hasFDerivAt.mpr ((hq1.neg.fun_add hq2).congr_fderiv ?_)
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    exact htot.gradient
  have hgrad : gradient (fun x ↦ S x 0) q₀ ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hgrad_val] at hcomp
    simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_two, B₀, q₀, qc₀, pc₀] at hcomp
    norm_num at hcomp
  obtain ⟨q₁, hq₁⟩ := bihamQuantumPotential_ne_somewhere hsub hAsym hAdet 1 qc₀
  refine ⟨⟨hsub, hsum, hdiff⟩, ⟨hApos, hAsym, hAdet, hBsym⟩,
    ⟨isPoissonOperatorField_bihamJg, isPoissonOperatorField_bihamJ2 ν Ω⟩,
    biham_classical_equivalence hsub,
    ⟨hgrad, bohmianVelocity_biham_ne_of_grad_ne_zero hsub S q₀ 0 hgrad,
      bohmianVelocity_biham_canonical_ne_of_grad_ne_zero hsub S q₀ 0 hgrad⟩,
    ⟨q₁, hq₁, fun h2 ↦ hq₁ (mul_left_cancel₀ two_ne_zero h2)⟩,
    biham_degenerate_secular_runaway_exists hsum hdiff⟩

end BiHamiltonianRunawayAndWitnesses

section FirstOrderReductionWitness

/-- **Non-degenerate witness for Section 2.3 (`PUBohmian.tex:211-224`):**
For the harmonic coordinate path $q(t) = (\cos t)$ in $n = 1$, the first-order reduced trajectory
$Q(t) = (q(t), \dot q(t)) = (\cos t, -\sin t)$ is an exact Bohmian guidance trajectory on
$\mathbb{R}^{1+1}$ for the symmetric off-diagonal kinetic matrix $G_{\mathrm{red}} =
\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and phase $S(x_0, x_1, t) =
  \frac{1}{2}(x_1^2 - x_0^2)$. -/
theorem htdt_firstOrderReduction_witness :
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (Real.cos t)
    let Gred : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0
    let S : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ → ℝ :=
      fun x _ ↦ (1 / 2 : ℝ) * ((x 1) ^ 2 - (x 0) ^ 2)
    let Q : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) := fun t ↦
      (EuclideanSpace.equiv (Fin (1 + 1)) ℝ).symm
        (Fin.append (q t).ofLp (deriv q t).ofLp)
    Gred.IsSymm ∧ Gred.det ≠ 0 ∧ q 0 ≠ 0 ∧ deriv q (Real.pi / 2) ≠ 0 ∧
      IsBohmianTrajectory Gred S Q := by
  intro q Gred S Q
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hL : ∀ r : ℝ, L r = EuclideanSpace.single 0 r := by
    intro r
    ext i
    fin_cases i
    simp [L, ContinuousLinearMap.toSpanSingleton_apply]
  have hq_eq : q = fun t ↦ L (Real.cos t) := funext fun t ↦ (hL (Real.cos t)).symm
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (EuclideanSpace.single 0 (-Real.sin t)) t := by
    intro t
    rw [hq_eq]
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hdq_eq : deriv q = fun t ↦ L (-Real.sin t) := funext fun t ↦ by
    rw [(hq_deriv t).deriv, hL]
  have hdq_deriv : ∀ t : ℝ, HasDerivAt (deriv q) (EuclideanSpace.single 0 (-Real.cos t)) t := by
    intro t
    rw [hdq_eq]
    have hsin : HasDerivAt (fun τ ↦ -Real.sin τ) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t hsin
  have hq1 : Differentiable ℝ q := fun t ↦ (hq_deriv t).differentiableAt
  have hq2 : Differentiable ℝ (deriv q) := fun t ↦ (hdq_deriv t).differentiableAt
  have hGsym : Gred.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Gred]
  have hGdet : Gred.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [Gred]
  have hq0 : q 0 ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [q] at hcomp
  have hdq_pi2 : deriv q (Real.pi / 2) ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [(hq_deriv (Real.pi / 2)).deriv] at hcomp
    simp [Real.sin_pi_div_two] at hcomp
  have hgradS : ∀ (x : EuclideanSpace ℝ (Fin (1 + 1))) (t : ℝ),
      gradient (fun y ↦ S y t) x =
        (EuclideanSpace.equiv (Fin (1 + 1)) ℝ).symm ![-x 0, x 1] := by
    intro x t
    let p0 : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hfn : (fun y ↦ S y t) = fun y ↦ (1 / 2 : ℝ) * (p1 y * p1 y - p0 y * p0 y) := by
      ext y; simp [S, p0, p1]; ring
    have hd : HasFDerivAt (fun y ↦ S y t)
        ((1 / 2 : ℝ) • ((2 * p1 x) • p1 - (2 * p0 x) • p0)) x := by
      rw [hfn]
      have hd1 : HasFDerivAt (fun y ↦ p1 y * p1 y) ((2 * p1 x) • p1) x := by
        convert p1.hasFDerivAt.mul p1.hasFDerivAt using 1
        ext v; simp; ring
      have hd0 : HasFDerivAt (fun y ↦ p0 y * p0 y) ((2 * p0 x) • p0) x := by
        convert p0.hasFDerivAt.mul p0.hasFDerivAt using 1
        ext v; simp; ring
      exact (hd1.sub hd0).const_mul (1 / 2 : ℝ)
    have hga : HasGradientAt (fun y ↦ S y t)
        ((EuclideanSpace.equiv (Fin (1 + 1)) ℝ).symm ![-x 0, x 1]) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, smul_apply, sub_apply, smul_eq_mul, p0, p1]
      simp [Fin.sum_univ_succ]
      ring
    exact hga.gradient
  have hQ0 : ∀ t : ℝ, Q t 0 = Real.cos t := fun t ↦ by
    change Fin.append (q t).ofLp (deriv q t).ofLp (Fin.castAdd 1 0) = Real.cos t
    rw [Fin.append_left]
    simp [q]
  have hQ1 : ∀ t : ℝ, Q t 1 = -Real.sin t := fun t ↦ by
    change Fin.append (q t).ofLp (deriv q t).ofLp (Fin.natAdd 1 0) = -Real.sin t
    rw [Fin.append_right, (hq_deriv t).deriv]
    simp
  refine ⟨hGsym, hGdet, hq0, hdq_pi2, ?_⟩
  refine (isBohmianTrajectory_firstOrderReduction_iff (Gred := Gred) (S := S) hq1 hq2).mpr
    fun t i ↦ ?_
  fin_cases i
  · refine ⟨fun _ ↦ ⟨by omega, ?_⟩, fun hle ↦ by simp at hle⟩
    rw [(hq_deriv t).deriv, bohmianVelocity_apply, hgradS _ t, Matrix.toEuclideanCLM_apply_apply]
    simpa [Gred, Q] using (hQ1 t).symm
  · refine ⟨fun hi ↦ by simp at hi, fun _ ↦ ⟨by omega, ?_⟩⟩
    rw [(hdq_deriv t).deriv, bohmianVelocity_apply, hgradS _ t, Matrix.toEuclideanCLM_apply_apply]
    simpa [Gred, Q] using (hQ0 t).symm

end FirstOrderReductionWitness

end Papers.arxiv_2603_15395
