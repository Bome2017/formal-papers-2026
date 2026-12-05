module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26046.CHNSModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Semi-Discrete Step Identities (`\eqref{cpf1}`--`\eqref{cpf6}`)

Formalizes discrete phase mass conservation and the step-level energy identities
`\eqref{cpf1}`, `\eqref{cpf2}`, `\eqref{cpf2a}`, `\eqref{cpf20}`, `\eqref{cpf3}`, and
`\eqref{cpf6}` from `arXiv:2608.26046` (`CHNS_final.tex`,
Section `\label{uncon_stab}`) on any bounded Gauss--Green domain $\Omega \subseteq \mathbb{R}^d$,
under standard Lean axioms.

## Main declarations

- **Discrete phase mass conservation**: `discrete_phase_mass_conservation_classical`.
- **Classical step identities (`\eqref{cpf1}`--`\eqref{cpf6}`)**:
  `classical_step_identity_cpf1`, `classical_step_identity_cpf2`,
  `classical_step_identity_cpf2a`, `classical_step_identity_cpf20`,
  `classical_step_identity_cpf3`, `classical_step_identity_cpf6`.

## Source correspondence

- `CHNS_final.tex` (Section `\label{uncon_stab}`):
  - Discrete mass conservation from `\eqref{CHNS1}` and `\eqref{CHNS5}`:
    `discrete_phase_mass_conservation_classical`.
  - Step identities `\eqref{cpf1}`--`\eqref{cpf6}`: `classical_step_identity_cpf1` through
    `classical_step_identity_cpf6`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace Laplacian MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace

section ClassicalStepIdentities

variable {d : ℕ}

private lemma integrableOn_of_contOn_cl_sub
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U) :
    IntegrableOn g Ω volume :=
  (hg.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure |>.mono_set subset_closure

private lemma contOn_grad_of_cd2
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (∇ f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hd : ContinuousOn (fderiv ℝ f) U := h1.continuousOn
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hd

private lemma contOn_grad_of_cd1
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  have hd : ContinuousOn (fderiv ℝ f) U :=
    (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hd

private lemma contOn_div_of_cd1
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (fderivDivergence F) U := by
  rw [fderivDivergence_def]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hFj : ContDiffOn ℝ 1 (fun y ↦ F y j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hd : ContinuousOn (fderiv ℝ (fun y ↦ F y j)) U :=
    (hFj.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  exact hd.clm_apply continuousOn_const

private lemma contOn_lap_of_cd2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (Δ f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)) U := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hi : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) U :=
      h1.clm_apply contDiffOn_const
    have hdi : ContinuousOn
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i))) U :=
      (hi.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
        (fderivWithin_of_isOpen hU hx).symm
    exact hdi.clm_apply continuousOn_const
  exact hsum.congr fun x hx ↦ by
    dsimp only
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      (((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)

private lemma contOn_conv_of_cd1
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {w v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffOn ℝ 1 w U) (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (TauCeti.PDE.directionalConvection w v) U := by
  have hdv : ContinuousOn (fderiv ℝ v) U :=
    (hv.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have heq : TauCeti.PDE.directionalConvection w v = fun x ↦ fderiv ℝ v x (w x) :=
    funext fun x ↦ TauCeti.PDE.directionalConvection_apply w v x
  rw [heq]
  exact hdv.clm_apply hw.continuousOn

private lemma contDiffOn_interpOpSeq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {m : WithTop ℕ∞}
    (θ ν ε : ℝ) {a : ℕ → EuclideanSpace ℝ (Fin d) → F} {n N : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < N)
    (ha : ∀ k ≤ N, ContDiffOn ℝ m (a k) U) :
    ContDiffOn ℝ m (interpOpSeq θ ν ε a n) U := by
  rw [interpOpSeq_def, interpOp_def]
  exact (((contDiffOn_const.smul (ha (n + 1) (by omega))).add
    (contDiffOn_const.smul (ha n (by omega)))).add
    (contDiffOn_const.smul (ha (n - 1) (by omega))))

private lemma contDiffOn_extrapOpSeq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {m : WithTop ℕ∞}
    (θ : ℝ) {a : ℕ → EuclideanSpace ℝ (Fin d) → F} {n N : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < N)
    (ha : ∀ k ≤ N, ContDiffOn ℝ m (a k) U) :
    ContDiffOn ℝ m (extrapOpSeq θ a n) U := by
  rw [extrapOpSeq_def, extrapOp_def]
  exact (contDiffOn_const.smul (ha n (by omega))).sub
    (contDiffOn_const.smul (ha (n - 1) (by omega)))

private lemma contDiffOn_bdfDiffSeq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {m : WithTop ℕ∞}
    (θ : ℝ) {a : ℕ → EuclideanSpace ℝ (Fin d) → F} {n N : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < N)
    (ha : ∀ k ≤ N, ContDiffOn ℝ m (a k) U) :
    ContDiffOn ℝ m (bdfDiffSeq θ a n) U := by
  rw [bdfDiffSeq_def, bdfDiff_def]
  exact ((contDiffOn_const.smul (ha (n + 1) (by omega))).sub
    (contDiffOn_const.smul (ha n (by omega)))).add
    (contDiffOn_const.smul (ha (n - 1) (by omega)))

private lemma fderivDivergence_const_smul_fun (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (c • F) x = c * fderivDivergence F x :=
  fderivDivergence_fun_const_smul c hF

private lemma divFree_and_bdy_of_scheme
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N) :
    (∀ k ≤ N, ∀ x ∈ Ω, fderivDivergence (u k) x = 0) ∧
    (∀ k ≤ N, ∀ y ∈ frontier Ω, u k y = 0) ∧
    (∀ k ≤ N, ∀ y ∈ frontier Ω, ⟪∇ (φ k) y, D.outwardNormal y⟫_ℝ = 0) ∧
    (∀ k < N, ∀ y ∈ frontier Ω, ⟪∇ (μ k) y, D.outwardNormal y⟫_ℝ = 0) := by
  rw [IsChnsSchemeClassical_def] at hs
  rcases hs with
    ⟨_, _, _, _, _, _, _, _, _, _, hu_div0, hu_bdy0, hφ_bdy0, hμ_bdy0, hsteps⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk x hx
    by_cases hk1 : k ≤ 1
    · exact hu_div0 k hk1 x hx
    · have hstep := hsteps (k - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [IsChnsSchemeStepClassical_def] at hstep
      have hst := hstep.2.2.2.2.1 x hx
      rwa [show k - 1 + 1 = k by omega] at hst
  · intro k hk y hy
    by_cases hk1 : k ≤ 1
    · exact hu_bdy0 k hk1 y hy
    · have hstep := hsteps (k - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [IsChnsSchemeStepClassical_def] at hstep
      have hst := hstep.2.2.2.2.2.1 y hy
      rwa [show k - 1 + 1 = k by omega] at hst
  · intro k hk y hy
    by_cases hk1 : k ≤ 1
    · exact hφ_bdy0 k hk1 y hy
    · have hstep := hsteps (k - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [IsChnsSchemeStepClassical_def] at hstep
      have hst := hstep.2.2.2.2.2.2.1 y hy
      rwa [show k - 1 + 1 = k by omega] at hst
  · intro k hk y hy
    by_cases hk0 : k = 0
    · subst hk0; exact hμ_bdy0 y hy
    · have hstep := hsteps k (Finset.mem_Ico.mpr ⟨by omega, hk⟩)
      rw [IsChnsSchemeStepClassical_def] at hstep
      exact hstep.2.2.2.2.2.2.2 y hy

private lemma fderivDivergence_extrapOpSeq_u_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    fderivDivergence (extrapOpSeq θ u n) x = 0 := by
  have hdiv := (divFree_and_bdy_of_scheme hs).1
  rw [IsChnsSchemeClassical_def] at hs
  rcases hs with ⟨_, _, hU, hcl, _, _, _, _, _, hu, _, _, _, _, _⟩
  have hd : ∀ k ≤ N, DifferentiableAt ℝ (u k) x := fun k hk ↦
    ((hu k hk).contDiffAt (hU.mem_nhds (hcl (subset_closure hx)))).differentiableAt
      (by norm_num)
  rw [extrapOpSeq_def, extrapOp_def]
  change fderivDivergence (fun y ↦ ((θ + 1) • u n) y - (θ • u (n - 1)) y) x = 0
  rw [fderivDivergence_fun_sub ((hd n (by omega)).const_smul _)
      ((hd (n - 1) (by omega)).const_smul _),
    fderivDivergence_const_smul_fun (θ + 1) (hd n (by omega)),
    fderivDivergence_const_smul_fun θ (hd (n - 1) (by omega)),
    hdiv n (by omega) x hx, hdiv (n - 1) (by omega) x hx]
  ring

private lemma fderivDivergence_interpOpSeq_u_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    fderivDivergence (interpOpSeq θ ν ε u n) x = 0 := by
  have hdiv := (divFree_and_bdy_of_scheme hs).1
  rw [IsChnsSchemeClassical_def] at hs
  rcases hs with ⟨_, _, hU, hcl, _, _, _, _, _, hu, _, _, _, _, _⟩
  have hd : ∀ k ≤ N, DifferentiableAt ℝ (u k) x := fun k hk ↦
    ((hu k hk).contDiffAt (hU.mem_nhds (hcl (subset_closure hx)))).differentiableAt
      (by norm_num)
  rw [interpOpSeq_def, interpOp_def]
  change fderivDivergence
    (fun y ↦ (((θ * ((ν + ε) / ν)) • u (n + 1)) y +
      ((1 - θ * ((ν + 2 * ε) / ν)) • u n) y) +
      ((θ * (ε / ν)) • u (n - 1)) y) x = 0
  rw [fderivDivergence_fun_add
      (((hd (n + 1) (by omega)).const_smul _).fun_add ((hd n (by omega)).const_smul _))
      ((hd (n - 1) (by omega)).const_smul _),
    fderivDivergence_fun_add ((hd (n + 1) (by omega)).const_smul _)
      ((hd n (by omega)).const_smul _),
    fderivDivergence_const_smul_fun (θ * ((ν + ε) / ν)) (hd (n + 1) (by omega)),
    fderivDivergence_const_smul_fun (1 - θ * ((ν + 2 * ε) / ν)) (hd n (by omega)),
    fderivDivergence_const_smul_fun (θ * (ε / ν)) (hd (n - 1) (by omega)),
    hdiv (n + 1) (by omega) x hx, hdiv n (by omega) x hx, hdiv (n - 1) (by omega) x hx]
  ring

private lemma interpOpSeq_u_bdy_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier Ω) :
    interpOpSeq θ ν ε u n y = 0 := by
  have hbdy := (divFree_and_bdy_of_scheme hs).2.1
  rw [interpOpSeq_def, interpOp_def]
  simp [hbdy (n + 1) (by omega) y hy, hbdy n (by omega) y hy, hbdy (n - 1) (by omega) y hy]

private lemma inner_gradient_interpOpSeq_phi_bdy_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier Ω) :
    ⟪∇ (interpOpSeq θ ν ε φ n) y, D.outwardNormal y⟫_ℝ = 0 := by
  have hbdy := (divFree_and_bdy_of_scheme hs).2.2.1
  rw [IsChnsSchemeClassical_def] at hs
  rcases hs with ⟨_, _, hU, hcl, _, hφ, _, _, _, _, _, _, _, _, _⟩
  have hd_of : ∀ k ≤ N, DifferentiableAt ℝ (φ k) y := fun k hk ↦
    ((hφ k hk).contDiffAt (hU.mem_nhds (hcl (frontier_subset_closure hy)))).differentiableAt
      (by norm_num)
  rw [interpOpSeq_def, interpOp_def]
  change ⟪∇ (fun z ↦ ((θ * ((ν + ε) / ν)) * φ (n + 1) z +
    (1 - θ * ((ν + 2 * ε) / ν)) * φ n z) + (θ * (ε / ν)) * φ (n - 1) z) y,
    D.outwardNormal y⟫_ℝ = 0
  rw [gradient_fun_add (((hd_of (n + 1) (by omega)).const_mul _).fun_add
      ((hd_of n (by omega)).const_mul _)) ((hd_of (n - 1) (by omega)).const_mul _),
    gradient_fun_add ((hd_of (n + 1) (by omega)).const_mul _)
      ((hd_of n (by omega)).const_mul _),
    gradient_fun_const_mul (θ * ((ν + ε) / ν)) (φ (n + 1)) y,
    gradient_fun_const_mul (1 - θ * ((ν + 2 * ε) / ν)) (φ n) y,
    gradient_fun_const_mul (θ * (ε / ν)) (φ (n - 1)) y]
  simp only [inner_add_left, inner_smul_left, conj_trivial,
    hbdy (n + 1) (by omega) y hy, hbdy n (by omega) y hy, hbdy (n - 1) (by omega) y hy]
  ring

private lemma inner_gradient_extrapOpSeq_mu_bdy_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier Ω) :
    ⟪∇ (extrapOpSeq θ μ n) y, D.outwardNormal y⟫_ℝ = 0 := by
  have hbdy := (divFree_and_bdy_of_scheme hs).2.2.2
  rw [IsChnsSchemeClassical_def] at hs
  rcases hs with ⟨_, _, hU, hcl, _, _, _, hμ, _, _, _, _, _, _, _⟩
  have hd_of : ∀ k ≤ N, DifferentiableAt ℝ (μ k) y := fun k hk ↦
    ((hμ k hk).contDiffAt (hU.mem_nhds (hcl (frontier_subset_closure hy)))).differentiableAt
      (by norm_num)
  rw [extrapOpSeq_def, extrapOp_def]
  change ⟪∇ (fun z ↦ (θ + 1) * μ n z - θ * μ (n - 1) z) y, D.outwardNormal y⟫_ℝ = 0
  rw [gradient_fun_sub ((hd_of n (by omega)).const_mul _)
      ((hd_of (n - 1) (by omega)).const_mul _),
    gradient_fun_const_mul (θ + 1) (μ n) y,
    gradient_fun_const_mul θ (μ (n - 1)) y]
  simp only [inner_sub_left, inner_smul_left, conj_trivial,
    hbdy n (by omega) y hy, hbdy (n - 1) (by omega) y hy]
  ring

private lemma integrableOn_gNormSq_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    (θ ν ε : ℝ) (hν : ν ≠ 0) {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) :
    IntegrableOn (fun x ↦ LinearMultistep.gNormSq (matG2 θ ν ε) ![u x, v x]) Ω volume := by
  have heq : (fun x ↦ LinearMultistep.gNormSq (matG2 θ ν ε) ![u x, v x]) =
      fun x ↦ (2 * θ + 1) / 4 * ‖u x‖ ^ 2 + (-2 * θ + 1) / 4 * ‖v x‖ ^ 2 +
        (θ + 1) * (2 * θ - 1) / 4 * ‖u x - v x‖ ^ 2 +
        θ / 2 * (ε / ν) * ‖u x - v x‖ ^ 2 := by
    ext x; exact lm_G_form_eq θ hν ε (u x) (v x)
  rw [heq]
  have hcd := (hu.sub hv).norm.pow 2
  exact integrableOn_of_contOn_cl_sub hΩ_bdd hcl
    ((((continuousOn_const.mul (hu.norm.pow 2)).add
      (continuousOn_const.mul (hv.norm.pow 2))).add
      (continuousOn_const.mul hcd)).add (continuousOn_const.mul hcd))

private lemma integral_sub_add_const_mul
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} (c₁ c₂ : ℝ)
    (hf : IntegrableOn f Ω volume) (hg : IntegrableOn g Ω volume)
    (hh : IntegrableOn h Ω volume) :
    (∫ x in Ω, ((f x - g x) + c₁ * (c₂ * h x))) =
      (∫ x in Ω, f x) - (∫ x in Ω, g x) + c₁ * (c₂ * ∫ x in Ω, h x) := by
  rw [integral_add (f := fun x ↦ f x - g x) (g := fun x ↦ c₁ * (c₂ * h x))
      (hf.sub hg) ((hh.const_mul c₂).const_mul c₁),
    integral_sub hf hg,
    integral_const_mul (μ := volume.restrict Ω) c₁ (fun x ↦ c₂ * h x),
    integral_const_mul (μ := volume.restrict Ω) c₂ h]

private lemma integral_inner_bdfDiffSeq_interpOpSeq_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    (θ ν ε : ℝ) (hν : ν ≠ 0) {w : ℕ → EuclideanSpace ℝ (Fin d) → E} {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n < N) (hw : ∀ k ≤ N, ContinuousOn (w k) U) :
    (∫ x in Ω, ⟪bdfDiffSeq θ (fun k ↦ w k x) n, interpOpSeq θ ν ε (fun k ↦ w k x) n⟫_ℝ) =
      (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![w (n + 1) x, w n x]) -
      (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![w n x, w (n - 1) x]) +
      (1 / 4 : ℝ) * (coeffF θ ν ε *
        ∫ x in Ω, ‖w (n + 1) x - (2 : ℝ) • w n x + w (n - 1) x‖ ^ 2) := by
  have hg1_int := integrableOn_gNormSq_pair hΩ_bdd hcl θ ν ε hν
    (hw (n + 1) (by omega)) (hw n (by omega))
  have hg0_int := integrableOn_gNormSq_pair hΩ_bdd hcl θ ν ε hν
    (hw n (by omega)) (hw (n - 1) (by omega))
  have hd2_int : IntegrableOn
      (fun x ↦ ‖w (n + 1) x - (2 : ℝ) • w n x + w (n - 1) x‖ ^ 2) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      ((((hw (n + 1) (by omega)).sub (continuousOn_const.smul (hw n (by omega)))).add
        (hw (n - 1) (by omega))).norm.pow 2)
  rw [setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦
    inner_bdfDiffSeq_interpOpSeq_eq θ hν ε (fun k ↦ w k x) n]
  exact integral_sub_add_const_mul (1 / 4 : ℝ) (coeffF θ ν ε) hg1_int hg0_int hd2_int

/-- **Classical discrete phase mass conservation**: for every step $n \in \{1, \dots, N-1\}$ of
Algorithm `\label{Algo-CHNS}` with $\Delta t \ne 0$, the discrete $\theta$-BDF increment of total
phase mass vanishes: $\int_\Omega \mathrm{bdfDiff}_\theta(\phi)_n\,dx = 0$. -/
theorem discrete_phase_mass_conservation_classical
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    ∫ x in Ω, bdfDiffSeq θ φ n x = 0 := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  have hdiv_bdy : ∀ y ∈ frontier Ω, interpOpSeq θ ν ε u n y = 0 :=
    fun y hy ↦ interpOpSeq_u_bdy_eq_zero hs hn1 hnN hy
  have hμ_bdy : ∀ y ∈ frontier Ω, ⟪∇ (extrapOpSeq θ μ n) y, D.outwardNormal y⟫_ℝ = 0 :=
    fun y hy ↦ inner_gradient_extrapOpSeq_mu_bdy_eq_zero hs hn1 hnN hy
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hφ, _, hμ, _, hu, _, _, _, _, hsteps⟩
  have hstep := (IsChnsSchemeStepClassical_def Ω D Δt θ ν ε M lam η φ q μ p u n).mp
    (hsteps n hn)
  have hφ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hφ
  have hμ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hμ
  have hu_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hu
  have hφ_bdf := contDiffOn_bdfDiffSeq θ hn1 hnN hφ
  have hdiv0 :
      ∫ x in Ω, fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x = 0 := by
    rw [integral_fderivDivergence_eq_boundary_of_contDiffOn hΩ_open hΩ_bdd hU hcl hD
      (F := fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y)
      ((hφ_ex.of_le (by norm_num)).smul (hu_in.of_le (by norm_num)))]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hdiv_bdy y hy]
  have hlap0 : ∫ x in Ω, Δ (extrapOpSeq θ μ n) x = 0 := by
    have hibp := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
      (contDiffOn_const (c := (1 : ℝ))) hμ_ex hμ_bdy
    simpa [gradient] using hibp
  have hint_bdf : IntegrableOn (bdfDiffSeq θ φ n) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl hφ_bdf.continuousOn
  have hint_div :
      IntegrableOn (fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y))
        Ω volume :=
    integrableOn_fderivDivergence_of_contDiffOn hΩ_bdd hU hcl
      ((hφ_ex.of_le (by norm_num)).smul (hu_in.of_le (by norm_num)))
  have hint_lap : IntegrableOn (Δ (extrapOpSeq θ μ n)) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl (contOn_lap_of_cd2 hU hμ_ex)
  have hpt :
      ∫ x in Ω, ((1 / Δt) * bdfDiffSeq θ φ n x +
        fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
        M * Δ (extrapOpSeq θ μ n) x) = 0 := by
    rw [setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ hstep.1 x hx, integral_zero]
  rw [integral_sub
        (f := fun x ↦ (1 / Δt) * bdfDiffSeq θ φ n x +
          fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x)
        (g := fun x ↦ M * Δ (extrapOpSeq θ μ n) x)
        ((hint_bdf.const_mul _).add hint_div) (hint_lap.const_mul _),
      integral_add
        (f := fun x ↦ (1 / Δt) * bdfDiffSeq θ φ n x)
        (g := fun x ↦ fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x)
        (hint_bdf.const_mul _) hint_div,
      integral_const_mul, integral_const_mul, hdiv0, hlap0, mul_zero, add_zero, sub_zero,
      mul_eq_zero, one_div, inv_eq_zero] at hpt
  exact hpt.resolve_left hΔt

/-- **Classical step identity `\eqref{cpf1}`**: testing `\eqref{CHNS1}` with
$\Delta t\,\mathcal{H}_{n+\theta}(\mu)$ and integrating by parts yields
$\int_\Omega \mathrm{bdfDiff}_\theta(\phi)_n\,\mathcal{H}_{n+\theta}(\mu)\,dx -
\Delta t\int_\Omega \mathcal{H}_{n+\theta}(\phi)\langle\mathcal{J}_{n+\theta}^\epsilon(u),
\nabla\mathcal{H}_{n+\theta}(\mu)\rangle\,dx +
\Delta t M \int_\Omega |\nabla\mathcal{H}_{n+\theta}(\mu)|^2\,dx = 0$. -/
theorem classical_step_identity_cpf1
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (∫ x in Ω, bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x) -
      Δt * (∫ x in Ω, extrapOpSeq θ φ n x *
        ⟪interpOpSeq θ ν ε u n x, ∇ (extrapOpSeq θ μ n) x⟫_ℝ) +
      Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) = 0 := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  have hubdy : ∀ y ∈ frontier Ω, interpOpSeq θ ν ε u n y = 0 :=
    fun y hy ↦ interpOpSeq_u_bdy_eq_zero hs hn1 hnN hy
  have hμbdy : ∀ y ∈ frontier Ω, ⟪∇ (extrapOpSeq θ μ n) y, D.outwardNormal y⟫_ℝ = 0 :=
    fun y hy ↦ inner_gradient_extrapOpSeq_mu_bdy_eq_zero hs hn1 hnN hy
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hφ, _, hμ, _, hu, _, _, _, _, hsteps⟩
  have hstep := (IsChnsSchemeStepClassical_def Ω D Δt θ ν ε M lam η φ q μ p u n).mp
    (hsteps n hn)
  have hφ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hφ
  have hμ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hμ
  have hu_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hu
  have hφ_bdf := contDiffOn_bdfDiffSeq θ hn1 hnN hφ
  have hadv := integral_fderivDivergence_smul_mul_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl
    hD (hφ_ex.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (hμ_ex.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (hu_in.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hubdy
  have hlap := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
    (hμ_ex.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hμ_ex hμbdy
  have hpt :
      ∫ x in Ω, (((1 / Δt) * bdfDiffSeq θ φ n x +
        fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
        M * Δ (extrapOpSeq θ μ n) x) * (Δt * extrapOpSeq θ μ n x)) = 0 := by
    rw [setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hstep.1 x hx, zero_mul],
      integral_zero]
  have hi1 : IntegrableOn (fun x ↦ bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl (hφ_bdf.continuousOn.mul hμ_ex.continuousOn)
  have hi2 :
      IntegrableOn (fun x ↦ Δt * (fderivDivergence
        (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x * extrapOpSeq θ μ n x))
        Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul
        ((contOn_div_of_cd1 hU
          ((hφ_ex.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).smul
            (hu_in.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))).mul hμ_ex.continuousOn))
  have hi3 : IntegrableOn (fun x ↦ Δt * M * (extrapOpSeq θ μ n x * Δ (extrapOpSeq θ μ n) x))
      Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul (hμ_ex.continuousOn.mul (contOn_lap_of_cd2 hU hμ_ex)))
  have hsplit :
      ∫ x in Ω, (((1 / Δt) * bdfDiffSeq θ φ n x +
        fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
        M * Δ (extrapOpSeq θ μ n) x) * (Δt * extrapOpSeq θ μ n x)) =
      (∫ x in Ω, bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x) +
        Δt * (∫ x in Ω, fderivDivergence
          (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x * extrapOpSeq θ μ n x) -
        Δt * M * (∫ x in Ω, extrapOpSeq θ μ n x * Δ (extrapOpSeq θ μ n) x) := by
    have hcongr :
        (∫ x in Ω, (((1 / Δt) * bdfDiffSeq θ φ n x +
          fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
          M * Δ (extrapOpSeq θ μ n) x) * (Δt * extrapOpSeq θ μ n x))) =
        ∫ x in Ω, ((bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x +
          Δt * (fderivDivergence
            (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x * extrapOpSeq θ μ n x)) -
          Δt * M * (extrapOpSeq θ μ n x * Δ (extrapOpSeq θ μ n) x)) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by field_simp [hΔt]
    rw [hcongr,
      integral_sub
        (f := fun x ↦ bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x +
          Δt * (fderivDivergence
            (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x * extrapOpSeq θ μ n x))
        (g := fun x ↦ Δt * M * (extrapOpSeq θ μ n x * Δ (extrapOpSeq θ μ n) x))
        (hi1.add hi2) hi3,
      integral_add
        (f := fun x ↦ bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x)
        (g := fun x ↦ Δt * (fderivDivergence
          (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x * extrapOpSeq θ μ n x))
        hi1 hi2,
      integral_const_mul, integral_const_mul]
  have hnorm : (∫ x in Ω, ⟪∇ (extrapOpSeq θ μ n) x, ∇ (extrapOpSeq θ μ n) x⟫_ℝ) =
      ∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2 :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
  rw [hsplit, hadv, hlap, hnorm] at hpt
  linarith

/-- **Classical step identity `\eqref{cpf2}`**: testing `\eqref{CHNS2}` with
$\mathrm{bdfDiff}_\theta(\phi)_n$, integrating by parts, and applying the $G$-norm telescoping
identity yields
$-\int_\Omega \mathrm{bdfDiff}_\theta(\phi)_n\,\mathcal{H}_{n+\theta}(\mu)\,dx +
\lambda \Delta_n \|[\nabla\phi_{n+1},\nabla\phi_n]\|_G^2 +
\frac{\lambda}{4}\mathrm{coeffF}(\theta,\nu,\varepsilon)
\|\nabla(\phi_{n+1}-2\phi_n+\phi_{n-1})\|_{L^2}^2 +
\lambda\int_\Omega \mathcal{H}_{n+\theta}(\phi)\mathcal{J}_{n+\theta}^\epsilon(q)\,
\mathrm{bdfDiff}_\theta(\phi)_n\,dx = 0$. -/
theorem classical_step_identity_cpf2
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hν : ν ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    -(∫ x in Ω, bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x) +
      lam * ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) -
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2)) +
      lam * (∫ x in Ω, extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x *
        bdfDiffSeq θ φ n x) = 0 := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  have hφbdy : ∀ y ∈ frontier Ω, ⟪∇ (interpOpSeq θ ν ε φ n) y, D.outwardNormal y⟫_ℝ = 0 :=
    fun y hy ↦ inner_gradient_interpOpSeq_phi_bdy_eq_zero hs hn1 hnN hy
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hφ, hq, hμ, _, _, _, _, _, _, hsteps⟩
  have hstep := (IsChnsSchemeStepClassical_def Ω D Δt θ ν ε M lam η φ q μ p u n).mp
    (hsteps n hn)
  have hφ_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hφ
  have hφ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hφ
  have hq_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hq
  have hμ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hμ
  have hφ_bdf := contDiffOn_bdfDiffSeq θ hn1 hnN hφ
  have hlap := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
    (hφ_bdf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hφ_in hφbdy
  have hgrad_id : ∀ x ∈ Ω,
      ⟪∇ (bdfDiffSeq θ φ n) x, ∇ (interpOpSeq θ ν ε φ n) x⟫_ℝ =
        LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) := by
    intro x hx
    have hd_of : ∀ k ≤ N, DifferentiableAt ℝ (φ k) x := fun k hk ↦
      ((hφ k hk).contDiffAt (hU.mem_nhds (hcl (subset_closure hx)))).differentiableAt
        (by norm_num)
    have hgb : ∇ (bdfDiffSeq θ φ n) x = bdfDiffSeq θ (fun k ↦ ∇ (φ k) x) n := by
      rw [bdfDiffSeq_def, bdfDiff_def, bdfDiffSeq_def, bdfDiff_def]
      change ∇ (fun y ↦ ((θ + 1 / 2) * φ (n + 1) y - (2 * θ) * φ n y) +
        (θ - 1 / 2) * φ (n - 1) y) x = _
      rw [gradient_fun_add (((hd_of (n + 1) (by omega)).const_mul _).fun_sub
          ((hd_of n (by omega)).const_mul _)) ((hd_of (n - 1) (by omega)).const_mul _),
        gradient_fun_sub ((hd_of (n + 1) (by omega)).const_mul _)
          ((hd_of n (by omega)).const_mul _),
        gradient_fun_const_mul (θ + 1 / 2) (φ (n + 1)) x,
        gradient_fun_const_mul (2 * θ) (φ n) x,
        gradient_fun_const_mul (θ - 1 / 2) (φ (n - 1)) x]
    have hgi : ∇ (interpOpSeq θ ν ε φ n) x = interpOpSeq θ ν ε (fun k ↦ ∇ (φ k) x) n := by
      rw [interpOpSeq_def, interpOp_def, interpOpSeq_def, interpOp_def]
      change ∇ (fun y ↦ ((θ * ((ν + ε) / ν)) * φ (n + 1) y +
        (1 - θ * ((ν + 2 * ε) / ν)) * φ n y) + (θ * (ε / ν)) * φ (n - 1) y) x = _
      rw [gradient_fun_add (((hd_of (n + 1) (by omega)).const_mul _).fun_add
          ((hd_of n (by omega)).const_mul _)) ((hd_of (n - 1) (by omega)).const_mul _),
        gradient_fun_add ((hd_of (n + 1) (by omega)).const_mul _)
          ((hd_of n (by omega)).const_mul _),
        gradient_fun_const_mul (θ * ((ν + ε) / ν)) (φ (n + 1)) x,
        gradient_fun_const_mul (1 - θ * ((ν + 2 * ε) / ν)) (φ n) x,
        gradient_fun_const_mul (θ * (ε / ν)) (φ (n - 1)) x]
    rw [hgb, hgi, inner_bdfDiffSeq_interpOpSeq_eq θ hν ε (fun k ↦ ∇ (φ k) x) n]
  have htel_int :
      ∫ x in Ω, ⟪∇ (bdfDiffSeq θ φ n) x, ∇ (interpOpSeq θ ν ε φ n) x⟫_ℝ =
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) -
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) := by
    rw [setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      rw [hgrad_id x hx, ← inner_bdfDiffSeq_interpOpSeq_eq θ hν ε (fun k ↦ ∇ (φ k) x) n]]
    exact integral_inner_bdfDiffSeq_interpOpSeq_eq hΩ_open hΩ_bdd hcl θ ν ε hν hn1 hnN
      fun k hk ↦ contOn_grad_of_cd2 hU (hφ k hk)
  have hint_lap :
      IntegrableOn (fun x ↦ bdfDiffSeq θ φ n x * Δ (interpOpSeq θ ν ε φ n) x) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (hφ_bdf.continuousOn.mul (contOn_lap_of_cd2 hU hφ_in))
  have hint_q :
      IntegrableOn (fun x ↦ extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x)
        Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      ((hφ_ex.continuousOn.mul hq_in.continuousOn).mul hφ_bdf.continuousOn)
  have h2_int :
      ∫ x in Ω, extrapOpSeq θ μ n x * bdfDiffSeq θ φ n x =
        ∫ x in Ω, lam * (-Δ (interpOpSeq θ ν ε φ n) x +
          extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x) * bdfDiffSeq θ φ n x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hstep.2.1 x hx]
  have h2_rhs :
      (∫ x in Ω, lam * (-Δ (interpOpSeq θ ν ε φ n) x +
        extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x) * bdfDiffSeq θ φ n x) =
      lam * (-(∫ x in Ω, bdfDiffSeq θ φ n x * Δ (interpOpSeq θ ν ε φ n) x) +
        ∫ x in Ω, extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x) := by
    have hcongr :
        (∫ x in Ω, lam * (-Δ (interpOpSeq θ ν ε φ n) x +
          extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x) * bdfDiffSeq θ φ n x) =
        ∫ x in Ω, lam * (-(bdfDiffSeq θ φ n x * Δ (interpOpSeq θ ν ε φ n) x) +
          extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
    rw [hcongr, integral_const_mul,
      integral_add
        (f := fun x ↦ -(bdfDiffSeq θ φ n x * Δ (interpOpSeq θ ν ε φ n) x))
        (g := fun x ↦ extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x)
        hint_lap.neg hint_q,
      integral_neg]
  have hcomm : ∫ x in Ω, bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x =
      ∫ x in Ω, extrapOpSeq θ μ n x * bdfDiffSeq θ φ n x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ mul_comm _ _
  have hmain : ∫ x in Ω, bdfDiffSeq θ φ n x * extrapOpSeq θ μ n x =
      lam * ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) -
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2)) +
      lam * (∫ x in Ω, extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x) := by
    rw [hcomm, h2_int, h2_rhs, hlap, htel_int]; ring
  generalize hG1 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) = G1 at hmain ⊢
  generalize hG0 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) = G0 at hmain ⊢
  linarith

/-- **Classical step identity `\eqref{cpf2a}`**: multiplying `\eqref{CHNS2a}` by
$\frac{\lambda\eta^2}{2}\Delta t\,\mathcal{J}_{n+\theta}^\epsilon(q)$ and integrating yields
$\frac{\lambda\eta^2}{2}\left(\Delta_n \|[q_{n+1}, q_n]\|_G^2 +
\frac{1}{4}\mathrm{coeffF}(\theta,\nu,\varepsilon)\|q_{n+1}-2q_n+q_{n-1}\|_{L^2}^2\right) =
\lambda\int_\Omega \mathcal{H}_{n+\theta}(\phi)\,\mathrm{bdfDiff}_\theta(\phi)_n\,
\mathcal{J}_{n+\theta}^\epsilon(q)\,dx$. -/
theorem classical_step_identity_cpf2a
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (lam * η ^ 2 / 2) *
      ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1) x, q n x]) -
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q n x, q (n - 1) x]) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2)) =
      lam * (∫ x in Ω, extrapOpSeq θ φ n x * bdfDiffSeq θ φ n x *
        interpOpSeq θ ν ε q n x) := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, _, hcl, _, _, hq, _, _, _, _, _, _, _, hsteps⟩
  have hstep := (IsChnsSchemeStepClassical_def Ω D Δt θ ν ε M lam η φ q μ p u n).mp
    (hsteps n hn)
  have hpt :
      ∫ x in Ω, ((lam * η ^ 2 / 2) * (Δt * ((1 / Δt) * bdfDiffSeq θ q n x)) *
        interpOpSeq θ ν ε q n x) =
      ∫ x in Ω, ((lam * η ^ 2 / 2) * (Δt * ((2 / η ^ 2) * extrapOpSeq θ φ n x *
        ((1 / Δt) * bdfDiffSeq θ φ n x))) * interpOpSeq θ ν ε q n x) :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hstep.2.2.1 x hx]
  have hlhs_congr :
      (∫ x in Ω, ((lam * η ^ 2 / 2) * (Δt * ((1 / Δt) * bdfDiffSeq θ q n x)) *
        interpOpSeq θ ν ε q n x)) =
      (lam * η ^ 2 / 2) * ∫ x in Ω, ⟪bdfDiffSeq θ (fun k ↦ q k x) n,
        interpOpSeq θ ν ε (fun k ↦ q k x) n⟫_ℝ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    simp only [interpOpSeq_def, interpOp_def, bdfDiffSeq_def, bdfDiff_def,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hΔt]
  have hrhs_congr :
      (∫ x in Ω, ((lam * η ^ 2 / 2) * (Δt * ((2 / η ^ 2) * extrapOpSeq θ φ n x *
        ((1 / Δt) * bdfDiffSeq θ φ n x))) * interpOpSeq θ ν ε q n x)) =
      lam * (∫ x in Ω, extrapOpSeq θ φ n x * bdfDiffSeq θ φ n x *
        interpOpSeq θ ν ε q n x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
    field_simp [hΔt, hη2]
  have htel := integral_inner_bdfDiffSeq_interpOpSeq_eq hΩ_open hΩ_bdd hcl θ ν ε hν hn1 hnN
    (fun k hk ↦ (hq k hk).continuousOn)
  rw [← htel, ← hlhs_congr, hpt, hrhs_congr]

/-- **Classical step identity `\eqref{cpf20}`**: summing `\eqref{cpf1}`, `\eqref{cpf2}`, and
`\eqref{cpf2a}` eliminates both
$\int_\Omega \mathrm{bdfDiff}_\theta(\phi)_n\,\mathcal{H}_{n+\theta}(\mu)$
and the nonlinear auxiliary-variable coupling $\lambda\int_\Omega \mathcal{H}_{n+\theta}(\phi)\,
\mathrm{bdfDiff}_\theta(\phi)_n\,\mathcal{J}_{n+\theta}^\epsilon(q)$. -/
theorem classical_step_identity_cpf20
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    -Δt * (∫ x in Ω, extrapOpSeq θ φ n x *
        ⟪interpOpSeq θ ν ε u n x, ∇ (extrapOpSeq θ μ n) x⟫_ℝ) +
      Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) +
      lam * ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) -
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2)) +
      (lam * η ^ 2 / 2) *
        ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1) x, q n x]) -
          (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q n x, q (n - 1) x]) +
          (1 / 4 : ℝ) * (coeffF θ ν ε *
            ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2)) = 0 := by
  have h1 := classical_step_identity_cpf1 hs hΔt hn
  have h2 := classical_step_identity_cpf2 hs hν hn
  have h2a := classical_step_identity_cpf2a hs hΔt hν hη hn
  have hΩ_open : IsOpen Ω :=
    ((IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs).1
  have hcomm :
      ∫ x in Ω, extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x * bdfDiffSeq θ φ n x =
      ∫ x in Ω, extrapOpSeq θ φ n x * bdfDiffSeq θ φ n x * interpOpSeq θ ν ε q n x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
  rw [hcomm] at h2
  generalize hGφ1 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ (n + 1)) x, ∇ (φ n) x]) = Gφ1 at h2 ⊢
  generalize hGφ0 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ n) x, ∇ (φ (n - 1)) x]) = Gφ0 at h2 ⊢
  generalize hGq1 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1) x, q n x]) = Gq1 at h2a ⊢
  generalize hGq0 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q n x, q (n - 1) x]) = Gq0 at h2a ⊢
  linarith

/-- **Classical step identity `\eqref{cpf3}`**: taking the inner product of `\eqref{CHNS3}` with
$\Delta t\,\mathcal{J}_{n+\theta}^\epsilon(u)$ eliminates the convective and pressure terms by
incompressibility and homogeneous Dirichlet boundary conditions, leaving
$\Delta_n \|[u_{n+1}, u_n]\|_G^2 +
\frac{1}{4}\mathrm{coeffF}(\theta,\nu,\varepsilon)\|u_{n+1}-2u_n+u_{n-1}\|_{L^2}^2 +
\Delta t\nu \|\nabla\mathcal{J}_{n+\theta}^\epsilon(u)\|_{L^2}^2 +
\Delta t\int_\Omega \langle\mathcal{H}_{n+\theta}(\phi)\nabla\mathcal{H}_{n+\theta}(\mu),
\mathcal{J}_{n+\theta}^\epsilon(u)\rangle\,dx = 0$. -/
theorem classical_step_identity_cpf3
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    ((∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u (n + 1) x, u n x]) -
      (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u n x, u (n - 1) x]) +
      (1 / 4 : ℝ) * (coeffF θ ν ε *
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2)) +
      Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
      Δt * (∫ x in Ω, ⟪extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        interpOpSeq θ ν ε u n x⟫_ℝ) = 0 := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  have hudiv_ex : ∀ x ∈ Ω, fderivDivergence (extrapOpSeq θ u n) x = 0 :=
    fun x hx ↦ fderivDivergence_extrapOpSeq_u_eq_zero hs hn1 hnN hx
  have hudiv_in : ∀ x ∈ Ω, fderivDivergence (interpOpSeq θ ν ε u n) x = 0 :=
    fun x hx ↦ fderivDivergence_interpOpSeq_u_eq_zero hs hn1 hnN hx
  have hubdy : ∀ y ∈ frontier Ω, interpOpSeq θ ν ε u n y = 0 :=
    fun y hy ↦ interpOpSeq_u_bdy_eq_zero hs hn1 hnN hy
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hφ, _, hμ, hp, hu, _, _, _, _, hsteps⟩
  have hstep := (IsChnsSchemeStepClassical_def Ω D Δt θ ν ε M lam η φ q μ p u n).mp
    (hsteps n hn)
  have hφ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hφ
  have hμ_ex := contDiffOn_extrapOpSeq θ hn1 hnN hμ
  have hp_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hp
  have hu_ex := contDiffOn_extrapOpSeq θ hn1 hnN hu
  have hu_in := contDiffOn_interpOpSeq θ ν ε hn1 hnN hu
  have hu_bdf := contDiffOn_bdfDiffSeq θ hn1 hnN hu
  have hconv0 := integral_inner_directionalConvection_self_eq_zero hΩ_open hΩ_bdd hU hcl
    hD (hu_ex.of_le (by norm_num)) (hu_in.of_le (by norm_num)) hudiv_ex hubdy
  have hpres0 := integral_inner_grad_eq_zero_of_divFree_dirichlet hΩ_open hΩ_bdd hU hcl
    hD hp_in (hu_in.of_le (by norm_num)) hudiv_in hubdy
  have hvisc := integral_inner_vecLaplacian_self_eq_neg_vecGradL2NormSq hΩ_open hΩ_bdd hU
    hcl hD hu_in hubdy
  have hpt :
      ∫ x in Ω, ⟪(1 / Δt) • bdfDiffSeq θ u n x +
        TauCeti.PDE.directionalConvection (extrapOpSeq θ u n) (interpOpSeq θ ν ε u n) x -
        ν • Δ (interpOpSeq θ ν ε u n) x + ∇ (interpOpSeq θ ν ε p n) x +
        extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        Δt • interpOpSeq θ ν ε u n x⟫_ℝ = 0 := by
    rw [setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      rw [hstep.2.2.2.1 x hx, inner_zero_left], integral_zero]
  have hi1 : IntegrableOn (fun x ↦ ⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl (hu_bdf.continuousOn.inner hu_in.continuousOn)
  have hi2 :
      IntegrableOn (fun x ↦ Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
        (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul
        ((contOn_conv_of_cd1 hU (hu_ex.of_le (by norm_num)) (hu_in.of_le (by norm_num))).inner
          hu_in.continuousOn))
  have hi3 :
      IntegrableOn (fun x ↦ Δt * ν * ⟪Δ (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
        Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul ((contOn_lap_of_cd2 hU hu_in).inner hu_in.continuousOn))
  have hi4 :
      IntegrableOn (fun x ↦ Δt * ⟪∇ (interpOpSeq θ ν ε p n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
        Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul ((contOn_grad_of_cd1 hU hp_in).inner hu_in.continuousOn))
  have hi5 :
      IntegrableOn (fun x ↦ Δt * ⟪extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        interpOpSeq θ ν ε u n x⟫_ℝ) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl
      (continuousOn_const.mul
        ((hφ_ex.continuousOn.smul (contOn_grad_of_cd2 hU hμ_ex)).inner hu_in.continuousOn))
  have hcongr :
      (∫ x in Ω, ⟪(1 / Δt) • bdfDiffSeq θ u n x +
        TauCeti.PDE.directionalConvection (extrapOpSeq θ u n) (interpOpSeq θ ν ε u n) x -
        ν • Δ (interpOpSeq θ ν ε u n) x + ∇ (interpOpSeq θ ν ε p n) x +
        extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        Δt • interpOpSeq θ ν ε u n x⟫_ℝ) =
      ∫ x in Ω, (((⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ +
        Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
          (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) -
        Δt * ν * ⟪Δ (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) +
        Δt * ⟪∇ (interpOpSeq θ ν ε p n) x, interpOpSeq θ ν ε u n x⟫_ℝ +
        Δt * ⟪extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x, interpOpSeq θ ν ε u n x⟫_ℝ) := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [hΔt]
  rw [hcongr,
    integral_add
      (f := fun x ↦ ((⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ +
        Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
          (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) -
        Δt * ν * ⟪Δ (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) +
        Δt * ⟪∇ (interpOpSeq θ ν ε p n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      (g := fun x ↦ Δt * ⟪extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        interpOpSeq θ ν ε u n x⟫_ℝ)
      (((hi1.add hi2).sub hi3).add hi4) hi5,
    integral_add
      (f := fun x ↦ (⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ +
        Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
          (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ) -
        Δt * ν * ⟪Δ (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      (g := fun x ↦ Δt * ⟪∇ (interpOpSeq θ ν ε p n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      ((hi1.add hi2).sub hi3) hi4,
    integral_sub
      (f := fun x ↦ ⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ +
        Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
          (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      (g := fun x ↦ Δt * ν * ⟪Δ (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      (hi1.add hi2) hi3,
    integral_add
      (f := fun x ↦ ⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ)
      (g := fun x ↦ Δt * ⟪TauCeti.PDE.directionalConvection (extrapOpSeq θ u n)
        (interpOpSeq θ ν ε u n) x, interpOpSeq θ ν ε u n x⟫_ℝ)
      hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hconv0, hpres0, hvisc] at hpt
  have htel := integral_inner_bdfDiffSeq_interpOpSeq_eq hΩ_open hΩ_bdd hcl θ ν ε hν hn1 hnN
    (fun k hk ↦ (hu k hk).continuousOn)
  have hpt_bdf :
      (∫ x in Ω, ⟪bdfDiffSeq θ u n x, interpOpSeq θ ν ε u n x⟫_ℝ) =
      ∫ x in Ω, ⟪bdfDiffSeq θ (fun k ↦ u k x) n, interpOpSeq θ ν ε (fun k ↦ u k x) n⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by
      simp [bdfDiff_def, interpOp_def]
  rw [hpt_bdf, htel] at hpt
  generalize hG1 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u (n + 1) x, u n x]) = G1 at hpt ⊢
  generalize hG0 :
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u n x, u (n - 1) x]) = G0 at hpt ⊢
  linarith

/-- **Classical one-step energy identity `\eqref{cpf6}`**: adding `\eqref{cpf20}` and
`\eqref{cpf3}` cancels the surface-tension capillary power
$\pm\Delta t\int_\Omega \mathcal{H}_{n+\theta}(\phi)\langle\mathcal{J}_{n+\theta}^\epsilon(u),
\nabla\mathcal{H}_{n+\theta}(\mu)\rangle\,dx$. -/
theorem classical_step_identity_cpf6
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (classicalInitialPairEnergyG Ω θ ν ε lam η (φ n) (φ (n + 1)) (q n) (q (n + 1))
        (u n) (u (n + 1)) -
      classicalInitialPairEnergyG Ω θ ν ε lam η (φ (n - 1)) (φ n) (q (n - 1)) (q n)
        (u (n - 1)) (u n)) +
      ((lam / 4) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
        (lam * η ^ 2 / 8) * (coeffF θ ν ε *
          ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
        Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
        Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2)) = 0 := by
  have h20 := classical_step_identity_cpf20 hs hΔt hν hη hn
  have h3 := classical_step_identity_cpf3 hs hΔt hν hn
  have hΩ_open : IsOpen Ω :=
    ((IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs).1
  have hcap :
      (∫ x in Ω, ⟪extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x,
        interpOpSeq θ ν ε u n x⟫_ℝ) =
      ∫ x in Ω, extrapOpSeq θ φ n x *
        ⟪interpOpSeq θ ν ε u n x, ∇ (extrapOpSeq θ μ n) x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by
      rw [inner_smul_left, conj_trivial, real_inner_comm]
  rw [hcap] at h3
  rw [classicalInitialPairEnergyG_def, classicalInitialPairEnergyG_def]
  linarith

end ClassicalStepIdentities

end Papers.arxiv_2608_26046

end
