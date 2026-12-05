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

import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

/-!
# Weak Sobolev Step-Level Energy Identities (`\eqref{cpf1}`--`\eqref{cpf6}`)

Formalizes weak discrete phase mass conservation and the single-step variational energy
identities `\eqref{cpf1}`, `\eqref{cpf2}`, `\eqref{cpf2a}`, `\eqref{cpf20}`, `\eqref{cpf3}`,
and `\eqref{cpf6}` from `arXiv:2608.26046` (`CHNS_final.tex`,
Section `\label{uncon_stab}`) on any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$
($1 \le d \le 3$) with $\phi^k, \mu^k \in W^{1,2}(\Omega)$, $q^k \in L^2(\Omega)$, and
$u^k \in V(\Omega) = \mathrm{solenoidalH10Submodule}\,\Omega$.

## Main declarations

- **Discrete phase mass conservation**: `discrete_phase_mass_conservation_weak`.
- **Weak step identities (`\eqref{cpf1}`--`\eqref{cpf6}`)**:
  `weak_step_identity_cpf1`, `weak_step_identity_cpf2`, `weak_step_identity_cpf2a`,
  `weak_step_identity_cpf20`, `weak_step_identity_cpf3`, `weak_step_identity_cpf6`.

## Source correspondence

- `CHNS_final.tex` (Section `\label{uncon_stab}`):
  - Discrete phase mass conservation by testing `\eqref{CHNS1}` with $1$:
    `discrete_phase_mass_conservation_weak`.
  - Weak variational counterparts of `\eqref{cpf1}`--`\eqref{cpf6}`: `weak_step_identity_cpf1`
    through `weak_step_identity_cpf6`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace MeasureTheory Set TauCeti TopologicalSpace
open scoped RealInnerProductSpace

section WeakStepIdentities

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma w1p_gradient_bdfDiffSeq (θ : ℝ) (φ : ℕ → W1p volume Ω 2) (n : ℕ) :
    W1p.gradient (bdfDiffSeq θ φ n) = bdfDiffSeq θ (fun k ↦ W1p.gradient (φ k)) n := by
  simpa only [W1p.gradientL_apply, Function.comp_def] using
    map_bdfDiffSeq (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) θ φ n

private lemma w1p_gradient_interpOpSeq (θ ν ε : ℝ) (φ : ℕ → W1p volume Ω 2) (n : ℕ) :
    W1p.gradient (interpOpSeq θ ν ε φ n) = interpOpSeq θ ν ε (fun k ↦ W1p.gradient (φ k)) n := by
  simpa only [W1p.gradientL_apply, Function.comp_def] using
    map_interpOpSeq (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) θ ν ε φ n

/-- **Weak discrete phase mass conservation**: testing the weak Cahn--Hilliard equation
`\eqref{CHNS1}` with $\psi = 1 \in W^{1,2}(\Omega)$ gives
$\int_\Omega \mathrm{bdfDiff}_\theta(\phi)_n\,dx = 0$ for every step $n \in \{1, \dots, N-1\}$
with $\Delta t \ne 0$. -/
theorem discrete_phase_mass_conservation_weak
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (bdfDiffSeq θ φ n) x = 0 := by
  rw [IsChnsSchemeWeak_def] at hs
  have hstep := hs n hn
  rw [IsChnsSchemeStepWeak_def] at hstep
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let oneW : W1p volume Ω 2 := TauCeti.PDE.constW1p hfin (1 : ℝ)
  have h1 := hstep.1 oneW
  have hgrad0 : W1p.gradient oneW = 0 := TauCeti.PDE.gradient_constW1p hfin (1 : ℝ)
  have hval1 : W1p.value oneW =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ (1 : ℝ) :=
    TauCeti.PDE.value_constW1p_ae hfin (1 : ℝ)
  have hdiff0 : M * ⟪W1p.gradient (extrapOpSeq θ μ n), W1p.gradient oneW⟫_ℝ = 0 := by
    rw [hgrad0, inner_zero_right, mul_zero]
  have hadv0 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ⟪TauCeti.PDE.velocityValFun
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
            W1p.gradient oneW x⟫_ℝ) = 0 := by
    have hga : (W1p.gradient oneW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [hgrad0]; exact Lp.coeFn_zero _ _ _
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hga] with x hx
    simp [hx]
  have hinner_eq :
      ⟪(1 / Δt) • W1p.value (bdfDiffSeq θ φ n), W1p.value oneW⟫_ℝ =
      (1 / Δt) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (bdfDiffSeq θ φ n) x := by
    rw [inner_smul_left, conj_trivial, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hval1] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, one_mul]
  rw [hinner_eq, hadv0, hdiff0, sub_zero, add_zero, mul_eq_zero, one_div, inv_eq_zero] at h1
  exact h1.resolve_left hΔt

/-- **Weak step identity `\eqref{cpf1}`**: testing `\eqref{CHNS1}` with
$\psi = \mathcal{H}_{n+\theta}(\mu)$ and multiplying by $\Delta t$. -/
theorem weak_step_identity_cpf1
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    ⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ -
      Δt * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ⟪TauCeti.PDE.velocityValFun
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
            W1p.gradient (extrapOpSeq θ μ n) x⟫_ℝ) +
      Δt * M * ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 = 0 := by
  rw [IsChnsSchemeWeak_def] at hs
  have hstep := hs n hn
  rw [IsChnsSchemeStepWeak_def] at hstep
  have h1 := hstep.1 (extrapOpSeq θ μ n)
  rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at h1
  have hmul := congr_arg (Δt * ·) h1
  rw [mul_zero] at hmul
  have h1' : Δt * ((1 / Δt) * ⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ) =
      ⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ := by
    field_simp [hΔt]
  linarith

/-- **Weak step identity `\eqref{cpf2}`**: testing `\eqref{CHNS2}` with
$\chi = \mathrm{bdfDiff}_\theta(\phi)_n$ and applying the Hilbert-space $G$-norm telescoping
identity in $L^2(\Omega; \mathbb{R}^d)$. -/
theorem weak_step_identity_cpf2
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hν : ν ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    -⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ +
      lam * (LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ (n + 1)), W1p.gradient (φ n)] -
        LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ n), W1p.gradient (φ (n - 1))] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2)) +
      lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ((interpOpSeq θ ν ε q n :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
            EuclideanSpace ℝ (Fin d) → ℝ) x *
          W1p.value (bdfDiffSeq θ φ n) x) = 0 := by
  rw [IsChnsSchemeWeak_def] at hs
  have hstep := hs n hn
  rw [IsChnsSchemeStepWeak_def] at hstep
  have h2 := hstep.2.1 (bdfDiffSeq θ φ n)
  have hgrad_inner :
      ⟪W1p.gradient (interpOpSeq θ ν ε φ n), W1p.gradient (bdfDiffSeq θ φ n)⟫_ℝ =
      LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ (n + 1)), W1p.gradient (φ n)] -
        LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ n), W1p.gradient (φ (n - 1))] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) := by
    rw [real_inner_comm,
      w1p_gradient_bdfDiffSeq θ φ n,
      w1p_gradient_interpOpSeq θ ν ε φ n,
      inner_bdfDiffSeq_interpOpSeq_eq θ hν ε (fun k ↦ W1p.gradient (φ k)) n]
  rw [hgrad_inner] at h2
  rw [real_inner_comm] at h2
  generalize ⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ = aTerm at h2 ⊢
  generalize LinearMultistep.gNormSq (matG2 θ ν ε)
      ![W1p.gradient (φ (n + 1)), W1p.gradient (φ n)] = g1Term at h2 ⊢
  generalize LinearMultistep.gNormSq (matG2 θ ν ε)
      ![W1p.gradient (φ n), W1p.gradient (φ (n - 1))] = g0Term at h2 ⊢
  generalize coeffF θ ν ε *
      ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
        W1p.gradient (φ (n - 1))‖ ^ 2 = fTerm at h2 ⊢
  generalize (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (extrapOpSeq θ φ n) x *
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x *
        W1p.value (bdfDiffSeq θ φ n) x) = cTerm at h2 ⊢
  linarith

/-- **Weak step identity `\eqref{cpf2a}`**: multiplying `\eqref{CHNS2a}` almost everywhere by
$\frac{\lambda\eta^2}{2}\Delta t\,\mathcal{J}_{n+\theta}^\epsilon(q)$ and integrating on
$\Omega$. -/
theorem weak_step_identity_cpf2a
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (lam * η ^ 2 / 2) *
      (LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1), q n] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![q n, q (n - 1)] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2)) =
      lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ((interpOpSeq θ ν ε q n :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
            EuclideanSpace ℝ (Fin d) → ℝ) x *
          W1p.value (bdfDiffSeq θ φ n) x) := by
  rw [IsChnsSchemeWeak_def] at hs
  have hstep := hs n hn
  rw [IsChnsSchemeStepWeak_def] at hstep
  have h2a := hstep.2.2.1
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
  have hae :
      (fun x ↦ (lam * η ^ 2 / 2) * (Δt *
        ((1 / Δt) • bdfDiffSeq θ q n : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (fun x ↦ lam * (W1p.value (extrapOpSeq θ φ n) x *
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x *
        W1p.value (bdfDiffSeq θ φ n) x)) := by
    filter_upwards [h2a] with x hx
    rw [hx]
    field_simp [hΔt, hη2]
  have hlhs_ae :
      (fun x ↦ (lam * η ^ 2 / 2) * (Δt *
        ((1 / Δt) • bdfDiffSeq θ q n : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (fun x ↦ (lam * η ^ 2 / 2) *
        (((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x *
        ((bdfDiffSeq θ q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
    filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hΔt]
  have hint_eq := integral_congr_ae (hlhs_ae.symm.trans hae)
  rw [integral_const_mul, integral_const_mul] at hint_eq
  have hinner_q :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x *
        ((bdfDiffSeq θ q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ⟪bdfDiffSeq θ q n, interpOpSeq θ ν ε q n⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
  rw [hinner_q, inner_bdfDiffSeq_interpOpSeq_eq θ hν ε q n] at hint_eq
  exact hint_eq

/-- **Weak step identity `\eqref{cpf20}`**: summing `\eqref{cpf1}`, `\eqref{cpf2}`, and
`\eqref{cpf2a}` eliminates the chemical-potential and auxiliary-variable couplings. -/
theorem weak_step_identity_cpf20
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    -Δt * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ⟪TauCeti.PDE.velocityValFun
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
            W1p.gradient (extrapOpSeq θ μ n) x⟫_ℝ) +
      Δt * M * ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 +
      lam * (LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ (n + 1)), W1p.gradient (φ n)] -
        LinearMultistep.gNormSq (matG2 θ ν ε)
          ![W1p.gradient (φ n), W1p.gradient (φ (n - 1))] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2)) +
      (lam * η ^ 2 / 2) *
        (LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1), q n] -
          LinearMultistep.gNormSq (matG2 θ ν ε) ![q n, q (n - 1)] +
          (1 / 4 : ℝ) * (coeffF θ ν ε *
            ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2)) = 0 := by
  have h1 := weak_step_identity_cpf1 hs hΔt hn
  have h2 := weak_step_identity_cpf2 hs hν hn
  have h2a := weak_step_identity_cpf2a hs hΔt hν hη hn
  generalize ⟪W1p.value (bdfDiffSeq θ φ n), W1p.value (extrapOpSeq θ μ n)⟫_ℝ = aTerm at h1 h2
  generalize (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (extrapOpSeq θ φ n) x *
        ⟪TauCeti.PDE.velocityValFun
          (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
          W1p.gradient (extrapOpSeq θ μ n) x⟫_ℝ) = advTerm at h1 ⊢
  generalize ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 = diffTerm at h1 ⊢
  generalize (LinearMultistep.gNormSq (matG2 θ ν ε)
      ![W1p.gradient (φ (n + 1)), W1p.gradient (φ n)] -
    LinearMultistep.gNormSq (matG2 θ ν ε)
      ![W1p.gradient (φ n), W1p.gradient (φ (n - 1))] +
    (1 / 4 : ℝ) * (coeffF θ ν ε *
      ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
        W1p.gradient (φ (n - 1))‖ ^ 2)) = phiTerm at h2 ⊢
  generalize (LinearMultistep.gNormSq (matG2 θ ν ε) ![q (n + 1), q n] -
    LinearMultistep.gNormSq (matG2 θ ν ε) ![q n, q (n - 1)] +
    (1 / 4 : ℝ) * (coeffF θ ν ε *
      ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2)) = qTerm at h2a ⊢
  generalize (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (extrapOpSeq θ φ n) x *
        ((interpOpSeq θ ν ε q n :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x *
        W1p.value (bdfDiffSeq θ φ n) x) = cTerm at h2 h2a
  linarith

/-- Two-step velocity $G$-norm $\|[u_1, u_0]\|_G^2$ in $L^2(\Omega; \mathbb{R}^d)$ for weak
solenoidal velocity fields $u_0, u_1 \in V(\Omega)$. -/
def weakVelocityGNormSq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) : ℝ :=
  LinearMultistep.gNormSq (matG2 θ ν ε)
    ![TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω),
      TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)]

/-- Definitional unfolding of `weakVelocityGNormSq`. -/
theorem weakVelocityGNormSq_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    weakVelocityGNormSq θ ν ε u₀ u₁ =
      LinearMultistep.gNormSq (matG2 θ ν ε)
        ![TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω),
          TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)] := by rfl

/-- Squared $L^2(\Omega; \mathbb{R}^d)$ norm of the second temporal difference
$u_{n+1} - 2 u_n + u_{n-1}$ for weak solenoidal velocity fields $u_0, u_1, u_2 \in V(\Omega)$. -/
def weakVelocitySecondDiffNormSq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u₀ u₁ u₂ : TauCeti.PDE.solenoidalH10Submodule Ω) : ℝ :=
  ‖TauCeti.PDE.sobolevH10VecValueL (u₂ : TauCeti.PDE.SobolevH10Vec Ω) -
    (2 : ℝ) • TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω) +
    TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)‖ ^ 2

/-- Definitional unfolding of `weakVelocitySecondDiffNormSq`. -/
theorem weakVelocitySecondDiffNormSq_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u₀ u₁ u₂ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    weakVelocitySecondDiffNormSq u₀ u₁ u₂ =
      ‖TauCeti.PDE.sobolevH10VecValueL (u₂ : TauCeti.PDE.SobolevH10Vec Ω) -
        (2 : ℝ) • TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω) +
        TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)‖ ^ 2 := by rfl

/-- Squared $L^2(\Omega; \mathbb{R}^{d \times d})$ gradient norm
$\|\nabla \mathcal{J}_{n+\theta}^\epsilon(u)\|_{L^2}^2$ for weak solenoidal velocities. -/
def weakVelocityInterpGradNormSq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) : ℝ :=
  ‖TauCeti.PDE.sobolevH10VecGradL
    (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)‖ ^ 2

/-- Definitional unfolding of `weakVelocityInterpGradNormSq`. -/
theorem weakVelocityInterpGradNormSq_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) :
    weakVelocityInterpGradNormSq θ ν ε u n =
      ‖TauCeti.PDE.sobolevH10VecGradL
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)‖ ^ 2 := by rfl

/-- Weak surface-tension capillary power
$\int_\Omega \langle \mathcal{H}_{n+\theta}(\phi)\nabla\mathcal{H}_{n+\theta}(\mu),
\mathcal{J}_{n+\theta}^\epsilon(u)\rangle\,dx$ appearing in `\eqref{cpf20}` and `\eqref{cpf3}`. -/
def weakCapillaryPower {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (φ μ : ℕ → W1p volume Ω 2)
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ⟪W1p.value (extrapOpSeq θ φ n) x • W1p.gradient (extrapOpSeq θ μ n) x,
      TauCeti.PDE.velocityValFun
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x⟫_ℝ

/-- Definitional unfolding of `weakCapillaryPower`. -/
theorem weakCapillaryPower_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (φ μ : ℕ → W1p volume Ω 2)
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) :
    weakCapillaryPower θ ν ε φ μ u n =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.value (extrapOpSeq θ φ n) x • W1p.gradient (extrapOpSeq θ μ n) x,
          TauCeti.PDE.velocityValFun
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x⟫_ℝ := by rfl

private lemma weakInitialPairEnergyG_eq_add_weakVelocityGNormSq
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε lam η : ℝ) (φ₀ φ₁ : W1p volume Ω 2)
    (q₀ q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    weakInitialPairEnergyG θ ν ε lam η φ₀ φ₁ q₀ q₁ u₀ u₁ =
      lam * LinearMultistep.gNormSq (matG2 θ ν ε) ![W1p.gradient φ₁, W1p.gradient φ₀] +
        (lam * η ^ 2 / 2) * LinearMultistep.gNormSq (matG2 θ ν ε) ![q₁, q₀] +
        weakVelocityGNormSq θ ν ε u₀ u₁ := by
  rw [weakInitialPairEnergyG_def, weakVelocityGNormSq_def]

private lemma linearMap_inner_bdfDiff_interpOp_eq
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : V →ₗ[ℝ] H) (Δt θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (v : ℕ → V) (n : ℕ) :
    ⟪L ((1 / Δt) • bdfDiffSeq θ v n), L (interpOpSeq θ ν ε v n)⟫_ℝ =
      (1 / Δt) * (LinearMultistep.gNormSq (matG2 θ ν ε) ![L (v (n + 1)), L (v n)] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![L (v n), L (v (n - 1))] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ‖L (v (n + 1)) - (2 : ℝ) • L (v n) + L (v (n - 1))‖ ^ 2)) := by
  rw [map_smul, map_bdfDiffSeq, map_interpOpSeq, inner_smul_left, conj_trivial]
  exact congr_arg ((1 / Δt) * ·)
    (inner_bdfDiffSeq_interpOpSeq_eq θ hν ε (fun k ↦ L (v k)) n)

private def sobolevH10VecValueLinearMap (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.SobolevH10Vec Ω →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  toFun v := TauCeti.PDE.sobolevH10VecValueL v
  map_add' _ _ := PiLp.ext fun _ ↦ by simp only [map_add]
  map_smul' _ _ := PiLp.ext fun _ ↦ by simp only [map_smul, RingHom.id_apply]

private lemma velocityL2Form_bdfDiff_interpOp
    (Δt θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ)
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) :
    TauCeti.PDE.velocityL2Form Ω
        ((1 / Δt) • bdfDiffSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) =
      (1 / Δt) * (weakVelocityGNormSq θ ν ε (u n) (u (n + 1)) -
        weakVelocityGNormSq θ ν ε (u (n - 1)) (u n) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1)))) := by
  have h := linearMap_inner_bdfDiff_interpOp_eq
    (sobolevH10VecValueLinearMap Ω) Δt θ hν ε
    (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n
  rw [TauCeti.PDE.velocityL2Form_apply]
  exact h

private lemma velocityGradForm_self_eq (v : TauCeti.PDE.SobolevH10Vec Ω) :
    TauCeti.PDE.velocityGradForm Ω v v = ‖TauCeti.PDE.sobolevH10VecGradL v‖ ^ 2 := by
  rw [TauCeti.PDE.velocityGradForm_apply, real_inner_self_eq_norm_sq]

private lemma coe_interpOpSeq_solenoidal
    (θ ν ε : ℝ) (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) :
    ((interpOpSeq θ ν ε u n : TauCeti.PDE.solenoidalH10Submodule Ω) :
      TauCeti.PDE.SobolevH10Vec Ω) =
      interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n := by
  refine PiLp.ext fun i ↦ Subtype.ext ?_
  simp only [interpOpSeq_def, interpOp_def, Submodule.coe_add, SetLike.val_smul]

/-- Single-step discrete kinetic-energy increment and BDF2 numerical dissipation
$\|[u_{n+1}, u_n]\|_G^2 - \|[u_n, u_{n-1}]\|_G^2 +
\frac{1}{4} f(\theta, \nu, \epsilon) \|u_{n+1} - 2 u_n + u_{n-1}\|_{L^2}^2$
from `\eqref{cpf3}`. -/
def weakKineticStepDiff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) : ℝ :=
  weakVelocityGNormSq θ ν ε (u n) (u (n + 1)) -
    weakVelocityGNormSq θ ν ε (u (n - 1)) (u n) +
    (1 / 4 : ℝ) * (coeffF θ ν ε *
      weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1)))

/-- Definitional unfolding of `weakKineticStepDiff`. -/
theorem weakKineticStepDiff_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε : ℝ) (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω) (n : ℕ) :
    weakKineticStepDiff θ ν ε u n =
      weakVelocityGNormSq θ ν ε (u n) (u (n + 1)) -
        weakVelocityGNormSq θ ν ε (u (n - 1)) (u n) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) := by rfl

private lemma weak_momentum_tested_at_interp
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    TauCeti.PDE.velocityL2Form Ω
        ((1 / Δt) • bdfDiffSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) +
      TauCeti.PDE.temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3
        (extrapOpSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) +
      ν * TauCeti.PDE.velocityGradForm Ω
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) +
      weakCapillaryPower θ ν ε φ μ u n = 0 := by
  rw [IsChnsSchemeWeak_def] at hs
  have hstep := hs n hn
  rw [IsChnsSchemeStepWeak_def] at hstep
  have h3 := hstep.2.2.2 (interpOpSeq θ ν ε u n)
  let momTest : TauCeti.PDE.SobolevH10Vec Ω → ℝ := fun v ↦
    TauCeti.PDE.velocityL2Form Ω
        ((1 / Δt) • bdfDiffSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) v +
      TauCeti.PDE.temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3
        (extrapOpSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) v +
      ν * TauCeti.PDE.velocityGradForm Ω
        (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) v +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.value (extrapOpSeq θ φ n) x • W1p.gradient (extrapOpSeq θ μ n) x,
          TauCeti.PDE.velocityValFun v x⟫_ℝ)
  have hval := coe_interpOpSeq_solenoidal θ ν ε u n
  have heq : momTest ((interpOpSeq θ ν ε u n : TauCeti.PDE.solenoidalH10Submodule Ω) :
      TauCeti.PDE.SobolevH10Vec Ω) =
      momTest (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) :=
    congr_arg momTest hval
  change momTest ((interpOpSeq θ ν ε u n : TauCeti.PDE.solenoidalH10Submodule Ω) :
      TauCeti.PDE.SobolevH10Vec Ω) = 0 at h3
  rw [heq] at h3
  exact h3

private lemma combine_step3 {dt ν a b c d e gradU : ℝ} (hdt : dt ≠ 0)
    (hsum : a + b + ν * c + d = 0)
    (ha : a = (1 / dt) * e) (hb : b = 0) (hc : c = gradU) :
    e + dt * ν * gradU + dt * d = 0 := by
  subst ha hb hc
  rw [add_zero] at hsum
  have hmul := congr_arg (dt * ·) hsum
  rw [mul_zero] at hmul
  have hd : dt * ((1 / dt) * e) = e := by field_simp [hdt]
  linarith

/-- **Weak step identity `\eqref{cpf3}`**: testing the weak momentum equation `\eqref{CHNS3}` in
$V(\Omega) = \mathrm{solenoidalH10Submodule}\,\Omega$ with $v = \mathcal{J}_{n+\theta}^\epsilon(u)$
and using Temam skew-symmetry `temamTrilinearForm_self_eq_zero`. -/
theorem weak_step_identity_cpf3
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    weakKineticStepDiff θ ν ε u n +
      Δt * ν * weakVelocityInterpGradNormSq θ ν ε u n +
      Δt * weakCapillaryPower θ ν ε φ μ u n = 0 := by
  have h3 := weak_momentum_tested_at_interp hs hn
  have htemam : TauCeti.PDE.temamTrilinearForm
      (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3
      (extrapOpSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
      (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
      (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) = 0 :=
    TauCeti.PDE.temamTrilinearForm_self_eq_zero _ hd1 hd3 _ _
  have hgrad : TauCeti.PDE.velocityGradForm Ω
      (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
      (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) =
      weakVelocityInterpGradNormSq θ ν ε u n :=
    velocityGradForm_self_eq _
  have hl2 : TauCeti.PDE.velocityL2Form Ω
      ((1 / Δt) • bdfDiffSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
      (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) =
      (1 / Δt) * weakKineticStepDiff θ ν ε u n :=
    (velocityL2Form_bdfDiff_interpOp Δt θ hν ε u n).trans
      (congrArg ((1 / Δt) * ·) (weakKineticStepDiff_def θ ν ε u n).symm)
  exact combine_step3 hΔt h3 hl2 htemam hgrad

private lemma combine_step6
    {dt lam η M nu cf gφ1 gφ0 fφ gq1 gq0 fq gu1 gu0 fu adv diff gradU cap : ℝ}
    (h20 : -dt * adv + dt * M * diff + lam * (gφ1 - gφ0 + (1 / 4 : ℝ) * (cf * fφ)) +
      (lam * η ^ 2 / 2) * (gq1 - gq0 + (1 / 4 : ℝ) * (cf * fq)) = 0)
    (h3 : (gu1 - gu0 + (1 / 4 : ℝ) * (cf * fu)) + dt * nu * gradU + dt * cap = 0)
    (hcap : cap = adv) :
    ((lam * gφ1 + (lam * η ^ 2 / 2) * gq1 + gu1) -
      (lam * gφ0 + (lam * η ^ 2 / 2) * gq0 + gu0)) +
      ((lam / 4) * (cf * fφ) + (lam * η ^ 2 / 8) * (cf * fq) +
        (1 / 4 : ℝ) * (cf * fu) + dt * nu * gradU + dt * M * diff) = 0 := by
  subst hcap
  linarith

/-- **Weak one-step energy identity `\eqref{cpf6}`**: summing `weak_step_identity_cpf20` and
`weak_step_identity_cpf3` cancels the surface-tension capillary power via
`integral_w1p_smul_grad_inner_velocity`. -/
theorem weak_step_identity_cpf6
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) {n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (weakInitialPairEnergyG θ ν ε lam η (φ n) (φ (n + 1)) (q n) (q (n + 1))
        (u n) (u (n + 1)) -
      weakInitialPairEnergyG θ ν ε lam η (φ (n - 1)) (φ n) (q (n - 1)) (q n)
        (u (n - 1)) (u n)) +
      ((lam / 4) * (coeffF θ ν ε *
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) +
        (lam * η ^ 2 / 8) * (coeffF θ ν ε *
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) +
        Δt * ν * weakVelocityInterpGradNormSq θ ν ε u n +
        Δt * M * ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2) = 0 := by
  have h20 := weak_step_identity_cpf20 hs hΔt hν hη hn
  have h3 := weak_step_identity_cpf3 hs hΔt hν hn
  rw [weakKineticStepDiff_def] at h3
  have hcap : weakCapillaryPower θ ν ε φ μ u n =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ⟪TauCeti.PDE.velocityValFun
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
            W1p.gradient (extrapOpSeq θ μ n) x⟫_ℝ :=
    (weakCapillaryPower_def θ ν ε φ μ u n).trans
      (integral_w1p_smul_grad_inner_velocity _ _ _)
  rw [weakInitialPairEnergyG_eq_add_weakVelocityGNormSq,
    weakInitialPairEnergyG_eq_add_weakVelocityGNormSq]
  exact combine_step6 h20 h3 hcap

end WeakStepIdentities

end Papers.arxiv_2608_26046

end
