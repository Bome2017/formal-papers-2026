module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2604_25722.Permeability
public import PaperLib.NumericalAnalysis.TimeIntegration.MemoryTheta
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Semi-Discrete FEM, Two-Level $\sigma$-Weighted Schemes, and Schur Elimination

Formalizes Section 4 of P. N. Vabishchevich (*"Computational homogenization of
unsteady flows in a periodic porous medium"*, `arXiv:2604.25722v1`): semi-discrete finite element
formulations, two-level $\sigma$-weighted time discretization, unconditional energy stability and
sharpness for $\sigma < 1/2$, Schur-complement elimination, and explicit $L^2$ auxiliary updates.

## Main declarations

- **Semi-discrete FEM**: `SatisfiesSemiDiscretePrimal`, `SatisfiesSemiDiscreteL2Aux`,
  `SatisfiesSemiDiscreteInit`, `SatisfiesSemiDiscreteL2System`,
  `SatisfiesClassicalHarmonicResidual`, `SatisfiesWeakHarmonicResidual`,
  `SatisfiesSemiDiscreteGradAux`, `SatisfiesSemiDiscreteGradSystem`,
  `satisfiesWeakHarmonicResidual_iff_gradAux`, `eq_zero_of_satisfiesSemiDiscreteInit`,
  `sobolevGradForm_self_eq_zero_of_satisfiesSemiDiscreteInit`, `semiDiscreteGradSystem_energy_le`.
- **Two-level scheme & stability**: `SatisfiesDiscreteTwoLevelInitPrimal`,
  `discreteTwoLevel_aux_elim`, `discreteTwoLevel_step_primal_expanded`,
  `discreteTwoLevel_step_aux_tested`, `discreteTwoLevel_step_energy_eq`,
  `discreteTwoLevel_step_dissipation_le`, `discreteTwoLevel_step_energy_le`,
  `discreteTwoLevel_apriori_estimate`, `discreteTwoLevel_apriori_estimate_of_cell`.
- **Schur elimination & $L^2$ update**: `discreteTwoLevel_schur_aux_next`,
  `discreteTwoLevel_schur_reduced_primal`, `discreteTwoLevel_schur_reduced_primal_backwardEuler`,
  `discreteTwoLevel_next_from_sigmaWeight`, `discreteTwoLevel_explicit_L2_inner_eq`,
  `discreteTwoLevel_explicit_L2_eq`.
- **Sharpness & counterexamples**: proved in `Papers.arxiv_2604_25722.DiscreteCounterexamples`.

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §4: `\eqref{4.1}`–`\eqref{4.3}`
  (`SatisfiesSemiDiscreteL2System`), `\eqref{4.4}`–`\eqref{4.6}`
  (`SatisfiesClassicalHarmonicResidual`, `SatisfiesWeakHarmonicResidual`,
  `SatisfiesSemiDiscreteGradSystem`), `\eqref{4.7}`–`\eqref{4.15}` and Theorem `\label{t-2}`
  (`discreteTwoLevel_aux_elim`, `discreteTwoLevel_step_energy_eq`,
  `discreteTwoLevel_apriori_estimate`), `\eqref{4.16}`–`\eqref{4.17}` and explicit $L^2$ update.

## Formalization Notes

In `arXiv:2604.25722v1` (`filtrMem.tex`), §4:
1. Equation `\eqref{4.11}` in Theorem `\label{t-2}` writes
   `((\widetilde{K}^m)^{-1} \nabla \bm{g}^{n+\sigma}, \nabla \bm{g}^{n+\sigma})` on the RHS
   instead of `((\widetilde{K}^m)^{-1} \bm{g}^{n+\sigma}, \bm{g}^{n+\sigma})`
   (repaired in `discreteTwoLevel_apriori_estimate`; counterexample in
   `DiscreteCounterexamples.lean`).
2. Equation `\eqref{4.17}` omits `\sigma` in `\sigma \tau / (1 + \sigma \lambda_k \tau)`, tests
   against `\nabla v^{n+\sigma}` instead of `\nabla z`, omits `\sum_{k=1}^m`, and uses
   `(1 - (1 - \sigma)\lambda_k \tau) / (1 + \sigma \lambda_k \tau)` instead of
   `1 / (1 + \sigma \lambda_k \tau)` (repaired in `discreteTwoLevel_schur_reduced_primal`;
   counterexample in `DiscreteCounterexamples.lean`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2604_25722

open Filter InnerProductSpace Matrix MeasureTheory NumericalAnalysis Set TopologicalSpace
open TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Semi-Discrete Finite Element Formulations and Energy Estimate -/

section SemiDiscreteFEM
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec

/-- Semi-discrete primal finite element equation on `Vh` over `[0, T]`. -/
def SatisfiesSemiDiscretePrimal (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (a : ℕ → Fin d → ℝ) (m : ℕ) (T : ℝ) (g : ℝ → L2V Ω) (v : ℝ → H1 Ω)
    (vk : ℕ → ℝ → H1 Ω) : Prop :=
  ∀ t ∈ Icc 0 T, v t ∈ Vh ∧ (∀ k ∈ Finset.range m, vk k t ∈ Vh) ∧ ∀ z ∈ Vh,
    sobolevGradForm Ω Ktilde (v t) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) z =
      sobolevForcingPairing Ω (g t) z

@[grind =] theorem satisfiesSemiDiscretePrimal_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {Ktilde : Mat} {a : ℕ → Fin d → ℝ} {m : ℕ} {T : ℝ} {g : ℝ → L2V Ω} {v : ℝ → H1 Ω}
    {vk : ℕ → ℝ → H1 Ω} :
    SatisfiesSemiDiscretePrimal Ω Vh Ktilde a m T g v vk ↔
      ∀ t ∈ Icc 0 T, v t ∈ Vh ∧ (∀ k ∈ Finset.range m, vk k t ∈ Vh) ∧ ∀ z ∈ Vh,
        sobolevGradForm Ω Ktilde (v t) z +
          ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) z =
          sobolevForcingPairing Ω (g t) z := Iff.rfl

/-- Semi-discrete $L^2(\Omega)$-projection auxiliary ODE equations on `Vh` over `[0, T]`. -/
def SatisfiesSemiDiscreteL2Aux (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (lam : ℕ → ℝ) (m : ℕ)
    (T : ℝ) (v : ℝ → H1 Ω) (vk : ℕ → ℝ → H1 Ω) : Prop :=
  ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (vk k) t ∧ ∀ zk ∈ Vh,
    ⟪TauCeti.W1p.value (deriv (vk k) t), TauCeti.W1p.value zk⟫_ℝ +
      lam k * ⟪TauCeti.W1p.value (vk k t), TauCeti.W1p.value zk⟫_ℝ -
      ⟪TauCeti.W1p.value (v t), TauCeti.W1p.value zk⟫_ℝ = 0

@[grind =] theorem satisfiesSemiDiscreteL2Aux_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {lam : ℕ → ℝ} {m : ℕ} {T : ℝ} {v : ℝ → H1 Ω} {vk : ℕ → ℝ → H1 Ω} :
    SatisfiesSemiDiscreteL2Aux Ω Vh lam m T v vk ↔
      ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (vk k) t ∧ ∀ zk ∈ Vh,
        ⟪TauCeti.W1p.value (deriv (vk k) t), TauCeti.W1p.value zk⟫_ℝ +
          lam k * ⟪TauCeti.W1p.value (vk k t), TauCeti.W1p.value zk⟫_ℝ -
          ⟪TauCeti.W1p.value (v t), TauCeti.W1p.value zk⟫_ℝ = 0 := Iff.rfl

/-- Weak $L^2(\Omega)$ zero initial condition on `Vh` for auxiliary memory modes. -/
def SatisfiesSemiDiscreteInit (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (m : ℕ)
    (vk0 : ℕ → H1 Ω) : Prop :=
  ∀ k ∈ Finset.range m, vk0 k ∈ Vh ∧ ∀ zk ∈ Vh,
    ⟪TauCeti.W1p.value (vk0 k), TauCeti.W1p.value zk⟫_ℝ = 0

@[grind =] theorem satisfiesSemiDiscreteInit_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)} {m : ℕ}
    {vk0 : ℕ → H1 Ω} :
    SatisfiesSemiDiscreteInit Ω Vh m vk0 ↔ ∀ k ∈ Finset.range m, vk0 k ∈ Vh ∧ ∀ zk ∈ Vh,
      ⟪TauCeti.W1p.value (vk0 k), TauCeti.W1p.value zk⟫_ℝ = 0 := Iff.rfl

/-- Complete semi-discrete $L^2$-projection finite element system on `Vh` over `[0, T]`. -/
def SatisfiesSemiDiscreteL2System (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ) (T : ℝ) (g : ℝ → L2V Ω) (v : ℝ → H1 Ω)
    (vk : ℕ → ℝ → H1 Ω) : Prop :=
  SatisfiesSemiDiscretePrimal Ω Vh Ktilde a m T g v vk ∧
    SatisfiesSemiDiscreteL2Aux Ω Vh lam m T v vk ∧
    SatisfiesSemiDiscreteInit Ω Vh m (fun k ↦ vk k 0)

@[grind =] theorem satisfiesSemiDiscreteL2System_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {Ktilde : Mat} {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m : ℕ} {T : ℝ} {g : ℝ → L2V Ω}
    {v : ℝ → H1 Ω} {vk : ℕ → ℝ → H1 Ω} :
    SatisfiesSemiDiscreteL2System Ω Vh Ktilde a lam m T g v vk ↔
      SatisfiesSemiDiscretePrimal Ω Vh Ktilde a m T g v vk ∧
        SatisfiesSemiDiscreteL2Aux Ω Vh lam m T v vk ∧
        SatisfiesSemiDiscreteInit Ω Vh m (fun k ↦ vk k 0) := Iff.rfl

/-- Classical homogeneous Neumann boundary value problem for the harmonic residual $r_k$ on
$\Omega$ with zero-mean normalization $(r_k, 1)_{L^2(\Omega)} = 0$. -/
def SatisfiesClassicalHarmonicResidual (Ω : Dom) (Dtilde : Mat) (ν : Euc → Euc)
    (r : Euc → ℝ) : Prop :=
  (∀ x ∈ (Ω : Set Euc), DifferentiableAt ℝ r x ∧
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (Dtilde *ᵥ (∇ r y).ofLp)) x ∧
    -pointwiseDiv (fun y ↦ WithLp.toLp 2 (Dtilde *ᵥ (∇ r y).ofLp)) x = 0) ∧
  (∀ x ∈ frontier (Ω : Set Euc), DifferentiableAt ℝ r x ∧
    ⟪WithLp.toLp 2 (Dtilde *ᵥ (∇ r x).ofLp), ν x⟫_ℝ = 0) ∧
  IntegrableOn r (Ω : Set Euc) volume ∧
  (∫ x in (Ω : Set Euc), r x) = 0

@[grind =] theorem satisfiesClassicalHarmonicResidual_iff {Ω : Dom} {Dtilde : Mat} {ν : Euc → Euc}
    {r : Euc → ℝ} :
    SatisfiesClassicalHarmonicResidual Ω Dtilde ν r ↔
      (∀ x ∈ (Ω : Set Euc), DifferentiableAt ℝ r x ∧
        DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (Dtilde *ᵥ (∇ r y).ofLp)) x ∧
        -pointwiseDiv (fun y ↦ WithLp.toLp 2 (Dtilde *ᵥ (∇ r y).ofLp)) x = 0) ∧
      (∀ x ∈ frontier (Ω : Set Euc), DifferentiableAt ℝ r x ∧
        ⟪WithLp.toLp 2 (Dtilde *ᵥ (∇ r x).ofLp), ν x⟫_ℝ = 0) ∧
      IntegrableOn r (Ω : Set Euc) volume ∧
      (∫ x in (Ω : Set Euc), r x) = 0 := Iff.rfl

/-- Weak Galerkin formulation $(\widetilde{D}^k \nabla r_k, \nabla z_k) = 0$ on `Vh` of the
harmonic-gradient residual boundary value problem. -/
def SatisfiesWeakHarmonicResidual (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (Dtilde : Mat)
    (r : H1 Ω) : Prop :=
  ∀ zk ∈ Vh, sobolevGradForm Ω Dtilde r zk = 0

@[grind =] theorem satisfiesWeakHarmonicResidual_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {Dtilde : Mat} {r : H1 Ω} :
    SatisfiesWeakHarmonicResidual Ω Vh Dtilde r ↔
      ∀ zk ∈ Vh, sobolevGradForm Ω Dtilde r zk = 0 := Iff.rfl

/-- Gradient-tested stabilized auxiliary ODE equations on `Vh` over `[0, T]`. -/
def SatisfiesSemiDiscreteGradAux (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (T : ℝ) (v : ℝ → H1 Ω) (vk : ℕ → ℝ → H1 Ω) : Prop :=
  ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (vk k) t ∧ ∀ zk ∈ Vh,
    sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (deriv (vk k) t) zk +
      lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (vk k t) zk -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (v t) zk = 0

@[grind =] theorem satisfiesSemiDiscreteGradAux_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m : ℕ} {T : ℝ} {v : ℝ → H1 Ω} {vk : ℕ → ℝ → H1 Ω} :
    SatisfiesSemiDiscreteGradAux Ω Vh a lam m T v vk ↔
      ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (vk k) t ∧ ∀ zk ∈ Vh,
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (deriv (vk k) t) zk +
          lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (vk k t) zk -
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (v t) zk = 0 := Iff.rfl

/-- Complete stabilized gradient-tested semi-discrete system on `Vh` over `[0, T]`. -/
def SatisfiesSemiDiscreteGradSystem (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ) (T : ℝ) (g : ℝ → L2V Ω) (v : ℝ → H1 Ω)
    (vk : ℕ → ℝ → H1 Ω) : Prop :=
  SatisfiesSemiDiscretePrimal Ω Vh Ktilde a m T g v vk ∧
    SatisfiesSemiDiscreteGradAux Ω Vh a lam m T v vk ∧
    SatisfiesSemiDiscreteInit Ω Vh m (fun k ↦ vk k 0)

@[grind =] theorem satisfiesSemiDiscreteGradSystem_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {Ktilde : Mat} {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m : ℕ} {T : ℝ} {g : ℝ → L2V Ω}
    {v : ℝ → H1 Ω} {vk : ℕ → ℝ → H1 Ω} :
    SatisfiesSemiDiscreteGradSystem Ω Vh Ktilde a lam m T g v vk ↔
      SatisfiesSemiDiscretePrimal Ω Vh Ktilde a m T g v vk ∧
        SatisfiesSemiDiscreteGradAux Ω Vh a lam m T v vk ∧
        SatisfiesSemiDiscreteInit Ω Vh m (fun k ↦ vk k 0) := Iff.rfl

/-- Equivalence between the weak harmonic-residual equation on `r = vk' + lam • vk - v` and the
stabilized gradient-tested semi-discrete auxiliary equation. -/
theorem satisfiesWeakHarmonicResidual_iff_gradAux {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (k : ℕ) (vk' vk v : H1 Ω) :
    SatisfiesWeakHarmonicResidual Ω Vh (scaledModalOuterMatrix a lam k) (vk' + lam k • vk - v) ↔
      ∀ zk ∈ Vh,
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k) vk' zk +
          lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k) vk zk -
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k) v zk = 0 := by
  rw [satisfiesWeakHarmonicResidual_iff]
  refine forall₂_congr fun zk _ ↦ ?_
  rw [sobolevGradForm_sub_left, sobolevGradForm_add_left, sobolevGradForm_smul_left]

/-- The weak $L^2(\Omega)$ initial condition on `Vh` implies $v_k(0) = 0$ in $H^1(\Omega)$. -/
theorem eq_zero_of_satisfiesSemiDiscreteInit {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)} {m : ℕ}
    {vk0 : ℕ → H1 Ω} (hinit : SatisfiesSemiDiscreteInit Ω Vh m vk0) {k : ℕ}
    (hk : k ∈ Finset.range m) : vk0 k = 0 :=
  eq_zero_of_forall_inner_value_eq_zero (hinit k hk).1 (hinit k hk).2

/-- The weak $L^2(\Omega)$ initial condition on `Vh` annihilates every gradient quadratic form of
$v_k(0)$. -/
theorem sobolevGradForm_self_eq_zero_of_satisfiesSemiDiscreteInit {Ω : Dom} (K : Mat)
    {Vh : Submodule ℝ (H1 Ω)} {m : ℕ} {vk0 : ℕ → H1 Ω}
    (hinit : SatisfiesSemiDiscreteInit Ω Vh m vk0) {k : ℕ} (hk : k ∈ Finset.range m) :
    sobolevGradForm Ω K (vk0 k) (vk0 k) = 0 :=
  sobolevGradForm_self_eq_zero_of_forall_inner_value_eq_zero K (hinit k hk).1 (hinit k hk).2

private lemma deriv_mem_of_isClosed_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf_mem : ∀ s ∈ Icc 0 T, f s ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hf_diff : DifferentiableAt ℝ f t) : deriv f t ∈ W := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf_diff.hasDerivAt
  by_cases htT : t < T
  · refine hW.mem_of_tendsto
      (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htT)] with h hh
    exact W.smul_mem h⁻¹ (W.sub_mem
      (hf_mem (t + h) ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩) (hf_mem t ht))
  · have ht_pos : 0 < t := lt_of_lt_of_le hT (le_of_not_gt htT)
    refine hW.mem_of_tendsto
      (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun _ h ↦ ne_of_lt h)) ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht_pos)] with h hh
    exact W.smul_mem h⁻¹ (W.sub_mem
      (hf_mem (t + h) ⟨by linarith [hh.1], by linarith [ht.2, hh.2]⟩) (hf_mem t ht))

/-- **Continuous-time semi-discrete Galerkin energy estimate** for the stabilized gradient-tested
system on a closed finite element subspace $V^h \subseteq H^1(\Omega)$. -/
theorem semiDiscreteGradSystem_energy_le {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    (hVh : IsClosed (Vh : Set (H1 Ω))) {Ktilde : Mat} (hKtilde : Ktilde.PosDef)
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ) (hlam : ∀ k ∈ Finset.range m, 0 < lam k)
    {T : ℝ} (hT : 0 ≤ T) {g : ℝ → L2V Ω} {v : ℝ → H1 Ω} {vk : ℕ → ℝ → H1 Ω}
    (hsys : SatisfiesSemiDiscreteGradSystem Ω Vh Ktilde a lam m T g v vk)
    (hint_v : IntervalIntegrable (fun t ↦ sobolevGradForm Ω Ktilde (v t) (v t)) volume 0 T)
    (hint_vk : ∀ k ∈ Finset.range m, IntervalIntegrable
      (fun t ↦ sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t)) volume 0 T)
    (hint_g : IntervalIntegrable (fun t ↦ domainL2QuadForm Ω Ktilde⁻¹ (g t)) volume 0 T) :
    (∫ t in (0 : ℝ)..T, sobolevGradForm Ω Ktilde (v t) (v t)) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k T) (vk k T) ≤
      ∫ t in (0 : ℝ)..T, domainL2QuadForm Ω Ktilde⁻¹ (g t) := by
  obtain ⟨hprimal, haux, hinit⟩ := hsys
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp only [intervalIntegral.integral_same, zero_add]
    have h0 : ∑ k ∈ Finset.range m,
        sobolevGradForm Ω (modalOuterMatrix a k) (vk k 0) (vk k 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        sobolevGradForm_self_eq_zero_of_satisfiesSemiDiscreteInit _ hinit hk
    linarith
  · have hv_mem : ∀ t ∈ Icc 0 T, v t ∈ Vh := fun t ht ↦ (hprimal t ht).1
    have hvk_mem : ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, vk k t ∈ Vh :=
      fun k hk t ht ↦ (hprimal t ht).2.1 k hk
    have hderiv_mem : ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, deriv (vk k) t ∈ Vh :=
      fun k hk t ht ↦ deriv_mem_of_isClosed_on_Icc hVh hTpos (hvk_mem k hk) ht (haux k hk t ht).1
    have helim : ∀ k ∈ Finset.range m, ∀ t ∈ Icc 0 T, ∀ z ∈ Vh,
        sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) z =
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (v t) z -
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (deriv (vk k) t) z := by
      intro k hk t ht z hz
      have hB : sobolevGradBilin Ω (modalOuterMatrix a k) =
          lam k • sobolevGradBilin Ω (scaledModalOuterMatrix a lam k) := by
        rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a (hlam k hk).ne',
          sobolevGradBilin_smul]
      have h := bilinear_aux_eq_sub_of_ode
        (B := fun _ ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
        (Btilde := fun _ ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k))
        (lam := lam) (k := k) hB ((haux k hk t ht).2 z hz)
      rw [sobolevGradBilin_apply, sobolevGradBilin_apply, sobolevGradForm_sub_left] at h
      exact h
    have hpt : ∀ t ∈ Icc 0 T,
        sobolevGradForm Ω Ktilde (v t) (v t) +
          ∑ k ∈ Finset.range m,
            2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t) ≤
          domainL2QuadForm Ω Ktilde⁻¹ (g t) := by
      intro t ht
      have hmode : ∀ k ∈ Finset.range m,
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
              (v t - deriv (vk k) t) (v t - deriv (vk k) t) +
            sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t) =
            sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (v t) := fun k hk ↦ by
        have h1 := helim k hk t ht (v t) (hv_mem t ht)
        have h2 := helim k hk t ht (deriv (vk k) t) (hderiv_mem k hk t ht)
        rw [sobolevGradForm_sub_right, sobolevGradForm_sub_left, sobolevGradForm_sub_left, h1, h2]
        ring
      have hnn : 0 ≤ ∑ k ∈ Finset.range m,
          sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
            (v t - deriv (vk k) t) (v t - deriv (vk k) t) :=
        Finset.sum_nonneg fun k hk ↦
          sobolevGradForm_self_nonneg Ω (posSemidef_scaledModalOuterMatrix a (hlam k hk).le) _
      have hp := (hprimal t ht).2.2 (v t) (hv_mem t ht)
      rw [← Finset.sum_congr rfl hmode, Finset.sum_add_distrib] at hp
      have hY := sobolevForcingPairing_le_half_add_inv hKtilde (g t) (v t)
      rw [← Finset.mul_sum]; linarith
    have hint_2vk : ∀ k ∈ Finset.range m,
        IntervalIntegrable
          (fun t ↦ 2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t))
          volume 0 T := fun k hk ↦ (hint_vk k hk).const_mul 2
    have hint_sum : IntervalIntegrable
        (fun t ↦ ∑ k ∈ Finset.range m,
          2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t))
        volume 0 T := by
      convert IntervalIntegrable.sum (Finset.range m) hint_2vk with t
      exact (Finset.sum_apply t (Finset.range m)
        (fun k s ↦ 2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k s) (deriv (vk k) s))).symm
    have hmono := intervalIntegral.integral_mono_on hT (hint_v.add hint_sum) hint_g hpt
    rw [intervalIntegral.integral_add hint_v hint_sum,
      intervalIntegral.integral_finsetSum hint_2vk] at hmono
    have hftc : ∀ k ∈ Finset.range m,
        (∫ t in (0 : ℝ)..T,
          2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t)) =
        sobolevGradForm Ω (modalOuterMatrix a k) (vk k T) (vk k T) := by
      intro k hk
      have hd_uIcc : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt (fun s ↦ sobolevGradForm Ω (modalOuterMatrix a k) (vk k s) (vk k s))
            (2 * sobolevGradForm Ω (modalOuterMatrix a k) (vk k t) (deriv (vk k) t)) t := by
        rw [Set.uIcc_of_le hT]
        exact fun t ht ↦ hasDerivAt_sobolevGradForm_self Ω (isSymm_modalOuterMatrix a k)
          (haux k hk t ht).1.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_uIcc (hint_2vk k hk),
        sobolevGradForm_self_eq_zero_of_satisfiesSemiDiscreteInit _ hinit hk, sub_zero]
    rwa [Finset.sum_congr rfl hftc] at hmono
end SemiDiscreteFEM

/-! ### 2. Two-Level $\sigma$-Weighted Time Discretization and Stability -/

section TwoLevelDiscreteScheme
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec

/-- Initial primal finite element equation $(\widetilde{K}^m \nabla v^0, \nabla z) =
(\bm{g}^0, \nabla z)$ for all $z \in V^h$. -/
def SatisfiesDiscreteTwoLevelInitPrimal (Ω : Dom) (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (g0 : L2V Ω) (v0 : H1 Ω) : Prop :=
  v0 ∈ Vh ∧ ∀ z ∈ Vh, sobolevGradForm Ω Ktilde v0 z = sobolevForcingPairing Ω g0 z

@[grind =] theorem satisfiesDiscreteTwoLevelInitPrimal_iff {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {Ktilde : Mat} {g0 : L2V Ω} {v0 : H1 Ω} :
    SatisfiesDiscreteTwoLevelInitPrimal Ω Vh Ktilde g0 v0 ↔
      v0 ∈ Vh ∧ ∀ z ∈ Vh, sobolevGradForm Ω Ktilde v0 z = sobolevForcingPairing Ω g0 z := Iff.rfl

/-- Auxiliary elimination identity at a single discrete step. -/
theorem discreteTwoLevel_aux_elim {Ω : Dom} (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} {k : ℕ}
    (hlam : lam k ≠ 0) (σ τ : ℝ) {v_curr v_next vk_curr vk_next zk : H1 Ω}
    (haux : sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        ((1 / τ) • (vk_next - vk_curr)) zk +
      lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ vk_curr vk_next) zk -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ vk_curr vk_next) zk =
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (sigmaWeight σ v_curr v_next) zk -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) ((1 / τ) • (vk_next - vk_curr)) zk := by
  have hB : sobolevGradBilin Ω (modalOuterMatrix a k) =
      lam k • sobolevGradBilin Ω (scaledModalOuterMatrix a lam k) := by
    rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a hlam, sobolevGradBilin_smul]
  have helim := bilinear_aux_eq_sub_of_ode (B := fun _ ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (Btilde := fun _ ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) (lam := lam) (k := k)
    hB haux
  rw [sobolevGradBilin_apply, sobolevGradBilin_apply, sobolevGradForm_sub_left] at helim
  exact helim

/-- Expanded single-step primal energy relation after eliminating the auxiliary modes. -/
theorem discreteTwoLevel_step_primal_expanded {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ) (hlam : ∀ k ∈ Finset.range m, lam k ≠ 0)
    (σ τ : ℝ) {v_curr v_next : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω} {g_sig : L2V Ω}
    (hv_curr : v_curr ∈ Vh) (hv_next : v_next ∈ Vh)
    (hprimal : ∀ z ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) z = sobolevForcingPairing Ω g_sig z)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) -
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        ((1 / τ) • (vk_next k - vk_curr k)) (sigmaWeight σ v_curr v_next) =
      sobolevForcingPairing Ω g_sig (sigmaWeight σ v_curr v_next) := by
  have hvsig : sigmaWeight σ v_curr v_next ∈ Vh :=
    Vh.add_mem (Vh.smul_mem _ hv_next) (Vh.smul_mem _ hv_curr)
  have hp := hprimal (sigmaWeight σ v_curr v_next) hvsig
  have hsub : ∀ k ∈ Finset.range m,
      sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ (vk_curr k) (vk_next k))
        (sigmaWeight σ v_curr v_next) =
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        ((1 / τ) • (vk_next k - vk_curr k)) (sigmaWeight σ v_curr v_next) :=
    fun k hk ↦ discreteTwoLevel_aux_elim a (hlam k hk) σ τ (haux k hk _ hvsig)
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib] at hp; linarith

/-- Single-step auxiliary equation tested against the discrete time difference quotient. -/
theorem discreteTwoLevel_step_aux_tested {Ω : Dom} (Vh : Submodule ℝ (H1 Ω))
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} {k : ℕ} (hlam : lam k ≠ 0) (σ τ : ℝ)
    {v_curr v_next vk_curr vk_next : H1 Ω} (hvk_curr : vk_curr ∈ Vh) (hvk_next : vk_next ∈ Vh)
    (haux : ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) ((1 / τ) • (vk_next - vk_curr)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ vk_curr vk_next) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ vk_curr vk_next)
        ((1 / τ) • (vk_next - vk_curr)) -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (sigmaWeight σ v_curr v_next)
        ((1 / τ) • (vk_next - vk_curr)) +
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) ((1 / τ) • (vk_next - vk_curr))
        ((1 / τ) • (vk_next - vk_curr)) = 0 := by
  have hd_mem : (1 / τ) • (vk_next - vk_curr) ∈ Vh :=
    Vh.smul_mem (1 / τ) (Vh.sub_mem hvk_next hvk_curr)
  linarith [discreteTwoLevel_aux_elim a hlam σ τ (haux _ hd_mem)]

private lemma sobolevGradForm_sub_self {Ω : Dom} (K : Mat) (x y : H1 Ω) :
    sobolevGradForm Ω K (x - y) (x - y) =
      sobolevGradForm Ω K x x - sobolevGradForm Ω K y x -
        (sobolevGradForm Ω K x y - sobolevGradForm Ω K y y) := by
  rw [sobolevGradForm_sub_right, sobolevGradForm_sub_left, sobolevGradForm_sub_left]

private lemma sigmaWeight_diffQuot_arith {σ τ aa bb ba : ℝ} (hτ : τ ≠ 0) :
    (1 / τ) * (σ * (bb - ba) + (1 - σ) * (ba - aa)) =
      (σ - 1 / 2) * τ * ((1 / τ) * ((1 / τ) * (bb - ba - (ba - aa)))) +
        (1 / (2 * τ)) * (bb - aa) := by
  field_simp [hτ]; ring

private lemma sobolevGradForm_sigmaWeight_diffQuot {Ω : Dom} {K : Mat} (hK : K.IsSymm)
    (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (a b : H1 Ω) :
    sobolevGradForm Ω K (sigmaWeight σ a b) ((1 / τ) • (b - a)) =
      (σ - 1 / 2) * τ * sobolevGradForm Ω K ((1 / τ) • (b - a)) ((1 / τ) • (b - a)) +
        (1 / (2 * τ)) * (sobolevGradForm Ω K b b - sobolevGradForm Ω K a a) := by
  rw [sigmaWeight_def, sobolevGradForm_smul_left, sobolevGradForm_smul_right,
    sobolevGradForm_smul_right, sobolevGradForm_add_left, sobolevGradForm_smul_left,
    sobolevGradForm_smul_left, sobolevGradForm_sub_right, sobolevGradForm_sub_right,
    sobolevGradForm_sub_right, sobolevGradForm_sub_left, sobolevGradForm_sub_left,
    sobolevGradForm_symm Ω hK a b]
  exact sigmaWeight_diffQuot_arith hτ

private lemma sigmaWeight_mem_submodule {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)} (σ : ℝ)
    {a b : H1 Ω} (ha : a ∈ Vh) (hb : b ∈ Vh) : sigmaWeight σ a b ∈ Vh :=
  Vh.add_mem (Vh.smul_mem σ hb) (Vh.smul_mem (1 - σ) ha)

private lemma discreteTwoLevel_mode_eq {Ω : Dom} (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} {k : ℕ}
    (hlam : lam k ≠ 0) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) {v_curr v_next vk_curr vk_next : H1 Ω}
    (haux_v : sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        ((1 / τ) • (vk_next - vk_curr)) (sigmaWeight σ v_curr v_next) +
      lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ vk_curr vk_next) (sigmaWeight σ v_curr v_next) -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) = 0)
    (haux_d : sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        ((1 / τ) • (vk_next - vk_curr)) ((1 / τ) • (vk_next - vk_curr)) +
      lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ vk_curr vk_next) ((1 / τ) • (vk_next - vk_curr)) -
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next) ((1 / τ) • (vk_next - vk_curr)) = 0) :
    sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next - vk_curr))
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next - vk_curr)) +
      (σ - 1 / 2) * τ * sobolevGradForm Ω (modalOuterMatrix a k)
        ((1 / τ) • (vk_next - vk_curr)) ((1 / τ) • (vk_next - vk_curr)) +
      (1 / (2 * τ)) * (sobolevGradForm Ω (modalOuterMatrix a k) vk_next vk_next -
        sobolevGradForm Ω (modalOuterMatrix a k) vk_curr vk_curr) =
      sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ vk_curr vk_next)
        (sigmaWeight σ v_curr v_next) := by
  have h1 := discreteTwoLevel_aux_elim a hlam σ τ haux_v
  have h2 := discreteTwoLevel_aux_elim a hlam σ τ haux_d
  have hdq := sobolevGradForm_sigmaWeight_diffQuot (isSymm_modalOuterMatrix a k)
    σ hτ vk_curr vk_next
  rw [sobolevGradForm_sub_self, add_assoc, ← hdq, h2, h1]
  exact sub_add_cancel _ _

/-- Exact single-step energy identity for the two-level $\sigma$-weighted discrete scheme. -/
theorem discreteTwoLevel_step_energy_eq {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) {Ktilde : Mat}
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ) (hlam : ∀ k ∈ Finset.range m, lam k ≠ 0)
    (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) {v_curr v_next : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω}
    {g_sig : L2V Ω} (hv_curr : v_curr ∈ Vh) (hv_next : v_next ∈ Vh)
    (hvk_curr : ∀ k ∈ Finset.range m, vk_curr k ∈ Vh)
    (hvk_next : ∀ k ∈ Finset.range m, vk_next k ∈ Vh)
    (hprimal : ∀ z ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) z = sobolevForcingPairing Ω g_sig z)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) +
      ∑ k ∈ Finset.range m, (σ - 1 / 2) * τ * sobolevGradForm Ω (modalOuterMatrix a k)
        ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) +
      (1 / (2 * τ)) * ∑ k ∈ Finset.range m,
        (sobolevGradForm Ω (modalOuterMatrix a k) (vk_next k) (vk_next k) -
          sobolevGradForm Ω (modalOuterMatrix a k) (vk_curr k) (vk_curr k)) =
      sobolevForcingPairing Ω g_sig (sigmaWeight σ v_curr v_next) := by
  have hvsig : sigmaWeight σ v_curr v_next ∈ Vh := sigmaWeight_mem_submodule σ hv_curr hv_next
  have hmode : ∀ k ∈ Finset.range m,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
          (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) +
        (σ - 1 / 2) * τ * sobolevGradForm Ω (modalOuterMatrix a k)
          ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) +
        (1 / (2 * τ)) * (sobolevGradForm Ω (modalOuterMatrix a k) (vk_next k) (vk_next k) -
          sobolevGradForm Ω (modalOuterMatrix a k) (vk_curr k) (vk_curr k)) =
        sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ (vk_curr k) (vk_next k))
          (sigmaWeight σ v_curr v_next) := fun k hk ↦
    discreteTwoLevel_mode_eq a (hlam k hk) σ hτ (haux k hk _ hvsig)
      (haux k hk _ (Vh.smul_mem _ (Vh.sub_mem (hvk_next k hk) (hvk_curr k hk))))
  have hp := hprimal _ hvsig
  rw [← Finset.sum_congr rfl hmode, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← add_assoc, ← add_assoc] at hp
  rw [Finset.mul_sum]
  exact hp

/-- Single-step dissipation inequality for the two-level $\sigma$-weighted discrete scheme. -/
theorem discreteTwoLevel_step_dissipation_le {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) {Ktilde : Mat}
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ) (hlam : ∀ k ∈ Finset.range m, 0 < lam k)
    (σ τ : ℝ) {v_curr v_next : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω} {g_sig : L2V Ω}
    (hv_curr : v_curr ∈ Vh) (hv_next : v_next ∈ Vh)
    (hvk_curr : ∀ k ∈ Finset.range m, vk_curr k ∈ Vh)
    (hvk_next : ∀ k ∈ Finset.range m, vk_next k ∈ Vh)
    (hprimal : ∀ z ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) z = sobolevForcingPairing Ω g_sig z)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) ((1 / τ) • (vk_next k - vk_curr k)) ≤
      sobolevForcingPairing Ω g_sig (sigmaWeight σ v_curr v_next) := by
  have hvsig : sigmaWeight σ v_curr v_next ∈ Vh :=
    Vh.add_mem (Vh.smul_mem _ hv_next) (Vh.smul_mem _ hv_curr)
  have hmode : ∀ k ∈ Finset.range m,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
        (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) +
      sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ (vk_curr k) (vk_next k))
        ((1 / τ) • (vk_next k - vk_curr k)) =
      sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ (vk_curr k) (vk_next k))
        (sigmaWeight σ v_curr v_next) := by
    intro k hk
    have hd : (1 / τ) • (vk_next k - vk_curr k) ∈ Vh :=
      Vh.smul_mem _ (Vh.sub_mem (hvk_next k hk) (hvk_curr k hk))
    have h1 := discreteTwoLevel_aux_elim a (hlam k hk).ne' σ τ (haux k hk _ hvsig)
    have h2 := discreteTwoLevel_aux_elim a (hlam k hk).ne' σ τ (haux k hk _ hd)
    rw [sobolevGradForm_sub_right, sobolevGradForm_sub_left, sobolevGradForm_sub_left, h1, h2]
    ring
  have hnn : 0 ≤ ∑ k ∈ Finset.range m, sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
      (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
      (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) :=
    Finset.sum_nonneg fun k hk ↦
      sobolevGradForm_self_nonneg Ω (posSemidef_scaledModalOuterMatrix a (hlam k hk).le) _
  have hp := hprimal _ hvsig
  rw [← Finset.sum_congr rfl hmode, Finset.sum_add_distrib] at hp
  linarith only [hp, hnn]

private lemma step_energy_arith {τ b0 d1 d2 dE rhs G : ℝ} (hτ : 0 < τ)
    (hid : b0 + d1 + d2 + (1 / (2 * τ)) * dE = rhs) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hY : rhs ≤ (1 / 2) * b0 + (1 / 2) * G) : τ * b0 + dE ≤ τ * G := by
  have hstep : b0 + (1 / (2 * τ)) * dE ≤ (1 / 2) * b0 + (1 / 2) * G := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 * τ)
  have h2τ : (2 * τ) * (1 / (2 * τ)) = 1 := mul_one_div_cancel (by positivity)
  have hL : 2 * τ * (b0 + (1 / (2 * τ)) * dE) = 2 * τ * b0 + dE := by linear_combination dE * h2τ
  have hR : 2 * τ * ((1 / 2) * b0 + (1 / 2) * G) = τ * b0 + τ * G := by ring
  rw [hL, hR] at hmul; linarith

/-- Single-step unconditional energy-dissipation inequality for `1 / 2 ≤ σ` and `0 < τ`. -/
theorem discreteTwoLevel_step_energy_le {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) {Ktilde : Mat}
    (hKtilde : Ktilde.PosDef) (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ)
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    {v_curr v_next : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω} {g_sig : L2V Ω}
    (hv_curr : v_curr ∈ Vh) (hv_next : v_next ∈ Vh)
    (hvk_curr : ∀ k ∈ Finset.range m, vk_curr k ∈ Vh)
    (hvk_next : ∀ k ∈ Finset.range m, vk_next k ∈ Vh)
    (hprimal : ∀ z ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) z = sobolevForcingPairing Ω g_sig z)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    τ * sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      (∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk_next k) (vk_next k) -
        ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk_curr k) (vk_curr k)) ≤
      τ * domainL2QuadForm Ω Ktilde⁻¹ g_sig := by
  have hid := discreteTwoLevel_step_energy_eq Vh a m (fun k hk ↦ (hlam k hk).ne') σ hτ.ne'
    hv_curr hv_next hvk_curr hvk_next hprimal haux
  rw [Finset.sum_sub_distrib] at hid
  have hd1 := Finset.sum_nonneg fun k hk ↦
    sobolevGradForm_self_nonneg Ω (posSemidef_scaledModalOuterMatrix a (hlam k hk).le)
      (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
  have hd2 : 0 ≤ ∑ k ∈ Finset.range m, (σ - 1 / 2) * τ * sobolevGradForm Ω (modalOuterMatrix a k)
      ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by linarith) hτ.le)
      (sobolevGradForm_self_nonneg Ω (posSemidef_modalOuterMatrix a k) _)
  have hY := sobolevForcingPairing_le_half_add_inv hKtilde g_sig (sigmaWeight σ v_curr v_next)
  exact step_energy_arith hτ hid hd1 hd2 hY

/-- **Repaired multi-step unconditional stability estimate** for the two-level $\sigma$-weighted
finite element scheme with `1 / 2 ≤ σ`, `0 < τ`, and `Ktilde.PosDef`. -/
theorem discreteTwoLevel_apriori_estimate {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) {Ktilde : Mat}
    (hKtilde : Ktilde.PosDef) (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m N : ℕ) {σ τ : ℝ}
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) (hlam : ∀ k ∈ Finset.range m, 0 < lam k)
    {v : ℕ → H1 Ω} {vk : ℕ → ℕ → H1 Ω} {g_sig : ℕ → L2V Ω}
    (hv : ∀ n ≤ N, v n ∈ Vh) (hvk : ∀ k ∈ Finset.range m, ∀ n ≤ N, vk k n ∈ Vh)
    (hprimal : ∀ n < N, ∀ z ∈ Vh,
      sobolevGradForm Ω Ktilde (sigmaWeight σ (v n) (v (n + 1))) z +
        ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
          (sigmaWeight σ (vk k n) (vk k (n + 1))) z = sobolevForcingPairing Ω (g_sig n) z)
    (haux : ∀ k ∈ Finset.range m, ∀ n < N, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk k (n + 1) - vk k n)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk k n) (vk k (n + 1))) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (v n) (v (n + 1))) zk = 0)
    (hinit : ∀ k < m, ∀ zk ∈ Vh, ⟪TauCeti.W1p.value (vk k 0), TauCeti.W1p.value zk⟫_ℝ = 0) :
    τ * ∑ n ∈ Finset.range N, sobolevGradForm Ω Ktilde
        (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k N) (vk k N) ≤
      τ * ∑ n ∈ Finset.range N, domainL2QuadForm Ω Ktilde⁻¹ (g_sig n) := by
  have hstep : ∀ n ∈ Finset.range N,
      τ * sobolevGradForm Ω Ktilde (sigmaWeight σ (v n) (v (n + 1)))
          (sigmaWeight σ (v n) (v (n + 1))) +
        (∑ k ∈ Finset.range m,
            sobolevGradForm Ω (modalOuterMatrix a k) (vk k (n + 1)) (vk k (n + 1)) -
          ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k n) (vk k n)) ≤
        τ * domainL2QuadForm Ω Ktilde⁻¹ (g_sig n) := fun n hn ↦ by
    have hn' := Finset.mem_range.mp hn
    exact discreteTwoLevel_step_energy_le Vh hKtilde a m hlam hσ hτ
      (hv n hn'.le) (hv (n + 1) hn')
      (fun k hk ↦ hvk k hk n hn'.le) (fun k hk ↦ hvk k hk (n + 1) hn')
      (hprimal n hn') (fun k hk ↦ haux k hk n hn')
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun n ↦
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k n) (vk k n))] at hsum
  have h0 : ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk k 0) (vk k 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      sobolevGradForm_self_eq_zero_of_forall_inner_value_eq_zero _
        (hvk k hk 0 (Nat.zero_le N)) (hinit k (Finset.mem_range.mp hk))
  rw [h0, sub_zero] at hsum; exact hsum

/-- Cell-homogenized specialization of `discreteTwoLevel_apriori_estimate` using
`cellResidualPermeability` and `cellModalCoeff` on a well-formed periodic porous cell. -/
theorem discreteTwoLevel_apriori_estimate_of_cell {Ω : Dom} (Vh : Submodule ℝ (H1 Ω))
    {c : PeriodicPorousCell d} (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) {lam : ℕ → ℝ}
    (m N : ℕ) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (hKtilde : (cellResidualPermeability c hc φ lam m).PosDef)
    {v : ℕ → H1 Ω} {vk : ℕ → ℕ → H1 Ω} {g_sig : ℕ → L2V Ω}
    (hv : ∀ n ≤ N, v n ∈ Vh) (hvk : ∀ k ∈ Finset.range m, ∀ n ≤ N, vk k n ∈ Vh)
    (hprimal : ∀ n < N, ∀ z ∈ Vh,
      sobolevGradForm Ω (cellResidualPermeability c hc φ lam m)
          (sigmaWeight σ (v n) (v (n + 1))) z +
        ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix (cellModalCoeff c hc φ) k)
          (sigmaWeight σ (vk k n) (vk k (n + 1))) z = sobolevForcingPairing Ω (g_sig n) z)
    (haux : ∀ k ∈ Finset.range m, ∀ n < N, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix (cellModalCoeff c hc φ) lam k)
          ((1 / τ) • (vk k (n + 1) - vk k n)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix (cellModalCoeff c hc φ) lam k)
          (sigmaWeight σ (vk k n) (vk k (n + 1))) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix (cellModalCoeff c hc φ) lam k)
          (sigmaWeight σ (v n) (v (n + 1))) zk = 0)
    (hinit : ∀ k < m, ∀ zk ∈ Vh, ⟪TauCeti.W1p.value (vk k 0), TauCeti.W1p.value zk⟫_ℝ = 0) :
    τ * ∑ n ∈ Finset.range N, sobolevGradForm Ω (cellResidualPermeability c hc φ lam m)
        (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
      ∑ k ∈ Finset.range m,
        sobolevGradForm Ω (modalOuterMatrix (cellModalCoeff c hc φ) k) (vk k N) (vk k N) ≤
      τ * ∑ n ∈ Finset.range N,
        domainL2QuadForm Ω (cellResidualPermeability c hc φ lam m)⁻¹ (g_sig n) :=
  discreteTwoLevel_apriori_estimate Vh hKtilde (cellModalCoeff c hc φ) m N hσ hτ
    (fun k _ ↦ lt_of_lt_of_le hlam₀ (hmono (Nat.zero_le k))) hv hvk hprimal haux hinit
end TwoLevelDiscreteScheme

/-! ### 3. Schur-Complement Elimination and Explicit $L^2$ Auxiliary Update -/

section SchurAndExplicitUpdate
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec

/-- Schur-complement auxiliary update formula solving for $(D^k \nabla v_k^{n+1}, \nabla z)$. -/
theorem discreteTwoLevel_schur_aux_next {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) (a : ℕ → Fin d → ℝ)
    {lam : ℕ → ℝ} {k : ℕ} (hlam : lam k ≠ 0) {σ τ : ℝ} (hτ : τ ≠ 0)
    (hden : 1 + σ * lam k * τ ≠ 0) {v_curr v_next vk_curr vk_next z : H1 Ω} (hz : z ∈ Vh)
    (haux : ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) ((1 / τ) • (vk_next - vk_curr)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ vk_curr vk_next) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω (modalOuterMatrix a k) vk_next z =
      (τ / (1 + σ * lam k * τ)) *
        sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ v_curr v_next) z +
      ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) *
        sobolevGradForm Ω (modalOuterMatrix a k) vk_curr z := by
  have hB : sobolevGradBilin Ω (modalOuterMatrix a k) =
      lam k • sobolevGradBilin Ω (scaledModalOuterMatrix a lam k) := by
    rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a hlam, sobolevGradBilin_smul]
  exact schur_aux_next_eq (B := fun _ ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (Btilde := fun _ ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) hτ hB hden (haux z hz)

/-- Repaired Schur-complement reduced primal equation eliminating $v_k^{n+1}$ at arbitrary
$\sigma$. -/
theorem discreteTwoLevel_schur_reduced_primal {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) (Ktilde : Mat)
    (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ) (hlam : ∀ k ∈ Finset.range m, lam k ≠ 0)
    {σ τ : ℝ} (hτ : τ ≠ 0) (hden : ∀ k ∈ Finset.range m, 1 + σ * lam k * τ ≠ 0)
    {v_curr v_next z : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω} {g_sig : L2V Ω} (hz : z ∈ Vh)
    (hprimal : ∀ w ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) w +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight σ (vk_curr k) (vk_next k)) w = sobolevForcingPairing Ω g_sig w)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight σ v_curr v_next) zk = 0) :
    sobolevGradForm Ω Ktilde (sigmaWeight σ v_curr v_next) z +
      ∑ k ∈ Finset.range m, (σ * τ / (1 + σ * lam k * τ)) *
        sobolevGradForm Ω (modalOuterMatrix a k) (sigmaWeight σ v_curr v_next) z =
      sobolevForcingPairing Ω g_sig z -
        ∑ k ∈ Finset.range m, (1 / (1 + σ * lam k * τ)) *
          sobolevGradForm Ω (modalOuterMatrix a k) (vk_curr k) z := by
  have hB : ∀ k ∈ Finset.range m, sobolevGradBilin Ω (modalOuterMatrix a k) =
      lam k • sobolevGradBilin Ω (scaledModalOuterMatrix a lam k) := fun k hk ↦ by
    rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a (hlam k hk), sobolevGradBilin_smul]
  exact schur_reduced_primal_eq (sobolevGradBilin Ω Ktilde)
    (fun k ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (fun k ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) lam m hτ hB hden
    (hprimal z hz) (fun k hk ↦ haux k hk z hz)

/-- Backward-Euler ($\sigma = 1$) specialization of the Schur-reduced primal equation. -/
theorem discreteTwoLevel_schur_reduced_primal_backwardEuler {Ω : Dom} (Vh : Submodule ℝ (H1 Ω))
    (Ktilde : Mat) (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} (m : ℕ)
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) {τ : ℝ} (hτ : 0 < τ)
    {v_curr v_next z : H1 Ω} {vk_curr vk_next : ℕ → H1 Ω} {g_sig : L2V Ω} (hz : z ∈ Vh)
    (hprimal : ∀ w ∈ Vh, sobolevGradForm Ω Ktilde (sigmaWeight 1 v_curr v_next) w +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k)
        (sigmaWeight 1 (vk_curr k) (vk_next k)) w = sobolevForcingPairing Ω g_sig w)
    (haux : ∀ k ∈ Finset.range m, ∀ zk ∈ Vh,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          ((1 / τ) • (vk_next k - vk_curr k)) zk +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight 1 (vk_curr k) (vk_next k)) zk -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k)
          (sigmaWeight 1 v_curr v_next) zk = 0) :
    sobolevGradForm Ω Ktilde v_next z +
      ∑ k ∈ Finset.range m, (τ / (1 + lam k * τ)) *
        sobolevGradForm Ω (modalOuterMatrix a k) v_next z =
      sobolevForcingPairing Ω g_sig z -
        ∑ k ∈ Finset.range m, (1 / (1 + lam k * τ)) *
          sobolevGradForm Ω (modalOuterMatrix a k) (vk_curr k) z := by
  have hB : ∀ k ∈ Finset.range m, sobolevGradBilin Ω (modalOuterMatrix a k) =
      lam k • sobolevGradBilin Ω (scaledModalOuterMatrix a lam k) := fun k hk ↦ by
    rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a (hlam k hk).ne', sobolevGradBilin_smul]
  have hp1 : sobolevGradForm Ω Ktilde v_next z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (vk_next k) z =
      sobolevForcingPairing Ω g_sig z := by simpa only [sigmaWeight_one] using hprimal z hz
  have ha1 : ∀ k ∈ Finset.range m,
      sobolevGradForm Ω (scaledModalOuterMatrix a lam k) ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (vk_next k) z -
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k) v_next z = 0 := fun k hk ↦ by
    simpa only [sigmaWeight_one] using haux k hk z hz
  exact schur_reduced_primal_backwardEuler_eq (sobolevGradBilin Ω Ktilde)
    (fun k ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (fun k ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) lam m hτ hlam hB hp1 ha1

/-- Recovery of the next-level solution $v^{n+1}$ from $v^{n+\sigma}$ and $v^n$ when
$\sigma \ne 0$. -/
theorem discreteTwoLevel_next_from_sigmaWeight {Ω : Dom} {σ : ℝ} (hσ : σ ≠ 0)
    (v_curr v_next : H1 Ω) :
    v_next = (1 / σ) • (sigmaWeight σ v_curr v_next - (1 - σ) • v_curr) :=
  eq_of_sigmaWeight hσ v_curr v_next

/-- Weak $L^2(\Omega)$ explicit auxiliary update formula at a fixed test function $z$. -/
theorem discreteTwoLevel_explicit_L2_inner_eq {Ω : Dom} {lam : ℕ → ℝ} {k : ℕ} {σ τ : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + σ * lam k * τ ≠ 0) {v_curr v_next vk_curr vk_next z : H1 Ω}
    (haux : (1 / τ) * ⟪TauCeti.W1p.value (vk_next - vk_curr), TauCeti.W1p.value z⟫_ℝ +
      lam k * ⟪TauCeti.W1p.value (sigmaWeight σ vk_curr vk_next), TauCeti.W1p.value z⟫_ℝ -
      ⟪TauCeti.W1p.value (sigmaWeight σ v_curr v_next), TauCeti.W1p.value z⟫_ℝ = 0) :
    ⟪TauCeti.W1p.value vk_next, TauCeti.W1p.value z⟫_ℝ =
      (τ / (1 + σ * lam k * τ)) *
        ⟪TauCeti.W1p.value (sigmaWeight σ v_curr v_next), TauCeti.W1p.value z⟫_ℝ +
      ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) *
        ⟪TauCeti.W1p.value vk_curr, TauCeti.W1p.value z⟫_ℝ := by
  have hsub : TauCeti.W1p.value (vk_next - vk_curr) =
      TauCeti.W1p.value vk_next - TauCeti.W1p.value vk_curr := by
    simp only [← TauCeti.W1p.valueL_apply, map_sub]
  have hsig : TauCeti.W1p.value (sigmaWeight σ vk_curr vk_next) =
      sigmaWeight σ (TauCeti.W1p.value vk_curr) (TauCeti.W1p.value vk_next) := by
    simpa only [TauCeti.W1p.valueL_apply] using
      map_sigmaWeight (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) σ vk_curr vk_next
  rw [hsub, hsig] at haux; exact inner_schur_aux_next_eq hτ hden haux

/-- Strong $H^1(\Omega)$ vector equality for the explicit $L^2(\Omega)$ auxiliary update on `Vh`. -/
theorem discreteTwoLevel_explicit_L2_eq {Ω : Dom} (Vh : Submodule ℝ (H1 Ω)) {lam : ℕ → ℝ} {k : ℕ}
    {σ τ : ℝ} (hτ : τ ≠ 0) (hden : 1 + σ * lam k * τ ≠ 0) {v_curr v_next vk_curr vk_next : H1 Ω}
    (hv_curr : v_curr ∈ Vh) (hv_next : v_next ∈ Vh) (hvk_curr : vk_curr ∈ Vh)
    (hvk_next : vk_next ∈ Vh)
    (haux : ∀ z ∈ Vh,
      (1 / τ) * ⟪TauCeti.W1p.value (vk_next - vk_curr), TauCeti.W1p.value z⟫_ℝ +
        lam k * ⟪TauCeti.W1p.value (sigmaWeight σ vk_curr vk_next), TauCeti.W1p.value z⟫_ℝ -
        ⟪TauCeti.W1p.value (sigmaWeight σ v_curr v_next), TauCeti.W1p.value z⟫_ℝ = 0) :
    vk_next = (τ / (1 + σ * lam k * τ)) • sigmaWeight σ v_curr v_next +
      ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) • vk_curr := by
  let valMap : H1 Ω →ₗ[ℝ] DomainL2Scalar Ω :=
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
  let W : Submodule ℝ (DomainL2Scalar Ω) := Vh.map valMap
  have hvsig_mem : sigmaWeight σ v_curr v_next ∈ Vh :=
    Vh.add_mem (Vh.smul_mem _ hv_next) (Vh.smul_mem _ hv_curr)
  have hval : TauCeti.W1p.value vk_next =
      (τ / (1 + σ * lam k * τ)) • TauCeti.W1p.value (sigmaWeight σ v_curr v_next) +
      ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) • TauCeti.W1p.value vk_curr := by
    refine eq_schur_aux_next_of_forall_inner W hτ hden
      ⟨vk_curr, hvk_curr, TauCeti.W1p.valueL_apply vk_curr⟩
      ⟨vk_next, hvk_next, TauCeti.W1p.valueL_apply vk_next⟩
      ⟨sigmaWeight σ v_curr v_next, hvsig_mem, TauCeti.W1p.valueL_apply _⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hhz := haux z hz
    have hsub : TauCeti.W1p.value (vk_next - vk_curr) =
        TauCeti.W1p.value vk_next - TauCeti.W1p.value vk_curr := by
      simp only [← TauCeti.W1p.valueL_apply, map_sub]
    have hsig : TauCeti.W1p.value (sigmaWeight σ vk_curr vk_next) =
        sigmaWeight σ (TauCeti.W1p.value vk_curr) (TauCeti.W1p.value vk_next) := by
      simpa only [TauCeti.W1p.valueL_apply] using
        map_sigmaWeight (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) σ vk_curr vk_next
    have hval_z : valMap z = TauCeti.W1p.value z := TauCeti.W1p.valueL_apply z
    rw [hval_z, ← hsub, ← hsig]; exact hhz
  apply TauCeti.W1p.ext_value
  simpa only [← TauCeti.W1p.valueL_apply, map_add, map_smul] using hval
end SchurAndExplicitUpdate

end Papers.arxiv_2604_25722
