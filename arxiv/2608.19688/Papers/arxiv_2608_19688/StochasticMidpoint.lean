module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_19688.DiscreteIntegrators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Stochastic and Parameter-Dependent Forced Hamiltonian Midpoint Integrators

Formalization of the midpoint integrators and IFT flow factorization in Section 5.2 of
`arXiv:2608.19688v1` under standard Lean axioms (`StochasticWienerStratonovich` builds the
canonical `[0, ∞)` Wiener process and multiple Stratonovich integrals Eq. 5.8 on top):
1. Stochastic (`IsStochasticMidpointStep`, Eq. 5.3) and parameter-dependent (`IsParamMidpointStep`,
   Eq. 5.5) implicit midpoint methods (`combinedMidpointHamiltonian`, `combinedMidpointForce`).
2. Variational integrator structure (Eqs. 5.4, 5.6): discrete midpoint Lagrangians/forces
   (`paramMidpointDiscreteLagrangian`, `paramMidpointDiscreteForceMinus`,
   `paramMidpointDiscreteForcePlus`, and stochastic counterparts) and exact `↔` equivalence with
   `IsLagrangeDAlembertIntegratorStep` (`isLagrangeDAlembertIntegratorStep_paramMidpoint_iff`,
   `isLagrangeDAlembertIntegratorStep_stochMidpoint_iff`).
3. Contraction-selected midpoint map (`paramMidpointMap`), uniform local existence, uniqueness,
   and joint $C^{r+1}$ regularity (`exists_isOpen_contDiffOn_paramMidpointMap`), and stochastic flow
   factorization (Eq. 5.7, `stochMidpointFlow_eq_paramMidpointMap`).

## Main declarations

- `combinedMidpointHamiltonian`, `combinedMidpointForce`, `phaseMidpoint`, `IsParamMidpointStep`,
  `isParamMidpointStep_iff`, `isParamMidpointStep_iff_combined`, `wienerIncrement`,
  `IsStochasticMidpointStep`, `isStochasticMidpointStep_iff`, `paramMidpointDiscreteLagrangian`,
  `paramMidpointDiscreteForceMinus`, `paramMidpointDiscreteForcePlus`,
  `stochMidpointDiscreteLagrangian`, `stochMidpointDiscreteForceMinus`,
  `stochMidpointDiscreteForcePlus`, `isLagrangeDAlembertIntegratorStep_paramMidpoint_iff`,
  `isLagrangeDAlembertIntegratorStep_stochMidpoint_iff`, `paramMidpointStepOp`, `paramMidpointMap`,
  `paramMidpointMap_zero`, `exists_isOpen_contDiffOn_paramMidpointMap`, `stochMidpointFlow`,
  `stochMidpointFlow_eq_paramMidpointMap`, `isStochasticMidpointStep_stochMidpointFlow`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`, Section 5.2):
- `\label{eq: Stochastic dissipative Hamiltonian system}` (Eq. 5.2): `combinedMidpointHamiltonian`,
  `combinedMidpointForce`.
- `\label{eq:Stochastic midpoint method}` (Eq. 5.3) &
  `\label{eq:Parameter-dependent midpoint method}` (Eq. 5.5): `phaseMidpoint`,
  `IsParamMidpointStep`, `wienerIncrement`, `IsStochasticMidpointStep`.
- `\label{eq: Discrete Lagrangian and forces for the stochastic midpoint method}` (Eq. 5.4) &
  `\label{eq: Discrete Lagrangian and forces for the parameter-dependent midpoint method}`
  (Eq. 5.6): `paramMidpointDiscreteLagrangian`, `paramMidpointDiscreteForceMinus`,
  `paramMidpointDiscreteForcePlus`, `stochMidpointDiscreteLagrangian`,
  `stochMidpointDiscreteForceMinus`, `stochMidpointDiscreteForcePlus`,
  `isLagrangeDAlembertIntegratorStep_paramMidpoint_iff`,
  `isLagrangeDAlembertIntegratorStep_stochMidpoint_iff`.
- `\label{eq: Stochastic flow as a parameter-dependent flow}` (Eq. 5.7): `paramMidpointMap`,
  `exists_isOpen_contDiffOn_paramMidpointMap`, `stochMidpointFlow`,
  `stochMidpointFlow_eq_paramMidpointMap`.

## Formalization Notes

None.
-/
public section
noncomputable section
open scoped ContDiff InnerProductSpace Topology
namespace Papers.arxiv_2608_19688

/-! ### 1. Stochastic & Parameter-Dependent Implicit Midpoint Relations (Eqs. 5.2, 5.3, 5.5) -/

section MidpointRelations

/-- Combined step Hamiltonian `Δt * H₀ z + ∑ i, μ i * H_noise i z` for parameter `(Δt, μ)`. -/
@[expose] def combinedMidpointHamiltonian {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m) (z : PhaseSpace n) : ℝ :=
  Δt * H₀ z + ∑ i : Fin m, μ i * H_noise i z

theorem combinedMidpointHamiltonian_def {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m) (z : PhaseSpace n) :
    combinedMidpointHamiltonian H₀ H_noise Δt μ z =
      Δt * H₀ z + ∑ i : Fin m, μ i * H_noise i z := rfl

@[simp, grind =] theorem combinedMidpointHamiltonian_apply {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m) (z : PhaseSpace n) :
    combinedMidpointHamiltonian H₀ H_noise Δt μ z =
      Δt * H₀ z + ∑ i : Fin m, μ i * H_noise i z := rfl

theorem combinedMidpointHamiltonian_zero {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (z : PhaseSpace n) :
    combinedMidpointHamiltonian H₀ H_noise 0 0 z = 0 := by simp

/-- Combined step force `Δt • f₀ z + ∑ i, μ i • f_noise i z` for parameter `(Δt, μ)`. -/
@[expose] def combinedMidpointForce {n m : ℕ} (f₀ : PhaseSpace n → ConfigSpace n)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (Δt : ℝ) (μ : ConfigSpace m)
    (z : PhaseSpace n) : ConfigSpace n :=
  Δt • f₀ z + ∑ i : Fin m, μ i • f_noise i z

theorem combinedMidpointForce_def {n m : ℕ} (f₀ : PhaseSpace n → ConfigSpace n)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (Δt : ℝ) (μ : ConfigSpace m)
    (z : PhaseSpace n) :
    combinedMidpointForce f₀ f_noise Δt μ z =
      Δt • f₀ z + ∑ i : Fin m, μ i • f_noise i z := rfl

@[simp, grind =] theorem combinedMidpointForce_apply {n m : ℕ} (f₀ : PhaseSpace n → ConfigSpace n)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (Δt : ℝ) (μ : ConfigSpace m)
    (z : PhaseSpace n) :
    combinedMidpointForce f₀ f_noise Δt μ z =
      Δt • f₀ z + ∑ i : Fin m, μ i • f_noise i z := rfl

theorem combinedMidpointForce_zero {n m : ℕ} (f₀ : PhaseSpace n → ConfigSpace n)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (z : PhaseSpace n) :
    combinedMidpointForce f₀ f_noise 0 0 z = 0 := by simp

/-- Phase-space midpoint `((1 / 2) • (z₀.1 + z₁.1), (1 / 2) • (z₀.2 + z₁.2))`. -/
@[expose] def phaseMidpoint {n : ℕ} (z₀ z₁ : PhaseSpace n) : PhaseSpace n :=
  ((1 / 2 : ℝ) • (z₀.1 + z₁.1), (1 / 2 : ℝ) • (z₀.2 + z₁.2))

theorem phaseMidpoint_def {n : ℕ} (z₀ z₁ : PhaseSpace n) :
    phaseMidpoint z₀ z₁ = ((1 / 2 : ℝ) • (z₀.1 + z₁.1), (1 / 2 : ℝ) • (z₀.2 + z₁.2)) := rfl

@[simp, grind =] theorem phaseMidpoint_fst {n : ℕ} (z₀ z₁ : PhaseSpace n) :
    (phaseMidpoint z₀ z₁).1 = (1 / 2 : ℝ) • (z₀.1 + z₁.1) := rfl

@[simp, grind =] theorem phaseMidpoint_snd {n : ℕ} (z₀ z₁ : PhaseSpace n) :
    (phaseMidpoint z₀ z₁).2 = (1 / 2 : ℝ) • (z₀.2 + z₁.2) := rfl

@[simp, grind =] theorem phaseMidpoint_self {n : ℕ} (z : PhaseSpace n) :
    phaseMidpoint z z = z := by
  ext <;> simp [phaseMidpoint_def, ← two_smul ℝ]

private lemma gradVec_combined_comp {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} (Δt : ℝ) (μ : ConfigSpace m)
    {g : ConfigSpace n → PhaseSpace n} (x : ConfigSpace n) (hg : DifferentiableAt ℝ g x)
    (hH₀ : DifferentiableAt ℝ H₀ (g x))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) (g x)) :
    gradVec (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (g y)) x =
      Δt • gradVec (fun y ↦ H₀ (g y)) x +
        ∑ i : Fin m, μ i • gradVec (fun y ↦ H_noise i (g y)) x := by
  have hd₀ : DifferentiableAt ℝ (fun y ↦ H₀ (g y)) x :=
    (hH₀.hasFDerivAt.comp x hg.hasFDerivAt).differentiableAt
  have hdn : ∀ i : Fin m, DifferentiableAt ℝ (fun y ↦ H_noise i (g y)) x := fun i ↦
    ((hHn i).hasFDerivAt.comp x hg.hasFDerivAt).differentiableAt
  apply ext_inner_right ℝ; intro v
  rw [inner_gradVec_left, inner_add_left, inner_smul_left, inner_gradVec_left,
    sum_inner, RCLike.conj_to_real]
  have hf_sum : fderiv ℝ (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (g y)) x =
      Δt • fderiv ℝ (fun y ↦ H₀ (g y)) x +
        ∑ i : Fin m, μ i • fderiv ℝ (fun y ↦ H_noise i (g y)) x := by
    have h2 : fderiv ℝ (fun y ↦ ∑ i : Fin m, μ i * H_noise i (g y)) x =
        ∑ i : Fin m, μ i • fderiv ℝ (fun y ↦ H_noise i (g y)) x := by
      rw [fderiv_fun_sum fun i _ ↦ (hdn i).const_mul (μ i)]
      exact Finset.sum_congr rfl fun i _ ↦ fderiv_const_mul (hdn i) (μ i)
    change fderiv ℝ (fun y ↦ Δt * H₀ (g y) + ∑ i : Fin m, μ i * H_noise i (g y)) x = _
    rw [fderiv_fun_add (hd₀.const_mul Δt)
      (DifferentiableAt.fun_sum fun i _ ↦ (hdn i).const_mul (μ i)),
      fderiv_const_mul hd₀ Δt, h2]
  rw [hf_sum, add_apply, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, inner_smul_left, RCLike.conj_to_real, inner_gradVec_left, smul_eq_mul]

private lemma gradVec_combined_snd {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} (Δt : ℝ) (μ : ConfigSpace m) (qc pc : ConfigSpace n)
    (hH₀ : DifferentiableAt ℝ H₀ (qc, pc))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) (qc, pc)) :
    gradVec (fun p ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (qc, p)) pc =
      Δt • gradVec (fun p ↦ H₀ (qc, p)) pc +
        ∑ i : Fin m, μ i • gradVec (fun p ↦ H_noise i (qc, p)) pc :=
  gradVec_combined_comp Δt μ pc
    ((hasFDerivAt_const qc pc).prodMk (hasFDerivAt_id pc)).differentiableAt hH₀ hHn

private lemma gradVec_combined_fst {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} (Δt : ℝ) (μ : ConfigSpace m) (qc pc : ConfigSpace n)
    (hH₀ : DifferentiableAt ℝ H₀ (qc, pc))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) (qc, pc)) :
    gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, pc)) qc =
      Δt • gradVec (fun q ↦ H₀ (q, pc)) qc +
        ∑ i : Fin m, μ i • gradVec (fun q ↦ H_noise i (q, pc)) qc :=
  gradVec_combined_comp Δt μ qc
    ((hasFDerivAt_id qc).prodMk (hasFDerivAt_const pc qc)).differentiableAt hH₀ hHn

/-- **Parameter-dependent implicit midpoint method (Eq. 5.5)**:
`z₁ = z₀ + Δt • X_{H₀, f₀}(z_c) + ∑ i, μ_i • X_{H_i, f_i}(z_c)` for `z_c = phaseMidpoint z₀ z₁`. -/
@[expose] def IsParamMidpointStep {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) : Prop :=
  let zc := phaseMidpoint z₀ z₁
  z₁.1 = z₀.1 + Δt • gradVec (fun p ↦ H₀ (zc.1, p)) zc.2 +
      ∑ i : Fin m, μ i • gradVec (fun p ↦ H_noise i (zc.1, p)) zc.2 ∧
    z₁.2 = z₀.2 + Δt • (-gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 + f₀ zc) +
      ∑ i : Fin m, μ i • (-gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1 + f_noise i zc)

@[simp, grind =] theorem isParamMidpointStep_iff {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) :
    IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁ ↔
      let zc := phaseMidpoint z₀ z₁
      z₁.1 = z₀.1 + Δt • gradVec (fun p ↦ H₀ (zc.1, p)) zc.2 +
          ∑ i : Fin m, μ i • gradVec (fun p ↦ H_noise i (zc.1, p)) zc.2 ∧
        z₁.2 = z₀.2 + Δt • (-gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 + f₀ zc) +
          ∑ i : Fin m, μ i • (-gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1 + f_noise i zc) :=
  Iff.rfl

theorem isParamMidpointStep_zero_iff {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (z₀ z₁ : PhaseSpace n) :
    IsParamMidpointStep H₀ f₀ H_noise f_noise 0 0 z₀ z₁ ↔ z₁ = z₀ := by
  rw [isParamMidpointStep_iff, Prod.ext_iff]
  simp

/-- Equivalence of `IsParamMidpointStep` with a midpoint step of the combined Hamiltonian
`combinedMidpointHamiltonian` and combined force `combinedMidpointForce`. -/
theorem isParamMidpointStep_iff_combined {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n)
    (hH₀ : DifferentiableAt ℝ H₀ (phaseMidpoint z₀ z₁))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) (phaseMidpoint z₀ z₁)) :
    IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁ ↔
      let zc := phaseMidpoint z₀ z₁
      z₁.1 = z₀.1 + gradVec (fun p ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (zc.1, p)) zc.2 ∧
        z₁.2 = z₀.2 -
          gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, zc.2)) zc.1 +
          combinedMidpointForce f₀ f_noise Δt μ zc := by
  dsimp only
  set zc := phaseMidpoint z₀ z₁ with zc_def
  have hgs := gradVec_combined_snd Δt μ zc.1 zc.2 hH₀ hHn
  have hgf := gradVec_combined_fst Δt μ zc.1 zc.2 hH₀ hHn
  rw [isParamMidpointStep_iff, hgs, hgf, combinedMidpointForce_def]
  simp only [← zc_def]
  refine and_congr ?_ ?_
  · rw [add_assoc]
  · have hvec : Δt • (-gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 + f₀ zc) +
        ∑ i : Fin m, μ i • (-gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1 + f_noise i zc) =
        -(Δt • gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 +
          ∑ i : Fin m, μ i • gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1) +
          (Δt • f₀ zc + ∑ i : Fin m, μ i • f_noise i zc) := by
      simp only [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      abel
    rw [add_assoc, hvec, ← add_assoc, ← sub_eq_add_neg]

/-- Process increment `ΔW = W(w, t₁) - W(w, t₀)` on `[t₀, t₁]`. -/
@[expose] def wienerIncrement {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ)
    (w : Ω) : ConfigSpace m :=
  W w t₁ - W w t₀

theorem wienerIncrement_def {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) :
    wienerIncrement W t₀ t₁ w = W w t₁ - W w t₀ := rfl

@[simp, grind =] theorem wienerIncrement_apply {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m)
    (t₀ t₁ : ℝ) (w : Ω) : wienerIncrement W t₀ t₁ w = W w t₁ - W w t₀ := rfl

theorem wienerIncrement_self {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m)
    (t : ℝ) (w : Ω) : wienerIncrement W t t w = 0 :=
  sub_self _

/-- **Stochastic implicit midpoint method (Eq. 5.3)**: `IsParamMidpointStep` evaluated at
`Δt = t₁ - t₀` and `μ = wienerIncrement W t₀ t₁ w`. -/
@[expose] def IsStochasticMidpointStep {Ω : Type*} {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z₀ z₁ : PhaseSpace n) : Prop :=
  IsParamMidpointStep H₀ f₀ H_noise f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) z₀ z₁

@[simp, grind =] theorem isStochasticMidpointStep_iff {Ω : Type*} {n m : ℕ}
    (H₀ : PhaseSpace n → ℝ) (f₀ : PhaseSpace n → ConfigSpace n)
    (H_noise : Fin m → PhaseSpace n → ℝ) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z₀ z₁ : PhaseSpace n) :
    IsStochasticMidpointStep H₀ f₀ H_noise f_noise W t₀ t₁ w z₀ z₁ ↔
      IsParamMidpointStep H₀ f₀ H_noise f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) z₀ z₁ :=
  Iff.rfl

end MidpointRelations

/-! ### 2. Variational Derivation of Midpoint Discrete Lagrangian & Forces (Eqs. 5.4, 5.6) -/

section MidpointVariationalStructure

/-- Parameter-dependent midpoint discrete Lagrangian `L̄_d(q₀, q₁; μ)` (Eq. 5.6). -/
@[expose] def paramMidpointDiscreteLagrangian {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) : ℝ :=
  let qc := (1 / 2 : ℝ) • (q₀ + q₁)
  let p := pc (q₀, q₁)
  Δt * (⟪p, gradVec (fun w ↦ H₀ (qc, w)) p⟫_ℝ - H₀ (qc, p)) +
    ∑ i : Fin m, μ i * (⟪p, gradVec (fun w ↦ H_noise i (qc, w)) p⟫_ℝ - H_noise i (qc, p))

theorem paramMidpointDiscreteLagrangian_def {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      let p := pc (q₀, q₁)
      Δt * (⟪p, gradVec (fun w ↦ H₀ (qc, w)) p⟫_ℝ - H₀ (qc, p)) +
        ∑ i : Fin m, μ i * (⟪p, gradVec (fun w ↦ H_noise i (qc, w)) p⟫_ℝ - H_noise i (qc, p)) := rfl

@[simp, grind =] theorem paramMidpointDiscreteLagrangian_apply {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      let p := pc (q₀, q₁)
      Δt * (⟪p, gradVec (fun w ↦ H₀ (qc, w)) p⟫_ℝ - H₀ (qc, p)) +
        ∑ i : Fin m, μ i * (⟪p, gradVec (fun w ↦ H_noise i (qc, w)) p⟫_ℝ - H_noise i (qc, p)) := rfl

/-- Parameter-dependent left discrete midpoint force `f̄_d^-(q₀, q₁; μ)` (Eq. 5.6). -/
@[expose] def paramMidpointDiscreteForceMinus {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) : ConfigSpace n :=
  let qc := (1 / 2 : ℝ) • (q₀ + q₁)
  (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁)))

theorem paramMidpointDiscreteForceMinus_def {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteForceMinus f₀ f_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁))) :=
  rfl

@[simp, grind =] theorem paramMidpointDiscreteForceMinus_apply {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteForceMinus f₀ f_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁))) :=
  rfl

/-- Parameter-dependent right discrete midpoint force `f̄_d^+(q₀, q₁; μ)` (Eq. 5.6). -/
@[expose] def paramMidpointDiscreteForcePlus {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) : ConfigSpace n :=
  let qc := (1 / 2 : ℝ) • (q₀ + q₁)
  (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁)))

theorem paramMidpointDiscreteForcePlus_def {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteForcePlus f₀ f_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁))) :=
  rfl

@[simp, grind =] theorem paramMidpointDiscreteForcePlus_apply {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    paramMidpointDiscreteForcePlus f₀ f_noise Δt μ pc q₀ q₁ =
      let qc := (1 / 2 : ℝ) • (q₀ + q₁)
      (1 / 2 : ℝ) • (Δt • f₀ (qc, pc (q₀, q₁)) + ∑ i : Fin m, μ i • f_noise i (qc, pc (q₀, q₁))) :=
  rfl

theorem paramMidpointDiscreteForceMinus_eq_plus {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) :
    paramMidpointDiscreteForceMinus f₀ f_noise Δt μ pc =
      paramMidpointDiscreteForcePlus f₀ f_noise Δt μ pc := rfl

/-- Stochastic midpoint discrete Lagrangian `L_d(q₀, q₁)` (Eq. 5.4). -/
@[expose] def stochMidpointDiscreteLagrangian {Ω : Type*} {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (W : Ω → ℝ → ConfigSpace m)
    (t₀ t₁ : ℝ) (w : Ω) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) : ℝ :=
  paramMidpointDiscreteLagrangian H₀ H_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁

theorem stochMidpointDiscreteLagrangian_def {Ω : Type*} {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (W : Ω → ℝ → ConfigSpace m)
    (t₀ t₁ : ℝ) (w : Ω) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteLagrangian H₀ H_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteLagrangian H₀ H_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

@[simp, grind =] theorem stochMidpointDiscreteLagrangian_apply {Ω : Type*} {n m : ℕ}
    (H₀ : PhaseSpace n → ℝ) (H_noise : Fin m → PhaseSpace n → ℝ) (W : Ω → ℝ → ConfigSpace m)
    (t₀ t₁ : ℝ) (w : Ω) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteLagrangian H₀ H_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteLagrangian H₀ H_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

/-- Stochastic midpoint left discrete force `f_d^-(q₀, q₁)` (Eq. 5.4). -/
@[expose] def stochMidpointDiscreteForceMinus {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) : ConfigSpace n :=
  paramMidpointDiscreteForceMinus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁

theorem stochMidpointDiscreteForceMinus_def {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteForceMinus f₀ f_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteForceMinus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

@[simp, grind =] theorem stochMidpointDiscreteForceMinus_apply {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteForceMinus f₀ f_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteForceMinus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

/-- Stochastic midpoint right discrete force `f_d^+(q₀, q₁)` (Eq. 5.4). -/
@[expose] def stochMidpointDiscreteForcePlus {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) : ConfigSpace n :=
  paramMidpointDiscreteForcePlus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁

theorem stochMidpointDiscreteForcePlus_def {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteForcePlus f₀ f_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteForcePlus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

@[simp, grind =] theorem stochMidpointDiscreteForcePlus_apply {Ω : Type*} {n m : ℕ}
    (f₀ : PhaseSpace n → ConfigSpace n) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₁ : ConfigSpace n) :
    stochMidpointDiscreteForcePlus f₀ f_noise W t₀ t₁ w pc q₀ q₁ =
      paramMidpointDiscreteForcePlus f₀ f_noise (t₁ - t₀) (wienerIncrement W t₀ t₁ w) pc q₀ q₁ :=
  rfl

private lemma paramMidpointDiscreteLagrangian_eq_legendre {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (H_noise : Fin m → PhaseSpace n → ℝ) (Δt : ℝ) (μ : ConfigSpace m)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n) {q₀ q₁ : ConfigSpace n}
    (hpc : q₁ - q₀ =
      Δt • gradVec (fun p ↦ H₀ ((1 / 2 : ℝ) • (q₀ + q₁), p)) (pc (q₀, q₁)) +
        ∑ i : Fin m,
          μ i • gradVec (fun p ↦ H_noise i ((1 / 2 : ℝ) • (q₀ + q₁), p)) (pc (q₀, q₁))) :
    paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q₀ q₁ =
      ⟪pc (q₀, q₁), q₁ - q₀⟫_ℝ -
        combinedMidpointHamiltonian H₀ H_noise Δt μ ((1 / 2 : ℝ) • (q₀ + q₁), pc (q₀, q₁)) := by
  rw [paramMidpointDiscreteLagrangian_def, combinedMidpointHamiltonian_def, hpc, inner_add_right,
    inner_smul_right, inner_sum]
  simp only [inner_smul_right, mul_sub, Finset.sum_sub_distrib]
  abel

private lemma fderiv_combinedMidpointHamiltonian_split {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} {Δt : ℝ} {μ : ConfigSpace m}
    {qc p : ConfigSpace n}
    (hHc : DifferentiableAt ℝ (combinedMidpointHamiltonian H₀ H_noise Δt μ) (qc, p))
    (u w : ConfigSpace n) :
    fderiv ℝ (combinedMidpointHamiltonian H₀ H_noise Δt μ) (qc, p) (u, w) =
      ⟪gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, p)) qc, u⟫_ℝ +
        ⟪gradVec (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (qc, y)) p, w⟫_ℝ := by
  set Hc := combinedMidpointHamiltonian H₀ H_noise Δt μ
  have hl : fderiv ℝ (fun q ↦ Hc (q, p)) qc =
      (fderiv ℝ Hc (qc, p)).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)) := by
    refine ((hHc.hasFDerivAt.comp qc
      ((hasFDerivAt_id (𝕜 := ℝ) qc).prodMk (hasFDerivAt_const p qc))).congr_fderiv ?_).fderiv
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hr : fderiv ℝ (fun y ↦ Hc (qc, y)) p =
      (fderiv ℝ Hc (qc, p)).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)) := by
    refine ((hHc.hasFDerivAt.comp p
      ((hasFDerivAt_const qc p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))).congr_fderiv ?_).fderiv
    exact ContinuousLinearMap.ext fun v ↦ by simp
  rw [inner_gradVec_left, inner_gradVec_left, hl, hr]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

private lemma gradVec_paramMidpointDiscreteLagrangian_fst {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} {Δt : ℝ} {μ : ConfigSpace m}
    {pc : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {U : Set (ConfigSpace n × ConfigSpace n)} (hU : IsOpen U) {q₀ q₁ : ConfigSpace n}
    (hqU : (q₀, q₁) ∈ U)
    (hH₀ : DifferentiableAt ℝ H₀ ((1 / 2 : ℝ) • (q₀ + q₁), pc (q₀, q₁)))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) ((1 / 2 : ℝ) • (q₀ + q₁), pc (q₀, q₁)))
    (hpc_diff : DifferentiableAt ℝ pc (q₀, q₁))
    (hpc_eq : ∀ q₀' q₁', (q₀', q₁') ∈ U →
      q₁' - q₀' =
        Δt • gradVec (fun p ↦ H₀ ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁')) +
          ∑ i : Fin m,
            μ i • gradVec (fun p ↦ H_noise i ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁'))) :
    gradVec (fun q ↦ paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q q₁) q₀ =
      -pc (q₀, q₁) -
        (1 / 2 : ℝ) •
          gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, pc (q₀, q₁)))
            ((1 / 2 : ℝ) • (q₀ + q₁)) := by
  set Hc := combinedMidpointHamiltonian H₀ H_noise Δt μ
  set qc := (1 / 2 : ℝ) • (q₀ + q₁)
  set p := pc (q₀, q₁)
  have hHc : DifferentiableAt ℝ Hc (qc, p) :=
    (hH₀.const_mul Δt).add (DifferentiableAt.fun_sum fun i _ ↦ (hHn i).const_mul (μ i))
  have hev : (fun q ↦ paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q q₁) =ᶠ[𝓝 q₀]
      (fun q ↦ ⟪pc (q, q₁), q₁ - q⟫_ℝ - Hc ((1 / 2 : ℝ) • (q + q₁), pc (q, q₁))) := by
    have hmem : ∀ᶠ q in 𝓝 q₀, (q, q₁) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hqU)
    filter_upwards [hmem] with q hq
    exact paramMidpointDiscreteLagrangian_eq_legendre H₀ H_noise Δt μ pc (hpc_eq q q₁ hq)
  have hid : HasFDerivAt (fun q : ConfigSpace n ↦ q)
      (ContinuousLinearMap.id ℝ (ConfigSpace n)) q₀ := hasFDerivAt_id q₀
  have hpc1 : HasFDerivAt (fun q : ConfigSpace n ↦ pc (q, q₁))
      ((fderiv ℝ pc (q₀, q₁)).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
      q₀ :=
    (hpc_diff.hasFDerivAt.comp q₀ (hid.prodMk (hasFDerivAt_const q₁ q₀))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hqmid : HasFDerivAt (fun q : ConfigSpace n ↦ (1 / 2 : ℝ) • (q + q₁))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ConfigSpace n)) q₀ :=
    ((hid.add (hasFDerivAt_const q₁ q₀)).const_smul (1 / 2 : ℝ)).congr_fderiv (by rw [add_zero])
  have hsub : HasFDerivAt (fun q : ConfigSpace n ↦ q₁ - q)
      (-ContinuousLinearMap.id ℝ (ConfigSpace n)) q₀ :=
    ((hasFDerivAt_const q₁ q₀).sub hid).congr_fderiv (by rw [zero_sub])
  have hterm1 : HasFDerivAt (fun q : ConfigSpace n ↦ ⟪pc (q, q₁), q₁ - q⟫_ℝ)
      (((isBoundedBilinearMap_inner (𝕜 := ℝ)).deriv (p, q₁ - q₀)).comp
        (((fderiv ℝ pc (q₀, q₁)).comp
            (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n))).prod
          (-ContinuousLinearMap.id ℝ (ConfigSpace n)))) q₀ := by
    simpa only [Function.comp_def] using
      ((isBoundedBilinearMap_inner (𝕜 := ℝ)).hasFDerivAt (p, q₁ - q₀)).comp q₀
        (hpc1.prodMk hsub)
  have hterm2 : HasFDerivAt (fun q : ConfigSpace n ↦ Hc ((1 / 2 : ℝ) • (q + q₁), pc (q, q₁)))
      ((fderiv ℝ Hc (qc, p)).comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ConfigSpace n)).prod
          ((fderiv ℝ pc (q₀, q₁)).comp
            (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n))))) q₀ := by
    simpa only [Function.comp_def] using hHc.hasFDerivAt.comp q₀ (hqmid.prodMk hpc1)
  have hsum_f :
      fderiv ℝ (fun q ↦ ⟪pc (q, q₁), q₁ - q⟫_ℝ - Hc ((1 / 2 : ℝ) • (q + q₁), pc (q, q₁))) q₀ =
        _ := (hterm1.sub hterm2).fderiv
  have hp_eq : q₁ - q₀ = gradVec (fun y ↦ Hc (qc, y)) p := by
    rw [gradVec_combined_snd Δt μ qc p hH₀ hHn]
    exact hpc_eq q₀ q₁ hqU
  apply ext_inner_right ℝ; intro v
  rw [inner_gradVec_left, hev.fderiv_eq, hsum_f,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.id_apply, neg_apply, ContinuousLinearMap.id_apply,
    (isBoundedBilinearMap_inner (𝕜 := ℝ)).deriv_apply,
    fderiv_combinedMidpointHamiltonian_split hHc, hp_eq, inner_sub_left, inner_neg_left,
    inner_smul_left, inner_smul_right, inner_neg_right, RCLike.conj_to_real]
  dsimp only [Hc]
  rw [real_inner_comm (gradVec (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (qc, y)) p)]
  ring

private lemma gradVec_paramMidpointDiscreteLagrangian_snd {n m : ℕ} {H₀ : PhaseSpace n → ℝ}
    {H_noise : Fin m → PhaseSpace n → ℝ} {Δt : ℝ} {μ : ConfigSpace m}
    {pc : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {U : Set (ConfigSpace n × ConfigSpace n)} (hU : IsOpen U) {q₀ q₁ : ConfigSpace n}
    (hqU : (q₀, q₁) ∈ U)
    (hH₀ : DifferentiableAt ℝ H₀ ((1 / 2 : ℝ) • (q₀ + q₁), pc (q₀, q₁)))
    (hHn : ∀ i : Fin m, DifferentiableAt ℝ (H_noise i) ((1 / 2 : ℝ) • (q₀ + q₁), pc (q₀, q₁)))
    (hpc_diff : DifferentiableAt ℝ pc (q₀, q₁))
    (hpc_eq : ∀ q₀' q₁', (q₀', q₁') ∈ U →
      q₁' - q₀' =
        Δt • gradVec (fun p ↦ H₀ ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁')) +
          ∑ i : Fin m,
            μ i • gradVec (fun p ↦ H_noise i ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁'))) :
    gradVec (fun q ↦ paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q₀ q) q₁ =
      pc (q₀, q₁) -
        (1 / 2 : ℝ) •
          gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, pc (q₀, q₁)))
            ((1 / 2 : ℝ) • (q₀ + q₁)) := by
  set Hc := combinedMidpointHamiltonian H₀ H_noise Δt μ
  set qc := (1 / 2 : ℝ) • (q₀ + q₁)
  set p := pc (q₀, q₁)
  have hHc : DifferentiableAt ℝ Hc (qc, p) :=
    (hH₀.const_mul Δt).add (DifferentiableAt.fun_sum fun i _ ↦ (hHn i).const_mul (μ i))
  have hev : (fun q ↦ paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc q₀ q) =ᶠ[𝓝 q₁]
      (fun q ↦ ⟪pc (q₀, q), q - q₀⟫_ℝ - Hc ((1 / 2 : ℝ) • (q₀ + q), pc (q₀, q))) := by
    have hmem : ∀ᶠ q in 𝓝 q₁, (q₀, q) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hqU)
    filter_upwards [hmem] with q hq
    exact paramMidpointDiscreteLagrangian_eq_legendre H₀ H_noise Δt μ pc (hpc_eq q₀ q hq)
  have hid : HasFDerivAt (fun q : ConfigSpace n ↦ q)
      (ContinuousLinearMap.id ℝ (ConfigSpace n)) q₁ := hasFDerivAt_id q₁
  have hpc2 : HasFDerivAt (fun q : ConfigSpace n ↦ pc (q₀, q))
      ((fderiv ℝ pc (q₀, q₁)).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
      q₁ :=
    (hpc_diff.hasFDerivAt.comp q₁ ((hasFDerivAt_const q₀ q₁).prodMk hid)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hqmid : HasFDerivAt (fun q : ConfigSpace n ↦ (1 / 2 : ℝ) • (q₀ + q))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ConfigSpace n)) q₁ :=
    (((hasFDerivAt_const q₀ q₁).add hid).const_smul (1 / 2 : ℝ)).congr_fderiv (by rw [zero_add])
  have hsub : HasFDerivAt (fun q : ConfigSpace n ↦ q - q₀)
      (ContinuousLinearMap.id ℝ (ConfigSpace n)) q₁ :=
    (hid.sub (hasFDerivAt_const q₀ q₁)).congr_fderiv (by rw [sub_zero])
  have hterm1 : HasFDerivAt (fun q : ConfigSpace n ↦ ⟪pc (q₀, q), q - q₀⟫_ℝ)
      (((isBoundedBilinearMap_inner (𝕜 := ℝ)).deriv (p, q₁ - q₀)).comp
        (((fderiv ℝ pc (q₀, q₁)).comp
            (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n))).prod
          (ContinuousLinearMap.id ℝ (ConfigSpace n)))) q₁ := by
    simpa only [Function.comp_def] using
      ((isBoundedBilinearMap_inner (𝕜 := ℝ)).hasFDerivAt (p, q₁ - q₀)).comp q₁
        (hpc2.prodMk hsub)
  have hterm2 : HasFDerivAt (fun q : ConfigSpace n ↦ Hc ((1 / 2 : ℝ) • (q₀ + q), pc (q₀, q)))
      ((fderiv ℝ Hc (qc, p)).comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ConfigSpace n)).prod
          ((fderiv ℝ pc (q₀, q₁)).comp
            (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n))))) q₁ := by
    simpa only [Function.comp_def] using hHc.hasFDerivAt.comp q₁ (hqmid.prodMk hpc2)
  have hsum_f :
      fderiv ℝ (fun q ↦ ⟪pc (q₀, q), q - q₀⟫_ℝ - Hc ((1 / 2 : ℝ) • (q₀ + q), pc (q₀, q))) q₁ =
        _ := (hterm1.sub hterm2).fderiv
  have hp_eq : q₁ - q₀ = gradVec (fun y ↦ Hc (qc, y)) p := by
    rw [gradVec_combined_snd Δt μ qc p hH₀ hHn]
    exact hpc_eq q₀ q₁ hqU
  apply ext_inner_right ℝ; intro v
  rw [inner_gradVec_left, hev.fderiv_eq, hsum_f,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    (isBoundedBilinearMap_inner (𝕜 := ℝ)).deriv_apply,
    fderiv_combinedMidpointHamiltonian_split hHc, hp_eq, inner_sub_left, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  dsimp only [Hc]
  rw [real_inner_comm (gradVec (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (qc, y)) p)]
  ring

/-- **Exact Variational Equivalence for the Parameter-Dependent Midpoint Method (Eqs. 5.5–5.6)**:
when `pc` solves the midpoint position-momentum relation on an open neighborhood `U` of
`(z₀.1, z₁.1)`, `(z₀, z₁)` is a discrete Lagrange-d'Alembert integrator step for
`paramMidpointDiscreteLagrangian` and `paramMidpointDiscreteForceMinus`/`Plus` iff
`phaseMidpoint z₀ z₁ = ((1 / 2) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1))` and
`IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁` holds. -/
theorem isLagrangeDAlembertIntegratorStep_paramMidpoint_iff {n m : ℕ}
    (H₀ : PhaseSpace n → ℝ) (f₀ : PhaseSpace n → ConfigSpace n)
    (H_noise : Fin m → PhaseSpace n → ℝ) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    {U : Set (ConfigSpace n × ConfigSpace n)} (hU : IsOpen U) {z₀ z₁ : PhaseSpace n}
    (hzU : (z₀.1, z₁.1) ∈ U)
    (hH₀ : DifferentiableAt ℝ H₀ ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)))
    (hHn : ∀ i : Fin m,
      DifferentiableAt ℝ (H_noise i) ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)))
    (hpc_diff : DifferentiableAt ℝ pc (z₀.1, z₁.1))
    (hpc_eq : ∀ q₀' q₁', (q₀', q₁') ∈ U →
      q₁' - q₀' =
        Δt • gradVec (fun p ↦ H₀ ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁')) +
          ∑ i : Fin m,
            μ i • gradVec (fun p ↦ H_noise i ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁'))) :
    IsLagrangeDAlembertIntegratorStep
      (paramMidpointDiscreteLagrangian H₀ H_noise Δt μ pc)
      (paramMidpointDiscreteForceMinus f₀ f_noise Δt μ pc)
      (paramMidpointDiscreteForcePlus f₀ f_noise Δt μ pc) z₀ z₁ ↔
      phaseMidpoint z₀ z₁ = ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)) ∧
        IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁ := by
  set qc := (1 / 2 : ℝ) • (z₀.1 + z₁.1)
  set p := pc (z₀.1, z₁.1)
  set gq := gradVec (fun q ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (q, p)) qc
  set fc := combinedMidpointForce f₀ f_noise Δt μ (qc, p)
  have hg1 := gradVec_paramMidpointDiscreteLagrangian_fst hU hzU hH₀ hHn hpc_diff hpc_eq
  have hg2 := gradVec_paramMidpointDiscreteLagrangian_snd hU hzU hH₀ hHn hpc_diff hpc_eq
  rw [isLagrangeDAlembertIntegratorStep_iff, hg1, hg2]
  change (z₀.2 = -(-p - (1 / 2 : ℝ) • gq) - (1 / 2 : ℝ) • fc ∧
      z₁.2 = p - (1 / 2 : ℝ) • gq + (1 / 2 : ℝ) • fc) ↔ _
  constructor
  · rintro ⟨hp₀, hp₁⟩
    have hp_mid : (1 / 2 : ℝ) • (z₀.2 + z₁.2) = p := by
      have hsum : z₀.2 + z₁.2 = (2 : ℝ) • p := by rw [hp₀, hp₁]; module
      rw [hsum, smul_smul]; norm_num
    have hzc : phaseMidpoint z₀ z₁ = (qc, p) := Prod.ext rfl hp_mid
    refine ⟨hzc, ?_⟩
    rw [isParamMidpointStep_iff_combined H₀ f₀ H_noise f_noise Δt μ z₀ z₁
      (by rwa [hzc]) (fun i ↦ by rw [hzc]; exact hHn i), hzc]
    refine ⟨?_, ?_⟩
    · have hpos := hpc_eq z₀.1 z₁.1 hzU
      rw [← gradVec_combined_snd Δt μ qc p hH₀ hHn] at hpos
      calc z₁.1 = z₀.1 + (z₁.1 - z₀.1) := by abel
        _ = z₀.1 + gradVec (fun y ↦ combinedMidpointHamiltonian H₀ H_noise Δt μ (qc, y)) p := by
            rw [hpos]
    · change z₁.2 = z₀.2 - gq + fc
      rw [hp₀, hp₁]; module
  · rintro ⟨hzc, hstep⟩
    have hp_mid : (1 / 2 : ℝ) • (z₀.2 + z₁.2) = p := congrArg Prod.snd hzc
    rw [isParamMidpointStep_iff_combined H₀ f₀ H_noise f_noise Δt μ z₀ z₁
      (by rwa [hzc]) (fun i ↦ by rw [hzc]; exact hHn i), hzc] at hstep
    have hp_diff : z₁.2 = z₀.2 - gq + fc := hstep.2
    have hsum2 : z₀.2 + z₁.2 = (2 : ℝ) • p := by
      simpa [smul_smul] using congrArg (fun v : ConfigSpace n ↦ (2 : ℝ) • v) hp_mid
    refine ⟨smul_right_injective (ConfigSpace n) (by norm_num : (2 : ℝ) ≠ 0) ?_,
      smul_right_injective (ConfigSpace n) (by norm_num : (2 : ℝ) ≠ 0) ?_⟩
    · calc (2 : ℝ) • z₀.2 = (z₀.2 + z₁.2) - (z₁.2 - z₀.2) := by module
        _ = (2 : ℝ) • p - (-gq + fc) := by rw [hsum2, hp_diff]; abel
        _ = (2 : ℝ) • (-(-p - (1 / 2 : ℝ) • gq) - (1 / 2 : ℝ) • fc) := by module
    · calc (2 : ℝ) • z₁.2 = (z₀.2 + z₁.2) + (z₁.2 - z₀.2) := by module
        _ = (2 : ℝ) • p + (-gq + fc) := by rw [hsum2, hp_diff]; abel
        _ = (2 : ℝ) • (p - (1 / 2 : ℝ) • gq + (1 / 2 : ℝ) • fc) := by module

/-- **Exact Variational Equivalence for the Stochastic Implicit Midpoint Method (Eqs. 5.3–5.4)**. -/
theorem isLagrangeDAlembertIntegratorStep_stochMidpoint_iff {Ω : Type*} {n m : ℕ}
    (H₀ : PhaseSpace n → ℝ) (f₀ : PhaseSpace n → ConfigSpace n)
    (H_noise : Fin m → PhaseSpace n → ℝ) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω)
    (pc : ConfigSpace n × ConfigSpace n → ConfigSpace n)
    {U : Set (ConfigSpace n × ConfigSpace n)} (hU : IsOpen U) {z₀ z₁ : PhaseSpace n}
    (hzU : (z₀.1, z₁.1) ∈ U)
    (hH₀ : DifferentiableAt ℝ H₀ ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)))
    (hHn : ∀ i : Fin m,
      DifferentiableAt ℝ (H_noise i) ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)))
    (hpc_diff : DifferentiableAt ℝ pc (z₀.1, z₁.1))
    (hpc_eq : ∀ q₀' q₁', (q₀', q₁') ∈ U →
      q₁' - q₀' =
        (t₁ - t₀) • gradVec (fun p ↦ H₀ ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁')) +
          ∑ i : Fin m, wienerIncrement W t₀ t₁ w i •
            gradVec (fun p ↦ H_noise i ((1 / 2 : ℝ) • (q₀' + q₁'), p)) (pc (q₀', q₁'))) :
    IsLagrangeDAlembertIntegratorStep
      (stochMidpointDiscreteLagrangian H₀ H_noise W t₀ t₁ w pc)
      (stochMidpointDiscreteForceMinus f₀ f_noise W t₀ t₁ w pc)
      (stochMidpointDiscreteForcePlus f₀ f_noise W t₀ t₁ w pc) z₀ z₁ ↔
      phaseMidpoint z₀ z₁ = ((1 / 2 : ℝ) • (z₀.1 + z₁.1), pc (z₀.1, z₁.1)) ∧
        IsStochasticMidpointStep H₀ f₀ H_noise f_noise W t₀ t₁ w z₀ z₁ :=
  isLagrangeDAlembertIntegratorStep_paramMidpoint_iff H₀ f₀ H_noise f_noise (t₁ - t₀)
    (wienerIncrement W t₀ t₁ w) pc hU hzU hH₀ hHn hpc_diff hpc_eq

end MidpointVariationalStructure

/-! ### 3. Implicit Function Theorem Existence, Uniqueness & Smoothness of Flow (Eq. 5.7) -/

section MidpointFlowAndIFT

/-- Fixed-point operator `Ψ_{Δt, μ, z₀}(z₁)` defining the parameter-dependent midpoint step. -/
@[expose] def paramMidpointStepOp {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) : PhaseSpace n :=
  let zc := phaseMidpoint z₀ z₁
  (z₀.1 + Δt • gradVec (fun p ↦ H₀ (zc.1, p)) zc.2 +
      ∑ i : Fin m, μ i • gradVec (fun p ↦ H_noise i (zc.1, p)) zc.2,
    z₀.2 + Δt • (-gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 + f₀ zc) +
      ∑ i : Fin m, μ i • (-gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1 + f_noise i zc))

theorem paramMidpointStepOp_def {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) :
    paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₁ =
      let zc := phaseMidpoint z₀ z₁
      (z₀.1 + Δt • gradVec (fun p ↦ H₀ (zc.1, p)) zc.2 +
          ∑ i : Fin m, μ i • gradVec (fun p ↦ H_noise i (zc.1, p)) zc.2,
        z₀.2 + Δt • (-gradVec (fun q ↦ H₀ (q, zc.2)) zc.1 + f₀ zc) +
          ∑ i : Fin m, μ i • (-gradVec (fun q ↦ H_noise i (q, zc.2)) zc.1 + f_noise i zc)) := rfl

theorem isParamMidpointStep_iff_stepOp_eq {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) :
    IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁ ↔
      paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₁ = z₁ := by
  rw [isParamMidpointStep_iff, paramMidpointStepOp_def, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

@[simp] theorem paramMidpointStepOp_zero {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (z₀ z₁ : PhaseSpace n) :
    paramMidpointStepOp H₀ f₀ H_noise f_noise 0 0 z₀ z₁ = z₀ := by
  ext <;> simp [paramMidpointStepOp_def]

private def IsMidpointContractionBall {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ : PhaseSpace n) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    Set.MapsTo (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀)
      (Metric.closedBall z₀ ρ) (Metric.closedBall z₀ ρ) ∧
    ∀ z₁ ∈ Metric.closedBall z₀ ρ, ∀ z₂ ∈ Metric.closedBall z₀ ρ,
      dist (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₁)
        (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₂) ≤
        (1 / 2 : ℝ) * dist z₁ z₂

private theorem midpointBallContracting {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt μ z₀ ρ) :
    ContractingWith (1 / 2 : NNReal)
      (hball.2.1.restrict (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀)
        (Metric.closedBall z₀ ρ) (Metric.closedBall z₀ ρ)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  change dist (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ a.1)
      (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ b.1) ≤
    ((1 / 2 : NNReal) : ℝ) * dist a.1 b.1
  norm_num
  exact hball.2.2 a.1 a.2 b.1 b.2

private noncomputable def midpointBallFixedPoint {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt μ z₀ ρ) : PhaseSpace n := by
  have : Nonempty (Metric.closedBall z₀ ρ) := ⟨⟨z₀, Metric.mem_closedBall_self hball.1.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀ ρ) := Metric.isClosed_closedBall.completeSpace_coe
  exact (ContractingWith.fixedPoint _
    (midpointBallContracting H₀ f₀ H_noise f_noise Δt μ z₀ hball)).1

private lemma midpointBallFixedPoint_spec {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt μ z₀ ρ) :
    midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt μ z₀ hball ∈ Metric.closedBall z₀ ρ ∧
      IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀
        (midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt μ z₀ hball) ∧
      ∀ z₁ ∈ Metric.closedBall z₀ ρ,
        IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z₀ z₁ →
          z₁ = midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt μ z₀ hball := by
  have : Nonempty (Metric.closedBall z₀ ρ) := ⟨⟨z₀, Metric.mem_closedBall_self hball.1.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀ ρ) := Metric.isClosed_closedBall.completeSpace_coe
  let hcw := midpointBallContracting H₀ f₀ H_noise f_noise Δt μ z₀ hball
  refine ⟨(ContractingWith.fixedPoint _ hcw).2, ?_, fun z₁ hz₁ hstep ↦ ?_⟩
  · rw [isParamMidpointStep_iff_stepOp_eq]
    exact congrArg Subtype.val hcw.fixedPoint_isFixedPt
  · have hfix : Function.IsFixedPt
        (hball.2.1.restrict (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀)
          (Metric.closedBall z₀ ρ) (Metric.closedBall z₀ ρ)) ⟨z₁, hz₁⟩ :=
      Subtype.ext ((isParamMidpointStep_iff_stepOp_eq H₀ f₀ H_noise f_noise Δt μ z₀ z₁).mp hstep)
    exact congrArg Subtype.val (hcw.fixedPoint_unique hfix)

/-- Canonical contraction-selected parameter-dependent implicit midpoint flow map
`φ : T^*Q × ℝ^m → T^*Q` for time step `Δt` (Eq. 5.5). -/
noncomputable def paramMidpointMap {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (x : PhaseSpace n × ConfigSpace m) : PhaseSpace n :=
  @dite _ (∃ ρ : ℝ, IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt x.2 x.1 ρ)
    (Classical.propDecidable _)
    (fun h ↦ midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt x.2 x.1 (Classical.choose_spec h))
    (fun _ ↦ x.1)

private lemma paramMidpointMap_spec_of_contractionBall {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (x : PhaseSpace n × ConfigSpace m) {ρ : ℝ}
    (hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt x.2 x.1 ρ) :
    paramMidpointMap H₀ f₀ H_noise f_noise Δt x ∈ Metric.closedBall x.1 ρ ∧
      IsParamMidpointStep H₀ f₀ H_noise f_noise Δt x.2 x.1
        (paramMidpointMap H₀ f₀ H_noise f_noise Δt x) ∧
      ∀ z₁ ∈ Metric.closedBall x.1 ρ,
        IsParamMidpointStep H₀ f₀ H_noise f_noise Δt x.2 x.1 z₁ →
          z₁ = paramMidpointMap H₀ f₀ H_noise f_noise Δt x := by
  classical
  have hex : ∃ r : ℝ, IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt x.2 x.1 r := ⟨ρ, hball⟩
  have hphi : paramMidpointMap H₀ f₀ H_noise f_noise Δt x =
      midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt x.2 x.1 (Classical.choose_spec hex) := by
    simp only [paramMidpointMap, hex, ↓reduceDIte]
  set r₀ := Classical.choose hex
  have hr₀ := Classical.choose_spec hex
  obtain ⟨hmem₀, hstep₀, hunique₀⟩ :=
    midpointBallFixedPoint_spec H₀ f₀ H_noise f_noise Δt x.2 x.1 hr₀
  obtain ⟨hmem, hstep, hunique⟩ :=
    midpointBallFixedPoint_spec H₀ f₀ H_noise f_noise Δt x.2 x.1 hball
  have heq_ball : midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt x.2 x.1 hr₀ =
      midpointBallFixedPoint H₀ f₀ H_noise f_noise Δt x.2 x.1 hball := by
    rcases le_total r₀ ρ with hle | hle
    · exact hunique _ (Metric.closedBall_subset_closedBall hle hmem₀) hstep₀
    · exact (hunique₀ _ (Metric.closedBall_subset_closedBall hle hmem) hstep).symm
  rw [hphi, heq_ball]
  exact ⟨hmem, hstep, hunique⟩

@[simp] theorem paramMidpointMap_zero {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n) (z : PhaseSpace n) :
    paramMidpointMap H₀ f₀ H_noise f_noise 0 (z, 0) = z := by
  have hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise 0 0 z 1 :=
    ⟨zero_lt_one, fun z₁ _ ↦ by simp [Metric.mem_closedBall_self zero_le_one],
      fun z₁ _ z₂ _ ↦ by simp [dist_nonneg]⟩
  exact ((paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise 0 (z, 0) hball).2.2 z
    (Metric.mem_closedBall_self zero_le_one)
    ((isParamMidpointStep_zero_iff H₀ f₀ H_noise f_noise z z).mpr rfl)).symm

private noncomputable def hamVecField {n : ℕ} (H : PhaseSpace n → ℝ)
    (f : PhaseSpace n → ConfigSpace n) (z : PhaseSpace n) : PhaseSpace n :=
  (gradVec (fun p ↦ H (z.1, p)) z.2, -gradVec (fun q ↦ H (q, z.2)) z.1 + f z)

private lemma contDiff_hamVecField {n r : ℕ} {H : PhaseSpace n → ℝ}
    {f : PhaseSpace n → ConfigSpace n} (hH : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H)
    (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (hamVecField H f) := by
  have hfull := contDiffOn_forcedHamiltonianVecField zero_lt_one
    (hH.comp contDiff_fst).contDiffOn (hf.comp contDiff_fst).contDiffOn
  exact hfull.comp_contDiff (contDiff_id.prodMk contDiff_const)
    fun _ ↦ ⟨trivial, Set.left_mem_Icc.mpr zero_le_one⟩

private lemma paramMidpointStepOp_eq_hamVecField {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (Δt : ℝ) (μ : ConfigSpace m) (z₀ z₁ : PhaseSpace n) :
    paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₁ =
      z₀ + Δt • hamVecField H₀ f₀ (phaseMidpoint z₀ z₁) +
        ∑ i : Fin m, μ i • hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₁) := by
  apply Prod.ext <;>
    simp [paramMidpointStepOp_def, hamVecField, Prod.fst_sum, Prod.snd_sum, add_assoc]

private lemma dist_phaseMidpoint_right {n : ℕ} (z₀ z₁ z₂ : PhaseSpace n) :
    dist (phaseMidpoint z₀ z₁) (phaseMidpoint z₀ z₂) = (1 / 2 : ℝ) * dist z₁ z₂ := by
  have hdiff : phaseMidpoint z₀ z₁ - phaseMidpoint z₀ z₂ = (1 / 2 : ℝ) • (z₁ - z₂) := by
    apply Prod.ext <;> simp [phaseMidpoint_def, smul_add, smul_sub]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]

private lemma phaseMidpoint_mem_ball_of_mem {n : ℕ} {R₀ : ℝ} {z₀ z₁ : PhaseSpace n}
    (hz₀ : z₀ ∈ Metric.ball (0 : PhaseSpace n) (R₀ + 1)) (hz₁ : z₁ ∈ Metric.closedBall z₀ 1) :
    phaseMidpoint z₀ z₁ ∈ Metric.closedBall (0 : PhaseSpace n) (R₀ + 3) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₁
  have hsplit : phaseMidpoint z₀ z₁ = z₀ + (1 / 2 : ℝ) • (z₁ - z₀) := by
    apply Prod.ext <;> { simp [phaseMidpoint_def]; module }
  calc ‖phaseMidpoint z₀ z₁‖ = ‖z₀ + (1 / 2 : ℝ) • (z₁ - z₀)‖ := by rw [hsplit]
    _ ≤ ‖z₀‖ + ‖(1 / 2 : ℝ) • (z₁ - z₀)‖ := norm_add_le _ _
    _ = ‖z₀‖ + (1 / 2 : ℝ) * ‖z₁ - z₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ R₀ + 3 := by linarith

private lemma norm_linComb_le_of_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δt δ B₀ : ℝ} {μ : ConfigSpace m} {B : Fin m → ℝ} {X₀ : E} {X : Fin m → E}
    (hΔt : |Δt| ≤ δ) (hμ : μ ∈ Metric.ball (0 : ConfigSpace m) δ) (hB₀ : 0 ≤ B₀)
    (hB : ∀ i : Fin m, 0 ≤ B i) (hX₀ : ‖X₀‖ ≤ B₀) (hX : ∀ i : Fin m, ‖X i‖ ≤ B i) :
    ‖Δt • X₀ + ∑ i : Fin m, μ i • X i‖ ≤ δ * (B₀ + ∑ i : Fin m, B i) := by
  have hμ_coord : ∀ i : Fin m, |μ i| ≤ δ := fun i ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hμ
    exact (PiLp.norm_apply_le μ i).trans hμ.le
  calc ‖Δt • X₀ + ∑ i : Fin m, μ i • X i‖
      ≤ ‖Δt • X₀‖ + ∑ i : Fin m, ‖μ i • X i‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ |Δt| * B₀ + ∑ i : Fin m, |μ i| * B i := by
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hX₀ (abs_nonneg Δt)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hX i) (abs_nonneg (μ i))
    _ ≤ δ * (B₀ + ∑ i : Fin m, B i) := by
        rw [mul_add, Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hΔt hB₀)
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_coord i) (hB i))

private lemma exists_norm_and_fderiv_bound_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E → F}
    (hV : ContDiff ℝ 1 V) {S : Set E} (hS : IsCompact S) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧ (∀ x ∈ S, ‖V x‖ ≤ M) ∧ (∀ x ∈ S, ‖fderiv ℝ V x‖ ≤ L) := by
  rcases hS.bddAbove_image hV.continuous.norm.continuousOn with ⟨M₀, hM₀⟩
  rcases hS.bddAbove_image (hV.continuous_fderiv one_ne_zero).norm.continuousOn with ⟨L₀, hL₀⟩
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _,
    fun x hx ↦ (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _),
    fun x hx ↦ (hL₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private lemma contDiff_paramMidpointResidual {n m r : ℕ}
    {H₀ : PhaseSpace n → ℝ} {f₀ : PhaseSpace n → ConfigSpace n}
    {H_noise : Fin m → PhaseSpace n → ℝ} {f_noise : Fin m → PhaseSpace n → ConfigSpace n}
    (hV₀ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (hamVecField H₀ f₀))
    (hVn : ∀ i : Fin m, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (hamVecField (H_noise i) (f_noise i)))
    (Δt : ℝ) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun y : (PhaseSpace n × ConfigSpace m) × PhaseSpace n ↦
        y.2 - paramMidpointStepOp H₀ f₀ H_noise f_noise Δt y.1.2 y.1.1 y.2) := by
  have heq : (fun y : (PhaseSpace n × ConfigSpace m) × PhaseSpace n ↦
        y.2 - paramMidpointStepOp H₀ f₀ H_noise f_noise Δt y.1.2 y.1.1 y.2) =
      fun y : (PhaseSpace n × ConfigSpace m) × PhaseSpace n ↦
        y.2 - (y.1.1 + Δt • hamVecField H₀ f₀ (phaseMidpoint y.1.1 y.2) +
          ∑ i : Fin m, y.1.2 i • hamVecField (H_noise i) (f_noise i)
            (phaseMidpoint y.1.1 y.2)) :=
    funext fun y ↦ by rw [paramMidpointStepOp_eq_hamVecField]
  rw [heq]
  have hmid : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun y : (PhaseSpace n × ConfigSpace m) × PhaseSpace n ↦ phaseMidpoint y.1.1 y.2) :=
    (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
      (contDiff_fst.comp contDiff_snd)).const_smul (1 / 2 : ℝ)).prodMk
      (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
        (contDiff_snd.comp contDiff_snd)).const_smul (1 / 2 : ℝ))
  have hsum : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun y : (PhaseSpace n × ConfigSpace m) × PhaseSpace n ↦
        ∑ i : Fin m, y.1.2 i • hamVecField (H_noise i) (f_noise i)
          (phaseMidpoint y.1.1 y.2)) := by
    refine ContDiff.sum fun i _ ↦ ?_
    let pr : ConfigSpace m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    exact (pr.contDiff.comp (contDiff_snd.comp contDiff_fst)).smul ((hVn i).comp hmid)
  exact contDiff_snd.sub
    (((contDiff_fst.comp contDiff_fst).add ((hV₀.comp hmid).const_smul Δt)).add hsum)

/-- **Local Existence, Uniqueness, and Joint $C^{r+1}$ Regularity of the Parameter-Dependent
Midpoint Map (`paramMidpointMap`)**:
given $H_0, H_i \in C^{r+2}$ and $f_0, f_i \in C^{r+1}$, for every compact `K : Set (PhaseSpace n)`,
there exist `δ_t > 0`, `δ_μ > 0`, and an open neighborhood `U ⊇ K` such that on `U ×ˢ ball 0 δ_μ`
for every `|Δt| < δ_t`, `paramMidpointMap` solves `IsParamMidpointStep` and is jointly $C^{r+1}$. -/
theorem exists_isOpen_contDiffOn_paramMidpointMap {n m r : ℕ}
    {H₀ : PhaseSpace n → ℝ} {f₀ : PhaseSpace n → ConfigSpace n}
    {H_noise : Fin m → PhaseSpace n → ℝ} {f_noise : Fin m → PhaseSpace n → ConfigSpace n}
    (hH₀ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H₀)
    (hHn : ∀ i : Fin m, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (H_noise i))
    (hf₀ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f₀)
    (hfn : ∀ i : Fin m, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (f_noise i))
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    ∃ (δ_t δ_μ : ℝ) (U : Set (PhaseSpace n)),
      0 < δ_t ∧ 0 < δ_μ ∧ IsOpen U ∧ K ⊆ U ∧
      (∀ Δt : ℝ, |Δt| < δ_t → ∀ z ∈ U, ∀ μ ∈ Metric.ball (0 : ConfigSpace m) δ_μ,
        IsParamMidpointStep H₀ f₀ H_noise f_noise Δt μ z
          (paramMidpointMap H₀ f₀ H_noise f_noise Δt (z, μ))) ∧
      (∀ Δt : ℝ, |Δt| < δ_t →
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramMidpointMap H₀ f₀ H_noise f_noise Δt)
          (U ×ˢ Metric.ball (0 : ConfigSpace m) δ_μ)) := by
  have hr1_ge : (1 : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have hV₀_cr := contDiff_hamVecField hH₀ hf₀
  have hVn_cr := fun i : Fin m ↦ contDiff_hamVecField (hHn i) (hfn i)
  have hV₀_c1 : ContDiff ℝ 1 (hamVecField H₀ f₀) := hV₀_cr.of_le hr1_ge
  have hVn_c1 : ∀ i : Fin m, ContDiff ℝ 1 (hamVecField (H_noise i) (f_noise i)) := fun i ↦
    (hVn_cr i).of_le hr1_ge
  obtain ⟨R₀, hR₀_pos, hK_bdd⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ K, ‖z‖ ≤ R₀ :=
    hK.isBounded.exists_pos_norm_le
  set B_K : Set (PhaseSpace n) := Metric.closedBall (0 : PhaseSpace n) (R₀ + 3)
  have hBK_comp : IsCompact B_K := isCompact_closedBall (0 : PhaseSpace n) (R₀ + 3)
  have hBK_conv : Convex ℝ B_K := convex_closedBall (0 : PhaseSpace n) (R₀ + 3)
  obtain ⟨M₀, L₀, hM₀_nn, hL₀_nn, hM₀, hL₀⟩ :=
    exists_norm_and_fderiv_bound_on_compact hV₀_c1 hBK_comp
  choose M_n L_n hMn_nn hLn_nn hMn hLn using fun i : Fin m ↦
    exists_norm_and_fderiv_bound_on_compact (hVn_c1 i) hBK_comp
  set M_tot : ℝ := M₀ + ∑ i : Fin m, M_n i + 1
  set L_tot : ℝ := L₀ + ∑ i : Fin m, L_n i + 1
  have hM_tot_pos : 0 < M_tot := by
    dsimp [M_tot]; have : 0 ≤ ∑ i : Fin m, M_n i := Finset.sum_nonneg fun i _ ↦ hMn_nn i; linarith
  have hL_tot_pos : 0 < L_tot := by
    dsimp [L_tot]; have : 0 ≤ ∑ i : Fin m, L_n i := Finset.sum_nonneg fun i _ ↦ hLn_nn i; linarith
  set δ : ℝ := min (1 / (2 * M_tot)) (1 / L_tot)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set U : Set (PhaseSpace n) := Metric.ball (0 : PhaseSpace n) (R₀ + 1)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hKU : K ⊆ U := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hK_bdd z hz]
  have hlipV₀ : ∀ w₁ ∈ B_K, ∀ w₂ ∈ B_K,
      ‖hamVecField H₀ f₀ w₁ - hamVecField H₀ f₀ w₂‖ ≤ L₀ * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦
    hBK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hV₀_c1.differentiable one_ne_zero x) (fun x hx ↦ hL₀ x hx) hw₂ hw₁
  have hlipVn : ∀ i : Fin m, ∀ w₁ ∈ B_K, ∀ w₂ ∈ B_K,
      ‖hamVecField (H_noise i) (f_noise i) w₁ - hamVecField (H_noise i) (f_noise i) w₂‖ ≤
        L_n i * ‖w₁ - w₂‖ := fun i w₁ hw₁ w₂ hw₂ ↦
    hBK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hVn_c1 i).differentiable one_ne_zero x) (fun x hx ↦ hLn i x hx) hw₂ hw₁
  have h_ball_half : ∀ (Δt : ℝ), |Δt| < δ → ∀ z₀ ∈ U, ∀ μ ∈ Metric.ball (0 : ConfigSpace m) δ,
      IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt μ z₀ 1 ∧
        dist (paramMidpointMap H₀ f₀ H_noise f_noise Δt (z₀, μ)) z₀ ≤ 1 / 2 := by
    intro Δt hΔt z₀ hz₀ μ hμ
    have hδ_M : δ ≤ 1 / (2 * M_tot) := min_le_left _ _
    have hδ_L : δ ≤ 1 / L_tot := min_le_right _ _
    have hmaps_half : ∀ z₁ ∈ Metric.closedBall z₀ 1,
        dist (paramMidpointStepOp H₀ f₀ H_noise f_noise Δt μ z₀ z₁) z₀ ≤ 1 / 2 := by
      intro z₁ hz₁
      have hmid_mem : phaseMidpoint z₀ z₁ ∈ B_K := phaseMidpoint_mem_ball_of_mem hz₀ hz₁
      rw [dist_eq_norm, paramMidpointStepOp_eq_hamVecField, add_assoc, add_sub_cancel_left]
      have hsum_le : M₀ + ∑ i : Fin m, M_n i ≤ M_tot := by dsimp [M_tot]; linarith
      calc ‖Δt • hamVecField H₀ f₀ (phaseMidpoint z₀ z₁) +
              ∑ i : Fin m, μ i • hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₁)‖
          ≤ δ * (M₀ + ∑ i : Fin m, M_n i) :=
            norm_linComb_le_of_bound hΔt.le hμ hM₀_nn hMn_nn (hM₀ _ hmid_mem)
              fun i ↦ hMn i _ hmid_mem
        _ ≤ (1 / (2 * M_tot)) * M_tot :=
            mul_le_mul hδ_M hsum_le (add_nonneg hM₀_nn (Finset.sum_nonneg fun i _ ↦ hMn_nn i))
              (by positivity)
        _ = 1 / 2 := by field_simp
    have hball : IsMidpointContractionBall H₀ f₀ H_noise f_noise Δt μ z₀ 1 := by
      refine ⟨zero_lt_one, fun z₁ hz₁ ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      · rw [Metric.mem_closedBall]; linarith [hmaps_half z₁ hz₁]
      · have hm₁ : phaseMidpoint z₀ z₁ ∈ B_K := phaseMidpoint_mem_ball_of_mem hz₀ hz₁
        have hm₂ : phaseMidpoint z₀ z₂ ∈ B_K := phaseMidpoint_mem_ball_of_mem hz₀ hz₂
        rw [dist_eq_norm, paramMidpointStepOp_eq_hamVecField, paramMidpointStepOp_eq_hamVecField]
        have hsub_eq :
            (z₀ + Δt • hamVecField H₀ f₀ (phaseMidpoint z₀ z₁) +
              ∑ i : Fin m, μ i • hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₁)) -
            (z₀ + Δt • hamVecField H₀ f₀ (phaseMidpoint z₀ z₂) +
              ∑ i : Fin m, μ i • hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₂)) =
            Δt • (hamVecField H₀ f₀ (phaseMidpoint z₀ z₁) -
              hamVecField H₀ f₀ (phaseMidpoint z₀ z₂)) +
            ∑ i : Fin m, μ i • (hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₁) -
              hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₂)) := by
          simp only [smul_sub, Finset.sum_sub_distrib]; abel
        rw [hsub_eq]
        have hLsum_le : L₀ + ∑ i : Fin m, L_n i ≤ L_tot := by dsimp [L_tot]; linarith
        have h1 : δ * (L₀ + ∑ i : Fin m, L_n i) ≤ (1 / L_tot) * L_tot :=
          mul_le_mul hδ_L hLsum_le (add_nonneg hL₀_nn (Finset.sum_nonneg fun i _ ↦ hLn_nn i))
            (by positivity)
        calc ‖Δt • (hamVecField H₀ f₀ (phaseMidpoint z₀ z₁) -
                hamVecField H₀ f₀ (phaseMidpoint z₀ z₂)) +
              ∑ i : Fin m, μ i • (hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₁) -
                hamVecField (H_noise i) (f_noise i) (phaseMidpoint z₀ z₂))‖
            ≤ δ * (L₀ * ‖phaseMidpoint z₀ z₁ - phaseMidpoint z₀ z₂‖ +
                ∑ i : Fin m, L_n i * ‖phaseMidpoint z₀ z₁ - phaseMidpoint z₀ z₂‖) :=
              norm_linComb_le_of_bound hΔt.le hμ
                (mul_nonneg hL₀_nn (norm_nonneg _))
                (fun i ↦ mul_nonneg (hLn_nn i) (norm_nonneg _))
                (hlipV₀ _ hm₁ _ hm₂) (fun i ↦ hlipVn i _ hm₁ _ hm₂)
          _ = (δ * (L₀ + ∑ i : Fin m, L_n i)) *
                ‖phaseMidpoint z₀ z₁ - phaseMidpoint z₀ z₂‖ := by
              rw [← Finset.sum_mul, ← add_mul]; ring
          _ ≤ ((1 / L_tot) * L_tot) * ((1 / 2 : ℝ) * dist z₁ z₂) := by
              rw [← dist_eq_norm, dist_phaseMidpoint_right]
              exact mul_le_mul h1 le_rfl (mul_nonneg (by norm_num) dist_nonneg) (by positivity)
          _ = (1 / 2 : ℝ) * dist z₁ z₂ := by field_simp
    refine ⟨hball, ?_⟩
    obtain ⟨hmem, hst, _⟩ :=
      paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise Δt (z₀, μ) hball
    rw [← (isParamMidpointStep_iff_stepOp_eq H₀ f₀ H_noise f_noise Δt μ z₀ _).mp hst]
    exact hmaps_half _ hmem
  refine ⟨δ, δ, U, hδ_pos, hδ_pos, hU_open, hKU, ?_, ?_⟩
  · intro Δt hΔt z hz μ hμ
    exact (paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise Δt (z, μ)
      (h_ball_half Δt hΔt z hz μ hμ).1).2.1
  · intro Δt hΔt
    set S : Set (PhaseSpace n × ConfigSpace m) := U ×ˢ Metric.ball (0 : ConfigSpace m) δ
    have hS_open : IsOpen S := hU_open.prod Metric.isOpen_ball
    let R : (PhaseSpace n × ConfigSpace m) × PhaseSpace n → PhaseSpace n := fun y ↦
      y.2 - paramMidpointStepOp H₀ f₀ H_noise f_noise Δt y.1.2 y.1.1 y.2
    have hR_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) R :=
      contDiff_paramMidpointResidual hV₀_cr hVn_cr Δt
    intro x₀ hx₀
    set z₁₀ : PhaseSpace n := paramMidpointMap H₀ f₀ H_noise f_noise Δt x₀
    have hz₁₀_mem : z₁₀ ∈ Metric.closedBall x₀.1 1 :=
      (paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise Δt x₀
        (h_ball_half Δt hΔt x₀.1 hx₀.1 x₀.2 hx₀.2).1).1
    have hR₀ : R (x₀, z₁₀) = 0 := by
      dsimp [R, z₁₀]; rw [sub_eq_zero]
      exact ((isParamMidpointStep_iff_stepOp_eq H₀ f₀ H_noise f_noise Δt x₀.2 x₀.1 _).mp
        (paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise Δt x₀
          (h_ball_half Δt hΔt x₀.1 hx₀.1 x₀.2 hx₀.2).1).2.1).symm
    let A : PhaseSpace n →L[ℝ] PhaseSpace n :=
      (1 / 2 : ℝ) •
        (Δt • fderiv ℝ (hamVecField H₀ f₀) (phaseMidpoint x₀.1 z₁₀) +
          ∑ i : Fin m, x₀.2 i • fderiv ℝ (hamVecField (H_noise i) (f_noise i))
            (phaseMidpoint x₀.1 z₁₀))
    have hder_inr : fderiv ℝ R (x₀, z₁₀) ∘L
        ContinuousLinearMap.inr ℝ (PhaseSpace n × ConfigSpace m) (PhaseSpace n) =
        ContinuousLinearMap.id ℝ (PhaseSpace n) - A := by
      have hmid_z₁ : HasFDerivAt (fun z₁ : PhaseSpace n ↦ phaseMidpoint x₀.1 z₁)
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (PhaseSpace n)) z₁₀ := by
        have hsum := ((hasFDerivAt_const x₀.1 z₁₀).add
          (hasFDerivAt_id (𝕜 := ℝ) z₁₀)).const_smul (1 / 2 : ℝ)
        rw [zero_add] at hsum
        refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        exact Prod.ext (by simp) (by simp)
      have hvf_z₁ : ∀ (H : PhaseSpace n → ℝ) (f : PhaseSpace n → ConfigSpace n),
          ContDiff ℝ 1 (hamVecField H f) →
          HasFDerivAt (fun z₁ : PhaseSpace n ↦ hamVecField H f (phaseMidpoint x₀.1 z₁))
            ((fderiv ℝ (hamVecField H f) (phaseMidpoint x₀.1 z₁₀)).comp
              ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (PhaseSpace n))) z₁₀ := fun H f hV ↦
        (hV.differentiable one_ne_zero (phaseMidpoint x₀.1 z₁₀)).hasFDerivAt.comp z₁₀ hmid_z₁
      have hsum_z₁ : HasFDerivAt
          (fun z₁ : PhaseSpace n ↦
            ∑ i : Fin m, x₀.2 i • hamVecField (H_noise i) (f_noise i) (phaseMidpoint x₀.1 z₁))
          (∑ i : Fin m, x₀.2 i •
            ((fderiv ℝ (hamVecField (H_noise i) (f_noise i)) (phaseMidpoint x₀.1 z₁₀)).comp
              ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (PhaseSpace n)))) z₁₀ :=
        HasFDerivAt.fun_sum fun i _ ↦ (hvf_z₁ _ _ (hVn_c1 i)).const_smul (x₀.2 i)
      have hstep_z₁ : HasFDerivAt
          (fun z₁ : PhaseSpace n ↦ paramMidpointStepOp H₀ f₀ H_noise f_noise Δt x₀.2 x₀.1 z₁)
          A z₁₀ := by
        have h1 := ((hasFDerivAt_const x₀.1 z₁₀).add
          ((hvf_z₁ H₀ f₀ hV₀_c1).const_smul Δt)).add hsum_z₁
        rw [zero_add] at h1
        refine (h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
          (Filter.EventuallyEq.of_eq (funext fun z₁ ↦
            paramMidpointStepOp_eq_hamVecField H₀ f₀ H_noise f_noise Δt x₀.2 x₀.1 z₁))
        simp only [A, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_add, smul_smul, Finset.smul_sum, mul_comm]
      have hR_comp : HasFDerivAt (fun z₁ : PhaseSpace n ↦ R (x₀, z₁))
          ((fderiv ℝ R (x₀, z₁₀)).comp
            (ContinuousLinearMap.inr ℝ (PhaseSpace n × ConfigSpace m) (PhaseSpace n))) z₁₀ :=
        (hR_cd.differentiable (by norm_cast) (x₀, z₁₀)).hasFDerivAt.comp z₁₀
          ((hasFDerivAt_const x₀ z₁₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) z₁₀))
      exact hR_comp.unique ((hasFDerivAt_id (𝕜 := ℝ) z₁₀).sub hstep_z₁)
    have hA_half : ‖A‖ ≤ 1 / 2 := by
      have hmid_mem : phaseMidpoint x₀.1 z₁₀ ∈ B_K := phaseMidpoint_mem_ball_of_mem hx₀.1 hz₁₀_mem
      have hLsum_le : L₀ + ∑ i : Fin m, L_n i ≤ L_tot := by dsimp [L_tot]; linarith
      have hinner : ‖Δt • fderiv ℝ (hamVecField H₀ f₀) (phaseMidpoint x₀.1 z₁₀) +
          ∑ i : Fin m, x₀.2 i • fderiv ℝ (hamVecField (H_noise i) (f_noise i))
            (phaseMidpoint x₀.1 z₁₀)‖ ≤ 1 := by
        calc ‖Δt • fderiv ℝ (hamVecField H₀ f₀) (phaseMidpoint x₀.1 z₁₀) +
              ∑ i : Fin m, x₀.2 i • fderiv ℝ (hamVecField (H_noise i) (f_noise i))
                (phaseMidpoint x₀.1 z₁₀)‖
            ≤ δ * (L₀ + ∑ i : Fin m, L_n i) :=
              norm_linComb_le_of_bound hΔt.le hx₀.2 hL₀_nn hLn_nn (hL₀ _ hmid_mem)
                fun i ↦ hLn i _ hmid_mem
          _ ≤ (1 / L_tot) * L_tot :=
              mul_le_mul (min_le_right _ _) hLsum_le
                (add_nonneg hL₀_nn (Finset.sum_nonneg fun i _ ↦ hLn_nn i)) (by positivity)
          _ = 1 := by field_simp
      dsimp [A]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hi : (fderiv ℝ R (x₀, z₁₀) ∘L
        ContinuousLinearMap.inr ℝ (PhaseSpace n × ConfigSpace m) (PhaseSpace n)).IsInvertible := by
      rw [hder_inr]
      rcases subsingleton_or_nontrivial (PhaseSpace n) with _ | _
      · exact ⟨ContinuousLinearEquiv.refl ℝ (PhaseSpace n),
          ContinuousLinearMap.ext fun v ↦ Subsingleton.elim _ _⟩
      · refine ContinuousLinearMap.isInvertible_of_norm_sub_le_half
          (ContinuousLinearEquiv.refl ℝ (PhaseSpace n)) ?_
        have hsub_id : (ContinuousLinearMap.id ℝ (PhaseSpace n) - A) -
            (ContinuousLinearEquiv.refl ℝ (PhaseSpace n) : PhaseSpace n →L[ℝ] PhaseSpace n) = -A :=
          ContinuousLinearMap.ext fun v ↦ by simp
        rw [hsub_id, nnNorm_neg]
        have hrefl_pos : 0 < ‖((ContinuousLinearEquiv.refl ℝ (PhaseSpace n)).symm :
            PhaseSpace n →L[ℝ] PhaseSpace n)‖₊ := by
          rw [nnNorm_pos]
          intro h0
          obtain ⟨v, hv⟩ := exists_ne (0 : PhaseSpace n)
          exact hv (by simpa using DFunLike.congr_fun h0 v)
        have hrefl_le : ‖((ContinuousLinearEquiv.refl ℝ (PhaseSpace n)).symm :
            PhaseSpace n →L[ℝ] PhaseSpace n)‖₊ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hhalf : ‖A‖₊ ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; push_cast; exact hA_half
        exact hhalf.trans
          (div_le_div_of_nonneg_right ((one_le_inv₀ hrefl_pos).mpr hrefl_le) (by norm_num))
    have hn : (((r + 1 : ℕ) : ℕ∞) : ℕ∞ω) ≠ 0 := by norm_cast
    obtain ⟨W₀, hW₀_open, hx₀_W₀, hψ_cd⟩ :=
      hR_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ trivial hn hi
    set ψ := hR_cd.contDiffAt.implicitFunction hn hi
    have hψ_at : ψ x₀ = z₁₀ := hR_cd.contDiffAt.implicitFunction_apply_self hn hi
    have hψ_eq_R : ∀ᶠ x in 𝓝 x₀, R (x, ψ x) = 0 := by
      filter_upwards [hR_cd.contDiffAt.eventually_apply_implicitFunction hn hi] with x hx
      rwa [hR₀] at hx
    have hψ_ball : ∀ᶠ x in 𝓝 x₀, ψ x ∈ Metric.closedBall x.1 1 := by
      have hcont_dist : ContinuousAt (fun x : PhaseSpace n × ConfigSpace m ↦ dist (ψ x) x.1) x₀ :=
        ((hψ_cd.continuousOn.continuousAt (hW₀_open.mem_nhds hx₀_W₀)).dist
          continuous_fst.continuousAt)
      have hlt₀ : dist (ψ x₀) x₀.1 < 1 := by
        rw [hψ_at]; linarith [(h_ball_half Δt hΔt x₀.1 hx₀.1 x₀.2 hx₀.2).2]
      filter_upwards [hcont_dist.eventually (gt_mem_nhds hlt₀)] with x hx
      exact Metric.mem_closedBall.mpr hx.le
    have hev_eq : ψ =ᶠ[𝓝 x₀] paramMidpointMap H₀ f₀ H_noise f_noise Δt := by
      filter_upwards [hψ_eq_R, hψ_ball, hS_open.mem_nhds hx₀] with x hRx hbx hxS
      have hstep_x : IsParamMidpointStep H₀ f₀ H_noise f_noise Δt x.2 x.1 (ψ x) := by
        rw [isParamMidpointStep_iff_stepOp_eq]; exact (sub_eq_zero.mp hRx).symm
      exact (paramMidpointMap_spec_of_contractionBall H₀ f₀ H_noise f_noise Δt x
        (h_ball_half Δt hΔt x.1 hxS.1 x.2 hxS.2).1).2.2 (ψ x) hbx hstep_x
    exact ((hψ_cd.contDiffAt (hW₀_open.mem_nhds hx₀_W₀)).congr_of_eventuallyEq
      hev_eq.symm).contDiffWithinAt

/-- **Stochastic implicit midpoint discrete flow `F̂_{t₁, t₀}(w, z)` (Eq. 5.7)**:
`paramMidpointMap` evaluated at time step `Δt = t₁ - t₀` and parameter `μ = W(w, t₁) - W(w, t₀)`. -/
@[expose] noncomputable def stochMidpointFlow {Ω : Type*} {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z : PhaseSpace n) : PhaseSpace n :=
  paramMidpointMap H₀ f₀ H_noise f_noise (t₁ - t₀) (z, wienerIncrement W t₀ t₁ w)

theorem stochMidpointFlow_def {Ω : Type*} {n m : ℕ} (H₀ : PhaseSpace n → ℝ)
    (f₀ : PhaseSpace n → ConfigSpace n) (H_noise : Fin m → PhaseSpace n → ℝ)
    (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z : PhaseSpace n) :
    stochMidpointFlow H₀ f₀ H_noise f_noise W t₀ t₁ w z =
      paramMidpointMap H₀ f₀ H_noise f_noise (t₁ - t₀) (z, wienerIncrement W t₀ t₁ w) := rfl

/-- **Factorization of the Stochastic Midpoint Flow via the Parameter-Dependent Flow (Eq. 5.7)**:
`F̂_{t₁, t₀}(w, z) = φ_{t₁ - t₀}(z, W(w, t₁) - W(w, t₀))`. -/
@[simp, grind =] theorem stochMidpointFlow_eq_paramMidpointMap {Ω : Type*} {n m : ℕ}
    (H₀ : PhaseSpace n → ℝ) (f₀ : PhaseSpace n → ConfigSpace n)
    (H_noise : Fin m → PhaseSpace n → ℝ) (f_noise : Fin m → PhaseSpace n → ConfigSpace n)
    (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z : PhaseSpace n) :
    stochMidpointFlow H₀ f₀ H_noise f_noise W t₀ t₁ w z =
      paramMidpointMap H₀ f₀ H_noise f_noise (t₁ - t₀) (z, wienerIncrement W t₀ t₁ w) := rfl

/-- On the local contraction domain `|t₁ - t₀| < δ_t`, `z ∈ U`, and `‖ΔW‖ < δ_μ`,
`stochMidpointFlow` satisfies `IsStochasticMidpointStep` (Eq. 5.3). -/
theorem isStochasticMidpointStep_stochMidpointFlow {Ω : Type*} {n m : ℕ}
    {H₀ : PhaseSpace n → ℝ} {f₀ : PhaseSpace n → ConfigSpace n}
    {H_noise : Fin m → PhaseSpace n → ℝ} {f_noise : Fin m → PhaseSpace n → ConfigSpace n}
    (hH₀ : ContDiff ℝ (2 : ℕ∞) H₀)
    (hHn : ∀ i : Fin m, ContDiff ℝ (2 : ℕ∞) (H_noise i))
    (hf₀ : ContDiff ℝ (1 : ℕ∞) f₀)
    (hfn : ∀ i : Fin m, ContDiff ℝ (1 : ℕ∞) (f_noise i))
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    ∃ (δ_t δ_μ : ℝ) (U : Set (PhaseSpace n)),
      0 < δ_t ∧ 0 < δ_μ ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ (W : Ω → ℝ → ConfigSpace m) (t₀ t₁ : ℝ) (w : Ω) (z : PhaseSpace n),
        |t₁ - t₀| < δ_t → z ∈ U → ‖wienerIncrement W t₀ t₁ w‖ < δ_μ →
          IsStochasticMidpointStep H₀ f₀ H_noise f_noise W t₀ t₁ w z
            (stochMidpointFlow H₀ f₀ H_noise f_noise W t₀ t₁ w z) := by
  obtain ⟨δ_t, δ_μ, U, hδt, hδμ, hU, hKU, hstep, _⟩ :=
    exists_isOpen_contDiffOn_paramMidpointMap (r := 0) hH₀ hHn hf₀ hfn hK
  refine ⟨δ_t, δ_μ, U, hδt, hδμ, hU, hKU, fun W t₀ t₁ w z ht hz hW ↦ ?_⟩
  rw [isStochasticMidpointStep_iff, stochMidpointFlow_eq_paramMidpointMap]
  refine hstep (t₁ - t₀) ht z hz (wienerIncrement W t₀ t₁ w) ?_
  rwa [Metric.mem_ball, dist_zero_right]

end MidpointFlowAndIFT

end Papers.arxiv_2608_19688
end
