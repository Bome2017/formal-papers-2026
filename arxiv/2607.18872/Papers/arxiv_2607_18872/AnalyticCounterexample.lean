module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18872.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Function-Level Phase-Space Dynamics and Local-Analyticity Counterexample (`arXiv:2607.18872v2`)

Defines genuine function-level observables `PhaseSpace N → ℂ`, continuous linear symmetry
operators (`U(1)`, position/momentum/joint permutations, adjacent momentum swap, and collision
substitution), free-motion time derivative `freeTimeDerivFn`, and elastic collision conservation.
Proves `isFreeConservedFn_iff_isU1InvariantFn` and the Case-1 counterexample
`counterexample_local_analytic_hard_rods` refuting the claim at `main2_copy_.tex:496-501` that
local analyticity at the origin (and on the physical domain) suffices for Theorem 6.2.
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators ContDiff Topology

public section

/-! ## 1. Function-level phase space and polynomial evaluation bridge -/

/-- Real `2N`-dimensional phase space `(x_1, ..., x_N, p_1, ..., p_N) : PhaseVar N → ℝ`. -/
abbrev PhaseSpace (N : ℕ) : Type := PhaseVar N → ℝ

/-- Embed a real phase-space point `v : PhaseSpace N` into `PhaseVar N → ℂ`. -/
def toComplexPhase {N : ℕ} (v : PhaseSpace N) : PhaseVar N → ℂ :=
  fun j => (v j : ℂ)

theorem toComplexPhase_def {N : ℕ} (v : PhaseSpace N) :
    toComplexPhase v = fun j => (v j : ℂ) := by rfl

@[simp]
theorem toComplexPhase_apply {N : ℕ} (v : PhaseSpace N) (j : PhaseVar N) :
    toComplexPhase v j = (v j : ℂ) := by rfl

@[simp]
theorem toComplexPhase_zero {N : ℕ} :
    toComplexPhase (0 : PhaseSpace N) = 0 := by
  ext j; simp

@[simp]
theorem toComplexPhase_add {N : ℕ} (v w : PhaseSpace N) :
    toComplexPhase (v + w) = toComplexPhase v + toComplexPhase w := by
  ext j; simp

@[simp]
theorem toComplexPhase_smul {N : ℕ} (c : ℝ) (v : PhaseSpace N) :
    toComplexPhase (c • v) = (c : ℂ) • toComplexPhase v := by
  ext j; simp

@[simp]
theorem eval_toComplexPhase_xVar {N : ℕ} (v : PhaseSpace N) (i : Fin N) :
    MvPolynomial.eval (toComplexPhase v) (xVar i) = (v (Sum.inl i) : ℂ) := by
  simp [xVar_def]

@[simp]
theorem eval_toComplexPhase_pVar {N : ℕ} (v : PhaseSpace N) (i : Fin N) :
    MvPolynomial.eval (toComplexPhase v) (pVar i) = (v (Sum.inr i) : ℂ) := by
  simp [pVar_def]

/-! ## 2. Continuous linear phase-space symmetries and collision maps -/

/-- `U(1)` phase-space rotation `(x_i, p_i) ↦ (x_i cos θ + p_i sin θ, -x_i sin θ + p_i cos θ)`. -/
noncomputable def u1Vec {N : ℕ} (θ : ℝ) (v : PhaseSpace N) : PhaseSpace N
  | Sum.inl i => Real.cos θ * v (Sum.inl i) + Real.sin θ * v (Sum.inr i)
  | Sum.inr i => -Real.sin θ * v (Sum.inl i) + Real.cos θ * v (Sum.inr i)

@[simp]
theorem u1Vec_inl {N : ℕ} (θ : ℝ) (v : PhaseSpace N) (i : Fin N) :
    u1Vec θ v (Sum.inl i) = Real.cos θ * v (Sum.inl i) + Real.sin θ * v (Sum.inr i) := by rfl

@[simp]
theorem u1Vec_inr {N : ℕ} (θ : ℝ) (v : PhaseSpace N) (i : Fin N) :
    u1Vec θ v (Sum.inr i) = -Real.sin θ * v (Sum.inl i) + Real.cos θ * v (Sum.inr i) := by rfl

@[simp]
theorem u1Vec_zero {N : ℕ} (v : PhaseSpace N) : u1Vec 0 v = v := by
  ext x; cases x <;> simp

theorem u1Vec_add {N : ℕ} (θ₁ θ₂ : ℝ) (v : PhaseSpace N) :
    u1Vec (θ₁ + θ₂) v = u1Vec θ₁ (u1Vec θ₂ v) := by
  ext x
  cases x with
  | inl i => simp only [u1Vec_inl, u1Vec_inr, Real.cos_add, Real.sin_add]; ring
  | inr i => simp only [u1Vec_inl, u1Vec_inr, Real.cos_add, Real.sin_add]; ring

theorem u1Vec_smul {N : ℕ} (θ c : ℝ) (v : PhaseSpace N) :
    u1Vec θ (c • v) = c • u1Vec θ v := by
  ext x
  cases x with
  | inl i => simp only [u1Vec_inl, Pi.smul_apply, smul_eq_mul]; ring
  | inr i => simp only [u1Vec_inr, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuous linear map realizing `u1Vec θ`. -/
noncomputable def u1Lin (N : ℕ) (θ : ℝ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.pi fun x => match x with
    | Sum.inl i =>
      Real.cos θ • ContinuousLinearMap.proj (R := ℝ) (Sum.inl i) +
        Real.sin θ • ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)
    | Sum.inr i =>
      (-Real.sin θ) • ContinuousLinearMap.proj (R := ℝ) (Sum.inl i) +
        Real.cos θ • ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)

@[simp]
theorem u1Lin_apply {N : ℕ} (θ : ℝ) (v : PhaseSpace N) : u1Lin N θ v = u1Vec θ v := by
  ext x; cases x <;> simp [u1Lin]

theorem eval_toComplexPhase_u1Action {N : ℕ} (θ : ℝ) (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (u1Action θ P) =
      MvPolynomial.eval (toComplexPhase (u1Vec θ v)) P := by
  have hcomp :
      (MvPolynomial.aeval (toComplexPhase v)).comp (u1Action θ) =
        MvPolynomial.aeval (toComplexPhase (u1Vec θ v)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval]
    cases x with
    | inl i => rw [← xVar_def, u1Action_xVar]; simp [Algebra.smul_def]
    | inr i => rw [← pVar_def, u1Action_pVar]; simp [Algebra.smul_def]
  exact DFunLike.congr_fun hcomp P

/-- Position permutation `S_N^{(x)}` on `PhaseSpace N`: `(x_i, p_i) ↦ (x_{σ(i)}, p_i)`. -/
def posPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) : PhaseSpace N :=
  fun x => v (Sum.map σ id x)

@[simp]
theorem posPermVec_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    posPermVec σ v (Sum.inl i) = v (Sum.inl (σ i)) := by rfl

@[simp]
theorem posPermVec_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    posPermVec σ v (Sum.inr i) = v (Sum.inr i) := by rfl

/-- Continuous linear map realizing `posPermVec σ`. -/
def posPermLin (N : ℕ) (σ : Equiv.Perm (Fin N)) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (Sum.map σ id x)

@[simp]
theorem posPermLin_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    posPermLin N σ v = posPermVec σ v := by rfl

theorem eval_toComplexPhase_posPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (posPermAction σ P) =
      MvPolynomial.eval (toComplexPhase (posPermVec σ v)) P := by
  rw [posPermAction_def, MvPolynomial.eval_rename]; rfl

/-- Momentum permutation `S_N^{(p)}` on `PhaseSpace N`: `(x_i, p_i) ↦ (x_i, p_{σ(i)})`. -/
def momPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) : PhaseSpace N :=
  fun x => v (Sum.map id σ x)

@[simp]
theorem momPermVec_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    momPermVec σ v (Sum.inl i) = v (Sum.inl i) := by rfl

@[simp]
theorem momPermVec_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    momPermVec σ v (Sum.inr i) = v (Sum.inr (σ i)) := by rfl

/-- Continuous linear map realizing `momPermVec σ`. -/
def momPermLin (N : ℕ) (σ : Equiv.Perm (Fin N)) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (Sum.map id σ x)

@[simp]
theorem momPermLin_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    momPermLin N σ v = momPermVec σ v := by rfl

theorem eval_toComplexPhase_momPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (momPermAction σ P) =
      MvPolynomial.eval (toComplexPhase (momPermVec σ v)) P := by
  rw [momPermAction_def, MvPolynomial.eval_rename]; rfl

/-- The `U(1)` rotation at `π / 2` intertwines position and momentum permutations. -/
theorem u1Vec_pi_div_two_comp_posPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    u1Vec (Real.pi / 2) (posPermVec σ v) = momPermVec σ (u1Vec (Real.pi / 2) v) := by
  ext x; cases x <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Joint permutation `S_N^{(x,p)}` on `PhaseSpace N`. -/
def jointPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) : PhaseSpace N :=
  fun x => v (Sum.map σ σ x)

@[simp]
theorem jointPermVec_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    jointPermVec σ v (Sum.inl i) = v (Sum.inl (σ i)) := by rfl

@[simp]
theorem jointPermVec_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) (i : Fin N) :
    jointPermVec σ v (Sum.inr i) = v (Sum.inr (σ i)) := by rfl

/-- Continuous linear map realizing `jointPermVec σ`. -/
def jointPermLin (N : ℕ) (σ : Equiv.Perm (Fin N)) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (Sum.map σ σ x)

@[simp]
theorem jointPermLin_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    jointPermLin N σ v = jointPermVec σ v := by rfl

theorem eval_toComplexPhase_jointPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (jointPermAction σ P) =
      MvPolynomial.eval (toComplexPhase (jointPermVec σ v)) P := by
  rw [jointPermAction_def, MvPolynomial.eval_rename]; rfl

/-- Conjugation of a momentum permutation by a joint permutation on `PhaseSpace N`. -/
theorem jointPermVec_conj_momPermVec {N : ℕ} (ρ σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    jointPermVec ρ⁻¹ (momPermVec σ (jointPermVec ρ v)) = momPermVec (ρ * σ * ρ⁻¹) v := by
  ext x; cases x with
  | inl i => simp
  | inr i => simp [Equiv.Perm.mul_apply]

/-- Adjacent momentum swap `p_n ↔ p_{n+1}` on `PhaseSpace N`. -/
def adjMomSwapVec {N : ℕ} (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N) : PhaseSpace N :=
  momPermVec (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) v

theorem adjMomSwapVec_eq_momPermVec {N : ℕ} (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N) :
    adjMomSwapVec n hn v = momPermVec (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) v := by rfl

/-- Continuous linear map realizing `adjMomSwapVec n hn`. -/
def adjMomSwapLin (N n : ℕ) (hn : n + 1 < N) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  momPermLin N (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩)

@[simp]
theorem adjMomSwapLin_apply {N n : ℕ} (hn : n + 1 < N) (v : PhaseSpace N) :
    adjMomSwapLin N n hn v = adjMomSwapVec n hn v := by rfl

theorem eval_toComplexPhase_adjMomSwap {N : ℕ} (n : ℕ) (hn : n + 1 < N)
    (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (adjMomSwap n hn P) =
      MvPolynomial.eval (toComplexPhase (adjMomSwapVec n hn v)) P := by
  rw [adjMomSwap_def, MvPolynomial.eval_rename]; rfl

/-- Collision-surface substitution setting `x_{n+1} ↦ x_n + b` on `PhaseSpace N`. -/
def collisionSubstVec {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (v : PhaseSpace N) :
    PhaseSpace N
  | Sum.inl i => if i = ⟨n + 1, hn⟩ then v (Sum.inl ⟨n, by omega⟩) + b else v (Sum.inl i)
  | Sum.inr i => v (Sum.inr i)

@[simp]
theorem collisionSubstVec_inl {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (v : PhaseSpace N) (i : Fin N) :
    collisionSubstVec n hn b v (Sum.inl i) =
      if i = ⟨n + 1, hn⟩ then v (Sum.inl ⟨n, by omega⟩) + b else v (Sum.inl i) := by rfl

@[simp]
theorem collisionSubstVec_inr {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (v : PhaseSpace N) (i : Fin N) :
    collisionSubstVec n hn b v (Sum.inr i) = v (Sum.inr i) := by rfl

/-- Continuous linear map realizing `collisionSubstVec n hn 0`. -/
def collisionSubstZeroLin (N n : ℕ) (hn : n + 1 < N) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.pi fun x => match x with
    | Sum.inl i =>
      if i = ⟨n + 1, hn⟩ then ContinuousLinearMap.proj (R := ℝ) (Sum.inl ⟨n, by omega⟩)
      else ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)
    | Sum.inr i => ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)

@[simp]
theorem collisionSubstZeroLin_apply {N n : ℕ} (hn : n + 1 < N) (v : PhaseSpace N) :
    collisionSubstZeroLin N n hn v = collisionSubstVec n hn 0 v := by
  ext x; cases x with
  | inl i => by_cases hi : i = ⟨n + 1, hn⟩ <;> simp [collisionSubstZeroLin, hi]
  | inr i => simp [collisionSubstZeroLin]

theorem eval_toComplexPhase_collisionSubst {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (v : PhaseSpace N) (P : PhasePoly N) :
    MvPolynomial.eval (toComplexPhase v) (collisionSubst n hn b P) =
      MvPolynomial.eval (toComplexPhase (collisionSubstVec n hn b v)) P := by
  have hcomp :
      (MvPolynomial.aeval (toComplexPhase v)).comp (collisionSubst n hn b) =
        MvPolynomial.aeval (toComplexPhase (collisionSubstVec n hn b v)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval]
    cases x with
    | inl i =>
      rw [← xVar_def, collisionSubst_xVar]
      by_cases hi : i = ⟨n + 1, hn⟩ <;> simp [hi]
    | inr i =>
      rw [← pVar_def, collisionSubst_pVar]; simp
  exact DFunLike.congr_fun hcomp P

/-! ## 3. Function-level energies and conservation predicates -/

/-- Total energy `E(v) = \sum_{i=1}^N (x_i^2 + p_i^2)` on `PhaseSpace N`. -/
def energyFn {N : ℕ} (v : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2)

theorem energyFn_def {N : ℕ} (v : PhaseSpace N) :
    energyFn v = ∑ i : Fin N, (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2) := by rfl

@[simp]
theorem eval_toComplexPhase_totalEnergy {N : ℕ} (v : PhaseSpace N) :
    MvPolynomial.eval (toComplexPhase v) (totalEnergy N) = (energyFn v : ℂ) := by
  simp [totalEnergy_def, energyFn_def]

theorem energyFn_nonneg {N : ℕ} (v : PhaseSpace N) : 0 ≤ energyFn v :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem energyFn_u1Vec {N : ℕ} (θ : ℝ) (v : PhaseSpace N) :
    energyFn (u1Vec θ v) = energyFn v := by
  simp only [energyFn_def, u1Vec_inl, u1Vec_inr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2) * htrig

theorem energyFn_momPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    energyFn (momPermVec σ v) = energyFn v := by
  simp only [energyFn_def, momPermVec_inl, momPermVec_inr, Finset.sum_add_distrib]
  congr 1; exact Equiv.sum_comp σ fun i => v (Sum.inr i) ^ 2

theorem energyFn_posPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    energyFn (posPermVec σ v) = energyFn v := by
  simp only [energyFn_def, posPermVec_inl, posPermVec_inr, Finset.sum_add_distrib]
  congr 1; exact Equiv.sum_comp σ fun i => v (Sum.inl i) ^ 2

theorem energyFn_adjMomSwapVec {N : ℕ} (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N) :
    energyFn (adjMomSwapVec n hn v) = energyFn v :=
  energyFn_momPermVec _ v

/-- Center-of-mass energy `E_{\mathrm{cm}}(v) = (\sum x_i)^2 + (\sum p_i)^2`. -/
def comEnergyFn {N : ℕ} (v : PhaseSpace N) : ℝ :=
  (∑ i : Fin N, v (Sum.inl i)) ^ 2 + (∑ i : Fin N, v (Sum.inr i)) ^ 2

theorem comEnergyFn_def {N : ℕ} (v : PhaseSpace N) :
    comEnergyFn v = (∑ i : Fin N, v (Sum.inl i)) ^ 2 + (∑ i : Fin N, v (Sum.inr i)) ^ 2 := by
  rfl

@[simp]
theorem eval_toComplexPhase_comEnergy {N : ℕ} (v : PhaseSpace N) :
    MvPolynomial.eval (toComplexPhase v) (comEnergy N) = (comEnergyFn v : ℂ) := by
  simp [comEnergy_def, comEnergyFn_def]

theorem comEnergyFn_momPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    comEnergyFn (momPermVec σ v) = comEnergyFn v := by
  simp only [comEnergyFn_def, momPermVec_inl, momPermVec_inr]
  rw [Equiv.sum_comp σ fun i => v (Sum.inr i)]

theorem comEnergyFn_posPermVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    comEnergyFn (posPermVec σ v) = comEnergyFn v := by
  simp only [comEnergyFn_def, posPermVec_inl, posPermVec_inr]
  rw [Equiv.sum_comp σ fun i => v (Sum.inl i)]

/-- Free-motion time derivative
`\dot{f}(v) = \sum_i (p_i \partial_{x_i} f - x_i \partial_{p_i} f)`. -/
noncomputable def freeTimeDerivFn {N : ℕ} (f : PhaseSpace N → ℂ) (v : PhaseSpace N) : ℂ :=
  ∑ i : Fin N,
    ((v (Sum.inr i) : ℂ) * fderiv ℝ f v (Pi.single (Sum.inl i) 1) -
      (v (Sum.inl i) : ℂ) * fderiv ℝ f v (Pi.single (Sum.inr i) 1))

theorem freeTimeDerivFn_def {N : ℕ} (f : PhaseSpace N → ℂ) (v : PhaseSpace N) :
    freeTimeDerivFn f v =
      ∑ i : Fin N,
        ((v (Sum.inr i) : ℂ) * fderiv ℝ f v (Pi.single (Sum.inl i) 1) -
          (v (Sum.inl i) : ℂ) * fderiv ℝ f v (Pi.single (Sum.inr i) 1)) := by rfl

/-- Conservation during free harmonic motion for functions `f : PhaseSpace N → ℂ`. -/
def IsFreeConservedFn {N : ℕ} (f : PhaseSpace N → ℂ) : Prop :=
  Differentiable ℝ f ∧ ∀ v : PhaseSpace N, freeTimeDerivFn f v = 0

@[simp]
theorem isFreeConservedFn_iff {N : ℕ} (f : PhaseSpace N → ℂ) :
    IsFreeConservedFn f ↔ Differentiable ℝ f ∧ ∀ v : PhaseSpace N, freeTimeDerivFn f v = 0 :=
  Iff.rfl

/-- Invariance of `f : PhaseSpace N → ℂ` under the phase-space `U(1)` rotation group. -/
def IsU1InvariantFn {N : ℕ} (f : PhaseSpace N → ℂ) : Prop :=
  ∀ (θ : ℝ) (v : PhaseSpace N), f (u1Vec θ v) = f v

@[simp]
theorem isU1InvariantFn_iff {N : ℕ} (f : PhaseSpace N → ℂ) :
    IsU1InvariantFn f ↔ ∀ (θ : ℝ) (v : PhaseSpace N), f (u1Vec θ v) = f v := Iff.rfl

private def freeHamFlowVec {N : ℕ} (w : PhaseSpace N) : PhaseSpace N
  | Sum.inl i => w (Sum.inr i)
  | Sum.inr i => -w (Sum.inl i)

private lemma freeHamFlowVec_eq_sum {N : ℕ} (w : PhaseSpace N) :
    freeHamFlowVec w =
      ∑ i : Fin N,
        (w (Sum.inr i) • Pi.single (Sum.inl i) (1 : ℝ) -
          w (Sum.inl i) • Pi.single (Sum.inr i) (1 : ℝ)) := by
  ext x
  cases x with
  | inl j => simp [freeHamFlowVec, Finset.sum_apply, Pi.single_apply]
  | inr j => simp [freeHamFlowVec, Finset.sum_apply, Pi.single_apply]

private lemma fderiv_freeHamFlowVec {N : ℕ} (f : PhaseSpace N → ℂ) (w : PhaseSpace N) :
    fderiv ℝ f w (freeHamFlowVec w) = freeTimeDerivFn f w := by
  rw [freeHamFlowVec_eq_sum, map_sum, freeTimeDerivFn_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private lemma hasDerivAt_u1Vec {N : ℕ} (v : PhaseSpace N) (θ : ℝ) :
    HasDerivAt (fun t => u1Vec t v) (freeHamFlowVec (u1Vec θ v)) θ := by
  rw [hasDerivAt_pi]
  intro x
  cases x with
  | inl i =>
    have h1 := ((Real.hasDerivAt_cos θ).mul_const (v (Sum.inl i))).add
      ((Real.hasDerivAt_sin θ).mul_const (v (Sum.inr i)))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · change -Real.sin θ * v (Sum.inl i) + Real.cos θ * v (Sum.inr i) =
        freeHamFlowVec (u1Vec θ v) (Sum.inl i)
      simp [freeHamFlowVec]
    · simp [u1Vec_inl]
  | inr i =>
    have h2 := (((Real.hasDerivAt_sin θ).mul_const (v (Sum.inl i))).neg).add
      ((Real.hasDerivAt_cos θ).mul_const (v (Sum.inr i)))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · change -(Real.cos θ * v (Sum.inl i)) + -Real.sin θ * v (Sum.inr i) =
        freeHamFlowVec (u1Vec θ v) (Sum.inr i)
      simp [freeHamFlowVec]; ring
    · simp [u1Vec_inr]

private lemma hasDerivAt_comp_u1Vec {N : ℕ} {f : PhaseSpace N → ℂ}
    (hf : Differentiable ℝ f) (v : PhaseSpace N) (θ : ℝ) :
    HasDerivAt (fun t => f (u1Vec t v)) (freeTimeDerivFn f (u1Vec θ v)) θ := by
  have h := (hf (u1Vec θ v)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_u1Vec v θ)
  rwa [fderiv_freeHamFlowVec] at h

/-- A differentiable function on `PhaseSpace N` is free-conserved iff it is `U(1)`-invariant. -/
theorem isFreeConservedFn_iff_isU1InvariantFn {N : ℕ} {f : PhaseSpace N → ℂ}
    (hf : Differentiable ℝ f) :
    IsFreeConservedFn f ↔ IsU1InvariantFn f := by
  constructor
  · intro hFree θ v
    have hderiv : ∀ t : ℝ, deriv (fun s => f (u1Vec s v)) t = 0 := fun t => by
      rw [(hasDerivAt_comp_u1Vec hf v t).deriv, hFree.2]
    have hdiff : Differentiable ℝ (fun s => f (u1Vec s v)) := fun t =>
      (hasDerivAt_comp_u1Vec hf v t).differentiableAt
    simpa [u1Vec_zero] using is_const_of_deriv_eq_zero hdiff hderiv θ 0
  · intro hU1
    refine ⟨hf, fun v => ?_⟩
    have hconst : HasDerivAt (fun t => f (u1Vec t v)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f v)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hU1 t v)
    simpa [u1Vec_zero] using (hasDerivAt_comp_u1Vec hf v 0).unique hconst

/-- Pair elastic collision conservation for `f : PhaseSpace N → ℂ` at pair `(n, n + 1)`. -/
def IsPairCollisionConservedFn {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (f : PhaseSpace N → ℂ) : Prop :=
  ∀ v : PhaseSpace N,
    f (collisionSubstVec n hn (contactDist a n hn) v) =
      f (adjMomSwapVec n hn (collisionSubstVec n hn (contactDist a n hn) v))

@[simp]
theorem isPairCollisionConservedFn_iff {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (f : PhaseSpace N → ℂ) :
    IsPairCollisionConservedFn a n hn f ↔
      ∀ v : PhaseSpace N,
        f (collisionSubstVec n hn (contactDist a n hn) v) =
          f (adjMomSwapVec n hn (collisionSubstVec n hn (contactDist a n hn) v)) :=
  Iff.rfl

/-- Full elastic collision conservation for `f : PhaseSpace N → ℂ`. -/
def IsCollisionConservedFn {N : ℕ} (a : Fin N → ℝ) (f : PhaseSpace N → ℂ) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConservedFn a n hn f

@[simp]
theorem isCollisionConservedFn_iff {N : ℕ} (a : Fin N → ℝ) (f : PhaseSpace N → ℂ) :
    IsCollisionConservedFn a f ↔
      ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConservedFn a n hn f :=
  Iff.rfl

/-- Invariance of `f : PhaseSpace N → ℂ` under `S_N^{(p)}`. -/
def IsMomPermInvariantFn {N : ℕ} (f : PhaseSpace N → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (momPermVec σ v) = f v

@[simp]
theorem isMomPermInvariantFn_iff {N : ℕ} (f : PhaseSpace N → ℂ) :
    IsMomPermInvariantFn f ↔
      ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (momPermVec σ v) = f v :=
  Iff.rfl

/-- Invariance of `f : PhaseSpace N → ℂ` under `S_N^{(x)}`. -/
def IsPosPermInvariantFn {N : ℕ} (f : PhaseSpace N → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (posPermVec σ v) = f v

@[simp]
theorem isPosPermInvariantFn_iff {N : ℕ} (f : PhaseSpace N → ℂ) :
    IsPosPermInvariantFn f ↔
      ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (posPermVec σ v) = f v :=
  Iff.rfl

/-- Invariance of `f : PhaseSpace N → ℂ` under `S_N^{(x,p)}`. -/
def IsJointPermInvariantFn {N : ℕ} (f : PhaseSpace N → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (jointPermVec σ v) = f v

@[simp]
theorem isJointPermInvariantFn_iff {N : ℕ} (f : PhaseSpace N → ℂ) :
    IsJointPermInvariantFn f ↔
      ∀ (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N), f (jointPermVec σ v) = f v :=
  Iff.rfl

/-- Under `U(1)` invariance, momentum-permutation invariance implies position-permutation
invariance on `PhaseSpace N → ℂ`. -/
theorem isPosPermInvariantFn_of_u1_momPerm {N : ℕ} {f : PhaseSpace N → ℂ}
    (hU1 : IsU1InvariantFn f) (hMom : IsMomPermInvariantFn f) :
    IsPosPermInvariantFn f := by
  intro σ v
  rw [← hU1 (Real.pi / 2) (posPermVec σ v), u1Vec_pi_div_two_comp_posPermVec, hMom σ,
    hU1 (Real.pi / 2) v]

/-! ## 4. Case-1 counterexample to the local-analyticity remark (`main2_copy_.tex:496-501`) -/

/-- Smooth (`C^\infty`) conserved quantity on `PhaseSpace 3` equal to `x_0^2 + p_0^2` near the
origin and `0` on `energyFn v ≥ 2` (hence throughout the physical domain for `a = (10, 10, 10)`),
refuting the local-analyticity claim at `main2_copy_.tex:496-501`. -/
noncomputable def localAnalyticCounterexample (v : PhaseSpace 3) : ℂ :=
  ((Real.smoothTransition (2 - energyFn v) *
      (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) : ℝ) : ℂ)

theorem localAnalyticCounterexample_def (v : PhaseSpace 3) :
    localAnalyticCounterexample v =
      ((Real.smoothTransition (2 - energyFn v) *
          (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) : ℝ) : ℂ) := by rfl

private lemma contDiff_coord {N : ℕ} (j : PhaseVar N) :
    ContDiff ℝ ∞ (fun v : PhaseSpace N => v j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PhaseVar N => ℝ) j).contDiff

private lemma contDiff_energyFn {N : ℕ} : ContDiff ℝ ∞ (energyFn (N := N)) :=
  ContDiff.sum fun i _ =>
    ((contDiff_coord (Sum.inl i)).pow 2).add ((contDiff_coord (Sum.inr i)).pow 2)

private lemma continuous_energyFn {N : ℕ} : Continuous (energyFn (N := N)) :=
  (contDiff_energyFn (N := N)).continuous

/-- `localAnalyticCounterexample` is globally `C^\infty` (`ContDiff ℝ ∞`). -/
theorem localAnalyticCounterexample_contDiff :
    ContDiff ℝ ∞ localAnalyticCounterexample := by
  have hE : ContDiff ℝ ∞ (fun v : PhaseSpace 3 => 2 - energyFn v) :=
    contDiff_const.sub contDiff_energyFn
  have hTr : ContDiff ℝ ∞ (fun v : PhaseSpace 3 => Real.smoothTransition (2 - energyFn v)) :=
    (@Real.smoothTransition.contDiff ⊤).comp hE
  have hQ : ContDiff ℝ ∞ (fun v : PhaseSpace 3 => v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) :=
    ((contDiff_coord (Sum.inl (0 : Fin 3))).pow 2).add
      ((contDiff_coord (Sum.inr (0 : Fin 3))).pow 2)
  exact Complex.ofRealCLM.contDiff.comp (hTr.mul hQ)

private lemma analyticAt_coordSq_zero (w : PhaseSpace 3) :
    AnalyticAt ℝ
      (fun v : PhaseSpace 3 => ((v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 : ℝ) : ℂ)) w := by
  have h0 : AnalyticAt ℝ (fun v : PhaseSpace 3 => v (Sum.inl 0)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PhaseVar 3 => ℝ)
      (Sum.inl (0 : Fin 3))).analyticAt w
  have h1 : AnalyticAt ℝ (fun v : PhaseSpace 3 => v (Sum.inr 0)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PhaseVar 3 => ℝ)
      (Sum.inr (0 : Fin 3))).analyticAt w
  exact (Complex.ofRealCLM.analyticAt _).comp ((h0.pow 2).add (h1.pow 2))

/-- `localAnalyticCounterexample` is real-analytic on an open neighborhood of the origin `0`. -/
theorem localAnalyticCounterexample_analyticAt_zero :
    AnalyticAt ℝ localAnalyticCounterexample 0 := by
  have hE0 : energyFn (0 : PhaseSpace 3) < 1 := by simp [energyFn_def]
  have hopen : ∀ᶠ v in 𝓝 (0 : PhaseSpace 3), energyFn v < 1 :=
    (continuous_energyFn.isOpen_preimage _ isOpen_Iio).mem_nhds hE0
  have heq : localAnalyticCounterexample =ᶠ[𝓝 (0 : PhaseSpace 3)]
      fun v : PhaseSpace 3 => ((v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hopen] with v hv
    simp [localAnalyticCounterexample, Real.smoothTransition.one_of_one_le (by linarith :
      1 ≤ 2 - energyFn v)]
  exact (analyticAt_coordSq_zero 0).congr heq.symm

private lemma energyFn_ge_50_of_sep {N : ℕ} {n : ℕ} (hn : n + 1 < N) {v : PhaseSpace N}
    (hsep : 10 ≤ v (Sum.inl ⟨n + 1, hn⟩) - v (Sum.inl ⟨n, by omega⟩)) :
    50 ≤ energyFn v := by
  let i₀ : Fin N := ⟨n, by omega⟩
  let i₁ : Fin N := ⟨n + 1, hn⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hsum :
      ∑ i ∈ ({i₀, i₁} : Finset (Fin N)), (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2) ≤
        energyFn v := by
    rw [energyFn_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpair :
      ∑ i ∈ ({i₀, i₁} : Finset (Fin N)), (v (Sum.inl i) ^ 2 + v (Sum.inr i) ^ 2) =
        (v (Sum.inl i₀) ^ 2 + v (Sum.inr i₀) ^ 2) +
          (v (Sum.inl i₁) ^ 2 + v (Sum.inr i₁) ^ 2) := Finset.sum_pair hne
  have hsq : 100 ≤ (v (Sum.inl i₁) - v (Sum.inl i₀)) ^ 2 := by nlinarith
  have hpos : 50 ≤ v (Sum.inl i₀) ^ 2 + v (Sum.inl i₁) ^ 2 := by
    have hid : 2 * (v (Sum.inl i₀) ^ 2 + v (Sum.inl i₁) ^ 2) =
        (v (Sum.inl i₁) - v (Sum.inl i₀)) ^ 2 + (v (Sum.inl i₁) + v (Sum.inl i₀)) ^ 2 := by ring
    nlinarith [sq_nonneg (v (Sum.inl i₁) + v (Sum.inl i₀))]
  linarith [sq_nonneg (v (Sum.inr i₀)), sq_nonneg (v (Sum.inr i₁))]

/-- `localAnalyticCounterexample` is real-analytic at every point of the physical hard-rod domain
for `a = (10, 10, 10)` (where it vanishes identically on a neighborhood). -/
theorem localAnalyticCounterexample_analyticAt_physical (v : PhaseSpace 3)
    (hv : ∀ (n : ℕ) (hn : n + 1 < 3),
      contactDist (fun _ : Fin 3 => (10 : ℝ)) n hn ≤
        v (Sum.inl ⟨n + 1, hn⟩) - v (Sum.inl ⟨n, by omega⟩)) :
    AnalyticAt ℝ localAnalyticCounterexample v := by
  have h0 := hv 0 (by omega)
  simp only [contactDist_def] at h0
  have hsep : 10 ≤ v (Sum.inl ⟨0 + 1, by omega⟩) - v (Sum.inl ⟨0, by omega⟩) := by linarith
  have hE : 2 < energyFn v := by linarith [energyFn_ge_50_of_sep (by omega) hsep]
  have hopen : ∀ᶠ w in 𝓝 v, 2 < energyFn w :=
    (continuous_energyFn.isOpen_preimage _ isOpen_Ioi).mem_nhds hE
  have heq : localAnalyticCounterexample =ᶠ[𝓝 v] 0 := by
    filter_upwards [hopen] with w hw
    simp [localAnalyticCounterexample, Real.smoothTransition.zero_of_nonpos (by linarith :
      2 - energyFn w ≤ 0)]
  exact analyticAt_const.congr heq.symm

/-- `localAnalyticCounterexample` is not globally real-analytic (`ContDiff ℝ ⊤` / `ω`) on
`PhaseSpace 3`. -/
theorem localAnalyticCounterexample_not_analyticOn_univ :
    ¬ ContDiff ℝ ⊤ localAnalyticCounterexample := by
  intro hω
  have han : AnalyticOnNhd ℝ localAnalyticCounterexample Set.univ :=
    contDiff_omega_iff_analyticOnNhd.mp hω
  let γCLM : ℝ →L[ℝ] PhaseSpace 3 :=
    ContinuousLinearMap.pi fun x => match x with
      | Sum.inl 1 => ContinuousLinearMap.id ℝ ℝ
      | _ => 0
  let γ : ℝ → PhaseSpace 3 := fun t => Pi.single (Sum.inl (0 : Fin 3)) 1 + γCLM t
  have hcomp_an : AnalyticOnNhd ℝ (localAnalyticCounterexample ∘ γ) Set.univ :=
    han.comp (fun t _ => analyticAt_const.add (γCLM.analyticAt t)) (Set.mapsTo_univ _ _)
  have hzero_Ioi : Set.EqOn (localAnalyticCounterexample ∘ γ) 0 (Set.Ioi (2 : ℝ)) := by
    intro t ht
    have ht' : 2 < t := ht
    have h1 : γ t (Sum.inl 0) = 1 := by simp [γ, γCLM]
    have h2 : γ t (Sum.inl 1) = t := by simp [γ, γCLM]
    have hEt : 2 ≤ energyFn (γ t) := by
      have hge : (γ t (Sum.inl 0) ^ 2 + γ t (Sum.inr 0) ^ 2) +
          (γ t (Sum.inl 1) ^ 2 + γ t (Sum.inr 1) ^ 2) ≤ energyFn (γ t) := by
        rw [energyFn_def, Fin.sum_univ_three]
        linarith [sq_nonneg (γ t (Sum.inl 2)), sq_nonneg (γ t (Sum.inr 2))]
      rw [h1, h2] at hge
      nlinarith [ht', sq_nonneg (γ t (Sum.inr 0)), sq_nonneg (γ t (Sum.inr 1))]
    simp [Function.comp_apply, localAnalyticCounterexample,
      Real.smoothTransition.zero_of_nonpos (by linarith : 2 - energyFn (γ t) ≤ 0)]
  have hsub : Set.Ioi (2 : ℝ) ⊆ {z | (localAnalyticCounterexample ∘ γ) z = 0} \ {2} :=
    fun t ht => ⟨hzero_Ioi ht, ne_of_gt ht⟩
  have hmem : (2 : ℝ) ∈ closure ({z | (localAnalyticCounterexample ∘ γ) z = 0} \ {2}) :=
    closure_mono hsub (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have h0_eq : (localAnalyticCounterexample ∘ γ) 0 = 0 :=
    hcomp_an.eqOn_zero_of_preconnected_of_mem_closure (z₀ := 2) isPreconnected_univ
      (Set.mem_univ 2) hmem (Set.mem_univ 0)
  have hE0 : energyFn (γ 0) = 1 := by
    rw [energyFn_def, Fin.sum_univ_three]; simp [γ, γCLM]
  have h2sub : (2 - energyFn (γ 0) : ℝ) = 1 := by rw [hE0]; norm_num
  have h0_val : (localAnalyticCounterexample ∘ γ) 0 = 1 := by
    rw [Function.comp_apply, localAnalyticCounterexample, h2sub]
    simp [γ, γCLM]
  rw [h0_val] at h0_eq
  exact one_ne_zero h0_eq

/-- Case-1 counterexample refuting the false local-analyticity remark at
`main2_copy_.tex:496-501`. For `N = 3` and `a = (10, 10, 10)`,
`localAnalyticCounterexample` is globally `C^\infty` (`ContDiff ℝ ∞`), real-analytic at the origin
`0` and at every point of the physical hard-rod domain, free-motion conserved (`U(1)`-invariant),
and elastically collision-conserved, yet it fails both `S_3^{(p)}` and `S_3^{(x)}` invariance
and is separated from `ℂ[E, E_{\mathrm{cm}}]` by explicit phase-space points `v₁, v₂`. -/
theorem counterexample_local_analytic_hard_rods :
    let a : Fin 3 → ℝ := fun _ => 10
    let f : PhaseSpace 3 → ℂ := localAnalyticCounterexample
    (∀ i, 0 ≤ a i) ∧ (∃ i, a i ≠ 0) ∧
    ContDiff ℝ ∞ f ∧ AnalyticAt ℝ f 0 ∧
    (∀ v : PhaseSpace 3,
      (∀ (n : ℕ) (hn : n + 1 < 3),
        contactDist a n hn ≤ v (Sum.inl ⟨n + 1, hn⟩) - v (Sum.inl ⟨n, by omega⟩)) →
      AnalyticAt ℝ f v) ∧
    IsU1InvariantFn f ∧ IsFreeConservedFn f ∧ IsCollisionConservedFn a f ∧
    ¬ IsMomPermInvariantFn f ∧ ¬ IsPosPermInvariantFn f ∧
    ∃ v₁ v₂ : PhaseSpace 3,
      energyFn v₁ = energyFn v₂ ∧ comEnergyFn v₁ = comEnergyFn v₂ ∧ f v₁ ≠ f v₂ := by
  intro a f
  have hU1 : IsU1InvariantFn f := by
    intro θ v
    simp only [f, localAnalyticCounterexample, energyFn_u1Vec, u1Vec_inl, u1Vec_inr]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsq : (Real.cos θ * v (Sum.inl 0) + Real.sin θ * v (Sum.inr 0)) ^ 2 +
        (-Real.sin θ * v (Sum.inl 0) + Real.cos θ * v (Sum.inr 0)) ^ 2 =
        v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := by
      linear_combination (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) * htrig
    rw [hsq]
  have hFree : IsFreeConservedFn f :=
    (isFreeConservedFn_iff_isU1InvariantFn
      (localAnalyticCounterexample_contDiff.differentiable (by decide))).mpr hU1
  have hColl : IsCollisionConservedFn a f := by
    intro n hn v
    let w := collisionSubstVec n hn (contactDist a n hn) v
    have hne : (⟨n, by omega⟩ : Fin 3) ≠ ⟨n + 1, hn⟩ := fun h => by
      have hv := congrArg Fin.val h; simp at hv
    have hw0 : w (Sum.inl ⟨n, by omega⟩) = v (Sum.inl ⟨n, by omega⟩) := by simp [w, hne]
    have hw1 : w (Sum.inl ⟨n + 1, hn⟩) = v (Sum.inl ⟨n, by omega⟩) + 10 := by
      simp [w, a, contactDist_def]
    have hsep : 10 ≤ w (Sum.inl ⟨n + 1, hn⟩) - w (Sum.inl ⟨n, by omega⟩) := by
      rw [hw0, hw1]; linarith
    have hEw : 2 ≤ energyFn w := by linarith [energyFn_ge_50_of_sep hn hsep]
    have hEswap : 2 ≤ energyFn (adjMomSwapVec n hn w) := by
      rw [energyFn_adjMomSwapVec]; exact hEw
    have hfw : f w = 0 := by
      simp [f, localAnalyticCounterexample,
        Real.smoothTransition.zero_of_nonpos (by linarith : 2 - energyFn w ≤ 0)]
    have hfswap : f (adjMomSwapVec n hn w) = 0 := by
      simp [f, localAnalyticCounterexample, Real.smoothTransition.zero_of_nonpos
        (by linarith : 2 - energyFn (adjMomSwapVec n hn w) ≤ 0)]
    exact hfw.trans hfswap.symm
  let v₁ : PhaseSpace 3 := Pi.single (Sum.inr 0) (1 / 2 : ℝ)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let v₂ : PhaseSpace 3 := momPermVec σ v₁
  have hv₁_E : energyFn v₁ = 1 / 4 := by
    rw [energyFn_def, Fin.sum_univ_three]; simp [v₁]; norm_num
  have hv₁_val : f v₁ = ((1 / 4 : ℝ) : ℂ) := by
    have hv1_sq : v₁ (Sum.inl 0) ^ 2 + v₁ (Sum.inr 0) ^ 2 = 1 / 4 := by simp [v₁]; norm_num
    simp [f, localAnalyticCounterexample,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - energyFn v₁), hv1_sq]
  have hv₂_val : f v₂ = 0 := by
    have hv2_sq : v₂ (Sum.inl 0) ^ 2 + v₂ (Sum.inr 0) ^ 2 = 0 := by simp [v₂, v₁, σ]
    simp [f, localAnalyticCounterexample, hv2_sq]
  have hv_ne : f v₁ ≠ f v₂ := by rw [hv₁_val, hv₂_val]; norm_num
  have hnotMom : ¬ IsMomPermInvariantFn f := fun hMom => hv_ne ((hMom σ v₁).symm)
  have hnotPos : ¬ IsPosPermInvariantFn f := by
    intro hPos
    let w₁ : PhaseSpace 3 := Pi.single (Sum.inl 0) (1 / 2 : ℝ)
    have hw₁_E : energyFn w₁ = 1 / 4 := by
      rw [energyFn_def, Fin.sum_univ_three]; simp [w₁]; norm_num
    have hw₁_val : f w₁ = ((1 / 4 : ℝ) : ℂ) := by
      have hw1_sq : w₁ (Sum.inl 0) ^ 2 + w₁ (Sum.inr 0) ^ 2 = 1 / 4 := by simp [w₁]; norm_num
      simp [f, localAnalyticCounterexample,
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - energyFn w₁), hw1_sq]
    have hw₂_val : f (posPermVec σ w₁) = 0 := by
      have hw2_sq : posPermVec σ w₁ (Sum.inl 0) ^ 2 + posPermVec σ w₁ (Sum.inr 0) ^ 2 = 0 := by
        simp [w₁, σ]
      rw [show f (posPermVec σ w₁) = localAnalyticCounterexample (posPermVec σ w₁) from rfl,
        localAnalyticCounterexample, hw2_sq]
      simp
    have hEq := hPos σ w₁
    rw [hw₁_val, hw₂_val] at hEq
    norm_num at hEq
  refine ⟨fun _ => by norm_num, ⟨0, by norm_num⟩, localAnalyticCounterexample_contDiff,
    localAnalyticCounterexample_analyticAt_zero, localAnalyticCounterexample_analyticAt_physical,
    hU1, hFree, hColl, hnotMom, hnotPos, v₁, v₂,
    (energyFn_momPermVec σ v₁).symm, (comEnergyFn_momPermVec σ v₁).symm, hv_ne⟩

end

end Papers.arxiv_2607_18872
