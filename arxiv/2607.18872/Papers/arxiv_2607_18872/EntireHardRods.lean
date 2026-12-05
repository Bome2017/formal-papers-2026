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

public import Papers.arxiv_2607_18872.AnalyticCounterexample
public import Papers.arxiv_2607_18872.AnalyticHardRods
public import Papers.arxiv_2607_18872.Defs
public import Papers.arxiv_2607_18872.FreeMotion
public import Papers.arxiv_2607_18872.SMED
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Entire Hard-Rod Conserved Quantities and Non-Polynomial Witness (`arXiv:2607.18872v2`)

Lifts the globally real-analytic results of `Papers.arxiv_2607_18872.AnalyticHardRods` to complex
entire functions `AnalyticOnNhd ℂ ... Set.univ` on complexified phase space `PhaseVar N → ℂ`:
1. Complexified symmetry actions (`u1VecC`, `posPermVecC`, `momPermVecC`, `adjMomSwapVecC`,
   `collisionSubstVecC`), `freeTimeDerivFnC`, and `isFreeConservedFnC_iff_isU1InvariantFnC`.
2. Entire Lemma 6.1 (`lemma_nonzero_contactDist_mom_swap_entire`), entire Theorem 6.2
   (`theorem_hard_rods_entire`), and entire Eq. (12) equivalence (`hard_rods_entire_conserved_iff`).
3. Non-polynomial globally real-analytic and complex entire conserved witnesses `expTotalEnergyFn 3`
   (`hard_rods_analytic_nonvacuity_witness`) and `expTotalEnergyFnC 3`
   (`hard_rods_entire_nonvacuity_witness`).
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators Topology

public section

/-! ## 1. Complexified symmetry actions and conservation predicates -/

/-- `U(1)` rotation action on complex phase space `PhaseVar N → ℂ`. -/
noncomputable def u1VecC {N : ℕ} (θ : ℝ) (w : PhaseVar N → ℂ) : PhaseVar N → ℂ
  | Sum.inl i => (Real.cos θ : ℂ) * w (Sum.inl i) + (Real.sin θ : ℂ) * w (Sum.inr i)
  | Sum.inr i => -(Real.sin θ : ℂ) * w (Sum.inl i) + (Real.cos θ : ℂ) * w (Sum.inr i)

@[simp]
theorem u1VecC_inl {N : ℕ} (θ : ℝ) (w : PhaseVar N → ℂ) (i : Fin N) :
    u1VecC θ w (Sum.inl i) =
      (Real.cos θ : ℂ) * w (Sum.inl i) + (Real.sin θ : ℂ) * w (Sum.inr i) := by rfl

@[simp]
theorem u1VecC_inr {N : ℕ} (θ : ℝ) (w : PhaseVar N → ℂ) (i : Fin N) :
    u1VecC θ w (Sum.inr i) =
      -(Real.sin θ : ℂ) * w (Sum.inl i) + (Real.cos θ : ℂ) * w (Sum.inr i) := by rfl

@[simp]
theorem u1VecC_zero {N : ℕ} (w : PhaseVar N → ℂ) : u1VecC 0 w = w := by ext x; cases x <;> simp

/-- Position permutation `S_N^{(x)}` on `PhaseVar N → ℂ`. -/
def posPermVecC {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) : PhaseVar N → ℂ :=
  fun x => w (Sum.map σ id x)

@[simp]
theorem posPermVecC_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) (i : Fin N) :
    posPermVecC σ w (Sum.inl i) = w (Sum.inl (σ i)) := by rfl

@[simp]
theorem posPermVecC_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) (i : Fin N) :
    posPermVecC σ w (Sum.inr i) = w (Sum.inr i) := by rfl

/-- Momentum permutation `S_N^{(p)}` on `PhaseVar N → ℂ`. -/
def momPermVecC {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) : PhaseVar N → ℂ :=
  fun x => w (Sum.map id σ x)

@[simp]
theorem momPermVecC_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) (i : Fin N) :
    momPermVecC σ w (Sum.inl i) = w (Sum.inl i) := by rfl

@[simp]
theorem momPermVecC_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) (i : Fin N) :
    momPermVecC σ w (Sum.inr i) = w (Sum.inr (σ i)) := by rfl

/-- Adjacent momentum swap `p_n ↔ p_{n+1}` on `PhaseVar N → ℂ`. -/
def adjMomSwapVecC {N : ℕ} (n : ℕ) (hn : n + 1 < N) (w : PhaseVar N → ℂ) : PhaseVar N → ℂ :=
  momPermVecC (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) w

theorem adjMomSwapVecC_eq_momPermVecC {N : ℕ} (n : ℕ) (hn : n + 1 < N) (w : PhaseVar N → ℂ) :
    adjMomSwapVecC n hn w = momPermVecC (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩) w := by rfl

/-- Collision-surface substitution `x_{n+1} ↦ x_n + b` on `PhaseVar N → ℂ`. -/
def collisionSubstVecC {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (w : PhaseVar N → ℂ) :
    PhaseVar N → ℂ
  | Sum.inl i => if i = ⟨n + 1, hn⟩ then w (Sum.inl ⟨n, by omega⟩) + (b : ℂ) else w (Sum.inl i)
  | Sum.inr i => w (Sum.inr i)

@[simp]
theorem collisionSubstVecC_inl {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (w : PhaseVar N → ℂ)
    (i : Fin N) :
    collisionSubstVecC n hn b w (Sum.inl i) =
      if i = ⟨n + 1, hn⟩ then w (Sum.inl ⟨n, by omega⟩) + (b : ℂ) else w (Sum.inl i) := by rfl

@[simp]
theorem collisionSubstVecC_inr {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (w : PhaseVar N → ℂ)
    (i : Fin N) :
    collisionSubstVecC n hn b w (Sum.inr i) = w (Sum.inr i) := by rfl

/-- Free-motion time derivative for functions `f : (PhaseVar N → ℂ) → ℂ`. -/
noncomputable def freeTimeDerivFnC {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ)
    (w : PhaseVar N → ℂ) : ℂ :=
  ∑ i : Fin N,
    (w (Sum.inr i) * fderiv ℂ f w (Pi.single (Sum.inl i) 1) -
      w (Sum.inl i) * fderiv ℂ f w (Pi.single (Sum.inr i) 1))

theorem freeTimeDerivFnC_def {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) (w : PhaseVar N → ℂ) :
    freeTimeDerivFnC f w =
      ∑ i : Fin N,
        (w (Sum.inr i) * fderiv ℂ f w (Pi.single (Sum.inl i) 1) -
          w (Sum.inl i) * fderiv ℂ f w (Pi.single (Sum.inr i) 1)) := by rfl

/-- Conservation during free harmonic motion for functions `(PhaseVar N → ℂ) → ℂ`. -/
def IsFreeConservedFnC {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ w : PhaseVar N → ℂ, freeTimeDerivFnC f w = 0

@[simp]
theorem isFreeConservedFnC_iff {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) :
    IsFreeConservedFnC f ↔ Differentiable ℂ f ∧ ∀ w : PhaseVar N → ℂ, freeTimeDerivFnC f w = 0 :=
  Iff.rfl

/-- `U(1)` rotation invariance for functions `(PhaseVar N → ℂ) → ℂ`. -/
def IsU1InvariantFnC {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  ∀ (θ : ℝ) (w : PhaseVar N → ℂ), f (u1VecC θ w) = f w

@[simp]
theorem isU1InvariantFnC_iff {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) :
    IsU1InvariantFnC f ↔ ∀ (θ : ℝ) (w : PhaseVar N → ℂ), f (u1VecC θ w) = f w := Iff.rfl

/-- Pair elastic collision conservation for functions `(PhaseVar N → ℂ) → ℂ`. -/
def IsPairCollisionConservedFnC {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  ∀ w : PhaseVar N → ℂ,
    f (collisionSubstVecC n hn (contactDist a n hn) w) =
      f (adjMomSwapVecC n hn (collisionSubstVecC n hn (contactDist a n hn) w))

@[simp]
theorem isPairCollisionConservedFnC_iff {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (f : (PhaseVar N → ℂ) → ℂ) :
    IsPairCollisionConservedFnC a n hn f ↔
      ∀ w : PhaseVar N → ℂ,
        f (collisionSubstVecC n hn (contactDist a n hn) w) =
          f (adjMomSwapVecC n hn (collisionSubstVecC n hn (contactDist a n hn) w)) :=
  Iff.rfl

/-- Full elastic collision conservation for functions `(PhaseVar N → ℂ) → ℂ`. -/
def IsCollisionConservedFnC {N : ℕ} (a : Fin N → ℝ) (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConservedFnC a n hn f

@[simp]
theorem isCollisionConservedFnC_iff {N : ℕ} (a : Fin N → ℝ) (f : (PhaseVar N → ℂ) → ℂ) :
    IsCollisionConservedFnC a f ↔
      ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConservedFnC a n hn f := Iff.rfl

/-- Invariance of `f : (PhaseVar N → ℂ) → ℂ` under `S_N^{(p)}`. -/
def IsMomPermInvariantFnC {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ), f (momPermVecC σ w) = f w

@[simp]
theorem isMomPermInvariantFnC_iff {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) :
    IsMomPermInvariantFnC f ↔
      ∀ (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ), f (momPermVecC σ w) = f w := Iff.rfl

/-- Invariance of `f : (PhaseVar N → ℂ) → ℂ` under `S_N^{(x)}`. -/
def IsPosPermInvariantFnC {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ), f (posPermVecC σ w) = f w

@[simp]
theorem isPosPermInvariantFnC_iff {N : ℕ} (f : (PhaseVar N → ℂ) → ℂ) :
    IsPosPermInvariantFnC f ↔
      ∀ (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ), f (posPermVecC σ w) = f w := Iff.rfl

private noncomputable def toComplexPhaseCLM (N : ℕ) : PhaseSpace N →L[ℝ] (PhaseVar N → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)

private lemma toComplexPhaseCLM_apply {N : ℕ} (v : PhaseSpace N) :
    toComplexPhaseCLM N v = toComplexPhase v := by
      ext j; simp [toComplexPhaseCLM, toComplexPhase_apply]

private noncomputable def u1LinC (N : ℕ) (θ : ℝ) : (PhaseVar N → ℂ) →L[ℂ] (PhaseVar N → ℂ) :=
  ContinuousLinearMap.pi fun x => match x with
    | Sum.inl i => (Real.cos θ : ℂ) • ContinuousLinearMap.proj (R := ℂ) (Sum.inl i) +
        (Real.sin θ : ℂ) • ContinuousLinearMap.proj (R := ℂ) (Sum.inr i)
    | Sum.inr i => (-(Real.sin θ : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (Sum.inl i) +
        (Real.cos θ : ℂ) • ContinuousLinearMap.proj (R := ℂ) (Sum.inr i)

private noncomputable def posPermLinC (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (PhaseVar N → ℂ) →L[ℂ] (PhaseVar N → ℂ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℂ) (Sum.map σ id x)

private noncomputable def momPermLinC (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (PhaseVar N → ℂ) →L[ℂ] (PhaseVar N → ℂ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℂ) (Sum.map id σ x)

private noncomputable def adjMomSwapLinC (N n : ℕ) (hn : n + 1 < N) :
    (PhaseVar N → ℂ) →L[ℂ] (PhaseVar N → ℂ) :=
  momPermLinC N (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩)

private lemma u1LinC_apply {N : ℕ} (θ : ℝ) (w : PhaseVar N → ℂ) :
    u1LinC N θ w = u1VecC θ w := by ext x; cases x <;> simp [u1LinC]

private lemma posPermLinC_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) :
    posPermLinC N σ w = posPermVecC σ w := by rfl

private lemma momPermLinC_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : PhaseVar N → ℂ) :
    momPermLinC N σ w = momPermVecC σ w := by rfl

private lemma adjMomSwapLinC_apply {N n : ℕ} (hn : n + 1 < N) (w : PhaseVar N → ℂ) :
    adjMomSwapLinC N n hn w = adjMomSwapVecC n hn w := by rfl

private lemma u1VecC_toComplexPhase {N : ℕ} (θ : ℝ) (v : PhaseSpace N) :
    u1VecC θ (toComplexPhase v) = toComplexPhase (u1Vec θ v) := by ext x; cases x <;> simp

private lemma momPermVecC_toComplexPhase {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    momPermVecC σ (toComplexPhase v) = toComplexPhase (momPermVec σ v) := by
  ext x; cases x <;> simp

private lemma posPermVecC_toComplexPhase {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : PhaseSpace N) :
    posPermVecC σ (toComplexPhase v) = toComplexPhase (posPermVec σ v) := by
  ext x; cases x <;> simp

private lemma adjMomSwapVecC_toComplexPhase {N : ℕ} (n : ℕ) (hn : n + 1 < N) (v : PhaseSpace N) :
    adjMomSwapVecC n hn (toComplexPhase v) = toComplexPhase (adjMomSwapVec n hn v) := by
  rw [adjMomSwapVecC_eq_momPermVecC, adjMomSwapVec_eq_momPermVec, momPermVecC_toComplexPhase]

private lemma collisionSubstVecC_toComplexPhase {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ)
    (v : PhaseSpace N) :
    collisionSubstVecC n hn b (toComplexPhase v) =
      toComplexPhase (collisionSubstVec n hn b v) := by
  ext x; cases x with
  | inl i => by_cases hi : i = ⟨n + 1, hn⟩ <;> simp [hi]
  | inr i => simp

private def freeHamFlowVecC {N : ℕ} (w : PhaseVar N → ℂ) : PhaseVar N → ℂ
  | Sum.inl i => w (Sum.inr i)
  | Sum.inr i => -w (Sum.inl i)

private lemma freeHamFlowVecC_eq_sum {N : ℕ} (w : PhaseVar N → ℂ) :
    freeHamFlowVecC w =
      ∑ i : Fin N,
        (w (Sum.inr i) • Pi.single (Sum.inl i) (1 : ℂ) -
          w (Sum.inl i) • Pi.single (Sum.inr i) (1 : ℂ)) := by
  ext x; cases x <;> simp [freeHamFlowVecC, Finset.sum_apply, Pi.single_apply]

private lemma hasDerivAt_u1VecC {N : ℕ} (w : PhaseVar N → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => u1VecC t w) (freeHamFlowVecC (u1VecC θ w)) θ := by
  rw [hasDerivAt_pi]; intro x
  cases x with
  | inl i =>
    have h1 := ((Real.hasDerivAt_cos θ).smul_const (w (Sum.inl i))).add
      ((Real.hasDerivAt_sin θ).smul_const (w (Sum.inr i)))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp [freeHamFlowVecC, Complex.real_smul]
    · simp [u1VecC_inl, Complex.real_smul]
  | inr i =>
    have h2 := (((Real.hasDerivAt_sin θ).smul_const (w (Sum.inl i))).neg).add
      ((Real.hasDerivAt_cos θ).smul_const (w (Sum.inr i)))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp [freeHamFlowVecC, Complex.real_smul]; ring
    · simp [u1VecC_inr, Complex.real_smul]

private lemma hasDerivAt_comp_u1VecC {N : ℕ} {f : (PhaseVar N → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (w : PhaseVar N → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (u1VecC t w)) (freeTimeDerivFnC f (u1VecC θ w)) θ := by
  have hf_r : HasFDerivAt f ((fderiv ℂ f (u1VecC θ w)).restrictScalars ℝ) (u1VecC θ w) :=
    (hf (u1VecC θ w)).hasFDerivAt.restrictScalars ℝ
  refine (hf_r.comp_hasDerivAt θ (hasDerivAt_u1VecC w θ)).congr_deriv ?_
  rw [freeHamFlowVecC_eq_sum]
  change (fderiv ℂ f (u1VecC θ w)) (∑ i : Fin N,
    (u1VecC θ w (Sum.inr i) • Pi.single (Sum.inl i) (1 : ℂ) -
      u1VecC θ w (Sum.inl i) • Pi.single (Sum.inr i) (1 : ℂ))) = freeTimeDerivFnC f (u1VecC θ w)
  rw [map_sum, freeTimeDerivFnC_def]
  exact Finset.sum_congr rfl fun i _ => by rw [map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-- A `ℂ`-differentiable function on `PhaseVar N → ℂ` is free-conserved iff it is
`U(1)`-invariant. -/
theorem isFreeConservedFnC_iff_isU1InvariantFnC {N : ℕ} {f : (PhaseVar N → ℂ) → ℂ}
    (hf : Differentiable ℂ f) :
    IsFreeConservedFnC f ↔ IsU1InvariantFnC f := by
  constructor
  · intro hFree θ w
    have hderiv : ∀ t : ℝ, deriv (fun s => f (u1VecC s w)) t = 0 := fun t => by
      rw [(hasDerivAt_comp_u1VecC hf w t).deriv, hFree.2]
    have hdiff : Differentiable ℝ (fun s => f (u1VecC s w)) := fun t =>
      (hasDerivAt_comp_u1VecC hf w t).differentiableAt
    simpa [u1VecC_zero] using is_const_of_deriv_eq_zero hdiff hderiv θ 0
  · intro hU1
    refine ⟨hf, fun w => ?_⟩
    have hconst : HasDerivAt (fun t => f (u1VecC t w)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hU1 t w)
    simpa [u1VecC_zero] using (hasDerivAt_comp_u1VecC hf w 0).unique hconst

private lemma eq_of_analyticOnNhd_complex_eq_on_real {N : ℕ} {F G : (PhaseVar N → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F Set.univ) (hG : AnalyticOnNhd ℂ G Set.univ)
    (hReal : ∀ v : PhaseSpace N, F (toComplexPhase v) = G (toComplexPhase v)) : F = G := by
  let H : (PhaseVar N → ℂ) → ℂ := fun w => F w - G w
  have hH : AnalyticOnNhd ℂ H Set.univ := hF.sub hG
  rcases hH 0 (Set.mem_univ 0) with ⟨p, r, hp⟩
  let pR : FormalMultilinearSeries ℝ (PhaseSpace N) ℂ :=
    (p.restrictScalars ℝ).compContinuousLinearMap (toComplexPhaseCLM N)
  have hpR : HasFPowerSeriesAt (fun v : PhaseSpace N => H (toComplexPhase v)) pR 0 := by
    have hp0 : HasFPowerSeriesAt H (p.restrictScalars ℝ) (toComplexPhaseCLM N 0) := by
      simpa only [map_zero] using hp.hasFPowerSeriesAt.restrictScalars
    simpa only [Function.comp_def, toComplexPhaseCLM_apply] using
      hp0.compContinuousLinearMap (u := toComplexPhaseCLM N)
  rw [show (fun v : PhaseSpace N => H (toComplexPhase v)) = 0 from funext fun v => by
    simp [H, hReal v]] at hpR
  have hp_real : ∀ (k : ℕ) (v : PhaseSpace N), p k (fun _ => toComplexPhase v) = 0 := fun k v => by
    have h0 := hpR.apply_eq_zero k v
    change p k (fun _ => toComplexPhaseCLM N v) = 0 at h0
    simpa only [toComplexPhaseCLM_apply] using h0
  have hp_zero : ∀ (k : ℕ) (w : PhaseVar N → ℂ), p k (fun _ => w) = 0 := fun k w => by
    let P : PhasePoly N :=
      ∑ f : Fin k → PhaseVar N,
        MvPolynomial.C (p k fun i => Pi.single (f i) 1) * ∏ i : Fin k, MvPolynomial.X (f i)
    have heval : ∀ z : PhaseVar N → ℂ, MvPolynomial.eval z P = p k (fun _ => z) := fun z => by
      have hz : z = ∑ j : PhaseVar N, z j • Pi.single j (1 : ℂ) := by
        ext x; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs =>
        rw [show (fun _ : Fin k => z) = fun _ : Fin k => ∑ j : PhaseVar N, z j • Pi.single j (1 : ℂ)
          from funext fun _ => hz]
        rw [ContinuousMultilinearMap.map_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, MvPolynomial.eval_C, map_prod, ContinuousMultilinearMap.map_smul_univ]
      simp [smul_eq_mul, mul_comm]
    have hP0 : P = 0 := mvPolynomial_eq_zero_of_eval_toComplexPhase_eq_zero fun v => by
      rw [heval, hp_real k v]
    rw [← heval w, hP0, map_zero]
  have hH_nhds : H =ᶠ[𝓝 (0 : PhaseVar N → ℂ)] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : PhaseVar N → ℂ) hp.r_pos] with w hw
    have hsum : HasSum (fun k : ℕ => p k fun _ => w) (H w) := by
      simpa only [zero_add] using hp.hasSum hw
    have hsum0 : HasSum (fun k : ℕ => p k fun _ => w) 0 := by
      convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
      ext k; exact hp_zero k w
    exact hsum.unique hsum0
  exact funext fun w =>
    sub_eq_zero.mp (congrFun (hH.eq_of_eventuallyEq analyticOnNhd_const hH_nhds) w)

private lemma lift_entire_clm_eq {N : ℕ} {Q : (PhaseVar N → ℂ) → ℂ}
    (hAnal : AnalyticOnNhd ℂ Q Set.univ) (L : (PhaseVar N → ℂ) →L[ℂ] (PhaseVar N → ℂ))
    (hReal : ∀ v : PhaseSpace N, Q (L (toComplexPhase v)) = Q (toComplexPhase v)) :
    ∀ w : PhaseVar N → ℂ, Q (L w) = Q w :=
  congrFun (eq_of_analyticOnNhd_complex_eq_on_real hAnal.compContinuousLinearMap hAnal hReal)

/-! ## 2. Complex entire Lemma 6.1, Theorem 6.2, and Eq. (12) -/

/-- Complex entire Lemma 6.1: whenever `b_n ≠ 0`, any entire
`U(1)`-invariant function on `PhaseVar N → ℂ` satisfying the pair `(n, n + 1)` elastic collision
condition is invariant under exchanging the complexified momenta of rods `n` and `n + 1`. -/
theorem lemma_nonzero_contactDist_mom_swap_entire {N : ℕ} (a : Fin N → ℝ)
    (n : ℕ) (hn : n + 1 < N) (hb : contactDist a n hn ≠ 0)
    {Q : (PhaseVar N → ℂ) → ℂ} (hAnal : AnalyticOnNhd ℂ Q Set.univ)
    (hU1 : IsU1InvariantFnC Q) (hColl : IsPairCollisionConservedFnC a n hn Q) :
    ∀ w : PhaseVar N → ℂ, Q (adjMomSwapVecC n hn w) = Q w := by
  let Qr : PhaseSpace N → ℂ := fun v => Q (toComplexPhase v)
  have hAnal_r : AnalyticOnNhd ℝ Qr Set.univ := by
    rw [show Qr = Q ∘ toComplexPhaseCLM N from funext fun v => by simp [Qr,
      toComplexPhaseCLM_apply]]
    exact hAnal.restrictScalars.compContinuousLinearMap
  have hU1_r : IsU1InvariantFn Qr := (isU1InvariantFn_iff Qr).mpr fun θ v => by
    dsimp only [Qr]; rw [← u1VecC_toComplexPhase, (isU1InvariantFnC_iff Q).mp hU1 θ _]
  have hColl_r : IsPairCollisionConservedFn a n hn Qr :=
    (isPairCollisionConservedFn_iff a n hn Qr).mpr fun v => by
      dsimp only [Qr]
      rw [← collisionSubstVecC_toComplexPhase, ← adjMomSwapVecC_toComplexPhase,
        ← collisionSubstVecC_toComplexPhase]
      exact (isPairCollisionConservedFnC_iff a n hn Q).mp hColl _
  intro w
  simpa only [adjMomSwapLinC_apply] using lift_entire_clm_eq hAnal (adjMomSwapLinC N n hn)
    (fun v => by
      rw [adjMomSwapLinC_apply, adjMomSwapVecC_toComplexPhase]
      exact lemma_nonzero_contactDist_mom_swap_analytic a n hn hb hAnal_r hU1_r hColl_r v) w

/-- Complex entire Theorem 6.2: when all rods have nonnegative lengths
with at least one nonzero length, any entire free- and collision-conserved function on
`PhaseVar N → ℂ` is invariant under all momentum and position permutations, every degree-`k` Taylor
polynomial at `0` lies in `\mathbb{C}[E, E_{\mathrm{cm}}]` and vanishes for odd `k`, and its
formal Taylor series is free- and momentum-permutation-conserved. -/
theorem theorem_hard_rods_entire {N : ℕ} (a : Fin N → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_nonzero : ∃ i, a i ≠ 0)
    {Q : (PhaseVar N → ℂ) → ℂ} (hAnal : AnalyticOnNhd ℂ Q Set.univ)
    (hFree : IsFreeConservedFnC Q) (hColl : IsCollisionConservedFnC a Q) :
    IsMomPermInvariantFnC Q ∧ IsPosPermInvariantFnC Q ∧
      (∀ k : ℕ, taylorPolyAtZero (fun v => Q (toComplexPhase v)) k ∈ energySubalgebra N) ∧
      (∀ k : ℕ, Odd k → taylorPolyAtZero (fun v => Q (toComplexPhase v)) k = 0) ∧
      (IsFreeConservedPS (taylorPowerSeries (fun v => Q (toComplexPhase v))) ∧
        IsMomPermInvariantPS (taylorPowerSeries (fun v => Q (toComplexPhase v)))) := by
  let Qr : PhaseSpace N → ℂ := fun v => Q (toComplexPhase v)
  have hAnal_r : AnalyticOnNhd ℝ Qr Set.univ := by
    rw [show Qr = Q ∘ toComplexPhaseCLM N from funext fun v => by simp [Qr,
      toComplexPhaseCLM_apply]]
    exact hAnal.restrictScalars.compContinuousLinearMap
  have hU1_c : IsU1InvariantFnC Q :=
    (isFreeConservedFnC_iff_isU1InvariantFnC
      (fun w => (hAnal w (Set.mem_univ w)).differentiableAt)).mp hFree
  have hFree_r : IsFreeConservedFn Qr :=
    (isFreeConservedFn_iff_isU1InvariantFn
      (fun v => (hAnal_r v (Set.mem_univ v)).differentiableAt)).mpr
      ((isU1InvariantFn_iff Qr).mpr fun θ v => by
        dsimp only [Qr]; rw [← u1VecC_toComplexPhase, (isU1InvariantFnC_iff Q).mp hU1_c θ _])
  have hColl_r : IsCollisionConservedFn a Qr :=
    (isCollisionConservedFn_iff a Qr).mpr fun n hn =>
      (isPairCollisionConservedFn_iff a n hn Qr).mpr fun v => by
        dsimp only [Qr]
        rw [← collisionSubstVecC_toComplexPhase, ← adjMomSwapVecC_toComplexPhase,
          ← collisionSubstVecC_toComplexPhase]
        exact (isCollisionConservedFnC_iff a Q).mp hColl n hn _
  obtain ⟨hMom_r, hPos_r, hMem, hOdd, hPSFree, hPSMom⟩ :=
    theorem_hard_rods_analytic a ha_nonneg ha_nonzero hAnal_r hFree_r hColl_r
  have hMom_c : IsMomPermInvariantFnC Q := fun σ w => by
    simpa only [momPermLinC_apply] using lift_entire_clm_eq hAnal (momPermLinC N σ) (fun v => by
      rw [momPermLinC_apply, momPermVecC_toComplexPhase]
      exact (isMomPermInvariantFn_iff Qr).mp hMom_r σ v) w
  have hPos_c : IsPosPermInvariantFnC Q := fun σ w => by
    simpa only [posPermLinC_apply] using lift_entire_clm_eq hAnal (posPermLinC N σ) (fun v => by
      rw [posPermLinC_apply, posPermVecC_toComplexPhase]
      exact (isPosPermInvariantFn_iff Qr).mp hPos_r σ v) w
  exact ⟨hMom_c, hPos_c, hMem, hOdd, hPSFree, hPSMom⟩

/-- Eq. (12) equivalence characterizing entire conserved quantities of hard rods on
`PhaseVar N → ℂ`. -/
theorem hard_rods_entire_conserved_iff {N : ℕ} (a : Fin N → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_nonzero : ∃ i, a i ≠ 0)
    {Q : (PhaseVar N → ℂ) → ℂ} (hAnal : AnalyticOnNhd ℂ Q Set.univ) :
    (IsFreeConservedFnC Q ∧ IsCollisionConservedFnC a Q) ↔
      ∀ k : ℕ, taylorPolyAtZero (fun v => Q (toComplexPhase v)) k ∈ energySubalgebra N := by
  constructor
  · rintro ⟨hFree, hColl⟩
    exact (theorem_hard_rods_entire a ha_nonneg ha_nonzero hAnal hFree hColl).2.2.1
  · intro hMem
    let Qr : PhaseSpace N → ℂ := fun v => Q (toComplexPhase v)
    have hAnal_r : AnalyticOnNhd ℝ Qr Set.univ := by
      rw [show Qr = Q ∘ toComplexPhaseCLM N from
        funext fun v => by simp [Qr, toComplexPhaseCLM_apply]]
      exact hAnal.restrictScalars.compContinuousLinearMap
    obtain ⟨hU1_r, hMom_r⟩ := u1_and_momPerm_of_taylor_mem_energySubalgebra hAnal_r hMem
    have hU1_c : IsU1InvariantFnC Q := fun θ w => by
      simpa only [u1LinC_apply] using lift_entire_clm_eq hAnal (u1LinC N θ) (fun v => by
        rw [u1LinC_apply, u1VecC_toComplexPhase]
        exact (isU1InvariantFn_iff Qr).mp hU1_r θ v) w
    have hFree_c : IsFreeConservedFnC Q :=
      (isFreeConservedFnC_iff_isU1InvariantFnC
        (fun w => (hAnal w (Set.mem_univ w)).differentiableAt)).mpr hU1_c
    have hMom_c : IsMomPermInvariantFnC Q := fun σ w => by
      simpa only [momPermLinC_apply] using lift_entire_clm_eq hAnal (momPermLinC N σ) (fun v => by
        rw [momPermLinC_apply, momPermVecC_toComplexPhase]
        exact (isMomPermInvariantFn_iff Qr).mp hMom_r σ v) w
    refine ⟨hFree_c, fun n hn w => ?_⟩
    rw [adjMomSwapVecC_eq_momPermVecC]
    exact ((isMomPermInvariantFnC_iff Q).mp hMom_c _ _).symm

/-! ## 3. Non-polynomial analytic non-vacuity witness -/

/-- Non-polynomial globally real-analytic conserved observable `\exp(E(v))` on `PhaseSpace N`. -/
noncomputable def expTotalEnergyFn (N : ℕ) : PhaseSpace N → ℂ :=
  fun v => Complex.exp (energyFn v : ℂ)

theorem expTotalEnergyFn_def (N : ℕ) :
    expTotalEnergyFn N = fun v => Complex.exp (energyFn v : ℂ) := by rfl

/-- Unconditional non-polynomial globally real-analytic witness for three unit-length hard rods:
`expTotalEnergyFn 3` is globally real-analytic, free- and collision-conserved, momentum- and
position-permutation invariant, has every Taylor polynomial at `0` in
`\mathbb{C}[E, E_{\mathrm{cm}}]`, and is not given by any multivariate polynomial on
`PhaseSpace 3`. -/
theorem hard_rods_analytic_nonvacuity_witness :
    let a : Fin 3 → ℝ := fun _ => 1
    let f : PhaseSpace 3 → ℂ := expTotalEnergyFn 3
    (∀ i, 0 ≤ a i) ∧ (∃ i, a i ≠ 0) ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    IsFreeConservedFn f ∧ IsCollisionConservedFn a f ∧
    IsMomPermInvariantFn f ∧ IsPosPermInvariantFn f ∧
    (∀ k : ℕ, taylorPolyAtZero f k ∈ energySubalgebra 3) ∧
    ¬ ∃ P : PhasePoly 3, ∀ v : PhaseSpace 3, f v = MvPolynomial.eval (toComplexPhase v) P := by
  intro a f
  have hE_anal : AnalyticOnNhd ℝ (fun v : PhaseSpace 3 => (energyFn v : ℂ)) Set.univ := by
    have hcoord : ∀ j : PhaseVar 3,
        AnalyticOnNhd ℝ (fun v : PhaseSpace 3 => (v j : ℂ)) Set.univ := fun j => by
      let L : PhaseSpace 3 →L[ℝ] ℂ := Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PhaseVar 3 => ℝ) j)
      have h := L.analyticOnNhd Set.univ
      rwa [show ⇑L = (fun v : PhaseSpace 3 => (v j : ℂ)) from
        funext fun v => by simp [L]] at h
    rw [show (fun v : PhaseSpace 3 => (energyFn v : ℂ)) =
        fun v => (((v (Sum.inl 0) : ℂ) ^ 2 + (v (Sum.inr 0) : ℂ) ^ 2) +
          ((v (Sum.inl 1) : ℂ) ^ 2 + (v (Sum.inr 1) : ℂ) ^ 2)) +
          ((v (Sum.inl 2) : ℂ) ^ 2 + (v (Sum.inr 2) : ℂ) ^ 2) from
      funext fun v => by simp [energyFn_def, Fin.sum_univ_three]]
    exact ((((hcoord (Sum.inl 0)).pow 2).add ((hcoord (Sum.inr 0)).pow 2)).add
      (((hcoord (Sum.inl 1)).pow 2).add ((hcoord (Sum.inr 1)).pow 2))).add
      (((hcoord (Sum.inl 2)).pow 2).add ((hcoord (Sum.inr 2)).pow 2))
  have hf_anal : AnalyticOnNhd ℝ f Set.univ := by
    change AnalyticOnNhd ℝ (fun v => Complex.exp (energyFn v : ℂ)) Set.univ
    exact analyticOnNhd_cexp.restrictScalars.comp hE_anal (Set.mapsTo_univ _ _)
  have hf_u1 : IsU1InvariantFn f :=
    (isU1InvariantFn_iff f).mpr fun θ v => by simp only [f, expTotalEnergyFn_def, energyFn_u1Vec]
  have hf_free : IsFreeConservedFn f :=
    (isFreeConservedFn_iff_isU1InvariantFn
      (fun v => (hf_anal v (Set.mem_univ v)).differentiableAt)).mpr hf_u1
  have hf_mom : IsMomPermInvariantFn f :=
    (isMomPermInvariantFn_iff f).mpr fun σ v => by
      simp only [f, expTotalEnergyFn_def, energyFn_momPermVec]
  have hf_coll : IsCollisionConservedFn a f :=
    (isCollisionConservedFn_iff a f).mpr fun n hn =>
      (isPairCollisionConservedFn_iff a n hn f).mpr fun v => by
        rw [adjMomSwapVec_eq_momPermVec]; exact ((isMomPermInvariantFn_iff f).mp hf_mom _ _).symm
  have hMain := theorem_hard_rods_analytic a (fun _ => zero_le_one) ⟨0, one_ne_zero⟩
    hf_anal hf_free hf_coll
  have hnot_poly :
      ¬ ∃ P : PhasePoly 3, ∀ v : PhaseSpace 3, f v = MvPolynomial.eval (toComplexPhase v) P := by
    rintro ⟨P, hP⟩
    let γ : ℝ → PhaseSpace 3 := fun t => t • Pi.single (Sum.inl (0 : Fin 3)) (1 : ℝ)
    let q : Polynomial ℂ :=
      MvPolynomial.aeval (fun j : PhaseVar 3 => if j = Sum.inl 0 then Polynomial.X else 0) P
    have hq_eval : ∀ t : ℝ, q.eval (t : ℂ) = MvPolynomial.eval (toComplexPhase (γ t)) P :=
      fun t => by
      have hcomp :
          (Polynomial.evalRingHom (t : ℂ)).comp
              (MvPolynomial.aeval (fun j : PhaseVar 3 =>
                if j = Sum.inl 0 then Polynomial.X else 0)).toRingHom =
            MvPolynomial.eval (toComplexPhase (γ t)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_evalRingHom, MvPolynomial.aeval_X, MvPolynomial.eval_X,
            toComplexPhase_apply, γ, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> simp
      exact RingHom.congr_fun hcomp P
    let D : ℕ := q.natDegree
    let C : ℝ := ∑ i ∈ Finset.range (D + 1), ‖q.coeff i‖
    have hbound : ∀ t : ℝ, 1 ≤ t → Real.exp t / t ^ D ≤ C := fun t ht => by
      have ht_pos : 0 < t := by linarith
      have hE_γ : energyFn (γ t) = t ^ 2 := by
        rw [energyFn_def, Fin.sum_univ_three]; simp [γ]
      have hf_norm : ‖f (γ t)‖ = Real.exp (t ^ 2) := by
        change ‖Complex.exp (energyFn (γ t) : ℂ)‖ = Real.exp (t ^ 2)
        rw [Complex.norm_exp, Complex.ofReal_re, hE_γ]
      have hq_norm : ‖q.eval (t : ℂ)‖ ≤ C * t ^ D := by
        rw [Polynomial.eval_eq_sum_range]
        refine (norm_sum_le _ _).trans ?_
        dsimp only [C]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp hi))
          (norm_nonneg _)
      have hle : Real.exp t ≤ C * t ^ D := by
        calc Real.exp t ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
          _ = ‖f (γ t)‖ := hf_norm.symm
          _ = ‖q.eval (t : ℂ)‖ := congrArg norm (by simpa [hq_eval t] using hP (γ t))
          _ ≤ C * t ^ D := hq_norm
      exact (div_le_iff₀ (pow_pos ht_pos D)).mpr hle
    have hgt := (Real.tendsto_exp_div_pow_atTop D).eventually_gt_atTop C
    obtain ⟨t, ht1, htgt⟩ := (Filter.eventually_ge_atTop (1 : ℝ) |>.and hgt).exists
    linarith [hbound t ht1, htgt]
  exact ⟨fun _ => zero_le_one, ⟨0, one_ne_zero⟩, hf_anal, hf_free, hf_coll,
    hMain.1, hMain.2.1, hMain.2.2.1, hnot_poly⟩

/-- Non-polynomial complex entire conserved observable
`\exp(\sum_{i=1}^N (x_i^2 + p_i^2))` on `PhaseVar N → ℂ`. -/
noncomputable def expTotalEnergyFnC (N : ℕ) : (PhaseVar N → ℂ) → ℂ :=
  fun w => Complex.exp (∑ i : Fin N, (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2))

theorem expTotalEnergyFnC_def (N : ℕ) :
    expTotalEnergyFnC N =
      fun w => Complex.exp (∑ i : Fin N, (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2)) := by rfl

/-- `expTotalEnergyFnC N` is momentum-permutation invariant (`S_N^{(p)}`). -/
theorem expTotalEnergyFnC_isMomPermInvariant (N : ℕ) :
    IsMomPermInvariantFnC (expTotalEnergyFnC N) :=
  (isMomPermInvariantFnC_iff _).mpr fun σ w => by
    simp only [expTotalEnergyFnC_def, momPermVecC_inl, momPermVecC_inr, Finset.sum_add_distrib]
    congr 1; congr 1; exact Equiv.sum_comp σ fun i => w (Sum.inr i) ^ 2

/-- `expTotalEnergyFnC N` is position-permutation invariant (`S_N^{(x)}`). -/
theorem expTotalEnergyFnC_isPosPermInvariant (N : ℕ) :
    IsPosPermInvariantFnC (expTotalEnergyFnC N) :=
  (isPosPermInvariantFnC_iff _).mpr fun σ w => by
    simp only [expTotalEnergyFnC_def, posPermVecC_inl, posPermVecC_inr, Finset.sum_add_distrib]
    congr 1; congr 1; exact Equiv.sum_comp σ fun i => w (Sum.inl i) ^ 2

/-- `expTotalEnergyFnC N` is elastically collision-conserved for every rod-length tuple `a`. -/
theorem expTotalEnergyFnC_isCollisionConserved (N : ℕ) (a : Fin N → ℝ) :
    IsCollisionConservedFnC a (expTotalEnergyFnC N) :=
  (isCollisionConservedFnC_iff a _).mpr fun n hn =>
    (isPairCollisionConservedFnC_iff a n hn _).mpr fun w => by
      rw [adjMomSwapVecC_eq_momPermVecC]
      exact ((isMomPermInvariantFnC_iff _).mp (expTotalEnergyFnC_isMomPermInvariant N) _ _).symm

/-- Unconditional non-polynomial complex entire witness for three unit-length hard rods:
`expTotalEnergyFnC 3` inhabits `AnalyticOnNhd ℂ`, `IsU1InvariantFnC`, `IsFreeConservedFnC`,
`IsPairCollisionConservedFnC`, `IsCollisionConservedFnC`, `IsMomPermInvariantFnC`, and
`IsPosPermInvariantFnC`, has every Taylor polynomial at `0` in `\mathbb{C}[E, E_{\mathrm{cm}}]`,
and is not given by any multivariate polynomial on `PhaseVar 3 → ℂ`. -/
theorem hard_rods_entire_nonvacuity_witness :
    let a : Fin 3 → ℝ := fun _ => 1
    let f : (PhaseVar 3 → ℂ) → ℂ := expTotalEnergyFnC 3
    (∀ i, 0 ≤ a i) ∧ (∃ i, a i ≠ 0) ∧
    AnalyticOnNhd ℂ f Set.univ ∧
    IsU1InvariantFnC f ∧ IsFreeConservedFnC f ∧
    IsPairCollisionConservedFnC a 0 (by omega) f ∧ IsCollisionConservedFnC a f ∧
    IsMomPermInvariantFnC f ∧ IsPosPermInvariantFnC f ∧
    (∀ k : ℕ, taylorPolyAtZero (fun v => f (toComplexPhase v)) k ∈ energySubalgebra 3) ∧
    ¬ ∃ P : PhasePoly 3, ∀ w : PhaseVar 3 → ℂ, f w = MvPolynomial.eval w P := by
  intro a f
  have hcoord : ∀ j : PhaseVar 3,
      AnalyticOnNhd ℂ (fun w : PhaseVar 3 → ℂ => w j) Set.univ := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : PhaseVar 3 => ℂ) j).analyticOnNhd Set.univ
  have hE_anal : AnalyticOnNhd ℂ
      (fun w : PhaseVar 3 → ℂ => ∑ i : Fin 3, (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2))
      Set.univ := by
    rw [show (fun w : PhaseVar 3 → ℂ => ∑ i : Fin 3, (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2)) =
        fun w => (((w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2) +
          (w (Sum.inl 1) ^ 2 + w (Sum.inr 1) ^ 2)) +
          (w (Sum.inl 2) ^ 2 + w (Sum.inr 2) ^ 2)) from
      funext fun w => Fin.sum_univ_three _]
    exact ((((hcoord (Sum.inl 0)).pow 2).add ((hcoord (Sum.inr 0)).pow 2)).add
      (((hcoord (Sum.inl 1)).pow 2).add ((hcoord (Sum.inr 1)).pow 2))).add
      (((hcoord (Sum.inl 2)).pow 2).add ((hcoord (Sum.inr 2)).pow 2))
  have hf_anal : AnalyticOnNhd ℂ f Set.univ := by
    change AnalyticOnNhd ℂ
      (fun w : PhaseVar 3 → ℂ => Complex.exp (∑ i : Fin 3, (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2)))
      Set.univ
    exact analyticOnNhd_cexp.comp hE_anal (Set.mapsTo_univ _ _)
  have hf_u1 : IsU1InvariantFnC f := (isU1InvariantFnC_iff f).mpr fun θ w => by
    simp only [f, expTotalEnergyFnC_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    simp only [u1VecC_inl, u1VecC_inr]
    linear_combination (w (Sum.inl i) ^ 2 + w (Sum.inr i) ^ 2) * htrig
  have hf_free : IsFreeConservedFnC f :=
    (isFreeConservedFnC_iff_isU1InvariantFnC
      (fun w => (hf_anal w (Set.mem_univ w)).differentiableAt)).mpr hf_u1
  have hf_coll : IsCollisionConservedFnC a f := expTotalEnergyFnC_isCollisionConserved 3 a
  have hPair : IsPairCollisionConservedFnC a 0 (by omega) f :=
    (isCollisionConservedFnC_iff a f).mp hf_coll 0 (by omega)
  have hMain := theorem_hard_rods_entire a (fun _ => zero_le_one) ⟨0, one_ne_zero⟩
    hf_anal hf_free hf_coll
  have hnot_poly :
      ¬ ∃ P : PhasePoly 3, ∀ w : PhaseVar 3 → ℂ, f w = MvPolynomial.eval w P := by
    rintro ⟨P, hP⟩
    apply hard_rods_analytic_nonvacuity_witness.2.2.2.2.2.2.2.2
    refine ⟨P, fun v => ?_⟩
    simpa [f, expTotalEnergyFnC_def, expTotalEnergyFn_def, energyFn_def, toComplexPhase_apply]
      using hP (toComplexPhase v)
  exact ⟨fun _ => zero_le_one, ⟨0, one_ne_zero⟩, hf_anal, hf_u1, hf_free,
    hPair, hf_coll, hMain.1, hMain.2.1, hMain.2.2.1, hnot_poly⟩

end

end Papers.arxiv_2607_18872
