module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2602_13169.MarkovDynamics
public import Mathlib.Analysis.Convex.StrictConvexBetween

import Mathlib.Analysis.Convex.Function

/-!
# Finite-State Mean-Field Game Carriers, Hamiltonians, and System Solutions

This module formalizes in Lean with standard axioms the finite-state mean-field game data carrier,
expected cost functional, Nash equilibrium predicate over measurable controls, Hamiltonian and
extended Hamiltonian, optimal rate selector regularity, and coupled forward-backward ODE system.

## Main declarations

- `Papers.arxiv_2602_13169.FiniteStateMFG`, `Papers.arxiv_2602_13169.costFunctional`,
  `Papers.arxiv_2602_13169.IsMFGEquilibrium`:
  pure data carrier for finite-state mean-field games, expected cost functional, and Nash
  equilibrium predicate over all measurable admissible controls.
- `Papers.arxiv_2602_13169.FiniteStateMFG.hamiltonian`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.extHamiltonian`,
  `Papers.arxiv_2602_13169.IsOptimalRateSelector`:
  Hamiltonian, extended Hamiltonian, Lipschitz regularity, existence from strict convexity, and
  Berge continuity of the optimal rate selector.
- `Papers.arxiv_2602_13169.IsMFGSystemSolutionOn`,
  `Papers.arxiv_2602_13169.IsMFGSystemSolution`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.equilibriumControl`:
  forward-backward ODE system and feedback control.

## Source correspondence

- Section 2.1 & Appendix B:
  - Equation (2.2): `FiniteStateMFG.costFunctional`.
  - Definition 2.1: `IsMFGEquilibrium`.
  - Equation (2.3): `IsMFGSystemSolutionOn`, `IsMFGSystemSolution`.
  - Equation (2.4): `FiniteStateMFG.hamiltonian`,
    `FiniteStateMFG.extHamiltonian`, `FiniteStateMFG.exists_lipschitzWith_hamiltonian`.
  - Assumption B.1: `IsOptimalRateSelector`,
    `exists_isOptimalRateSelector_of_strictConvexOn`, `continuous_of_isOptimalRateSelector`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2602_13169

/-! ## 3. Cost Functional, MFG Equilibrium, Hamiltonian, Verification, and A Priori Bounds -/

/-- Pure data structure specifying a finite-state mean-field game on `Fin d`. -/
@[ext]
structure FiniteStateMFG (d : ℕ) where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Set of admissible off-diagonal transition rates. -/
  rateSet : Set ℝ
  /-- Running action cost `f(x, a)` for state `x` and transition-rate vector `a`. -/
  runningActionCost : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Running mean-field cost `F(x, η)` for state `x` and population distribution `η`. -/
  runningMeanFieldCost : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Terminal cost `g(x, η)` for state `x` and terminal population distribution `η`. -/
  terminalCost : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Optimal rate selector `γ*(x, p)` mapping state `x` and costate vector `p` to a rate vector. -/
  rateSelector : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Expected total cost functional `J_η(α, μ)` of a representative player starting from initial
distribution `η`, using Markovian control `α`, against population flow `μ` on `[0, M.horizon]`. -/
noncomputable def FiniteStateMFG.costFunctional {d : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (α : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let ν := stateLawFrom 0 M.horizon η α
  (∫ t in (0 : ℝ)..M.horizon,
    ∑ x : Fin d, (ν t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t))) +
    ∑ x : Fin d, (ν M.horizon).ofLp x * M.terminalCost x (μ M.horizon)

export FiniteStateMFG (costFunctional)

/-- Defining equality for `FiniteStateMFG.costFunctional`. -/
theorem FiniteStateMFG.costFunctional_def {d : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (α : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    M.costFunctional η α μ =
      (∫ t in (0 : ℝ)..M.horizon,
        ∑ x : Fin d, (stateLawFrom 0 M.horizon η α t).ofLp x *
          (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t))) +
        ∑ x : Fin d, (stateLawFrom 0 M.horizon η α M.horizon).ofLp x *
          M.terminalCost x (μ M.horizon) := rfl

/-- Mean-field game Nash equilibrium for initial distribution `η`: an admissible control `α` and
population flow `μ` such that `α` minimizes `M.costFunctional η · μ` over all admissible controls
and `μ` equals the induced state law `stateLawFrom 0 M.horizon η α` on `[0, M.horizon]`. -/
def IsMFGEquilibrium {d : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAdmissibleControl M.rateSet 0 M.horizon α ∧
    (∀ α' : ℝ → Matrix (Fin d) (Fin d) ℝ,
      IsAdmissibleControl M.rateSet 0 M.horizon α' →
      M.costFunctional η α μ ≤ M.costFunctional η α' μ) ∧
    ∀ t ∈ Icc 0 M.horizon, μ t = stateLawFrom 0 M.horizon η α t

/-- Defining equality for `IsMFGEquilibrium`. -/
theorem isMFGEquilibrium_def {d : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMFGEquilibrium M η α μ =
      (IsAdmissibleControl M.rateSet 0 M.horizon α ∧
        (∀ α' : ℝ → Matrix (Fin d) (Fin d) ℝ,
          IsAdmissibleControl M.rateSet 0 M.horizon α' →
          M.costFunctional η α μ ≤ M.costFunctional η α' μ) ∧
        ∀ t ∈ Icc 0 M.horizon, μ t = stateLawFrom 0 M.horizon η α t) := rfl

/-- Characterization of `IsMFGEquilibrium`. -/
@[simp, grind =]
theorem isMFGEquilibrium_iff {d : ℕ} {M : FiniteStateMFG d} {η : ProbSimplex d}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsMFGEquilibrium M η α μ ↔
      IsAdmissibleControl M.rateSet 0 M.horizon α ∧
        (∀ α' : ℝ → Matrix (Fin d) (Fin d) ℝ,
          IsAdmissibleControl M.rateSet 0 M.horizon α' →
          M.costFunctional η α μ ≤ M.costFunctional η α' μ) ∧
        ∀ t ∈ Icc 0 M.horizon, μ t = stateLawFrom 0 M.horizon η α t := Iff.rfl

/-- Representative player's Hamiltonian
`H(x, p) = inf_{a ∈ AdmissibleRateVec M.rateSet x} (f(x, a) + ∑_{y ≠ x} a_y p_y)`. -/
noncomputable def FiniteStateMFG.hamiltonian {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦
    M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y) ''
      AdmissibleRateVec M.rateSet x)

/-- Extended Hamiltonian `H̄(x, η, p) = H(x, p) + F(x, η)`. -/
noncomputable def FiniteStateMFG.extHamiltonian {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (η p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.hamiltonian x p + M.runningMeanFieldCost x η

/-- Defining equality for `FiniteStateMFG.hamiltonian`. -/
theorem FiniteStateMFG.hamiltonian_def {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) :
    M.hamiltonian x p =
      sInf ((fun a : EuclideanSpace ℝ (Fin d) ↦
        M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y) ''
          AdmissibleRateVec M.rateSet x) := rfl

/-- Defining equality for `FiniteStateMFG.extHamiltonian`. -/
@[simp, grind =]
theorem FiniteStateMFG.extHamiltonian_def {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (η p : EuclideanSpace ℝ (Fin d)) :
    M.extHamiltonian x η p = M.hamiltonian x p + M.runningMeanFieldCost x η := rfl

/-- For any vector `a` and any `p ∈ gradSubspace x` (`p_x = 0`), the off-diagonal pairing
`∑_{y ≠ x} a_y p_y` equals the Euclidean inner product `⟪a, p⟫`. -/
theorem sum_erase_mul_eq_inner {d : ℕ} {x : Fin d} (a : EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ gradSubspace x) :
    ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y = ⟪a, p⟫ := by
  have hpx : p.ofLp x = 0 := hp
  rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp [hpx, mul_comm]

/-- `M.hamiltonian x p` depends only on the off-diagonal coordinates `(p_y)_{y ≠ x}`. -/
theorem FiniteStateMFG.hamiltonian_congr_offDiag {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hp : ∀ y : Fin d, y ≠ x → p₁.ofLp y = p₂.ofLp y) :
    M.hamiltonian x p₁ = M.hamiltonian x p₂ := by
  unfold FiniteStateMFG.hamiltonian
  congr 1; ext v
  simp only [mem_image]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have hsum : ∑ y ∈ Finset.univ.erase x, a.ofLp y * p₁.ofLp y =
      ∑ y ∈ Finset.univ.erase x, a.ofLp y * p₂.ofLp y :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hp y (Finset.ne_of_mem_erase hy)]
  rw [hsum]

/-- When `M.rateSet` is nonempty and compact and `M.runningActionCost x` is continuous on
`AdmissibleRateVec M.rateSet x`, the Hamiltonian `M.hamiltonian x` attains its minimum at some
admissible rate vector. -/
theorem FiniteStateMFG.exists_mem_admissibleRateVec_hamiltonian_eq {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (x : Fin d)
    (hf : ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (p : EuclideanSpace ℝ (Fin d)) :
    ∃ a ∈ AdmissibleRateVec M.rateSet x,
      M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y =
        M.hamiltonian x p ∧
      ∀ b ∈ AdmissibleRateVec M.rateSet x,
        M.hamiltonian x p ≤
          M.runningActionCost x b + ∑ y ∈ Finset.univ.erase x, b.ofLp y * p.ofLp y := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦
    M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y
  have hlin : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦
      ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y) := by
    have hproj (y : Fin d) : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ a.ofLp y) :=
      (EuclideanSpace.proj y).continuous
    fun_prop
  have hg : ContinuousOn g (AdmissibleRateVec M.rateSet x) := hf.add hlin.continuousOn
  have hK : IsCompact (AdmissibleRateVec M.rateSet x) := isCompact_admissibleRateVec hA_comp x
  have hne : (AdmissibleRateVec M.rateSet x).Nonempty := admissibleRateVec_nonempty hA_ne x
  obtain ⟨a, ha_mem, ha_min⟩ := hK.exists_isMinOn hne hg
  have hbdd : BddBelow (g '' AdmissibleRateVec M.rateSet x) :=
    (hK.image_of_continuousOn hg).bddBelow
  have hcsInf_le : ∀ b ∈ AdmissibleRateVec M.rateSet x, M.hamiltonian x p ≤ g b :=
    fun b hb ↦ csInf_le hbdd ⟨b, hb, rfl⟩
  have hle_csInf : g a ≤ M.hamiltonian x p :=
    le_csInf (hne.image g) (by rintro _ ⟨b, hb, rfl⟩; exact ha_min hb)
  exact ⟨a, ha_mem, le_antisymm hle_csInf (hcsInf_le a ha_mem), hcsInf_le⟩

/-- Upper bound `M.hamiltonian x p ≤ f(x, a) + ∑_{y ≠ x} a_y p_y` for every
`a ∈ AdmissibleRateVec M.rateSet x` when `M.rateSet` is compact and `f(x, ·)` is continuous on
`AdmissibleRateVec M.rateSet x`. -/
theorem FiniteStateMFG.hamiltonian_le {d : ℕ} (M : FiniteStateMFG d)
    (hA_comp : IsCompact M.rateSet) (x : Fin d)
    (hf : ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (p : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ AdmissibleRateVec M.rateSet x) :
    M.hamiltonian x p ≤
      M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun b ↦
    M.runningActionCost x b + ∑ y ∈ Finset.univ.erase x, b.ofLp y * p.ofLp y
  have hlin : Continuous (fun b : EuclideanSpace ℝ (Fin d) ↦
      ∑ y ∈ Finset.univ.erase x, b.ofLp y * p.ofLp y) := by
    have hproj (y : Fin d) : Continuous (fun b : EuclideanSpace ℝ (Fin d) ↦ b.ofLp y) :=
      (EuclideanSpace.proj y).continuous
    fun_prop
  have hg : ContinuousOn g (AdmissibleRateVec M.rateSet x) := hf.add hlin.continuousOn
  have hbdd : BddBelow (g '' AdmissibleRateVec M.rateSet x) :=
    ((isCompact_admissibleRateVec hA_comp x).image_of_continuousOn hg).bddBelow
  exact csInf_le hbdd ⟨a, ha, rfl⟩

/-- Global Lipschitz continuity of `M.hamiltonian x` on `EuclideanSpace ℝ (Fin d)` when
`M.rateSet` is nonempty and compact and `M.runningActionCost x` is continuous on
`AdmissibleRateVec M.rateSet x`. -/
theorem FiniteStateMFG.exists_lipschitzWith_hamiltonian {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (x : Fin d)
    (hf : ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x)) :
    ∃ L : ℝ≥0, LipschitzWith L (M.hamiltonian x) := by
  obtain ⟨R, hR⟩ := (isCompact_admissibleRateVec hA_comp x).isBounded.subset_closedBall 0
  have hR0 : 0 ≤ R := by
    obtain ⟨a₀, ha₀⟩ := admissibleRateVec_nonempty hA_ne x
    exact (norm_nonneg a₀).trans (by simpa using hR ha₀)
  refine ⟨R.toNNReal, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [Real.coe_toNNReal R hR0, Real.dist_eq, dist_eq_norm]
  have hhalf : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      M.hamiltonian x q₁ - M.hamiltonian x q₂ ≤ R * ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
    obtain ⟨a, ha_mem, ha_eq, _⟩ :=
      M.exists_mem_admissibleRateVec_hamiltonian_eq hA_ne hA_comp x hf q₂
    have hle := M.hamiltonian_le hA_comp x hf q₁ ha_mem
    have ha_norm : ‖a‖ ≤ R := by simpa using hR ha_mem
    have hsum_sub : (∑ y ∈ Finset.univ.erase x, a.ofLp y * q₁.ofLp y) -
        ∑ y ∈ Finset.univ.erase x, a.ofLp y * q₂.ofLp y =
        ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff : M.hamiltonian x q₁ - M.hamiltonian x q₂ ≤
        ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) := by
      linarith [hle, ha_eq, hsum_sub]
    let w : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun y ↦ if y = x then 0 else q₁.ofLp y - q₂.ofLp y)
    have hw_mem : w ∈ gradSubspace x := by simp [w]
    have hw_norm : ‖w‖ ≤ ‖q₁ - q₂‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hsq : (if y = x then (0 : ℝ) else q₁.ofLp y - q₂.ofLp y) ^ 2 ≤
          (q₁.ofLp y - q₂.ofLp y) ^ 2 := by
        split_ifs
        · simpa using sq_nonneg (q₁.ofLp y - q₂.ofLp y)
        · exact le_rfl
      exact hsq
    have hinner : ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) = ⟪a, w⟫ := by
      rw [← sum_erase_mul_eq_inner a hw_mem]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [w, Finset.ne_of_mem_erase hy]
    calc M.hamiltonian x q₁ - M.hamiltonian x q₂
      _ ≤ ⟪a, w⟫ := hinner ▸ hdiff
      _ ≤ ‖a‖ * ‖w‖ := real_inner_le_norm a w
      _ ≤ R * ‖q₁ - q₂‖ := mul_le_mul ha_norm hw_norm (norm_nonneg _) hR0
  have h1 := hhalf p₁ p₂
  have h2 := hhalf p₂ p₁
  rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Predicate stating that `γ x p` is the unique minimizer of `a ↦ f x a + ⟪a, p⟫` over
`AdmissibleRateVec A x`. -/
def IsOptimalRateSelector {d : ℕ} (A : Set ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin d) (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  γ x p ∈ AdmissibleRateVec A x ∧
    ∀ a ∈ AdmissibleRateVec A x, a ≠ γ x p →
      f x (γ x p) + ⟪γ x p, p⟫ < f x a + ⟪a, p⟫

/-- Defining equality for `IsOptimalRateSelector`. -/
theorem isOptimalRateSelector_def {d : ℕ} (A : Set ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin d) (p : EuclideanSpace ℝ (Fin d)) :
    IsOptimalRateSelector A f γ x p =
      (γ x p ∈ AdmissibleRateVec A x ∧
        ∀ a ∈ AdmissibleRateVec A x, a ≠ γ x p →
          f x (γ x p) + ⟪γ x p, p⟫ < f x a + ⟪a, p⟫) := rfl

/-- Characterization of `IsOptimalRateSelector`. -/
@[simp, grind =]
theorem isOptimalRateSelector_iff {d : ℕ} {A : Set ℝ}
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin d} {p : EuclideanSpace ℝ (Fin d)} :
    IsOptimalRateSelector A f γ x p ↔
      γ x p ∈ AdmissibleRateVec A x ∧
        ∀ a ∈ AdmissibleRateVec A x, a ≠ γ x p →
          f x (γ x p) + ⟪γ x p, p⟫ < f x a + ⟪a, p⟫ := Iff.rfl

/-- Non-strict optimality consequence of `IsOptimalRateSelector`. -/
theorem IsOptimalRateSelector.le {d : ℕ} {A : Set ℝ}
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin d} {p : EuclideanSpace ℝ (Fin d)}
    (hγ : IsOptimalRateSelector A f γ x p) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ AdmissibleRateVec A x) :
    f x (γ x p) + ⟪γ x p, p⟫ ≤ f x a + ⟪a, p⟫ := by
  by_cases h : a = γ x p
  · subst h; exact le_rfl
  · exact (hγ.2 a ha h).le

/-- When `p ∈ gradSubspace x` and `M.rateSelector` satisfies `IsOptimalRateSelector` at `(x, p)`,
`M.hamiltonian x p` equals `M.runningActionCost x (M.rateSelector x p) + ⟪M.rateSelector x p, p⟫`.
-/
theorem FiniteStateMFG.hamiltonian_eq_of_isOptimalRateSelector {d : ℕ} (M : FiniteStateMFG d)
    {x : Fin d} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ gradSubspace x)
    (hγ : IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p) :
    M.hamiltonian x p =
      M.runningActionCost x (M.rateSelector x p) + ⟪M.rateSelector x p, p⟫ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦
    M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * p.ofLp y
  have hg_eq : ∀ a : EuclideanSpace ℝ (Fin d), g a = M.runningActionCost x a + ⟪a, p⟫ :=
    fun a ↦ by simp only [g, sum_erase_mul_eq_inner a hp]
  have hmin : ∀ a ∈ AdmissibleRateVec M.rateSet x, g (M.rateSelector x p) ≤ g a := fun a ha ↦ by
    rw [hg_eq, hg_eq]; exact hγ.le ha
  have hbdd : BddBelow (g '' AdmissibleRateVec M.rateSet x) :=
    ⟨g (M.rateSelector x p), by rintro _ ⟨a, ha, rfl⟩; exact hmin a ha⟩
  have hle₁ : M.hamiltonian x p ≤ g (M.rateSelector x p) := csInf_le hbdd ⟨_, hγ.1, rfl⟩
  have hle₂ : g (M.rateSelector x p) ≤ M.hamiltonian x p :=
    le_csInf ⟨_, _, hγ.1, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hmin a ha)
  rw [← hg_eq]; exact le_antisymm hle₁ hle₂

/-- Strict convexity of `f x` on `AdmissibleRateVec A x` (for nonempty compact convex `A` and
continuous `f x`) guarantees the existence of an optimal rate selector `γ`. -/
theorem exists_isOptimalRateSelector_of_strictConvexOn {d : ℕ} {A : Set ℝ}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (hA_conv : Convex ℝ A)
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ x : Fin d, ContinuousOn (f x) (AdmissibleRateVec A x))
    (hf_sconv : ∀ x : Fin d, StrictConvexOn ℝ (AdmissibleRateVec A x) (f x)) :
    ∃ γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ x p, IsOptimalRateSelector A f γ x p := by
  have hex : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      ∃ a₀ ∈ AdmissibleRateVec A x, ∀ a ∈ AdmissibleRateVec A x, a ≠ a₀ →
        f x a₀ + ⟪a₀, p⟫ < f x a + ⟪a, p⟫ := fun x p ↦ by
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ f x a + ⟪a, p⟫
    have hΦ_cont : ContinuousOn Φ (AdmissibleRateVec A x) :=
      (hf_cont x).add (continuous_id.inner continuous_const).continuousOn
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
      (isCompact_admissibleRateVec hA_comp x).exists_isMinOn (admissibleRateVec_nonempty hA_ne x)
        hΦ_cont
    refine ⟨a₀, ha₀_mem, fun a ha hne ↦ ?_⟩
    rcases lt_or_eq_of_le (ha₀_min ha) with hlt | heq
    · exact hlt
    · exfalso
      let mid := (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • a
      have hmid_mem : mid ∈ AdmissibleRateVec A x :=
        convex_admissibleRateVec hA_conv x ha₀_mem ha (by norm_num) (by norm_num) (by norm_num)
      have hsc := (hf_sconv x).2 ha₀_mem ha hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have hsc_mul : f x mid < (1 / 2 : ℝ) * f x a₀ + (1 / 2 : ℝ) * f x a := by
        simpa [mid, smul_eq_mul] using hsc
      have hinner_mid : ⟪mid, p⟫ = (1 / 2 : ℝ) * ⟪a₀, p⟫ + (1 / 2 : ℝ) * ⟪a, p⟫ := by
        simp [mid, inner_add_left, inner_smul_left]
      have hΦ_mid : Φ mid < Φ a₀ := by dsimp only [Φ] at heq ⊢; linarith
      exact not_lt_of_ge (ha₀_min hmid_mem) hΦ_mid
  choose γ hγ_mem hγ_min using hex
  exact ⟨γ, fun x p ↦ ⟨hγ_mem x p, hγ_min x p⟩⟩

/-- Berge continuity for the unique minimizer: when `A` is compact, `f x` is continuous on
`AdmissibleRateVec A x`, and `γ` satisfies `IsOptimalRateSelector A f γ x p` for all `p`,
the map `p ↦ γ x p` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_of_isOptimalRateSelector {d : ℕ} {A : Set ℝ} (hA_comp : IsCompact A)
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin d} (hf_cont : ContinuousOn (f x) (AdmissibleRateVec A x))
    (hγ : ∀ p : EuclideanSpace ℝ (Fin d), IsOptimalRateSelector A f γ x p) :
    Continuous (γ x) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hseq_ex⟩ := hnot
  choose p hp_dist hp_far using fun n : ℕ ↦ hseq_ex (1 / ((n : ℝ) + 1)) (by positivity)
  have hp_tend : Tendsto p atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ (hp_dist n).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hN' : 1 < δ * ((N : ℝ) + 1) := by linarith [(div_lt_iff₀ hδ).mp hN]
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hK : IsCompact (AdmissibleRateVec A x) := isCompact_admissibleRateVec hA_comp x
  obtain ⟨a_lim, ha_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hK.isSeqCompact (fun n ↦ (hγ (p n)).1)
  have ha_ne : a_lim ≠ γ x p₀ := by
    intro heq
    subst heq
    have hd0 : Tendsto (fun k ↦ dist (γ x (p (φ k))) (γ x p₀)) atTop (𝓝 0) := by
      have ht := hφ_tend.dist (tendsto_const_nhds (x := γ x p₀))
      simpa only [Function.comp_def, dist_self] using ht
    have hge : ∀ k : ℕ, ε ≤ dist (γ x (p (φ k))) (γ x p₀) := fun k ↦ hp_far (φ k)
    have hlim : ε ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hd0 hge
    linarith
  have hpφ : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 p₀) := hp_tend.comp hφ_mono.tendsto_atTop
  have hf_tend : Tendsto (fun k ↦ f x (γ x (p (φ k)))) atTop (𝓝 (f x a_lim)) :=
    (hf_cont.continuousWithinAt ha_lim_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Eventually.of_forall fun k ↦ (hγ (p (φ k))).1⟩)
  have hlhs_tend : Tendsto (fun k ↦ f x (γ x (p (φ k))) + ⟪γ x (p (φ k)), p (φ k)⟫) atTop
      (𝓝 (f x a_lim + ⟪a_lim, p₀⟫)) :=
    hf_tend.add (Filter.Tendsto.inner hφ_tend hpφ)
  have hrhs_tend : Tendsto (fun k ↦ f x (γ x p₀) + ⟪γ x p₀, p (φ k)⟫) atTop
      (𝓝 (f x (γ x p₀) + ⟪γ x p₀, p₀⟫)) :=
    tendsto_const_nhds.add (Filter.Tendsto.inner tendsto_const_nhds hpφ)
  have hle_lim : f x a_lim + ⟪a_lim, p₀⟫ ≤ f x (γ x p₀) + ⟪γ x p₀, p₀⟫ :=
    le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend fun k ↦ (hγ (p (φ k))).le (hγ p₀).1
  exact not_lt_of_ge hle_lim ((hγ p₀).2 a_lim ha_lim_mem ha_ne)

/-- Classical solution on `[t₀, M.horizon]` to the coupled forward-backward finite-state MFG ODE
system starting from initial distribution `η` at `t₀`. -/
def IsMFGSystemSolutionOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (η : ProbSimplex d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  t₀ ≤ M.horizon ∧
    ContinuousOn u (Icc t₀ M.horizon) ∧
    ContinuousOn μ (Icc t₀ M.horizon) ∧
    (∀ t ∈ Icc t₀ M.horizon, μ t ∈ probSimplexSet d) ∧
    μ t₀ = (η : EuclideanSpace ℝ (Fin d)) ∧
    (∀ x : Fin d, (u M.horizon).ofLp x = M.terminalCost x (μ M.horizon)) ∧
    (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (u s).ofLp x)
        (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc t₀ M.horizon) t) ∧
    ∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (μ s).ofLp x)
        (∑ y : Fin d, (μ t).ofLp y * (M.rateSelector y (discreteGrad (u t) y)).ofLp x)
        (Icc t₀ M.horizon) t

/-- Classical solution on `[0, M.horizon]` to the coupled forward-backward MFG ODE system. -/
def IsMFGSystemSolution {d : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMFGSystemSolutionOn M 0 η u μ

/-- Defining equality for `IsMFGSystemSolutionOn`. -/
theorem isMFGSystemSolutionOn_def {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (η : ProbSimplex d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMFGSystemSolutionOn M t₀ η u μ =
      (t₀ ≤ M.horizon ∧
        ContinuousOn u (Icc t₀ M.horizon) ∧
        ContinuousOn μ (Icc t₀ M.horizon) ∧
        (∀ t ∈ Icc t₀ M.horizon, μ t ∈ probSimplexSet d) ∧
        μ t₀ = (η : EuclideanSpace ℝ (Fin d)) ∧
        (∀ x : Fin d, (u M.horizon).ofLp x = M.terminalCost x (μ M.horizon)) ∧
        (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
          HasDerivWithinAt (fun s ↦ (u s).ofLp x)
            (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc t₀ M.horizon) t) ∧
        ∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
          HasDerivWithinAt (fun s ↦ (μ s).ofLp x)
            (∑ y : Fin d, (μ t).ofLp y * (M.rateSelector y (discreteGrad (u t) y)).ofLp x)
            (Icc t₀ M.horizon) t) := rfl

/-- Defining equality for `IsMFGSystemSolution`. -/
@[simp, grind =]
theorem isMFGSystemSolution_iff {d : ℕ} {M : FiniteStateMFG d} {η : ProbSimplex d}
    {u μ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsMFGSystemSolution M η u μ ↔ IsMFGSystemSolutionOn M 0 η u μ := Iff.rfl

/-- Feedback Markovian control induced by a value trajectory `u`:
`(equilibriumControl M u t)_{x, y} = (M.rateSelector x (discreteGrad (u t) x))_y`. -/
def FiniteStateMFG.equilibriumControl {d : ℕ} (M : FiniteStateMFG d)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun x y ↦ (M.rateSelector x (discreteGrad (u t) x)).ofLp y

/-- Matrix entry evaluation of `FiniteStateMFG.equilibriumControl`. -/
@[simp, grind =]
theorem FiniteStateMFG.equilibriumControl_apply {d : ℕ} (M : FiniteStateMFG d)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x y : Fin d) :
    M.equilibriumControl u t x y = (M.rateSelector x (discreteGrad (u t) x)).ofLp y := rfl

/-- Row vector evaluation of `FiniteStateMFG.equilibriumControl`. -/
@[simp]
theorem FiniteStateMFG.toLp_equilibriumControl_row {d : ℕ} (M : FiniteStateMFG d)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : Fin d) :
    WithLp.toLp 2 (M.equilibriumControl u t x) = M.rateSelector x (discreteGrad (u t) x) :=
  rfl

end Papers.arxiv_2602_13169
