module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.ShiftJets
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Distributions
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.Basic
public import PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmTest

/-!
# Discrete-Time Systems, Shift-Jet Spaces, Flatness, and Distribution Sequences

Re-exports and paper-faithful instantiations of the canonical discrete-time flatness carriers
and foundational theorems from `PaperLib.Optimization.Control.DiscreteTimeFlatness.*` inside
`namespace Papers.arxiv_2602_08385`.

## Main declarations

- **Shift-jet spaces**: `ShiftIndex`, `ShiftJet`, `trajJet`, `shiftJetReflect`, `shiftJetProj`,
  `shiftJetStep`, `sliceInject`, `sliceEval`, `finrank_shiftJet`, `finrank_shiftJet_zero_pred`.
- **Jacobians and discrete-time plants**: `jacX`, `jacU`, `jacXU`, `rank_jacU_eq_m_iff_injective`,
  `rank_jacXU_eq_n_iff_surjective`, `DiscretePlant`, `ExtendedPlant`,
  `exists_extendedPlant_around`, `ExtendedPlant.associated`.
- **Equilibria, trajectories, and flatness**: `IsEquilibrium`, `IsTrajectory`,
  `IsExtendedTrajectory`, `IsExtendedTrajectoryOn`, `jetCylinder`, `FlatRepresentation`,
  `IsFlatAt`, `IsForwardFlatAt`, `IsBackwardFlatAt`.
- **Geometric distributions and Theorem 1**: `IsSmoothDistributionOn`,
  `ProjectableVectorFieldOn`, `ProjectableDistributionOn`, `IsLargestProjectableSubdistOn`,
  `AlgorithmStep`, `AlgorithmSequenceOn`, `dimE_eq_of_isForwardFlatAt`,
  `thm_forward_flatness_criterion`, `exists_state_forwardFlat_output`.

## Source correspondence

- `main.tex` (`arXiv:2602.08385v1`, Section 2):
  - `\label{sec:two}`, `\label{eq:sysEq_ext_inv}`: `jacX`, `jacU`, `jacXU`,
    `DiscretePlant`, `ExtendedPlant`, `exists_extendedPlant_around`.
  - `\label{def:flatness}`, `\label{def:backward-flatness}`:
    `FlatRepresentation`, `IsFlatAt`, `IsForwardFlatAt`, `IsBackwardFlatAt`.
  - `\label{alg:definition_sequence}`, `\label{thm:condition}`: `IsSmoothDistributionOn`,
    `ProjectableVectorFieldOn`, `ProjectableDistributionOn`, `IsLargestProjectableSubdistOn`,
    `AlgorithmStep`, `AlgorithmSequenceOn`, `thm_forward_flatness_criterion`.
-/

public section

namespace Papers.arxiv_2602_08385

open Filter Function Matrix Set Topology
open scoped ContDiff

/-! ### 1. Shift-Jet Spaces -/

section ShiftJets

/-- Multi-index set for shifts `y^j_{[A j, B j]}` across `m` components. -/
abbrev ShiftIndex := Dynamics.DiscreteTime.ShiftIndex

/-- Finite-dimensional real vector space of shifted multi-index jets `y_{[A, B]}`. -/
abbrev ShiftJet := Dynamics.DiscreteTime.ShiftJet

/-- Evaluates a bi-infinite trajectory `y` at time `t` on the multi-index shift window `[A, B]`. -/
abbrev trajJet := @Dynamics.DiscreteTime.trajJet

theorem trajJet_def {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ) :
    trajJet y A B t = fun idx ↦ y (t + idx.2.1) idx.1 :=
  Dynamics.DiscreteTime.trajJet_def y A B t

theorem trajJet_apply {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ)
    (idx : ShiftIndex m A B) :
    trajJet y A B t idx = y (t + idx.2.1) idx.1 :=
  Dynamics.DiscreteTime.trajJet_apply y A B t idx

theorem trajJet_const_eq {m : ℕ} (y₀ : Fin m → ℝ) (A B : Fin m → ℤ) (t₁ t₂ : ℤ) :
    trajJet (fun _ ↦ y₀) A B t₁ = trajJet (fun _ ↦ y₀) A B t₂ :=
  Dynamics.DiscreteTime.trajJet_const_eq y₀ A B t₁ t₂

/-- Continuous linear pullback along a reindexing map between multi-index shift sets. -/
noncomputable abbrev shiftJetLinearCLE := @Dynamics.DiscreteTime.shiftJetLinearCLE

/-- Time-reflection equivalence `s ↦ c - s` between mirrored shift-jet spaces. -/
noncomputable abbrev shiftJetReflect := @Dynamics.DiscreteTime.shiftJetReflect

theorem shiftJetReflect_apply {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (w : ShiftJet m (fun j ↦ c - B j) (fun j ↦ c - A j))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A j) (B j)) :
    shiftJetReflect A B c w ⟨j, s, hs⟩ =
      w ⟨j, c - s, ⟨by obtain ⟨_, h2⟩ := hs; dsimp only; omega,
        by obtain ⟨h1, _⟩ := hs; dsimp only; omega⟩⟩ :=
  Dynamics.DiscreteTime.shiftJetReflect_apply A B c w j s hs

theorem shiftJetReflect_symm_apply {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (w : ShiftJet m A B) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (c - B j) (c - A j)) :
    (shiftJetReflect A B c).symm w ⟨j, s, hs⟩ =
      w ⟨j, c - s, ⟨by obtain ⟨_, h2⟩ := hs; omega,
        by obtain ⟨h1, _⟩ := hs; omega⟩⟩ :=
  Dynamics.DiscreteTime.shiftJetReflect_symm_apply A B c w j s hs

/-- Time reflection intertwines `trajJet` of `y_hat t = y (2 * k - t)` with `trajJet` of `y`. -/
theorem shiftJetReflect_trajJet {m : ℕ} (y y_hat : ℤ → Fin m → ℝ)
    (A B : Fin m → ℤ) (c k l : ℤ) (hy : ∀ t j, y_hat t j = y (2 * k - t) j) :
    shiftJetReflect A B c (trajJet y_hat (fun j ↦ c - B j) (fun j ↦ c - A j) (k - l)) =
      trajJet y A B (k + l - c) :=
  Dynamics.DiscreteTime.shiftJetReflect_trajJet y y_hat A B c k l hy

/-- Coordinate projection from a larger shift window `[A, B]` onto a sub-window `[A', B']`. -/
noncomputable abbrev shiftJetProj := @Dynamics.DiscreteTime.shiftJetProj

theorem shiftJetProj_apply {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j)
    (w : ShiftJet m A B) (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A' j) (B' j)) :
    shiftJetProj hA hB w ⟨j, s, hs⟩ =
      w ⟨j, s, le_trans (hA j) hs.1, le_trans hs.2 (hB j)⟩ :=
  Dynamics.DiscreteTime.shiftJetProj_apply hA hB w j s hs

theorem shiftJetProj_trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j) (t : ℤ) :
    shiftJetProj hA hB (trajJet y A B t) = trajJet y A' B' t :=
  Dynamics.DiscreteTime.shiftJetProj_trajJet y hA hB t

/-- One-step forward-shift operator on shift-jet spaces. -/
noncomputable abbrev shiftJetStep := @Dynamics.DiscreteTime.shiftJetStep

theorem shiftJetStep_apply {m : ℕ} (A B : Fin m → ℤ)
    (w : ShiftJet m A (fun j ↦ B j + 1))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A j) (B j)) :
    shiftJetStep A B w ⟨j, s, hs⟩ =
      w ⟨j, s + 1, ⟨by have := hs.1; omega, by have := hs.2; dsimp only; omega⟩⟩ :=
  Dynamics.DiscreteTime.shiftJetStep_apply A B w j s hs

theorem shiftJetStep_trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) (A B : Fin m → ℤ) (t : ℤ) :
    shiftJetStep A B (trajJet y A (fun j ↦ B j + 1) t) = trajJet y A B (t + 1) :=
  Dynamics.DiscreteTime.shiftJetStep_trajJet y A B t

/-- Injects an `m`-vector into the multi-index time slice `k : Fin m → ℤ` of a shift-jet space. -/
noncomputable abbrev sliceInject := @Dynamics.DiscreteTime.sliceInject

theorem sliceInject_apply {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (h : Fin m → ℝ) (idx : ShiftIndex m A B) :
    sliceInject A B k hkA hkB h idx = if idx.2.1 = k idx.1 then h idx.1 else 0 :=
  Dynamics.DiscreteTime.sliceInject_def A B k hkA hkB ▸ rfl

theorem sliceInject_apply_same {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (h : Fin m → ℝ) (j : Fin m) (hs : k j ∈ Set.Icc (A j) (B j)) :
    sliceInject A B k hkA hkB h ⟨j, k j, hs⟩ = h j :=
  Dynamics.DiscreteTime.sliceInject_apply_same A B k hkA hkB h j hs

theorem sliceInject_apply_ne {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (h : Fin m → ℝ) {j : Fin m} {s : ℤ} (hs : s ∈ Set.Icc (A j) (B j))
    (hne : s ≠ k j) :
    sliceInject A B k hkA hkB h ⟨j, s, hs⟩ = 0 :=
  Dynamics.DiscreteTime.sliceInject_apply_ne A B k hkA hkB h hs hne

/-- Evaluates a shift-jet vector on the multi-index time slice `k : Fin m → ℤ`. -/
noncomputable abbrev sliceEval := @Dynamics.DiscreteTime.sliceEval

theorem sliceEval_apply {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (w : ShiftJet m A B) (j : Fin m) :
    sliceEval A B k hkA hkB w j = w ⟨j, k j, hkA j, hkB j⟩ :=
  Dynamics.DiscreteTime.sliceEval_apply A B k hkA hkB w j

theorem sliceEval_comp_sliceInject {m : ℕ} (A B k : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j) :
    (sliceEval A B k hkA hkB).comp (sliceInject A B k hkA hkB) =
      ContinuousLinearMap.id ℝ (Fin m → ℝ) :=
  Dynamics.DiscreteTime.sliceEval_comp_sliceInject A B k hkA hkB

theorem shiftJetProj_comp_sliceInject_eq_zero {m : ℕ} {A B A' B' k : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j)
    (hout : ∀ j, k j < A' j ∨ B' j < k j) :
    (shiftJetProj hA hB).comp (sliceInject A B k hkA hkB) = 0 :=
  Dynamics.DiscreteTime.shiftJetProj_comp_sliceInject_eq_zero hA hB hkA hkB hout

theorem shiftJetStep_comp_sliceInject_top {m : ℕ} (A B : Fin m → ℤ)
    (hkA : ∀ j, A j ≤ B j) (hkA1 : ∀ j, A j ≤ B j + 1) :
    (shiftJetStep A B).comp (sliceInject A (fun j ↦ B j + 1) (fun j ↦ B j + 1)
      hkA1 (fun _ ↦ le_rfl)) =
      sliceInject A B B hkA (fun _ ↦ le_rfl) :=
  Dynamics.DiscreteTime.shiftJetStep_comp_sliceInject_top A B hkA hkA1

/-- Exact real vector-space dimension of the shift-jet space `y_{[-A, B - 1]}`. -/
theorem finrank_shiftJet {m : ℕ} (A B : Fin m → ℕ) :
    Module.finrank ℝ (ShiftJet m (fun j ↦ -(A j : ℤ)) (fun j ↦ (B j : ℤ) - 1)) =
      ∑ j : Fin m, (A j + B j) :=
  Dynamics.DiscreteTime.finrank_shiftJet A B

/-- Exact real vector-space dimension of the forward shift-jet space `y_{[0, R₂ - 1]}`. -/
theorem finrank_shiftJet_zero_pred {m : ℕ} (R₂ : Fin m → ℕ) :
    Module.finrank ℝ (ShiftJet m 0 (fun j ↦ (R₂ j : ℤ) - 1)) = ∑ j : Fin m, R₂ j :=
  Dynamics.DiscreteTime.finrank_shiftJet_zero_pred R₂

end ShiftJets

/-! ### 2. Jacobians, Submersivity, and Discrete-Time Plants -/

section Plants

/-- Partial Jacobian matrix `\partial_x f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable abbrev jacX := @Dynamics.DiscreteTime.jacX

/-- Partial Jacobian matrix `\partial_u f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable abbrev jacU := @Dynamics.DiscreteTime.jacU

/-- Full state-input Jacobian matrix `\partial_{(x, u)} f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable abbrev jacXU := @Dynamics.DiscreteTime.jacXU

theorem jacX_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i j : Fin n) :
    jacX f x u i j = deriv (fun t : ℝ ↦ f (x + t • Pi.single j 1) u i) 0 :=
  Dynamics.DiscreteTime.jacX_apply f x u i j

theorem jacU_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    jacU f x u i j = deriv (fun t : ℝ ↦ f x (u + t • Pi.single j 1) i) 0 :=
  Dynamics.DiscreteTime.jacU_apply f x u i j

theorem jacXU_apply_inl {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i j : Fin n) :
    jacXU f x u i (Sum.inl j) = jacX f x u i j :=
  Dynamics.DiscreteTime.jacXU_apply_inl f x u i j

theorem jacXU_apply_inr {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    jacXU f x u i (Sum.inr j) = jacU f x u i j :=
  Dynamics.DiscreteTime.jacXU_apply_inr f x u i j

theorem jacX_apply_of_hasFDerivAt {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (fun x' ↦ f x' u) L x) (i j : Fin n) :
    jacX f x u i j = L (Pi.single j 1) i :=
  Dynamics.DiscreteTime.jacX_apply_of_hasFDerivAt hf i j

theorem jacU_apply_of_hasFDerivAt {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ} {L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (fun u' ↦ f x u') L u) (i : Fin n) (j : Fin m) :
    jacU f x u i j = L (Pi.single j 1) i :=
  Dynamics.DiscreteTime.jacU_apply_of_hasFDerivAt hf i j

theorem jacX_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' u) x) :
    jacX f x u = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ (fun x' ↦ f x' u) x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
  Dynamics.DiscreteTime.jacX_eq_toMatrix_fderiv hf

theorem jacU_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u' ↦ f x u') u) :
    jacU f x u = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ (fun u' ↦ f x u') u : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
  Dynamics.DiscreteTime.jacU_eq_toMatrix_fderiv hf

theorem jacXU_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f.uncurry (x, u)) :
    jacXU f x u = LinearMap.toMatrix
      ((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin m)))
      (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ f.uncurry (x, u) : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) :=
  Dynamics.DiscreteTime.jacXU_eq_toMatrix_fderiv hf

/-- The input Jacobian `\partial_u f(x, u)` has full column rank `m` iff the partial
Fréchet derivative `D_u f(x, u)` is injective. -/
theorem rank_jacU_eq_m_iff_injective {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u' ↦ f x u') u) :
    (jacU f x u).rank = m ↔ Function.Injective (fderiv ℝ (fun u' ↦ f x u') u) :=
  Dynamics.DiscreteTime.rank_jacU_eq_m_iff_injective hf

/-- The state-input Jacobian `\partial_{(x, u)} f(x, u)` has full row rank `n` iff the
total Fréchet derivative `D f(x, u)` is surjective. -/
theorem rank_jacXU_eq_n_iff_surjective {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f.uncurry (x, u)) :
    (jacXU f x u).rank = n ↔ Function.Surjective (fderiv ℝ f.uncurry (x, u)) :=
  Dynamics.DiscreteTime.rank_jacXU_eq_n_iff_surjective hf

/-- Smooth nonlinear time-invariant discrete-time system `x^+ = f(x, u)` with independent inputs
and submersivity on an open state-input domain. -/
abbrev DiscretePlant := Dynamics.DiscreteTime.DiscretePlant

/-- Local diffeomorphic extension `(x^+, \zeta) = (f(x, u), g(x, u))` of a discrete-time
plant with smooth inverse `(x, u) = (\psi_x(x^+, \zeta), \psi_u(x^+, \zeta))`. -/
abbrev ExtendedPlant := Dynamics.DiscreteTime.ExtendedPlant

/-- Every discrete-time plant admits a local diffeomorphic extension `(f, g)` around any point
`(x₀, u₀)` in its domain. -/
theorem exists_extendedPlant_around {n m : ℕ} (P : DiscretePlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ P.domain) :
    ∃ E : ExtendedPlant n m, (x₀, u₀) ∈ E.domain ∧ E.domain ⊆ P.domain ∧ E.f = P.f :=
  Dynamics.DiscreteTime.exists_extendedPlant_around P x₀ u₀ h0

/-- Time-mirrored associated system `z^+ = \psi_x(z, v), \eta = \psi_u(z, v)` of an extended
discrete-time plant. -/
noncomputable abbrev ExtendedPlant.associated {n m : ℕ} (E : ExtendedPlant n m) :
    ExtendedPlant n m :=
  Dynamics.DiscreteTime.ExtendedPlant.associated E

theorem associated_associated_eq {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.associated = E :=
  Dynamics.DiscreteTime.associated_associated_eq E

theorem associated_f {n m : ℕ} (E : ExtendedPlant n m) : E.associated.f = E.ψx :=
  Dynamics.DiscreteTime.associated_f E

theorem associated_g {n m : ℕ} (E : ExtendedPlant n m) : E.associated.g = E.ψu :=
  Dynamics.DiscreteTime.associated_g E

theorem associated_ψx {n m : ℕ} (E : ExtendedPlant n m) : E.associated.ψx = E.f :=
  Dynamics.DiscreteTime.associated_ψx E

theorem associated_ψu {n m : ℕ} (E : ExtendedPlant n m) : E.associated.ψu = E.g :=
  Dynamics.DiscreteTime.associated_ψu E

theorem associated_domain {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.domain = E.codomain :=
  Dynamics.DiscreteTime.associated_domain E

theorem associated_codomain {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.codomain = E.domain :=
  Dynamics.DiscreteTime.associated_codomain E

end Plants

/-! ### 3. Equilibria, Trajectories, and Flatness -/

section Flatness

/-- Equilibrium condition `(x₀, u₀) ∈ P.domain` and `P.f x₀ u₀ = x₀` for a discrete-time plant. -/
abbrev IsEquilibrium := @Dynamics.DiscreteTime.IsEquilibrium

theorem isEquilibrium_iff {n m : ℕ} (P : DiscretePlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsEquilibrium P x₀ u₀ ↔ (x₀, u₀) ∈ P.domain ∧ P.f x₀ u₀ = x₀ :=
  Dynamics.DiscreteTime.isEquilibrium_iff P x₀ u₀

/-- Bi-infinite trajectory `(x, u)` satisfying `x^+ = f(x, u)`. -/
abbrev IsTrajectory := @Dynamics.DiscreteTime.IsTrajectory

/-- Bi-infinite extended trajectory `(x, u, \zeta)` satisfying `x^+ = f(x, u)` and
`\zeta = g(x, u)` at every integer time step. -/
abbrev IsExtendedTrajectory := @Dynamics.DiscreteTime.IsExtendedTrajectory

theorem isExtendedTrajectory_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (ζ : ℤ → Fin m → ℝ) :
    IsExtendedTrajectory E x u ζ ↔
      ∀ t : ℤ, (x t, u t) ∈ E.domain ∧ x (t + 1) = E.f (x t) (u t) ∧ ζ t = E.g (x t) (u t) :=
  Dynamics.DiscreteTime.isExtendedTrajectory_iff E x u ζ

/-- Finite-window extended trajectory segment on `[a, b]`. -/
abbrev IsExtendedTrajectoryOn := @Dynamics.DiscreteTime.IsExtendedTrajectoryOn

/-- Coordinatewise cylinder neighborhood in a shift-jet space induced by `S ⊆ ℝ^m`. -/
abbrev jetCylinder := @Dynamics.DiscreteTime.jetCylinder

theorem mem_jetCylinder_iff {m : ℕ} {A B : Fin m → ℤ} (S : Set (Fin m → ℝ))
    (w : ShiftJet m A B) :
    w ∈ jetCylinder S ↔ ∀ idx, w idx ∈ (fun v : Fin m → ℝ ↦ v idx.1) '' S :=
  Dynamics.DiscreteTime.mem_jetCylinder_iff S w

/-- The cylinder set `jetCylinder S` is open whenever `S ⊆ ℝ^m` is open. -/
theorem isOpen_jetCylinder {m : ℕ} {A B : Fin m → ℤ} {S : Set (Fin m → ℝ)}
    (hS : IsOpen S) : IsOpen (jetCylinder (A := A) (B := B) S) :=
  Dynamics.DiscreteTime.isOpen_jetCylinder hS

theorem trajJet_mem_jetCylinder {m : ℕ} {y : ℤ → Fin m → ℝ} {A B : Fin m → ℤ}
    {S : Set (Fin m → ℝ)} (hy : ∀ t, y t ∈ S) (t : ℤ) :
    trajJet y A B t ∈ jetCylinder S :=
  Dynamics.DiscreteTime.trajJet_mem_jetCylinder hy t

theorem jetCylinder_mono {m : ℕ} {A B : Fin m → ℤ} {S T : Set (Fin m → ℝ)} (hST : S ⊆ T) :
    jetCylinder (A := A) (B := B) S ⊆ jetCylinder T :=
  Dynamics.DiscreteTime.jetCylinder_mono hST

theorem shiftJetReflect_mem_jetCylinder_iff {m : ℕ} (A B : Fin m → ℤ) (c : ℤ)
    (S : Set (Fin m → ℝ)) (w : ShiftJet m (fun j ↦ c - B j) (fun j ↦ c - A j)) :
    shiftJetReflect A B c w ∈ jetCylinder S ↔ w ∈ jetCylinder S :=
  Dynamics.DiscreteTime.shiftJetReflect_mem_jetCylinder_iff A B c S w

theorem shiftJetProj_mem_jetCylinder {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j ≤ A' j) (hB : ∀ j, B' j ≤ B j) (S : Set (Fin m → ℝ))
    {w : ShiftJet m A B} (hw : w ∈ jetCylinder S) :
    shiftJetProj hA hB w ∈ jetCylinder S :=
  Dynamics.DiscreteTime.shiftJetProj_mem_jetCylinder hA hB S hw

/-- Local smooth difference-flat representation of an extended plant `E` around `(x₀, u₀)` with
flat-output shift orders `Q₁, Q₂` and parameterizing shift orders `R₁, R₂`. -/
abbrev FlatRepresentation {n m : ℕ} := @Dynamics.DiscreteTime.FlatRepresentation n m

/-- Difference flatness of `E` around `(x₀, u₀)`. -/
abbrev IsFlatAt := @Dynamics.DiscreteTime.IsFlatAt

theorem isFlatAt_def {n m : ℕ} (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsFlatAt E x₀ u₀ =
      (∃ Q₁ Q₂ R₁ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)) :=
  Dynamics.DiscreteTime.isFlatAt_def E x₀ u₀

theorem isFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsFlatAt E x₀ u₀ ↔
      ∃ Q₁ Q₂ R₁ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :=
  Dynamics.DiscreteTime.isFlatAt_iff E x₀ u₀

/-- Forward-flatness (`Q₁ = 0`, `R₁ = 0`) of `E` around `(x₀, u₀)`. -/
abbrev IsForwardFlatAt := @Dynamics.DiscreteTime.IsForwardFlatAt

theorem isForwardFlatAt_def {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsForwardFlatAt E x₀ u₀ =
      (∃ Q₂ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂)) :=
  Dynamics.DiscreteTime.isForwardFlatAt_def E x₀ u₀

theorem isForwardFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsForwardFlatAt E x₀ u₀ ↔
      ∃ Q₂ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :=
  Dynamics.DiscreteTime.isForwardFlatAt_iff E x₀ u₀

theorem IsForwardFlatAt.isFlatAt {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (h : IsForwardFlatAt E x₀ u₀) :
    IsFlatAt E x₀ u₀ :=
  Dynamics.DiscreteTime.IsForwardFlatAt.isFlatAt h

/-- Backward-flatness (`Q₂ = 0`, `R₂ = 0`) of `E` around `(x₀, u₀)`. -/
abbrev IsBackwardFlatAt := @Dynamics.DiscreteTime.IsBackwardFlatAt

theorem isBackwardFlatAt_def {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsBackwardFlatAt E x₀ u₀ =
      (∃ Q₁ R₁ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0)) :=
  Dynamics.DiscreteTime.isBackwardFlatAt_def E x₀ u₀

theorem isBackwardFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsBackwardFlatAt E x₀ u₀ ↔
      ∃ Q₁ R₁ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) :=
  Dynamics.DiscreteTime.isBackwardFlatAt_iff E x₀ u₀

theorem IsBackwardFlatAt.isFlatAt {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (h : IsBackwardFlatAt E x₀ u₀) :
    IsFlatAt E x₀ u₀ :=
  Dynamics.DiscreteTime.IsBackwardFlatAt.isFlatAt h

end Flatness

/-! ### 4. Distribution Sequence and Theorem 1 -/

section Distributions

/-- Smooth rank-`d` distribution `D` on an open set `U`. -/
abbrev IsSmoothDistributionOn := @Dynamics.DiscreteTime.IsSmoothDistributionOn

theorem isSmoothDistributionOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (D : E → Submodule ℝ E) (d : ℕ) :
    IsSmoothDistributionOn U D d ↔
      IsOpen U ∧
        ∃ v : Fin d → E → E, (∀ i, ContDiffOn ℝ ∞ (v i) U) ∧
          ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
            D p = Submodule.span ℝ (Set.range (fun i ↦ v i p)) :=
  Dynamics.DiscreteTime.isSmoothDistributionOn_iff U D d

/-- Smooth vector field `v` on `U ⊆ ℝ^n × ℝ^m` projectable under `f` onto `V ⊆ ℝ^n`. -/
abbrev ProjectableVectorFieldOn := @Dynamics.DiscreteTime.ProjectableVectorFieldOn

theorem projectableVectorFieldOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (v : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) :
    ProjectableVectorFieldOn U V f v ↔
      ContDiffOn ℝ ∞ v U ∧
        ∃ w : (Fin n → ℝ) → (Fin n → ℝ), ContDiffOn ℝ ∞ w V ∧
          ∀ p ∈ U, f p.1 p.2 ∈ V ∧ fderiv ℝ f.uncurry p (v p) = w (f p.1 p.2) :=
  Dynamics.DiscreteTime.projectableVectorFieldOn_iff U V f v

/-- Smooth rank-`d` distribution `D` on `U` admitting a basis of projectable vector fields. -/
abbrev ProjectableDistributionOn := @Dynamics.DiscreteTime.ProjectableDistributionOn

theorem projectableDistributionOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) :
    ProjectableDistributionOn U V f D d ↔
      IsOpen U ∧ IsOpen V ∧
        ∃ v : Fin d → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ),
          (∀ i, ProjectableVectorFieldOn U V f (v i)) ∧
          ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ v i p) ∧
            D p = Submodule.span ℝ (Set.range (fun i ↦ v i p)) :=
  Dynamics.DiscreteTime.projectableDistributionOn_iff U V f D d

/-- `D` is the largest projectable subdistribution of `E` on `(U, V)` with respect to `f`. -/
abbrev IsLargestProjectableSubdistOn := @Dynamics.DiscreteTime.IsLargestProjectableSubdistOn

theorem isLargestProjectableSubdistOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (E D : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (d : ℕ) :
    IsLargestProjectableSubdistOn U V f E D d ↔
      ProjectableDistributionOn U V f D d ∧
        (∀ p ∈ U, D p ≤ E p) ∧
        ∀ (U' : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V' : Set (Fin n → ℝ))
          (D' : (Fin n → ℝ) × (Fin m → ℝ) → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
          (d' : ℕ),
          U' ⊆ U → IsOpen U' → V' ⊆ V → IsOpen V' →
          ProjectableDistributionOn U' V' f D' d' →
          (∀ p ∈ U', D' p ≤ E p) →
          ∀ p ∈ U', D' p ≤ D p :=
  Dynamics.DiscreteTime.isLargestProjectableSubdistOn_iff U V f E D d

/-- Sequence of distributions `(E_k, D_k, \Delta_k)` and ranks generated by Algorithm 1. -/
abbrev AlgorithmStep := Dynamics.DiscreteTime.AlgorithmStep

/-- Validity of the Algorithm 1 distribution sequence `seq` on open sets `(U, V)` for `f`. -/
abbrev AlgorithmSequenceOn := @Dynamics.DiscreteTime.AlgorithmSequenceOn

theorem algorithmSequenceOn_iff {n m : ℕ}
    (U : Set ((Fin n → ℝ) × (Fin m → ℝ))) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (seq : AlgorithmStep n m) :
    AlgorithmSequenceOn U V f seq ↔
      IsOpen U ∧ IsOpen V ∧ (∀ p ∈ U, f p.1 p.2 ∈ V ∧ p.1 ∈ V) ∧
        seq.dimE 0 = m ∧
        (∀ p ∈ U, seq.E 0 p =
          Submodule.span ℝ (Set.range (fun j : Fin m ↦ ((0 : Fin n → ℝ), Pi.single j 1)))) ∧
        ∀ k : ℕ,
          IsLargestProjectableSubdistOn U V f (seq.E k) (seq.D k) (seq.dimD k) ∧
          IsSmoothDistributionOn V (seq.Δ (k + 1)) (seq.dimΔ (k + 1)) ∧
          (∀ p ∈ U, seq.Δ (k + 1) (f p.1 p.2) =
            Submodule.map (fderiv ℝ f.uncurry p : _ →ₗ[ℝ] _) (seq.D k p)) ∧
          seq.dimE (k + 1) = seq.dimΔ (k + 1) + m ∧
          (∀ p ∈ U, seq.E (k + 1) p =
            Submodule.comap (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ) : _ →ₗ[ℝ] _)
              (seq.Δ (k + 1) p.1)) :=
  Dynamics.DiscreteTime.algorithmSequenceOn_iff U V f seq

/-- Necessity direction of **Theorem 1**: under constant-rank regularity of the Algorithm 1
distribution sequence `seq` around an equilibrium `(x₀, u₀)` stabilizing at `kbar ≥ 1`,
forward-flatness of `E` around `(x₀, u₀)` implies `seq.dimE (kbar - 1) = n + m`. -/
theorem dimE_eq_of_isForwardFlatAt
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hfwd : IsForwardFlatAt E x₀ u₀) :
    seq.dimE (kbar - 1) = n + m :=
  Dynamics.DiscreteTime.dimE_eq_of_isForwardFlatAt
    E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hfwd

/-- **Theorem 1**: Under constant-rank regularity of the Algorithm 1
distribution sequence `seq` and of `ker(df_p) ⊓ E_k(p)` (`k < kbar`) around an equilibrium
`(x₀, u₀)` stabilizing at `kbar ≥ 1`, `E` is forward-flat around `(x₀, u₀)` if and only if
`seq.dimE (kbar - 1) = n + m`. -/
theorem thm_forward_flatness_criterion
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d) :
    IsForwardFlatAt E x₀ u₀ ↔ seq.dimE (kbar - 1) = n + m :=
  Dynamics.DiscreteTime.isForwardFlatAt_iff_dimE_eq
    E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hker

/-- **Algorithm 2, Footnote 3**: If Algorithm 1 terminates around an equilibrium `(x₀, u₀)` with
constant-rank regularity of `ker(df_p) ⊓ E_k(p)` (`k < kbar`) and `seq.dimE (kbar - 1) = n + m`,
then `E` admits a forward-flat representation (`Q₁ = 0, Q₂ = 0, R₁ = 0`) with state-only flat
output `y = φ_state x`. -/
theorem exists_state_forwardFlat_output
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.domain) (h0_U : (x₀, u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d)
    (hflat : seq.dimE (kbar - 1) = n + m) :
    ∃ (R₂ : Fin m → ℕ) (F : FlatRepresentation E x₀ u₀ 0 0 0 R₂)
      (φ_state : (Fin n → ℝ) → (Fin m → ℝ)),
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_state x :=
  Dynamics.DiscreteTime.exists_state_forwardFlatRepresentation_of_algorithmSequence
    E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hker hflat

end Distributions

end Papers.arxiv_2602_08385
