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

public import Papers.arxiv_2602_08385.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Time-Mirrored Associated Systems and Backward-Flatness Characterization

Formalization of the time-mirrored associated discrete-time system, the one-to-one trajectory
correspondence, invariance of difference flatness under time-mirroring, duality between
forward-flatness and backward-flatness, and constructive lifting of a state-only forward-flat
output of the associated system to an `(x, u)`-dependent backward-flat output of the original
system.

## Main declarations

- **Shift-jet reindexing**: `shiftJetCongr`, `shiftJetCongr_trajJet`,
  `shiftJetCongr_mem_jetCylinder_iff`, `reflectQ1`, `reflectQ2`, `reflectRX`, `reflectRU`.
- **Time-mirrored trajectories and involutivity**: `mirrorState`, `mirrorSignal`,
  `isExtendedTrajectory_associated_iff`, `isEquilibrium_associated_iff`, `associated_involution`.
- **Mirrored flat representation and flatness equivalence**: `FlatRepresentation.congrSystem`,
  `FlatRepresentation.associated`, `FlatRepresentation.associated_flat_output_mirror`,
  `FlatRepresentation.associated_associated_φ_eq`, `isFlatAt_associated_iff`.
- **Forward- and backward-flatness duality**: `isBackwardFlatAt_associated_iff`,
  `isForwardFlatAt_associated_iff`.
- **Algorithmic test and `(x, u)`-flat output lifting**:
  `not_isBackwardFlatAt_of_not_isForwardFlatAt_associated`,
  `isBackwardFlatAt_of_isForwardFlatAt_associated`,
  `exists_xu_backwardFlatRepresentation_of_state_forwardFlat`,
  `isBackwardFlatAt_iff_associated_dimE_eq`,
  `exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence`,
  `IsBackwardFlatAt.exists_xu_flatOutput`.

## Source correspondence

- `main.tex` (`arXiv:2602.08385v1`, Section 3 & Section 4.1):
  - `\label{thm:time_mirrored_system}`,
    `\label{eq:correspondence}`: `mirrorState`, `mirrorSignal`,
    `isExtendedTrajectory_associated_iff`, `isEquilibrium_associated_iff`.
  - `\label{rem:assoc_of_assoc}`: `associated_involution`.
  - `\label{thm:mirrored}`, `\label{eq:flat_output_other_dir}`:
    `FlatRepresentation.associated`, `FlatRepresentation.associated_φ_apply`,
    `FlatRepresentation.associated_Fx_apply`, `FlatRepresentation.associated_Fu_apply`,
    `FlatRepresentation.associated_flat_output_mirror`,
    `FlatRepresentation.associated_associated_φ_eq`, `isFlatAt_associated_iff`.
  - `\label{cor:flatness_of_mirrored_system}`: `isBackwardFlatAt_associated_iff`,
    `isForwardFlatAt_associated_iff`.
  - `\label{alg:testing_backward_flatness}` & Remark 3:
    `not_isBackwardFlatAt_of_not_isForwardFlatAt_associated`,
    `isBackwardFlatAt_of_isForwardFlatAt_associated`,
    `exists_xu_backwardFlatRepresentation_of_state_forwardFlat`,
    `isBackwardFlatAt_iff_associated_dimE_eq`,
    `exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence`,
    `IsBackwardFlatAt.exists_xu_flatOutput`.
-/

public section

namespace Papers.arxiv_2602_08385

open Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Shift-Jet Reindexing -/

section ShiftJetCongr

/-- Continuous linear equivalence between shift-jet spaces with pointwise equal bounds. -/
noncomputable def shiftJetCongr {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j) :
    ShiftJet m A B ≃L[ℝ] ShiftJet m A' B' where
  toFun w idx := w ⟨idx.1, idx.2.1,
    by have := idx.2.2.1; rw [hA idx.1]; exact this,
    by have := idx.2.2.2; rw [hB idx.1]; exact this⟩
  invFun w idx := w ⟨idx.1, idx.2.1,
    by have := idx.2.2.1; rw [← hA idx.1]; exact this,
    by have := idx.2.2.2; rw [← hB idx.1]; exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by ext ⟨j, s, hs⟩; rfl
  right_inv w := by ext ⟨j, s, hs⟩; rfl
  continuous_toFun := continuous_pi fun idx ↦ continuous_apply _
  continuous_invFun := continuous_pi fun idx ↦ continuous_apply _

/-- Pointwise evaluation of `shiftJetCongr`. -/
@[simp]
theorem shiftJetCongr_apply {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j)
    (w : ShiftJet m A B) (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A' j) (B' j)) :
    shiftJetCongr hA hB w ⟨j, s, hs⟩ =
      w ⟨j, s, by rw [hA j]; exact hs.1, by rw [hB j]; exact hs.2⟩ := by
  rfl

/-- Pointwise evaluation of `(shiftJetCongr hA hB).symm`. -/
@[simp]
theorem shiftJetCongr_symm_apply {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j)
    (w : ShiftJet m A' B') (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (A j) (B j)) :
    (shiftJetCongr hA hB).symm w ⟨j, s, hs⟩ =
      w ⟨j, s, by rw [← hA j]; exact hs.1, by rw [← hB j]; exact hs.2⟩ := by
  rfl

/-- Inverse of `shiftJetCongr` as reindexing along the symmetric bound equalities. -/
theorem shiftJetCongr_symm {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j) :
    (shiftJetCongr hA hB).symm =
      shiftJetCongr (fun j ↦ (hA j).symm) (fun j ↦ (hB j).symm) := by
  rfl

/-- Reindexing along equal shift bounds is the identity equivalence. -/
theorem shiftJetCongr_refl {m : ℕ} {A B : Fin m → ℤ}
    (hA : ∀ j, A j = A j) (hB : ∀ j, B j = B j) :
    shiftJetCongr hA hB = ContinuousLinearEquiv.refl ℝ (ShiftJet m A B) := by
  ext w idx; rfl

/-- Reindexing along pointwise equal bounds preserves trajectory jets. -/
theorem shiftJetCongr_trajJet {m : ℕ} (y : ℤ → Fin m → ℝ) {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j) (t : ℤ) :
    shiftJetCongr hA hB (trajJet y A B t) = trajJet y A' B' t := by
  ext ⟨j, s, hs⟩
  simp only [shiftJetCongr_apply, trajJet_apply]

/-- Reindexing along pointwise equal bounds preserves coordinate cylinder neighborhoods. -/
theorem shiftJetCongr_mem_jetCylinder_iff {m : ℕ} {A B A' B' : Fin m → ℤ}
    (hA : ∀ j, A j = A' j) (hB : ∀ j, B j = B' j)
    (S : Set (Fin m → ℝ)) (w : ShiftJet m A B) :
    shiftJetCongr hA hB w ∈ jetCylinder S ↔ w ∈ jetCylinder S := by
  simp only [mem_jetCylinder_iff]
  constructor
  · intro hw ⟨j, s, hs⟩
    exact hw ⟨j, s, by rw [← hA j]; exact hs.1, by rw [← hB j]; exact hs.2⟩
  · intro hw ⟨j, s, hs⟩
    exact hw ⟨j, s, by rw [hA j]; exact hs.1, by rw [hB j]; exact hs.2⟩

end ShiftJetCongr

/-! ### 2. Time-Mirrored Trajectories and Involutivity -/

section MirroredTrajectories

/-- Time-mirrored state trajectory `z(l) = x(2k + 1 - l)` centered at integer step `k`. -/
def mirrorState {n : ℕ} (k : ℤ) (x : ℤ → Fin n → ℝ) : ℤ → Fin n → ℝ :=
  fun l ↦ x (2 * k + 1 - l)

/-- Definitional equality for `mirrorState`. -/
theorem mirrorState_def {n : ℕ} (k : ℤ) (x : ℤ → Fin n → ℝ) :
    mirrorState k x = fun l ↦ x (2 * k + 1 - l) := by
  rfl

/-- Pointwise evaluation of `mirrorState`. -/
@[simp]
theorem mirrorState_apply {n : ℕ} (k : ℤ) (x : ℤ → Fin n → ℝ) (l : ℤ) :
    mirrorState k x l = x (2 * k + 1 - l) := by
  rfl

/-- Applying `mirrorState k` twice recovers the original state trajectory. -/
@[simp]
theorem mirrorState_mirrorState {n : ℕ} (k : ℤ) (x : ℤ → Fin n → ℝ) :
    mirrorState k (mirrorState k x) = x := by
  ext l j; simp only [mirrorState_apply]; congr 1; omega

/-- Shift identity relating `mirrorState k x (k - l + 1)` to `x (k + l)`. -/
theorem mirrorState_shift_eq {n : ℕ} (k l : ℤ) (x : ℤ → Fin n → ℝ) :
    mirrorState k x (k - l + 1) = x (k + l) := by
  simp only [mirrorState_apply]; congr 1; omega

/-- Time-mirroring a constant state trajectory leaves it unchanged. -/
theorem mirrorState_const {n : ℕ} (k : ℤ) (c : Fin n → ℝ) :
    mirrorState k (fun _ ↦ c) = fun _ ↦ c := by
  rfl

/-- Time-mirrored input or extension signal `s_hat(l) = s(2k - l)` centered at integer step `k`. -/
def mirrorSignal {m : ℕ} (k : ℤ) (s : ℤ → Fin m → ℝ) : ℤ → Fin m → ℝ :=
  fun l ↦ s (2 * k - l)

/-- Definitional equality for `mirrorSignal`. -/
theorem mirrorSignal_def {m : ℕ} (k : ℤ) (s : ℤ → Fin m → ℝ) :
    mirrorSignal k s = fun l ↦ s (2 * k - l) := by
  rfl

/-- Pointwise evaluation of `mirrorSignal`. -/
@[simp]
theorem mirrorSignal_apply {m : ℕ} (k : ℤ) (s : ℤ → Fin m → ℝ) (l : ℤ) :
    mirrorSignal k s l = s (2 * k - l) := by
  rfl

/-- Applying `mirrorSignal k` twice recovers the original signal. -/
@[simp]
theorem mirrorSignal_mirrorSignal {m : ℕ} (k : ℤ) (s : ℤ → Fin m → ℝ) :
    mirrorSignal k (mirrorSignal k s) = s := by
  ext l j; simp only [mirrorSignal_apply]; congr 1; omega

/-- Shift identity relating `mirrorSignal k s (k - l)` to `s (k + l)`. -/
theorem mirrorSignal_shift_eq {m : ℕ} (k l : ℤ) (s : ℤ → Fin m → ℝ) :
    mirrorSignal k s (k - l) = s (k + l) := by
  simp only [mirrorSignal_apply]; congr 1; omega

/-- Time-mirroring a constant signal leaves it unchanged. -/
theorem mirrorSignal_const {m : ℕ} (k : ℤ) (c : Fin m → ℝ) :
    mirrorSignal k (fun _ ↦ c) = fun _ ↦ c := by
  rfl

private theorem isExtendedTrajectory_associated_of_orig {n m : ℕ} (E : ExtendedPlant n m)
    (k : ℤ) {x : ℤ → Fin n → ℝ} {u ζ : ℤ → Fin m → ℝ}
    (h : IsExtendedTrajectory E x u ζ) :
    IsExtendedTrajectory E.associated (mirrorState k x) (mirrorSignal k ζ)
      (mirrorSignal k u) := by
  rw [isExtendedTrajectory_iff] at h ⊢
  intro t
  let s : ℤ := 2 * k - t
  obtain ⟨hdom, hf, hg⟩ := h s
  have hidx1 : 2 * k + 1 - t = s + 1 := by omega
  have hidx2 : 2 * k + 1 - (t + 1) = s := by omega
  have hidx3 : 2 * k - t = s := rfl
  simp only [mirrorState_apply, mirrorSignal_apply, associated_domain, associated_f,
    associated_g, hidx1, hidx2, hidx3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf, hg]
    exact E.maps_into (x s) (u s) hdom
  · rw [hf, hg]
    exact (E.left_inv (x s) (u s) hdom).1.symm
  · rw [hf, hg]
    exact (E.left_inv (x s) (u s) hdom).2.symm

/-- For any fixed integer time step `k`, `(x, u, ζ)` is an extended trajectory of `E` if and
only if `(z, v, η)` defined by `z(l) = x(2k + 1 - l)`, `v(l) = ζ(2k - l)`, `η(l) = u(2k - l)`
is an extended trajectory of the associated system `E.associated`. -/
theorem isExtendedTrajectory_associated_iff {n m : ℕ} (E : ExtendedPlant n m)
    (k : ℤ) (x : ℤ → Fin n → ℝ) (u ζ : ℤ → Fin m → ℝ) :
    IsExtendedTrajectory E x u ζ ↔
      IsExtendedTrajectory E.associated (mirrorState k x) (mirrorSignal k ζ)
        (mirrorSignal k u) := by
  refine ⟨isExtendedTrajectory_associated_of_orig E k, fun h ↦ ?_⟩
  have hback := isExtendedTrajectory_associated_of_orig E.associated k h
  simpa only [associated_associated_eq, mirrorState_mirrorState, mirrorSignal_mirrorSignal]
    using hback

/-- Under `(x₀, u₀) ∈ E.domain`, `(x₀, u₀)` is an equilibrium of `E` iff `(E.f x₀ u₀, E.g x₀ u₀)`
is an equilibrium of `E.associated`. -/
theorem isEquilibrium_associated_iff {n m : ℕ} (E : ExtendedPlant n m)
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (h0 : (x₀, u₀) ∈ E.domain) :
    IsEquilibrium E.associated.toDiscretePlant (E.f x₀ u₀) (E.g x₀ u₀) ↔
      IsEquilibrium E.toDiscretePlant x₀ u₀ := by
  rw [isEquilibrium_iff, isEquilibrium_iff, associated_domain, associated_f]
  exact ⟨fun h ↦ ⟨h0, ((E.left_inv x₀ u₀ h0).1.symm.trans h.2).symm⟩,
    fun h ↦ ⟨E.maps_into x₀ u₀ h0, by rw [(E.left_inv x₀ u₀ h0).1, h.2]⟩⟩

/-- Forming the time-mirrored associated system is an involution:
`(E.associated).associated = E`. -/
theorem associated_involution {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.associated = E :=
  associated_associated_eq E

end MirroredTrajectories

/-! ### 3. Mirrored Flat Representation and Flatness Equivalence -/

section MirroredFlatness

/-- Transports a `FlatRepresentation` along propositional equalities of the plant and
equilibrium point. -/
def FlatRepresentation.congrSystem {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E₁ x₁ u₁ Q₁ Q₂ R₁ R₂)
    (hE : E₁ = E₂) (hx : x₁ = x₂) (hu : u₁ = u₂) :
    FlatRepresentation E₂ x₂ u₂ Q₁ Q₂ R₁ R₂ := by
  subst hE
  subst hx
  subst hu
  exact F

/-- Transporting a `FlatRepresentation` preserves its flat-output map `φ`. -/
@[simp]
theorem FlatRepresentation.congrSystem_φ {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E₁ x₁ u₁ Q₁ Q₂ R₁ R₂)
    (hE : E₁ = E₂) (hx : x₁ = x₂) (hu : u₁ = u₂) :
    (F.congrSystem hE hx hu).φ = F.φ := by
  subst hE; subst hx; subst hu; rfl

/-- Transporting a `FlatRepresentation` preserves its state parameterization `Fx`. -/
@[simp]
theorem FlatRepresentation.congrSystem_Fx {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E₁ x₁ u₁ Q₁ Q₂ R₁ R₂)
    (hE : E₁ = E₂) (hx : x₁ = x₂) (hu : u₁ = u₂) :
    (F.congrSystem hE hx hu).Fx = F.Fx := by
  subst hE; subst hx; subst hu; rfl

/-- Transporting a `FlatRepresentation` preserves its input parameterization `Fu`. -/
@[simp]
theorem FlatRepresentation.congrSystem_Fu {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E₁ x₁ u₁ Q₁ Q₂ R₁ R₂)
    (hE : E₁ = E₂) (hx : x₁ = x₂) (hu : u₁ = u₂) :
    (F.congrSystem hE hx hu).Fu = F.Fu := by
  subst hE; subst hx; subst hu; rfl

/-- Transporting a `FlatRepresentation` along reflexive equalities is the identity. -/
@[simp]
theorem FlatRepresentation.congrSystem_rfl {n m : ℕ} {E : ExtendedPlant n m}
    {x : Fin n → ℝ} {u : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x u Q₁ Q₂ R₁ R₂) :
    F.congrSystem rfl rfl rfl = F := by
  rfl

/-- Time-reflection equivalence mapping forward-shifted jets `[1, Q₁]` to backward-shifted jets
`[-Q₁, -1]`. -/
noncomputable def reflectQ1 {m : ℕ} (Q₁ : Fin m → ℕ) :
    ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) ≃L[ℝ]
      ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) :=
  (shiftJetCongr (fun j ↦ by omega) (fun j ↦ by omega)).trans
    (shiftJetReflect (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0)

/-- Time-reflection equivalence mapping backward-shifted jets `[-Q₂, -1]` to forward-shifted jets
`[1, Q₂]`. -/
noncomputable def reflectQ2 {m : ℕ} (Q₂ : Fin m → ℕ) :
    ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) ≃L[ℝ]
      ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) :=
  (shiftJetCongr (fun j ↦ by omega) (fun j ↦ by omega)).trans
    (shiftJetReflect (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0)

/-- Time-reflection equivalence around `-1` mapping `[-R₂, R₁ - 1]` to `[-R₁, R₂ - 1]`. -/
noncomputable def reflectRX {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) ≃L[ℝ]
      ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) :=
  (shiftJetCongr (fun j ↦ by omega) (fun j ↦ by omega)).trans
    (shiftJetReflect (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-1))

/-- Time-reflection equivalence around `0` mapping `[-R₂, R₁]` to `[-R₁, R₂]`. -/
noncomputable def reflectRU {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) ≃L[ℝ]
      ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) :=
  (shiftJetCongr (fun j ↦ by omega) (fun j ↦ by omega)).trans
    (shiftJetReflect (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0)

/-- Pointwise evaluation of `reflectQ1`. -/
@[simp]
theorem reflectQ1_apply {m : ℕ} (Q₁ : Fin m → ℕ)
    (w : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(Q₁ j : ℤ)) (-1)) :
    reflectQ1 Q₁ w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectQ1, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_apply]; erw [shiftJetCongr_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- Pointwise evaluation of `(reflectQ1 Q₁).symm`. -/
@[simp]
theorem reflectQ1_symm_apply {m : ℕ} (Q₁ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1)) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (1 : ℤ) (Q₁ j : ℤ)) :
    (reflectQ1 Q₁).symm w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectQ1, ContinuousLinearEquiv.symm_trans_apply]
  erw [shiftJetCongr_symm_apply, shiftJetReflect_symm_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- Pointwise evaluation of `reflectQ2`. -/
@[simp]
theorem reflectQ2_apply {m : ℕ} (Q₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1)) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (1 : ℤ) (Q₂ j : ℤ)) :
    reflectQ2 Q₂ w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectQ2, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_apply]; erw [shiftJetCongr_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- Pointwise evaluation of `(reflectQ2 Q₂).symm`. -/
@[simp]
theorem reflectQ2_symm_apply {m : ℕ} (Q₂ : Fin m → ℕ)
    (w : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ))) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(Q₂ j : ℤ)) (-1)) :
    (reflectQ2 Q₂).symm w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectQ2, ContinuousLinearEquiv.symm_trans_apply]
  erw [shiftJetCongr_symm_apply, shiftJetReflect_symm_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- Pointwise evaluation of `reflectRX`. -/
@[simp]
theorem reflectRX_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(R₁ j : ℤ)) ((R₂ j : ℤ) - 1)) :
    reflectRX R₁ R₂ w ⟨j, s, hs⟩ =
      w ⟨j, -1 - s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectRX, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_apply]; erw [shiftJetCongr_apply]

/-- Pointwise evaluation of `(reflectRX R₁ R₂).symm`. -/
@[simp]
theorem reflectRX_symm_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(R₂ j : ℤ)) ((R₁ j : ℤ) - 1)) :
    (reflectRX R₁ R₂).symm w ⟨j, s, hs⟩ =
      w ⟨j, -1 - s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectRX, ContinuousLinearEquiv.symm_trans_apply]
  erw [shiftJetCongr_symm_apply, shiftJetReflect_symm_apply]

/-- Pointwise evaluation of `reflectRU`. -/
@[simp]
theorem reflectRU_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(R₁ j : ℤ)) (R₂ j : ℤ)) :
    reflectRU R₁ R₂ w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectRU, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_apply]; erw [shiftJetCongr_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- Pointwise evaluation of `(reflectRU R₁ R₂).symm`. -/
@[simp]
theorem reflectRU_symm_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))) (j : Fin m) (s : ℤ)
    (hs : s ∈ Set.Icc (-(R₂ j : ℤ)) (R₁ j : ℤ)) :
    (reflectRU R₁ R₂).symm w ⟨j, s, hs⟩ =
      w ⟨j, -s, ⟨by have := hs.2; dsimp only; omega, by have := hs.1; dsimp only; omega⟩⟩ := by
  dsimp only [reflectRU, ContinuousLinearEquiv.symm_trans_apply]
  erw [shiftJetCongr_symm_apply, shiftJetReflect_symm_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- `reflectQ1 Q₁` is left-inverse to `reflectQ2 Q₁`. -/
@[simp]
theorem reflectQ1_reflectQ2 {m : ℕ} (Q₁ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1)) :
    reflectQ1 Q₁ (reflectQ2 Q₁ w) = w := by
  ext ⟨j, s, hs⟩; simp only [reflectQ1_apply, reflectQ2_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- `reflectQ2 Q₂` is left-inverse to `reflectQ1 Q₂`. -/
@[simp]
theorem reflectQ2_reflectQ1 {m : ℕ} (Q₂ : Fin m → ℕ)
    (w : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ))) :
    reflectQ2 Q₂ (reflectQ1 Q₂ w) = w := by
  ext ⟨j, s, hs⟩; simp only [reflectQ2_apply, reflectQ1_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- `reflectRX R₂ R₁` is left-inverse to `reflectRX R₁ R₂`. -/
@[simp]
theorem reflectRX_reflectRX {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) :
    reflectRX R₂ R₁ (reflectRX R₁ R₂ w) = w := by
  ext ⟨j, s, hs⟩; simp only [reflectRX_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- `reflectRU R₂ R₁` is left-inverse to `reflectRU R₁ R₂`. -/
@[simp]
theorem reflectRU_reflectRU {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) :
    reflectRU R₂ R₁ (reflectRU R₁ R₂ w) = w := by
  ext ⟨j, s, hs⟩; simp only [reflectRU_apply]
  refine congrArg w (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))); dsimp only; omega

/-- `reflectQ1` intertwines mirrored trajectory jets `[1, Q₁]` with `[-Q₁, -1]`. -/
theorem reflectQ1_trajJet {m : ℕ} (Q₁ : Fin m → ℕ) (v ζ : ℤ → Fin m → ℝ)
    (k l : ℤ) (hv : ∀ t j, v t j = ζ (2 * k - t) j) :
    reflectQ1 Q₁ (trajJet v (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) (k - l)) =
      trajJet ζ (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) (k + l) := by
  dsimp only [reflectQ1, ContinuousLinearEquiv.trans_apply]; rw [shiftJetCongr_trajJet]
  simpa using shiftJetReflect_trajJet ζ v (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0 k l hv

/-- `reflectQ2` intertwines mirrored trajectory jets `[-Q₂, -1]` with `[1, Q₂]`. -/
theorem reflectQ2_trajJet {m : ℕ} (Q₂ : Fin m → ℕ) (η u : ℤ → Fin m → ℝ)
    (k l : ℤ) (hη : ∀ t j, η t j = u (2 * k - t) j) :
    reflectQ2 Q₂ (trajJet η (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) (k - l)) =
      trajJet u (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) (k + l) := by
  dsimp only [reflectQ2, ContinuousLinearEquiv.trans_apply]; rw [shiftJetCongr_trajJet]
  simpa using shiftJetReflect_trajJet u η (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 k l hη

/-- `reflectRX` intertwines mirrored trajectory jets `[-R₂, R₁ - 1]` with `[-R₁, R₂ - 1]`. -/
theorem reflectRX_trajJet {m : ℕ} (R₁ R₂ : Fin m → ℕ) (y_hat y : ℤ → Fin m → ℝ)
    (k l : ℤ) (hy : ∀ t j, y_hat t j = y (2 * k - t) j) :
    reflectRX R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) (k - l)) =
      trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (k + l + 1) := by
  dsimp only [reflectRX, ContinuousLinearEquiv.trans_apply]; rw [shiftJetCongr_trajJet]
  have h := shiftJetReflect_trajJet y y_hat
    (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-1) k l hy
  have hidx : k + l - -1 = k + l + 1 := by omega
  rwa [hidx] at h

/-- `reflectRU` intertwines mirrored trajectory jets `[-R₂, R₁]` with `[-R₁, R₂]`. -/
theorem reflectRU_trajJet {m : ℕ} (R₁ R₂ : Fin m → ℕ) (y_hat y : ℤ → Fin m → ℝ)
    (k l : ℤ) (hy : ∀ t j, y_hat t j = y (2 * k - t) j) :
    reflectRU R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) (k - l)) =
      trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (k + l) := by
  dsimp only [reflectRU, ContinuousLinearEquiv.trans_apply]; rw [shiftJetCongr_trajJet]
  simpa using shiftJetReflect_trajJet y y_hat
    (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 k l hy

/-- `reflectQ1` maps constant trajectory jets to constant trajectory jets. -/
theorem reflectQ1_const {m : ℕ} (Q₁ : Fin m → ℕ) (c : Fin m → ℝ) :
    reflectQ1 Q₁ (trajJet (fun _ ↦ c) (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) 0) =
      trajJet (fun _ ↦ c) (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0 := by
  simpa using reflectQ1_trajJet Q₁ (fun _ ↦ c) (fun _ ↦ c) 0 0 (fun _ _ ↦ rfl)

/-- `reflectQ2` maps constant trajectory jets to constant trajectory jets. -/
theorem reflectQ2_const {m : ℕ} (Q₂ : Fin m → ℕ) (c : Fin m → ℝ) :
    reflectQ2 Q₂ (trajJet (fun _ ↦ c) (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) 0) =
      trajJet (fun _ ↦ c) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 := by
  simpa using reflectQ2_trajJet Q₂ (fun _ ↦ c) (fun _ ↦ c) 0 0 (fun _ _ ↦ rfl)

/-- `reflectRX` maps constant trajectory jets to constant trajectory jets. -/
theorem reflectRX_const {m : ℕ} (R₁ R₂ : Fin m → ℕ) (c : Fin m → ℝ) :
    reflectRX R₁ R₂ (trajJet (fun _ ↦ c) (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) 0) =
      trajJet (fun _ ↦ c) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 := by
  have h := reflectRX_trajJet R₁ R₂ (fun _ ↦ c) (fun _ ↦ c) 0 0 (fun _ _ ↦ rfl)
  simpa [trajJet_const_eq c _ _ 1 0] using h

/-- `reflectRU` maps constant trajectory jets to constant trajectory jets. -/
theorem reflectRU_const {m : ℕ} (R₁ R₂ : Fin m → ℕ) (c : Fin m → ℝ) :
    reflectRU R₁ R₂ (trajJet (fun _ ↦ c) (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) 0) =
      trajJet (fun _ ↦ c) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 := by
  simpa using reflectRU_trajJet R₁ R₂ (fun _ ↦ c) (fun _ ↦ c) 0 0 (fun _ _ ↦ rfl)

/-- `reflectQ1` preserves coordinate cylinder neighborhoods. -/
theorem reflectQ1_mem_jetCylinder_iff {m : ℕ} (Q₁ : Fin m → ℕ)
    (S : Set (Fin m → ℝ)) (w : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) :
    reflectQ1 Q₁ w ∈ jetCylinder S ↔ w ∈ jetCylinder S := by
  dsimp only [reflectQ1, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_mem_jetCylinder_iff, shiftJetCongr_mem_jetCylinder_iff]

/-- `reflectQ2` preserves coordinate cylinder neighborhoods. -/
theorem reflectQ2_mem_jetCylinder_iff {m : ℕ} (Q₂ : Fin m → ℕ)
    (S : Set (Fin m → ℝ)) (w : ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1)) :
    reflectQ2 Q₂ w ∈ jetCylinder S ↔ w ∈ jetCylinder S := by
  dsimp only [reflectQ2, ContinuousLinearEquiv.trans_apply]
  rw [shiftJetReflect_mem_jetCylinder_iff, shiftJetCongr_mem_jetCylinder_iff]

/-- Flat-output map `φ̂(η_{[-Q₂, -1]}, z, v, v_{[1, Q₁]})` of the time-mirrored associated
system induced by a `FlatRepresentation` `F`. -/
noncomputable def FlatRepresentation.associatedPhi {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (η_jet : ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1))
    (z : Fin n → ℝ) (v : Fin m → ℝ)
    (v_jet : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) : Fin m → ℝ :=
  F.φ (reflectQ1 Q₁ v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 Q₂ η_jet)

/-- Definitional equality for `FlatRepresentation.associatedPhi`. -/
theorem FlatRepresentation.associatedPhi_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associatedPhi = fun η_jet z v v_jet ↦
      F.φ (reflectQ1 Q₁ v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 Q₂ η_jet) := by
  rfl

/-- Pointwise evaluation of `FlatRepresentation.associatedPhi`. -/
@[simp]
theorem FlatRepresentation.associatedPhi_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (η_jet : ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1)) (z : Fin n → ℝ)
    (v : Fin m → ℝ) (v_jet : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) :
    F.associatedPhi η_jet z v v_jet =
      F.φ (reflectQ1 Q₁ v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 Q₂ η_jet) := by
  rfl

/-- State parameterizing map `z = F_x(ŷ_{[-R₂, R₁ - 1]})` of the time-mirrored associated
system induced by `F`. -/
noncomputable def FlatRepresentation.associatedFx {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w_x : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) : Fin n → ℝ :=
  F.Fx (reflectRX R₁ R₂ w_x)

/-- Definitional equality for `FlatRepresentation.associatedFx`. -/
theorem FlatRepresentation.associatedFx_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associatedFx = fun w_x ↦ F.Fx (reflectRX R₁ R₂ w_x) := by
  rfl

/-- Pointwise evaluation of `FlatRepresentation.associatedFx`. -/
@[simp]
theorem FlatRepresentation.associatedFx_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w_x : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) :
    F.associatedFx w_x = F.Fx (reflectRX R₁ R₂ w_x) := by
  rfl

/-- Input parameterizing map `v = g(F_x(ŷ_{[-R₂ + 1, R₁]}), F_u(ŷ_{[-R₂, R₁]}))` of the
time-mirrored associated system induced by `F`. -/
noncomputable def FlatRepresentation.associatedFu {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) : Fin m → ℝ :=
  E.g
    (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU R₁ R₂ w)))
    (F.Fu (reflectRU R₁ R₂ w))

/-- Definitional equality for `FlatRepresentation.associatedFu`. -/
theorem FlatRepresentation.associatedFu_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associatedFu = fun w ↦
      E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU R₁ R₂ w)))
        (F.Fu (reflectRU R₁ R₂ w)) := by
  rfl

/-- Pointwise evaluation of `FlatRepresentation.associatedFu`. -/
@[simp]
theorem FlatRepresentation.associatedFu_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) :
    F.associatedFu w =
      E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU R₁ R₂ w)))
        (F.Fu (reflectRU R₁ R₂ w)) := by
  rfl

/-- Constructs the time-mirrored `FlatRepresentation` of `E.associated` around
`(E.f x₀ u₀, E.g x₀ u₀)` with swapped shift orders `(Q₂, Q₁, R₂, R₁)`. -/
noncomputable def FlatRepresentation.associated {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) Q₂ Q₁ R₂ R₁ := by
  classical
  have h0 : (x₀, u₀) ∈ E.domain :=
    F.nbhd_subset_domain ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩
  have heq_f : E.f x₀ u₀ = x₀ :=
    ((isEquilibrium_iff E.toDiscretePlant x₀ u₀).mp F.isEquilibrium).2
  have hzv₀ : (E.f x₀ u₀, E.g x₀ u₀) ∈ E.codomain := E.maps_into x₀ u₀ h0
  let Ψ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) :=
    fun p ↦ (E.ψx p.1 p.2, E.ψu p.1 p.2)
  have hΨ_cont : ContinuousOn Ψ E.codomain :=
    E.contDiffOn_ψx.continuousOn.prodMk E.contDiffOn_ψu.continuousOn
  let W : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    E.codomain ∩ Ψ ⁻¹' (F.stateNbhd ×ˢ F.inputNbhd)
  have hW_open : IsOpen W :=
    hΨ_cont.isOpen_inter_preimage E.isOpen_codomain (F.isOpen_stateNbhd.prod F.isOpen_inputNbhd)
  have hzv₀_W : (E.f x₀ u₀, E.g x₀ u₀) ∈ W :=
    ⟨hzv₀, by
      simp only [Ψ, Set.mem_preimage, Set.mem_prod, (E.left_inv x₀ u₀ h0).1,
        (E.left_inv x₀ u₀ h0).2]
      exact ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩⟩
  let U_z : Set (Fin n → ℝ) :=
    Classical.choose (isOpen_prod_iff.mp hW_open (E.f x₀ u₀) (E.g x₀ u₀) hzv₀_W)
  have hUz_ex :=
    Classical.choose_spec (isOpen_prod_iff.mp hW_open (E.f x₀ u₀) (E.g x₀ u₀) hzv₀_W)
  let U_v : Set (Fin m → ℝ) := Classical.choose hUz_ex
  obtain ⟨hUz_open, hUv_open, hz₀_Uz, hv₀_Uv, hUzUv_W⟩ := Classical.choose_spec hUz_ex
  let stateNbhd_hat : Set (Fin n → ℝ) := U_z ∩ F.stateNbhd
  let inputNbhd_hat : Set (Fin m → ℝ) := U_v ∩ F.extNbhd
  let extNbhd_hat : Set (Fin m → ℝ) := F.inputNbhd
  have hstateNbhd_hat_open : IsOpen stateNbhd_hat := hUz_open.inter F.isOpen_stateNbhd
  have hinputNbhd_hat_open : IsOpen inputNbhd_hat := hUv_open.inter F.isOpen_extNbhd
  have hz₀_hat_mem : E.f x₀ u₀ ∈ stateNbhd_hat :=
    ⟨hz₀_Uz, heq_f.symm ▸ F.x₀_mem_stateNbhd⟩
  have hnbhd_sub_W : stateNbhd_hat ×ˢ inputNbhd_hat ⊆ W :=
    fun _ hp ↦ hUzUv_W ⟨hp.1.1, hp.2.1⟩
  have hnbhd_sub_cod : stateNbhd_hat ×ˢ inputNbhd_hat ⊆ E.codomain :=
    fun _ hp ↦ (hnbhd_sub_W hp).1
  let fxNbhd_hat : Set (ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) :=
    (reflectRX R₁ R₂) ⁻¹' (F.fxNbhd ∩ F.Fx ⁻¹' stateNbhd_hat)
  have hfxNbhd_hat_open : IsOpen fxNbhd_hat :=
    (F.contDiffOn_Fx.continuousOn.isOpen_inter_preimage F.isOpen_fxNbhd
      hstateNbhd_hat_open).preimage (reflectRX R₁ R₂).continuous
  let π_hat : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) →L[ℝ]
      ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
  let π_orig : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) →L[ℝ]
      ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
  let U_flat1 : Set (ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) :=
    (reflectRU R₁ R₂) ⁻¹' F.flatNbhd
  have hU_flat1_open : IsOpen U_flat1 :=
    F.isOpen_flatNbhd.preimage (reflectRU R₁ R₂).continuous
  let g_pair : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) →
      (Fin n → ℝ) × (Fin m → ℝ) :=
    fun w ↦ (F.Fx (π_orig (reflectRU R₁ R₂ w)), F.Fu (reflectRU R₁ R₂ w))
  have hg_pair_cont : ContinuousOn g_pair U_flat1 :=
    (F.contDiffOn_Fx.continuousOn.comp
        (π_orig.continuous.comp (reflectRU R₁ R₂).continuous).continuousOn
        (fun w hw ↦ (F.flatNbhd_compat _ hw).1)).prodMk
      (F.contDiffOn_Fu.continuousOn.comp (reflectRU R₁ R₂).continuous.continuousOn
        (fun w hw ↦ hw))
  have hg_pair_dom : ∀ w ∈ U_flat1, g_pair w ∈ E.domain := fun w hw ↦
    F.nbhd_subset_domain
      ⟨F.Fx_mem_stateNbhd _ (F.flatNbhd_compat _ hw).1, (F.flatNbhd_compat _ hw).2⟩
  have hFu_cont : ContinuousOn F.associatedFu U_flat1 :=
    E.contDiffOn_g.continuousOn.comp hg_pair_cont hg_pair_dom
  let flatNbhd_hat : Set (ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) :=
    (U_flat1 ∩ F.associatedFu ⁻¹' inputNbhd_hat) ∩ π_hat ⁻¹' fxNbhd_hat
  have hflatNbhd_hat_open : IsOpen flatNbhd_hat :=
    (hFu_cont.isOpen_inter_preimage hU_flat1_open hinputNbhd_hat_open).inter
      (hfxNbhd_hat_open.preimage π_hat.continuous)
  have hmirror_win : ∀ (a b : ℤ) (z : ℤ → Fin n → ℝ) (v η : ℤ → Fin m → ℝ),
      IsExtendedTrajectoryOn E.associated a b z v η →
      (∀ t : ℤ, a ≤ t → t ≤ b → z t ∈ stateNbhd_hat ∧ v t ∈ inputNbhd_hat ∧ η t ∈ extNbhd_hat) →
      let x := mirrorState 0 z
      let u := mirrorSignal 0 η
      let ζ := mirrorSignal 0 v
      IsExtendedTrajectoryOn E (-b) (-a) x u ζ ∧
        (∀ s : ℤ, -b ≤ s → s ≤ -a → x s ∈ F.stateNbhd ∧ u s ∈ F.inputNbhd ∧ ζ s ∈ F.extNbhd) ∧
        (∀ t : ℤ, a ≤ t → t ≤ b →
          F.associatedPhi (trajJet η _ _ t) (z t) (v t) (trajJet v _ _ t) =
            F.φ (trajJet ζ _ _ (-t)) (x (-t)) (u (-t)) (trajJet u _ _ (-t))) := by
    intro a b z v η hz hbnd x u ζ
    refine ⟨?_, ?_, ?_⟩
    · refine (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E (-b) (-a) x u ζ).mpr ?_
      intro s hs1 hs2
      have hzs := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E.associated a b z v η).mp
        hz (-s) (by omega) (by omega)
      rw [associated_domain, associated_f, associated_g] at hzs
      obtain ⟨hcod, hstep_z, hη_z⟩ := hzs
      have hx_s : x s = E.ψx (z (-s)) (v (-s)) := by
        have hidx : 2 * 0 + 1 - s = -s + 1 := by omega
        change z (2 * 0 + 1 - s) = _; rw [hidx, hstep_z]
      have hu_s : u s = E.ψu (z (-s)) (v (-s)) := by
        have hidx : 2 * 0 - s = -s := by omega
        change η (2 * 0 - s) = _; rw [hidx, hη_z]
      have hx_s1 : x (s + 1) = z (-s) := by
        change z (2 * 0 + 1 - (s + 1)) = z (-s); congr 1; omega
      have hζ_s : ζ s = v (-s) := by
        change v (2 * 0 - s) = v (-s); congr 1; omega
      rw [hx_s, hu_s, hx_s1, hζ_s]
      exact ⟨E.inv_maps_into _ _ hcod, (E.right_inv _ _ hcod).1.symm,
        (E.right_inv _ _ hcod).2.symm⟩
    · intro s hs1 hs2
      have hzs := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E.associated a b z v η).mp
        hz (-s) (by omega) (by omega)
      rw [associated_f] at hzs
      have hb := hbnd (-s) (by omega) (by omega)
      have hW_mem := (hnbhd_sub_W (Set.mk_mem_prod hb.1 hb.2.1)).2
      have hx_s : x s = E.ψx (z (-s)) (v (-s)) := by
        have hidx : 2 * 0 + 1 - s = -s + 1 := by omega
        change z (2 * 0 + 1 - s) = _; rw [hidx, hzs.2.1]
      have hu_s : u s = η (-s) := by change η (2 * 0 - s) = η (-s); congr 1; omega
      have hζ_s : ζ s = v (-s) := by change v (2 * 0 - s) = v (-s); congr 1; omega
      exact ⟨hx_s ▸ hW_mem.1, hu_s ▸ hb.2.2, hζ_s ▸ hb.2.1.2⟩
    · intro t ht1 ht2
      dsimp only [FlatRepresentation.associatedPhi]
      have hzt := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E.associated a b z v η).mp
        hz t ht1 ht2
      rw [associated_f, associated_g] at hzt
      have hv_refl : reflectQ1 Q₁ (trajJet v (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) t) =
          trajJet ζ (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) (-t) := by
        simpa using reflectQ1_trajJet Q₁ v ζ 0 (-t) (fun s j ↦ by simp [ζ, mirrorSignal_apply])
      have hη_refl : reflectQ2 Q₂ (trajJet η (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) t) =
          trajJet u (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) (-t) := by
        simpa using reflectQ2_trajJet Q₂ η u 0 (-t) (fun s j ↦ by simp [u, mirrorSignal_apply])
      have hψx : E.ψx (z t) (v t) = x (-t) := by
        rw [← hzt.2.1]; change z (t + 1) = z (2 * 0 + 1 - -t); congr 1; omega
      have hψu : E.ψu (z t) (v t) = u (-t) := by
        rw [← hzt.2.2]; change η t = η (2 * 0 - -t); congr 1; omega
      rw [hv_refl, hη_refl, hψx, hψu]
  have htraj_Fx : ∀ (t₀ : ℤ) (z : ℤ → Fin n → ℝ) (v η : ℤ → Fin m → ℝ),
      IsExtendedTrajectoryOn E.associated
        (t₀ - ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ))
        (t₀ + (((Finset.univ.sup R₁ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₁ : ℕ))) z v η →
      z t₀ ∈ stateNbhd_hat →
      (∀ t : ℤ,
        t₀ - ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ) ≤ t →
        t ≤ t₀ + (((Finset.univ.sup R₁ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₁ : ℕ)) →
        z t ∈ stateNbhd_hat ∧ v t ∈ inputNbhd_hat ∧ η t ∈ extNbhd_hat) →
      let y_hat := fun t ↦ F.associatedPhi (trajJet η _ _ t) (z t) (v t) (trajJet v _ _ t)
      trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t₀ ∈ fxNbhd_hat ∧
        F.associatedFx (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t₀) =
          z t₀ := by
    intro t₀ z v η hz hz₀ hbnd
    let a : ℤ := t₀ - ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ)
    let b : ℤ := t₀ + (((Finset.univ.sup R₁ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₁ : ℕ))
    obtain ⟨hx_on, hxbnd_on, hy_mirror_on⟩ := hmirror_win a b z v η hz hbnd
    let x := mirrorState 0 z; let u := mirrorSignal 0 η; let ζ := mirrorSignal 0 v
    have ha_eq : (1 - t₀) - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ) = -b := by
      dsimp only [b]; omega
    have hb_eq : (1 - t₀) + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₂ : ℕ)) =
        -a := by
      dsimp only [a]; omega
    have hx_t0 : x (1 - t₀) ∈ F.stateNbhd := by
      have hx_eq : x (1 - t₀) = z t₀ := by
        change z (2 * 0 + 1 - (1 - t₀)) = z t₀; congr 1; omega
      rw [hx_eq]; exact hz₀.2
    have hF_fx := F.traj_to_flat_Fx (1 - t₀) x u ζ (ha_eq ▸ hb_eq ▸ hx_on) hx_t0
      (fun s hs1 hs2 ↦ hxbnd_on s (ha_eq ▸ hs1) (hb_eq ▸ hs2))
    dsimp only at hF_fx
    let y_hat := fun t ↦ F.associatedPhi (trajJet η _ _ t) (z t) (v t) (trajJet v _ _ t)
    let y := fun s ↦ F.φ (trajJet ζ _ _ s) (x s) (u s) (trajJet u _ _ s)
    have hreflX : reflectRX R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t₀) =
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (1 - t₀) := by
      ext ⟨j, s, hs⟩
      simp only [reflectRX_apply, trajJet_apply]
      have hs1 : -(R₁ j : ℤ) ≤ s := hs.1; have hs2 : s ≤ (R₂ j : ℤ) - 1 := hs.2
      have hR1 : R₁ j ≤ Finset.univ.sup R₁ := Finset.le_sup (Finset.mem_univ j)
      have hR2 : R₂ j ≤ Finset.univ.sup R₂ := Finset.le_sup (Finset.mem_univ j)
      dsimp only [y_hat, y]
      rw [hy_mirror_on (t₀ + (-1 - s)) (by dsimp only [a]; omega) (by dsimp only [b]; omega)]
      exact congrArg (fun t ↦ y t j) (by omega)
    have hFx_val : F.associatedFx
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t₀) = z t₀ := by
      dsimp only [FlatRepresentation.associatedFx]
      rw [hreflX, hF_fx.2]; change z (2 * 0 + 1 - (1 - t₀)) = z t₀; congr 1; omega
    refine ⟨⟨?_, ?_⟩, hFx_val⟩
    · rw [hreflX]; exact hF_fx.1
    · change F.associatedFx _ ∈ stateNbhd_hat; rw [hFx_val]; exact hz₀
  have hstep_from_jet : ∀ (t : ℤ) (y_hat : ℤ → Fin m → ℝ),
      trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t ∈ flatNbhd_hat →
      let y := mirrorSignal 0 y_hat
      let x := fun s ↦ F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) s)
      let u := fun s ↦ F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s)
      let z := fun s ↦
        F.associatedFx (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) s)
      let v := fun s ↦
        F.associatedFu (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) s)
      (x (-t), u (-t)) ∈ E.domain ∧
        z t = E.f (x (-t)) (u (-t)) ∧ v t = E.g (x (-t)) (u (-t)) ∧ z (t + 1) = x (-t) ∧
        E.ψx (z t) (v t) = x (-t) ∧ E.ψu (z t) (v t) = u (-t) ∧ u (-t) ∈ F.inputNbhd := by
    intro t y_hat hy_t
    let y := mirrorSignal 0 y_hat
    have hy_inv : ∀ s j, y_hat s j = y (2 * 0 - s) j := by
      intro s j; dsimp only [y, mirrorSignal]; congr 1; omega
    have hreflU : reflectRU R₁ R₂ (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t) =
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t) := by
      simpa using reflectRU_trajJet R₁ R₂ y_hat y 0 (-t) hy_inv
    have hreflX_t : reflectRX R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t) =
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t + 1) := by
      have h := reflectRX_trajJet R₁ R₂ y_hat y 0 (-t) hy_inv
      have hidx : 0 - -t = t := by omega
      have hidx2 : 0 + -t + 1 = -t + 1 := by omega
      rwa [hidx, hidx2] at h
    have hreflX_t1 : reflectRX R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) (t + 1)) =
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t) := by
      have h := reflectRX_trajJet R₁ R₂ y_hat y 0 (-(t + 1)) hy_inv
      have hidx : 0 - -(t + 1) = t + 1 := by omega
      have hidx2 : 0 + -(t + 1) + 1 = -t := by omega
      rwa [hidx, hidx2] at h
    have hy_mem : trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t) ∈ F.flatNbhd := by
      rw [← hreflU]; exact hy_t.1.1
    have hstep_mem :
        (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
            (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t))) ∈ F.fxNbhd := by
      rw [shiftJetProj_trajJet, shiftJetStep_trajJet, ← hreflX_t]
      have hfx_t : π_hat (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t) ∈
          fxNbhd_hat := hy_t.2
      rw [shiftJetProj_trajJet] at hfx_t; exact hfx_t.1
    have hstep := F.flat_to_step (-t) y hy_mem hstep_mem
    dsimp only at hstep
    obtain ⟨hdom, hx_step, _, hu_mem, _⟩ := hstep
    have hz_t : F.associatedFx
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t) =
        E.f (F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t)))
          (F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t))) := by
      dsimp only [FlatRepresentation.associatedFx]; rw [hreflX_t, hx_step]
    have hv_t : F.associatedFu
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t) =
        E.g (F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t)))
          (F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t))) := by
      dsimp only [FlatRepresentation.associatedFu]; rw [hreflU, shiftJetProj_trajJet]
    have hz_t1 : F.associatedFx
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) (t + 1)) =
        F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t)) := by
      dsimp only [FlatRepresentation.associatedFx]; rw [hreflX_t1]
    have hψx : E.ψx
        (F.associatedFx (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t))
        (F.associatedFu (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t)) =
        F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (-t)) := by
      rw [hz_t, hv_t]; exact (E.left_inv _ _ hdom).1
    have hψu : E.ψu
        (F.associatedFx (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) t))
        (F.associatedFu (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t)) =
        F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t)) := by
      rw [hz_t, hv_t]; exact (E.left_inv _ _ hdom).2
    exact ⟨hdom, hz_t, hv_t, hz_t1, hψx, hψu, hu_mem⟩
  refine {
    stateNbhd := stateNbhd_hat
    inputNbhd := inputNbhd_hat
    extNbhd := extNbhd_hat
    fxNbhd := fxNbhd_hat
    flatNbhd := flatNbhd_hat
    isOpen_stateNbhd := hstateNbhd_hat_open
    isOpen_inputNbhd := hinputNbhd_hat_open
    isOpen_extNbhd := F.isOpen_inputNbhd
    isOpen_fxNbhd := hfxNbhd_hat_open
    isOpen_flatNbhd := hflatNbhd_hat_open
    x₀_mem_stateNbhd := hz₀_hat_mem
    u₀_mem_inputNbhd := ⟨hv₀_Uv, F.g_mem_extNbhd⟩
    g_mem_extNbhd := by rw [associated_g, (E.left_inv x₀ u₀ h0).2]; exact F.u₀_mem_inputNbhd
    nbhd_subset_domain := fun p hp ↦ by rw [associated_domain]; exact hnbhd_sub_cod hp
    φ := F.associatedPhi
    Fx := F.associatedFx
    Fu := F.associatedFu
    contDiffOn_φ := ?_
    contDiffOn_Fx := F.contDiffOn_Fx.comp
      ((reflectRX R₁ R₂).toContinuousLinearMap.contDiff (n := ∞)).contDiffOn (fun _ hw ↦ hw.1)
    contDiffOn_Fu := ?_
    flatNbhd_compat := fun _ hw ↦ ⟨hw.2, hw.1.2⟩
    Fx_mem_stateNbhd := fun _ hw ↦ hw.2
    eq_consistent := ?_
    traj_to_flat_Fx := htraj_Fx
    traj_to_flat := ?_
    flat_to_step := ?_
    flat_to_output := ?_
  }
  · let dom_hat :=
      (jetCylinder (A := fun j ↦ -(Q₂ j : ℤ)) (B := fun _ ↦ -1) extNbhd_hat) ×ˢ
        (stateNbhd_hat ×ˢ inputNbhd_hat) ×ˢ
        (jetCylinder (A := fun _ ↦ 1) (B := fun j ↦ (Q₁ j : ℤ)) inputNbhd_hat)
    let G : (ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) ×
          ((Fin n → ℝ) × (Fin m → ℝ)) ×
          ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) →
        (ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) ×
          ((Fin n → ℝ) × (Fin m → ℝ)) ×
          ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ))) :=
      fun p ↦ (reflectQ1 Q₁ p.2.2, (E.ψx p.2.1.1 p.2.1.2, E.ψu p.2.1.1 p.2.1.2), reflectQ2 Q₂ p.1)
    have hG_contDiff : ContDiffOn ℝ ∞ G dom_hat :=
      (((reflectQ1 Q₁).toContinuousLinearMap.contDiff (n := ∞)).contDiffOn.comp
          (contDiffOn_snd.comp contDiffOn_snd (fun _ _ ↦ Set.mem_univ _))
          (fun _ _ ↦ Set.mem_univ _)).prodMk
        (((E.contDiffOn_ψx.prodMk E.contDiffOn_ψu).comp
            (contDiffOn_fst.comp contDiffOn_snd (fun _ _ ↦ Set.mem_univ _))
            (fun _ hp ↦ hnbhd_sub_cod (Set.mem_prod.mp (Set.mem_prod.mp hp).2).1)).prodMk
          (((reflectQ2 Q₂).toContinuousLinearMap.contDiff (n := ∞)).contDiffOn.comp contDiffOn_fst
            (fun _ _ ↦ Set.mem_univ _)))
    have hG_maps : ∀ p ∈ dom_hat,
        G p ∈ (jetCylinder F.extNbhd) ×ˢ (F.stateNbhd ×ˢ F.inputNbhd) ×ˢ
          (jetCylinder F.inputNbhd) := by
      intro p hp
      refine ⟨?_, (hnbhd_sub_W hp.2.1).2, ?_⟩
      · rw [reflectQ1_mem_jetCylinder_iff]
        exact jetCylinder_mono Set.inter_subset_right hp.2.2
      · rw [reflectQ2_mem_jetCylinder_iff]; exact hp.1
    exact F.contDiffOn_φ.comp hG_contDiff hG_maps
  · have hg_pair_diff : ContDiffOn ℝ ∞ g_pair flatNbhd_hat :=
      (F.contDiffOn_Fx.comp
          ((π_orig.contDiff (n := ∞)).contDiffOn.comp
            ((reflectRU R₁ R₂).toContinuousLinearMap.contDiff (n := ∞)).contDiffOn
            (fun _ _ ↦ Set.mem_univ _))
          (fun (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)))
            (hw : w ∈ flatNbhd_hat) ↦ (F.flatNbhd_compat _ hw.1.1).1)).prodMk
        (F.contDiffOn_Fu.comp
          ((reflectRU R₁ R₂).toContinuousLinearMap.contDiff (n := ∞)).contDiffOn
          (fun (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)))
            (hw : w ∈ flatNbhd_hat) ↦ hw.1.1))
    exact E.contDiffOn_g.comp hg_pair_diff
      (fun (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)))
        (hw : w ∈ flatNbhd_hat) ↦ hg_pair_dom _ hw.1.1)
  · obtain ⟨hmem0, hFx0, hFu0⟩ := F.eq_consistent
    let y₀ := F.φ (trajJet (fun _ ↦ E.g x₀ u₀) _ _ 0) x₀ u₀ (trajJet (fun _ ↦ u₀) _ _ 0)
    have hy0_eq : F.associatedPhi
        (trajJet (fun _ ↦ E.associated.g (E.f x₀ u₀) (E.g x₀ u₀)) _ _ 0)
        (E.f x₀ u₀) (E.g x₀ u₀) (trajJet (fun _ ↦ E.g x₀ u₀) _ _ 0) = y₀ := by
      rw [associated_g]; dsimp only [FlatRepresentation.associatedPhi]
      rw [(E.left_inv x₀ u₀ h0).1, (E.left_inv x₀ u₀ h0).2, reflectQ1_const, reflectQ2_const]
    dsimp only; rw [hy0_eq]
    let y0_hat_jet := trajJet (fun _ ↦ y₀) (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) 0
    have hreflU0 : reflectRU R₁ R₂ y0_hat_jet =
        trajJet (fun _ ↦ y₀) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 :=
      reflectRU_const R₁ R₂ y₀
    have hproj0 : π_hat y0_hat_jet =
        trajJet (fun _ ↦ y₀) (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) 0 :=
      shiftJetProj_trajJet _ _ _ 0
    have hreflX0 : reflectRX R₁ R₂ (π_hat y0_hat_jet) =
        trajJet (fun _ ↦ y₀) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 := by
      rw [hproj0]; exact reflectRX_const R₁ R₂ y₀
    have hproj_orig0 :
        shiftJetProj (A := fun j ↦ -(R₁ j : ℤ)) (B := fun j ↦ (R₂ j : ℤ))
          (A' := fun j ↦ -(R₁ j : ℤ)) (B' := fun j ↦ (R₂ j : ℤ) - 1)
          (fun _ ↦ le_rfl) (fun j ↦ by omega)
          (trajJet (fun _ ↦ y₀) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0) =
        trajJet (fun _ ↦ y₀) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 :=
      shiftJetProj_trajJet _ _ _ 0
    have hFx_val : F.associatedFx (π_hat y0_hat_jet) = E.f x₀ u₀ := by
      dsimp only [FlatRepresentation.associatedFx]; rw [hreflX0, ← hproj_orig0, hFx0, heq_f]
    have hFu_val : F.associatedFu y0_hat_jet = E.g x₀ u₀ := by
      dsimp only [FlatRepresentation.associatedFu]; rw [hreflU0, hFx0, hFu0]
    have hmem_U1 : y0_hat_jet ∈ U_flat1 := by
      change reflectRU R₁ R₂ y0_hat_jet ∈ F.flatNbhd; rw [hreflU0]; exact hmem0
    have hmem_fx : π_hat y0_hat_jet ∈ fxNbhd_hat := by
      refine ⟨?_, ?_⟩
      · rw [hreflX0, ← hproj_orig0]; exact (F.flatNbhd_compat _ hmem0).1
      · change F.associatedFx (π_hat y0_hat_jet) ∈ stateNbhd_hat
        rw [hFx_val]; exact hz₀_hat_mem
    refine ⟨⟨⟨hmem_U1, ?_⟩, hmem_fx⟩, hFx_val, hFu_val⟩
    change F.associatedFu y0_hat_jet ∈ inputNbhd_hat; rw [hFu_val]; exact ⟨hv₀_Uv, F.g_mem_extNbhd⟩
  · intro t₀ z v η hz hbnd
    let a : ℤ := t₀ - ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ)
    let b : ℤ := t₀ + ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ)
    obtain ⟨hx_on, hxbnd_on, hy_mirror_on⟩ := hmirror_win a b z v η hz hbnd
    let x := mirrorState 0 z; let u := mirrorSignal 0 η; let ζ := mirrorSignal 0 v
    have ha_eq : -t₀ - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ) = -b := by
      dsimp only [b]; omega
    have hb_eq : -t₀ + ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ) = -a := by
      dsimp only [a]; omega
    have hF_traj := F.traj_to_flat (-t₀) x u ζ (ha_eq ▸ hb_eq ▸ hx_on)
      (fun s hs1 hs2 ↦ hxbnd_on s (ha_eq ▸ hs1) (hb_eq ▸ hs2))
    dsimp only at hF_traj
    let y_hat := fun t ↦ F.associatedPhi (trajJet η _ _ t) (z t) (v t) (trajJet v _ _ t)
    let y := fun s ↦ F.φ (trajJet ζ _ _ s) (x s) (u s) (trajJet u _ _ s)
    have hreflU : reflectRU R₁ R₂
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t₀) =
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-t₀) := by
      ext ⟨j, s, hs⟩
      simp only [reflectRU_apply, trajJet_apply]
      have hs1 : -(R₁ j : ℤ) ≤ s := hs.1; have hs2 : s ≤ (R₂ j : ℤ) := hs.2
      have hR1 : R₁ j ≤ Finset.univ.sup R₁ := Finset.le_sup (Finset.mem_univ j)
      have hR2 : R₂ j ≤ Finset.univ.sup R₂ := Finset.le_sup (Finset.mem_univ j)
      dsimp only [y_hat, y]
      rw [hy_mirror_on (t₀ + -s) (by dsimp only [a]; omega) (by dsimp only [b]; omega)]
      exact congrArg (fun t ↦ y t j) (by omega)
    have hFu_t : F.associatedFu
        (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t₀) = v t₀ := by
      dsimp only [FlatRepresentation.associatedFu]
      have hζ_neg : ζ (-t₀) = E.g (x (-t₀)) (u (-t₀)) :=
        ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E (-b) (-a) x u ζ).mp hx_on
          (-t₀) (by dsimp only [b]; omega) (by dsimp only [a]; omega)).2.2
      rw [hreflU, shiftJetProj_trajJet, hF_traj.2.1, hF_traj.2.2, ← hζ_neg]
      change v (2 * 0 - -t₀) = v t₀; congr 1; omega
    have hmem_U1 : trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t₀ ∈ U_flat1 := by
      change reflectRU R₁ R₂ _ ∈ F.flatNbhd; rw [hreflU]; exact hF_traj.1
    have hz_red : IsExtendedTrajectoryOn E.associated
        (t₀ - ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ))
        (t₀ + (((Finset.univ.sup R₁ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₁ : ℕ))) z v η := by
      refine (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E.associated _ _ z v η).mpr ?_
      intro t ht1 ht2
      exact (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff E.associated _ _ z v η).mp
        hz t ht1 (by omega)
    have ht₀_mem := hbnd t₀ (by omega) (by omega)
    obtain ⟨hmem_fx_proj, hFx_t⟩ :=
      htraj_Fx t₀ z v η hz_red ht₀_mem.1 (fun t ht1 ht2 ↦ hbnd t ht1 (by omega))
    have hmem_fx :
        π_hat (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t₀) ∈ fxNbhd_hat := by
      rw [shiftJetProj_trajJet]; exact hmem_fx_proj
    refine ⟨⟨⟨hmem_U1, ?_⟩, hmem_fx⟩, hFx_t, hFu_t⟩
    change F.associatedFu _ ∈ inputNbhd_hat; rw [hFu_t]; exact ht₀_mem.2.1
  · intro t₀ y_hat; dsimp only; intro hy_hat _
    obtain ⟨hdom, hz_eq, hv_eq, hz1_eq, hψx_eq, hψu_eq, hu_mem⟩ :=
      hstep_from_jet t₀ y_hat hy_hat
    dsimp only at hdom hz_eq hv_eq hz1_eq hψx_eq hψu_eq hu_mem
    refine ⟨?_, ?_, ?_, hy_hat.1.2, ?_⟩
    · rw [associated_domain, hz_eq, hv_eq]; exact E.maps_into _ _ hdom
    · rw [associated_f, hz1_eq, hψx_eq]
    · have hfx_t : π_hat (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) t₀) ∈
          fxNbhd_hat := hy_hat.2
      rw [shiftJetProj_trajJet] at hfx_t; exact hfx_t.2
    · rw [associated_g, hψu_eq]; exact hu_mem
  · intro t₀ y_hat hy_hat
    let y := mirrorSignal 0 y_hat
    have hy_inv : ∀ s j, y_hat s j = y (2 * 0 - s) j := by
      intro s j; dsimp only [y, mirrorSignal]; congr 1; omega
    have hy_orig : ∀ s' : ℤ,
        -t₀ - ((Finset.univ.sup Q₁ : ℕ) : ℤ) ≤ s' →
        s' ≤ -t₀ + ((Finset.univ.sup Q₂ : ℕ) : ℤ) →
        trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s' ∈ F.flatNbhd := by
      intro s' hs1 hs2
      have hrefl : reflectRU R₁ R₂
          (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) (-s')) =
          trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s' := by
        simpa using reflectRU_trajJet R₁ R₂ y_hat y 0 s' hy_inv
      rw [← hrefl]; exact (hy_hat (-s') (by omega) (by omega)).1.1
    have hout_orig := F.flat_to_output (-t₀) y hy_orig
    dsimp only at hout_orig
    let x := fun s ↦ F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) s)
    let u := fun s ↦ F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s)
    let ζ := fun s ↦ E.g (x s) (u s)
    let z := fun s ↦
      F.associatedFx (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1) s)
    let v := fun s ↦
      F.associatedFu (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) s)
    let η := fun s ↦ E.associated.g (z s) (v s)
    have hv_eq_ζ : ∀ s j, v s j = ζ (2 * 0 - s) j := by
      intro s j
      dsimp only [v, FlatRepresentation.associatedFu, ζ, x, u]
      have hreflU : reflectRU R₁ R₂
          (trajJet y_hat (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ)) s) =
          trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (-s) := by
        simpa using reflectRU_trajJet R₁ R₂ y_hat y 0 (-s) hy_inv
      rw [hreflU, shiftJetProj_trajJet]
      have hidx : 2 * 0 - s = -s := by omega
      rw [hidx]
    have hv_refl : reflectQ1 Q₁ (trajJet v (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) t₀) =
        trajJet ζ (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) (-t₀) := by
      simpa using reflectQ1_trajJet Q₁ v ζ 0 (-t₀) hv_eq_ζ
    have hη_refl : reflectQ2 Q₂ (trajJet η (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) t₀) =
        trajJet u (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) (-t₀) := by
      ext ⟨j, s, hs⟩
      simp only [reflectQ2_apply, trajJet_apply]
      have hs1 : (1 : ℤ) ≤ s := hs.1; have hs2 : s ≤ (Q₂ j : ℤ) := hs.2
      have hQ2 : Q₂ j ≤ Finset.univ.sup Q₂ := Finset.le_sup (Finset.mem_univ j)
      have hstep_ts := hstep_from_jet (t₀ + -s) y_hat
        (hy_hat (t₀ + -s) (by omega) (by omega))
      dsimp only at hstep_ts
      have hη_ts : η (t₀ + -s) = u (-t₀ + s) := by
        dsimp only [η]; rw [associated_g]
        have hidx : -(t₀ + -s) = -t₀ + s := by omega
        exact hidx ▸ hstep_ts.2.2.2.2.2.1
      rw [hη_ts]
    have hstep0 := hstep_from_jet t₀ y_hat (hy_hat t₀ (by omega) (by omega))
    dsimp only at hstep0; dsimp only [FlatRepresentation.associatedPhi]
    rw [hv_refl, hη_refl, hstep0.2.2.2.2.1, hstep0.2.2.2.2.2.1, hout_orig]
    change y (-t₀) = y_hat t₀; dsimp only [y, mirrorSignal]; congr 1; omega

/-- Definitional equality for `(F.associated).φ`. -/
theorem FlatRepresentation.associated_φ_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associated.φ = F.associatedPhi := by
  rfl

/-- Pointwise evaluation of `(F.associated).φ`. -/
@[simp]
theorem FlatRepresentation.associated_φ_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (η_jet : ShiftJet m (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1)) (z : Fin n → ℝ)
    (v : Fin m → ℝ) (v_jet : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ))) :
    F.associated.φ η_jet z v v_jet =
      F.φ (reflectQ1 Q₁ v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 Q₂ η_jet) := by
  rfl

/-- Definitional equality for `(F.associated).Fx`. -/
theorem FlatRepresentation.associated_Fx_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associated.Fx = F.associatedFx := by
  rfl

/-- Pointwise evaluation of `(F.associated).Fx`. -/
@[simp]
theorem FlatRepresentation.associated_Fx_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w_x : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ) - 1)) :
    F.associated.Fx w_x = F.Fx (reflectRX R₁ R₂ w_x) := by
  rfl

/-- Definitional equality for `(F.associated).Fu`. -/
theorem FlatRepresentation.associated_Fu_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associated.Fu = F.associatedFu := by
  rfl

/-- Pointwise evaluation of `(F.associated).Fu`. -/
@[simp]
theorem FlatRepresentation.associated_Fu_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₂ j : ℤ)) (fun j ↦ (R₁ j : ℤ))) :
    F.associated.Fu w =
      E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU R₁ R₂ w)))
        (F.Fu (reflectRU R₁ R₂ w)) := by
  rfl

/-- The mirrored extension neighborhood `F.associated.extNbhd` equals `F.inputNbhd`. -/
@[simp]
theorem FlatRepresentation.associated_extNbhd {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.associated.extNbhd = F.inputNbhd := by
  rfl

/-- Along any extended trajectory `(x, u, ζ)` of `E` and its time-mirrored trajectory
`(z, v, η) = (mirrorState k x, mirrorSignal k ζ, mirrorSignal k u)` of `E.associated`, the
mirrored flat output `ŷ` and original flat output `y` satisfy `ŷ(k + l) = y(k - l)`. -/
theorem FlatRepresentation.associated_flat_output_mirror {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) (k : ℤ)
    {x : ℤ → Fin n → ℝ} {u ζ : ℤ → Fin m → ℝ}
    (hx : IsExtendedTrajectory E x u ζ) (l : ℤ) :
    F.associated.φ
        (trajJet (mirrorSignal k u) (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) (k + l))
        (mirrorState k x (k + l)) (mirrorSignal k ζ (k + l))
        (trajJet (mirrorSignal k ζ) (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) (k + l)) =
      F.φ
        (trajJet ζ (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) (k - l))
        (x (k - l)) (u (k - l))
        (trajJet u (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) (k - l)) := by
  rw [FlatRepresentation.associated_φ_apply, isExtendedTrajectory_iff] at *
  have hv_refl :
      reflectQ1 Q₁ (trajJet (mirrorSignal k ζ) (fun _ ↦ 1) (fun j ↦ (Q₁ j : ℤ)) (k + l)) =
        trajJet ζ (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) (k - l) := by
    have h := reflectQ1_trajJet Q₁ (mirrorSignal k ζ) ζ k (-l) (fun t j ↦ rfl)
    have hidx1 : k - -l = k + l := by omega
    have hidx2 : k + -l = k - l := by omega
    rwa [hidx1, hidx2] at h
  have hη_refl :
      reflectQ2 Q₂ (trajJet (mirrorSignal k u) (fun j ↦ -(Q₂ j : ℤ)) (fun _ ↦ -1) (k + l)) =
        trajJet u (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) (k - l) := by
    have h := reflectQ2_trajJet Q₂ (mirrorSignal k u) u k (-l) (fun t j ↦ rfl)
    have hidx1 : k - -l = k + l := by omega
    have hidx2 : k + -l = k - l := by omega
    rwa [hidx1, hidx2] at h
  have hdom := (hx (k - l)).1
  have hf := (hx (k - l)).2.1
  have hg := (hx (k - l)).2.2
  have hidx_x : 2 * k + 1 - (k + l) = k - l + 1 := by omega
  have hidx_s : 2 * k - (k + l) = k - l := by omega
  have hψx : E.ψx (mirrorState k x (k + l)) (mirrorSignal k ζ (k + l)) = x (k - l) := by
    simp only [mirrorState_apply, mirrorSignal_apply, hidx_x, hidx_s, hf, hg]
    exact (E.left_inv (x (k - l)) (u (k - l)) hdom).1
  have hψu : E.ψu (mirrorState k x (k + l)) (mirrorSignal k ζ (k + l)) = u (k - l) := by
    simp only [mirrorState_apply, mirrorSignal_apply, hidx_x, hidx_s, hf, hg]
    exact (E.left_inv (x (k - l)) (u (k - l)) hdom).2
  rw [hv_refl, hη_refl, hψx, hψu]

/-- Applying the mirrored flat-output construction twice recovers the original flat-output
map on `E.domain`. -/
theorem FlatRepresentation.associated_associated_φ_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (ζ_jet : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1))
    {x : Fin n → ℝ} {u : Fin m → ℝ} (hxu : (x, u) ∈ E.domain)
    (u_jet : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ))) :
    F.associated.associated.φ ζ_jet x u u_jet = F.φ ζ_jet x u u_jet := by
  rw [FlatRepresentation.associated_φ_apply, FlatRepresentation.associated_φ_apply]
  simp only [associated_ψx, associated_ψu, (E.left_inv x u hxu).1, (E.left_inv x u hxu).2,
    reflectQ1_reflectQ2, reflectQ2_reflectQ1]

private noncomputable def FlatRepresentation.associatedBack {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (h0 : (x₀, u₀) ∈ E.domain)
    (F_hat : FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) Q₁ Q₂ R₁ R₂) :
    FlatRepresentation E x₀ u₀ Q₂ Q₁ R₂ R₁ :=
  have hx₀ : E.associated.f (E.f x₀ u₀) (E.g x₀ u₀) = x₀ := by
    rw [associated_f]
    exact (E.left_inv x₀ u₀ h0).1
  have hu₀ : E.associated.g (E.f x₀ u₀) (E.g x₀ u₀) = u₀ := by
    rw [associated_g]
    exact (E.left_inv x₀ u₀ h0).2
  F_hat.associated.congrSystem (associated_associated_eq E) hx₀ hu₀

private theorem FlatRepresentation.associatedBack_φ {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (h0 : (x₀, u₀) ∈ E.domain)
    (F_hat : FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) Q₁ Q₂ R₁ R₂) :
    (F_hat.associatedBack h0).φ = F_hat.associated.φ :=
  FlatRepresentation.congrSystem_φ _ _ _ _

/-- The time-mirrored associated system `E.associated` is flat around `(E.f x₀ u₀, E.g x₀ u₀)` if
and only if `E` is flat around `(x₀, u₀)`. -/
theorem isFlatAt_associated_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ E.domain) :
    IsFlatAt E.associated (E.f x₀ u₀) (E.g x₀ u₀) ↔ IsFlatAt E x₀ u₀ := by
  rw [isFlatAt_iff, isFlatAt_iff]
  exact ⟨fun ⟨Q₂, Q₁, R₂, R₁, ⟨F_hat⟩⟩ ↦ ⟨Q₁, Q₂, R₁, R₂, ⟨F_hat.associatedBack h0⟩⟩,
    fun ⟨Q₁, Q₂, R₁, R₂, ⟨F⟩⟩ ↦ ⟨Q₂, Q₁, R₂, R₁, ⟨F.associated⟩⟩⟩

end MirroredFlatness

/-! ### 4. Forward- and Backward-Flatness Duality -/

section ForwardBackwardDuality

/-- The time-mirrored associated system `E.associated` is backward-flat around
`(E.f x₀ u₀, E.g x₀ u₀)` if and only if `E` is forward-flat around `(x₀, u₀)`. -/
theorem isBackwardFlatAt_associated_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ E.domain) :
    IsBackwardFlatAt E.associated (E.f x₀ u₀) (E.g x₀ u₀) ↔ IsForwardFlatAt E x₀ u₀ := by
  rw [isBackwardFlatAt_iff, isForwardFlatAt_iff]
  exact ⟨fun ⟨Q₂, R₂, ⟨F_hat⟩⟩ ↦ ⟨Q₂, R₂, ⟨F_hat.associatedBack h0⟩⟩,
    fun ⟨Q₂, R₂, ⟨F⟩⟩ ↦ ⟨Q₂, R₂, ⟨F.associated⟩⟩⟩

/-- The time-mirrored associated system `E.associated` is forward-flat around
`(E.f x₀ u₀, E.g x₀ u₀)` if and only if `E` is backward-flat around `(x₀, u₀)`. -/
theorem isForwardFlatAt_associated_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ E.domain) :
    IsForwardFlatAt E.associated (E.f x₀ u₀) (E.g x₀ u₀) ↔ IsBackwardFlatAt E x₀ u₀ := by
  rw [isForwardFlatAt_iff, isBackwardFlatAt_iff]
  exact ⟨fun ⟨Q₁, R₁, ⟨F_hat⟩⟩ ↦ ⟨Q₁, R₁, ⟨F_hat.associatedBack h0⟩⟩,
    fun ⟨Q₁, R₁, ⟨F⟩⟩ ↦ ⟨Q₁, R₁, ⟨F.associated⟩⟩⟩

/-- **Corollary 1(i)**: if `E` is forward-flat around
`(x₀, u₀)` with flat output `φ` depending only on `(x, u, u_{[1, Q₂]})`, then `E.associated` is
backward-flat around `(E.f x₀ u₀, E.g x₀ u₀)` with explicit mirrored representation
`F.associated` whose flat output satisfies `\hat{y} = \varphi(\psi_x(z, v), \psi_u(z, v),`
`\eta_{[-1, -Q₂]}) = \hat{\varphi}(\eta_{[-Q₂, -1]}, z, v)`. -/
theorem isBackwardFlatAt_associated_of_isForwardFlatAt_witness {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :
    Nonempty (FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) Q₂ 0 R₂ 0) ∧
      ∀ η_jet z v v_jet,
        F.associated.φ η_jet z v v_jet =
          F.φ (reflectQ1 0 v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 Q₂ η_jet) :=
  ⟨⟨F.associated⟩, fun η_jet z v v_jet ↦ F.associated_φ_apply η_jet z v v_jet⟩

/-- **Corollary 1(ii)**: if `E` is backward-flat around
`(x₀, u₀)` with flat output `φ` depending only on `(\zeta_{[-Q₁, -1]}, x, u)`, then `E.associated`
is forward-flat around `(E.f x₀ u₀, E.g x₀ u₀)` with explicit mirrored representation
`F.associated` whose flat output satisfies
`\hat{y} = \varphi(v_{[Q₁, 1]}, \psi_x(z, v), \psi_u(z, v)) = \hat{\varphi}(z, v, v_{[1, Q₁]})`. -/
theorem isForwardFlatAt_associated_of_isBackwardFlatAt_witness {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ R₁ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) :
    Nonempty (FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) 0 Q₁ 0 R₁) ∧
      ∀ η_jet z v v_jet,
        F.associated.φ η_jet z v v_jet =
          F.φ (reflectQ1 Q₁ v_jet) (E.ψx z v) (E.ψu z v) (reflectQ2 0 η_jet) :=
  ⟨⟨F.associated⟩, fun η_jet z v v_jet ↦ F.associated_φ_apply η_jet z v v_jet⟩

end ForwardBackwardDuality

/-! ### 5. Algorithmic Backward-Flatness Test and `(x, u)`-Flat Output Lifting -/

section BackwardFlatnessAlgorithm

/-- If the associated system `E.associated` is not forward-flat around `(E.f x₀ u₀, E.g x₀ u₀)`,
then `E` is not backward-flat around `(x₀, u₀)`. -/
theorem not_isBackwardFlatAt_of_not_isForwardFlatAt_associated {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ E.domain)
    (hnot : ¬ IsForwardFlatAt E.associated (E.f x₀ u₀) (E.g x₀ u₀)) :
    ¬ IsBackwardFlatAt E x₀ u₀ :=
  fun hbwd ↦ hnot ((isForwardFlatAt_associated_iff E x₀ u₀ h0).mpr hbwd)

/-- If the associated system `E.associated` is forward-flat around `(E.f x₀ u₀, E.g x₀ u₀)`,
then `E` is backward-flat around `(x₀, u₀)`. -/
theorem isBackwardFlatAt_of_isForwardFlatAt_associated {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ E.domain)
    (hfwd : IsForwardFlatAt E.associated (E.f x₀ u₀) (E.g x₀ u₀)) :
    IsBackwardFlatAt E x₀ u₀ :=
  (isForwardFlatAt_associated_iff E x₀ u₀ h0).mp hfwd

/-- If the associated system `E.associated` admits a forward-flat representation `F_hat` around
`(E.f x₀ u₀, E.g x₀ u₀)` whose flat-output map depends only on the associated state `z`
(`F_hat.φ _ z _ _ = φ_state z`), then `E` admits a backward-flat representation `F` around
`(x₀, u₀)` whose flat-output map depends only on `(x, u)` and satisfies
`F.φ _ x u _ = φ_state (E.f x u)`. -/
theorem exists_xu_backwardFlatRepresentation_of_state_forwardFlat {n m : ℕ}
    (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (h0 : (x₀, u₀) ∈ E.domain) {Q₂ R₂ : Fin m → ℕ}
    (F_hat : FlatRepresentation E.associated (E.f x₀ u₀) (E.g x₀ u₀) 0 Q₂ 0 R₂)
    (φ_state : (Fin n → ℝ) → (Fin m → ℝ))
    (hφ_state : ∀ η_jet z v v_jet, F_hat.φ η_jet z v v_jet = φ_state z) :
    ∃ F : FlatRepresentation E x₀ u₀ Q₂ 0 R₂ 0,
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_state (E.f x u) := by
  refine ⟨F_hat.associatedBack h0, ?_⟩
  intro ζ_jet x u u_jet
  rw [FlatRepresentation.associatedBack_φ, FlatRepresentation.associated_φ_apply, hφ_state,
    associated_ψx]

/-- **Algorithm 2, Steps 1–2**: under constant-rank regularity of the Algorithm 1 distribution
sequence `seq` and of `ker(d(E.associated.f)_p) ⊓ E_k(p)` (`k < kbar`) applied to the associated
system `E.associated` around `(E.f x₀ u₀, E.g x₀ u₀)` and stabilizing at `kbar ≥ 1`, `E` is
backward-flat around an equilibrium `(x₀, u₀)` if and only if `seq.dimE (kbar - 1) = n + m`. -/
theorem isBackwardFlatAt_iff_associated_dimE_eq
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.associated.domain) (h0_U : (E.f x₀ u₀, E.g x₀ u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.associated.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.associated.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.associated.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d) :
    IsBackwardFlatAt E x₀ u₀ ↔ seq.dimE (kbar - 1) = n + m := by
  have h0 : (x₀, u₀) ∈ E.domain := ((isEquilibrium_iff E.toDiscretePlant x₀ u₀).mp heq).1
  have heq_assoc : IsEquilibrium E.associated.toDiscretePlant (E.f x₀ u₀) (E.g x₀ u₀) :=
    (isEquilibrium_associated_iff E h0).mpr heq
  rw [← isForwardFlatAt_associated_iff E x₀ u₀ h0]
  exact thm_forward_flatness_criterion E.associated (E.f x₀ u₀) (E.g x₀ u₀)
    heq_assoc hU_sub h0_U hVf seq hseq hkbar hstop hker

/-- **Algorithm 2, Step 3 & Remark 3**: under constant-rank regularity of Algorithm 1 and of
`ker(d(E.associated.f)_p) ⊓ E_k(p)` (`k < kbar`) applied to `E.associated` around
`(E.f x₀ u₀, E.g x₀ u₀)` terminating with `seq.dimE (kbar - 1) = n + m`, `E` constructively
admits a backward-flat representation with an `(x, u)`-dependent flat output `y = φ_xu x u`
(`Q₁ = 0, Q₂ = 0, R₂ = 0`). -/
theorem exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence
    {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.associated.domain) (h0_U : (E.f x₀ u₀, E.g x₀ u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.associated.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.associated.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.associated.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d)
    (hflat : seq.dimE (kbar - 1) = n + m) :
    ∃ (R₁ : Fin m → ℕ) (F : FlatRepresentation E x₀ u₀ 0 0 R₁ 0)
      (φ_xu : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)),
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_xu x u := by
  have h0 : (x₀, u₀) ∈ E.domain := ((isEquilibrium_iff E.toDiscretePlant x₀ u₀).mp heq).1
  have heq_assoc : IsEquilibrium E.associated.toDiscretePlant (E.f x₀ u₀) (E.g x₀ u₀) :=
    (isEquilibrium_associated_iff E h0).mpr heq
  obtain ⟨R₂, F_hat, φ_state, hφ_state⟩ :=
    exists_state_forwardFlat_output E.associated (E.f x₀ u₀) (E.g x₀ u₀)
      heq_assoc hU_sub h0_U hVf seq hseq hkbar hstop hker hflat
  obtain ⟨F, hF⟩ :=
    exists_xu_backwardFlatRepresentation_of_state_forwardFlat E x₀ u₀ h0
      F_hat φ_state hφ_state
  exact ⟨R₂, F, fun x u ↦ φ_state (E.f x u), hF⟩

/-- **Remark 3**: Every backward-flat system `E` around an equilibrium `(x₀, u₀)` (whose
associated system `E.associated` satisfies the Algorithm 1 constant-rank regularity conditions,
including constant rank of `ker(d(E.associated.f)_p) ⊓ E_k(p)` for `k < kbar`, around
`(E.f x₀ u₀, E.g x₀ u₀)`) admits a backward-flat representation (`Q₁ = 0, Q₂ = 0, R₂ = 0`) with
an `(x, u)`-dependent flat output `y = φ_xu x u`. -/
theorem IsBackwardFlatAt.exists_xu_flatOutput
    {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (hbwd : IsBackwardFlatAt E x₀ u₀)
    {U : Set ((Fin n → ℝ) × (Fin m → ℝ))} {V : Set (Fin n → ℝ)}
    (hU_sub : U ⊆ E.associated.domain) (h0_U : (E.f x₀ u₀, E.g x₀ u₀) ∈ U)
    (hVf : ∀ z ∈ V, ∃ p ∈ U, E.associated.f p.1 p.2 = z)
    (seq : AlgorithmStep n m) (hseq : AlgorithmSequenceOn U V E.associated.f seq)
    {kbar : ℕ} (hkbar : 1 ≤ kbar) (hstop : seq.dimE kbar = seq.dimE (kbar - 1))
    (hker : ∀ k < kbar, ∃ d : ℕ, ∀ p ∈ U,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ E.associated.f.uncurry p :
          ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ⊓ seq.E k p) = d) :
    ∃ (R₁ : Fin m → ℕ) (F : FlatRepresentation E x₀ u₀ 0 0 R₁ 0)
      (φ_xu : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)),
      ∀ ζ_jet x u u_jet, F.φ ζ_jet x u u_jet = φ_xu x u := by
  obtain ⟨_, _, ⟨F⟩⟩ := (isBackwardFlatAt_iff E x₀ u₀).mp hbwd
  have heq : IsEquilibrium E.toDiscretePlant x₀ u₀ := F.isEquilibrium
  have hflat : seq.dimE (kbar - 1) = n + m :=
    (isBackwardFlatAt_iff_associated_dimE_eq E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop
      hker).mp hbwd
  exact exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence
    E x₀ u₀ heq hU_sub h0_U hVf seq hseq hkbar hstop hker hflat

end BackwardFlatnessAlgorithm

end Papers.arxiv_2602_08385
