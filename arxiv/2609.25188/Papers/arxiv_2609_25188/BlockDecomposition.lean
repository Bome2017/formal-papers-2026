module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic

/-!
# Synchronous Particle Cellular Automaton and Swap-Gate Block Decomposition

This module formalizes Section 2.1 ("Preliminaries") of Arrighi, Costes, and Maignan,
*Causal graph rewriting* (`arXiv:2609.25188v1`), building on `Dynamics.twoSidedWindow` and
`Dynamics.twoSidedCA` from `PaperLib.Dynamics.CellularAutomaton.Basic` under standard Lean
axioms.

## Main declarations and source correspondence

* Section 2.1 (space-time diagrams): `caSpaceTimeDiagram`, `caSpaceTimeDiagram_twoSidedCA_succ`.
* Example 2.1 (configurations, neighbourhoods): `ParticleState`, `twoSidedWindow_one_zero`,
  `twoSidedWindow_one_one`, `twoSidedWindow_one_two`, `twoSidedWindow_one_at_two`,
  `exampleParticleConfig`, `exampleParticleConfig_window_at_two`.
* Example 2.2: `particleOnSite`, `particleSyncCA`,
  `particleSyncCA_apply`, `particleSyncCA_shift`, `particleSyncCA_twoSidedShift`,
  `particleSyncCA_iterate_apply`, `particleSyncCAEquiv`.
* Example 2.3: `swapGate`, `particleBlockLayer1`,
  `particleBlockLayer1_boundary_pair`, `particleBlockLayer2`, `particleBlockLayer1_involutive`,
  `particleBlockLayer2_involutive`, `particleBlockLayer2_comp_layer1`,
  `particleBlockLayer1_exampleParticleConfig`, `particleSyncCA_exampleParticleConfig`,
  `caSpaceTimeDiagram_exampleParticleConfig_two`,
  `caSpaceTimeDiagram_exampleParticleConfig_three`, `particleSyncCA_collisionParticleConfig`.
-/

public section

namespace Papers.arxiv_2609_25188

/-! ### Space-time diagrams and radius-`1` neighbourhoods -/

/-- Space-time diagram `t ↦ F^[t] σ₀` of a global one-dimensional update map `F` from `σ₀`. -/
def caSpaceTimeDiagram {Sigma : Type*} (F : (ℤ → Sigma) → (ℤ → Sigma))
    (σ₀ : ℤ → Sigma) (t : ℕ) : ℤ → Sigma := F^[t] σ₀

/-- Unapplied definitional expansion of `caSpaceTimeDiagram`. -/
theorem caSpaceTimeDiagram_def {Sigma : Type*} (F : (ℤ → Sigma) → (ℤ → Sigma)) (σ₀ : ℤ → Sigma) :
    caSpaceTimeDiagram F σ₀ = fun t ↦ F^[t] σ₀ := by rfl

/-- Identification of `caSpaceTimeDiagram F σ₀ t` with the `t`-fold iterate `F^[t] σ₀`. -/
theorem caSpaceTimeDiagram_eq_iterate {Sigma : Type*} (F : (ℤ → Sigma) → (ℤ → Sigma))
    (σ₀ : ℤ → Sigma) (t : ℕ) : caSpaceTimeDiagram F σ₀ t = F^[t] σ₀ := by rfl

/-- At time `t = 0`, the space-time diagram equals the initial configuration `σ₀`. -/
@[simp, grind =] theorem caSpaceTimeDiagram_zero {Sigma : Type*}
    (F : (ℤ → Sigma) → (ℤ → Sigma)) (σ₀ : ℤ → Sigma) :
    caSpaceTimeDiagram F σ₀ 0 = σ₀ := by rfl

/-- One-step recurrence `σ^{t+1} = F σ^t` of the space-time diagram. -/
@[simp, grind =] theorem caSpaceTimeDiagram_succ {Sigma : Type*}
    (F : (ℤ → Sigma) → (ℤ → Sigma)) (σ₀ : ℤ → Sigma) (t : ℕ) :
    caSpaceTimeDiagram F σ₀ (t + 1) = F (caSpaceTimeDiagram F σ₀ t) :=
  Function.iterate_succ_apply' F t σ₀

/-- Pointwise locality of the space-time diagram of a radius-`m` two-sided cellular automaton. -/
theorem caSpaceTimeDiagram_twoSidedCA_succ {Sigma : Type*} (m : ℕ)
    (f : (Fin (2 * m + 1) → Sigma) → Sigma) (σ₀ : ℤ → Sigma) (t : ℕ) (x : ℤ) :
    caSpaceTimeDiagram (Dynamics.twoSidedCA m f) σ₀ (t + 1) x =
      f (Dynamics.twoSidedWindow m
        (caSpaceTimeDiagram (Dynamics.twoSidedCA m f) σ₀ t) x) := by simp

/-- Left-neighbour coordinate `k = 0` of a centered radius-`1` window on `ℤ`. -/
theorem twoSidedWindow_one_zero {Sigma : Type*} (σ : ℤ → Sigma) (x : ℤ) :
    Dynamics.twoSidedWindow 1 σ x 0 = σ (x - 1) := by
  simp only [Dynamics.twoSidedWindow_apply]; exact congrArg σ (by change x - 1 + 0 = x - 1; omega)

/-- Center coordinate `k = 1` of a centered radius-`1` window on `ℤ`. -/
theorem twoSidedWindow_one_one {Sigma : Type*} (σ : ℤ → Sigma) (x : ℤ) :
    Dynamics.twoSidedWindow 1 σ x 1 = σ x := by
  simp only [Dynamics.twoSidedWindow_apply]; exact congrArg σ (by change x - 1 + 1 = x; omega)

/-- Right-neighbour coordinate `k = 2` of a centered radius-`1` window on `ℤ`. -/
theorem twoSidedWindow_one_two {Sigma : Type*} (σ : ℤ → Sigma) (x : ℤ) :
    Dynamics.twoSidedWindow 1 σ x 2 = σ (x + 1) := by
  simp only [Dynamics.twoSidedWindow_apply]; exact congrArg σ (by change x - 1 + 2 = x + 1; omega)

/-- Concrete evaluation of the radius-`1` neighbourhood at position `x = 2`, recovering the
states at positions `1`, `2`, and `3`. -/
theorem twoSidedWindow_one_at_two {Sigma : Type*} (σ : ℤ → Sigma) :
    Dynamics.twoSidedWindow 1 σ 2 0 = σ 1 ∧
      Dynamics.twoSidedWindow 1 σ 2 1 = σ 2 ∧
      Dynamics.twoSidedWindow 1 σ 2 2 = σ 3 :=
  ⟨twoSidedWindow_one_zero σ 2, twoSidedWindow_one_one σ 2, twoSidedWindow_one_two σ 2⟩

/-! ### Particle-system configurations and synchronous local rule -/

/-- Two-bit internal cell state `(leftMover, rightMover)` of the 1D particle system. -/
abbrev ParticleState : Type := Bool × Bool

/-- Radius-`1` on-site update rule mapping `(σ_{x-1}, σ_x, σ_{x+1})` to
`(left(σ_{x+1}), right(σ_{x-1}))`. -/
def particleOnSite (w : Fin (2 * 1 + 1) → ParticleState) : ParticleState := ((w 2).1, (w 0).2)

/-- Unapplied definitional expansion of `particleOnSite`. -/
theorem particleOnSite_def :
    particleOnSite = fun w : Fin (2 * 1 + 1) → ParticleState ↦ ((w 2).1, (w 0).2) := by rfl

/-- Evaluation of `particleOnSite` on a radius-`1` window `w`. -/
@[simp, grind =] theorem particleOnSite_apply (w : Fin (2 * 1 + 1) → ParticleState) :
    particleOnSite w = ((w 2).1, (w 0).2) := by rfl

/-- Global synchronous evolution operator of the one-dimensional particle cellular automaton. -/
def particleSyncCA : (ℤ → ParticleState) → (ℤ → ParticleState) :=
  Dynamics.twoSidedCA 1 particleOnSite

/-- Definitional identification of `particleSyncCA` with `Dynamics.twoSidedCA 1`. -/
theorem particleSyncCA_def : particleSyncCA = Dynamics.twoSidedCA 1 particleOnSite := by rfl

/-- Pointwise evaluation of `particleSyncCA`: left-moving particles step from `x + 1` to `x`,
and right-moving particles step from `x - 1` to `x`. -/
@[simp, grind =] theorem particleSyncCA_apply (σ : ℤ → ParticleState) (x : ℤ) :
    particleSyncCA σ x = ((σ (x + 1)).1, (σ (x - 1)).2) := by
  change particleOnSite (Dynamics.twoSidedWindow 1 σ x) = _
  rw [particleOnSite_apply, twoSidedWindow_one_two, twoSidedWindow_one_zero]

/-- Shift-equivariance of `particleSyncCA` under arbitrary integer translations `y ↦ y + k`. -/
theorem particleSyncCA_shift (σ : ℤ → ParticleState) (k x : ℤ) :
    particleSyncCA (fun y ↦ σ (y + k)) x = particleSyncCA σ (x + k) := by
  simp only [particleSyncCA_apply]
  rw [show x + 1 + k = x + k + 1 by omega, show x - 1 + k = x + k - 1 by omega]

/-- Commutation of `particleSyncCA` with `Dynamics.twoSidedShift ParticleState`. -/
theorem particleSyncCA_twoSidedShift (σ : ℤ → ParticleState) :
    particleSyncCA (Dynamics.twoSidedShift ParticleState σ) =
      Dynamics.twoSidedShift ParticleState (particleSyncCA σ) :=
  Dynamics.twoSidedCA_twoSidedShift 1 particleOnSite σ

/-- Commutation of `particleSyncCA` with all integer powers of `Dynamics.twoSidedShift`. -/
theorem particleSyncCA_twoSidedShift_zpow (k : ℤ) (σ : ℤ → ParticleState) :
    particleSyncCA ((Dynamics.twoSidedShift ParticleState ^ k) σ) =
      (Dynamics.twoSidedShift ParticleState ^ k) (particleSyncCA σ) :=
  Dynamics.twoSidedCA_twoSidedShift_zpow 1 particleOnSite k σ

/-- Closed-form `t`-step ballistic trajectory of `particleSyncCA`. -/
theorem particleSyncCA_iterate_apply (t : ℕ) (σ : ℤ → ParticleState) (x : ℤ) :
    particleSyncCA^[t] σ x = ((σ (x + t)).1, (σ (x - t)).2) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', particleSyncCA_apply, ih (x + 1), ih (x - 1)]
    rw [show x + 1 + (t : ℤ) = x + ((t + 1 : ℕ) : ℤ) by omega,
      show x - 1 - (t : ℤ) = x - ((t + 1 : ℕ) : ℤ) by omega]

/-- Closed-form evaluation of the particle space-time diagram at time `t` and cell `x`. -/
theorem caSpaceTimeDiagram_particleSyncCA_apply (σ₀ : ℤ → ParticleState) (t : ℕ) (x : ℤ) :
    caSpaceTimeDiagram particleSyncCA σ₀ t x = ((σ₀ (x + t)).1, (σ₀ (x - t)).2) :=
  particleSyncCA_iterate_apply t σ₀ x

private def particleSyncCAInv : (ℤ → ParticleState) → (ℤ → ParticleState) :=
  Dynamics.twoSidedCA 1 fun w ↦ ((w 0).1, (w 2).2)

private theorem particleSyncCAInv_apply (σ : ℤ → ParticleState) (x : ℤ) :
    particleSyncCAInv σ x = ((σ (x - 1)).1, (σ (x + 1)).2) := by
  change ((Dynamics.twoSidedWindow 1 σ x 0).1, (Dynamics.twoSidedWindow 1 σ x 2).2) = _
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_two]

/-- Reversibility of the synchronous particle cellular automaton packaged as a bijection
`(ℤ → ParticleState) ≃ (ℤ → ParticleState)` whose inverse is also a radius-`1` CA. -/
def particleSyncCAEquiv : (ℤ → ParticleState) ≃ (ℤ → ParticleState) where
  toFun := particleSyncCA
  invFun := particleSyncCAInv
  left_inv σ := funext fun x ↦ by
    rw [particleSyncCAInv_apply, particleSyncCA_apply, particleSyncCA_apply]
    rw [show x - 1 + 1 = x by omega, show x + 1 - 1 = x by omega]
  right_inv σ := funext fun x ↦ by
    rw [particleSyncCA_apply, particleSyncCAInv_apply, particleSyncCAInv_apply]
    rw [show x + 1 - 1 = x by omega, show x - 1 + 1 = x by omega]

/-- Forward application of `particleSyncCAEquiv` is `particleSyncCA`. -/
@[simp, grind =] theorem particleSyncCAEquiv_apply (σ : ℤ → ParticleState) :
    particleSyncCAEquiv σ = particleSyncCA σ := by rfl

/-- Pointwise evaluation of the inverse `particleSyncCAEquiv.symm`. -/
@[simp, grind =] theorem particleSyncCAEquiv_symm_apply (σ : ℤ → ParticleState) (x : ℤ) :
    particleSyncCAEquiv.symm σ x = ((σ (x - 1)).1, (σ (x + 1)).2) :=
  particleSyncCAInv_apply σ x

/-- The inverse `particleSyncCAEquiv.symm` is itself a radius-`1` two-sided cellular automaton. -/
theorem particleSyncCAEquiv_symm_eq_twoSidedCA :
    (particleSyncCAEquiv.symm : (ℤ → ParticleState) → (ℤ → ParticleState)) =
      Dynamics.twoSidedCA 1 (fun w ↦ ((w 0).1, (w 2).2)) := by rfl

/-! ### Two-layer swap-gate block decomposition -/

/-- Binary swap gate `S(i, j) = (j, i)` exchanging the two components of a pair. -/
def swapGate {α : Type*} (p : α × α) : α × α := (p.2, p.1)

/-- Unapplied definitional expansion of `swapGate`. -/
theorem swapGate_def {α : Type*} : (swapGate (α := α)) = fun p ↦ (p.2, p.1) := by rfl

/-- Evaluation of `swapGate` on a pair `p`. -/
@[simp, grind =] theorem swapGate_apply {α : Type*} (p : α × α) :
    swapGate p = (p.2, p.1) := by rfl

/-- Every binary swap gate is an involution. -/
theorem swapGate_involutive {α : Type*} : Function.Involutive (swapGate (α := α)) :=
  fun _ ↦ Prod.ext rfl rfl

/-- First swap-gate layer of the block decomposition: across every adjacent boundary `(x, x + 1)`,
a swap gate acts on `(right(σ_x), left(σ_{x+1}))`, routing its first output wire into the right
slot of cell `x` and its second output wire into the left slot of cell `x + 1`. -/
def particleBlockLayer1 (σ : ℤ → ParticleState) (x : ℤ) : ParticleState :=
  ((swapGate ((σ (x - 1)).2, (σ x).1)).2, (swapGate ((σ x).2, (σ (x + 1)).1)).1)

/-- Unapplied definitional expansion of `particleBlockLayer1` in terms of `swapGate`. -/
theorem particleBlockLayer1_def (σ : ℤ → ParticleState) :
    particleBlockLayer1 σ = fun x ↦
      ((swapGate ((σ (x - 1)).2, (σ x).1)).2, (swapGate ((σ x).2, (σ (x + 1)).1)).1) := by rfl

/-- Simplified pointwise evaluation of `particleBlockLayer1`. -/
@[simp, grind =] theorem particleBlockLayer1_apply (σ : ℤ → ParticleState) (x : ℤ) :
    particleBlockLayer1 σ x = ((σ (x - 1)).2, (σ (x + 1)).1) := by rfl

/-- Across each cell boundary `(x, x + 1)`, `particleBlockLayer1` applies `swapGate` directly to
the cross-boundary wire pair `(right(σ_x), left(σ_{x+1}))`. -/
theorem particleBlockLayer1_boundary_pair (σ : ℤ → ParticleState) (x : ℤ) :
    ((particleBlockLayer1 σ x).2, (particleBlockLayer1 σ (x + 1)).1) =
      swapGate ((σ x).2, (σ (x + 1)).1) := by
  simp only [particleBlockLayer1_apply, swapGate_apply]; rw [show x + 1 - 1 = x by omega]

/-- Second half-cell-shifted swap-gate layer of the block decomposition, applying `swapGate`
internally to the `(left, right)` wire pair inside each cell `x`. -/
def particleBlockLayer2 (τ : ℤ → ParticleState) (x : ℤ) : ParticleState := swapGate (τ x)

/-- Unapplied definitional expansion of `particleBlockLayer2` in terms of `swapGate`. -/
theorem particleBlockLayer2_def (τ : ℤ → ParticleState) :
    particleBlockLayer2 τ = fun x ↦ swapGate (τ x) := by rfl

/-- Simplified pointwise evaluation of `particleBlockLayer2`. -/
@[simp, grind =] theorem particleBlockLayer2_apply (τ : ℤ → ParticleState) (x : ℤ) :
    particleBlockLayer2 τ x = ((τ x).2, (τ x).1) := by rfl

/-- The inter-cell swap-gate layer `particleBlockLayer1` is an involution. -/
theorem particleBlockLayer1_involutive : Function.Involutive particleBlockLayer1 :=
  fun σ ↦ funext fun x ↦ by
    simp only [particleBlockLayer1_apply]
    rw [show x - 1 + 1 = x by omega, show x + 1 - 1 = x by omega]

/-- The intra-cell swap-gate layer `particleBlockLayer2` is an involution. -/
theorem particleBlockLayer2_involutive : Function.Involutive particleBlockLayer2 :=
  fun τ ↦ funext fun x ↦ swapGate_involutive (τ x)

/-- Pointwise equivalence between the two-layer swap-gate block decomposition and
`particleSyncCA`. -/
theorem particleBlockLayer2_particleBlockLayer1_apply (σ : ℤ → ParticleState) (x : ℤ) :
    particleBlockLayer2 (particleBlockLayer1 σ) x = particleSyncCA σ x := by simp

/-- Exact functional factorization of the synchronous particle cellular automaton into two layers
of swap gates. -/
theorem particleBlockLayer2_comp_layer1 :
    particleBlockLayer2 ∘ particleBlockLayer1 = particleSyncCA :=
  funext fun σ ↦ funext fun x ↦ particleBlockLayer2_particleBlockLayer1_apply σ x

/-- Reversing the two involutive swap-gate layers yields `particleSyncCAEquiv.symm`. -/
theorem particleBlockLayer1_comp_layer2 :
    particleBlockLayer1 ∘ particleBlockLayer2 = particleSyncCAEquiv.symm :=
  funext fun σ ↦ funext fun x ↦ by simp

/-! ### Concrete running-example trajectory and collision verifications -/

/-- Initial particle configuration with a right-moving particle `(false, true)` at cell `1`,
a left-moving particle `(true, false)` at cell `4`, and empty `(false, false)` cells elsewhere. -/
def exampleParticleConfig (x : ℤ) : ParticleState :=
  if x = 1 then (false, true) else if x = 4 then (true, false) else (false, false)

/-- Unapplied definitional expansion of `exampleParticleConfig`. -/
theorem exampleParticleConfig_def :
    exampleParticleConfig = fun x : ℤ ↦
      if x = 1 then (false, true) else if x = 4 then (true, false) else (false, false) := by rfl

/-- Pointwise evaluation of `exampleParticleConfig`. -/
@[simp, grind =] theorem exampleParticleConfig_apply (x : ℤ) :
    exampleParticleConfig x =
      if x = 1 then (false, true) else if x = 4 then (true, false) else (false, false) := by rfl

/-- Radius-`1` neighbourhood of `exampleParticleConfig` centered at `x = 2`: position `1` holds
`(false, true)` while positions `2` and `3` hold `(false, false)`. -/
theorem exampleParticleConfig_window_at_two :
    Dynamics.twoSidedWindow 1 exampleParticleConfig 2 0 = (false, true) ∧
      Dynamics.twoSidedWindow 1 exampleParticleConfig 2 1 = (false, false) ∧
      Dynamics.twoSidedWindow 1 exampleParticleConfig 2 2 = (false, false) := by
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_one, twoSidedWindow_one_two]; decide

/-- Intermediate configuration after applying `particleBlockLayer1` to `exampleParticleConfig`. -/
theorem particleBlockLayer1_exampleParticleConfig (x : ℤ) :
    particleBlockLayer1 exampleParticleConfig x =
      if x = 2 then (true, false) else if x = 3 then (false, true) else (false, false) := by
  simp only [particleBlockLayer1_apply, exampleParticleConfig_apply]
  split_ifs <;> first | omega | rfl

/-- One-step evolution `σ¹ = particleSyncCA exampleParticleConfig`: cell `2` holds `(false, true)`
and cell `3` holds `(true, false)`. -/
theorem particleSyncCA_exampleParticleConfig (x : ℤ) :
    particleSyncCA exampleParticleConfig x =
      if x = 2 then (false, true) else if x = 3 then (true, false) else (false, false) := by
  rw [← particleBlockLayer2_particleBlockLayer1_apply, particleBlockLayer2_apply,
    particleBlockLayer1_exampleParticleConfig]
  split_ifs <;> rfl

/-- Two-step evolution `σ²`: the two particles cross across the boundary `(2, 3)` swap gate so
cell `2` holds `(true, false)` and cell `3` holds `(false, true)`. -/
theorem caSpaceTimeDiagram_exampleParticleConfig_two (x : ℤ) :
    caSpaceTimeDiagram particleSyncCA exampleParticleConfig 2 x =
      if x = 2 then (true, false) else if x = 3 then (false, true) else (false, false) := by
  rw [caSpaceTimeDiagram_particleSyncCA_apply]; simp only [exampleParticleConfig_apply]
  split_ifs <;> first | omega | rfl

/-- Three-step evolution `σ³`: the left-mover reaches cell `1` and the right-mover reaches `4`. -/
theorem caSpaceTimeDiagram_exampleParticleConfig_three (x : ℤ) :
    caSpaceTimeDiagram particleSyncCA exampleParticleConfig 3 x =
      if x = 1 then (true, false) else if x = 4 then (false, true) else (false, false) := by
  rw [caSpaceTimeDiagram_particleSyncCA_apply]; simp only [exampleParticleConfig_apply]
  split_ifs <;> first | omega | rfl

/-- Initial particle configuration with a right-mover at cell `2` and a left-mover at cell `4`,
separated by an even distance so both particles arrive at cell `3` simultaneously. -/
def collisionParticleConfig (x : ℤ) : ParticleState :=
  if x = 2 then (false, true) else if x = 4 then (true, false) else (false, false)

/-- Unapplied definitional expansion of `collisionParticleConfig`. -/
theorem collisionParticleConfig_def :
    collisionParticleConfig = fun x : ℤ ↦
      if x = 2 then (false, true) else if x = 4 then (true, false) else (false, false) := by rfl

/-- Pointwise evaluation of `collisionParticleConfig`. -/
@[simp, grind =] theorem collisionParticleConfig_apply (x : ℤ) :
    collisionParticleConfig x =
      if x = 2 then (false, true) else if x = 4 then (true, false) else (false, false) := by rfl

/-- Even-distance single-cell collision and ballistic pass-through at cell `3`. -/
theorem particleSyncCA_collisionParticleConfig (x : ℤ) :
    particleSyncCA collisionParticleConfig x =
        (if x = 3 then (true, true) else (false, false)) ∧
      caSpaceTimeDiagram particleSyncCA collisionParticleConfig 2 x =
        (if x = 2 then (true, false) else if x = 4 then (false, true) else (false, false)) := by
  refine ⟨?_, ?_⟩
  · simp only [particleSyncCA_apply, collisionParticleConfig_apply]
    split_ifs <;> first | omega | rfl
  · rw [caSpaceTimeDiagram_particleSyncCA_apply]; simp only [collisionParticleConfig_apply]
    split_ifs <;> first | omega | rfl

end Papers.arxiv_2609_25188
