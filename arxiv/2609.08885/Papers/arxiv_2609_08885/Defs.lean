module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Regularized

/-!
# Complete Trajectory State, Historical Slots, and Event Transitions

This module defines the frozen-coordinate affine hypercube section, unsigned row history ledgers,
signed historical class slots, column birth-mass and exponential-sum functionals, complete-event
transitions, and the inductive state invariant for `arXiv:2609.08885`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08885.affineSection`, `Papers.arxiv_2609_08885.RowMode`,
  `Papers.arxiv_2609_08885.PeelRecord`, `Papers.arxiv_2609_08885.CompletedRecord`,
  `Papers.arxiv_2609_08885.RowLedger`: frozen-coordinate affine sections $\mathcal{F}(x, V)$
  and unsigned row ledgers $(\mathcal{P}_i, \mathcal{C}_i, \mathcal{R}_i)$.
* `Papers.arxiv_2609_08885.SlotStatus`, `Papers.arxiv_2609_08885.ClassSlot`,
  `Papers.arxiv_2609_08885.CompleteState`, `Papers.arxiv_2609_08885.slotWeight`: signed class
  slots, complete walk state, and column weights $q_a^{(j)} = c_a(j)^2 / s_k$.
* `Papers.arxiv_2609_08885.CompleteState.birthMass`,
  `Papers.arxiv_2609_08885.CompleteState.weightedExpSum`,
  `Papers.arxiv_2609_08885.CompleteState.centeredExpSum`,
  `Papers.arxiv_2609_08885.CompleteState.potential`: $I^{(j,k)}$, $\Phi^{(j,k)}$, $G^{(j,k)}$,
  and aggregate potential $\Psi$.
* `Papers.arxiv_2609_08885.initState`, `Papers.arxiv_2609_08885.updatedLiveCapVal`,
  `Papers.arxiv_2609_08885.completeStep`, `Papers.arxiv_2609_08885.RowStateInv`,
  `Papers.arxiv_2609_08885.StateInvariant`: initialization at $b$, complete successor along a
  step direction $v$, and the inductive state invariant.

## Source correspondence

Anchored to `arXiv:2609.08885`:

* `sections/restrictions.tex`:
  `affineSection`, `RowMode`, `PeelRecord`, `CompletedRecord`, `RowLedger`.
* `sections/capital.tex`: `SlotStatus`, `ClassSlot`,
  `CompleteState`, `slotWeight`, `CompleteState.birthMass`, `CompleteState.weightedExpSum`,
  `CompleteState.centeredExpSum`, `updatedLiveCapVal`, `stepRow`, `stepSlot`, `completeStep`.
* `sections/schedule.tex` and `sections/trajectory.tex`:
  `CompleteState.potential`, `initState`, `RowModeInv`, `RowStateInv`, `StateInvariant`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_08885

/-! ### Affine sections and unsigned row ledgers -/

/-- Frozen-coordinate affine cube section
$\mathcal{F}(x, V) = \{y \in [-1, 1]^J : \forall j \notin V, y(j) = x(j)\}$. -/
def affineSection {J : Type*} (V : Finset J) (x : J → ℝ) : Set (J → ℝ) :=
  {y ∈ Set.Icc (-1 : J → ℝ) 1 | ∀ j ∉ V, y j = x j}

lemma affineSection_def {J : Type*} (V : Finset J) (x : J → ℝ) :
    affineSection V x = {y ∈ Set.Icc (-1 : J → ℝ) 1 | ∀ j ∉ V, y j = x j} := by rfl

@[simp, grind =]
lemma mem_affineSection_iff {J : Type*} {V : Finset J} {x y : J → ℝ} :
    y ∈ affineSection V x ↔ y ∈ Set.Icc (-1 : J → ℝ) 1 ∧ ∀ j ∉ V, y j = x j := by rfl

/-- Current unsigned mode of an original matrix row: blocked large, active in class $k$ with
restriction $c$ born at $u$, or terminal with residual $r$ anchored at $u$. -/
inductive RowMode (J : Type*) : Type _
  /-- Row still has alive squared mass strictly above $M$ and is blocked. -/
  | large : RowMode J
  /-- Row has active class-$k$ restriction $c$ born at $u$. -/
  | active (k : ℕ) (c u : J → ℝ) : RowMode J
  /-- Row has reached terminal residual $r$ anchored at $u$. -/
  | terminal (r u : J → ℝ) : RowMode J

/-- Current residual discrepancy contribution $\mathcal{R}_i(y)$ of a `RowMode` at $y$. -/
def RowMode.residualTerm {J : Type*} [Fintype J] : RowMode J → (J → ℝ) → ℝ
  | .large, _ => 0
  | .active _ c u, y => c ⬝ᵥ (y - u)
  | .terminal r u, y => r ⬝ᵥ (y - u)

@[simp, grind =]
lemma RowMode.residualTerm_large {J : Type*} [Fintype J] (y : J → ℝ) :
    (RowMode.large : RowMode J).residualTerm y = 0 := by rfl

@[simp, grind =]
lemma RowMode.residualTerm_active {J : Type*} [Fintype J] (k : ℕ) (c u y : J → ℝ) :
    (RowMode.active k c u).residualTerm y = c ⬝ᵥ (y - u) := by rfl

@[simp, grind =]
lemma RowMode.residualTerm_terminal {J : Type*} [Fintype J] (r u y : J → ℝ) :
    (RowMode.terminal r u).residualTerm y = r ⬝ᵥ (y - u) := by rfl

/-- Boolean test for whether a `RowMode` is `.large`. -/
def RowMode.isLarge {J : Type*} : RowMode J → Prop
  | .large => True
  | .active _ _ _ => False
  | .terminal _ _ => False

@[simp] lemma RowMode.isLarge_large {J : Type*} : (RowMode.large : RowMode J).isLarge := trivial
@[simp] lemma RowMode.not_isLarge_active {J : Type*} (k : ℕ) (c u : J → ℝ) :
    ¬ (RowMode.active k c u).isLarge := by intro h; exact h
@[simp] lemma RowMode.not_isLarge_terminal {J : Type*} (r u : J → ℝ) :
    ¬ (RowMode.terminal r u).isLarge := by intro h; exact h

/-- Predicate testing whether a `RowMode` is `.active` in class $k$. -/
def RowMode.isActiveIn {J : Type*} (k : ℕ) : RowMode J → Prop
  | .large => False
  | .active k' _ _ => k' = k
  | .terminal _ _ => False

@[simp] lemma RowMode.not_isActiveIn_large {J : Type*} (k : ℕ) :
    ¬ (RowMode.large : RowMode J).isActiveIn k := by intro h; exact h
@[simp] lemma RowMode.isActiveIn_active_iff {J : Type*} (k k' : ℕ) (c u : J → ℝ) :
    (RowMode.active k' c u).isActiveIn k ↔ k' = k := by rfl
@[simp] lemma RowMode.not_isActiveIn_terminal {J : Type*} (k : ℕ) (r u : J → ℝ) :
    ¬ (RowMode.terminal r u).isActiveIn k := by intro h; exact h

/-- Stored anchored peeled vector `(classIdx, vec, anchor)` in an unsigned row ledger. -/
structure PeelRecord (J : Type*) where
  /-- Size class at which the peel occurred. -/
  classIdx : ℕ
  /-- Peeled coefficient vector $t$. -/
  vec : J → ℝ
  /-- Cube point $u$ at which the peel occurred. -/
  anchor : J → ℝ

/-- Stored retired restriction `(classIdx, vec, birth, retire)` in an unsigned row ledger. -/
structure CompletedRecord (J : Type*) where
  /-- Size class of the retired restriction. -/
  classIdx : ℕ
  /-- Coefficient vector $c$ of the restriction. -/
  vec : J → ℝ
  /-- Cube point $u$ at which the restriction was born. -/
  birth : J → ℝ
  /-- Cube point $z$ at which the restriction retired. -/
  retire : J → ℝ

/-- Complete unsigned historical ledger for a single row $i$. -/
structure RowLedger (J : Type*) where
  /-- Historical peeled records $\mathcal{P}_i$. -/
  peels : List (PeelRecord J)
  /-- Historical retired restriction records $\mathcal{C}_i$. -/
  completed : List (CompletedRecord J)
  /-- Current unsigned mode (large, active, or terminal). -/
  mode : RowMode J

/-! ### Signed historical class slots and exponential sums -/

/-- Status of a signed slot $(i, \varepsilon)$ in a size class $k$. -/
inductive SlotStatus : Type
  /-- Slot has not yet been allocated by a birth in class $k$. -/
  | unborn : SlotStatus
  /-- Slot is currently live ($Z_a < B_k$, $X_a = e^{\lambda_k Z_a}$). -/
  | live : SlotStatus
  /-- Slot crossed $B_k$ while active; moving gradient blocked and $X_a = e^{L_k}$. -/
  | dangerous : SlotStatus
  /-- Underlying unsigned restriction has retired; final $X_a$ retained. -/
  | retired : SlotStatus
  deriving DecidableEq

/-- Historical data stored in slot $(i, \varepsilon)$ of class $k$. -/
structure ClassSlot (J : Type*) where
  /-- Current lifecycle status (`unborn`, `live`, `dangerous`, or `retired`). -/
  status : SlotStatus
  /-- Fixed unsigned coefficient vector $c_a$ assigned at birth. -/
  coeff : J → ℝ
  /-- Fixed birth point $u_a$ assigned at birth. -/
  birth : J → ℝ
  /-- Capped exponential factor $X_a$. -/
  capVal : ℝ

/-- Complete state of the discrepancy walk on fractional face $J$ with row set $M$. -/
structure CompleteState (M J : Type*) where
  /-- Current fractional colouring $x \in [-1, 1]^J$. -/
  point : J → ℝ
  /-- Unsigned row ledger for each row $i \in M$. -/
  rows : M → RowLedger J
  /-- Signed historical slot record for each class $k \in \mathbb{N}$ and $(i, \varepsilon)$. -/
  slots : ℕ → M × Sign → ClassSlot J

/-- Normalized column birth weight $q_a^{(j)} = c_a(j)^2 / s_k$ of a class-$k$ restriction. -/
noncomputable def slotWeight {J : Type*} (k : ℕ) (c : J → ℝ) (j : J) : ℝ :=
  c j ^ 2 / classSize k

lemma slotWeight_def {J : Type*} (k : ℕ) (c : J → ℝ) :
    slotWeight k c = fun j ↦ c j ^ 2 / classSize k := by rfl

@[simp, grind =]
lemma slotWeight_apply {J : Type*} (k : ℕ) (c : J → ℝ) (j : J) :
    slotWeight k c j = c j ^ 2 / classSize k := by rfl

/-- `slotWeight` is always nonnegative. -/
theorem slotWeight_nonneg {J : Type*} (k : ℕ) (c : J → ℝ) (j : J) :
    0 ≤ slotWeight k c j :=
  div_nonneg (sq_nonneg _) (classSize_pos k).le

/-- Finset of all born signed slots in class $k$ (`status ≠ .unborn`). -/
noncomputable def CompleteState.bornSlots {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) : Finset (M × Sign) := by
  classical exact Finset.univ.filter (fun a ↦ (S.slots k a).status ≠ .unborn)

@[simp, grind =]
lemma CompleteState.mem_bornSlots_iff {M J : Type*} [Fintype M] (S : CompleteState M J)
    {k : ℕ} {a : M × Sign} :
    a ∈ S.bornSlots k ↔ (S.slots k a).status ≠ .unborn := by
  classical simp [CompleteState.bornSlots]

/-- Finset of currently live signed slots $\mathcal{U}_k$ in class $k$. -/
noncomputable def CompleteState.liveSlots {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) : Finset (M × Sign) := by
  classical exact Finset.univ.filter (fun a ↦ (S.slots k a).status = .live)

@[simp, grind =]
lemma CompleteState.mem_liveSlots_iff {M J : Type*} [Fintype M] (S : CompleteState M J)
    {k : ℕ} {a : M × Sign} :
    a ∈ S.liveSlots k ↔ (S.slots k a).status = .live := by
  classical simp [CompleteState.liveSlots]

/-- Finset of currently dangerous signed slots $\mathcal{D}_k$ in class $k$. -/
noncomputable def CompleteState.dangerousSlots {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) : Finset (M × Sign) := by
  classical exact Finset.univ.filter (fun a ↦ (S.slots k a).status = .dangerous)

@[simp, grind =]
lemma CompleteState.mem_dangerousSlots_iff {M J : Type*} [Fintype M] (S : CompleteState M J)
    {k : ℕ} {a : M × Sign} :
    a ∈ S.dangerousSlots k ↔ (S.slots k a).status = .dangerous := by
  classical simp [CompleteState.dangerousSlots]

/-- Finset of retired signed slots in class $k$. -/
noncomputable def CompleteState.retiredSlots {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) : Finset (M × Sign) := by
  classical exact Finset.univ.filter (fun a ↦ (S.slots k a).status = .retired)

@[simp, grind =]
lemma CompleteState.mem_retiredSlots_iff {M J : Type*} [Fintype M] (S : CompleteState M J)
    {k : ℕ} {a : M × Sign} :
    a ∈ S.retiredSlots k ↔ (S.slots k a).status = .retired := by
  classical simp [CompleteState.retiredSlots]

/-- Finset of rows currently in `.large` mode. -/
noncomputable def CompleteState.largeRows {M J : Type*} [Fintype M]
    (S : CompleteState M J) : Finset M := by
  classical exact Finset.univ.filter (fun i ↦ (S.rows i).mode.isLarge)

@[simp, grind =]
lemma CompleteState.mem_largeRows_iff {M J : Type*} [Fintype M] (S : CompleteState M J) {i : M} :
    i ∈ S.largeRows ↔ (S.rows i).mode.isLarge := by
  classical simp [CompleteState.largeRows]

/-- Finset of rows currently `.active` in class $k$. -/
noncomputable def CompleteState.activeRows {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) : Finset M := by
  classical exact Finset.univ.filter (fun i ↦ (S.rows i).mode.isActiveIn k)

@[simp, grind =]
lemma CompleteState.mem_activeRows_iff {M J : Type*} [Fintype M] (S : CompleteState M J)
    {k : ℕ} {i : M} :
    i ∈ S.activeRows k ↔ (S.rows i).mode.isActiveIn k := by
  classical simp [CompleteState.activeRows]

/-- Total historical column birth mass $I^{(j,k)} = \sum_{a \text{ born}} q_a^{(j)}$. -/
noncomputable def CompleteState.birthMass {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) : ℝ :=
  ∑ a ∈ S.bornSlots k, slotWeight k (S.slots k a).coeff j

lemma CompleteState.birthMass_def {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) :
    S.birthMass k j = ∑ a ∈ S.bornSlots k, slotWeight k (S.slots k a).coeff j := by rfl

/-- Weighted historical exponential sum $\Phi^{(j,k)} = \sum_{a \text{ born}} q_a^{(j)} X_a$. -/
noncomputable def CompleteState.weightedExpSum {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) : ℝ :=
  ∑ a ∈ S.bornSlots k, slotWeight k (S.slots k a).coeff j * (S.slots k a).capVal

lemma CompleteState.weightedExpSum_def {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) :
    S.weightedExpSum k j =
      ∑ a ∈ S.bornSlots k, slotWeight k (S.slots k a).coeff j * (S.slots k a).capVal := by rfl

/-- Centered exponential sum $G^{(j,k)} = \Phi^{(j,k)} - I^{(j,k)}$. -/
noncomputable def CompleteState.centeredExpSum {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) : ℝ :=
  S.weightedExpSum k j - S.birthMass k j

lemma CompleteState.centeredExpSum_def {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) :
    S.centeredExpSum k j = S.weightedExpSum k j - S.birthMass k j := by rfl

/-- Expansion of $G^{(j,k)}$ as $\sum_{a \text{ born}} q_a^{(j)} (X_a - 1)$. -/
theorem CompleteState.centeredExpSum_eq_sum {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) :
    S.centeredExpSum k j =
      ∑ a ∈ S.bornSlots k, slotWeight k (S.slots k a).coeff j * ((S.slots k a).capVal - 1) := by
  rw [CompleteState.centeredExpSum_def, CompleteState.weightedExpSum_def,
    CompleteState.birthMass_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Aggregate outer-exponential potential
$\Psi = \sum_{k=0}^K \sum_{j \in J} w_k \exp(G^{(j,k)} / K_k)$. -/
noncomputable def CompleteState.potential {M J : Type*} [Fintype M] [Fintype J]
    (S : CompleteState M J) (K : ℕ) (R : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), ∑ j : J,
    classWeight k * Real.exp (S.centeredExpSum k j / classNormK R k)

lemma CompleteState.potential_def {M J : Type*} [Fintype M] [Fintype J]
    (S : CompleteState M J) (K : ℕ) (R : ℝ) :
    S.potential K R =
      ∑ k ∈ Finset.range (K + 1), ∑ j : J,
        classWeight k * Real.exp (S.centeredExpSum k j / classNormK R k) := by rfl

/-! ### Initialization and complete-event transition -/

/-- Default unborn slot at anchor $b$. -/
def unbornSlot {J : Type*} (b : J → ℝ) : ClassSlot J :=
  { status := .unborn, coeff := 0, birth := b, capVal := 0 }

@[simp] lemma unbornSlot_status {J : Type*} (b : J → ℝ) :
    (unbornSlot b).status = .unborn := by rfl
@[simp] lemma unbornSlot_coeff {J : Type*} (b : J → ℝ) :
    (unbornSlot b).coeff = 0 := by rfl
@[simp] lemma unbornSlot_birth {J : Type*} (b : J → ℝ) :
    (unbornSlot b).birth = b := by rfl
@[simp] lemma unbornSlot_capVal {J : Type*} (b : J → ℝ) :
    (unbornSlot b).capVal = 0 := by rfl

/-- Newly born live slot in class $k$ with restriction $c$ and birth point $u$ ($X = 1$). -/
def bornLiveSlot {J : Type*} (c u : J → ℝ) : ClassSlot J :=
  { status := .live, coeff := c, birth := u, capVal := 1 }

@[simp] lemma bornLiveSlot_status {J : Type*} (c u : J → ℝ) :
    (bornLiveSlot c u).status = .live := by rfl
@[simp] lemma bornLiveSlot_coeff {J : Type*} (c u : J → ℝ) :
    (bornLiveSlot c u).coeff = c := by rfl
@[simp] lemma bornLiveSlot_birth {J : Type*} (c u : J → ℝ) :
    (bornLiveSlot c u).birth = u := by rfl
@[simp] lemma bornLiveSlot_capVal {J : Type*} (c u : J → ℝ) :
    (bornLiveSlot c u).capVal = 1 := by rfl

/-- Initial complete state produced by normalizing all non-large rows at $b$. -/
noncomputable def initState {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) : CompleteState M J := by
  classical
  let V₀ := aliveSet γ b
  exact
    { point := b
      rows := fun i ↦
        if largeRowCutoff < aliveSize γ b (A i) then
          { peels := [], completed := [], mode := .large }
        else
          let nr := normalizeFrom K (classThreshold R) 0 V₀ (restrictVec V₀ (A i))
          { peels := nr.peels.map (fun p ↦ ⟨p.1, p.2, b⟩)
            completed := []
            mode := match nr.outcome with
              | .active k c => .active k c b
              | .terminal r => .terminal r b }
      slots := fun k (i, _ε) ↦
        if largeRowCutoff < aliveSize γ b (A i) then
          unbornSlot b
        else
          let nr := normalizeFrom K (classThreshold R) 0 V₀ (restrictVec V₀ (A i))
          match nr.outcome with
          | .active k_act c_act => if k = k_act then bornLiveSlot c_act b else unbornSlot b
          | .terminal _ => unbornSlot b }

@[simp]
lemma initState_point {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) : (initState K R γ A b).point = b := by rfl

lemma initState_rows_of_large {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) {i : M} (hlarge : largeRowCutoff < aliveSize γ b (A i)) :
    (initState K R γ A b).rows i = { peels := [], completed := [], mode := .large } := by
  dsimp only [initState]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hlarge h

lemma initState_rows_of_small {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) {i : M} (hsmall : ¬ largeRowCutoff < aliveSize γ b (A i)) :
    (initState K R γ A b).rows i =
      let nr := normalizeFrom K (classThreshold R) 0 (aliveSet γ b)
        (restrictVec (aliveSet γ b) (A i))
      { peels := nr.peels.map (fun p ↦ ⟨p.1, p.2, b⟩)
        completed := []
        mode := match nr.outcome with
          | .active k c => .active k c b
          | .terminal r => .terminal r b } := by
  dsimp only [initState]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hsmall

lemma initState_slots_of_large {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) (k : ℕ) {i : M} (ε : Sign) (hlarge : largeRowCutoff < aliveSize γ b (A i)) :
    (initState K R γ A b).slots k (i, ε) = unbornSlot b := by
  dsimp only [initState]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hlarge h

lemma initState_slots_of_small {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) (k : ℕ) {i : M} (ε : Sign) (hsmall : ¬ largeRowCutoff < aliveSize γ b (A i)) :
    (initState K R γ A b).slots k (i, ε) =
      let nr := normalizeFrom K (classThreshold R) 0 (aliveSet γ b)
        (restrictVec (aliveSet γ b) (A i))
      match nr.outcome with
      | .active k_act c_act => if k = k_act then bornLiveSlot c_act b else unbornSlot b
      | .terminal _ => unbornSlot b := by
  dsimp only [initState]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hsmall

/-- Capped exponential update
$X_a^+ = \min\{e^{L_k}, X_a \exp(\lambda_k (Z_a(x^+) - Z_a(x)))\}$ for an old live record. -/
noncomputable def updatedLiveCapVal {J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (sl : ClassSlot J)
    (x x' : J → ℝ) (ε : Sign) : ℝ :=
  min (Real.exp (classLogParam k))
    (sl.capVal * Real.exp (classLambda R k *
      (regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' -
        regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x)))

lemma updatedLiveCapVal_def {J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (sl : ClassSlot J)
    (x x' : J → ℝ) (ε : Sign) :
    updatedLiveCapVal R k sl x x' ε =
      min (Real.exp (classLogParam k))
        (sl.capVal * Real.exp (classLambda R k *
          (regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' -
            regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x))) := by rfl

/-- Unsigned row-ledger update at $x^+$ determined by the predecessor's `RowMode`. -/
noncomputable def stepRow {J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (ai x' : J → ℝ)
    (peels : List (PeelRecord J)) (completed : List (CompletedRecord J)) :
    RowMode J → RowLedger J
  | .large => by
      classical
      exact if largeRowCutoff < aliveSize γ x' ai then
        { peels := peels, completed := completed, mode := .large }
      else
        let V' := aliveSet γ x'
        let nr := normalizeFrom K (classThreshold R) 0 V' (restrictVec V' ai)
        { peels := peels ++ nr.peels.map (fun p ↦ ⟨p.1, p.2, x'⟩)
          completed := completed
          mode := match nr.outcome with
            | .active k_new c_new => .active k_new c_new x'
            | .terminal r_new => .terminal r_new x' }
  | .active k_old c_old u_old => by
      classical
      exact if classSize k_old / 2 < aliveSize γ x' c_old then
        { peels := peels, completed := completed, mode := .active k_old c_old u_old }
      else
        let V' := aliveSet γ x'
        let nr := normalizeFrom K (classThreshold R) (k_old + 1) V' (restrictVec V' c_old)
        { peels := peels ++ nr.peels.map (fun p ↦ ⟨p.1, p.2, x'⟩)
          completed := completed ++ [⟨k_old, c_old, u_old, x'⟩]
          mode := match nr.outcome with
            | .active k_new c_new => .active k_new c_new x'
            | .terminal r_new => .terminal r_new x' }
  | .terminal r_old u_old =>
      { peels := peels, completed := completed, mode := .terminal r_old u_old }

/-- Signed class-slot update at $x^+$ determined by the predecessor's `RowMode`. -/
noncomputable def stepSlot {J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (ai x x' : J → ℝ)
    (slots_i : ℕ → ClassSlot J) (k : ℕ) (ε : Sign) : RowMode J → ClassSlot J
  | .large => by
      classical
      exact if largeRowCutoff < aliveSize γ x' ai then
        slots_i k
      else
        let V' := aliveSet γ x'
        let nr := normalizeFrom K (classThreshold R) 0 V' (restrictVec V' ai)
        match nr.outcome with
        | .active k_new c_new => if k = k_new then bornLiveSlot c_new x' else slots_i k
        | .terminal _ => slots_i k
  | .active k_old c_old u_old => by
      classical
      let sl := slots_i k_old
      let X' := if sl.status = .live then updatedLiveCapVal R k_old sl x x' ε else sl.capVal
      exact if classSize k_old / 2 < aliveSize γ x' c_old then
        if k = k_old then
          if sl.status = .live then
            if classThreshold R k_old ≤ regDiscrepancy (classBeta R k_old) c_old u_old ε x' then
              { sl with status := .dangerous, capVal := X' }
            else
              { sl with status := .live, capVal := X' }
          else
            { sl with capVal := X' }
        else
          slots_i k
      else
        if k = k_old then
          { sl with status := .retired, capVal := X' }
        else
          let V' := aliveSet γ x'
          let nr := normalizeFrom K (classThreshold R) (k_old + 1) V' (restrictVec V' c_old)
          match nr.outcome with
          | .active k_new c_new => if k = k_new then bornLiveSlot c_new x' else slots_i k
          | .terminal _ => slots_i k
  | .terminal _ _ => slots_i k

/-- Provisional complete successor formed along direction $v$ in the exact event order:
step $x^+ = x + \gamma v$, update old live exponentials, classify retirements and surviving
crossings, and normalize retiring and newly small rows with $X = 1$. -/
noncomputable def completeStep {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) : CompleteState M J :=
  let x' := S.point + γ • v
  { point := x'
    rows := fun i ↦
      stepRow K R γ (A i) x' (S.rows i).peels (S.rows i).completed (S.rows i).mode
    slots := fun k (i, ε) ↦
      stepSlot K R γ (A i) S.point x' (fun k' ↦ S.slots k' (i, ε)) k ε (S.rows i).mode }

@[simp]
lemma completeStep_point {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) :
    (completeStep K R γ A S v).point = S.point + γ • v := by rfl

lemma completeStep_rows_large_stay {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) {i : M} (hm : (S.rows i).mode = .large)
    (hl : largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)) :
    (completeStep K R γ A S v).rows i = S.rows i := by
  change stepRow K R γ (A i) (S.point + γ • v) (S.rows i).peels (S.rows i).completed
    (S.rows i).mode = S.rows i
  rw [hm]
  dsimp only [stepRow]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
  cases hri : S.rows i
  rw [hri] at hm
  dsimp only at hm
  subst hm
  rfl

lemma completeStep_rows_large_enter {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) {i : M}
    (hm : (S.rows i).mode = .large)
    (hs : ¬ largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)) :
    (completeStep K R γ A S v).rows i =
      let x' := S.point + γ • v
      let V' := aliveSet γ x'
      let nr := normalizeFrom K (classThreshold R) 0 V' (restrictVec V' (A i))
      { peels := (S.rows i).peels ++ nr.peels.map (fun p ↦ ⟨p.1, p.2, x'⟩)
        completed := (S.rows i).completed
        mode := match nr.outcome with
          | .active k_new c_new => .active k_new c_new x'
          | .terminal r_new => .terminal r_new x' } := by
  change stepRow K R γ (A i) (S.point + γ • v) (S.rows i).peels (S.rows i).completed
    (S.rows i).mode = _
  rw [hm]
  dsimp only [stepRow]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

lemma completeStep_rows_active_survive {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) {i : M} {k_old : ℕ}
    {c_old u_old : J → ℝ} (hm : (S.rows i).mode = .active k_old c_old u_old)
    (hsurv : classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old) :
    (completeStep K R γ A S v).rows i = S.rows i := by
  change stepRow K R γ (A i) (S.point + γ • v) (S.rows i).peels (S.rows i).completed
    (S.rows i).mode = S.rows i
  rw [hm]
  dsimp only [stepRow]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsurv h]
  cases hri : S.rows i
  rw [hri] at hm
  dsimp only at hm
  subst hm
  rfl

lemma completeStep_rows_active_retire {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) {i : M} {k_old : ℕ}
    {c_old u_old : J → ℝ} (hm : (S.rows i).mode = .active k_old c_old u_old)
    (hret : ¬ classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old) :
    (completeStep K R γ A S v).rows i =
      let x' := S.point + γ • v
      let V' := aliveSet γ x'
      let nr := normalizeFrom K (classThreshold R) (k_old + 1) V' (restrictVec V' c_old)
      { peels := (S.rows i).peels ++ nr.peels.map (fun p ↦ ⟨p.1, p.2, x'⟩)
        completed := (S.rows i).completed ++ [⟨k_old, c_old, u_old, x'⟩]
        mode := match nr.outcome with
          | .active k_new c_new => .active k_new c_new x'
          | .terminal r_new => .terminal r_new x' } := by
  change stepRow K R γ (A i) (S.point + γ • v) (S.rows i).peels (S.rows i).completed
    (S.rows i).mode = _
  rw [hm]
  dsimp only [stepRow]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hret

lemma completeStep_rows_terminal {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) {i : M} {r_old u_old : J → ℝ}
    (hm : (S.rows i).mode = .terminal r_old u_old) :
    (completeStep K R γ A S v).rows i = S.rows i := by
  change stepRow K R γ (A i) (S.point + γ • v) (S.rows i).peels (S.rows i).completed
    (S.rows i).mode = S.rows i
  rw [hm]
  dsimp only [stepRow]
  cases hri : S.rows i
  rw [hri] at hm
  dsimp only at hm
  subst hm
  rfl

lemma completeStep_slots_large_stay {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) (k : ℕ) {i : M} (ε : Sign)
    (hm : (S.rows i).mode = .large)
    (hl : largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)) :
    (completeStep K R γ A S v).slots k (i, ε) = S.slots k (i, ε) := by
  change stepSlot K R γ (A i) S.point (S.point + γ • v) (fun k' ↦ S.slots k' (i, ε)) k ε
    (S.rows i).mode = S.slots k (i, ε)
  rw [hm]
  dsimp only [stepSlot]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hl h

lemma completeStep_slots_large_enter {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) (k : ℕ) {i : M} (ε : Sign)
    (hm : (S.rows i).mode = .large)
    (hs : ¬ largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)) :
    (completeStep K R γ A S v).slots k (i, ε) =
      let x' := S.point + γ • v
      let V' := aliveSet γ x'
      let nr := normalizeFrom K (classThreshold R) 0 V' (restrictVec V' (A i))
      match nr.outcome with
      | .active k_new c_new => if k = k_new then bornLiveSlot c_new x' else S.slots k (i, ε)
      | .terminal _ => S.slots k (i, ε) := by
  change stepSlot K R γ (A i) S.point (S.point + γ • v) (fun k' ↦ S.slots k' (i, ε)) k ε
    (S.rows i).mode = _
  rw [hm]
  dsimp only [stepSlot]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

lemma completeStep_slots_active_survive {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) (k : ℕ) {i : M} (ε : Sign)
    {k_old : ℕ} {c_old u_old : J → ℝ} (hm : (S.rows i).mode = .active k_old c_old u_old)
    (hsurv : classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old) :
    (completeStep K R γ A S v).slots k (i, ε) =
      let x' := S.point + γ • v
      let sl := S.slots k_old (i, ε)
      let X' := if sl.status = .live then updatedLiveCapVal R k_old sl S.point x' ε else sl.capVal
      if k = k_old then
        if sl.status = .live then
          if classThreshold R k_old ≤
              regDiscrepancy (classBeta R k_old) c_old u_old ε x' then
            { sl with status := .dangerous, capVal := X' }
          else
            { sl with status := .live, capVal := X' }
        else
          { sl with capVal := X' }
      else
        S.slots k (i, ε) := by
  change stepSlot K R γ (A i) S.point (S.point + γ • v) (fun k' ↦ S.slots k' (i, ε)) k ε
    (S.rows i).mode = _
  rw [hm]
  dsimp only [stepSlot]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hsurv h

lemma completeStep_slots_active_retire {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (S : CompleteState M J) (v : J → ℝ) (k : ℕ) {i : M} (ε : Sign)
    {k_old : ℕ} {c_old u_old : J → ℝ} (hm : (S.rows i).mode = .active k_old c_old u_old)
    (hret : ¬ classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old) :
    (completeStep K R γ A S v).slots k (i, ε) =
      let x' := S.point + γ • v
      let V' := aliveSet γ x'
      let sl := S.slots k_old (i, ε)
      let X' := if sl.status = .live then updatedLiveCapVal R k_old sl S.point x' ε else sl.capVal
      if k = k_old then
        { sl with status := .retired, capVal := X' }
      else
        let nr := normalizeFrom K (classThreshold R) (k_old + 1) V' (restrictVec V' c_old)
        match nr.outcome with
        | .active k_new c_new => if k = k_new then bornLiveSlot c_new x' else S.slots k (i, ε)
        | .terminal _ => S.slots k (i, ε) := by
  change stepSlot K R γ (A i) S.point (S.point + γ • v) (fun k' ↦ S.slots k' (i, ε)) k ε
    (S.rows i).mode = _
  rw [hm]
  dsimp only [stepSlot]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hret

lemma completeStep_slots_terminal {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (S : CompleteState M J) (v : J → ℝ) (k : ℕ) {i : M} (ε : Sign) {r_old u_old : J → ℝ}
    (hm : (S.rows i).mode = .terminal r_old u_old) :
    (completeStep K R γ A S v).slots k (i, ε) = S.slots k (i, ε) := by
  change stepSlot K R γ (A i) S.point (S.point + γ • v) (fun k' ↦ S.slots k' (i, ε)) k ε
    (S.rows i).mode = S.slots k (i, ε)
  rw [hm]
  rfl

/-! ### Inductive state invariants -/

/-- Mode-specific geometric, row-identity, and slot-synchronization conditions for row $i$. -/
def RowModeInv {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ) (b : J → ℝ)
    (S : CompleteState M J) (i : M) : RowMode J → Prop
  | .large =>
    largeRowCutoff < aliveSize γ S.point (A i) ∧
    (S.rows i).peels = [] ∧
    (S.rows i).completed = [] ∧
    A i ⬝ᵥ (S.point - b) = 0 ∧
    ∀ k : ℕ, ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn
  | .active k_act c_act u_act =>
    k_act ≤ K ∧
    u_act ∈ Set.Icc (-1 : J → ℝ) 1 ∧
    (∀ j : J, c_act j = 0 ∨ c_act j = A i j) ∧
    classSize k_act / 2 < aliveSize γ S.point c_act ∧
    ∑ j : J, c_act j ^ 2 ≤ classSize k_act ∧
    (∀ j : J, |c_act j| ≤ classSize k_act / classThreshold R k_act) ∧
    (∀ p ∈ (S.rows i).peels, p.classIdx ≤ k_act) ∧
    (∀ q ∈ (S.rows i).completed, q.classIdx < k_act) ∧
    (∀ y ∈ affineSection (aliveSet γ S.point) S.point,
      A i ⬝ᵥ (y - b) =
        ((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum +
          ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
          c_act ⬝ᵥ (y - u_act)) ∧
    (∀ ε : Sign,
      let sl := S.slots k_act (i, ε)
      sl.coeff = c_act ∧
      sl.birth = u_act ∧
      ((sl.status = .live ∧
          regDiscrepancy (classBeta R k_act) c_act u_act ε S.point < classThreshold R k_act ∧
          sl.capVal = Real.exp (classLambda R k_act *
            regDiscrepancy (classBeta R k_act) c_act u_act ε S.point)) ∨
        (sl.status = .dangerous ∧
          sl.capVal = Real.exp (classLogParam k_act) ∧
          regDiscrepancy (classBeta R k_act) c_act u_act ε S.point ≤
            classThreshold R k_act + 2 * γ * √(classSize k_act)))) ∧
    (∀ k : ℕ, k_act < k → ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn) ∧
    (∀ k : ℕ, k < k_act → ∀ ε : Sign,
      let sl := S.slots k (i, ε)
      sl.status = .unborn ∨
        (sl.status = .retired ∧
          (∀ j : J, sl.coeff j = 0 ∨ sl.coeff j = A i j) ∧
          0 < sl.capVal ∧
          sl.capVal ≤ Real.exp (classLogParam k)))
  | .terminal r_term u_term =>
    u_term ∈ Set.Icc (-1 : J → ℝ) 1 ∧
    (∀ j : J, r_term j = 0 ∨ r_term j = A i j) ∧
    ∑ j : J, r_term j ^ 2 ≤ classSize (K + 1) ∧
    (∀ y ∈ affineSection (aliveSet γ S.point) S.point,
      A i ⬝ᵥ (y - b) =
        ((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum +
          ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
          r_term ⬝ᵥ (y - u_term)) ∧
    (∀ k : ℕ, k ≤ K → ∀ ε : Sign,
      let sl := S.slots k (i, ε)
      sl.status = .unborn ∨
        (sl.status = .retired ∧
          (∀ j : J, sl.coeff j = 0 ∨ sl.coeff j = A i j) ∧
          0 < sl.capVal ∧
          sl.capVal ≤ Real.exp (classLogParam k))) ∧
    (∀ k : ℕ, K < k → ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn)

@[simp]
lemma RowModeInv_large {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ) (b : J → ℝ)
    (S : CompleteState M J) (i : M) :
    RowModeInv K R γ A b S i .large ↔
      largeRowCutoff < aliveSize γ S.point (A i) ∧
      (S.rows i).peels = [] ∧
      (S.rows i).completed = [] ∧
      A i ⬝ᵥ (S.point - b) = 0 ∧
      ∀ k : ℕ, ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn := by rfl

@[simp]
lemma RowModeInv_active {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ) (b : J → ℝ)
    (S : CompleteState M J) (i : M) (k_act : ℕ) (c_act u_act : J → ℝ) :
    RowModeInv K R γ A b S i (.active k_act c_act u_act) ↔
      k_act ≤ K ∧
      u_act ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ j : J, c_act j = 0 ∨ c_act j = A i j) ∧
      classSize k_act / 2 < aliveSize γ S.point c_act ∧
      ∑ j : J, c_act j ^ 2 ≤ classSize k_act ∧
      (∀ j : J, |c_act j| ≤ classSize k_act / classThreshold R k_act) ∧
      (∀ p ∈ (S.rows i).peels, p.classIdx ≤ k_act) ∧
      (∀ q ∈ (S.rows i).completed, q.classIdx < k_act) ∧
      (∀ y ∈ affineSection (aliveSet γ S.point) S.point,
        A i ⬝ᵥ (y - b) =
          ((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum +
            ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
            c_act ⬝ᵥ (y - u_act)) ∧
      (∀ ε : Sign,
        let sl := S.slots k_act (i, ε)
        sl.coeff = c_act ∧
        sl.birth = u_act ∧
        ((sl.status = .live ∧
            regDiscrepancy (classBeta R k_act) c_act u_act ε S.point < classThreshold R k_act ∧
            sl.capVal = Real.exp (classLambda R k_act *
              regDiscrepancy (classBeta R k_act) c_act u_act ε S.point)) ∨
          (sl.status = .dangerous ∧
            sl.capVal = Real.exp (classLogParam k_act) ∧
            regDiscrepancy (classBeta R k_act) c_act u_act ε S.point ≤
              classThreshold R k_act + 2 * γ * √(classSize k_act)))) ∧
      (∀ k : ℕ, k_act < k → ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn) ∧
      (∀ k : ℕ, k < k_act → ∀ ε : Sign,
        let sl := S.slots k (i, ε)
        sl.status = .unborn ∨
          (sl.status = .retired ∧
            (∀ j : J, sl.coeff j = 0 ∨ sl.coeff j = A i j) ∧
            0 < sl.capVal ∧
            sl.capVal ≤ Real.exp (classLogParam k))) := by rfl

@[simp]
lemma RowModeInv_terminal {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ)
    (b : J → ℝ) (S : CompleteState M J) (i : M) (r_term u_term : J → ℝ) :
    RowModeInv K R γ A b S i (.terminal r_term u_term) ↔
      u_term ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ j : J, r_term j = 0 ∨ r_term j = A i j) ∧
      ∑ j : J, r_term j ^ 2 ≤ classSize (K + 1) ∧
      (∀ y ∈ affineSection (aliveSet γ S.point) S.point,
        A i ⬝ᵥ (y - b) =
          ((S.rows i).peels.map fun p ↦ p.vec ⬝ᵥ (y - p.anchor)).sum +
            ((S.rows i).completed.map fun q ↦ q.vec ⬝ᵥ (q.retire - q.birth)).sum +
            r_term ⬝ᵥ (y - u_term)) ∧
      (∀ k : ℕ, k ≤ K → ∀ ε : Sign,
        let sl := S.slots k (i, ε)
        sl.status = .unborn ∨
          (sl.status = .retired ∧
            (∀ j : J, sl.coeff j = 0 ∨ sl.coeff j = A i j) ∧
            0 < sl.capVal ∧
            sl.capVal ≤ Real.exp (classLogParam k))) ∧
      (∀ k : ℕ, K < k → ∀ ε : Sign, (S.slots k (i, ε)).status = .unborn) := by rfl

/-- Per-row geometric, ledger, and slot-synchronization invariant for row $i$ in state $S$. -/
structure RowStateInv {M J : Type*} [Fintype J] (K : ℕ) (R γ : ℝ) (A : Matrix M J ℝ) (b : J → ℝ)
    (S : CompleteState M J) (i : M) : Prop where
  /-- Every stored peel has valid class, cube anchor, input coefficients, and $\ell_1$ bound. -/
  peels_valid : ∀ p ∈ (S.rows i).peels,
    p.classIdx ≤ K ∧
    p.anchor ∈ Set.Icc (-1 : J → ℝ) 1 ∧
    (∀ j : J, p.vec j = 0 ∨ p.vec j = A i j) ∧
    ∑ j : J, |p.vec j| ≤ classThreshold R p.classIdx
  /-- Stored peel class indices are strictly increasing. -/
  peels_sorted : ((S.rows i).peels.map PeelRecord.classIdx).Pairwise (· < ·)
  /-- Every stored completed restriction has valid class, cube endpoints, input coefficients, and
  lifetime discrepancy bound. -/
  completed_valid : ∀ q ∈ (S.rows i).completed,
    q.classIdx ≤ K ∧
    q.birth ∈ Set.Icc (-1 : J → ℝ) 1 ∧
    q.retire ∈ Set.Icc (-1 : J → ℝ) 1 ∧
    (∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
    |q.vec ⬝ᵥ (q.retire - q.birth)| ≤
      (3 / 2 : ℝ) * classThreshold R q.classIdx + 2 * γ * √(classSize q.classIdx)
  /-- Stored completed class indices are strictly increasing. -/
  completed_sorted : ((S.rows i).completed.map CompletedRecord.classIdx).Pairwise (· < ·)
  /-- Mode-specific invariant matching `(S.rows i).mode`. -/
  mode_inv : RowModeInv K R γ A b S i (S.rows i).mode

lemma rowStateInv_iff {M J : Type*} [Fintype J] {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ}
    {S : CompleteState M J} {i : M} :
    RowStateInv K R γ A b S i ↔
      (∀ p ∈ (S.rows i).peels,
        p.classIdx ≤ K ∧
        p.anchor ∈ Set.Icc (-1 : J → ℝ) 1 ∧
        (∀ j : J, p.vec j = 0 ∨ p.vec j = A i j) ∧
        ∑ j : J, |p.vec j| ≤ classThreshold R p.classIdx) ∧
      ((S.rows i).peels.map PeelRecord.classIdx).Pairwise (· < ·) ∧
      (∀ q ∈ (S.rows i).completed,
        q.classIdx ≤ K ∧
        q.birth ∈ Set.Icc (-1 : J → ℝ) 1 ∧
        q.retire ∈ Set.Icc (-1 : J → ℝ) 1 ∧
        (∀ j : J, q.vec j = 0 ∨ q.vec j = A i j) ∧
        |q.vec ⬝ᵥ (q.retire - q.birth)| ≤
          (3 / 2 : ℝ) * classThreshold R q.classIdx + 2 * γ * √(classSize q.classIdx)) ∧
      ((S.rows i).completed.map CompletedRecord.classIdx).Pairwise (· < ·) ∧
      RowModeInv K R γ A b S i (S.rows i).mode :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Complete inductive state invariant for the prescribed-depth walk ($\Psi \le |J|$ together with
cube membership and `RowStateInv` for every row $i \in M$). -/
structure StateInvariant {M J : Type*} [Fintype M] [Fintype J] (K : ℕ) (R γ : ℝ)
    (A : Matrix M J ℝ) (b : J → ℝ) (S : CompleteState M J) : Prop where
  /-- Current fractional colouring lies in the cube $[-1, 1]^J$. -/
  point_mem_cube : S.point ∈ Set.Icc (-1 : J → ℝ) 1
  /-- Every original row satisfies the geometric, ledger, and slot-synchronization invariant. -/
  row_inv : ∀ i : M, RowStateInv K R γ A b S i
  /-- Aggregate outer-exponential potential satisfies $\Psi \le |J|$. -/
  potential_le : S.potential K R ≤ (Fintype.card J : ℝ)

lemma stateInvariant_iff {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} :
    StateInvariant K R γ A b S ↔
      S.point ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ i : M, RowStateInv K R γ A b S i) ∧
      S.potential K R ≤ (Fintype.card J : ℝ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end Papers.arxiv_2609_08885
